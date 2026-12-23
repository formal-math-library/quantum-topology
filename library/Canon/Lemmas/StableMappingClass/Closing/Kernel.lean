/-
Induced chains compute the chains of the kernel.
-/
import Canon.Lemmas.StableMappingClass.Closing.Systems
import Canon.Lemmas.StableMappingClass.Closing.Induced
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Induced chains and the kernel

For a surjection `f : E →* G` the inclusion `kernelChains f M` of the chains of the kernel in `M`
into the chains of `E` in `G →₀ M` is a quasi-isomorphism, natural in squares.  The homotopy is
the prism of lists of elements of `E` between the identity and the retraction `e ↦ e (σ (f e))⁻¹`
onto the kernel, for a section `σ` with `σ 1 = 1`.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

variable {E G : Type} [Group E] [Group G] {M : Type} [AddCommGroup M]

/-- A value at the unit coset, from the kernel. -/
@[reducible]
def kernelCoeff (f : E →* G) (M : Type) [AddCommGroup M] :
    GHom f.ker.subtype (modCx (1 : f.ker →* AddMonoid.End M)) (modCx (indAction (M := M) f)) :=
  modHom _ _ (Finsupp.singleAddHom 1) fun k m => by
    change single (1 : G) m = indAction f (k : E) (single 1 m)
    rw [indAction_single, MonoidHom.mem_ker.1 k.2, inv_one, mul_one]

/-- The chains of the kernel in the induced chains. -/
abbrev kernelChains (f : E →* G) (M : Type) [AddCommGroup M] :
    Cx.Hom (Chains (modCx (1 : f.ker →* AddMonoid.End M)))
      (Chains (modCx (indAction (M := M) f))) :=
  (kernelCoeff f M).chains

/-- The inclusion of the kernel chains is natural in squares. -/
theorem kernelChains_natural {E' G' : Type} [Group E'] [Group G'] {M' : Type} [AddCommGroup M']
    (f : E →* G) (f' : E' →* G') (fE : E →* E') (fG : G →* G') (hf : ∀ e, f' (fE e) = fG (f e))
    (F : M →+ M') (μ : G →* AddMonoid.End M) (μ' : G' →* AddMonoid.End M')
    (hF : ∀ g m, F (μ g m) = μ' (fG g) (F m)) (φ : f.ker →* f'.ker)
    (hφ : ∀ k, (φ k : E') = fE k)
    (base : GHom φ (modCx (1 : f.ker →* AddMonoid.End M))
      (modCx (1 : f'.ker →* AddMonoid.End M')))
    (hbase : ∀ m, base.hom.f m = F m) (x : Chains (modCx (1 : f.ker →* AddMonoid.End M))) :
    (inducedMap f f' fE fG hf μ μ' F hF).hom.f ((kernelChains f M).f x) =
      (kernelChains f' M').f (base.chains.f x) := by
  let b0 : GHom fE (modCx (indAction (M := M) f)) (modCx (indAction (M := M') f')) :=
    modHom _ _ (indMap fG F) fun e x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single γ m => simp [hf]
  change b0.chains.f ((kernelChains f M).f x) = (kernelChains f' M').f (base.chains.f x)
  refine (chains_comp b0 (kernelCoeff f M) x).symm.trans
    ((chains_congr ?_ (b0.comp (kernelCoeff f M)) ((kernelCoeff f' M').comp base) (fun m => ?_)
      x).trans (chains_comp (kernelCoeff f' M') base x))
  · exact MonoidHom.ext fun k => (hφ k).symm
  · change indMap fG F (single 1 m) = single 1 (base.hom.f m)
    rw [indMap_single, map_one, hbase]

/-! ### Chains of lists -/

/-- A list with an element put in front. -/
def listCons (a : E) : (List E →₀ M) →+ (List E →₀ M) :=
  Finsupp.mapDomain.addMonoidHom (List.cons a)

omit [Group E] in
/-- The value of putting in front on a generator. -/
@[simp]
theorem listCons_single (a : E) (l : List E) (m : M) :
    listCons a (single l m) = single (a :: l) m :=
  Finsupp.mapDomain_single

/-- The boundary of a list. -/
def listFaces : List E → (M →+ (List E →₀ M))
  | [] => 0
  | a :: l => Finsupp.singleAddHom l - (listCons a).comp (listFaces l)

/-- The boundary of chains of lists. -/
def listD : (List E →₀ M) →+ (List E →₀ M) :=
  Finsupp.liftAddHom listFaces

omit [Group E] in
/-- The boundary of a list with a head. -/
theorem listD_cons (a : E) (l : List E) (m : M) :
    listD (single (a :: l) m) = single l m - listCons a (listD (single l m)) := by
  simp only [listD, Finsupp.liftAddHom_apply_single, listFaces]
  rfl

omit [Group E] in
/-- The empty list has no boundary. -/
@[simp]
theorem listD_nil (m : M) : listD (single ([] : List E) m) = 0 :=
  Finsupp.liftAddHom_apply_single _ _ _

omit [Group E] in
/-- The boundary of a list is the alternating sum of its deletions. -/
theorem listD_single (l : List E) (m : M) :
    listD (single l m) =
      ∑ i ∈ Finset.range l.length, ((-1 : ℤ) ^ i) • single (l.eraseIdx i) m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [listD_cons, ih, map_sum, List.length_cons, Finset.sum_range_succ', sub_eq_add_neg,
      add_comm, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, listCons_single, List.eraseIdx_cons_succ, pow_succ, mul_neg, mul_one,
        neg_smul]
    · simp

/-- The prism between the identity and a map. -/
def prism (r : E → E) : List E → (M →+ (List E →₀ M))
  | [] => 0
  | a :: l => Finsupp.singleAddHom (r a :: a :: l) - (listCons (r a)).comp (prism r l)

/-- The prism on chains of lists. -/
def listPrism (r : E → E) : (List E →₀ M) →+ (List E →₀ M) :=
  Finsupp.liftAddHom (prism r)

omit [Group E] in
/-- The empty list has no prism. -/
@[simp]
theorem listPrism_nil (r : E → E) (m : M) : listPrism r (single ([] : List E) m) = 0 :=
  Finsupp.liftAddHom_apply_single _ _ _

omit [Group E] in
/-- The prism of a list with a head. -/
theorem listPrism_cons (r : E → E) (a : E) (l : List E) (m : M) :
    listPrism r (single (a :: l) m) =
      single (r a :: a :: l) m - listCons (r a) (listPrism r (single l m)) := by
  simp only [listPrism, Finsupp.liftAddHom_apply_single, prism]
  rfl

omit [Group E] in
/-- The prism of a chain with a head. -/
theorem listPrism_listCons (r : E → E) (a : E) (v : List E →₀ M) :
    listPrism r (listCons a v) = listCons (r a) (listCons a v - listPrism r v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, map_sub, hu, hw]; abel
  | single l m => rw [listCons_single, listPrism_cons]; simp [map_sub]

omit [Group E] in
/-- The boundary of a chain with a head. -/
theorem listD_listCons (a : E) (v : List E →₀ M) :
    listD (listCons a v) = v - listCons a (listD v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]; abel
  | single l m => rw [listCons_single, listD_cons]

omit [Group E] in
/-- The prism is a homotopy from the identity to the map on every list. -/
theorem listD_prism (r : E → E) (l : List E) (m : M) :
    listD (listPrism r (single l m)) + listPrism r (listD (single l m)) =
      single l m - single (l.map r) m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [listPrism_cons, map_sub, ← listCons_single (r a), listD_listCons, listD_listCons,
      listD_cons, map_sub (listPrism r), listPrism_listCons, List.map_cons,
      ← listCons_single (r a) (l.map r), ← listCons_single a l]
    have h := congrArg (listCons (r a)) ih
    simp only [map_add, map_sub] at h ⊢
    rw [← sub_eq_zero] at h ⊢
    refine Eq.trans ?_ h
    abel

/-! ### From lists to induced chains -/

/-- The steps of a list. -/
def steps : (l : List E) → (Fin (l.length - 1) → E) :=
  fun l i => (l.get ⟨i, by omega⟩)⁻¹ * l.get ⟨i + 1, by omega⟩

variable (f : E →* G)

/-- The generator of induced chains of a list. -/
def listGen : List E → (M →+ (Chains (modCx (indAction (M := M) f))).carrier)
  | [] => 0
  | a :: l => ((chainsLadder (modCx (indAction (M := M) f))).inc l.length).comp
      ((Finsupp.singleAddHom fun i => steps (a :: l) i).comp (Finsupp.singleAddHom (f a)))

/-- From chains of lists to induced chains. -/
def ofLists : (List E →₀ M) →+ (Chains (modCx (indAction (M := M) f))).carrier :=
  Finsupp.liftAddHom (listGen f)

/-- The list of the partial products of a tuple from `e`. -/
def walk : (e : E) → (n : ℕ) → (Fin n → E) → List E
  | e, 0, _ => [e]
  | e, n + 1, x => e :: walk (e * x 0) n (fun i => x i.succ)

/-- The walk has one more element than steps. -/
theorem length_walk (e : E) (n : ℕ) (x : Fin n → E) : (walk e n x).length = n + 1 := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih => simp [walk, ih]

/-- Every nonempty list is a walk. -/
theorem exists_walk (a : E) (l : List E) : ∃ n x, walk a n x = a :: l := by
  induction l generalizing a with
  | nil => exact ⟨0, Fin.elim0, rfl⟩
  | cons b l ih =>
    obtain ⟨n, x, hx⟩ := ih b
    refine ⟨n + 1, Fin.cons (a⁻¹ * b) x, ?_⟩
    simp [walk, hx]

/-- The generator of a walk. -/
theorem ofLists_walk (e : E) (n : ℕ) (x : Fin n → E) (m : M) :
    ofLists f (single (walk e n x) m) =
      (chainsLadder (modCx (indAction (M := M) f))).inc n (single x (single (f e) m)) := by
  obtain ⟨a, l, hal⟩ : ∃ a l, walk e n x = a :: l := by
    cases n <;> exact ⟨_, _, rfl⟩
  have ha : a = e := by
    cases n <;> simp only [walk] at hal <;> exact (List.cons.inj hal).1.symm
  subst ha
  have hlen : l.length = n := by
    have := congrArg List.length hal
    rw [length_walk] at this
    simpa using this.symm
  subst hlen
  rw [hal, ofLists, Finsupp.liftAddHom_apply_single]
  change (chainsLadder (modCx (indAction (M := M) f))).inc l.length
    (single (fun i => steps (a :: l) i) (single (f a) m)) = _
  congr 2
  funext i
  induction l generalizing a with
  | nil => exact i.elim0
  | cons b l ih =>
    simp only [List.length_cons, walk] at hal
    have hb : walk (a * x 0) l.length (fun i => x i.succ) = b :: l := (List.cons.inj hal).2
    have hb0 : a * x 0 = b := by
      cases l <;> simp_all [walk]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [steps, ← hb0]
    · rw [hb0] at hb
      have := ih b (fun i => x i.succ) hb i
      simpa [steps] using this

/-- Left translation of a list by the kernel does not change its generator. -/
theorem ofLists_translate (k : E) (hk : f k = 1) (e : E) (n : ℕ) (x : Fin n → E) (m : M) :
    ofLists f (single (walk (k * e) n x) m) = ofLists f (single (walk e n x) m) := by
  rw [ofLists_walk, ofLists_walk, map_mul, hk, one_mul]

/-- Left translation of a walk. -/
theorem map_mul_walk (k e : E) (n : ℕ) (x : Fin n → E) :
    (walk e n x).map (k * ·) = walk (k * e) n x := by
  induction n generalizing e with
  | zero => simp [walk]
  | succ n ih => simp [walk, ih, mul_assoc]

/-- Chains of lists that agree up to left translation by a kernel element. -/
theorem ofLists_mapDomain (k : E) (hk : f k = 1) (v : List E →₀ M) :
    ofLists f (Finsupp.mapDomain (List.map (k * ·)) v) = ofLists f v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [Finsupp.mapDomain_add, map_add, hu, hw]
  | single l m =>
    rw [Finsupp.mapDomain_single]
    rcases l with _ | ⟨a, l⟩
    · simp
    · obtain ⟨n, x, hx⟩ := exists_walk a l
      rw [← hx, map_mul_walk, ofLists_translate f k hk]

/-- The prism commutes with translations commuting with the map. -/
theorem listPrism_translate (r : E → E) (k : E) (hr : ∀ e, r (k * e) = k * r e) (l : List E)
    (m : M) :
    listPrism r (single (l.map (k * ·)) m) =
      Finsupp.mapDomain (List.map (k * ·)) (listPrism r (single l m)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hc : ∀ v : List E →₀ M, listCons (k * r a) (Finsupp.mapDomain (List.map (k * ·)) v) =
        Finsupp.mapDomain (List.map (k * ·)) (listCons (r a) v) := fun v => by
      change Finsupp.mapDomain _ (Finsupp.mapDomain _ v) =
        Finsupp.mapDomain _ (Finsupp.mapDomain _ v)
      rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
      rfl
    rw [List.map_cons, listPrism_cons, listPrism_cons, ih, hr, hc]
    let T : (List E →₀ M) →+ (List E →₀ M) :=
      Finsupp.mapDomain.addMonoidHom (List.map (k * ·))
    change _ - T (listCons (r a) _) = T _
    rw [map_sub]
    congr 1
    change _ = Finsupp.mapDomain (List.map (k * ·)) (single (r a :: a :: l) m)
    rw [Finsupp.mapDomain_single, List.map_cons, List.map_cons]

/-- Deleting inside a walk contracts two steps. -/
theorem eraseIdx_walk (a : E) (n : ℕ) (x : Fin (n + 1) → E) (k : Fin (n + 1)) :
    (walk a (n + 1) x).eraseIdx ((k : ℕ) + 1) = walk a n (k.contractNth (· * ·) x) := by
  induction n generalizing a with
  | zero =>
    obtain rfl : k = 0 := Fin.fin_one_eq_zero k
    simp [walk]
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [walk, Fin.val_zero, zero_add, List.eraseIdx_cons_succ, List.eraseIdx_cons_zero]
      rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
      simp only [Fin.castSucc_zero, mul_assoc]
      congr 2
    · simp only [Fin.val_succ]
      rw [walk, List.eraseIdx_cons_succ, ih]
      conv_rhs => rw [walk]
      congr 2
      funext i
      rcases lt_trichotomy (i : ℕ) k with h | h | h
      · rw [Fin.contractNth_apply_of_lt _ _ _ _ h,
          Fin.contractNth_apply_of_lt _ _ _ _ (by simpa)]
        simp
      · rw [Fin.contractNth_apply_of_eq _ _ _ _ h,
          Fin.contractNth_apply_of_eq _ _ _ _ (by simpa)]
        simp
      · rw [Fin.contractNth_apply_of_gt _ _ _ _ h,
          Fin.contractNth_apply_of_gt _ _ _ _ (by simpa)]

/-- The boundary of a walk maps to the boundary of its generator. -/
theorem ofLists_listD (v : List E →₀ M) :
    ofLists f (listD v) = (Chains (modCx (indAction (M := M) f))).d (ofLists f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single l m =>
    rcases l with _ | ⟨a, l⟩
    · rw [listD_nil, ofLists, Finsupp.liftAddHom_apply_single]
      simp [listGen]
    · obtain ⟨n, x, hx⟩ := exists_walk a l
      rw [← hx, ofLists_walk, listD_single, map_sum, length_walk]
      simp only [map_zsmul]
      clear hx
      rcases n with _ | n
      · rw [Ladder.tot_d_inc_zero, Finset.sum_range_one]
        simp [walk, ofLists, listGen]
      · rw [Ladder.tot_d_inc_succ, Finset.sum_range_succ']
        simp only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]
        rw [show (modCx (indAction (M := M) f)).X.d (single (f a) m) = 0 from rfl]
        simp only [Finsupp.single_zero, smul_zero, map_zero, zero_add]
        change _ = (chainsLadder (modCx (indAction (M := M) f))).inc n
          (bdry (modCx (indAction (M := M) f)) n (single x (single (f a) m)))
        rw [bdry_single, map_add, map_sum, indAction_single, map_inv, inv_inv, ← map_mul,
          add_comm]
        congr 1
        · simp only [walk, List.eraseIdx_cons_zero, pow_zero, one_smul]
          exact ofLists_walk f _ n _ m
        · rw [Finset.sum_range]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [eraseIdx_walk, ofLists_walk, ← map_zsmul]

/-! ### The retraction -/

/-- A section of `f` at the unit and elsewhere. -/
def sect (hf : Function.Surjective f) (γ : G) : E :=
  Function.surjInv hf γ * (Function.surjInv hf 1)⁻¹

/-- The section is a section. -/
theorem map_sect (hf : Function.Surjective f) (γ : G) : f (sect f hf γ) = γ := by
  rw [sect, map_mul, map_inv, Function.surjInv_eq hf, Function.surjInv_eq hf, inv_one, mul_one]

/-- The section of the unit. -/
theorem sect_one (hf : Function.Surjective f) : sect f hf 1 = 1 := mul_inv_cancel _

/-- The retraction onto the kernel as a map of elements. -/
def retract (hf : Function.Surjective f) (e : E) : E := e * (sect f hf (f e))⁻¹

/-- The retraction lands in the kernel. -/
theorem map_retract (hf : Function.Surjective f) (e : E) : f (retract f hf e) = 1 := by
  rw [retract, map_mul, map_inv, map_sect, mul_inv_cancel]

/-- The retraction commutes with the kernel. -/
theorem retract_mul (hf : Function.Surjective f) (k : E) (hk : f k = 1) (e : E) :
    retract f hf (k * e) = k * retract f hf e := by
  rw [retract, retract, map_mul, hk, one_mul, mul_assoc]

/-- Induced chains as lists of partial products from the section. -/
def toLists (hf : Function.Surjective f) :
    (Chains (modCx (indAction (M := M) f))).carrier →+ (List E →₀ M) :=
  DirectSum.toAddMonoid fun n => Finsupp.liftAddHom fun x => Finsupp.liftAddHom fun γ =>
    Finsupp.singleAddHom (walk (sect f hf γ) n x)

/-- The lists of a generator. -/
theorem toLists_inc (hf : Function.Surjective f) (n : ℕ) (x : Fin n → E) (γ : G) (m : M) :
    toLists f hf ((chainsLadder (modCx (indAction (M := M) f))).inc n
      (single x (single γ m))) = single (walk (sect f hf γ) n x) m := by
  rw [toLists, Ladder.inc]
  refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
  erw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
  rfl

/-- Additive maps on induced chains agree when they agree on generators. -/
theorem indChains_ext {N : Type} [AddCommGroup N]
    (F F' : (Chains (modCx (indAction (M := M) f))).carrier →+ N)
    (h : ∀ n x γ m, F ((chainsLadder (modCx (indAction (M := M) f))).inc n
      (single x (single γ m))) = F' ((chainsLadder (modCx (indAction (M := M) f))).inc n
      (single x (single γ m)))) (v : Chains (modCx (indAction (M := M) f))) : F v = F' v := by
  refine chains_ext F F' (fun n x w => ?_) v
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.single_add, map_add, ha, hb]
  | single γ m => exact h n x γ m

/-- The homotopy on induced chains. -/
def indPrism (hf : Function.Surjective f) :
    (Chains (modCx (indAction (M := M) f))).carrier →+
      (Chains (modCx (indAction (M := M) f))).carrier :=
  ((ofLists f).comp (listPrism (retract f hf))).comp (toLists f hf)

/-- The homotopy on lists descends to induced chains. -/
theorem ofLists_listPrism (hf : Function.Surjective f) (v : List E →₀ M) :
    ofLists f (listPrism (retract f hf) v) = indPrism f hf (ofLists f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single l m =>
    rcases l with _ | ⟨a, l⟩
    · simp [ofLists, listGen]
    · obtain ⟨n, x, hx⟩ := exists_walk a l
      rw [← hx, ofLists_walk, indPrism, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        toLists_inc]
      have hk : f (sect f hf (f a) * a⁻¹) = 1 := by
        rw [map_mul, map_inv, map_sect, mul_inv_cancel]
      rw [← ofLists_mapDomain f _ hk (listPrism (retract f hf) (single (walk a n x) m)),
        ← listPrism_translate _ _ (fun e => retract_mul f hf _ hk e), map_mul_walk,
        inv_mul_cancel_right]

/-- The steps of the retracted walk, in the kernel. -/
def retractSteps (hf : Function.Surjective f) (γ : G) (n : ℕ) (x : Fin n → E) : Fin n → f.ker :=
  match n, x with
  | 0, _ => Fin.elim0
  | n + 1, x => Fin.cons
      ⟨(retract f hf (sect f hf γ))⁻¹ * retract f hf (sect f hf γ * x 0), by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_retract, map_retract, inv_one, mul_one]⟩
      (retractSteps hf (γ * f (x 0)) n fun i => x i.succ)

/-- The retracted walk. -/
theorem map_retract_walk (hf : Function.Surjective f) (e : E) (n : ℕ) (x : Fin n → E) :
    (walk e n x).map (retract f hf) =
      walk (retract f hf e) n fun i => (retractSteps f hf (f e) n x i : E) := by
  induction n generalizing e with
  | zero => simp [walk]
  | succ n ih =>
    simp only [walk, List.map_cons, ih]
    congr 1
    have h0 : retract f hf e * (retractSteps f hf (f e) (n + 1) x 0 : E) =
        retract f hf (e * x 0) := by
      simp only [retractSteps, Fin.cons_zero]
      have h1 : retract f hf (sect f hf (f e)) = 1 := by
        rw [retract, map_sect, mul_inv_cancel]
      rw [h1, inv_one, one_mul, ← retract_mul f hf _ (map_retract f hf e)]
      congr 1
      rw [retract, ← mul_assoc, inv_mul_cancel_right]
    rw [h0]
    simp [retractSteps, map_mul]

/-- The retraction of induced chains onto the chains of the kernel. -/
def indRetract (hf : Function.Surjective f) :
    (Chains (modCx (indAction (M := M) f))).carrier →+
      (Chains (modCx (1 : f.ker →* AddMonoid.End M))).carrier :=
  DirectSum.toAddMonoid fun n => Finsupp.liftAddHom fun x => Finsupp.liftAddHom fun γ =>
    ((chainsLadder (modCx (1 : f.ker →* AddMonoid.End M))).inc n).comp
      (Finsupp.singleAddHom (retractSteps f hf γ n x))

/-- The retraction of a generator. -/
theorem indRetract_inc (hf : Function.Surjective f) (n : ℕ) (x : Fin n → E) (γ : G) (m : M) :
    indRetract f hf ((chainsLadder (modCx (indAction (M := M) f))).inc n
      (single x (single γ m))) =
    (chainsLadder (modCx (1 : f.ker →* AddMonoid.End M))).inc n
      (single (retractSteps f hf γ n x) m) := by
  rw [indRetract, Ladder.inc]
  refine (DirectSum.toAddMonoid_of _ _ _).trans ?_
  erw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
  rfl

/-- The homotopy identity. -/
theorem d_indPrism (hf : Function.Surjective f) (v : Chains (modCx (indAction (M := M) f))) :
    (Chains (modCx (indAction (M := M) f))).d (indPrism f hf v) +
        indPrism f hf ((Chains (modCx (indAction (M := M) f))).d v) +
      (kernelChains f M).f (indRetract f hf v) = v := by
  refine indChains_ext f
    ((Chains (modCx (indAction (M := M) f))).d.comp (indPrism f hf) +
      (indPrism f hf).comp (Chains (modCx (indAction (M := M) f))).d +
      (kernelChains f M).f.comp (indRetract f hf)) (AddMonoidHom.id _) (fun n x γ m => ?_) v
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  rw [indRetract_inc]
  have hw : (chainsLadder (modCx (indAction (M := M) f))).inc n (single x (single γ m)) =
      ofLists f (single (walk (sect f hf γ) n x) m) := by
    rw [ofLists_walk, map_sect]
  have h := congrArg (ofLists f) (listD_prism (retract f hf) (walk (sect f hf γ) n x) m)
  rw [map_add, map_sub, ofLists_listD, ofLists_listPrism, ofLists_listPrism, ofLists_listD,
    ← hw, map_retract_walk, ofLists_walk, map_retract, map_sect] at h
  rw [h]
  erw [chains_gen (kernelCoeff f M)]
  exact sub_add_cancel _ _

/-- The retraction fixes the kernel. -/
theorem indRetract_kernelChains (hf : Function.Surjective f)
    (v : Chains (modCx (1 : f.ker →* AddMonoid.End M))) :
    indRetract f hf ((kernelChains f M).f v) = v := by
  refine chains_ext ((indRetract f hf).comp (kernelChains f M).f) (AddMonoidHom.id _)
    (fun n g m => ?_) v
  rw [AddMonoidHom.comp_apply, chains_gen]
  erw [indRetract_inc]
  refine congrArg (fun y => (chainsLadder (modCx (1 : f.ker →* AddMonoid.End M))).inc n
    (single y m)) ?_
  clear v
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    have hg : f (g 0 : E) = 1 := MonoidHom.mem_ker.1 (g 0).2
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Subtype.ext ?_
      simp [retractSteps, retract, sect_one, hg]
    · simp only [retractSteps, Fin.cons_succ, Function.comp_apply, Subgroup.coe_subtype, hg,
        mul_one]
      exact congrFun (ih fun i => g i.succ) i

/-- **The chains of the kernel compute the induced chains.** -/
theorem kernelChains_qis (hf : Function.Surjective f) : Cx.Qis (kernelChains f M) := by
  refine Cx.Qis.mk (fun a ha b hb => ⟨indRetract f hf b, ?_⟩) fun b hb => ?_
  · have h1 := congrArg (Chains (modCx (indAction (M := M) f))).d (d_indPrism f hf b)
    have h2 := d_indPrism f hf ((Chains (modCx (indAction (M := M) f))).d b)
    rw [Cx.d_d, map_zero, add_zero] at h2
    rw [map_add, map_add, Cx.d_d, zero_add, ← (kernelChains f M).comm] at h1
    have h3 : (kernelChains f M).f ((Chains (modCx (1 : f.ker →* AddMonoid.End M))).d
        (indRetract f hf b)) =
        (kernelChains f M).f (indRetract f hf ((Chains (modCx (indAction (M := M) f))).d b)) :=
      add_left_cancel (h1.trans h2.symm)
    have h4 := congrArg (indRetract f hf) h3
    rw [indRetract_kernelChains, indRetract_kernelChains] at h4
    rw [h4, hb, indRetract_kernelChains]
  · refine ⟨indRetract f hf b, ?_, indPrism f hf b, ?_⟩
    · have h1 := congrArg (Chains (modCx (indAction (M := M) f))).d (d_indPrism f hf b)
      rw [hb, map_zero, add_zero, map_add, Cx.d_d, zero_add, ← (kernelChains f M).comm] at h1
      have h4 := congrArg (indRetract f hf) h1
      rwa [indRetract_kernelChains, map_zero] at h4
    · have h := d_indPrism f hf b
      rwa [hb, map_zero, add_zero, add_comm] at h

end StableMappingClass.Closing

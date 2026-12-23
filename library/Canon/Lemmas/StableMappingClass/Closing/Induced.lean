/-
Chains of a group induced along a homomorphism, and the comparison with the chains themselves.
-/
import Canon.Lemmas.StableMappingClass.Closing.Chains
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Induced chains

For `p : E →* G` and a `G`-module `M`, the complex `induced p μ` is the complex of chains of `E`
in the module `G →₀ M`, where `E` acts on the group from the right through `p` and trivially on
`M`, and `G` acts on both from the left.  If `p` is onto, it computes the homology of the kernel.
The chains of `G` with coefficients in it compute the chains of `E` with coefficients in `M`
(`collapse_qis`): this replaces the spectral sequence of the extension.
-/

noncomputable section

namespace StableMappingClass.Closing

open Finsupp

variable {E G : Type} [Group E] [Group G] {M : Type} [AddCommGroup M]

/-- A module as a complex with zero differential. -/
@[reducible]
def modCx (μ : G →* AddMonoid.End M) : GCx G where
  X := Cx.ofGroup M
  ρ := μ
  ρ_d g _ := map_zero (μ g)

/-- An intertwining map of modules as an equivariant map. -/
@[reducible]
def modHom {H : Type} [Group H] {N : Type} [AddCommGroup N] {f : G →* H}
    (μ : G →* AddMonoid.End M) (ν : H →* AddMonoid.End N) (F : M →+ N)
    (hF : ∀ g m, F (μ g m) = ν (f g) (F m)) : GHom f (modCx μ) (modCx ν) where
  hom := Cx.ofGroupHom F
  equivariant := hF

/-- Functions on `G` with `E` acting from the right through `p`. -/
def indAction (p : E →* G) : E →* AddMonoid.End (G →₀ M) where
  toFun e := Finsupp.mapDomain.addMonoidHom fun γ => γ * (p e)⁻¹
  map_one' := AddMonoidHom.ext fun x => by
    change Finsupp.mapDomain (fun γ => γ * (p 1)⁻¹) x = x
    simp only [map_one, inv_one, mul_one]
    exact Finsupp.mapDomain_id
  map_mul' a b := AddMonoidHom.ext fun x => by
    change Finsupp.mapDomain (fun γ => γ * (p (a * b))⁻¹) x =
      Finsupp.mapDomain (fun γ => γ * (p a)⁻¹) (Finsupp.mapDomain (fun γ => γ * (p b)⁻¹) x)
    rw [← Finsupp.mapDomain_comp]
    simp [Function.comp_def, mul_assoc]

/-- The value of the right action on a generator. -/
@[simp]
theorem indAction_single (p : E →* G) (e : E) (γ : G) (m : M) :
    indAction p e (single γ m) = single (γ * (p e)⁻¹) m :=
  Finsupp.mapDomain_single

/-- The map of functions on groups along a map of groups and a map of values. -/
def indMap {G' : Type} {M' : Type} [AddCommGroup M'] (f : G → G') (F : M →+ M') :
    (G →₀ M) →+ (G' →₀ M') :=
  Finsupp.liftAddHom fun γ => (Finsupp.singleAddHom (f γ)).comp F

omit [Group G] in
/-- The value of the map on a generator. -/
@[simp]
theorem indMap_single {G' : Type} {M' : Type} [AddCommGroup M'] (f : G → G') (F : M →+ M')
    (γ : G) (m : M) : indMap f F (single γ m) = single (f γ) (F m) := by
  simp [indMap]

omit [Group G] in
/-- The value of the map of an endomorphism on a generator. -/
@[simp]
theorem indMap_single_end {G' : Type} (f : G → G') (F : AddMonoid.End M) (γ : G) (m : M) :
    indMap f F (single γ m) = single (f γ) (F m) :=
  indMap_single f F γ m

/-- The sum of the values `γ⁻¹ m` of a function on `G`. -/
def untwistMap (μ : G →* AddMonoid.End M) : (G →₀ M) →+ M :=
  Finsupp.liftAddHom fun γ => μ γ⁻¹

/-- The value of the untwisting on a generator. -/
@[simp]
theorem untwistMap_single (μ : G →* AddMonoid.End M) (γ : G) (m : M) :
    untwistMap μ (single γ m) = μ γ⁻¹ m :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The action of a product on a value. -/
theorem end_apply_mul (μ : G →* AddMonoid.End M) (a b : G) (m : M) : μ a (μ b m) = μ (a * b) m :=
  (DFunLike.congr_fun (map_mul μ a b) m).symm

/-- The action of one on a value. -/
theorem end_apply_one (μ : G →* AddMonoid.End M) (m : M) : μ 1 m = m :=
  DFunLike.congr_fun (map_one μ) m

/-- Left translation by `g` as an equivariant map over `E`. -/
@[reducible]
def translate (p : E →* G) (μ : G →* AddMonoid.End M) (g : G) :
    GHom (MonoidHom.id E) (modCx (indAction (M := M) p)) (modCx (indAction (M := M) p)) :=
  modHom _ _ (indMap (fun γ => g * γ) (μ g)) fun e x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single γ m => simp [mul_assoc]

/-- The induced chains, with their action of `G`. -/
@[reducible]
def induced (p : E →* G) (μ : G →* AddMonoid.End M) : GCx G where
  X := Chains (modCx (indAction (M := M) p))
  ρ :=
    { toFun := fun g => (translate p μ g).chains.f
      map_one' := AddMonoidHom.ext fun x => by
        refine (chains_congr rfl (translate p μ 1) (GHom.id _) (fun v => ?_) x).trans
            (chains_id _ x)
        change indMap (fun γ => 1 * γ) (μ 1) v = v
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single γ m => simp
      map_mul' := fun g h => AddMonoidHom.ext fun x => by
        refine (chains_congr rfl (translate p μ (g * h)) ((translate p μ g).comp (translate p μ h))
          (fun v => ?_) x).trans (chains_comp _ _ x)
        change indMap (fun γ => g * h * γ) (μ (g * h)) v =
          indMap (fun γ => g * γ) (μ g) (indMap (fun γ => h * γ) (μ h) v)
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single γ m => simp [mul_assoc] }
  ρ_d g x := (translate p μ g).chains.comm x

/-- A square of groups and an intertwining map give a map of induced chains. -/
@[reducible]
def inducedMap {E' G' : Type} [Group E'] [Group G'] {M' : Type} [AddCommGroup M'] (p : E →* G)
    (p' : E' →* G') (fE : E →* E') (f : G →* G') (hp : ∀ e, p' (fE e) = f (p e))
    (μ : G →* AddMonoid.End M) (μ' : G' →* AddMonoid.End M') (F : M →+ M')
    (hF : ∀ g m, F (μ g m) = μ' (f g) (F m)) : GHom f (induced p μ) (induced p' μ') :=
  let base : GHom fE (modCx (indAction (M := M) p)) (modCx (indAction (M := M') p')) :=
    modHom _ _ (indMap f F) fun e x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single γ m => simp [hp]
  { hom := base.chains
    equivariant := fun g x => by
      change base.chains.f ((translate p μ g).chains.f x) =
        (translate p' μ' (f g)).chains.f (base.chains.f x)
      rw [← chains_comp, ← chains_comp]
      refine chains_congr (by ext; rfl) _ _ (fun v => ?_) x
      change indMap f F (indMap (fun γ => g * γ) (μ g) v) =
        indMap (fun γ => f g * γ) (μ' (f g)) (indMap f F v)
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single γ m => simp [hF] }

/-- The value `γ⁻¹ m` of a generator `(γ, m)`, as a map over `E`. -/
@[reducible]
def untwist (p : E →* G) (μ : G →* AddMonoid.End M) :
    GHom (MonoidHom.id E) (modCx (indAction (M := M) p)) (modCx (μ.comp p)) :=
  modHom _ _ (untwistMap μ) fun e x => by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single γ m => simp [mul_inv_rev]

/-- Untwisting is invariant under left translation. -/
theorem untwist_translate (p : E →* G) (μ : G →* AddMonoid.End M) (g : G)
    (x : (induced p μ).X) :
    (untwist p μ).chains.f ((translate p μ g).chains.f x) = (untwist p μ).chains.f x := by
  rw [← chains_comp]
  refine chains_congr rfl _ _ (fun v => ?_) x
  change untwistMap μ (indMap (fun γ => g * γ) (μ g) v) = untwistMap μ v
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single γ m =>
    rw [indMap_single_end, untwistMap_single, untwistMap_single, mul_inv_rev]
    exact (DFunLike.congr_fun (map_mul μ γ⁻¹ g⁻¹) (μ g m)).trans
      (congrArg _ ((DFunLike.congr_fun (map_mul μ g⁻¹ g) m).symm.trans (by simp)))

/-- The collapse of chains of `G` in induced chains onto chains of `E`. -/
def collapse (p : E →* G) (μ : G →* AddMonoid.End M) :
    Cx.Hom (Chains (induced p μ)) (Chains (modCx (μ.comp p))) :=
  (chainsLadder (induced p μ)).aug
    { f := Finsupp.liftAddHom fun _ => (untwist p μ).chains.f
      comm := fun x => by
        induction x using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | single g a => simp [(untwist p μ).chains.comm] }
    fun x => by
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb =>
        simp only [map_add] at ha hb ⊢
        rw [ha, hb, add_zero]
      | single g a =>
        change Finsupp.liftAddHom (fun _ : Fin 0 → G => (untwist p μ).chains.f)
          (bdry (induced p μ) 0 (single g a)) = 0
        rw [bdry_single, map_add, map_sum, Finsupp.liftAddHom_apply_single,
          Fin.sum_univ_one, map_zsmul, Finsupp.liftAddHom_apply_single]
        change (untwist p μ).chains.f ((translate p μ (g 0)⁻¹).chains.f a) + _ = 0
        rw [untwist_translate]
        simp

/-- Cutting a totalisation off below level `n`. -/
def truncBelow (L : Ladder) (n : ℕ) : L.tot →+ L.tot :=
  DirectSum.toAddMonoid fun p => if p < n then L.inc p else 0

/-- Cutting off on a level. -/
theorem truncBelow_inc (L : Ladder) (n p : ℕ) (v : L.V p) :
    truncBelow L n (L.inc p v) = if p < n then L.inc p v else 0 := by
  rw [truncBelow, Ladder.inc, DirectSum.toAddMonoid_of]
  split_ifs <;> rfl

/-- The smaller of two cuts wins. -/
theorem truncBelow_truncBelow (L : Ladder) {n m : ℕ} (h : n ≤ m) (x : L.tot) :
    truncBelow L m (truncBelow L n x) = truncBelow L n x := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of p v =>
    change truncBelow L m (truncBelow L n (L.inc p v)) = truncBelow L n (L.inc p v)
    rw [truncBelow_inc]
    split_ifs with hp
    · rw [truncBelow_inc, if_pos (hp.trans_le h)]
    · simp

/-- The levels of the chains in a module have zero differential. -/
theorem modCx_chains_d {A : Type} [Group A] {N : Type} [AddCommGroup N]
    (ν : A →* AddMonoid.End N) (q : ℕ) (w : (chainsLadder (modCx ν)).V q) :
    ((chainsLadder (modCx ν)).V q).d w = 0 :=
  Finsupp.ext fun _ => rfl

/-- Every element is left fixed by some cut. -/
theorem exists_truncBelow_eq (L : Ladder) (x : L.tot) : ∃ n, truncBelow L n x = x := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨max n m, ?_⟩
    rw [map_add, ← hn, ← hm, truncBelow_truncBelow L (le_max_left n m),
      truncBelow_truncBelow L (le_max_right n m)]
  | of p v => exact ⟨p + 1, (truncBelow_inc L _ p v).trans (if_pos p.lt_succ_self)⟩

/-- Between levels with zero differential the differential lowers the cut. -/
theorem truncBelow_d (L : Ladder) (h : ∀ p (v : L.V p), (L.V p).d v = 0) {n p : ℕ} (hp : p ≤ n)
    (v : L.V p) : truncBelow L n (L.tot.d (L.inc p v)) = L.tot.d (L.inc p v) := by
  rcases p with _ | p
  · rw [L.tot_d_inc_zero, h, map_zero, map_zero]
  · rw [L.tot_d_inc_succ, h, smul_zero, map_zero, zero_add, truncBelow_inc,
      if_pos (by omega)]

variable (p : E →* G) (μ : G →* AddMonoid.End M)

/-- The element `(x, γ, m)` of induced chains. -/
def indGen (b : ℕ) (x : Fin b → E) (γ : G) : M →+ (induced p μ).X :=
  ((chainsLadder (modCx (indAction (M := M) p))).inc b).comp
    ((Finsupp.singleAddHom x).comp (Finsupp.singleAddHom γ))

/-- Additive maps on induced chains agree when they agree on generators. -/
theorem induced_ext {N : Type} [AddCommGroup N] (F F' : (induced p μ).X.carrier →+ N)
    (h : ∀ b x γ m, F (indGen p μ b x γ m) = F' (indGen p μ b x γ m)) (v : (induced p μ).X) :
    F v = F' v := by
  induction v using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of b v =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | single x w =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => simp only [Finsupp.single_add, map_add, ha, hc]
      | single γ m => exact h b x γ m

/-- Left translation on a generator. -/
theorem translate_indGen (g : G) (b : ℕ) (x : Fin b → E) (γ : G) (m : M) :
    (induced p μ).ρ g (indGen p μ b x γ m) = indGen p μ b x (g * γ) (μ g m) := by
  change (translate p μ g).chains.f _ = _
  rw [GHom.chains, indGen, AddMonoidHom.comp_apply, Ladder.Hom.tot_inc]
  simp [indGen, Function.comp_def]

/-- Untwisting on a generator. -/
theorem untwist_indGen (b : ℕ) (x : Fin b → E) (γ : G) (m : M) :
    (untwist p μ).chains.f (indGen p μ b x γ m) =
      (chainsLadder (modCx (μ.comp p))).inc b (Finsupp.single x (μ γ⁻¹ m)) := by
  rw [GHom.chains, indGen, AddMonoidHom.comp_apply, Ladder.Hom.tot_inc]
  simp

/-- The cut of a generator. -/
theorem truncBelow_indGen (n b : ℕ) (x : Fin b → E) (γ : G) (m : M) :
    truncBelow (chainsLadder (modCx (indAction (M := M) p))) n (indGen p μ b x γ m) =
      if b < n then indGen p μ b x γ m else 0 :=
  truncBelow_inc _ n b _

/-- The contraction: prepend `γ⁻¹` and take `γ` to one. -/
def prepend (j : ℕ) (g : Fin j → G) :
    (induced p μ).X.carrier →+ ((Fin (j + 1) → G) →₀ (induced p μ).X.carrier) :=
  DirectSum.toAddMonoid fun b => Finsupp.liftAddHom fun x => Finsupp.liftAddHom fun γ =>
    (Finsupp.singleAddHom (Fin.cons γ⁻¹ g)).comp ((indGen p μ b x 1).comp (μ γ⁻¹))

/-- The contraction on a generator. -/
theorem prepend_indGen (j : ℕ) (g : Fin j → G) (b : ℕ) (x : Fin b → E) (γ : G) (m : M) :
    prepend p μ j g (indGen p μ b x γ m) =
      Finsupp.single (Fin.cons γ⁻¹ g) (indGen p μ b x 1 (μ γ⁻¹ m)) := by
  simp only [prepend, indGen, Ladder.inc, AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of,
    Finsupp.singleAddHom_apply]
  erw [Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
  rfl

/-- The contraction on chains of `G`. -/
def contract : (Chains (induced p μ)).carrier →+ (Chains (induced p μ)).carrier :=
  DirectSum.toAddMonoid fun j =>
    ((chainsLadder (induced p μ)).inc (j + 1)).comp (Finsupp.liftAddHom fun g => prepend p μ j g)

/-- The contraction on one degree. -/
theorem contract_inc (j : ℕ) (g : Fin j → G) (v : (induced p μ).X) :
    contract p μ ((chainsLadder (induced p μ)).inc j (Finsupp.single g v)) =
      (chainsLadder (induced p μ)).inc (j + 1) (prepend p μ j g v) := by
  simp only [contract, Ladder.inc, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
    Finsupp.liftAddHom_apply_single]

/-- The section of the collapse. -/
def spread : (Chains (modCx (μ.comp p))).carrier →+ (Chains (induced p μ)).carrier :=
  DirectSum.toAddMonoid fun b => Finsupp.liftAddHom fun x =>
    (((chainsLadder (induced p μ)).inc 0).comp (Finsupp.singleAddHom default)).comp
      (indGen p μ b x 1)

/-- The section on a generator. -/
theorem spread_inc (b : ℕ) (x : Fin b → E) (m : M) :
    spread p μ ((chainsLadder (modCx (μ.comp p))).inc b (Finsupp.single x m)) =
      (chainsLadder (induced p μ)).inc 0 (Finsupp.single default (indGen p μ b x 1 m)) := by
  simp only [spread, Ladder.inc, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
    Finsupp.liftAddHom_apply_single]
  simp

/-- In positive degree the contraction is a contraction of the boundary. -/
theorem bdry_prepend_succ (j : ℕ) (g : Fin (j + 1) → G) (v : (induced p μ).X) :
    bdry (induced p μ) (j + 1) (prepend p μ (j + 1) g v) +
      Finsupp.liftAddHom (fun g => prepend p μ j g)
        (bdry (induced p μ) j (Finsupp.single g v)) = Finsupp.single g v := by
  refine induced_ext p μ ((bdry (induced p μ) (j + 1)).comp (prepend p μ (j + 1) g) +
    (Finsupp.liftAddHom fun g => prepend p μ j g).comp
      ((bdry (induced p μ) j).comp (Finsupp.singleAddHom g)))
    (Finsupp.singleAddHom g) (fun b x γ m => ?_) v
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply]
  rw [prepend_indGen, bdry_single, bdry_single, translate_indGen, map_add,
    Finsupp.liftAddHom_apply_single, translate_indGen, prepend_indGen, map_sum,
    Fin.sum_univ_succ (n := j + 1)]
  have h0 : (0 : Fin (j + 2)).contractNth (· * ·) (Fin.cons γ⁻¹ g) =
      Fin.cons (γ⁻¹ * g 0) (fun i => g i.succ) := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp)]
      simp
    · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp)]
      simp
  have hs : ∀ k : Fin (j + 1), k.succ.contractNth (· * ·) (Fin.cons γ⁻¹ g) =
      Fin.cons γ⁻¹ (k.contractNth (· * ·) g) := by
    intro k
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp)]
      simp
    · rcases lt_trichotomy (i : ℕ) k with h | h | h
      · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simpa), Fin.cons_succ,
          Fin.contractNth_apply_of_lt _ _ _ _ h]
        simp
      · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simpa), Fin.cons_succ, Fin.cons_succ,
          Fin.contractNth_apply_of_eq _ _ _ _ h]
        simp
      · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simpa), Fin.cons_succ, Fin.cons_succ,
          Fin.contractNth_apply_of_gt _ _ _ _ h]
  have hμ : μ (γ⁻¹ * g 0) (μ (g 0)⁻¹ m) = μ γ⁻¹ m := by
    rw [end_apply_mul, mul_assoc, mul_inv_cancel, mul_one]
  have hγ : μ γ (μ γ⁻¹ m) = m := by rw [end_apply_mul, mul_inv_cancel, end_apply_one]
  simp only [Fin.cons_zero, Fin.cons_succ, inv_inv, mul_one, hγ, mul_inv_rev, Fin.val_zero,
    zero_add, pow_one, neg_smul, one_smul, Fin.val_succ, h0, hs, hμ, map_zsmul,
    Finsupp.liftAddHom_apply_single]
  have hp : ∀ k : Fin (j + 1), prepend p μ j (k.contractNth (· * ·) g) (indGen p μ b x γ m) =
      Finsupp.single (Fin.cons γ⁻¹ (k.contractNth (· * ·) g))
        (indGen p μ b x 1 (μ γ⁻¹ m)) := fun k => prepend_indGen p μ j _ b x γ m
  erw [Finset.sum_congr rfl fun (k : Fin (j + 1)) _ =>
      congrArg (fun w => ((-1 : ℤ) ^ ((k : ℕ) + 1)) • w) (hp k)]
  simp only [pow_succ _ (_ + 1), mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
  abel

/-- In degree zero the contraction and the collapse give the identity. -/
theorem bdry_prepend_zero (g : Fin 0 → G) (v : (induced p μ).X) :
    (chainsLadder (induced p μ)).inc 0 (bdry (induced p μ) 0 (prepend p μ 0 g v)) +
      spread p μ ((untwist p μ).chains.f v) =
        (chainsLadder (induced p μ)).inc 0 (Finsupp.single g v) := by
  refine induced_ext p μ ((((chainsLadder (induced p μ)).inc 0).comp
      ((bdry (induced p μ) 0).comp (prepend p μ 0 g))) + (spread p μ).comp (untwist p μ).chains.f)
    (((chainsLadder (induced p μ)).inc 0).comp (Finsupp.singleAddHom g)) (fun b x γ m => ?_) v
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply]
  rw [prepend_indGen, bdry_single, translate_indGen, untwist_indGen, spread_inc,
    Fin.sum_univ_one]
  have hγ : μ γ (μ γ⁻¹ m) = m := by rw [end_apply_mul, mul_inv_cancel, end_apply_one]
  rw [Subsingleton.elim g default, Subsingleton.elim (fun i : Fin 0 => _) (default : Fin 0 → G),
    Subsingleton.elim (Fin.contractNth _ _ _) (default : Fin 0 → G)]
  simp only [Fin.cons_zero, inv_inv, mul_one, hγ, Fin.val_zero, zero_add, pow_one, neg_smul,
    one_smul, map_add, map_neg]
  abel

/-- The cut of the chains of `G` by the degree in `E`. -/
def truncChains (n : ℕ) : (Chains (induced p μ)).carrier →+ (Chains (induced p μ)).carrier :=
  DirectSum.toAddMonoid fun j => ((chainsLadder (induced p μ)).inc j).comp
    (Finsupp.mapRange.addMonoidHom (truncBelow (chainsLadder (modCx (indAction (M := M) p))) n))

/-- The cut on one degree. -/
theorem truncChains_inc (n j : ℕ) (g : Fin j → G) (v : (induced p μ).X) :
    truncChains p μ n ((chainsLadder (induced p μ)).inc j (Finsupp.single g v)) =
      (chainsLadder (induced p μ)).inc j
        (Finsupp.single g (truncBelow (chainsLadder (modCx (indAction (M := M) p))) n v)) := by
  simp only [truncChains, Ladder.inc, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply,
    Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single]

/-- Additive maps on the chains of `G` agree when they agree on generators. -/
theorem chains_induced_ext {N : Type} [AddCommGroup N]
    (F F' : (Chains (induced p μ)).carrier →+ N)
    (h : ∀ j g b x γ m, F ((chainsLadder (induced p μ)).inc j
      (Finsupp.single g (indGen p μ b x γ m))) = F' ((chainsLadder (induced p μ)).inc j
      (Finsupp.single g (indGen p μ b x γ m)))) (a : (Chains (induced p μ))) : F a = F' a := by
  induction a using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of j v =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | single g w =>
      exact induced_ext p μ (F.comp (((chainsLadder (induced p μ)).inc j).comp
        (Finsupp.singleAddHom g))) (F'.comp (((chainsLadder (induced p μ)).inc j).comp
        (Finsupp.singleAddHom g))) (h j g) w

/-- The contraction commutes with the cuts. -/
theorem truncChains_contract (n : ℕ) (a : Chains (induced p μ)) :
    truncChains p μ n (contract p μ a) = contract p μ (truncChains p μ n a) := by
  refine chains_induced_ext p μ ((truncChains p μ n).comp (contract p μ))
    ((contract p μ).comp (truncChains p μ n)) (fun j g b x γ m => ?_) a
  simp only [AddMonoidHom.comp_apply]
  rw [contract_inc, prepend_indGen, truncChains_inc, truncChains_inc, truncBelow_indGen,
    truncBelow_indGen]
  split_ifs with h
  · rw [contract_inc, prepend_indGen]
  · simp

/-- The boundary commutes with coefficientwise cuts on a generator fixed by them. -/
theorem truncChains_inc_of_eq (n j : ℕ) (g : Fin j → G) (v : (induced p μ).X)
    (hv : truncBelow (chainsLadder (modCx (indAction (M := M) p))) n v = v) :
    truncChains p μ n ((chainsLadder (induced p μ)).inc j (Finsupp.single g v)) =
      (chainsLadder (induced p μ)).inc j (Finsupp.single g v) := by
  rw [truncChains_inc, hv]

/-- The section carries a cut element to a cut element. -/
theorem truncChains_spread (n : ℕ) (c : Chains (modCx (μ.comp p))) :
    truncChains p μ n (spread p μ c) = spread p μ (truncBelow _ n c) := by
  induction c using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | of b v =>
    change truncChains p μ n (spread p μ ((chainsLadder (modCx (μ.comp p))).inc b v)) =
      spread p μ (truncBelow _ n ((chainsLadder (modCx (μ.comp p))).inc b v))
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a c ha hc => simp only [map_add, ha, hc]
    | single x m =>
      rw [truncBelow_inc, spread_inc, truncChains_inc, truncBelow_indGen]
      split_ifs with h
      · rw [spread_inc]
      · simp

/-- The collapse of a generator. -/
theorem collapse_inc (j : ℕ) (g : Fin j → G) (v : (induced p μ).X) :
    (collapse p μ).f ((chainsLadder (induced p μ)).inc j (Finsupp.single g v)) =
      if j = 0 then (untwist p μ).chains.f v else 0 := by
  rcases j with _ | j
  · rw [collapse, Ladder.aug_inc_zero, if_pos rfl]
    exact Finsupp.liftAddHom_apply_single _ _ _
  · rw [collapse, Ladder.aug_inc_succ, if_neg j.succ_ne_zero]

/-- The smaller of two cuts of the chains of `G` wins. -/
theorem truncChains_truncChains {n k : ℕ} (h : n ≤ k) (a : Chains (induced p μ)) :
    truncChains p μ k (truncChains p μ n a) = truncChains p μ n a := by
  refine chains_induced_ext p μ ((truncChains p μ k).comp (truncChains p μ n))
    (truncChains p μ n) (fun j g b x γ m => ?_) a
  simp only [AddMonoidHom.comp_apply]
  rw [truncChains_inc, truncChains_inc, truncBelow_truncBelow _ h]

/-- Every chain of `G` is left fixed by some cut. -/
theorem exists_truncChains_eq (a : Chains (induced p μ)) : ∃ n, truncChains p μ n a = a := by
  induction a using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add u v hu hv =>
    obtain ⟨n, hn⟩ := hu
    obtain ⟨k, hk⟩ := hv
    refine ⟨max n k, ?_⟩
    rw [map_add, ← hn, ← hk, truncChains_truncChains p μ (le_max_left n k),
      truncChains_truncChains p μ (le_max_right n k)]
  | of j v =>
    induction v using Finsupp.induction_linear with
    | zero => exact ⟨0, by simp⟩
    | add u v hu hv =>
      obtain ⟨n, hn⟩ := hu
      obtain ⟨k, hk⟩ := hv
      refine ⟨max n k, ?_⟩
      rw [map_add, map_add, ← hn, ← hk, truncChains_truncChains p μ (le_max_left n k),
        truncChains_truncChains p μ (le_max_right n k)]
    | single g w =>
      obtain ⟨n, hn⟩ := exists_truncBelow_eq (chainsLadder (modCx (indAction (M := M) p))) w
      exact ⟨n, truncChains_inc_of_eq p μ n j g w hn⟩

/-- The defect of the contraction on a generator lies one cut lower. -/
theorem truncChains_defect (n j : ℕ) (g : Fin j → G) (b : ℕ) (x : Fin b → E) (γ : G) (m : M)
    (hb : b ≤ n) :
    let a := (chainsLadder (induced p μ)).inc j (Finsupp.single g (indGen p μ b x γ m))
    let r := a - ((Chains (induced p μ)).d (contract p μ a) +
      contract p μ ((Chains (induced p μ)).d a) + spread p μ ((collapse p μ).f a))
    truncChains p μ n r = r := by
  intro a r
  -- the differential of the coefficients lowers the cut
  set δ := (induced p μ).X.d with hδ
  have hlow : ∀ γ' m', truncBelow (chainsLadder (modCx (indAction (M := M) p))) n
      (δ (indGen p μ b x γ' m')) = δ (indGen p μ b x γ' m') := fun γ' m' =>
    truncBelow_d _ (modCx_chains_d _) hb _
  -- the two terms that change the degree in `E`
  have hpre : ∀ (s : ℤ) (i : ℕ) (g' : Fin i → G), truncChains p μ n
      (contract p μ ((chainsLadder (induced p μ)).inc i
        (s • Finsupp.single g' (δ (indGen p μ b x γ m))))) =
      contract p μ ((chainsLadder (induced p μ)).inc i
        (s • Finsupp.single g' (δ (indGen p μ b x γ m)))) := fun s i g' => by
    rw [truncChains_contract, map_zsmul, map_zsmul, truncChains_inc_of_eq p μ n _ _ _ (hlow _ _)]
  have hh : ∀ (s : ℤ), truncChains p μ n ((chainsLadder (induced p μ)).inc (j + 1)
      (s • Finsupp.single (Fin.cons γ⁻¹ g) (δ (indGen p μ b x 1 (μ γ⁻¹ m))))) =
      (chainsLadder (induced p μ)).inc (j + 1)
      (s • Finsupp.single (Fin.cons γ⁻¹ g) (δ (indGen p μ b x 1 (μ γ⁻¹ m)))) := fun s => by
    rw [map_zsmul, map_zsmul, truncChains_inc_of_eq p μ n _ _ _ (hlow _ _)]
  suffices hr : r = -((chainsLadder (induced p μ)).inc (j + 1)
      (((-1 : ℤ) ^ (j + 1)) • Finsupp.single (Fin.cons γ⁻¹ g) (δ (indGen p μ b x 1 (μ γ⁻¹ m)))) +
      contract p μ ((chainsLadder (induced p μ)).inc j
        (((-1 : ℤ) ^ j) • Finsupp.single g (δ (indGen p μ b x γ m))))) by
    rw [hr, map_neg, map_add, hh, hpre]
  simp only [r, a]
  rw [contract_inc, prepend_indGen]
  rcases j with _ | j
  · have hd : (Chains (induced p μ)).d ((chainsLadder (induced p μ)).inc 0
        (Finsupp.single g (indGen p μ b x γ m))) =
        (chainsLadder (induced p μ)).inc 0 (Finsupp.single g (δ (indGen p μ b x γ m))) := by
      rw [Ladder.tot_d_inc_zero]
      simp [hδ]
    have hp := bdry_prepend_zero p μ g (indGen p μ b x γ m)
    rw [prepend_indGen] at hp
    rw [hd, collapse_inc, if_pos rfl, Ladder.tot_d_inc_succ, map_zsmul]
    simp only [hδ, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, pow_zero, one_smul]
    rw [← hp, map_zsmul]
    simp only [pow_one, neg_smul, one_smul, zero_add]
    abel
  · have hd : (Chains (induced p μ)).d ((chainsLadder (induced p μ)).inc (j + 1)
        (Finsupp.single g (indGen p μ b x γ m))) =
        (chainsLadder (induced p μ)).inc (j + 1)
          (((-1 : ℤ) ^ (j + 1)) • Finsupp.single g (δ (indGen p μ b x γ m))) +
        (chainsLadder (induced p μ)).inc j
          (bdry (induced p μ) j (Finsupp.single g (indGen p μ b x γ m))) := by
      rw [Ladder.tot_d_inc_succ]
      simp [hδ]
    have hp := bdry_prepend_succ p μ j g (indGen p μ b x γ m)
    rw [prepend_indGen] at hp
    have hc : contract p μ ((chainsLadder (induced p μ)).inc j
        (bdry (induced p μ) j (Finsupp.single g (indGen p μ b x γ m)))) =
        (chainsLadder (induced p μ)).inc (j + 1) (Finsupp.liftAddHom (fun g => prepend p μ j g)
          (bdry (induced p μ) j (Finsupp.single g (indGen p μ b x γ m)))) := by
      simp only [contract, Ladder.inc, DirectSum.toAddMonoid_of, AddMonoidHom.comp_apply]
    rw [hd, map_add, hc, collapse_inc, if_neg j.succ_ne_zero, map_zero, add_zero,
      Ladder.tot_d_inc_succ]
    nth_rw 1 [← hp]
    simp only [hδ, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single, map_add]
    abel

/-- **The chains of `G` in induced chains compute the chains of `E`.** -/
theorem collapse_qis : Cx.Qis (collapse p μ) := by
  let D := chainsLadder (modCx (indAction (M := M) p))
  let T : ℕ → ((Chains (induced p μ)).carrier × (Chains (modCx (μ.comp p))).carrier →+
      (Chains (induced p μ)).carrier × (Chains (modCx (μ.comp p))).carrier) := fun n =>
    (truncChains p μ n).prodMap (truncBelow _ n)
  let H : (Chains (induced p μ)).carrier × (Chains (modCx (μ.comp p))).carrier →+
      (Chains (induced p μ)).carrier × (Chains (modCx (μ.comp p))).carrier :=
    (AddMonoidHom.inl _ _).comp ((spread p μ).comp (AddMonoidHom.snd _ _) -
      (contract p μ).comp (AddMonoidHom.fst _ _))
  have hcs : ∀ c, (collapse p μ).f (spread p μ c) = c := fun c => by
    induction c using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | of b v =>
      change (collapse p μ).f (spread p μ ((chainsLadder (modCx (μ.comp p))).inc b v)) = _
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add a c ha hc => simp only [map_add, ha, hc]
      | single x m =>
        rw [spread_inc, collapse_inc, if_pos rfl, untwist_indGen, inv_one, end_apply_one]
        rfl
  have hcc : ∀ a, (collapse p μ).f (contract p μ a) = 0 := fun a => by
    refine chains_induced_ext p μ ((collapse p μ).f.comp (contract p μ)) 0
      (fun j g b x γ m => ?_) a
    rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, contract_inc, prepend_indGen,
        collapse_inc, if_neg j.succ_ne_zero]
  let R : ((Chains (induced p μ)).carrier × (Chains (modCx (μ.comp p))).carrier →+
      (Chains (induced p μ)).carrier) :=
    (AddMonoidHom.id _ - ((Chains (induced p μ)).d.comp (contract p μ) +
      (contract p μ).comp (Chains (induced p μ)).d +
      (spread p μ).comp (collapse p μ).f)).comp (AddMonoidHom.fst _ _) +
    ((Chains (induced p μ)).d.comp (spread p μ) -
      (spread p μ).comp (Chains (modCx (μ.comp p))).d).comp (AddMonoidHom.snd _ _)
  have hR : ∀ z, z - ((Cx.cone (collapse p μ)).d (H z) + H ((Cx.cone (collapse p μ)).d z)) =
      (R z, 0) := fun z => by
    obtain ⟨a, c⟩ := z
    refine Prod.ext ?_ ?_ <;>
      simp [H, R, hcs, hcc, map_add, map_sub]
    abel
  refine Cx.acyclic_of_contraction_filtered (A := Cx.cone (collapse p μ)) H
    (fun n => (T n).eqLocus (AddMonoidHom.id _)) (fun z => ?_) (fun z hz => ?_)
    fun n z hz => ?_
  · obtain ⟨a, c⟩ := z
    obtain ⟨n, hn⟩ := exists_truncChains_eq p μ a
    obtain ⟨k, hk⟩ := exists_truncBelow_eq (chainsLadder (modCx (μ.comp p))) c
    refine ⟨max n k, Prod.ext ?_ ?_⟩
    · change truncChains p μ (max n k) a = a
      rw [← hn, truncChains_truncChains p μ (le_max_left n k)]
    · change truncBelow _ (max n k) c = c
      rw [← hk, truncBelow_truncBelow _ (le_max_right n k)]
  · have h0 : z = 0 := by
      rw [← (show T 0 z = z from hz)]
      refine Prod.ext ?_ ?_
      · change truncChains p μ 0 z.1 = 0
        refine chains_induced_ext p μ (truncChains p μ 0) 0 (fun j g b x γ m => ?_) z.1
        rw [truncChains_inc, truncBelow_indGen, if_neg b.not_lt_zero]
        simp
      · change truncBelow _ 0 z.2 = 0
        induction z.2 using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => simp only [map_add, hu, hv, add_zero]
        | of q v => exact (truncBelow_inc _ 0 q v).trans (if_neg q.not_lt_zero)
    rw [h0]; simp only [map_zero, add_zero]
  · change T n _ = _
    rw [hR, ← (show T (n + 1) z = z from hz)]
    obtain ⟨a, c⟩ := z
    refine Prod.ext ?_ (map_zero (truncBelow (chainsLadder (modCx (μ.comp p))) n))
    change truncChains p μ n (R (truncChains p μ (n + 1) a, truncBelow _ (n + 1) c)) = _
    have ha : truncChains p μ n (R (truncChains p μ (n + 1) a, 0)) =
        R (truncChains p μ (n + 1) a, 0) := by
      refine chains_induced_ext p μ
        (((truncChains p μ n).comp R).comp ((AddMonoidHom.inl _ _).comp (truncChains p μ (n + 1))))
        (R.comp ((AddMonoidHom.inl _ _).comp (truncChains p μ (n + 1))))
        (fun j g b x γ m => ?_) a
      simp only [AddMonoidHom.comp_apply]
      rw [truncChains_inc, truncBelow_indGen]
      split_ifs with hb
      · simpa [R] using truncChains_defect p μ n j g b x γ m (by omega)
      · simp only [Finsupp.single_zero, map_zero]
    have hc : truncChains p μ n (R (0, truncBelow _ (n + 1) c)) =
        R (0, truncBelow _ (n + 1) c) := by
      clear hz ha
      let P : (Chains (modCx (μ.comp p))).carrier →+ (Chains (induced p μ)).carrier :=
        R.comp (AddMonoidHom.inr _ _)
      change truncChains p μ n (P (truncBelow _ (n + 1) c)) = P (truncBelow _ (n + 1) c)
      induction c using DirectSum.induction_on with
      | zero => simp only [map_zero]
      | add u v hu hv => simp only [map_add, hu, hv]
      | of b v =>
        change truncChains p μ n (P (truncBelow _ (n + 1)
          ((chainsLadder (modCx (μ.comp p))).inc b v))) =
            P (truncBelow _ (n + 1) ((chainsLadder (modCx (μ.comp p))).inc b v))
        rw [truncBelow_inc]
        split_ifs with hb
        · induction v using Finsupp.induction_linear with
          | zero => simp only [map_zero]
          | add u v hu hv => simp only [map_add, hu, hv]
          | single x m =>
            have hz := modCx_chains_d (μ.comp p)
            have h1 := truncBelow_d _ hz (n := n) (p := b) (by omega)
              (Finsupp.single x m : (chainsLadder (modCx (μ.comp p))).V b)
            have h2 : ∀ γ' m', truncBelow D n ((induced p μ).X.d (indGen p μ b x γ' m')) =
                (induced p μ).X.d (indGen p μ b x γ' m') := fun γ' m' =>
              truncBelow_d _ (modCx_chains_d _) (by omega) _
            simp only [P, R, AddMonoidHom.inr_apply, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
              AddMonoidHom.comp_apply, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, map_zero,
              zero_add, map_sub]
            rw [truncChains_spread, h1, spread_inc, Ladder.tot_d_inc_zero,
              Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
              truncChains_inc_of_eq p μ n _ _ _ (h2 _ _)]
        · simp
    rw [show ((truncChains p μ (n + 1) a, truncBelow _ (n + 1) c) :
      (Chains (induced p μ)).carrier × (Chains (modCx (μ.comp p))).carrier) =
        (truncChains p μ (n + 1) a, 0) + (0, truncBelow _ (n + 1) c) by simp, map_add, map_add,
      ha, hc, ← map_add]
    simp [T]

end StableMappingClass.Closing

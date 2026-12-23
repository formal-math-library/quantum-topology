/-
Slant products on the cohomology of a product of two groups.
-/
import Canon.Lemmas.StableMappingClass.Kappa.FiniteIndex
import Canon.Lemmas.EilenbergMacLane.Comparison

/-!
# Slant products and the injectivity half of the Künneth formula

The shuffle of a tuple of `A` and a tuple of `B` is defined by recursion in the bar resolution of
`A × B`.  Pairing it with a cycle of `A` is a map of cochain complexes, and takes the product of
normalised cocycles to the value of the first times the second.  Over a field a finite family of
independent classes has cycles dual to it, so a vanishing sum of cross products has vanishing
coefficients.

## Main definitions

* `StableMappingClass.ListBar.shuffle`: the shuffle.

## Main results

* `StableMappingClass.ListBar.boundary_shuffle`: the shuffle is a chain map.
* `StableMappingClass.exists_dual_cycle`: cycles dual to independent classes.
* `StableMappingClass.eq_zero_of_crossProduct_sum`: the coefficients of a vanishing sum of cross
  products vanish.
* `StableMappingClass.map_trivialCup_of_hom`: naturality of the cup product.
-/

open Finsupp groupCohomology CategoryTheory EilenbergMacLane

universe u

noncomputable section

namespace StableMappingClass

variable {k : Type u} [CommRing k] {A B : Type u} [Group A] [Group B]

/-- **Naturality** of the cup product in homomorphisms of groups. -/
theorem map_trivialCup_of_hom (f : A →* B) {p q : ℕ}
    (a : groupCohomology (Rep.trivial k B k) p) (b : groupCohomology (Rep.trivial k B k) q) :
    groupCohomology.map (A := Rep.trivial k B k) (B := Rep.trivial k A k) f (𝟙 _) (p + q)
        (trivialCup p q a b) =
      trivialCup p q
        (groupCohomology.map (A := Rep.trivial k B k) (B := Rep.trivial k A k) f (𝟙 _) p a)
        (groupCohomology.map (A := Rep.trivial k B k) (B := Rep.trivial k A k) f (𝟙 _) q b) := by
  induction a using groupCohomology_induction_on with
  | h z =>
  induction b using groupCohomology_induction_on with
  | h w =>
  have e : ∀ (n : ℕ) (t : cocycles (Rep.trivial k B k) n),
      groupCohomology.map (A := Rep.trivial k B k) (B := Rep.trivial k A k) f (𝟙 _) n (π _ n t) =
        π (Rep.trivial k A k) n
          (cocyclesMap (A := Rep.trivial k B k) (B := Rep.trivial k A k) f (𝟙 _) n t) :=
    fun n t => ConcreteCategory.congr_hom
      (π_map (A := Rep.trivial k B k) (B := Rep.trivial k A k) f (𝟙 _) n) t
  rw [trivialCup_π_cocycles, e, e, e, trivialCup_π_cocycles]
  congr 1
  refine (ModuleCat.mono_iff_injective (iCocycles _ (p + q))).1 inferInstance (funext fun x => ?_)
  refine (iCocycles_restrict f _ x).trans ?_
  rw [iCocycles_cocycleMul, iCocycles_cocycleMul]
  exact congrArg₂ (· * ·) (iCocycles_restrict f z _).symm (iCocycles_restrict f w _).symm

namespace ListBar

variable {G H : Type u} [Group G] [Group H]

/-- The map of chains of a homomorphism. -/
def mapChain (f : G →* H) : Chain k G →ₗ[k] Chain k H :=
  lmapDomain k k fun b => (f b.1, b.2.map f)

/-- The boundary of the image of a list. -/
theorem faces_map (f : G →* H) (w : List G) :
    faces (w.map f) = mapChain f (faces (k := k) w) := by
  induction w with
  | nil => simp [faces]
  | cons g w ih =>
    have hcone : ∀ v : Chain k G,
        mapChain f (cone (translate g v)) = cone (translate (f g) (mapChain f v)) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' hv hv' => simp [hv, hv']
      | single b r => obtain ⟨γ, u⟩ := b; simp [mapChain]
    simp only [List.map_cons, faces, List.map_eq_nil_iff, map_sub, hcone, ih,
      apply_ite (mapChain (k := k) f), map_zero]
    simp [mapChain, base]

/-- The shuffle of two lists. -/
def shuffle : List A → List B → Chain k (A × B)
  | [], y => single (1, y.map (MonoidHom.inr A B)) 1
  | a :: x, [] => single (1, (a :: x).map (MonoidHom.inl A B)) 1
  | a :: x, b :: y => cone (translate (a, 1) (shuffle x (b :: y))) +
      (-1 : k) ^ (x.length + 1) • cone (translate (1, b) (shuffle (a :: x) y))

/-- The extension of the shuffle to chains in the first argument. -/
def shuffleLeft (y : List B) : Chain k A →ₗ[k] Chain k (A × B) :=
  linearCombination k fun c => translate (c.1, 1) (shuffle c.2 y)

/-- The extension of the shuffle to chains in the second argument. -/
def shuffleRight (x : List A) : Chain k B →ₗ[k] Chain k (A × B) :=
  linearCombination k fun c => translate (1, c.1) (shuffle x c.2)

/-- The augmentation of a shuffle. -/
theorem aug_shuffle (x : List A) (y : List B) :
    aug (shuffle (k := k) x y) = if x = [] ∧ y = [] then 1 else 0 := by
  cases x <;> cases y <;> simp [shuffle]

/-- The shuffle with the empty list in the second argument. -/
theorem shuffle_nil_right (x : List A) :
    shuffle (k := k) x ([] : List B) = single (1, x.map (MonoidHom.inl A B)) 1 := by
  cases x <;> simp [shuffle]

/-- The shuffle of a chain put in front in the first argument. -/
theorem shuffleLeft_cone_faces (a : A) (x : List A) (b : B) (y : List B) :
    shuffleLeft (b :: y) (cone (translate a (faces (k := k) x))) =
      cone (translate (a, 1) (shuffleLeft (b :: y) (faces x))) +
        (-1 : k) ^ x.length •
          cone (translate (1, b) (shuffleLeft y (cone (translate a (faces x))))) := by
  simp only [shuffleLeft, linearCombination_cone_translate]
  rw [linearCombination_faces_congr (F' := fun c => cone (translate (a, 1)
    (translate (c.1, 1) (shuffle c.2 (b :: y)))) + (-1 : k) ^ x.length •
      cone (translate (1, b) (translate ((1 : A), (1 : B)) (shuffle (a * c.1 :: c.2) y))))]
  · simp only [linearCombination_apply, map_finsuppSum, map_smul, smul_add,
      smul_comm _ ((-1 : k) ^ _),
      Finsupp.sum_add, Finsupp.smul_sum]
  · intro γ v hv
    simp only [translate_translate, Prod.mk_mul_mk, mul_one, Prod.mk_one_one,
      translate_one, shuffle, hv]

/-- The shuffle of a chain put in front in the second argument. -/
theorem shuffleRight_cone_translate (a : A) (x : List A) (b : B) (v : Chain k B) :
    shuffleRight (a :: x) (cone (translate b v)) =
      cone (translate (a, 1) (shuffleRight x (cone (translate b v)))) +
        (-1 : k) ^ (x.length + 1) • cone (translate (1, b) (shuffleRight (a :: x) v)) := by
  simp only [shuffleRight, linearCombination_cone_translate]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v v' hv hv' => simp only [map_add, hv, hv', smul_add]; abel
  | single c r =>
    obtain ⟨γ, u⟩ := c
    simp [shuffle, translate_translate, smul_comm r, ← Prod.one_eq_mk]

/-- **The shuffle is a chain map.** -/
theorem boundary_shuffle (x : List A) (y : List B) :
    boundary (shuffle (k := k) x y) =
      shuffleLeft y (faces x) + (-1 : k) ^ x.length • shuffleRight x (faces y) := by
  induction x generalizing y with
  | nil =>
    rw [shuffle, boundary_single, one_smul, translate_one, faces_map, List.length_nil, pow_zero,
      one_smul, faces, map_zero, zero_add]
    simp only [mapChain, shuffleRight, shuffle, lmapDomain_apply, linearCombination_apply,
      translate_single, mapDomain]
    simp
  | cons a x ihx =>
    induction y with
    | nil =>
      rw [shuffle, boundary_single, one_smul, translate_one, faces_map]
      simp only [mapChain, shuffleLeft, shuffle_nil_right, lmapDomain_apply,
        linearCombination_apply, translate_single, mapDomain, faces.eq_1, map_zero, smul_zero,
        add_zero]
      simp
    | cons b y ihy =>
      have hg : ∀ (v : List B) (c : A) (u : List A),
          shuffleLeft v (single (c, u) (1 : k)) = translate (c, 1) (shuffle u v) :=
        fun v c u => (linearCombination_single _ _ _).trans (one_smul _ _)
      have hr : ∀ (v : List A) (c : B) (u : List B),
          shuffleRight v (single (c, u) (1 : k)) = translate (1, c) (shuffle v u) :=
        fun v c u => (linearCombination_single _ _ _).trans (one_smul _ _)
      have hbaseL : ∀ v : List B, shuffleLeft v (if x = [] then base k A else 0) =
          if x = [] then shuffle ([] : List A) v else 0 := fun v => by
        split_ifs <;> simp [base, shuffleLeft, ← Prod.one_eq_mk]
      have hbaseR : ∀ u : List A, shuffleRight u (if y = [] then base k B else 0) =
          if y = [] then shuffle u ([] : List B) else 0 := fun u => by
        split_ifs <;> simp [base, shuffleRight, ← Prod.one_eq_mk]
      have hcomm : ∀ v : Chain k (A × B),
          translate (1, b) (translate (a, 1) v) = translate (a, 1) (translate (1, b) v) :=
        fun v => by simp [translate_translate]
      rw [shuffle, map_add, map_smul, boundary_cone, boundary_cone, boundary_translate,
        boundary_translate, ihx, ihy, aug_translate, aug_translate, aug_shuffle, aug_shuffle]
      simp only [faces, List.length_cons, map_sub, map_add, map_smul, hg, hr, hbaseL, hbaseR,
        shuffleLeft_cone_faces, shuffleRight_cone_translate, List.cons_ne_nil, false_and,
        and_false, if_false, zero_smul, sub_zero, smul_sub, smul_add, smul_smul]
      simp only [hcomm]
      have hs : (-1 : k) ^ (x.length + 1) * (-1) ^ (x.length + 1) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; simp
      by_cases hx : x = [] <;> by_cases hy : y = []
      all_goals
        simp only [hx, hy, if_true, if_false, shuffle_nil_right, shuffle, map_zero, smul_zero,
          sub_zero, hs, one_smul, translate_single, cone_single, List.map_cons, List.map_nil,
          List.length_nil, MonoidHom.inl_apply, MonoidHom.inr_apply, mul_one]
        simp only [pow_succ, mul_neg, mul_one, neg_smul, one_smul, pow_zero]
        abel

/-- The product of a function of lists of `A` and one of lists of `B`. -/
def mulList (P : ℕ) (F : List A → k) (F' : List B → k) (w : List (A × B)) : k :=
  F ((w.take P).map Prod.fst) * F' ((w.drop P).map Prod.snd)

/-- The value on a contracted translate of a shuffle. -/
theorem evalList_cone_translate_shuffle (F : List (A × B) → k) (g : A × B) :
    ∀ (x : List A) (y : List B),
      evalList F (cone (translate g (shuffle x y))) =
        evalList (fun w => F (g :: w)) (shuffle (k := k) x y)
  | [], y => by simp [shuffle]
  | a :: x, [] => by simp [shuffle]
  | a :: x, b :: y => by
    have h : ∀ v : Chain k (A × B), evalList F (cone (translate g (cone v))) =
        evalList (fun w => F (g :: w)) (cone v) := fun v => by
      induction v using Finsupp.induction_linear with
      | zero => simp
      | add v v' hv hv' => simp [hv, hv']
      | single c r => obtain ⟨γ, u⟩ := c; simp
    rw [shuffle, ← map_smul cone, ← map_add cone, h]

/-- **The product on a shuffle**: for functions vanishing on lists with an entry one, the first
supported in one length, the product of the values. -/
theorem evalList_mulList_shuffle (x : List A) :
    ∀ (y : List B) (P : ℕ) (F : List A → k) (F' : List B → k),
      (∀ u : List A, (1 : A) ∈ u ∨ u.length ≠ P → F u = 0) →
      (∀ v : List B, (1 : B) ∈ v → F' v = 0) →
      evalList (mulList P F F') (shuffle x y) = F x * F' y := by
  induction x with
  | nil =>
    intro y P F F' hF hF'
    rw [shuffle, evalList_single, one_mul, mulList]
    cases P with
    | zero => simp [List.map_map, Function.comp_def]
    | succ P =>
      rw [hF [] (Or.inr (by simp))]
      cases y with
      | nil => simp [hF [] (Or.inr (by simp))]
      | cons b y => simp [hF _ (Or.inl (List.mem_cons_self ..))]
  | cons a x ihx =>
    intro y
    induction y with
    | nil =>
      intro P F F' hF hF'
      rw [shuffle, evalList_single, one_mul, mulList]
      rcases lt_trichotomy (a :: x).length P with hlt | heq | hgt
      · rw [hF (a :: x) (Or.inr hlt.ne), hF _ (Or.inr ?_)]
        · simp
        · simp only [List.length_map, List.length_take] at hlt ⊢
          omega
      · rw [← heq, List.take_of_length_le (by simp), List.drop_of_length_le (by simp)]
        simp [List.map_map, Function.comp_def]
      · rw [hF (a :: x) (Or.inr hgt.ne'), hF' _ ?_]
        · simp
        · rw [← List.map_drop, List.map_map]
          have hne : (a :: x).drop P ≠ [] := fun h0 => by
            have := congrArg List.length h0
            simp only [List.length_drop, List.length_nil] at this
            omega
          obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ hne
          exact List.mem_map.2 ⟨c, hc, rfl⟩
    | cons b y ihy =>
      intro P F F' hF hF'
      rw [shuffle, map_add, map_smul, evalList_cone_translate_shuffle,
        evalList_cone_translate_shuffle]
      cases P with
      | zero =>
        have hx : F (a :: x) = 0 := hF _ (Or.inr (by simp))
        have h1 : (fun w : List (A × B) => mulList 0 F F' ((a, 1) :: w)) =
            mulList 0 (fun _ => (0 : k)) F' := funext fun w => by
          simp [mulList, hF' _ (List.mem_cons_self ..)]
        have h2 : (fun w : List (A × B) => mulList 0 F F' ((1, b) :: w)) =
            mulList 0 F fun v => F' (b :: v) := funext fun w => by simp [mulList]
        rw [h1, h2, ihy 0 F _ hF (fun v hv => hF' _ (List.mem_cons_of_mem _ hv)),
          ihx _ 0 _ F' (fun _ _ => rfl) hF']
        simp [hx]
      | succ P =>
        have h1 : (fun w : List (A × B) => mulList (P + 1) F F' ((a, 1) :: w)) =
            mulList P (fun u => F (a :: u)) F' := funext fun w => by simp [mulList]
        have h2 : (fun w : List (A × B) => mulList (P + 1) F F' ((1, b) :: w)) =
            fun _ => (0 : k) := funext fun w => by
          simp [mulList, hF _ (Or.inl (List.mem_cons_self ..))]
        rw [h1, h2, ihx _ P _ F' (fun u hu => hF _ (hu.imp (List.mem_cons_of_mem _)
          (fun h => by simpa using h))) hF']
        simp [evalList, linearCombination_apply]

end ListBar

open ListBar

/-- The boundary of a chain of tuples, with the coefficients of the group forgotten. -/
def tupleBoundary (p : ℕ) : ((Fin p → A) →₀ k) →ₗ[k] (List A →₀ k) :=
  linearCombination k fun x => lmapDomain k k Prod.snd (faces (List.ofFn x))

/-- Functions of lists pair to zero with the boundary of a cycle. -/
theorem sum_evalList_faces_eq_zero {p : ℕ} {c : (Fin p → A) →₀ k} (hc : tupleBoundary p c = 0)
    (F : List A → k) : linearCombination k (fun x => evalList F (faces (List.ofFn x))) c = 0 := by
  suffices h : linearCombination k (fun x => evalList F (faces (List.ofFn x))) c =
      linearCombination k F (tupleBoundary p c) by rw [h, hc, map_zero]
  clear hc
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add d d' hd hd' => simp [hd, hd']
  | single x r =>
    simp [tupleBoundary, evalList, linearCombination_mapDomain, Function.comp_def]

/-- **Dual cycles**: over a field, independent classes have cycles dual to them. -/
theorem exists_dual_cycle {k : Type u} [Field k] {p : ℕ} {ι : Type*} [Finite ι]
    [DecidableEq ι] (a : ι → cocycles (Rep.trivial k A k) p)
    (ha : LinearIndependent k fun i => π (Rep.trivial k A k) p (a i)) (j : ι) :
    ∃ c : (Fin p → A) →₀ k, tupleBoundary p c = 0 ∧
      ∀ i, linearCombination k (iCocycles (Rep.trivial k A k) p (a i)) c =
        if i = j then 1 else 0 := by
  have := Fintype.ofFinite ι
  set E : ((Fin p → A) →₀ k) →ₗ[k] ι → k :=
    LinearMap.pi fun i => linearCombination k (iCocycles (Rep.trivial k A k) p (a i)) with hE
  suffices hsurj : Submodule.map E (LinearMap.ker (tupleBoundary p)) = ⊤ by
    obtain ⟨c, hc, hv⟩ : (fun i => if i = j then (1 : k) else 0) ∈
        Submodule.map E (LinearMap.ker (tupleBoundary p)) := hsurj ▸ Submodule.mem_top
    exact ⟨c, hc, fun i => congrFun hv i⟩
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set T := tupleBoundary (k := k) (A := A) p with hT
  obtain ⟨L, hL'⟩ := LinearMap.exists_extend ((Submodule.liftQ _ (φ.comp E)
    (fun c hc => hφ ⟨c, hc, rfl⟩ : LinearMap.ker T ≤ LinearMap.ker (φ.comp E))) ∘ₗ
      T.quotKerEquivRange.symm.toLinearMap)
  have hL : L.comp T = φ.comp E := LinearMap.ext fun v => by
    refine (LinearMap.congr_fun hL' (LinearMap.rangeRestrict T v)).trans ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe,
      show LinearMap.rangeRestrict T v = ⟨T v, LinearMap.mem_range_self T v⟩ from rfl,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  set coef : ι → k := fun i => φ (Pi.single i 1) with hcoef
  set f : List A → k := fun u => L (single u 1) with hf
  have hval : ∀ x : Fin p → A,
      ∑ i, coef i * iCocycles (Rep.trivial k A k) p (a i) x =
        evalList f (faces (List.ofFn x)) := fun x => by
    have h1 : evalList f (faces (List.ofFn x)) = L (tupleBoundary p (single x 1)) := by
      have h2 : ∀ v : Chain k A, evalList f v = L (lmapDomain k k Prod.snd v) := fun v => by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v v' hv hv' => simp [hv, hv', mapDomain_add]
        | single b r =>
          obtain ⟨γ, u⟩ := b
          rw [evalList_single, lmapDomain_apply, mapDomain_single, ← smul_single_one u r, map_smul,
            smul_eq_mul, hf]
      simp [tupleBoundary, h2]
    rw [h1, ← LinearMap.comp_apply, hL, LinearMap.comp_apply]
    conv_rhs => rw [pi_eq_sum_univ' (E (single x 1))]
    simp [hE, hcoef, mul_comm]
  have hzero : ∑ i, coef i • π (Rep.trivial k A k) p (a i) = 0 := by
    simp only [← map_smul, ← map_sum]
    rw [← map_zero (π (Rep.trivial k A k) p).hom]
    cases p with
    | zero =>
      congr 1
      refine (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance (funext fun x => ?_)
      rw [map_sum, Finset.sum_apply, map_zero]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hval]
      simp [faces]
      rfl
    | succ p =>
      refine π_eq_of_sub_eq_d (fun y => f (List.ofFn y)) (funext fun x => ?_)
      rw [map_zero, sub_zero, map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      rw [hval, evalList_faces_ofFn]
  have hall := Fintype.linearIndependent_iff.1 ha coef hzero
  refine hφ0 (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
  simpa [hcoef] using hall i

/-- The slant by a cycle of the shuffles. -/
def slantCochain {p : ℕ} (c : (Fin p → A) →₀ k) (F : List (A × B) → k) (v : List B) : k :=
  linearCombination k (fun x => evalList F (shuffle (List.ofFn x) v)) c

/-- **The slant commutes with the differentials** up to a sign. -/
theorem slantCochain_faces {p : ℕ} {c : (Fin p → A) →₀ k} (hc : tupleBoundary p c = 0)
    (F : List (A × B) → k) (y : List B) :
    slantCochain c (fun w => evalList F (faces w)) y =
      (-1 : k) ^ p * evalList (slantCochain c F) (faces y) := by
  have hl : ∀ (v : List B) (d : Chain k A),
      evalList F (shuffleLeft v d) = evalList (fun u => evalList F (shuffle u v)) d := fun v d => by
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d d' hd hd' => simp [hd, hd']
    | single b r => obtain ⟨γ, u⟩ := b; simp [shuffleLeft]
  have hr : ∀ (u : List A) (d : Chain k B),
      evalList F (shuffleRight u d) = evalList (fun v => evalList F (shuffle u v)) d :=
    fun u d => by
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add d d' hd hd' => simp [hd, hd']
    | single b r => obtain ⟨γ, v⟩ := b; simp [shuffleRight]
  have hx : ∀ x : Fin p → A, evalList (fun w => evalList F (faces w)) (shuffle (List.ofFn x) y) =
      evalList (fun u => evalList F (shuffle u y)) (faces (List.ofFn x)) +
        (-1 : k) ^ p * evalList (fun v => evalList F (shuffle (List.ofFn x) v)) (faces y) :=
    fun x => by
      rw [← evalList_extendEquivariant, ← boundary, boundary_shuffle, map_add, map_smul, hl, hr,
        List.length_ofFn, smul_eq_mul]
  have hsum : ∀ c' : (Fin p → A) →₀ k, slantCochain c' (fun w => evalList F (faces w)) y =
      linearCombination k
          (fun x => evalList (fun u => evalList F (shuffle u y)) (faces (List.ofFn x))) c' +
        (-1 : k) ^ p * evalList (slantCochain c' F) (faces y) := fun c' => by
    induction c' using Finsupp.induction_linear with
    | zero => simp [slantCochain, evalList, linearCombination_apply]
    | add d d' hd hd' =>
      have hadd : slantCochain (d + d') F = slantCochain d F + slantCochain d' F :=
        funext fun v => map_add _ _ _
      have hev : ∀ (Φ Ψ : List B → k) (v : Chain k B),
          evalList (Φ + Ψ) v = evalList Φ v + evalList Ψ v := fun Φ Ψ v => by
        simp [evalList, linearCombination_apply, mul_add, Finsupp.sum_add]
      rw [hadd, hev, map_add, mul_add]
      simp only [slantCochain, map_add] at hd hd' ⊢
      rw [hd, hd']
      abel
    | single x r =>
      have hev : evalList (slantCochain (single x r) F) (faces y) =
          r * evalList (fun v => evalList F (shuffle (List.ofFn x) v)) (faces y) := by
        simp [slantCochain, evalList, linearCombination_apply, Finsupp.mul_sum, mul_left_comm]
      rw [hev]
      simp only [slantCochain, linearCombination_single, smul_eq_mul, hx x]
      ring
  rw [hsum, sum_evalList_faces_eq_zero hc, zero_add]

/-- The slant of a cocycle of class zero has class zero. -/
theorem π_slant_eq_zero {p q n : ℕ} (h : p + q = n) {c : (Fin p → A) →₀ k}
    (hc : tupleBoundary p c = 0) {w : cocycles (Rep.trivial k (A × B) k) n}
    (hw : π (Rep.trivial k (A × B) k) n w = 0) (z : cocycles (Rep.trivial k B k) q)
    (hz : ∀ y, iCocycles (Rep.trivial k B k) q z y =
      slantCochain c (listCochain (iCocycles (Rep.trivial k (A × B) k) n w)) (List.ofFn y)) :
    π (Rep.trivial k B k) q z = 0 := by
  cases n with
  | zero =>
    obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
    obtain ⟨e, rfl⟩ := (TrivialCup.π_eq_zero_iff _).1 hw
    have h0 : iCocycles (Rep.trivial k (A × B) k) 0
        (toCocycles (Rep.trivial k (A × B) k) _ 0 e) = (0 : (Fin 0 → A × B) → k) :=
      (ConcreteCategory.congr_hom ((inhomogeneousCochains
        (Rep.trivial k (A × B) k)).toCycles_i ((ComplexShape.up ℕ).prev 0) 0) e).trans (by
          rw [HomologicalComplex.shape _ _ _ (by simp)]
          rfl)
    rw [← map_zero (π (Rep.trivial k B k) 0).hom]
    congr 1
    refine (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance (funext fun y => ?_)
    rw [hz, map_zero, h0]
    simp [slantCochain, listCochain, evalList, linearCombination_apply]
    rfl
  | succ m =>
    rw [TrivialCup.π_eq_zero_iff, CochainComplex.prev_nat_succ] at hw
    obtain ⟨e, rfl⟩ := hw
    have he : listCochain (iCocycles (Rep.trivial k (A × B) k) (m + 1)
        (toCocycles (Rep.trivial k (A × B) k) m (m + 1) e)) =
          fun u => evalList (listCochain e) (faces u) := by
      funext u
      rw [evalList_faces_listCochain]
      refine congrArg (fun f => listCochain f u) ?_
      refine (ConcreteCategory.congr_hom ((inhomogeneousCochains
        (Rep.trivial k (A × B) k)).toCycles_i m (m + 1)) e).trans ?_
      rw [inhomogeneousCochains.d_def]
    rw [← map_zero (π (Rep.trivial k B k) q).hom]
    cases q with
    | zero =>
      congr 1
      refine (ModuleCat.mono_iff_injective (iCocycles _ 0)).1 inferInstance (funext fun y => ?_)
      rw [hz, he, slantCochain_faces hc, map_zero]
      simp [faces]
      rfl
    | succ q =>
      refine π_eq_of_sub_eq_d
        (fun y => (-1 : k) ^ p * slantCochain c (listCochain e) (List.ofFn y)) (funext fun y => ?_)
      rw [map_zero, sub_zero, hz, he, slantCochain_faces hc, ← evalList_faces_ofFn
        (fun v => (-1 : k) ^ p * slantCochain c (listCochain e) v)]
      simp [evalList, linearCombination_apply, Finsupp.mul_sum, mul_left_comm]

/-- A cocycle of the product of two groups with the values of a cross product of cocycles. -/
theorem exists_crossProduct {P Q n : ℕ} (h : P + Q = n) (a : cocycles (Rep.trivial k A k) P)
    (b : cocycles (Rep.trivial k B k) Q) :
    ∃ u : cocycles (Rep.trivial k (A × B) k) n,
      iCocycles (Rep.trivial k (A × B) k) n u = TrivialCup.mulAt h
          (fun x => iCocycles (Rep.trivial k A k) P a (Prod.fst ∘ x))
          (fun x => iCocycles (Rep.trivial k B k) Q b (Prod.snd ∘ x)) ∧
        ∀ (a' : cocycles (Rep.trivial k A k) P) (b' : cocycles (Rep.trivial k B k) Q),
          π (Rep.trivial k A k) P a' = π (Rep.trivial k A k) P a →
          π (Rep.trivial k B k) Q b' = π (Rep.trivial k B k) Q b →
          ∀ u' : cocycles (Rep.trivial k (A × B) k) n,
            iCocycles (Rep.trivial k (A × B) k) n u' = TrivialCup.mulAt h
                (fun x => iCocycles (Rep.trivial k A k) P a' (Prod.fst ∘ x))
                (fun x => iCocycles (Rep.trivial k B k) Q b' (Prod.snd ∘ x)) →
              π (Rep.trivial k (A × B) k) n u' = π (Rep.trivial k (A × B) k) n u := by
  subst h
  set mA := cocyclesMap (A := Rep.trivial k A k) (B := Rep.trivial k (A × B) k)
    (MonoidHom.fst A B) (𝟙 _) P with hmA
  set mB := cocyclesMap (A := Rep.trivial k B k) (B := Rep.trivial k (A × B) k)
    (MonoidHom.snd A B) (𝟙 _) Q with hmB
  have hval : ∀ a₀ b₀, iCocycles (Rep.trivial k (A × B) k) (P + Q) (cocycleMul (mA a₀) (mB b₀)) =
      TrivialCup.mulAt rfl (fun x => iCocycles (Rep.trivial k A k) P a₀ (Prod.fst ∘ x))
        (fun x => iCocycles (Rep.trivial k B k) Q b₀ (Prod.snd ∘ x)) := fun a₀ b₀ => by
    rw [iCocycles_cocycleMul]
    exact funext fun x => congrArg₂ (· * ·) (iCocycles_restrict _ a₀ _) (iCocycles_restrict _ b₀ _)
  refine ⟨cocycleMul (mA a) (mB b), hval a b, fun a' b' ha hb u' hu' => ?_⟩
  rw [show u' = cocycleMul (mA a') (mB b') from
    (ModuleCat.mono_iff_injective (iCocycles _ (P + Q))).1 inferInstance
      (hu'.trans (hval a' b').symm), ← trivialCup_π_cocycles, ← trivialCup_π_cocycles]
  refine congrArg₂ (fun s t => trivialCup P Q s t) ?_ ?_
  · have e := fun t => ConcreteCategory.congr_hom (π_map (A := Rep.trivial k A k)
      (B := Rep.trivial k (A × B) k) (MonoidHom.fst A B) (𝟙 _) P) t
    exact ((e a').symm.trans (congrArg (groupCohomology.map (A := Rep.trivial k A k)
      (B := Rep.trivial k (A × B) k) (MonoidHom.fst A B) (𝟙 _) P) ha)).trans (e a)
  · have e := fun t => ConcreteCategory.congr_hom (π_map (A := Rep.trivial k B k)
      (B := Rep.trivial k (A × B) k) (MonoidHom.snd A B) (𝟙 _) Q) t
    exact ((e b').symm.trans (congrArg (groupCohomology.map (A := Rep.trivial k B k)
      (B := Rep.trivial k (A × B) k) (MonoidHom.snd A B) (𝟙 _) Q) hb)).trans (e b)

omit [Group A] [Group B] in
/-- The product of two normalised cocycles as a function of lists. -/
theorem listCochain_mulAt {P Q n : ℕ} (h : P + Q = n) (f : (Fin P → A) → k)
    (g : (Fin Q → B) → k) :
    listCochain (TrivialCup.mulAt h (fun x : Fin P → A × B => f (Prod.fst ∘ x))
        (fun x => g (Prod.snd ∘ x))) = mulList P (listCochain f) (listCochain g) := by
  funext w
  simp only [listCochain, mulList, List.length_map, List.length_take, List.length_drop]
  by_cases hw : w.length = n
  · rw [dif_pos hw, dif_pos (by omega), dif_pos (by omega)]
    simp only [TrivialCup.mulAt, Function.comp_def, List.get_eq_getElem, List.getElem_map,
      List.getElem_take, List.getElem_drop, Fin.val_cast]
  · rw [dif_neg hw]
    split_ifs <;> first | omega | simp

/-- **The injectivity half of the Künneth formula**: in a sum of cross products of class zero the
coefficients of independent classes of one degree, the other terms being of other degrees, have
class zero. -/
theorem eq_zero_of_crossProduct_sum {k : Type u} [Field k] {p q n : ℕ} (h : p + q = n)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (a : ι → cocycles (Rep.trivial k A k) p)
    (b : ι → cocycles (Rep.trivial k B k) q)
    (ha : LinearIndependent k fun i => π (Rep.trivial k A k) p (a i))
    (P Q : κ → ℕ) (hn : ∀ j, P j + Q j = n) (hP : ∀ j, P j ≠ p)
    (a' : ∀ j, cocycles (Rep.trivial k A k) (P j)) (b' : ∀ j, cocycles (Rep.trivial k B k) (Q j))
    (w : cocycles (Rep.trivial k (A × B) k) n)
    (hw : iCocycles (Rep.trivial k (A × B) k) n w =
      (∑ i, TrivialCup.mulAt h (fun x => iCocycles (Rep.trivial k A k) p (a i) (Prod.fst ∘ x))
          fun x => iCocycles (Rep.trivial k B k) q (b i) (Prod.snd ∘ x)) +
        ∑ j, TrivialCup.mulAt (hn j)
          (fun x => iCocycles (Rep.trivial k A k) (P j) (a' j) (Prod.fst ∘ x))
          fun x => iCocycles (Rep.trivial k B k) (Q j) (b' j) (Prod.snd ∘ x))
    (hπ : π (Rep.trivial k (A × B) k) n w = 0) (i₀ : ι) :
    π (Rep.trivial k B k) q (b i₀) = 0 := by
  classical
  choose a₁ ha₁ hna using fun i => exists_normalised (a i)
  choose b₁ hb₁ hnb using fun i => exists_normalised (b i)
  choose a₂ ha₂ hna₂ using fun j => exists_normalised (a' j)
  choose b₂ hb₂ hnb₂ using fun j => exists_normalised (b' j)
  choose u hu huu using fun i => exists_crossProduct h (a i) (b i)
  choose u₁ hu₁ _ using fun i => exists_crossProduct h (a₁ i) (b₁ i)
  choose v hv hvv using fun j => exists_crossProduct (hn j) (a' j) (b' j)
  choose v₁ hv₁ _ using fun j => exists_crossProduct (hn j) (a₂ j) (b₂ j)
  obtain ⟨w₁, hw₁, hπ₁⟩ : ∃ w₁ : cocycles (Rep.trivial k (A × B) k) n,
      w₁ = (∑ i, u₁ i) + ∑ j, v₁ j ∧ π (Rep.trivial k (A × B) k) n w₁ = 0 := by
    refine ⟨_, rfl, ?_⟩
    have hsum : w = (∑ i, u i) + ∑ j, v j := by
      apply (ModuleCat.mono_iff_injective (iCocycles _ n)).1 inferInstance
      rw [hw, map_add, map_sum, map_sum]
      simp only [hu, hv]
    rw [← hπ, hsum, map_add, map_add, map_sum, map_sum, map_sum, map_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => huu i _ _ (ha₁ i) (hb₁ i) _ (hu₁ i))
      (Finset.sum_congr rfl fun j _ => hvv j _ _ (ha₂ j) (hb₂ j) _ (hv₁ j))
  obtain ⟨c, hc, hdual⟩ := exists_dual_cycle a₁ (by simpa only [ha₁] using ha) i₀
  rw [← hb₁ i₀]
  refine π_slant_eq_zero h hc hπ₁ _ fun y => ?_
  have hnorm : ∀ {G : Type u} [Group G] {m : ℕ} (f : (Fin m → G) → k),
      (∀ x, (∃ i, x i = 1) → f x = 0) → ∀ l : List G, (1 : G) ∈ l → listCochain f l = 0 :=
    fun f hf l hl => by
      rw [listCochain]
      split_ifs with hlen
      · obtain ⟨r, hr⟩ := List.get_of_mem hl
        exact hf _ ⟨r.cast hlen, by simpa using hr⟩
      · rfl
  have hval : ∀ x : Fin p → A,
      evalList (listCochain (iCocycles (Rep.trivial k (A × B) k) n w₁))
        (shuffle (List.ofFn x) (List.ofFn y)) =
      ∑ i, iCocycles (Rep.trivial k A k) p (a₁ i) x *
        iCocycles (Rep.trivial k B k) q (b₁ i) y := fun x => by
    have hterm : ∀ {P₀ Q₀ : ℕ} (hP₀ : P₀ + Q₀ = n) (f : (Fin P₀ → A) → k)
        (g : (Fin Q₀ → B) → k), (∀ x, (∃ i, x i = 1) → f x = 0) →
        (∀ x, (∃ i, x i = 1) → g x = 0) →
        evalList (listCochain (TrivialCup.mulAt hP₀ (fun x : Fin P₀ → A × B => f (Prod.fst ∘ x))
          (fun x => g (Prod.snd ∘ x)))) (shuffle (List.ofFn x) (List.ofFn y)) =
            listCochain f (List.ofFn x) * listCochain g (List.ofFn y) := fun hP₀ f g hf hg => by
      rw [listCochain_mulAt, evalList_mulList_shuffle]
      · exact fun l hl => hl.elim (hnorm f hf l) (listCochain_of_ne f)
      · exact hnorm g hg
    have hadd : ∀ (f g : (Fin n → A × B) → k) (e : Chain k (A × B)),
        evalList (listCochain (f + g)) e =
          evalList (listCochain f) e + evalList (listCochain g) e :=
      fun f g e => by
        have : listCochain (f + g) = listCochain f + listCochain g := funext fun l => by
          rw [Pi.add_apply, listCochain]
          split_ifs with hl <;> simp [listCochain, hl]
        rw [this]
        simp [evalList, linearCombination_apply, mul_add, Finsupp.sum_add]
    let Λ : ((Fin n → A × B) → k) →+ k := AddMonoidHom.mk'
      (fun f => evalList (listCochain f) (shuffle (List.ofFn x) (List.ofFn y)))
      fun f g => hadd f g _
    rw [hw₁, map_add, map_sum, map_sum]
    change Λ _ = _
    rw [map_add, map_sum, map_sum]
    simp only [Λ, AddMonoidHom.mk'_apply]
    simp only [hu₁, hv₁]
    rw [Finset.sum_congr rfl fun i _ => hterm h _ _ (hna i) (hnb i),
      Finset.sum_congr rfl fun j _ => hterm (hn j) _ _ (hna₂ j) (hnb₂ j),
      Finset.sum_eq_zero (s := (Finset.univ : Finset κ)) fun j _ =>
        mul_eq_zero_of_left (listCochain_of_ne _ (by simpa using (hP j).symm)) _, add_zero]
    simp only [listCochain_ofFn]
  have hfin : ∀ c' : (Fin p → A) →₀ k,
      slantCochain c' (listCochain (iCocycles (Rep.trivial k (A × B) k) n w₁)) (List.ofFn y) =
        ∑ i, linearCombination k (iCocycles (Rep.trivial k A k) p (a₁ i)) c' *
          iCocycles (Rep.trivial k B k) q (b₁ i) y := fun c' => by
    induction c' using Finsupp.induction_linear with
    | zero => simp [slantCochain]
    | add d d' hd hd' =>
      simp only [slantCochain, map_add] at hd hd' ⊢
      rw [hd, hd', ← Finset.sum_add_distrib]
      simp only [add_mul]
    | single x r => simp [slantCochain, hval, Finset.mul_sum, mul_assoc]
  rw [hfin]
  simp [hdual]

end StableMappingClass

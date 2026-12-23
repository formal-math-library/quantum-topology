import Canon.Lemmas.TensorTower.MatHilb
import Canon.Lemmas.TensorCat.VecG.Unitary

/-!
# The tower of `ℂⁿ` in the matrix model: daggers, traces and Jones projections

The embedding `TensorCat.MatHilb.towerHom n j` of the endomorphisms of the `j`-fold product of
`ℂⁿ` into the infinite tensor power of `M_n(ℂ)` is injective, carries the dagger to the star,
is compatible with adding a factor on the right, carries the iterated partial trace to the
normalised trace up to the factor `n ^ j`, and carries the projections made from the
conjugate equations of `ℂⁿ` to the Jones projections.
-/

namespace TensorCat

namespace MatHilb

open CategoryTheory MonoidalCategory DaggerCategory TensorTower

/-- For `n ≠ 0` the embedding of the endomorphisms of the `j`-fold product is injective. -/
theorem towerHom_injective (n : ℕ) [NeZero n] (j : ℕ) : Function.Injective (towerHom n j) := by
  intro f g h
  rw [towerHom_apply, towerHom_apply] at h
  have h1 := (Matrix.reindex (objIdx n j) (objIdx n j)).injective (of_injective _ h)
  exact VecG.mat_injective (Matrix.transpose_injective h1)

/-- The embedding carries the dagger of an endomorphism to the adjoint of its image. -/
theorem towerHom_dagger (n j : ℕ) (f : selfObj (std n) (std n) j ⟶ selfObj (std n) (std n) j) :
    towerHom n j (dagger f) = star (towerHom n j f) := by
  rw [towerHom_apply, towerHom_apply, ← map_star]
  congr 1

/-- Two configurations of the sites `0, …, j` agree off the first `j` sites exactly when they
have the same value at the site `j`. -/
theorem agreeOff_range_iff (n j : ℕ) (p q : Config n (Finset.range (j + 1))) :
    AgreeOff (Finset.range j) p q ↔
      p ⟨j, Finset.self_mem_range_succ j⟩ = q ⟨j, Finset.self_mem_range_succ j⟩ := by
  constructor
  · intro h
    exact h _ (by simp)
  · intro h m hm
    have hm' : m = ⟨j, Finset.self_mem_range_succ j⟩ := by
      apply Subtype.ext
      have h1 := Finset.mem_range.1 m.2
      have h2 : ¬ m.1 < j := fun h2 => hm (Finset.mem_range.2 h2)
      change m.1 = j
      omega
    rw [hm']
    exact h

/-- Adding a factor on the right does not change the image: `f ⊗ 1` and `f` are the same
element of the infinite tensor power. -/
theorem towerHom_whiskerRight (n j : ℕ) (f : End (selfObj (std n) (std n) j)) :
    towerHom n (j + 1) (f ▷ selfFactor (std n) (std n) j) = towerHom n j f := by
  refine (towerHom_apply n (j + 1) _).trans ?_
  rw [towerHom_apply n j, ← of_incl (Finset.range_subset_range.2 (Nat.le_succ j))]
  congr 1
  funext p q
  rw [incl_apply, inclFun_apply]
  change VecG.mat (f ▷ selfFactor (std n) (std n) j)
    (((objIdx n j).symm (res (Finset.range_subset_range.2 (Nat.le_succ j)) q),
      (factorIdx n j).symm (q ⟨j, Finset.self_mem_range_succ j⟩)) :
      (selfObj (std n) (std n) j).ι × (selfFactor (std n) (std n) j).ι)
    (((objIdx n j).symm (res (Finset.range_subset_range.2 (Nat.le_succ j)) p),
      (factorIdx n j).symm (p ⟨j, Finset.self_mem_range_succ j⟩)) :
      (selfObj (std n) (std n) j).ι × (selfFactor (std n) (std n) j).ι) = _
  rw [VecG.mat_whiskerRight]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ((agreeOff_range_iff n j p q).2 ((factorIdx n j).symm.injective h1).symm) h2
  · exact absurd (congrArg (factorIdx n j).symm ((agreeOff_range_iff n j p q).1 h2)).symm h1
  · rfl

section Pairing

variable {P Z Z' : MatHilb}

/-- A sum against the entries of a morphism `u : P ⟶ (P ⊗ Z) ⊗ Z'` whose entries are `1` at
the basis elements `((a, z), e z)` and `0` elsewhere. -/
theorem sum_mat_mul_of_pairing (u : P ⟶ (P ⊗ Z) ⊗ Z') (e : Z.ι ≃ Z'.ι)
    (hu : ∀ a b z z', VecG.mat u a ((b, z), z') = if a = b ∧ e z = z' then 1 else 0)
    (a : P.ι) (G : (P.ι × Z.ι) × Z'.ι → ℂ) :
    ∑ x : (P.ι × Z.ι) × Z'.ι, VecG.mat u a x * G x = ∑ z, G ((a, z), e z) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_eq_single (e z)]
    · rw [hu, if_pos ⟨rfl, rfl⟩, one_mul]
    · intro z' _ hz'
      rw [hu, if_neg (fun h => hz' h.2.symm), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun z _ => Finset.sum_eq_zero fun z' _ => ?_
    rw [hu, if_neg (fun h => hb h.1.symm), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The entries of the adjoint of such a morphism are its own entries, which are `0` or `1`. -/
theorem mat_dagger_of_pairing (u : P ⟶ (P ⊗ Z) ⊗ Z') (e : Z.ι ≃ Z'.ι)
    (hu : ∀ a b z z', VecG.mat u a ((b, z), z') = if a = b ∧ e z = z' then 1 else 0)
    (x : (P.ι × Z.ι) × Z'.ι) (a : P.ι) : VecG.mat (dagger u) x a = VecG.mat u a x := by
  have h : VecG.mat (dagger u) x a = star (VecG.mat u a x) := rfl
  obtain ⟨⟨b, z⟩, z'⟩ := x
  rw [h, hu]
  split_ifs <;> simp

/-- Conjugating `g ▷ Z'` by such a morphism takes the partial trace of `g` over `Z`. -/
theorem mat_comp_whiskerRight_comp_dagger (u : P ⟶ (P ⊗ Z) ⊗ Z') (e : Z.ι ≃ Z'.ι)
    (hu : ∀ a b z z', VecG.mat u a ((b, z), z') = if a = b ∧ e z = z' then 1 else 0)
    (g : P ⊗ Z ⟶ P ⊗ Z) (a c : P.ι) :
    VecG.mat (u ≫ g ▷ Z' ≫ dagger u) a c = ∑ z, VecG.mat g (a, z) (c, z) := by
  rw [VecG.mat_comp_apply]
  refine (sum_mat_mul_of_pairing u e hu a _).trans ?_
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [VecG.mat_comp_apply]
  have h : ∀ y : (P.ι × Z.ι) × Z'.ι,
      VecG.mat (g ▷ Z') ((a, z), e z) y * VecG.mat (dagger u) y c =
        VecG.mat u c y * VecG.mat (g ▷ Z') ((a, z), e z) y := fun y => by
    rw [mat_dagger_of_pairing u e hu, mul_comm]
  refine (Finset.sum_congr rfl fun y _ => h y).trans ?_
  refine (sum_mat_mul_of_pairing u e hu c _).trans ?_
  rw [Finset.sum_eq_single z]
  · rw [VecG.mat_whiskerRight, if_pos rfl]
  · intro w _ hw
    rw [VecG.mat_whiskerRight, if_neg]
    intro h'
    exact hw (e.injective h').symm
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- The entries of `u† ≫ u` for such a morphism `u`. -/
theorem mat_dagger_comp_of_pairing (u : P ⟶ (P ⊗ Z) ⊗ Z') (e : Z.ι ≃ Z'.ι)
    (hu : ∀ a b z z', VecG.mat u a ((b, z), z') = if a = b ∧ e z = z' then 1 else 0)
    (x y : (P.ι × Z.ι) × Z'.ι) :
    VecG.mat (dagger u ≫ u) x y =
      if x.1.1 = y.1.1 ∧ e x.1.2 = x.2 ∧ e y.1.2 = y.2 then 1 else 0 := by
  rw [VecG.mat_comp_apply]
  have h : ∀ c : P.ι, VecG.mat (dagger u) x c * VecG.mat u c y =
      (if c = x.1.1 ∧ e x.1.2 = x.2 then 1 else 0) *
        (if c = y.1.1 ∧ e y.1.2 = y.2 then 1 else 0) := fun c => by
    rw [mat_dagger_of_pairing u e hu]
    obtain ⟨⟨a, z⟩, z'⟩ := x
    obtain ⟨⟨b, w⟩, w'⟩ := y
    rw [hu, hu]
  refine (Finset.sum_congr rfl fun c _ => h c).trans ?_
  rw [Finset.sum_eq_single x.1.1]
  · by_cases h1 : e x.1.2 = x.2
    · by_cases h2 : x.1.1 = y.1.1 ∧ e y.1.2 = y.2
      · rw [if_pos ⟨rfl, h1⟩, if_pos h2, if_pos ⟨h2.1, h1, h2.2⟩, one_mul]
      · rw [if_pos ⟨rfl, h1⟩, if_neg h2, one_mul,
          if_neg (show ¬(x.1.1 = y.1.1 ∧ e x.1.2 = x.2 ∧ e y.1.2 = y.2) from
            fun h => h2 ⟨h.1, h.2.2⟩)]
    · rw [if_neg (show ¬(x.1.1 = x.1.1 ∧ e x.1.2 = x.2) from fun h => h1 h.2), zero_mul,
        if_neg (show ¬(x.1.1 = y.1.1 ∧ e x.1.2 = x.2 ∧ e y.1.2 = y.2) from
          fun h => h1 h.2.1)]
  · intro c _ hc
    rw [if_neg (show ¬(c = x.1.1 ∧ e x.1.2 = x.2) from fun h => hc h.1), zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

end Pairing

/-- The entries of the morphism `𝟙 ⟶ Z ⊗ Z'` for two consecutive factors: `1` at the pairs of
equal basis elements of `ℂⁿ`. -/
theorem mat_selfCoev (n : ℕ) : ∀ (j : ℕ) (z : (selfFactor (std n) (std n) j).ι)
    (z' : (selfFactor (std n) (std n) (j + 1)).ι),
    VecG.mat (selfCoev (coev n) (coev n) j) PUnit.unit (z, z') =
      if factorIdx n j z = factorIdx n (j + 1) z' then 1 else 0
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | j + 2, z, z' => mat_selfCoev n j z z'

/-- The bijection between the bases of two consecutive factors, both copies of `Fin n`. -/
def factorPair (n j : ℕ) :
    (selfFactor (std n) (std n) j).ι ≃ (selfFactor (std n) (std n) (j + 1)).ι :=
  (factorIdx n j).trans (factorIdx n (j + 1)).symm

/-- The entries of the morphism that inserts two factors after the first `j`. -/
theorem mat_selfCupAt (n j : ℕ) (a b : (selfObj (std n) (std n) j).ι)
    (z : (selfFactor (std n) (std n) j).ι) (z' : (selfFactor (std n) (std n) (j + 1)).ι) :
    VecG.mat (X := selfObj (std n) (std n) j)
        (Y := (selfObj (std n) (std n) j ⊗ selfFactor (std n) (std n) j) ⊗
          selfFactor (std n) (std n) (j + 1))
        (selfCupAt (coev n) (coev n) j) a ((b, z), z') =
      if a = b ∧ factorPair n j z = z' then 1 else 0 := by
  change VecG.mat (X := selfObj (std n) (std n) j)
    (Y := (selfObj (std n) (std n) j ⊗ selfFactor (std n) (std n) j) ⊗
      selfFactor (std n) (std n) (j + 1))
    ((ρ_ _).inv ≫ _ ◁ selfCoev (coev n) (coev n) j ≫ (α_ _ _ _).inv) a ((b, z), z') = _
  rw [VecG.mat_rightUnitor_inv_comp, VecG.mat_comp_associator_inv, VecG.mat_whiskerLeft,
    mat_selfCoev]
  have h : factorIdx n j z = factorIdx n (j + 1) z' ↔ factorPair n j z = z' := by
    rw [factorPair, Equiv.trans_apply, Equiv.symm_apply_eq]
  simp [ite_and, h]

/-- The entries of the partial trace over the last factor: the sum over the basis of that
factor. -/
theorem mat_selfPartialTrace (n j : ℕ) (f : End (selfObj (std n) (std n) (j + 1)))
    (a c : (selfObj (std n) (std n) j).ι) :
    VecG.mat (selfPartialTrace (coev n) (coev n) j f) a c =
      ∑ z : (selfFactor (std n) (std n) j).ι,
        VecG.mat (X := selfObj (std n) (std n) j ⊗ selfFactor (std n) (std n) j)
          (Y := selfObj (std n) (std n) j ⊗ selfFactor (std n) (std n) j) f (a, z) (c, z) :=
  mat_comp_whiskerRight_comp_dagger (P := selfObj (std n) (std n) j)
    (Z := selfFactor (std n) (std n) j) (Z' := selfFactor (std n) (std n) (j + 1))
    (selfCupAt (coev n) (coev n) j) (factorPair n j) (mat_selfCupAt n j) f a c

/-- The partial trace over the last factor preserves the trace of the matrix. -/
theorem trace_mat_selfPartialTrace (n j : ℕ) (f : End (selfObj (std n) (std n) (j + 1))) :
    Matrix.trace (VecG.mat (selfPartialTrace (coev n) (coev n) j f)) =
      Matrix.trace (VecG.mat f) := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply, mat_selfPartialTrace]
  exact (Fintype.sum_prod_type fun x : (selfObj (std n) (std n) j).ι ×
    (selfFactor (std n) (std n) j).ι =>
    VecG.mat (X := selfObj (std n) (std n) j ⊗ selfFactor (std n) (std n) j)
      (Y := selfObj (std n) (std n) j ⊗ selfFactor (std n) (std n) j) f x x).symm

/-- The normalised trace of the image of an endomorphism of the `j`-fold product is the trace
of its matrix divided by `n ^ j`. -/
theorem tr_towerHom (n : ℕ) [NeZero n] (j : ℕ) (f : End (selfObj (std n) (std n) j)) :
    TensorTower.tr (towerHom n j f) = Matrix.trace (VecG.mat f) / (n : ℂ) ^ j := by
  rw [towerHom_apply, tr_of, locTr]
  congr 1
  · unfold Matrix.trace
    simp only [Matrix.diag_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.transpose_apply]
    exact Equiv.sum_comp (objIdx n j).symm fun a => VecG.mat f a a
  · simp

/-- The iterated partial trace of an endomorphism of the `j`-fold product is `n ^ j` times the
normalised trace of its image, as a multiple of the identity of the unit object. -/
theorem selfTrace_eq (n : ℕ) [NeZero n] (j : ℕ) (f : End (selfObj (std n) (std n) j)) :
    selfTrace (coev n) (coev n) j f =
      ((n : ℂ) ^ j * TensorTower.tr (towerHom n j f)) • 𝟙 (𝟙_ MatHilb) := by
  induction j with
  | zero =>
    change f = _
    apply VecG.hom_ext
    intro a b
    rw [tr_towerHom]
    change VecG.mat (X := 𝟙_ MatHilb) (Y := 𝟙_ MatHilb) f a b =
      ((n : ℂ) ^ 0 * (Matrix.trace (VecG.mat (X := 𝟙_ MatHilb) (Y := 𝟙_ MatHilb) f) /
        (n : ℂ) ^ 0)) * (1 : Matrix PUnit PUnit ℂ) a b
    have ha : a = PUnit.unit := rfl
    have hb : b = PUnit.unit := rfl
    have htr : Matrix.trace (VecG.mat (X := 𝟙_ MatHilb) (Y := 𝟙_ MatHilb) f) =
        VecG.mat (X := 𝟙_ MatHilb) (Y := 𝟙_ MatHilb) f PUnit.unit PUnit.unit :=
      Fintype.sum_unique (ι := PUnit) fun i =>
        VecG.mat (X := 𝟙_ MatHilb) (Y := 𝟙_ MatHilb) f i i
    rw [ha, hb, Matrix.one_apply_eq, htr]
    simp
  | succ j ih =>
    change selfTrace (coev n) (coev n) j (selfPartialTrace (coev n) (coev n) j f) = _
    rw [ih, tr_towerHom, tr_towerHom, trace_mat_selfPartialTrace]
    congr 1
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    field_simp

/-- A configuration on the single site `a` is the restriction of a configuration exactly
when it is its value at `a`. -/
theorem cstEquiv_eq_res_iff {n a : ℕ} {T : Finset ℕ} (h : {a} ⊆ T) (k : Fin n)
    (p : Config n T) :
    cstEquiv n a k = res h p ↔ k = p ⟨a, h (Finset.mem_singleton_self a)⟩ := by
  constructor
  · intro hk
    exact congrFun hk ⟨a, Finset.mem_singleton_self a⟩
  · intro hk
    funext m
    obtain ⟨m, hm⟩ := m
    obtain rfl := Finset.mem_singleton.1 hm
    exact hk

/-- Two configurations of the sites `0, …, j + 1` agree off the sites `j` and `j + 1` exactly
when they have the same restriction to the first `j` sites. -/
theorem agreeOff_pair_iff (n j : ℕ) (p q : Config n (Finset.range (j + 2))) :
    AgreeOff ({j} ∪ {j + 1}) p q ↔
      res (Finset.range_subset_range.2 (Nat.le_add_right j 2)) p =
        res (Finset.range_subset_range.2 (Nat.le_add_right j 2)) q := by
  constructor
  · intro h
    funext m
    refine h _ fun hm => ?_
    have h1 := Finset.mem_range.1 m.2
    simp only [Finset.mem_union, Finset.mem_singleton] at hm
    omega
  · intro h m hm
    have h1 := Finset.mem_range.1 m.2
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hm
    have h2 : m.1 < j := by omega
    exact congrFun h ⟨m.1, Finset.mem_range.2 h2⟩

/-- The site `j` is among the sites `0, …, j + 1`. -/
theorem singleton_subset_range_add_two (j : ℕ) : ({j} : Finset ℕ) ⊆ Finset.range (j + 2) := by
  rw [Finset.singleton_subset_iff, Finset.mem_range]
  omega

/-- The site `j + 1` is among the sites `0, …, j + 1`. -/
theorem singleton_succ_subset_range_add_two (j : ℕ) :
    ({j + 1} : Finset ℕ) ⊆ Finset.range (j + 2) := by
  rw [Finset.singleton_subset_iff, Finset.mem_range]
  omega

/-- The entries of the sum `∑ E_{kl} ⊗ E_{kl}` at the sites `j` and `j + 1`, as a matrix on
the configurations of the sites `0, …, j + 1`. -/
theorem sum_pair_apply (n j : ℕ) (p q : Config n (Finset.range (j + 2))) :
    (∑ k : Fin n, ∑ l : Fin n,
      inclFun (singleton_subset_range_add_two j)
          (Matrix.single (cstEquiv n j k) (cstEquiv n j l) (1 : ℂ)) *
        inclFun (singleton_succ_subset_range_add_two j)
          (Matrix.single (cstEquiv n (j + 1) k) (cstEquiv n (j + 1) l) (1 : ℂ))) p q =
      if AgreeOff ({j} ∪ {j + 1}) p q ∧
          p ⟨j, singleton_subset_range_add_two j (Finset.mem_singleton_self j)⟩ =
            p ⟨j + 1, singleton_succ_subset_range_add_two j (Finset.mem_singleton_self _)⟩ ∧
          q ⟨j, singleton_subset_range_add_two j (Finset.mem_singleton_self j)⟩ =
            q ⟨j + 1, singleton_succ_subset_range_add_two j (Finset.mem_singleton_self _)⟩
        then 1 else 0 := by
  have hd : Disjoint ({j} : Finset ℕ) {j + 1} := by
    rw [Finset.disjoint_singleton]
    omega
  simp only [Matrix.sum_apply, inclFun_mul_inclFun _ _ hd, Matrix.single_apply,
    cstEquiv_eq_res_iff]
  by_cases hA : AgreeOff ({j} ∪ {j + 1}) p q
  · simp only [if_pos hA]
    rw [Finset.sum_eq_single
      (p ⟨j, singleton_subset_range_add_two j (Finset.mem_singleton_self j)⟩)]
    · rw [Finset.sum_eq_single
        (q ⟨j, singleton_subset_range_add_two j (Finset.mem_singleton_self j)⟩)]
      · rw [if_pos ⟨rfl, rfl⟩, one_mul]
        exact if_congr ⟨fun h => ⟨hA, h⟩, fun h => h.2⟩ rfl rfl
      · intro l _ hl
        rw [if_neg (fun h => hl h.2), zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro k _ hk
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [if_neg (fun h => hk h.1), zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [if_neg hA, Finset.sum_const_zero]
    rw [if_neg (fun h => hA h.1)]

/-- The sum `∑ E_{kl} ⊗ E_{kl}` at the sites `j` and `j + 1` is the image of the endomorphism
of the product of `j + 2` factors that removes the last two factors and inserts them again. -/
theorem pairSum_succ_eq (n j : ℕ) :
    pairSum (n := n) j (j + 1) = towerHom n (j + 2)
      (dagger (selfCupAt (coev n) (coev n) j) ≫ selfCupAt (coev n) (coev n) j) := by
  refine Eq.trans ?_ (towerHom_apply n (j + 2) _).symm
  unfold pairSum siteUnit
  simp only [← of_incl (singleton_subset_range_add_two j),
    ← of_incl (singleton_succ_subset_range_add_two j), ← map_mul, ← map_sum]
  congr 1
  funext p q
  simp only [incl_apply]
  refine (sum_pair_apply n j p q).trans ?_
  change _ = VecG.mat
    (X := (selfObj (std n) (std n) j ⊗ selfFactor (std n) (std n) j) ⊗
      selfFactor (std n) (std n) (j + 1))
    (Y := (selfObj (std n) (std n) j ⊗ selfFactor (std n) (std n) j) ⊗
      selfFactor (std n) (std n) (j + 1))
    (dagger (selfCupAt (coev n) (coev n) j) ≫ selfCupAt (coev n) (coev n) j)
    (((objIdx n j).symm (res (Finset.range_subset_range.2 (Nat.le_add_right j 2)) q),
      (factorIdx n j).symm
        (q ⟨j, singleton_subset_range_add_two j (Finset.mem_singleton_self j)⟩)),
      (factorIdx n (j + 1)).symm
        (q ⟨j + 1, singleton_succ_subset_range_add_two j (Finset.mem_singleton_self _)⟩))
    (((objIdx n j).symm (res (Finset.range_subset_range.2 (Nat.le_add_right j 2)) p),
      (factorIdx n j).symm
        (p ⟨j, singleton_subset_range_add_two j (Finset.mem_singleton_self j)⟩)),
      (factorIdx n (j + 1)).symm
        (p ⟨j + 1, singleton_succ_subset_range_add_two j (Finset.mem_singleton_self _)⟩))
  rw [mat_dagger_comp_of_pairing _ (factorPair n j) (mat_selfCupAt n j)]
  refine if_congr ?_ rfl rfl
  rw [agreeOff_pair_iff]
  simp only [factorPair, Equiv.trans_apply, Equiv.apply_symm_apply,
    EmbeddingLike.apply_eq_iff_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1.symm, h3, h2⟩

/-- The Jones projection of the sites `j` and `j + 1` is the image of `n⁻¹` times the
endomorphism of the product of `j + 2` factors that removes the last two factors and inserts
them again. -/
theorem jones_succ_eq (n : ℕ) [NeZero n] (j : ℕ) :
    jones n (j + 1) = towerHom n (j + 2) ((n : ℂ)⁻¹ •
      (dagger (selfCupAt (coev n) (coev n) j) ≫ selfCupAt (coev n) (coev n) j)) := by
  rw [jones_of_pos (Nat.succ_pos j)]
  refine Eq.trans ?_ (map_smul (towerHom n (j + 2)) _ _).symm
  change (n : ℂ)⁻¹ • pairSum j (j + 1) = _
  rw [pairSum_succ_eq]

end MatHilb

end TensorCat

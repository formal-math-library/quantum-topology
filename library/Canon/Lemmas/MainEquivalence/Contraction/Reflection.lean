import Canon.Lemmas.MainEquivalence.Contraction.ConstantVanishing

/-!
# The contraction principle for operators

Let some directions of a differential frame of a ring `D` have coordinates of positive weights. On
elements killed by powers of these coordinates the Euler operator has no positive eigenvalues. So a
complex `X` with integral spectrum has a universal arrow to complexes on which the coordinates are
locally nilpotent, and the rest has no de Rham cohomology along the directions: that of `X` is
computed where the coordinates vanish.

## Main results

* `DifferentialFrame.PositiveCoordinates.exists_reflection`
* `DifferentialFrame.PositiveCoordinates.eq_zero_of_integralSpectrum`
-/

noncomputable section

open CategoryTheory Category Limits Pretriangulated Triangulated DerivedCategory

universe t u

namespace DerivedCategory

variable {A : Type u} [Ring A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- Arrows out of the free module are a module. -/
abbrev arrowModule (X : DerivedCategory (ModuleCat.{u} A)) : Module A (freeObject A ⟶ X) where
  smul a f := scalarArrow a ≫ f
  one_smul f := (congrArg (· ≫ f) scalarArrow_one).trans (id_comp f)
  mul_smul a b f := (congrArg (· ≫ f) (scalarArrow_mul a b)).trans (assoc _ _ _)
  smul_zero _ := comp_zero
  smul_add _ _ _ := Preadditive.comp_add _ _ _ _ _ _
  add_smul a b f :=
    (congrArg (· ≫ f) (scalarArrow_add a b)).trans (Preadditive.add_comp _ _ _ _ _ _)
  zero_smul f := (congrArg (· ≫ f) scalarArrow_zero).trans zero_comp

end DerivedCategory

namespace DifferentialFrame.PositiveCoordinates

section Module

variable {R D : Type*} [CommRing R] [Ring D] {N n : ℕ} {Φ : DifferentialFrame R D N}
  (W : Φ.PositiveCoordinates n) {M : Type*} [AddCommGroup M] [Module D M]

theorem euler_add : W.euler + (∑ j, W.weight j : ℕ) =
    ∑ j, W.weight j • (Φ.op (W.direction j) * Φ.coeff (W.coord j)) := by
  rw [euler, Nat.cast_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Φ.op_coeff, W.der_coord, if_pos rfl, map_one, smul_add, nsmul_one]

theorem monomialWeight_single (j : Fin n) :
    W.monomialWeight (Finsupp.single (W.direction j) 1) = W.weight j := by
  rw [monomialWeight, Finset.sum_eq_single j (fun i _ hi => ?_) fun h =>
    absurd (Finset.mem_univ j) h, Finsupp.single_eq_same, mul_one]
  rw [Finsupp.single_eq_of_ne (W.direction.injective.ne hi), mul_zero]

theorem op_smul_mem_rootTorsion (j : Fin n) {y : M} (hy : y ∈ rootTorsion W.euler (Set.Iic 0) M) :
    Φ.op (W.direction j) • y ∈ rootTorsion W.euler (Set.Iic 0) M := by
  obtain ⟨s, hs, hy⟩ := hy
  have h : rootProduct W.euler (s.map (· - (W.weight j : ℤ))) * Φ.op (W.direction j) =
      Φ.op (W.direction j) * rootProduct W.euler s := by
    clear hs hy
    induction s with
    | nil => simp [rootProduct_nil]
    | cons d s ih =>
      rw [List.map_cons, rootProduct_cons, rootProduct_cons, mul_assoc, ih, ← mul_assoc,
        ← mul_assoc]
      congr 1
      rw [sub_mul, W.euler_mul_op, W.monomialWeight_single, mul_sub, ← (Int.cast_commute d _).eq,
        Int.cast_sub, sub_mul, Int.cast_natCast, nsmul_eq_mul]
      abel
  refine ⟨s.map (· - (W.weight j : ℤ)), fun d hd => ?_, by
    rw [← mul_smul, h, mul_smul, hy, smul_zero]⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
  exact (sub_le_self e (Int.natCast_nonneg _)).trans (hs e he)

/-- **On torsion elements the eigenvalues of the Euler operator are not positive.** -/
theorem mem_rootTorsion_of_torsion {y : M}
    (h : ∀ j, ∃ c : ℕ, Φ.coeff (W.coord j) ^ c • y = 0) :
    y ∈ rootTorsion W.euler (Set.Iic 0) M := by
  choose c hc using h
  induction hm : ∑ j, c j using Nat.strong_induction_on generalizing y c with
  | _ m ih =>
  by_cases h₀ : ∃ j, c j = 0
  · obtain ⟨j, hj⟩ := h₀
    have := hc j
    rw [hj, pow_zero, one_smul] at this
    exact this ▸ zero_mem _
  push Not at h₀
  refine mem_rootTorsion_of_sub_smul (d := -(∑ j, W.weight j : ℕ))
    (neg_nonpos.2 (Int.natCast_nonneg _)) ?_
  rw [Int.cast_neg, Int.cast_natCast, sub_neg_eq_add, W.euler_add, Finset.sum_smul]
  refine sum_mem fun j _ => ?_
  rw [smul_assoc, mul_smul]
  refine nsmul_mem (W.op_smul_mem_rootTorsion j (ih _ ?_ (Function.update c j (c j - 1)) ?_ rfl)) _
  · rw [← hm]
    refine Finset.sum_lt_sum (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
    · exact update_le_self_iff.2 (Nat.sub_le _ _) i
    · rw [Function.update_self]
      exact Nat.sub_lt (Nat.pos_of_ne_zero (h₀ j)) one_pos
  · intro i
    by_cases h : i = j
    · subst h
      rw [Function.update_self, ← mul_smul, ← pow_succ, Nat.sub_add_cancel
        (Nat.one_le_iff_ne_zero.2 (h₀ i)), hc]
    · rw [Function.update_of_ne h, ← mul_smul, ← map_pow, ← map_mul, mul_comm, map_mul, mul_smul,
        map_pow, hc, smul_zero]

end Module

section Derived

variable (k : Type t) [Field k] [CharZero k] {R D : Type u} [CommRing R] [Ring D] [Algebra k D]
  {N n : ℕ} {Φ : DifferentialFrame R D N} (W : Φ.PositiveCoordinates n)
  [HasDerivedCategory.{u} (ModuleCat.{u} D)]

include k in
/-- **There are no arrows from the cones of positive eigenvalues to torsion complexes.** -/
theorem eigenCone_hom_eq_zero {Z : DerivedCategory (ModuleCat.{u} D)}
    (hZ : ∀ j, powerTorsion (Φ.coeff (W.coord j)) Z) {d : ℤ} (hd : 0 < d) (j : ℤ)
    (f : eigenCone W.euler d ⟶ Z⟦j⟧) : f = 0 := by
  have hb (j : ℤ) : Function.Bijective fun g : freeObject D ⟶ Z⟦j⟧ =>
      scalarArrow (W.euler - d) ≫ g := by
    let _ := arrowModule (Z⟦j⟧)
    refine bijective_smul_of_rootTorsion (A := D) k (M := freeObject D ⟶ Z⟦j⟧) fun g => ?_
    obtain ⟨s, hs, h⟩ := W.mem_rootTorsion_of_torsion (y := g) fun i => hZ i j g
    exact ⟨s, fun e he h => by
      have := hs e he
      rw [Set.mem_singleton_iff.1 h, Set.mem_Iic] at this
      omega, h⟩
  obtain ⟨π, δ, hT⟩ := exists_eigenTriangle W.euler d
  obtain ⟨g, hg⟩ : ∃ g : (freeObject D)⟦(1 : ℤ)⟧ ⟶ Z⟦j⟧, f = δ ≫ g :=
    Triangle.yoneda_exact₃ _ hT f ((hb j).1 (by
      change scalarArrow (W.euler - d) ≫ π ≫ f = scalarArrow (W.euler - d) ≫ 0
      rw [← assoc, show scalarArrow (W.euler - d) ≫ π = 0 from comp_distTriang_mor_zero₁₂ _ hT,
        zero_comp, comp_zero]))
  obtain ⟨h, rfl⟩ : ∃ h : (freeObject D)⟦(1 : ℤ)⟧ ⟶ Z⟦j⟧,
      g = (shiftFunctor _ (1 : ℤ)).map (scalarArrow (W.euler - d)) ≫ h := by
    let e := (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} D)) (j - 1) 1 j (by omega)).app Z
    obtain ⟨g', hg'⟩ := (shiftFunctor _ (1 : ℤ)).map_surjective (g ≫ e.hom)
    obtain ⟨h, rfl⟩ := (hb (j - 1)).2 g'
    refine ⟨(shiftFunctor _ (1 : ℤ)).map h ≫ e.inv, ?_⟩
    rw [← assoc, ← Functor.map_comp, e.eq_comp_inv]
    exact hg'.symm
  rw [hg, ← assoc, show δ ≫ (shiftFunctor _ (1 : ℤ)).map (scalarArrow (W.euler - d)) = 0 from
    comp_distTriang_mor_zero₃₁ _ hT, zero_comp]

include k in
/-- **The contraction principle.** A complex with integral spectrum maps to a torsion complex, such
that the rest has no arrows to torsion complexes and no de Rham cohomology along the given
directions. -/
theorem exists_reflection {X : DerivedCategory (ModuleCat.{u} D)}
    (hX : integralSpectrum W.euler X) :
    ∃ (Y Z : DerivedCategory (ModuleCat.{u} D)) (f : Y ⟶ X) (g : X ⟶ Z) (h : Z ⟶ Y⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang _ ∧ (∀ j, powerTorsion (Φ.coeff (W.coord j)) Z) ∧
      (∀ Z' : DerivedCategory (ModuleCat.{u} D), (∀ j, powerTorsion (Φ.coeff (W.coord j)) Z') →
        ∀ f : Y ⟶ Z', f = 0) ∧
      ∀ (j : ℤ) (f : ((singleFunctor _ 0).obj (Φ.constantModule W.direction))⟦j⟧ ⟶ Y), f = 0 := by
  obtain ⟨Y, Z, f, g, h, hT, hY, hZ⟩ := exists_positivePart W.exists_rootProduct_eq_zero hX
  refine ⟨Y, Z, f, g, h, hT, fun j => hZ _ (W.weight j) (Int.natCast_pos.2 (W.weight_pos j)) ?_,
    fun Z' hZ' f => ?_, W.constantModule_hom_eq_zero k hY⟩
  · rw [W.euler_mul_coeff, W.field_coord, map_nsmul, nsmul_eq_mul, mul_add, Int.cast_natCast,
      (Nat.cast_commute _ _).eq]
  · exact (rightOrthogonal_localizing_iff (positiveCones W.euler) Z').2 (fun i =>
      eq_zero_of_forall_shift (W.eigenCone_hom_eq_zero k hZ' (by omega))) f hY

include k in
/-- **De Rham cohomology of contracted complexes.** Arrows from the constant module to a complex
with integral spectrum vanish if it has no arrows to torsion complexes. -/
theorem eq_zero_of_integralSpectrum {X : DerivedCategory (ModuleCat.{u} D)}
    (hX : integralSpectrum W.euler X)
    (hXZ : ∀ Z : DerivedCategory (ModuleCat.{u} D),
      (∀ j, powerTorsion (Φ.coeff (W.coord j)) Z) → ∀ f : X ⟶ Z, f = 0) (j : ℤ)
    (f : ((singleFunctor _ 0).obj (Φ.constantModule W.direction))⟦j⟧ ⟶ X) : f = 0 := by
  obtain ⟨Y, Z, i, g, h, hT, hZ, -, hY⟩ := W.exists_reflection k hX
  obtain ⟨l, rfl⟩ : ∃ l, f = l ≫ i := Triangle.coyoneda_exact₂ _ hT f
    ((congrArg (f ≫ ·) (hXZ Z hZ g)).trans comp_zero)
  rw [hY j l, zero_comp]

end Derived

end DifferentialFrame.PositiveCoordinates

end

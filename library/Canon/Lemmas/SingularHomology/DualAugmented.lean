import Canon.AlgebraicTopology.SingularHomology.Reduced
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.Yoneda

/-!
# The dual of the augmented singular chain complex in low degrees

For a space `X`, a commutative ring `R` and an `R`-module `M`, the dual `Hom_R(−, M)` of the
augmented singular chain complex `⋯ → C₁(X) → C₀(X) → R → 0` is the cochain complex
`0 → Hom(R, M) → Hom(C₀(X), M) → Hom(C₁(X), M) → ⋯`, graded here over `ℕ` with `Hom(R, M)` in
degree `0`.  This file decides its exactness in degrees `0` and `1` for nonempty spaces, for
one-point spaces and for totally disconnected spaces with two points; the reduced cohomology
groups of these spaces in degrees `-1` and `0` follow.

## Main results

* `TopCat.exactAt_zero_dualAugmented`: for a nonempty space the complex is exact at `Hom(R, M)`.
* `TopCat.exactAt_one_dualAugmented_of_unique`: for a one-point space the complex is exact at
  `Hom(C₀, M)`.
* `TopCat.not_exactAt_one_dualAugmented_of_totallyDisconnectedSpace`: for a totally disconnected
  space with two distinct points and `M = R ≠ 0` it is not.
* `TopCat.not_exactAt_zero_dualSingular_of_nonempty`: the dual of the singular chain complex
  itself, without augmentation, is not exact in degree `0` for a nonempty space and `M = R ≠ 0`.
-/

universe u

open CategoryTheory Limits HomologicalComplex Simplicial

/-- A cochain complex graded over `ℕ` is exact in degree `0` if and only if its first
differential is a monomorphism. -/
theorem HomologicalComplex.exactAt_zero_iff_mono_d {C : Type*} [Category C] [Preadditive C]
    [HasZeroObject C] (K : HomologicalComplex C (ComplexShape.down ℕ).symm) :
    K.ExactAt 0 ↔ Mono (K.d 0 1) := by
  rw [exactAt_iff' K 0 0 1 (ComplexShape.prev_eq_self' _ _ fun i h => Nat.succ_ne_zero i h)
      (ComplexShape.next_eq' _ rfl),
    ShortComplex.exact_iff_mono _ (K.shape _ _ fun h => Nat.succ_ne_zero 0 h)]
  rfl

namespace TopCat

variable (R : Type u) [CommRing R] (M : ModuleCat.{u} R)

/-- The dual `Hom_R(−, M)` of the augmented singular chain complex of `X`, graded over `ℕ` with
`Hom_R(R, M)` in degree `0` and `Hom_R(C_k(X), M)` in degree `k + 1`. -/
noncomputable abbrev dualAugmentedSingularComplex (X : TopCat.{u}) :
    HomologicalComplex (ModuleCat.{u} R) (ComplexShape.down ℕ).symm :=
  (((linearYoneda R (ModuleCat.{u} R)).obj M).mapHomologicalComplex _).obj
    (augmentedSingularChainComplex R X).op

/-- For a nonempty space `X` the dual of the augmented singular chain complex is exact at
`Hom(R, M)`: the augmentation `C₀(X) → R` has a section, so composing with it is injective. -/
theorem exactAt_zero_dualAugmented (X : TopCat.{u}) [Nonempty X] :
    (dualAugmentedSingularComplex R M X).ExactAt 0 := by
  obtain ⟨p⟩ := ‹Nonempty X›
  have hε : IsSplitEpi (singularAugmentation R X) :=
    ⟨⟨(toSSet.obj X).ιChainComplex (toSSetObj₀Equiv.symm p),
      ιChainComplex_singularAugmentation R X _⟩⟩
  rw [exactAt_zero_iff_mono_d]
  change Mono (((linearYoneda R (ModuleCat.{u} R)).obj M).map (singularAugmentation R X).op)
  infer_instance

/-- The singular chains of the empty space vanish in every degree. -/
theorem isZero_chainComplex_X_of_isEmpty (X : TopCat.{u}) [IsEmpty X] (n : ℕ) :
    IsZero (((toSSet.obj X).chainComplex (ModuleCat.of R R)).X n) :=
  (IsZero.iff_id_eq_zero _).2 (SSet.chainComplex_hom_ext fun x ↦
    isEmptyElim ((toSSetObjEquiv _ _ x) (stdSimplex.vertex 0)))

/-- The augmentation `C₀(X) → R` of a space with exactly one point is an isomorphism. -/
theorem isIso_singularAugmentation_of_unique (X : TopCat.{u}) [Unique X] :
    IsIso (singularAugmentation R X) := by
  let x₀ : (toSSet.obj X) _⦋0⦌ := toSSetObj₀Equiv.symm default
  have hx (x : (toSSet.obj X) _⦋0⦌) : x = x₀ :=
    toSSetObj₀Equiv.injective (Subsingleton.elim _ _)
  refine ⟨⟨(toSSet.obj X).ιChainComplex x₀, SSet.chainComplex_hom_ext fun x ↦ ?_, by simp⟩⟩
  rw [hx x]
  simp

/-- For a space with exactly one point the dual of the augmented singular chain complex is exact
at `Hom(C₀, M)`: the augmentation is an isomorphism, hence so is the map from `Hom(R, M)`. -/
theorem exactAt_one_dualAugmented_of_unique (X : TopCat.{u}) [Unique X] :
    (dualAugmentedSingularComplex R M X).ExactAt 1 := by
  let S := (dualAugmentedSingularComplex R M X).sc' 0 1 2
  have := isIso_singularAugmentation_of_unique R X
  have hf : IsIso S.f := by
    change IsIso (((linearYoneda R (ModuleCat.{u} R)).obj M).map (singularAugmentation R X).op)
    infer_instance
  have hg : S.g = 0 := (cancel_epi S.f).1 (by rw [S.zero, comp_zero])
  rw [exactAt_iff' _ 0 1 2 (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)]
  exact (S.exact_iff_epi hg).2 inferInstance

/-- In a totally disconnected space the two endpoints of a singular `1`-simplex agree, so the
boundary of every singular `1`-chain vanishes. -/
theorem chainComplex_d_one_zero_of_totallyDisconnectedSpace (X : TopCat.{u})
    [TotallyDisconnectedSpace X] :
    ((toSSet.obj X).chainComplex (ModuleCat.of R R)).d 1 0 = 0 := by
  refine SSet.chainComplex_hom_ext fun y ↦ ?_
  have hp : ∀ i : Fin 2, toSSetObj₀Equiv ((toSSet.obj X).δ i y) ∈
      Set.range (X.toSSetObjEquiv _ y) := fun i ↦ ⟨_, rfl⟩
  have h : (toSSet.obj X).δ (0 : Fin 2) y = (toSSet.obj X).δ (1 : Fin 2) y :=
    toSSetObj₀Equiv.injective
      ((isPreconnected_range (ContinuousMap.continuous _)).subsingleton (hp 0) (hp 1))
  rw [SSet.ιChainComplex_d (n := 0), Fin.sum_univ_two, comp_zero, h]
  simp

/-- For a totally disconnected space with two distinct points and `M = R ≠ 0` the dual of the
augmented singular chain complex is not exact at `Hom(C₀, R)`: the cochain that is `1` on one
point and `0` on the others is a cocycle, and it is not the composite of the augmentation with
a map `R → R`. -/
theorem not_exactAt_one_dualAugmented_of_totallyDisconnectedSpace [Nontrivial R]
    (X : TopCat.{u}) [TotallyDisconnectedSpace X] [Nontrivial X] :
    ¬ (dualAugmentedSingularComplex R (ModuleCat.of R R) X).ExactAt 1 := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  intro h
  rw [exactAt_iff' _ 0 1 2 (ComplexShape.prev_eq' _ rfl) (ComplexShape.next_eq' _ rfl)] at h
  let φ : ((toSSet.obj X).chainComplex (ModuleCat.of R R)).X 0 ⟶ ModuleCat.of R R :=
    Cofan.IsColimit.desc ((toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of R R) 0)
      fun x => if toSSetObj₀Equiv x = a then 𝟙 _ else 0
  have hφ (x) : (toSSet.obj X).ιChainComplex (R := ModuleCat.of R R) x ≫ φ =
      if toSSetObj₀Equiv x = a then 𝟙 _ else 0 := Cofan.IsColimit.fac _ _ x
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ModuleCat.of R R ⟶ ModuleCat.of R R, singularAugmentation R X ≫ ψ = φ :=
    (ShortComplex.moduleCat_exact_iff _).1 h φ (by
      change ((toSSet.obj X).chainComplex (ModuleCat.of R R)).d 1 0 ≫ φ = 0
      rw [chainComplex_d_one_zero_of_totallyDisconnectedSpace, zero_comp])
  have key (c : X) : ψ = if c = a then 𝟙 _ else 0 := by
    have hc := congrArg (fun g => (toSSet.obj X).ιChainComplex (R := ModuleCat.of R R)
      (toSSetObj₀Equiv.symm c) ≫ g) hψ
    simpa only [ιChainComplex_singularAugmentation_assoc, hφ, Equiv.apply_symm_apply] using hc
  have h10 := (key a).symm.trans (key b)
  rw [if_pos rfl, if_neg (Ne.symm hab)] at h10
  exact one_ne_zero (α := R) (by
    simpa using congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R R => g.hom (1 : R)) h10)

/-- Without the augmentation, the dual `Hom_R(−, R)` of the singular chain complex of a nonempty
space is not exact in degree `0` when `R ≠ 0`: the augmentation is a nonzero `0`-cocycle. -/
theorem not_exactAt_zero_dualSingular_of_nonempty [Nontrivial R] (X : TopCat.{u}) [Nonempty X] :
    ¬ ((((linearYoneda R (ModuleCat.{u} R)).obj (ModuleCat.of R R)).mapHomologicalComplex _).obj
      ((toSSet.obj X).chainComplex (ModuleCat.of R R)).op).ExactAt 0 := by
  obtain ⟨p⟩ := ‹Nonempty X›
  rw [exactAt_zero_iff_mono_d]
  intro h
  have hw : ((toSSet.obj X).chainComplex (ModuleCat.of R R)).d 1 0 ≫ singularAugmentation R X = 0 :=
    (augmentedSingularChainComplex R X).d_comp_d 2 1 0
  have hε : singularAugmentation R X = 0 :=
    (ModuleCat.mono_iff_injective _).1 h (hw.trans comp_zero.symm)
  have h1 := ιChainComplex_singularAugmentation R X (toSSetObj₀Equiv.symm p)
  rw [hε, comp_zero] at h1
  exact one_ne_zero (α := R) (by
    simpa using congrArg (fun g : ModuleCat.of R R ⟶ ModuleCat.of R R => g.hom (1 : R)) h1.symm)

end TopCat

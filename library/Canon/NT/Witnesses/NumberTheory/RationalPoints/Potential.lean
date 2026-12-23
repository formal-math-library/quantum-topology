import Canon.NumberTheory.RationalPoints.Potential
import Canon.NumberTheory.RationalPoints.Potential.Sanity
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.RingTheory.MvPolynomial.Ideal

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace NT.Witnesses.NumberTheory.RationalPoints.Potential

/-- The stalks of `Spec R` at every point are regular local rings when `R` is regular. -/
theorem isRegularLocalRing_stalk_spec (R : Type u) [CommRing R] [IsRegularRing R]
    (x : Spec (.of R)) : IsRegularLocalRing ((Spec (.of R)).presheaf.stalk x) := by
  let p : PrimeSpectrum R := x
  have : p.asIdeal.IsPrime := p.isPrime
  let _ : Algebra R ((Spec (.of R)).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
  have : IsLocalization.AtPrime ((Spec (.of R)).presheaf.stalk x) x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk R x
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      ((Spec (.of R)).presheaf.stalk x)).toRingEquiv

/-- Over a regular ring `R` with a ring map `R → K` to a field, the affine scheme
`Spec R`, proper and flat over itself by the identity, is a regular proper model of the
`K`-scheme `Spec K`: its generic fibre `Spec R ×_R Spec K` is `Spec K`. -/
noncomputable def specModel (R : Type u) [CommRing R] [IsRegularRing R] (K : Type u) [Field K]
    [Algebra R K] : RegularProperModel R K (𝟙 (Spec (.of K))) where
  scheme := Spec (.of R)
  toBase := 𝟙 _
  isProper := inferInstance
  flat := inferInstance
  isRegularLocalRing_stalk x := isRegularLocalRing_stalk_spec R x
  genericFiberIso := asIso (pullback.snd (𝟙 (Spec (.of R)))
    (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  genericFiberIso_hom_comp := by simp

/-- Degenerate case (a point, identity structure map): regular proper model of `Spec ℚ₂` over
the complete discrete valuation ring `ℤ₂`: `Spec ℤ₂`, whose two stalks are the field `ℚ₂` and
the DVR `ℤ₂`, with generic fibre `Spec ℤ₂ ×_{ℤ₂} Spec ℚ₂ = Spec ℚ₂` (Poonen §3.5.15: a flat
proper `R`-scheme, regular, with generic fibre `X`). -/
noncomputable def padicSpecModel :
    RegularProperModel ℤ_[2] ℚ_[2] (𝟙 (Spec (.of ℚ_[2]))) :=
  specModel ℤ_[2] ℚ_[2]

/-- Degenerate case: the identity morphism of models `Spec ℤ₂ ⟶ Spec ℤ₂` of the regular proper model
`padicSpecModel` of `Spec ℚ₂`. -/
noncomputable def padicSpecModelHomId : RegularProperModel.Hom padicSpecModel padicSpecModel where
  hom := 𝟙 _
  hom_comp_toBase := Category.id_comp _
  genericFiber_comm := by simp

noncomputable section P1

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial HomogeneousLocalization AlgebraicGeometry.ProjectiveLineZ2

/-- The coordinate swap `X₀ ↔ X₁` of `ℤ₂[X₀, X₁]`, a graded ring automorphism. -/
def swapHom : P1Grading →+*ᵍ P1Grading where
  toRingHom := (rename (Equiv.swap (0 : Fin 2) 1)).toRingHom
  map_mem hx := IsHomogeneous.rename_isHomogeneous hx

/-- The swap is an involution. -/
theorem swapHom_swapHom (p : P1Ring) : swapHom (swapHom p) = p := by
  change rename _ (rename _ p) = p
  rw [rename_rename]
  convert rename_id_apply p using 2
  ext k
  simp

/-- Membership in the irrelevant ideal of `ℤ₂[X₀, X₁]` is vanishing constant term. -/
theorem mem_irrelevant_iff_coeff_zero (p : P1Ring) :
    p ∈ (HomogeneousIdeal.irrelevant P1Grading).toIdeal ↔ coeff 0 p = 0 := by
  change (decomposition.decompose' p 0 : P1Ring) = 0 ↔ _
  rw [decomposition.decompose'_apply, homogeneousComponent_zero, C_eq_zero]

/-- The swap preserves the irrelevant ideal. -/
theorem irrelevant_le_map_swapHom :
    HomogeneousIdeal.irrelevant P1Grading ≤ (HomogeneousIdeal.irrelevant P1Grading).map swapHom := by
  intro p hp
  rw [← swapHom_swapHom p]
  refine Ideal.mem_map_of_mem _ ((mem_irrelevant_iff_coeff_zero _).mpr ?_)
  change coeff 0 (rename _ p) = 0
  rw [← constantCoeff_eq, constantCoeff_rename, constantCoeff_eq]
  exact (mem_irrelevant_iff_coeff_zero p).mp hp

/-- The automorphism `[x : y] ↦ [y : x]` of `ℙ¹_{ℤ₂}`. -/
def P1Swap : P1 ⟶ P1 := Proj.map swapHom irrelevant_le_map_swapHom

/-- The swap of `ℙ¹_{ℤ₂}` is an involution. -/
@[reassoc]
theorem P1Swap_comp_P1Swap : P1Swap ≫ P1Swap = 𝟙 P1 := by
  rw [P1Swap, ← Proj.map_comp, ← Proj.map_id]
  congr 1
  exact GradedRingHom.ext swapHom_swapHom

/-- The swap fixes the constants of the degree-`0` localisations. -/
theorem away_map_swapHom_fromZeroRingHom (t : P1Ring) (c : P1Grading 0) :
    Away.map swapHom t (fromZeroRingHom P1Grading _ c) = fromZeroRingHom P1Grading _ c := by
  obtain ⟨a, rfl⟩ := algebraMap_gradeZero_bijective.2 c
  apply val_injective
  change Localization.mk (swapHom (algebraMap ℤ_[2] P1Ring a)) ⟨swapHom 1, _⟩ =
    Localization.mk (algebraMap ℤ_[2] P1Ring a) ⟨1, _⟩
  congr 1
  · exact rename_C _ a
  · exact Subtype.ext (map_one swapHom)

/-- On the chart `D₊(σ t)` the swap of `ℙ¹_{ℤ₂}` is a morphism over `ℤ₂`. -/
theorem awayι_P1Swap_comp_P1ToBase {n : ℕ} (hn : 0 < n) (t : P1Ring) (ht : t ∈ P1Grading n) :
    Proj.awayι P1Grading (swapHom t) (swapHom.map_mem ht) hn ≫ P1Swap ≫ P1ToBase =
      Proj.awayι P1Grading (swapHom t) (swapHom.map_mem ht) hn ≫ P1ToBase := by
  rw [P1Swap, P1ToBase, Proj.awayι_comp_map_assoc swapHom irrelevant_le_map_swapHom hn t ht,
    Proj.awayι_toSpecZero_assoc, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp,
    ← Spec.map_comp]
  congr 1
  ext1
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom]
  exact RingHom.ext fun a ↦ away_map_swapHom_fromZeroRingHom t _

/-- The swap of `ℙ¹_{ℤ₂}` is a morphism over `ℤ₂`. -/
theorem P1Swap_comp_P1ToBase : P1Swap ≫ P1ToBase = P1ToBase :=
  (Proj.mapAffineOpenCover swapHom irrelevant_le_map_swapHom).openCover.hom_ext _ _
    fun s ↦ awayι_P1Swap_comp_P1ToBase s.1.2 s.2.1 s.2.2

/-- The morphism `Spec ℚ₂ ⟶ Spec ℤ₂`. -/
abbrev genericPoint : Spec (.of ℚ_[2]) ⟶ Spec (.of ℤ_[2]) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ_[2] ℚ_[2]))

/-- The base change of the swap to the generic fibre `ℙ¹_{ℚ₂}`. -/
def swapFiber : pullback P1ToBase genericPoint ⟶ pullback P1ToBase genericPoint :=
  pullback.map _ _ _ _ P1Swap (𝟙 _) (𝟙 _)
    (by rw [Category.comp_id, P1Swap_comp_P1ToBase]) (by rw [Category.comp_id, Category.id_comp])

/-- The swap of `ℙ¹_{ℚ₂}` is an involution. -/
theorem swapFiber_comp_swapFiber : swapFiber ≫ swapFiber = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [Category.assoc, swapFiber, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
      P1Swap_comp_P1Swap, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, swapFiber, pullback.lift_snd, Category.comp_id, pullback.lift_snd,
      Category.comp_id, Category.id_comp]

/-- The swap of `ℙ¹_{ℚ₂}` as an automorphism (it is an involution). -/
def swapFiberIso : pullback P1ToBase genericPoint ≅ pullback P1ToBase genericPoint where
  hom := swapFiber
  inv := swapFiber
  hom_inv_id := swapFiber_comp_swapFiber
  inv_hom_id := swapFiber_comp_swapFiber

/-- `ℙ¹_{ℤ₂}` as a regular proper model of `ℙ¹_{ℚ₂}` whose generic fibre is identified
with `ℙ¹_{ℚ₂}` through the swap `[x : y] ↦ [y : x]`. -/
def projectiveLineModelSwapped :
    RegularProperModel ℤ_[2] ℚ_[2] (pullback.snd P1ToBase genericPoint) where
  scheme := P1
  toBase := P1ToBase
  isProper := inferInstance
  flat := inferInstance
  isRegularLocalRing_stalk := isRegularLocalRing_stalk_P1
  genericFiberIso := swapFiberIso
  genericFiberIso_hom_comp := by
    change swapFiber ≫ pullback.snd _ _ = _
    rw [swapFiber, pullback.lift_snd, Category.comp_id]

/-- **A non-identity morphism of models**: the swap `[x : y] ↦ [y : x]` of `ℙ¹_{ℤ₂}` is a morphism
(indeed an isomorphism) of regular proper models of `ℙ¹_{ℚ₂}` from `projectiveLineModelSwapped`
to `projectiveLineModel`: an `ℤ₂`-morphism whose base change to `ℚ₂` carries the first
identification of the generic fibre to the second. Catalogue: nt-def-minimal-regular-model. -/
def swapModelHom :
    RegularProperModel.Hom projectiveLineModelSwapped projectiveLineModel where
  hom := P1Swap
  hom_comp_toBase := P1Swap_comp_P1ToBase
  genericFiber_comm := Category.comp_id _

/-- `X₁ ∉ (X₀)`. -/
theorem X_one_not_mem_span_X_zero : (X 1 : P1Ring) ∉ Ideal.span {(X 0 : P1Ring)} := by
  rw [← Set.image_singleton, mem_ideal_span_X_image]
  intro h
  obtain ⟨k, hk, hk'⟩ := h (Finsupp.single 1 1) (by simp [support_X])
  rw [Set.mem_singleton_iff] at hk
  subst hk
  exact hk' (by simp)

/-- The point `[0 : 1]` of `ℙ¹_{ℤ₂}`: the relevant homogeneous prime `(X₀)`. -/
def pointZeroOne : P1 :=
  show ProjectiveSpectrum P1Grading from
  { asHomogeneousIdeal := ⟨Ideal.span {(X 0 : P1Ring)}, Ideal.homogeneous_span _ _ (by
      rintro _ rfl; exact ⟨1, X_mem_grading 0⟩)⟩
    isPrime := (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime
    not_irrelevant_le := fun h ↦ X_one_not_mem_span_X_zero
      (h ((mem_irrelevant_iff_coeff_zero _).mpr (by simp [coeff_X]))) }

/-- The swap of `ℙ¹_{ℤ₂}` is not the identity: it moves `[0 : 1] ∉ D₊(X₀)` into `D₊(X₀)`. -/
theorem P1Swap_ne_id : P1Swap ≠ 𝟙 P1 := by
  intro h
  have h1 : pointZeroOne ∈ P1Swap ⁻¹ᵁ Proj.basicOpen P1Grading (X 0) := by
    rw [P1Swap, Proj.map_preimage_basicOpen]
    change swapHom (X 0) ∉ Ideal.span {(X 0 : P1Ring)}
    convert X_one_not_mem_span_X_zero
    change rename _ (X 0) = X 1
    rw [rename_X, Equiv.swap_apply_left]
  rw [h] at h1
  exact h1 (Ideal.subset_span rfl)

/-- The morphism of models `swapModelHom` is not the identity of `ℙ¹_{ℤ₂}`. -/
theorem swapModelHom_hom_ne_id : swapModelHom.hom ≠ 𝟙 P1 :=
  P1Swap_ne_id

end P1

end NT.Witnesses.NumberTheory.RationalPoints.Potential

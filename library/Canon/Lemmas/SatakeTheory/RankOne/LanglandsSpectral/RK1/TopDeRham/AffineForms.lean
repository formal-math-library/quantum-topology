import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineSections
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.GermDifferential
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.TopDeRhamCover

/-!
# Functions and forms on affine opens of a curve

The germs at the generic point of the functions on a non-empty open of a smooth projective curve
are the elements regular at its places; on an affine open the differentials are projective, so
their germs are injective, and their image consists of the forms regular at the places of the open.

Original citation: Serre, Algebraic Groups and Class Fields.
See more: Takhtajan, Quantum field theories on algebraic curves I. Additive bosons,
arXiv:0812.0169; Schnell, Algebraic D-modules.

## Main definitions

* `LanglandsSpectral.placesOff`: the places outside an open.

## Main results

* `LanglandsSpectral.mem_range_germAlgHom_iff`: functions.
* `LanglandsSpectral.germDifferential_injective_of_isAffineOpen`,
  `LanglandsSpectral.range_germDifferential`: forms.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite ClassicalLanglands CurveField
  SatakeTheory.RankOne.CurveField
open AlgebraicSet (functionFieldAlgebra Place)
open KaehlerDifferential (D)

namespace SatakeTheory.RankOne.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] DerivedGeometry.sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left] (U : X.left.Opens)
  [Nonempty U]

/-- The places of the curve outside an open. -/
def placesOff : letI := functionFieldAlgebra X.hom; Finset (Place k X.left.functionField) :=
  letI := functionFieldAlgebra X.hom
  (((CurveBridge.finite_compl_of_nonempty X.hom U (Set.nonempty_coe_sort.1 ‹Nonempty U›)).preimage
    Subtype.val_injective.injOn).image (CurveBridge.toPlace X.hom)).toFinset

/-- A place is outside an open exactly when its point is. -/
theorem toPlace_mem_placesOff_iff (x : closedPoints X.left) :
    CurveBridge.toPlace X.hom x ∈ placesOff U ↔ x.1 ∉ U := by
  let _ := functionFieldAlgebra X.hom
  rw [placesOff, Set.Finite.mem_toFinset,
    (CurveBridge.toPlace_injective X.hom).mem_set_image]
  simp

/-- **The germs of the functions on an open are the elements regular at its places.** -/
theorem mem_range_germAlgHom_iff (z : X.left.functionField) :
    letI := functionFieldAlgebra X.hom
    z ∈ Set.range (germAlgHom U) ↔ ∀ P : Place k X.left.functionField, P ∉ placesOff U →
      z ∈ P.ring := by
  let _ := functionFieldAlgebra X.hom
  constructor
  · rintro ⟨a, rfl⟩ P hP
    obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    have hx : x.1 ∈ U := not_not.1 fun h => hP ((toPlace_mem_placesOff_iff U x).2 h)
    exact (CurveBridge.mem_toPlace_ring_iff X.hom x _).2 ⟨X.left.presheaf.germ U x.1 hx a,
      Scheme.algebraMap_germ_eq_germToFunctionField X.left hx a⟩
  · intro h
    obtain ⟨s, hs⟩ := CurveBridge.exists_germToFunctionField_eq (U := U) z fun x hx => by
      rcases CurveBridge.eq_genericPoint_or_isClosed X.hom x with rfl | hcl
      · exact CurveBridge.mem_range_algebraMap_stalk_genericPoint rfl z
      · exact (CurveBridge.mem_toPlace_ring_iff X.hom ⟨x, hcl⟩ z).1
          (h _ fun hP => (toPlace_mem_placesOff_iff U ⟨x, hcl⟩).1 hP hx)
    exact ⟨s, hs⟩

variable [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
/-- The germs of differentials on an affine open are injective. -/
theorem germDifferential_injective_of_isAffineOpen (hU : IsAffineOpen U) :
    Function.Injective (germDifferential U) := by
  let _ := functionFieldAlgebra X.hom
  let _ := (germAlgHom U).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) X.left.functionField :=
    IsScalarTower.of_algebraMap_eq' (germAlgHom U).comp_algebraMap.symm
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : Algebra.Smooth k Γ(X.left, U) := RingHom.smooth_algebraMap.1 <|
    (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)).comp
        (X.hom.smooth_appLE (isAffineOpen_top _) hU _)
  have := AlgebraicGeometry.functionField_isFractionRing_of_isAffineOpen X.left U hU
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors Γ(X.left, U))
    (KaehlerDifferential.map k k Γ(X.left, U) X.left.functionField)).1 hw
  exact (smul_eq_zero.1 hc).resolve_left (nonZeroDivisors.coe_ne_zero c)

/-- **The germs of the differentials on an affine open are the forms regular at its places.** -/
theorem range_germDifferential (hU : IsAffineOpen U) :
    letI := functionFieldAlgebra X.hom
    haveI := CurveBridge.isCurveField X.hom
    Set.range (germDifferential U) = formsOff (placesOff U) := by
  let _ := functionFieldAlgebra X.hom
  have := CurveBridge.isCurveField X.hom
  refine Set.Subset.antisymm ?_ fun ω hω => ?_
  · rintro _ ⟨w, rfl⟩
    refine mem_formsOff.2 fun P hP => ?_
    obtain ⟨x, rfl⟩ := CurveBridge.toPlace_surjective X.hom P
    exact germDifferential_mem_regularForms U w
      (not_not.1 fun h => hP ((toPlace_mem_placesOff_iff U x).2 h))
  let _ := (germAlgHom U).toRingHom.toAlgebra
  have : IsScalarTower k Γ(X.left, U) X.left.functionField :=
    IsScalarTower.of_algebraMap_eq' (germAlgHom U).comp_algebraMap.symm
  let I : Ideal Γ(X.left, U) :=
    { carrier := {a | germAlgHom U a • ω ∈ Set.range (germDifferential U)}
      add_mem' := fun {a b} ⟨v, hv⟩ ⟨w, hw⟩ =>
        ⟨v + w, by rw [map_add, map_add, add_smul, hv, hw]⟩
      zero_mem' := ⟨0, by rw [map_zero, map_zero, zero_smul]⟩
      smul_mem' := fun a b ⟨v, hv⟩ =>
        ⟨a • v, by rw [germDifferential_smul, hv, smul_smul, smul_eq_mul, map_mul]⟩ }
  suffices hI : I = ⊤ by
    obtain ⟨w, hw⟩ : (1 : Γ(X.left, U)) ∈ I := hI ▸ Submodule.mem_top
    exact ⟨w, by rw [hw, map_one, one_smul]⟩
  by_contra hI
  obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hI
  let y : PrimeSpectrum Γ(X.left, U) := ⟨m, hm.isPrime⟩
  have hyU : hU.fromSpec y ∈ U := hU.range_fromSpec.le ⟨y, rfl⟩
  -- a maximal ideal is a closed point
  have hcl : IsClosed ({hU.fromSpec y} : Set X.left) := by
    have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
    have : JacobsonSpace X.left := LocallyOfFiniteType.jacobsonSpace X.hom
    have hy : y ∈ closedPoints (Spec Γ(X.left, U)) :=
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal y).2 hm
    rw [← hU.fromSpec.isOpenEmbedding.preimage_closedPoints] at hy
    exact hy
  let x : closedPoints X.left := ⟨hU.fromSpec y, hcl⟩
  have hx : CurveBridge.toPlace X.hom x ∉ placesOff U := fun h =>
    (toPlace_mem_placesOff_iff U x).1 h hyU
  -- elements regular at the point are fractions
  let _ := TopCat.Presheaf.algebra_section_stalk X.left.presheaf (⟨_, hyU⟩ : U)
  have hloc : IsLocalization.AtPrime (X.left.presheaf.stalk (hU.fromSpec y)) m :=
    hU.isLocalization_stalk' y hyU
  have hfrac : ∀ z ∈ (CurveBridge.toPlace X.hom x).ring,
      ∃ (a : Γ(X.left, U)) (s : Γ(X.left, U)), s ∉ m ∧ germAlgHom U s * z = germAlgHom U a := by
    intro z hz
    obtain ⟨g, rfl⟩ := (CurveBridge.mem_toPlace_ring_iff X.hom x z).1 hz
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj m.primeCompl g
    have hg : ∀ b, algebraMap (X.left.presheaf.stalk (hU.fromSpec y)) X.left.functionField
        (algebraMap Γ(X.left, U) (X.left.presheaf.stalk (hU.fromSpec y)) b) = germAlgHom U b :=
      fun b => Scheme.algebraMap_germ_eq_germToFunctionField X.left hyU b
    refine ⟨a, s, s.2, ?_⟩
    rw [← hg, ← hg, ← h, map_mul, mul_comm]
  -- near the point the form is a combination of differentials of functions
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one (CurveBridge.toPlace X.hom x)
  obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero (D_ne_zero_of_ord_eq_one _ hπ) ω
  obtain ⟨b, t, ht, hf⟩ := hfrac f
    ((smul_D_mem_regularForms_iff _ hπ f).1 (mem_formsOff.1 hω _ hx))
  obtain ⟨a, s, hs, hπa⟩ := hfrac π (mem_ring_of_ord_nonneg _ (by omega))
  refine (Ideal.IsPrime.mul_notMem hm.isPrime ht (Ideal.IsPrime.mul_notMem hm.isPrime hs hs))
    (hIm ⟨b • (s • D k Γ(X.left, U) a - a • D k Γ(X.left, U) s), ?_⟩)
  rw [germDifferential_smul, map_sub, germDifferential_smul, germDifferential_smul,
    germDifferential_D, germDifferential_D, ← hπa, Derivation.leibniz, map_mul, map_mul, ← hf]
  simp only [smul_sub, smul_add, smul_smul]
  module

end SatakeTheory.RankOne.LanglandsSpectral

end

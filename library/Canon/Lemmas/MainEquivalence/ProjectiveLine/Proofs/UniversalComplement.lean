import Canon.Lemmas.MainEquivalence.Crystals.Proofs.CompactCrystals
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.Immersions
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Proofs.LineComplement
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.UniversalCofibres
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TransportFormula
import Canon.Lemmas.SatakeTheory.IndProper.Proofs.ProjectiveLine

/-!
# The two adjoints of inverse image along a projective line

Inverse image of crystals along the product of a smooth affine scheme with the projective line has a
left and a right adjoint, and the right one is the left one up to a shift. This is a property of the
universal arrows `F ⟶ p^* N`: all maps to `p^* N` from inverse images are sums of one through `F`
and an inverse image. It holds if it does for compact generators, and these are the part of the
inverse image of the free crystal on the section at infinity, and a crystal that is free on the
complement and has no maps to inverse images and from them.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.lineInfinity`: the section at infinity.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.range_lineInfinity`: it is the complement of a chart.
* `SatakeTheory.CoarseFunctor.Joint.factorsFiniteSums_of_charts`: compact crystals.
* `SatakeTheory.CoarseFunctor.Joint.isComplement_of_generator`: the two adjoints agree.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory DerivedGeometry LaurentPolynomial Limits Polynomial
open CategoryTheory.Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open SatakeTheory.ProjectiveLine (isUniversallyLeftAdjointable_projectiveLine)

namespace SatakeTheory.CoarseFunctor.Joint

attribute [local instance] commShiftHoPull hasCoproducts_crystals

variable (k R : Type u) [Field k] [CommRing R] [Algebra k R]

/-- The projection of the product with the projective line. -/
abbrev lineBase : lineProduct k R ⟶ spec k R :=
  productProjection (spec k R) (projectiveLine k).hom

/-- **The section at infinity** of the product with the projective line. -/
def lineInfinity : spec k R ⟶ lineProduct k R :=
  specMap ((aeval (0 : R)).restrictScalars k) ≫ productChart k R 1

theorem lineInfinity_comp : lineInfinity k R ≫ lineBase k R = 𝟙 _ := by
  have h : ((aeval (0 : R)).restrictScalars k).comp CAlgHom = AlgHom.id k R :=
    AlgHom.ext fun x => aeval_C _ x
  rw [lineInfinity, Category.assoc, productChart_comp, specMap_comp, h]
  exact (algSpec (CommRingCat.of k)).map_id _

instance isClosedImmersion_lineInfinity : IsClosedImmersion (lineInfinity k R).left := by
  have : IsClosedImmersion ((lineInfinity k R).left ≫ (lineBase k R).left) := by
    rw [← Over.comp_left, lineInfinity_comp]
    exact inferInstanceAs (IsClosedImmersion (𝟙 (spec k R).left))
  exact IsClosedImmersion.of_comp _ (lineBase k R).left

/-- **The section at infinity is the complement of a chart.** -/
theorem range_lineInfinity :
    Set.range (lineInfinity k R).left = (Set.range (productChart k R 0).left)ᶜ := by
  let e : R[X] →ₐ[k] R := (aeval (0 : R)).restrictScalars k
  have he : Function.Surjective e := fun r => ⟨C r, aeval_C _ r⟩
  let f₀ : R[X] →ₐ[k] R[T;T⁻¹] := toLaurentAlg.restrictScalars k
  let f₁ : R[X] →ₐ[k] R[T;T⁻¹] :=
    (invert.toAlgHom.comp toLaurentAlg : R[X] →ₐ[R] R[T;T⁻¹]).restrictScalars k
  have h : IsLaurentPair f₀ f₁ := isLaurentPair_toLaurentAlg
  refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨y, rfl⟩ ⟨z, hz⟩
    obtain ⟨w, -, hw⟩ := Scheme.exists_preimage_of_isPullback
      ((isPullback_specMap_productChart h).map (Over.forget _)) z ((specMap e).left y) hz
    let w : PrimeSpectrum R[T;T⁻¹] := w
    let y : PrimeSpectrum R := y
    have h₁ : X ∈ (PrimeSpectrum.comap e.toRingHom y).asIdeal :=
      Ideal.mem_comap.2 ((congrArg (· ∈ y.asIdeal) (aeval_X (0 : R))).mpr y.asIdeal.zero_mem)
    have h₂ : PrimeSpectrum.comap f₁.toRingHom w = PrimeSpectrum.comap e.toRingHom y := hw
    have h₃ : X ∈ (PrimeSpectrum.comap f₁.toRingHom w).asIdeal := h₂ ▸ h₁
    exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (h.apply_X ▸ w.asIdeal.mul_mem_left _ h₃))
  · obtain ⟨z, rfl⟩ := (mem_range_productChart k R x).resolve_left hx
    let z : PrimeSpectrum R[X] := z
    have hz : X ∈ z.asIdeal := by
      by_contra hX
      let := f₁.toRingHom.toAlgebra
      have := h.away₁
      obtain ⟨w, hw⟩ := (PrimeSpectrum.localization_away_comap_range R[T;T⁻¹] (X : R[X])).ge hX
      exact hx ⟨(specMap f₀).left w, (congrArg (fun f : _ ⟶ lineProduct k R => f.left w)
        (isPullback_specMap_productChart h).w).trans (congrArg (productChart k R 1).left hw)⟩
    obtain ⟨y, hy⟩ : z ∈ Set.range (PrimeSpectrum.comap e.toRingHom) := by
      rw [range_comap_of_surjective _ _ he]
      intro p hp
      obtain ⟨q, rfl⟩ := X_dvd_iff.2 ((coeff_zero_eq_aeval_zero p).trans hp)
      exact z.asIdeal.mul_mem_right _ hz
    exact ⟨y, congrArg (productChart k R 1).left hy⟩

instance isSeparated_lineProduct : IsSeparated (lineProduct k R).hom :=
  inferInstanceAs (IsSeparated (pullback.fst (spec k R).hom (projectiveLine k).hom ≫ _))

instance quasiCompact_lineProduct : QuasiCompact (lineProduct k R).hom :=
  inferInstanceAs (QuasiCompact (pullback.fst (spec k R).hom (projectiveLine k).hom ≫ _))

instance locallyOfFiniteType_lineProduct [Algebra.FiniteType k R] :
    LocallyOfFiniteType (lineProduct k R).hom :=
  have : LocallyOfFiniteType (spec k R).hom := locallyOfFiniteType_specOverSpec (A := .of R)
  inferInstanceAs (LocallyOfFiniteType (pullback.fst (spec k R).hom (projectiveLine k).hom ≫ _))

variable [CharZero k]

/-- **Inverse image along a projective line** has a left adjoint. -/
theorem isRightAdjoint_inverse_lineBase : (inverse (pointsMap (lineBase k R))).IsRightAdjoint := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  obtain ⟨l, -, ⟨adj⟩⟩ := exists_isSheafPush_adjunction
    (φ := ClassicalPrestack.deRhamMap (ClassicalPrestack.ofFunctorMap (pointsMap (lineBase k R))))
    (isUniversallyLeftAdjointable_projectiveLine.schemeDeRham_productProjection (spec k R))
  exact ⟨_, ⟨adj⟩⟩

theorem inverse_lineBase_infinity :
    inverse (pointsMap (lineBase k R)) ⋙ inverse (pointsMap (lineInfinity k R)) = 𝟭 _ := by
  rw [← inverse_comp, ← Functor.map_comp, lineInfinity_comp, inverse_schemePoints_map_id]

variable {k R} in
/-- **Compact crystals on the product with the projective line** are those that are compact on the
charts. -/
theorem factorsFiniteSums_of_charts {F : Crystals ((Scheme.schemePoints (.of k)).obj
    (lineProduct k R))} (hF : ∀ l, factorsFiniteSums.{u} _
      ((inverse (pointsMap (productChart k R l))).obj F)) : factorsFiniteSums.{u} _ F := by
  let f₀ : R[X] →ₐ[k] R[T;T⁻¹] := toLaurentAlg.restrictScalars k
  let f₁ : R[X] →ₐ[k] R[T;T⁻¹] :=
    (invert.toAlgHom.comp toLaurentAlg : R[X] →ₐ[R] R[T;T⁻¹]).restrictScalars k
  have h : IsLaurentPair f₀ f₁ := isLaurentPair_toLaurentAlg
  obtain ⟨P, -⟩ : ∃ P : GluedPair (inverse (pointsMap (productChart k R 0)))
      (inverse (pointsMap (productChart k R 1))) (inverse (pointsMap (specMap f₀)))
        (inverse (pointsMap (specMap f₁))), P.CommutesWithShift :=
    exists_commutesWithShift (isPullback_specMap_productChart h) (mem_range_productChart k R)
  have h₀ : f₀.toRingHom.Smooth :=
    letI := f₀.toRingHom.toAlgebra
    haveI := h.away₀
    (RingHom.smooth_algebraMap (R := R[X]) (S := R[T;T⁻¹])).2
      (Algebra.Smooth.of_isLocalization_Away X)
  have : (inverse (pointsMap (productChart k R 0))).IsTriangulated := isTriangulated_hoPull _
  have : (inverse (pointsMap (productChart k R 1))).IsTriangulated := isTriangulated_hoPull _
  have : (inverse (pointsMap (specMap f₁))).IsTriangulated := isTriangulated_hoPull _
  exact P.factorsFiniteSums_of_parts (hF 0) (hF 1) ((factorsFiniteSums.{u} _).prop_of_iso
    ((inverse (pointsMap (specMap f₀))).mapIso (((inverse (pointsMap
      (productChart k R 0))).commShiftIso (1 : ℤ)).app _).symm)
    (factorsFiniteSums_inverse h₀ ((factorsFiniteSums.{u} _).le_shift (1 : ℤ) _ (hF 0))))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Algebra.Smooth k R]

/-- **The inverse image of the free crystal** on the product with the projective line is compact. -/
theorem factorsFiniteSums_inverse_lineBase :
    factorsFiniteSums.{u} _ ((inverse (pointsMap (lineBase k R))).obj (freeCrystal k R)) :=
  factorsFiniteSums_of_charts fun l => by
    have hC : (CAlgHom (R := k) (A := R)).toRingHom.Smooth :=
      (RingHom.smooth_algebraMap (R := R) (S := R[X])).2 {}
    have h₁ := factorsFiniteSums_inverse hC (factorsFiniteSums_freeCrystal k R)
    have h₂ : inverse (pointsMap (specMap CAlgHom)) =
        inverse (pointsMap (lineBase k R)) ⋙ inverse (pointsMap (productChart k R l)) := by
      rw [← inverse_comp, ← Functor.map_comp, productChart_comp]
    rw [h₂] at h₁
    exact h₁

/-- Inverse image along a projective line has a right adjoint that preserves coproducts. -/
theorem exists_rightAdjoint_inverse_lineBase :
    ∃ (Q : _ ⥤ _) (_ : inverse (pointsMap (lineBase k R)) ⊣ Q),
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) Q := by
  have : LocallyOfFiniteType (spec k R).hom := locallyOfFiniteType_specOverSpec (A := .of R)
  have := isSeparated_algSpec (CommAlgCat.of k R)
  have := locallySmall_crystals (spec k R)
  have := locallySmall_crystals (lineProduct k R)
  have : (inverse (pointsMap (lineBase k R))).IsTriangulated := isTriangulated_hoPull _
  have := isLeftAdjoint_of_compact_generators.{u} (F := inverse (pointsMap (lineBase k R)))
    (fun _ : PUnit => freeCrystal k R) (fun _ => factorsFiniteSums_freeCrystal k R)
    fun _ h => isZero_of_freeCrystal (h PUnit.unit)
  have adj := Adjunction.ofIsLeftAdjoint (inverse (pointsMap (lineBase k R)))
  have := adj.right_adjoint_additive
  refine ⟨_, adj, preservesCoproducts_of_compact adj (fun n : ℤ => (freeCrystal k R)⟦n⟧)
    (fun n m => ⟨n + m, ⟨(shiftFunctorAdd _ n m).app _⟩⟩) (fun _ h => isZero_of_freeCrystal h)
    (fun n => (factorsFiniteSums.{u} _).le_shift n _ (factorsFiniteSums_freeCrystal k R))
    fun n => (factorsFiniteSums.{u} _).prop_of_iso
      (((inverse (pointsMap (lineBase k R))).commShiftIso n).app _).symm
      ((factorsFiniteSums.{u} _).le_shift n _ (factorsFiniteSums_inverse_lineBase k R))⟩

variable {k R}

/-- **The two adjoints of inverse image along a projective line agree up to a shift**, if there is a
compact crystal that is free on a chart and has no maps to inverse images and from them. -/
theorem isComplement_of_generator
    {G F : Crystals ((Scheme.schemePoints (.of k)).obj (lineProduct k R))}
    (hG : factorsFiniteSums.{u} _ G)
    (hG' : Nonempty ((inverse (pointsMap (productChart k R 0))).obj G ≅ freeCrystal k R[X]))
    (h₁ : ∀ N (f : (inverse (pointsMap (lineBase k R))).obj N ⟶ G), f = 0)
    (h₂ : ∀ N (f : G ⟶ (inverse (pointsMap (lineBase k R))).obj N), f = 0) {N : AffineCrystals k R}
    {c : F ⟶ (inverse (pointsMap (lineBase k R))).obj N}
    (hc : (inverse (pointsMap (lineBase k R))).IsUniversalArrowTo c) :
    (inverse (pointsMap (lineBase k R))).IsComplement c := by
  let P := inverse (pointsMap (lineBase k R))
  let i := inverse (pointsMap (lineInfinity k R))
  let j := inverse (pointsMap (productChart k R 0))
  let U := freeCrystal k R
  have := locallySmall_crystals (lineProduct k R)
  have : P.IsTriangulated := isTriangulated_hoPull _
  have : i.IsTriangulated := isTriangulated_hoPull _
  have : j.IsTriangulated := isTriangulated_hoPull _
  have : P.IsRightAdjoint := isRightAdjoint_inverse_lineBase k R
  obtain ⟨Q, adj, _⟩ := exists_rightAdjoint_inverse_lineBase k R
  have hr := range_lineInfinity k R
  have hj (M M' : AffineCrystals k R) := bijective_inverse_map_map (productChart_comp k R 0) M M'
  -- the part of the inverse image of the free crystal at infinity
  obtain ⟨A, a, hA, ha, hu, hca⟩ := exists_isComplement_of_immersions (lineBase k R)
    (lineInfinity k R) (productChart k R 0) hr (by rw [inverse_lineBase_infinity]; exact .id _)
    { preimage f := ((hj _ _).2 f).choose
      map_preimage f := ((hj _ _).2 f).choose_spec
      preimage_map f := (hj _ _).1 ((hj _ _).2 _).choose_spec } U
  let e : i.obj A ≅ U := @asIso _ _ _ _ (i.map a) ha ≪≫
    eqToIso (Functor.congr_obj (inverse_lineBase_infinity k R) U)
  have he : i.IsUniversalArrowTo e.inv := fun X =>
    (e.homFromEquiv.bijective.comp (bijective_inverse_map_of_isZero_open _ _ hr hA) :)
  have hA' : factorsFiniteSums.{u} _ A :=
    factorsFiniteSums_of_isUniversalArrowTo he (factorsFiniteSums_freeCrystal k R)
  -- the two crystals detect zero objects
  have hgen (X) (hX : ∀ (n : ℤ) (f : A⟦n⟧ ⟶ X), f = 0) (hX' : ∀ (n : ℤ) (f : G⟦n⟧ ⟶ X), f = 0) :
      IsZero X := by
    have hi : IsZero (i.obj X) := isZero_of_freeCrystal fun n f => by
      obtain ⟨g, rfl⟩ := (he.shift n X).2 f
      simp [hX n g]
    have hb {M} := bijective_inverse_map_of_isZero_closed _ _ hr (M := M) hi
    refine (IsZero.iff_id_eq_zero _).2 (hb.1 ((isZero_of_freeCrystal fun n f => ?_).eq_of_src _ _))
    let e' : j.obj (G⟦n⟧) ≅ (freeCrystal k R[X])⟦n⟧ :=
      (j.commShiftIso n).app G ≪≫ (shiftFunctor _ n).mapIso hG'.some
    obtain ⟨g, hg⟩ := hb.2 (e'.hom ≫ f)
    rw [← cancel_epi e'.hom, ← hg, hX' n g, Limits.comp_zero]
    exact Functor.map_zero _ _ _
  have hfin {M : Crystals ((Scheme.schemePoints (.of k)).obj (lineProduct k R))}
      (hM : factorsFiniteSums.{u} _ M) (n : ℤ) : CompactLocalizing.finitelySupported.{u} _ (M⟦n⟧) :=
    CompactLocalizing.finitelySupported_of_factorsFiniteSums
      ((factorsFiniteSums.{u} _).le_shift n _ hM)
  have hcG : ∃ (M : AffineCrystals k R) (c : G ⟶ P.obj M), P.IsUniversalArrowTo c ∧
      P.IsComplement c := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := AffineCrystals k R)
    exact ⟨Z, 0, fun W => ⟨fun _ _ _ => hZ.eq_of_src _ _, fun g =>
      ⟨0, Limits.zero_comp.trans (h₂ W g).symm⟩⟩, Functor.isComplement_of_isZero hZ h₁ 0⟩
  refine Functor.isComplement_of_compact_generators.{u} (Adjunction.ofIsRightAdjoint P) adj
    (fun b : ULift.{u} Bool => cond b.down A G) ?_ (fun X h => hgen X (h ⟨true⟩) (h ⟨false⟩)) ?_ hc
  · rintro ⟨_ | _⟩ n
    exacts [hfin hG n, hfin hA' n]
  · rintro ⟨_ | _⟩
    exacts [hcG, ⟨U, a, hu, hca⟩]

end SatakeTheory.CoarseFunctor.Joint

end

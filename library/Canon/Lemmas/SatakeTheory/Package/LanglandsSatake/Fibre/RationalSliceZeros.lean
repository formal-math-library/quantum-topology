import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.CategoryTheory.Sites.ConcreteSheafification
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLiftCut
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyLiftGeneric

/-!
# A slice is the zero set of a function of the parameters

If a rational point of the parameters is the only zero of a function `r`, the slice at it is the
zero set of the pullback of `r`, and the cut of a family with a module for fibre in degree one is
the cut of the inverse image of that module. For the lift in a family where the roots are apart
this is the direct image along the torsor of the pullback to lattices and jets.

## Main results

* `LanglandsSatake.preimage_rationalSlice_basicOpen`
* `LanglandsSatake.exists_comp_rationalSlice_eq`
* `LanglandsSatake.nonempty_cutTarget_iso_sliceImage_rationalSlice`
* `LanglandsSatake.nonempty_cutTarget_familyLift_iso_sliceImage`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra.Smooth k R]

/-- The pullback to a product of a function of the parameters. -/
abbrev parameterFunction {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (X : Over (Spec (CommRingCat.of k))) (r : R) :
    Γ((X ⨯ baseOver k R).left, ⊤) :=
  (prod.snd : X ⨯ baseOver k R ⟶ _).left.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)

variable (φ : R →ₐ[k] k) {r : R}

omit [Algebra.Smooth k R] in
/-- A point is off the zeros of `r` when its parameter is. -/
theorem mem_basicOpen_parameterFunction {X : Over (Spec (CommRingCat.of k))}
    (z : ↥(X ⨯ baseOver k R).left) :
    z ∈ (X ⨯ baseOver k R).left.basicOpen (parameterFunction X r) ↔
      (prod.snd : X ⨯ baseOver k R ⟶ _).left z ∈ PrimeSpectrum.basicOpen r := by
  rw [← Scheme.preimage_basicOpen_top]
  exact SetLike.ext_iff.1 (basicOpen_eq_of_affine (R := CommRingCat.of R) r)
    ((prod.snd : X ⨯ baseOver k R ⟶ _).left z)

omit [Algebra.Smooth k R] in
/-- **The slice lies in the zeros** of a function vanishing at its point. -/
theorem preimage_rationalSlice_basicOpen (h0 : φ r = 0) (X : Over (Spec (CommRingCat.of k))) :
    (rationalSlice φ X).left ⁻¹ᵁ
      (X ⨯ baseOver k R).left.basicOpen (parameterFunction X r) = ⊥ := by
  ext z
  refine iff_of_false (fun hz => ?_) (fun h => h)
  have h := (mem_basicOpen_parameterFunction _).1 hz
  change (rationalSlice φ X ≫ prod.snd).left z ∈ PrimeSpectrum.basicOpen r at h
  rw [rationalSlice, prod.lift_snd] at h
  exact h (by
    change φ r ∈ ((toBaseOver X).left z).asIdeal
    rw [h0]
    exact Submodule.zero_mem _)

/-- **Zeros are on the slice** when its point is the only zero. -/
theorem exists_comp_rationalSlice_eq (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
    (X : SmoothVariety k) (x : point ⟶ prodVariety X (parameterVariety k R))
    (hx : pointImage x ∉ (X.obj ⨯ baseOver k R).left.basicOpen (parameterFunction X.obj r)) :
    ∃ x' : point ⟶ X, x' ≫ (ObjectProperty.homMk (rationalSlice φ X.obj) :
      X ⟶ prodVariety X (parameterVariety k R)) = x := by
  obtain ⟨φ', hφ'⟩ := exists_algHom_of_point (Z := (point (k := k)).obj)
    (x := (𝟙 _ : Spec (CommRingCat.of k) ⟶ (point (k := k)).obj.left)) (K := R)
    ((Category.id_comp _).trans (Spec.map_id (CommRingCat.of k)).symm) (x.hom ≫ prod.snd)
  replace hφ' := (Category.id_comp _).symm.trans hφ'
  obtain rfl : φ' = φ := huniq φ' (by
    by_contra h
    refine hx ((mem_basicOpen_parameterFunction _).2 ?_)
    have e := congrArg (fun f : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R) =>
      f (default : PrimeSpectrum k)) hφ'
    refine Eq.subst (motive := fun y => y ∈ PrimeSpectrum.basicOpen r) e.symm ?_
    intro hm
    have hm' : φ' r ∈ (default : PrimeSpectrum k).asIdeal := hm
    exact h (by simpa [Ideal.eq_bot_of_prime (default : PrimeSpectrum k).asIdeal] using hm'))
  refine ⟨x ≫ prodVarietyFst X (parameterVariety k R), ObjectProperty.hom_ext _ ?_⟩
  change (x.hom ≫ prod.fst) ≫ rationalSlice φ' X.obj = x.hom
  refine Limits.prod.hom_ext ?_ ?_
  · rw [Category.assoc, rationalSlice, prod.lift_fst, Category.comp_id]
    rfl
  · rw [Category.assoc, rationalSlice, prod.lift_snd, ← Category.assoc, comp_toBaseOver]
    refine Over.OverMorphism.ext (Eq.trans ?_ hφ'.symm)
    simp [toBaseOver, baseMap, point]

section Cut

variable [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)

attribute [local instance] SheafOfModules.hasExt

include I in
/-- **The cut of a module at a slice is the cut of the inverse image of its fibre.** -/
theorem nonempty_cutTarget_iso_sliceImage_rationalSlice (h0 : φ r = 0)
    (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
    (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) (X : SmoothVariety k)
    [Smooth X.obj.hom] [Smooth (X.obj ⨯ baseOver k R).hom]
    {K : SheafOfModules.{u} (differentialOperatorSheaf (X.obj ⨯ baseOver k R))}
    (hK : IsHolonomicDModule K)
    {θ : SheafOfModules.{u} (differentialOperatorSheaf X.obj)}
    (e : (shriekPullback (rationalSlice φ X.obj)).obj ((singleFunctor _ 0).obj K) ≅
      (singleFunctor _ (1 : ℤ)).obj θ) :
    Nonempty ((cutTarget (parameterFunction X.obj r)).obj K ≅
      (sliceImage (prod.fst : X.obj ⨯ baseOver k R ⟶ _) (parameterFunction X.obj r)).obj θ) := by
  let S := parameterVariety k R
  let i : X ⟶ prodVariety X S := ObjectProperty.homMk (rationalSlice φ X.obj)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  have : SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst X S)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_prodVariety X S).flip hd
  exact nonempty_cutTarget_iso_sliceImage_fibre I (Z := prodVariety X S) (Z₀ := X)
    (Xz := X.obj ⨯ baseOver k R) (Xz₀ := X.obj) rfl rfl i (prodVarietyFst X S) HEq.rfl HEq.rfl
    (ObjectProperty.hom_ext _ (prod.lift_fst _ _)) _ (preimage_rationalSlice_basicOpen φ h0 X.obj)
    (fun t ht => by cases ht; exact exists_comp_rationalSlice_eq φ huniq X) hK e

end Cut

section Lift

open Polynomial

variable {H : Type u} [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {N a : ℕ} {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'}
  {r' q : R'[X]} (hs : IsUnit s') (hq : IsRootMultiplier N a s' r' q) (ψ : R' →ₐ[k] k)
  [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
  [ConnectedSpace (PrimeSpectrum H)] {X₀ : Type u} [AddCommGroup X₀] [Module.Free ℤ X₀]
  [Module.Finite ℤ X₀]

attribute [local instance] smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver
  quasiCompact_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient
  smooth_latticeAmbient_jets SheafOfModules.hasExt

/-- **The cut of `L_S A` where the roots are apart** is the direct image along the torsor of the
pullback of `A` to lattices and jets. -/
theorem nonempty_cutTarget_familyLift_iso_sliceImage {h f : R[X]} (hh : h.Monic)
    (hhN : h.natDegree = N) (hf : f.Monic) (hfa : f.natDegree = a)
    (eh : h.map φ.toRingHom = X ^ N)
    (ef : f.map φ.toRingHom = (X - C (ψ s')) ^ a)
    (hd : SmoothOfRelativeDimension 1 (baseOver k R).hom) (h0 : φ r = 0)
    (huniq : ∀ φ' : R →ₐ[k] k, φ' r = 0 → φ' = φ)
    {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hA : IsHolonomicDModule A) (hG : HopfAlgebra.IsReductive k H)
    (P : HopfAlgebra.BorelTorus k H X₀) {t : R} (hφ : φ t = ψ s')
    (hclosed : (familyTorsor ρ a (N + a) N t :
        Set (graphAmbient ρ a (N + a) ⨯ baseOver k R).left) ∩ closedPoints _ ⊆
      twistedPoints ρ a (N + a) N t)
    (hL : IsZero ((restrictModules
      (⟨(closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g}))ᶜ, isClosed_closure.isOpen_compl⟩ :
        Opens (ρ.latticeAmbient N k).left.toTopCat)
      (differentialOperatorSheaf (ρ.latticeAmbient N k))).obj A))
    (hC : letI : ∀ T : Over (Spec (CommRingCat.of k)),
          HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
        fun _ => HasDerivedCategory.standard _
      ∀ m, m ≠ -(jetsDimension k H (2 * a) : ℤ) → IsZero ((homologyFunctor _ m).obj
        ((derivedSupportedSections (familyTorsor ρ a (N + a) N t) _).obj
          ((shriekPullback (familyLattice ρ (N + a) f hf hfa)).obj ((singleFunctor _ 0).obj
            ((pushforwardDModule (familyInclusion ρ rfl h f hh hhN hf hfa)).obj
              ((modulePullback (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k R ⟶ _)).obj A))))))) :
    Nonempty ((cutTarget (parameterFunction (graphAmbient ρ a (N + a)) r)).obj
        ((familyLift ρ h f hh hhN hf hfa rfl (familyTorsor ρ a (N + a) N t)).obj A) ≅
      (sliceImage (prod.fst : graphAmbient ρ a (N + a) ⨯ baseOver k R ⟶ _)
          (parameterFunction (graphAmbient ρ a (N + a)) r)).obj
        ((pushforwardDModule (rootSlice ρ hs hq ψ)).obj ((modulePullback (prod.fst :
          ρ.latticeAmbient N k ⨯ affineJetScheme k H (2 * a) ⟶ _)).obj A))) := by
  let : ∀ T : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf T)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨I⟩ := nonempty_holonomicInputs (holonomicPreservation.{u + 1} (k := k))
  obtain ⟨e⟩ := nonempty_shriekPullback_familyLift_familyTorsor_iso ρ hs hq ψ hh hhN hf hfa φ eh ef
    hd hA hG P hφ hclosed hL hC
  let S := parameterVariety k R
  let Z := graphVariety ρ a (N + a)
  let i : Z ⟶ prodVariety Z S := ObjectProperty.homMk (rationalSlice φ _)
  have : IsClosedImmersion (toSchemeHom i) := isClosedImmersion_rationalSlice φ _
  have : SmoothOfRelativeDimension 1 (toSchemeHom (prodVarietyFst Z S)) :=
    (smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)).of_isPullback
      (isPullback_prodVariety Z S).flip hd
  exact nonempty_cutTarget_iso_sliceImage_fibre I (Z := prodVariety Z S) (Z₀ := Z)
    (Xz := graphAmbient ρ a (N + a) ⨯ baseOver k R) (Xz₀ := graphAmbient ρ a (N + a)) rfl rfl i
    (prodVarietyFst Z S) HEq.rfl HEq.rfl (ObjectProperty.hom_ext _ (prod.lift_fst _ _)) _
    (preimage_rationalSlice_basicOpen φ h0 _)
    (fun t ht => by cases ht; exact exists_comp_rationalSlice_eq φ huniq Z)
    (isHolonomicDModule_familyLift ρ h f hh hhN hf hfa rfl (familyTorsor ρ a (N + a) N t) hA) e

end Lift

end SatakePackage.LanglandsSatake

end

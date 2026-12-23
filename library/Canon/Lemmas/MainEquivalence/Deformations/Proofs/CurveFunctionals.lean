import Canon.Lemmas.MainEquivalence.Deformations.Proofs.AffineCoefficients
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.SectionsOverCurve
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.TraceFunctional

/-!
# Functionals on maps from bundles on a curve to the base

Let `S` be a prestack that is contractible over all algebras, and `X` a smooth projective curve.  By
duality there is one functional `ν` on the maps from the unit of `S × X_dR` to the sheaf `k[2]`, so
that the functionals on the maps from a vector bundle to `k[2]` are given by the sections of the
bundle.  It does not vanish on the class of a point of the curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_curveFunctional`: the functional.
* `SatakeTheory.MainEquivalence.IsPointClass.eq_zero_of_comp_map`: the class of a point.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat
  AlgebraicGeometry LanglandsSpectral LanglandsSpectral.RankOne LanglandsStatement
  SatakeTheory.Tori
open SatakeTheory.CoarseFunctor hiding toColours
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra quasicategory_underlyingSSet_qcohMonoidal
  preadditive_hoQCoh hasShift_hoQCoh hasZeroObject_hoQCoh additive_shift_hoQCoh
  pretriangulated_hoQCoh preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftPullback
  isTriangulated_pullbackColourMap linearColours linear_pullbackColourMap commShiftToColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- Pullbacks keep the shifts of the unit. -/
theorem nonempty_pullbackColourMap_iso_shift {Y Y' : Prestack k} (f : Y' ⟶ Y) {n : ℤ}
    {L : ColoursQCoh hm Y} (i : Nonempty (L ≅ (𝟙_ _)⟦n⟧)) :
    Nonempty ((pullbackColourMap hm f).obj L ≅ (𝟙_ _)⟦n⟧) :=
  let F := pullbackColourMap hm f
  i.map fun i => F.mapIso i ≪≫ (F.commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (Functor.Monoidal.εIso F).symm

variable {X : Over (Spec (CommRingCat.of k))} {S : Prestack k}
  (hS : IsPointwiseEquivalence (toPoint S)) {L : ColoursQCoh hm S}
  (i : Nonempty (L ≅ (𝟙_ _)⟦(2 : ℤ)⟧))

include hS i in
variable (X) in
/-- **Duality over a curve**: one functional, and the sections of a bundle, give all functionals on
the maps of degree two from the bundle to the base. -/
theorem exists_curveFunctional [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] :
    ∃ ν : Module.Dual k (𝟙_ _ ⟶ (pullbackColourMap hm
        (prod.fst S (tuplesDeRham X PUnit.{u + 1}))).obj L),
      (∀ c, ν c = 0 → c = 0) ∧ ∀ (E E' : ColoursQCoh hm _) [ExactPairing E E']
        (A : Module.Dual k (E ⟶ _)), ∃ s, ∀ κ, A κ = ν (s ≫ κ) := by
  have : IsIso (entryPoint X (PUnit.unit : PUnit.{u + 1})) := isIso_entryPoint_default X
  let p : prod S (tuplesDeRham X PUnit.{u + 1}) ⟶ (schemePrestack X).deRham :=
    prod.snd S _ ≫ entryPoint X PUnit.unit
  have : (pullbackColourMap hm p).IsEquivalence :=
    isEquivalence_pullbackColourMap hm p (isEquivalence_points_of_isPointwiseEquivalence
      ((isPointwiseEquivalence_prodSnd hS _).comp
        (isPointwiseEquivalence_of_isIso (entryPoint X (PUnit.unit : PUnit.{u + 1})))))
  obtain ⟨ν, hν⟩ := exists_traceFunctional hm p
  obtain ⟨j⟩ := nonempty_pullbackColourMap_iso_shift (prod.fst S (tuplesDeRham X PUnit.{u + 1})) i
  have key (E E' : ColoursQCoh hm (prod S (tuplesDeRham X PUnit.{u + 1}))) [ExactPairing E E']
      (A : Module.Dual k (E ⟶ (pullbackColourMap hm (prod.fst S _)).obj L)) :
      ∃ s, ∀ κ, A κ = ν ((s ≫ κ) ≫ j.hom) := by
    obtain ⟨s, hs⟩ := (hν E E').2 (A ∘ₗ Linear.rightComp k _ j.inv)
    refine ⟨s, fun κ => ?_⟩
    have h : ν (s ≫ κ ≫ j.hom) = A ((κ ≫ j.hom) ≫ j.inv) := LinearMap.congr_fun hs (κ ≫ j.hom)
    rw [Category.assoc, h, Category.assoc, j.hom_inv_id, Category.comp_id]
  refine ⟨ν ∘ₗ Linear.rightComp k _ j.hom, fun c hc => ?_, key⟩
  refine (Module.forall_dual_apply_eq_zero_iff k c).1 fun A => ?_
  obtain ⟨s, hs⟩ := key (𝟙_ _) (𝟙_ _) A
  obtain ⟨r, rfl⟩ := exists_eq_smul_of_isPointwiseEquivalence hS s
  have h : ν (c ≫ j.hom) = 0 := hc
  rw [hs, Linear.smul_comp, Category.id_comp, Linear.smul_comp, map_smul, h, smul_zero]

variable {z : point k ⟶ tuplesDeRham X PUnit.{u + 1}}
  {G : sheafColours (tuplesDeRham X PUnit.{u + 1})} {ℓ : sheafColours (point k)} {τ : 𝟙_ _ ⟶ G}
  {χ : G ⟶ (constantColour _).obj ℓ}

variable (hm S τ χ) in
/-- The class of a point on the product with a prestack. -/
abbrev pointClass : 𝟙_ (ColoursQCoh hm (prod S (tuplesDeRham X PUnit.{u + 1}))) ⟶
    (pullbackColourMap hm (prod.fst S _)).obj ((pullbackColourMap hm (toPoint S)).obj ℓ) :=
  (Functor.LaxMonoidal.ε _ ≫ (LanglandsSpectral.colourPullback (prod.snd S _)).map (τ ≫ χ)) ≫
    eqToHom ((colourPullback_constantColour _ ℓ).trans (colourPullback_constantColour _ ℓ).symm)

include hS in
/-- The class of a point is not zero. -/
theorem IsPointClass.pointClass_ne_zero (hz : IsPointClass z τ χ) : pointClass hm S τ χ ≠ 0 := by
  have := isEquivalence_pullbackColourMap hm _ (isEquivalence_points_of_isPointwiseEquivalence
    (isPointwiseEquivalence_prodSnd hS (tuplesDeRham X PUnit.{u + 1})))
  let q : ColoursQCoh hm _ ⥤ ColoursQCoh hm (prod S (tuplesDeRham X PUnit.{u + 1})) :=
    pullbackColourMap hm (prod.snd S _)
  let w : q.obj ((constantColour _).obj ℓ) ⟶ (pullbackColourMap hm (prod.fst S _)).obj
      ((constantColour S).obj ℓ) :=
    eqToHom ((colourPullback_constantColour _ ℓ).trans (colourPullback_constantColour _ ℓ).symm)
  have : IsIso w := inferInstanceAs (IsIso (eqToHom _))
  have h := hz.ne_zero
  rw [additiveColours_eq (hm := hm)] at h
  exact fun h₀ => h (q.map_injective ((Limits.zero_of_epi_comp (Functor.LaxMonoidal.ε q)
    (Limits.zero_of_comp_mono w h₀)).trans (q.map_zero _ _).symm))

variable (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))

include hℓ

variable (S) in
/-- The coefficients of the class of a point are a shift of the unit. -/
theorem nonempty_constantColour_iso_shift :
    Nonempty ((pullbackColourMap hm (toPoint S)).obj ℓ ≅ (𝟙_ _)⟦(2 : ℤ)⟧) := by
  obtain ⟨i⟩ := hℓ
  obtain ⟨e⟩ := nonempty_toColours_unitObject_iso hm (point k)
  let T := CoarseFunctor.toColours hm (point k)
  obtain ⟨j⟩ := nonempty_pullbackColourMap_iso_shift (toPoint S)
    ⟨(T.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso e⟩
  exact ⟨(pullbackColourMap hm (toPoint S)).mapIso i ≪≫ j⟩

include hS i

/-- **The class of a point is not killed** by maps of its coefficients. -/
theorem IsPointClass.eq_zero_of_comp_map (hz : IsPointClass z τ χ)
    {x : (pullbackColourMap hm (toPoint S)).obj ℓ ⟶ L}
    (h : pointClass hm S τ χ ≫ (pullbackColourMap hm (prod.fst S _)).map x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨j⟩ := nonempty_constantColour_iso_shift (hm := hm) S hℓ
  obtain ⟨i⟩ := i
  obtain ⟨y, hy⟩ := (shiftFunctor (ColoursQCoh hm S) (2 : ℤ)).map_surjective (j.inv ≫ x ≫ i.hom)
  have := isSplitMono_of_isPointwiseEquivalence hS (f := y) fun h₀ => hx (by
    rw [← cancel_epi j.inv, ← cancel_mono i.hom, Category.assoc, ← hy, h₀, Functor.map_zero,
      Limits.comp_zero, Limits.zero_comp])
  have hx' : x = j.hom ≫ (shiftFunctor (ColoursQCoh hm S) (2 : ℤ)).map y ≫ i.inv := by simp [hy]
  have : IsSplitMono x := by
    rw [hx']
    infer_instance
  exact hz.pointClass_ne_zero hS (Limits.zero_of_comp_mono
    ((pullbackColourMap hm (prod.fst S (tuplesDeRham X PUnit.{u + 1}))).map x) h)

end SatakeTheory.MainEquivalence

end

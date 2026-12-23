import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ElementsTransport
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ReducedHomotopy
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.TensorMap.DegreeAtlas

/-!
# The atlas of one degree in the splitting

The atlas of the part of degree `d` by a universal bundle trivial along the point becomes, in
`W × B𝔾ₘ`, the atlas with the trivial bundle, so both give the same pullback of D-modules.

## Main definitions and results

* `LanglandsSpectral.RK1.degreeAtlas L`: the morphism into the part of degree `d`.
* `LanglandsSpectral.RK1.IsUniversal.areNaturallyEquivalent_dmodPullback_split`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry Opposite
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry ClassicalLanglands
  SatakeTheory.RankOne.LanglandsStatement.RankOne
open scoped CategoryTheory.Bicategory

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral.RK1

open _root_.LanglandsSpectral _root_.LanglandsSpectral.RK1

section General

variable {k : Type u} [CommRing k] [Algebra ℚ k] {D : Type (u + 1)} [Category.{u} D]
  (H : CommAlgCat.{u} k ⥤ D) {G G' : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
  (hG : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G).obj R))
  (hG' : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G').obj R))
  (θ : Pseudofunctor.StrongTrans G G') {d₀ : D} (c : G.obj ⟨d₀⟩) {c' : G'.obj ⟨d₀⟩}

/-- A classified morphism followed by the morphism of a transformation gives the same pullback of
D-modules as the morphism classified by the image. -/
theorem areNaturallyEquivalent_dmodPullback_ofElementsMap
    (e : (θ.app ⟨d₀⟩).toFunctor.obj c ≅ c') {P : CommAlgCat.{u} k ⥤ Type u}
    (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q) :
    InfinityCat.AreNaturallyEquivalent
      (ClassicalPrestack.dmodPullback (BasedFunctor.comp
        (ClassicalPrestack.ofElementsMap H G hG c ξ hξ)
        (ClassicalPrestack.ofPseudofunctorMap (hG := hG')
          (Pseudofunctor.StrongTrans.compLeft H.toPseudofunctor θ))))
      (ClassicalPrestack.dmodPullback (ClassicalPrestack.ofElementsMap H G' hG' c' ξ hξ)) :=
  areNaturallyEquivalent_dmodPullback_of_reduced
    (fun q _ => (ofElementsMapIso θ H c e ξ hξ).hom.app q) (fun _ _ => rfl)
    fun _ _ f => (ofElementsMapIso θ H c e ξ hξ).hom.naturality f

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ}
  {W : Over (Spec (CommRingCat.of k))}

/-- The morphism into the part of degree `d` of a family of degree `d`. -/
def degreeAtlas (L : (X ⊗ W).left.LineBundle) (hL : HasFibreDegree L.1 d) :
    (schemePrestack W).toBasedCategory ⥤ᵇ (degreePiece X d).toBasedCategory :=
  ClassicalPrestack.ofElementsMap (P := (Scheme.schemePoints (CommRingCat.of k)).obj W)
    (algSpec (CommRingCat.of k)).rightOp (picardDegreeStack X d) (isGroupoid_degreePoints X d)
    (d₀ := op W) ⟨⟨⟨L.1, L.2⟩⟩, hL⟩ (fun p => Quiver.Hom.op p.2)
    fun φ => congrArg Quiver.Hom.op φ.2

variable {r : (picardDegreeFunctor x d).RepresentableBy W}

/-- The universal bundle goes to the universal point with the trivial bundle. -/
theorem IsUniversal.nonempty_split_iso {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L) :
    Nonempty (((degreeSplitTrans x (surjective_app_snd_left x) r).app ⟨op W⟩).toFunctor.obj
      ⟨⟨⟨L.1, L.2⟩⟩, hL.hasFibreDegree⟩ ≅ trivialUniversalPoint W) := by
  obtain ⟨e⟩ := hL.trivial_along
  refine ⟨Iso.prod (Discrete.eqToIso ?_) (Core.isoMk (ObjectProperty.isoMk _ e))⟩
  exact (congrArg r.homEquiv.symm (Subtype.ext hL.classOf_eq)).trans
    (r.homEquiv.symm_apply_apply _)

/-- **In the splitting the universal bundle gives the atlas with the trivial bundle.** -/
theorem IsUniversal.areNaturallyEquivalent_dmodPullback_split [Algebra ℚ k]
    {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L) :
    InfinityCat.AreNaturallyEquivalent
      (ClassicalPrestack.dmodPullback (BasedFunctor.comp (degreeAtlas L hL.hasFibreDegree)
        (degreePieceSplit x (surjective_app_snd_left x) r)))
      (ClassicalPrestack.dmodPullback (schemeToTimesGm W)) := by
  obtain ⟨e⟩ := hL.nonempty_split_iso
  exact areNaturallyEquivalent_dmodPullback_ofElementsMap (algSpec (CommRingCat.of k)).rightOp
    (isGroupoid_degreePoints X d) (isGroupoid_schemeTimesGmPoints W)
    (degreeSplitTrans x (surjective_app_snd_left x) r) _ e
    (P := (Scheme.schemePoints (CommRingCat.of k)).obj W) (fun p => Quiver.Hom.op p.2)
    fun φ => congrArg Quiver.Hom.op φ.2

end SatakeTheory.RankOne.LanglandsSpectral.RK1

end

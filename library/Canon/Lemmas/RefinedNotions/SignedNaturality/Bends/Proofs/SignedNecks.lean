/-
The theory of necks of the signed groups.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.BirthCrossings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.LowerNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.NeckTransport
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.SurfaceNecks
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.TurnedVertices
import Canon.Lemmas.RefinedNotions.SignedNaturality.Bends.Proofs.UpperNecks

/-!
# Necks with signs

For every map from a surface to the circle the signed groups of the diagrams on the surface are a
theory of circles.  On the surface with a torus in the place of a disc one takes a map that is the
same off the disc and constant on the torus.  Then the maps `x ↦ x × {p}` of the signed groups are a
theory of necks, and they commute with the morphisms of diffeomorphisms.

## Main definitions

* `RefinedNotions.SignedNaturality.crossingTheory`: the theory of necks for two such maps.
* `RefinedNotions.SignedNaturality.signedNecks`: the theories of necks on all surfaces.
-/

open CategoryTheory HeegaardFloer FloerAnalysis FloerAnalysis.Stab Bruschlinsky
open FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding circleComplex
open FloerAnalysis.Isotopy (IsDiagramFamily)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- Morphisms that commute along isomorphisms. -/
private theorem comp_eq_comp_of_iso {C : Type*} [Category C] {A A' B B' A₀ A₀' B₀ B₀' : C}
    {t : A ≅ A₀} {t' : A' ≅ A₀'} {s : B ≅ B₀} {s' : B' ≅ B₀'} {g : A ⟶ A'} {g₁ : B ⟶ B'}
    {c : A ⟶ B} {c' : A' ⟶ B'} {c₀ : A₀ ⟶ B₀} {c₀' : A₀' ⟶ B₀'} (hc : c ≫ s.hom = t.hom ≫ c₀)
    (hc' : c' ≫ s'.hom = t'.hom ≫ c₀')
    (h : (t.inv ≫ g ≫ t'.hom) ≫ c₀' = c₀ ≫ s.inv ≫ g₁ ≫ s'.hom) : g ≫ c' = c ≫ g₁ := by
  rw [← cancel_mono s'.hom, ← cancel_epi t.inv, Category.assoc, hc']
  simp only [Category.assoc] at h
  rw [h, ← cancel_epi t.hom, Iso.hom_inv_id_assoc, ← reassoc_of% hc, Iso.hom_inv_id_assoc,
    Category.assoc]

section Twists

variable {P Q : PointedDiagram} {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface}

/-- Equal classes agree, too. -/
theorem AgreeOn.congr {L : Submodule ℤ (H1 P.Surface →ₗ[ℤ] ℤ)} {κ κ₁ : H1 P.Surface}
    {κ' κ₁' : H1 Q.Surface} (h : AgreeOn Φ L κ κ') (e : κ₁ = κ) (e' : κ₁' = κ') :
    AgreeOn Φ L κ₁ κ₁' := by
  rwa [e, e']

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {W W' : C(P.Surface, Circle)} {V V' : C(Q.Surface, Circle)}
  {m : Fin P.k} {n : Fin Q.k} (h : cls W = cls W') (h' : cls V = cls V')
  {S : TupleSystem P} {a b : CircleFamily P}
  {ha : IsDiagramFamily P a} {hb : IsDiagramFamily P b} {hx : CurveFamily.Crosses a b}
  {Z : MarkedSurface P.Surface} {r : CirclePath S ha hb hx Z} {S' : TupleSystem Q}
  {a' b' : CircleFamily Q} {ha' : IsDiagramFamily Q a'} {hb' : IsDiagramFamily Q b'}
  {hx' : CurveFamily.Crosses a' b'} {Z' : MarkedSurface Q.Surface}
  {q : CirclePath S' ha' hb' hx' Z'}

/-- The morphisms of a diffeomorphism for other maps of the same classes. -/
theorem circleCarry_comp_circleTwist_eq (hr : IsCarried Φ r q)
    (hW : AgreeOn Φ (circleSpan a ⊓ circleSpan b) (cls W) (cls V)) :
    circleCarry m n hr hW ≫ (circleTwist n h' q).hom =
      (circleTwist m h r).hom ≫ circleCarry m n hr (hW.congr h.symm h'.symm) := by
  have e : IsCarried (.refl _ _ _) r r :=
    isCarried_refl_of_isCopy (show P.k = 1 from hr.diagram.one) hr.isClassClosed (.refl _)
  rw [circleCarry_comp_circleTwist (hV' := h' ▸ hW), circleTwist_hom_eq e (hW := agreeOn_refl h _)]
  exact (circleCarry_comp (h := e) (h' := hr) (h'' := hr)).symm

end Twists

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The theory of necks** of the signed groups for a map to the circle on the surface and one over
it on the surface with the torus. -/
def crossingTheory {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1}
    (hc : IsShrunkCoordinate c N.coord (1 / 2)) (m : Fin E.k) {u : C(E.Surface, Circle)}
    {u' : C((N.model hc).Surface, Circle)} (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1) :
    NeckTheory hc (circleTheory u m) (circleTheory (E := N.model hc) u' m) where
  toNeckMaps := crossingMaps hc m u u'
  eq h h' := h.eq h'
  isIso h := h.isIso
  transport_comp q _ _ h := exists_nhds_transport_comp q (.single h)
  comp_transport r _ _ _ _ _ _ _ _ h := exists_nhds_comp_transport r (.single h)
  turned _ hNa hNb _ hσ _ _ hα hβ _ _ _ _ hQ' hR' hS' hX' _ _ _ _ _ _ _ _ _ _ _ _ _ q q' hq _ hg :=
    IsCrossingHom.comp_vertexIso hu' hNa hNb hσ hα hβ hQ' hR' hS' hX' q q' hq hg
  upper H ha _ haM hM _ _ _ hn hn' _ hΔ _ hZ _ _ _ _ _ _ _ hr hq _ ht :=
    frequently_exists_hasUpperSquare m hu hu' H ha haM hM hn hn' hΔ hZ hr hq ht
  lower H ha _ haM hM _ _ hn hn' _ hΔ _ hZ _ _ _ _ _ _ _ hr hq h :=
    frequently_exists_hasLowerSquare m hu hu' H ha haM hM hn hn' hΔ hZ hr hq h
  birth H ha _ hS := (exists_mono_circleTurnHom hu hu' H ha hS).imp fun _ h =>
    ⟨h.1, fun h₁ h₂ e => h.2 h₁ h₂ (e u')⟩

/-- **The theories of necks** on all surfaces. -/
def signedNecks : SurfaceNecks signedSurfaces where
  on {E N c} hc m κ κ' h := (crossingTheory hc m h.choose_spec.choose_spec.2.2.1
    h.choose_spec.choose_spec.2.2.2).twist
      (circleNaturalIso m ((cls_classMap κ).trans h.choose_spec.choose_spec.1.symm))
      (circleNaturalIso (E := N.model hc) m
        ((cls_classMap κ').trans h.choose_spec.choose_spec.2.1.symm))
  comp_carry {E N c hc m κ κ₁ κ' κ₁'} h h₁ {X X' θ s} hθ hX hXo hXn {S S₁ a b} hNa hNb
      {ha hb hx ha₁ hb₁ hx₁ Z Z₁ r r₁ S' S₁' ha' hb' hx' ha₁' hb₁' hx₁' W W₁ q q₁} hr hq hκ hκ'
      {g g₁} hg hg₁ := by
    have e := h.choose_spec.choose_spec
    have e₁ := h₁.choose_spec.choose_spec
    exact comp_eq_comp_of_iso
      (circleCarry_comp_circleTwist_eq ((cls_classMap κ).trans e.1.symm)
        ((cls_classMap κ₁).trans e₁.1.symm) hr hκ.classMap)
      (circleCarry_comp_circleTwist_eq ((cls_classMap κ').trans e.2.1.symm)
        ((cls_classMap κ₁').trans e₁.2.1.symm) hq hκ'.classMap)
      (IsCrossingHom.comp_circleCarry e.2.2.1 e.2.2.2 e₁.2.2.1 e₁.2.2.2 hθ hX hXo hXn hNa hNb hr hq
        hg hg₁)

end RefinedNotions.SignedNaturality

import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.ConstantAtlas
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EqualFrames
import Canon.Lemmas.MainEquivalence.Push.MovedTypes

/-!
# Coefficients of a moved type

Let a torus bundle have a given push along a section with zeros at one point. The coefficients of
inverse images of linear functions on the bundles of this type are those on the bundles glued by the
moved point of the torus.

## Main result

* `MainEquivalence.TypePush.nonempty_ofRoots_coefficient_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands HopfAlgebra HopfAlgebra.BorelTorus LanglandsStatement DerivedGeometry
open SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor TorusFrame
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.PointFibre (ratPoint)
open LanglandsTheory.BunPicard (inducedFunctor)
open scoped TensorProduct

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {L : StackLine (bunStack X P.ambientGroup)} {F : SchemeTorsor P.torusGroup X} {w : TorusFrame F}
  {T : SchemeTorsor P.torusGroup (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ι Y : Type u} [AddCommGroup Y] {D : CellDatum k H ι Λ Y} (hD : D.torus = P.torus)
  {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hinj : Function.Injective P.productHom)
  (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1) {c : Contraction P.borelGroup}
  {c' : Contraction P.torusGroup}

include hG hD in
/-- **Coefficients of a moved type** are those of atlases of glued bundles for the moved point. -/
theorem TypePush.nonempty_ofRoots_coefficient_iso (hc' : c'.act = snd _ _)
    (hc : c.IsCompatible c' (groupMap r)) {ν : Λ →+ ℤ}
    (hν' : c'.cocharacter = groupMap (AddMonoidAlgebra.mapDomainBialgHom k ν)) (hν : c.cocharacter =
      groupMap ((AddMonoidAlgebra.mapDomainBialgHom k ν).comp P.torusRestriction))
    (p : TypePush c' ⟨.of k k, T⟩ (constantType F)) {y : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))} (ht : IsUniformizerAt (ratPoint y) t)
    {τ : w.curve.Aˣ} (hτ : IsChartCoordinate w.cover t τ) {m : ℕ}
    (hp : p.sec.HasZeros fun _ : Fin m => y) {n : ℕ} {i : Fin n → ι} {f : Fin n → w.curve.A}
    (h : (ofPoint P w.cover (movePoint w.point τ (m • ν))).IsSpanning D i f)
    (A : (ofPoint P w.cover (movePoint w.point τ (m • ν))).GluedAtlas D i f L)
    {l : ι → Module.Dual k w.curve.A}
    {ψ₀ : ∀ E : BundlesOfType X (groupMap r) (constantType F), E.right.algebra}
    (hl : ∀ E (x : Fin n → E.right.algebra),
      w.IsGluedBy (constantTypePoint hinj hr F E) (w.gluing D i f x) →
        ψ₀ E = ∑ t, l (i t) (f t) • x t)
    {ψ : ∀ E : BundlesOfType X (groupMap r) ⟨.of k k, T⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} (m : E ⟶ E'),
      m.right.map (ψ E) = ψ E') (hψ₀ : p.IsPullbackFunction c ψ ψ₀)
    {rt : BunPoint X P.borelGroup ⥤ (squareRootGerbe L).obj}
    (j : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X P.borelInclusion)
    {b : BundlesOfType X (groupMap r) ⟨.of k k, T⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ).point.obj b))]
    (hb : IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) ⟨.of k k, T⟩) b) :
    Nonempty ((CoefficientDatum.ofRoots j ⟨.of k k, T⟩ ψ hψ).coefficient b ≅ A.coefficient l) := by
  refine (p.exists_movedFrame hinj hr hD hc' hc hν' hν ht hτ hp).elim fun s₀ q ↦
    q.elim fun s₁ q ↦ q.elim fun h₀ q ↦ q.elim fun h₁ q ↦ q.elim fun h₂ h₃ ↦ ?_
  refine (GluedAtlas.exists_coefficient_eq (w := ofPoint P w.cover (movePoint w.point τ (m • ν)))
    (h₀ := h₀) (h₁ := h₁) (h := h₂) A).elim fun A' hA' ↦ ?_
  have h' : (⟨w.cover, s₀, s₁, movePoint w.point τ (m • ν), h₀, h₁, h₂⟩ :
      TorusFrame (ofConstant T)).IsSpanning D i f := ⟨h.1, h.2⟩
  have h₄ := GluedAtlas.nonempty_ofRoots_coefficient_iso hinj hr hG hD h' A' (toConstantType T) j hψ
    (h₃ hψ₀ hl) hb
  exact h₄.map (· ≪≫ eqToIso (hA' l))

end MainEquivalence

end

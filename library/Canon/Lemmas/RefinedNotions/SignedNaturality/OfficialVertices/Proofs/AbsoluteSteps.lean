/-
Systems of orientations with the absolute signs under signs of the generators and diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheory.Naturality.DiagramImage
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.DiagramRatio
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.ExistingSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.ImageSystems
import Canon.Lemmas.StatementNotions.SignedStepMap.Parity

/-!
# Steps between systems with the absolute signs

Two systems of orientations of a diagram that differ by signs of the generators have the absolute
signs together.  The same holds for a system and its image under a diffeomorphism that is isotopic
to the identity.

## Main results

* `RefinedNotions.SignedNaturality.exists_hasCarriedSigns_one`: signs of the generators for a
  biholomorphism.
* `RefinedNotions.SignedNaturality.isAbsoluteFor_iff_of_differBySigns`: equivalent systems.
* `RefinedNotions.SignedNaturality.isAbsoluteFor_iff_of_isImageOrientation`: diffeomorphisms.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FarFloer.ContactIndependence FloerAnalysis
open FloerAnalysis.Orientation StatementNotions
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Carried signs exist** for every biholomorphism that carries two families of circles, when no
character is involved. -/
theorem exists_hasCarriedSigns_one {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
    [Nonempty S'] {d d' : ℕ} [NeZero d] (e : d' = d) {a b : Fin d → Circle → S}
    {a' b' : Fin d' → Circle → S'} {κ : S ≃ₜ S'}
    (hκ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ ∧ MDifferentiable 𝓘(ℂ) 𝓘(ℂ) κ.symm)
    (H : IsSmoothFamily a ∧ IsSmoothFamily b ∧ Crosses a b)
    (H' : IsSmoothFamily a' ∧ IsSmoothFamily b' ∧ Crosses a' b')
    (ha : range (fun i => range (κ ∘ a i)) = range (range ∘ a'))
    (hb : range (fun i => range (κ ∘ b i)) = range (range ∘ b')) :
    ∃ η, HasCarriedSigns κ a b 1 η a' b' 1 := by
  subst e
  let τ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' := ⟨κ.toEquiv, (Transport.contMDiff_omega hκ.1).of_le le_top,
    (Transport.contMDiff_omega hκ.2).of_le le_top⟩
  have key : ∀ {c : Fin d' → Circle → S} {c' : Fin d' → Circle → S'}, IsSmoothFamily c →
      IsSmoothFamily c' → range (fun i => range (κ ∘ c i)) = range (range ∘ c') →
        CarriesCircles τ c c' := fun hc hc' h =>
    Transport.exists_perm_of_range_eq (σ := τ) τ.injective hc.1.disjoint hc'.1.disjoint h
  exact exists_hasCarriedSigns_of_disc H H' (key H.1 H'.1 ha) (key H.2.1 H'.2.1 hb) (δ := 1)
    fun _ => rfl

/-- Generators that a diffeomorphism carries to each other have `Spin^c` structures that it carries
to each other. -/
theorem mem_spinGenerators_iff_of_carries {X X' : BasedThreeManifold} {s : X.SpinClass}
    {s' : X'.SpinClass} {D : AnalyticDiagram X.orientation} {D' : AnalyticDiagram X'.orientation}
    {δ : BasedDiffeomorphism X X'} (hδ : δ.PushesForward s s') {k : D.Surface ≃ₜ D'.Surface}
    (hk : IsImageDiagram δ.toDiffeomorph D D' k) (hk' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k)
    {x : D.Generator} {y : D'.Generator} (hx : Carries k x.1 y.1) :
    x ∈ D.spinGenerators s ↔ y ∈ D'.spinGenerators s' := by
  obtain ⟨e, he⟩ := FurtherTheory.Naturality.exists_equiv_spinGenerators hδ hk hk'
  refine ⟨fun h => Subtype.ext (Carries.unique hx (he ⟨x, h⟩)) ▸ (e ⟨x, h⟩).2, fun h => ?_⟩
  have hy := he (e.symm ⟨y, h⟩)
  rw [e.apply_symm_apply] at hy
  exact Subtype.ext (Carries.unique hx.symm hy.symm) ▸ (e.symm ⟨y, h⟩).2

variable {X : BasedThreeManifold} {s : X.SpinClass} {D D' : AnalyticDiagram X.orientation}
  {o : D.Orientations} {o' : D'.Orientations}

/-- **Equivalent systems of orientations** have the absolute signs together. -/
theorem isAbsoluteFor_iff_of_differBySigns {o₁ : D.Orientations} {ε : D.Generator → ℤˣ}
    (h : DifferBySigns o o₁ (D.spinGenerators s) ε) : IsAbsoluteFor s o ↔ IsAbsoluteFor s o₁ :=
  ⟨fun ⟨_, ho⟩ => ⟨_, ho.of_differBySigns h⟩, fun ⟨_, ho⟩ => ⟨_, ho.of_differBySigns (η := ε)
    fun x hx y hy φ J r b hJ hr hb => by
      rw [h x hx y hy φ J r b hJ hr hb, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
        Units.val_one, one_mul]⟩⟩

/-- Two systems with the absolute signs differ by signs of the generators. -/
theorem exists_differBySigns_of_isAbsoluteFor {o₁ : D.Orientations} (h : IsAbsoluteFor s o)
    (h₁ : IsAbsoluteFor s o₁) : ∃ ε, DifferBySigns o o₁ (D.spinGenerators s) ε := by
  obtain ⟨ε, h⟩ := h
  obtain ⟨ε₁, h₁⟩ := h₁
  refine ⟨ε₁ * ε, fun x hx y hy φ J r b hJ hr hb => ?_⟩
  rw [h₁ x hx y hy φ J hJ r b hr hb, h x hx y hy φ J hJ r b hr hb, ← mul_assoc, ← Units.val_mul]
  exact congrArg (fun u : ℤˣ => (u : ℤ) * _)
    ((by decide : ∀ a b c d e : ℤˣ, a * b * e = a * c * (b * d) * (c * d * e)) _ _ _ _ _)

/-- **Diffeomorphisms** isotopic to the identity carry systems with the absolute signs to such
systems, and conversely. -/
theorem isAbsoluteFor_iff_of_isImageOrientation {J : D.StructurePath} {J' : D'.StructurePath}
    (hD : 0 < D.genus) {δ : BasedDiffeomorphism X X} (hδ : δ.IsIsotopicToId)
    {k : D.Surface ≃ₜ D'.Surface} (hk : IsTransport δ.toDiffeomorph D J D' J' k)
    {Φ : D.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ)⟯ D'.SymProduct}
    (hΦ : ∀ x, Carries k x (Φ x)) (hi : IsImageOrientation Φ J J' o o') :
    IsAbsoluteFor s o ↔ IsAbsoluteFor s o' := by
  have hD' : 0 < D'.genus := hk.1.1 ▸ hD
  have : NeZero (D.genus + 1 - 1) := ⟨by omega⟩
  obtain ⟨ha, hb⟩ := StepParity.range_eq_of_isImageDiagram hk.1
  obtain ⟨η, H⟩ := exists_hasCarriedSigns_one (congrArg (· + 1 - 1) hk.1.1) ⟨hk.2.1, hk.2.2.1⟩
    (isSmoothFamily_diagram D) (isSmoothFamily_diagram D') ha hb
  exact H.exists_hasAbsoluteSigns_iff hΦ hi (fun _ hJ => D.isTamedPath hJ)
    (fun _ h₀ _ h₁ => exists_joiningPath D hD h₀ h₁) (fun _ hJ => D'.isTamedPath hJ)
    (fun _ h₀ _ h₁ => exists_joiningPath D' hD' h₀ h₁) fun x x' => mem_spinGenerators_iff_of_carries
      (FurtherTheory.Naturality.pushesForward_self hδ s) hk.1 hk.2.1

end RefinedNotions.SignedNaturality

import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpherePresentations
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.UnitCircleStep

/-!
# Chains of steps between surgery gluings

A chain of Fenn–Rourke moves can be followed by gluings onto one manifold, each differing from
the one before by an isotopy step or a unit circle step. So a gluing onto the sphere is joined to
a diffeomorphism of the sphere.

## Main results

* `Canon.SpatialFramedLink.IsGluingStep`
* `Canon.SpatialFramedLink.IsFennRourkeEquivalent.exists_gluingChain`
* `Canon.SpatialFramedLink.IsGluedBy.exists_gluingChain_sphere`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Relation

namespace Canon.SpatialFramedLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {L L' : SpatialFramedLink}

/-- A step between two gluings onto one manifold: an isotopy step or a unit circle step in
either direction. -/
def IsGluingStep (o : ManifoldOrientation (𝓡 3) M)
    (P Q : SpatialFramedLink × (SphereThree → M)) : Prop :=
  Q.1.IsGluedBy o Q.2 ∧ (P.1.IsIsotopyStep P.2 Q.1 Q.2 ∨
    P.1.IsUnitCircleStep P.2 Q.1 Q.2 ∨ Q.1.IsUnitCircleStep Q.2 P.1 P.2)

/-- A gluing is carried along an isotopy by one step. -/
theorem IsGluedBy.exists_gluingStep {ψ : SphereThree → M} (g : L.IsGluedBy o ψ)
    (h : L.IsIsotopicUnoriented L') :
    ∃ ψ', L'.IsGluedBy o ψ' ∧ IsGluingStep o (L, ψ) (L', ψ') :=
  let ⟨_, _, g'⟩ := L'.exists_isGluedBy
  let ⟨f, hf, hstep⟩ := g.exists_isIsotopyStep g' h
  ⟨_, g'.comp_diffeomorph f hf, g'.comp_diffeomorph f hf, .inl hstep⟩

/-- A gluing is carried along surgery on an unknot by three steps, in both directions. -/
theorem IsUnknotSurgery.exists_gluingChain (h : L.IsUnknotSurgery L') :
    (∀ ψ : SphereThree → M, L.IsGluedBy o ψ →
      ∃ ψ', L'.IsGluedBy o ψ' ∧ ReflTransGen (IsGluingStep o) (L, ψ) (L', ψ')) ∧
    ∀ ψ : SphereThree → M, L'.IsGluedBy o ψ →
      ∃ ψ', L.IsGluedBy o ψ' ∧ ReflTransGen (IsGluingStep o) (L', ψ) (L, ψ') := by
  obtain ⟨A, B, hA, hAB, hB⟩ := h
  obtain ⟨A₀, X, ψA, ψB, hA₀, gA, gB, hstep⟩ := hAB.exists_isUnitCircleStep
  constructor <;> intro ψ g
  · obtain ⟨f, hf, h₁⟩ := g.exists_isIsotopyStep gA (hA.trans hA₀)
    obtain ⟨ψ', g', h₃⟩ := (gB.comp_diffeomorph f hf).exists_gluingStep hB
    have s₁ : IsGluingStep o (L, ψ) (A₀, f ∘ ψA) := ⟨gA.comp_diffeomorph f hf, .inl h₁⟩
    have s₂ : IsGluingStep o (A₀, f ∘ ψA) (B, f ∘ ψB) :=
      ⟨gB.comp_diffeomorph f hf, .inr (.inl (hstep.comp f))⟩
    exact ⟨ψ', g', ((ReflTransGen.single s₁).tail s₂).tail h₃⟩
  · obtain ⟨f, hf, h₁⟩ := g.exists_isIsotopyStep gB hB.symm
    obtain ⟨ψ', g', h₃⟩ := (gA.comp_diffeomorph f hf).exists_gluingStep (hA.trans hA₀).symm
    have s₁ : IsGluingStep o (L', ψ) (B, f ∘ ψB) := ⟨gB.comp_diffeomorph f hf, .inl h₁⟩
    have s₂ : IsGluingStep o (B, f ∘ ψB) (A₀, f ∘ ψA) :=
      ⟨gA.comp_diffeomorph f hf, .inr (.inr (hstep.comp f))⟩
    exact ⟨ψ', g', ((ReflTransGen.single s₁).tail s₂).tail h₃⟩

/-- A gluing is carried along a chain of Fenn–Rourke moves by a chain of steps. -/
theorem IsFennRourkeEquivalent.exists_gluingChain (h : L.IsFennRourkeEquivalent L')
    {ψ : SphereThree → M} (g : L.IsGluedBy o ψ) :
    ∃ ψ', L'.IsGluedBy o ψ' ∧ ReflTransGen (IsGluingStep o) (L, ψ) (L', ψ') := by
  suffices ∀ {P Q : SpatialFramedLink}, P.IsFennRourkeEquivalent Q →
      (∀ ψ : SphereThree → M, P.IsGluedBy o ψ →
        ∃ ψ', Q.IsGluedBy o ψ' ∧ ReflTransGen (IsGluingStep o) (P, ψ) (Q, ψ')) ∧
      ∀ ψ : SphereThree → M, Q.IsGluedBy o ψ →
        ∃ ψ', P.IsGluedBy o ψ' ∧ ReflTransGen (IsGluingStep o) (Q, ψ) (P, ψ') from
    (this h).1 ψ g
  intro P Q hPQ
  induction hPQ with
  | rel A B hAB =>
    rcases hAB with hAB | hAB | hAB
    · exact ⟨fun ψ g => (g.exists_gluingStep hAB).imp fun _ ⟨g', hs⟩ => ⟨g', .single hs⟩,
        fun ψ g => (g.exists_gluingStep hAB.symm).imp fun _ ⟨g', hs⟩ => ⟨g', .single hs⟩⟩
    · exact hAB.exists_gluingChain
    · exact hAB.exists_gluingChain.symm
  | refl => exact ⟨fun ψ g => ⟨ψ, g, .refl⟩, fun ψ g => ⟨ψ, g, .refl⟩⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨fun ψ g => let ⟨ψ₁, g₁, h₁⟩ := ih₁.1 ψ g
      let ⟨ψ₂, g₂, h₂⟩ := ih₂.1 ψ₁ g₁
      ⟨ψ₂, g₂, h₁.trans h₂⟩,
      fun ψ g => let ⟨ψ₁, g₁, h₁⟩ := ih₂.2 ψ g
      let ⟨ψ₂, g₂, h₂⟩ := ih₁.2 ψ₁ g₁
      ⟨ψ₂, g₂, h₁.trans h₂⟩⟩

/-- The exterior map of a gluing on a link without components is a diffeomorphism. -/
theorem IsGluedBy.exists_diffeomorph_of_numComponents_eq_zero
    {ψ : SphereThree → M} (g : L.IsGluedBy o ψ) (h : L.numComponents = 0) :
    ∃ D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) o D ∧ ⇑D = ψ := by
  have hE : IsEmpty (Fin L.numComponents) := by rw [h]; infer_instance
  obtain ⟨τ, σ, hτ, g⟩ := g
  obtain ⟨f, hf, hfeq, -⟩ :=
    (Link.isSurgeryGluing_id_of_numComponents_eq_zero h τ isEmptyElim).exists_diffeomorph g
  have he : L.toLink.sphereImage = ∅ := by simp [Link.sphereImage, Link.image]
  exact ⟨f, hf, funext fun q => hfeq q (by simp [he])⟩

/-- A gluing onto the sphere is joined by a chain of steps to a diffeomorphism of the sphere, the
gluing on the empty link. -/
theorem IsGluedBy.exists_gluingChain_sphere {χ : SphereThree → SphereThree}
    (g : L.IsGluedBy (ManifoldOrientation.sphere 3) χ) :
    ∃ D : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree,
      IsOrientationPreserving (ManifoldOrientation.sphere 3) (ManifoldOrientation.sphere 3) D ∧
      ReflTransGen (IsGluingStep (ManifoldOrientation.sphere 3)) (L, χ) (flatUnlink 0, ⇑D) := by
  obtain ⟨ψ, g', hs⟩ := (IsKirbyEquivalent.isFennRourkeEquivalent
    g.isSurgeryPresentation.isKirbyEquivalent_flatUnlink_zero).exists_gluingChain g
  obtain ⟨D, hD, rfl⟩ := g'.exists_diffeomorph_of_numComponents_eq_zero rfl
  exact ⟨D, hD, hs⟩

end Canon.SpatialFramedLink

end

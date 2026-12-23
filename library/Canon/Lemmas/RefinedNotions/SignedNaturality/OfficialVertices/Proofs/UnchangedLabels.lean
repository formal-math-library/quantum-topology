/-
Changes of the complex structure of the surface keep the systems with the absolute signs.
-/
import Canon.Lemmas.FloerTheory.ConjugationDegree.Proofs.Transfer
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.TamedSystems

/-!
# Changes of the complex structure and the absolute signs

Two vertices may have the same circles on one embedded surface, but two complex structures.  A
system of orientations of the one is carried along tamed structures to one of the other.  Then both
have the absolute signs, or none of them.

## Main results

* `RefinedNotions.SignedNaturality.isAbsoluteFor_iff_exists_isAbsolute`: maps to the circle with the
  trivial class.
* `RefinedNotions.SignedNaturality.isAbsoluteFor_iff_of_isTransportedImage`: complex structures.
-/

open Set Bruschlinsky FloerAnalysis StatementNotions
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}

/-- **Systems with the absolute signs** are, up to signs of the generators, the absolute one twisted
by any map to the circle with the trivial class. -/
theorem isAbsoluteFor_iff_exists_isAbsolute (hd : 0 < n.diagram.genus + 1 - 1)
    {W : C(n.diagram.Surface, Circle)} (hW : cls W = 0) : IsAbsoluteFor s o ↔
      ∃ ε, IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε := by
  refine ⟨fun h => h.exists_isAbsolute hd hW, fun ⟨ε, h⟩ => ?_⟩
  let D := AnalyticBridge.pointed n.diagram hd
  obtain ⟨μ, hμ⟩ := exists_disc_classTwist_of_even D.isCurveFamily_lower D.isCurveFamily_upper
    (fun l _ => by rw [hW, map_zero]; exact Even.zero) (mem_singleton _) (upper_notMem D)
  exact ⟨ε * μ, HasAbsoluteSigns.mul_of_disc_eq h fun φ => (hμ φ).trans (mul_one _).symm⟩

/-- **Changes of the complex structure** keep the systems with the absolute signs. -/
theorem isAbsoluteFor_iff_of_isTransportedImage [Fact (1 ≤ (3 : ℝ≥0∞))] (hg : 0 < n.diagram.genus)
    {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
    (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram k)
    {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
      𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
    (hΦ : IsIdentificationOver k Φ) (hi : IsTransportedImage Φ n.path n'.path o o') :
    IsAbsoluteFor s o ↔ IsAbsoluteFor s o' := by
  have hg' : 0 < n'.diagram.genus := hk.1 ▸ hg
  obtain ⟨Ψ, hΨ, hm⟩ := FloerTheory.ConjugationDegree.exists_diffeomorph_of_inclusion hg hg'
    (by simpa using hk.2.1.symm) k hk.2.2.2.1
  obtain ⟨q, hq⟩ := exists_isCarried_ownPath (hd := hg) (hd' := hg') hΨ (hm ▸ hk.2.2.2.1)
    (by simpa using hk.2.1.symm) (by simpa using hk.2.2.1.symm)
    (ha := isDiagramFamily_lower _) (hb := isDiagramFamily_upper _)
    (hx := (AnalyticBridge.pointed n.diagram hg).crosses) (by simpa using hk.2.2.2.2.1)
    (by simpa using hk.2.2.2.2.2.1) (Z := ⟨n'.diagram.Surface, Ψ, hΨ⟩) (κ := .refl _)
    ⟨mdifferentiable_id, mdifferentiable_id⟩ fun _ => rfl
  obtain ⟨W, hW⟩ := cls_surjective (X := n.diagram.Surface) 0
  obtain ⟨W', hW'⟩ := cls_surjective (X := n'.diagram.Surface) 0
  obtain ⟨η, hη⟩ := hq.exists_isCarrySign (W := W) (W' := W') fun l _ => by
    rw [hW, hW', map_zero, map_zero, map_zero]
  let g := hq.diagram.generatorEquiv
  have hx : ∀ x x', Carries k x.1 x'.1 → g x = x' := fun x x' h =>
    hq.diagram.carries_iff.1 (hm ▸ h)
  rw [isAbsoluteFor_iff_exists_isAbsolute hg hW, isAbsoluteFor_iff_exists_isAbsolute hg' hW']
  refine ⟨fun ⟨ε, ho⟩ => ⟨fun x' => η (g.symm x') * ε (g.symm x'),
    (hη.isAbsolute_iff_of_isTransportedImage (congrFun hm) hk hΦ hi fun x x' h => ?_).1 ho⟩,
    fun ⟨ε', ho⟩ => ⟨fun x => η x * ε' (g x),
      (hη.isAbsolute_iff_of_isTransportedImage (congrFun hm) hk hΦ hi fun x x' h => ?_).2 ho⟩⟩
  · rw [← hx x x' h, g.symm_apply_apply]
  · rw [hx x x' h, ← mul_assoc, Int.units_mul_self, one_mul]

end RefinedNotions.SignedNaturality

end

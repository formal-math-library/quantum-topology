/-
The form of Atiyah, Bott and Goldman on first cohomology.
-/
import Canon.Goldman.TangentIdentification
import Canon.Lemmas.Goldman.Representation.CurveLift
import Canon.StatementNotions.PairingForm

/-!
# The form of Atiyah, Bott and Goldman on first cohomology

The definition of the form speaks of the tangent vectors of curves of representations.  These are
exactly the classes of cocycles, so where the tangent spaces are identified with first cohomology
the form is the cup product of cohomology classes, paired by the form on the Lie algebra and
evaluated on the fundamental class.

## Main results

* `StatementNotions.exists_isSmoothCurve_iff`: the tangent vectors of curves.
* `StatementNotions.isPairingForm_iff_cupPairing`: the form on first cohomology.
-/

noncomputable section

namespace StatementNotions

open Goldman groupCohomology
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {oS : Manifold.Orientation (𝓡 2) S} {x : S} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] [T2Space M] {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)} {p : U → M}
  {Θ : ∀ φ : U, H1 (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) ≃ₗ[ℝ] TangentSpace J (p φ)}
  {m : LieGroup.OrthogonalStructure I G} {w : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] in
/-- **The tangent vectors of curves of representations** through `φ` are the classes of cocycles,
and the velocity of a curve is the cocycle. -/
theorem exists_isSmoothCurve_iff (h : IsTangentIdentification I J U p Θ) (φ : U)
    {f : (FundamentalGroup S x)ᵐᵒᵖ → GroupLieAlgebra I G} {X : F} :
    (∃ a : ℝ → U, a 0 = φ ∧ IsSmoothCurve I (fun t => (a t).1) ∧
        velocity I (fun t => (a t).1) = f ∧ mfderiv 𝓘(ℝ, ℝ) J (p ∘ a) 0 (1 : ℝ) = X) ↔
      ∃ z : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ.1)),
        (z : (FundamentalGroup S x)ᵐᵒᵖ → GroupLieAlgebra I G) = f ∧ Θ φ (H1π _ z) = X := by
  constructor
  · rintro ⟨a, rfl, hs, rfl, rfl⟩
    obtain ⟨z, hz, hd⟩ := h.exists_cocycle a hs.contMDiffAt
    exact ⟨z, funext hz, by rw [hd.mfderiv]; exact (one_smul ℝ _).symm⟩
  · rintro ⟨z, rfl, rfl⟩
    obtain ⟨a, hs, ha, hv⟩ := (h.isSmoothQuotient.isSmoothPoint φ.1 φ.2).exists_isSmoothCurve
      h.isSmoothQuotient.isOpen φ.2 (u := fun γ => z γ) fun g k =>
        ((mem_cocycles₁_iff (A := Rep.of ((LieGroup.adRepresentation I G).comp φ.1)) z).1
          z.2 g k).trans (add_comm _ _)
    obtain rfl : a 0 = φ := Subtype.ext ha
    obtain ⟨z', hz, hd⟩ := h.exists_cocycle a hs.contMDiffAt
    obtain rfl : z' = z := Subtype.ext (funext fun γ => (hz γ).trans (hv γ).symm)
    exact ⟨a, rfl, hs, funext fun γ => (hv γ).symm, by rw [hd.mfderiv]; exact one_smul ℝ _⟩

/-- **The form of Atiyah, Bott and Goldman on first cohomology.**  Where the tangent spaces of the
quotient are first cohomology, a two-form is the form of `m` if and only if the surface is closed
and the value on two cohomology classes is their cup product, with `m` as pairing of the
coefficients, on the fundamental class. -/
theorem isPairingForm_iff_cupPairing (h : IsTangentIdentification I J U p Θ) :
    IsPairingForm I J oS m.form p w ↔ (∃ g, Surface.IsOfType S g 0 0) ∧
      ∀ c, IsFundamentalGroupCycle oS x c →
        ∀ (φ : U) (u v : cocycles₁ (Rep.of ((LieGroup.adRepresentation I G).comp φ.1))),
          w (p φ) ![Θ φ (H1π _ u), Θ φ (H1π _ v)] = cupPairing I m.form φ.1 c u v := by
  constructor
  · refine fun hw => ⟨hw.isClosedSurface, fun c hc φ u v => ?_⟩
    obtain ⟨a, ha, hsa, hu, hda⟩ := (exists_isSmoothCurve_iff h φ).2 ⟨u, rfl, rfl⟩
    obtain ⟨b, hb, hsb, hv, hdb⟩ := (exists_isSmoothCurve_iff h φ).2 ⟨v, rfl, rfl⟩
    rw [← hu, ← hv, ← hw.apply_eq c hc φ a b ha hb hsa hsb]
    exact congrArg₂ (fun X Y : F => w (p φ) ![X, Y]) hda.symm hdb.symm
  · refine fun ⟨hS, hw⟩ => ⟨hS, ⟨m, rfl⟩, h.isSmoothQuotient, fun c hc φ a b ha hb hsa hsb => ?_⟩
    obtain ⟨u, hu, hda⟩ := (exists_isSmoothCurve_iff h φ).1 ⟨a, ha, hsa, rfl, rfl⟩
    obtain ⟨v, hv, hdb⟩ := (exists_isSmoothCurve_iff h φ).1 ⟨b, hb, hsb, rfl, rfl⟩
    rw [← hu, ← hv, ← hw c hc φ u v]
    exact congrArg₂ (fun X Y : F => w (p φ) ![X, Y]) hda.symm hdb.symm

end StatementNotions

end

/-
Straightening an isotopy along a cone-locus.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.BaseMove
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Frame
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Patches

/-!
# Straightening an isotopy along a cone-locus

An isotopy which moves part of the cone-locus of a chart along itself by a small displacement,
followed by the inverse of the move along the cone-locus with that displacement, is an isotopy
which fixes the cone-locus there.

## Main results

* `Topology.BasicChart.exists_straightFrame`.
-/

open Set Filter
open scoped NNReal Topology

noncomputable section

namespace Topology

open PartialFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Y : ConicallySmoothStratifiedSpace}
  {φ : BasicChart ConicallySmoothStructure Y.toStratifiedSpace}

/-- **The straightened isotopy.** -/
theorem BasicChart.exists_straightFrame (hφ : φ ∈ Y.charts) {H : PartialFamily (ℝ × E) Y}
    (hH : H.StartsAtId)
    {δ : (ℝ × E) × EuclideanSpace ℝ (Fin φ.dim) → EuclideanSpace ℝ (Fin φ.dim)}
    (hδ : ContDiff ℝ (⊤ : ℕ∞) δ) (hlip : ∀ p, LipschitzWith (1 / 2) fun q => δ (p, q))
    (hδ0 : ∀ e q, δ ((0, e), q) = 0) {η : ℝ} (hδη : ∀ z, ‖δ z‖ ≤ η) {U : Set E} (hU : IsOpen U)
    {q₀ : EuclideanSpace ℝ (Fin φ.dim)} {b : ℝ} {r₀ : ℝ≥0} (hr₀ : 0 < r₀)
    (hlocus : ∀ (τ : ℝ), ∀ e ∈ U, ∀ q ∈ Metric.ball q₀ b,
      H.fn ((τ, e), φ.map (q, OpenCone.apex)) = φ.map (q + δ ((τ, e), q), OpenCone.apex))
    (hmaps : ∀ (τ : ℝ), ∀ e ∈ U, ∀ x : φ.Basic, x.1 ∈ Metric.closedBall q₀ (b + η) →
      OpenCone.radius x.2 < r₀ → (((τ, e), φ.map x) ∈ H.source ∧
        H.fn ((τ, e), φ.map x) ∈ range φ.map) ∧
        ((τ, e), φ.map x) ∈ H.target ∧ H.symm.fn ((τ, e), φ.map x) ∈ range φ.map) :
    ∃ F : LocusFrame φ E, F.params = U ∧ F.base = Metric.ball q₀ b ∧ F.height = r₀ ∧
      ∀ (τ : ℝ), ∀ e ∈ U, ∀ x : φ.Basic, x.1 ∈ Metric.ball q₀ b → OpenCone.radius x.2 < r₀ →
        ∀ w : φ.Basic, H.fn ((τ, e), φ.map x) = φ.map (w.1 + δ ((τ, e), w.1), w.2) →
          F.family.fn ((τ, e), φ.map x) = φ.map w := by
  have hemb := Y.str.isOpenEmbedding_map hφ
  obtain ⟨L, hLs, hLt, hL⟩ := φ.exists_baseMove hφ δ hδ hlip
  have hmem : ∀ p (x : φ.Basic), (p, φ.map x) ∈ L.source := fun p x => hLs ▸ ⟨trivial, x, rfl⟩
  have hsymm : ∀ p (w : φ.Basic),
      L.symm.fn (p, φ.map (w.1 + δ (p, w.1), w.2)) = φ.map w := fun p w => by
    rw [← hL p w]
    exact L.symm_fn_fn (hmem p w)
  have hrange : ∀ {z : (ℝ × E) × Y.carrier}, z.2 ∈ range φ.map →
      L.symm.fn z ∈ range φ.map := fun {z} hz => by
    have h := L.mk_symm_fn_mem_source (z := z) (hLt ▸ ⟨trivial, hz⟩)
    rw [hLs] at h
    exact h.2
  have hball : ∀ q ∈ Metric.ball q₀ b, q ∈ Metric.closedBall q₀ (b + η) := fun q hq =>
    Metric.closedBall_subset_closedBall (le_add_of_nonneg_right
      ((norm_nonneg _).trans (hδη ((0, 0), q)))) (Metric.ball_subset_closedBall hq)
  let R : PartialFamily (ℝ × E) Y := H.trans L.symm
  have hRfn : ∀ {z}, z ∈ H.source → R.fn z = L.symm.fn (z.1, H.fn z) := fun hz => fn_trans hz
  have hsrc : ∀ (τ : ℝ), ∀ e ∈ U, ∀ x : φ.Basic, x.1 ∈ Metric.ball q₀ b →
      OpenCone.radius x.2 < r₀ → ((τ, e), φ.map x) ∈ R.source ∧
        R.fn ((τ, e), φ.map x) ∈ range φ.map := fun τ e he x hx hx' => by
    obtain ⟨⟨h1, h2⟩, -⟩ := hmaps τ e he x (hball _ hx) hx'
    refine ⟨mem_trans_source.2 ⟨h1, ?_⟩, ?_⟩
    · show _ ∈ L.target
      rw [hLt]
      exact ⟨trivial, h2⟩
    · rw [hRfn h1]
      exact hrange h2
  let F : LocusFrame φ E :=
    { family := R
      params := U
      base := Metric.ball q₀ b
      height := r₀
      mem_charts := hφ
      isOpen_params := hU
      isOpen_base := Metric.isOpen_ball
      height_pos := hr₀
      startsAtId := fun e y hy => by
        obtain ⟨h1, h2⟩ := mem_trans_source.1 hy
        rw [hH e y h1] at h2
        rw [symm_source, hLt] at h2
        obtain ⟨x, rfl⟩ := h2.2
        rw [hRfn h1, hH e _ h1]
        simpa [hδ0] using hsymm (0, e) x
      mapsTo_range := fun τ _ e he x hx hx' => hsrc τ e he x hx hx'
      symm_mapsTo_range := fun τ _ e he x hx hx' => by
        have h1 : ((τ, e), φ.map x) ∈ L.symm.symm.source := hmem _ x
        have h2 : L.symm.symm.fn ((τ, e), φ.map x) = φ.map (x.1 + δ ((τ, e), x.1), x.2) :=
          hL _ x
        obtain ⟨-, h3, h4⟩ := hmaps τ e he (x.1 + δ ((τ, e), x.1), x.2) (by
          rw [mem_closedBall_iff_norm]
          rw [add_sub_right_comm]
          exact (norm_add_le _ _).trans (add_le_add (mem_ball_iff_norm.1 hx).le (hδη _))) hx'
        rw [← symm_source, show R.symm = L.symm.symm.trans H.symm from symm_trans _ _]
        exact ⟨mem_trans_source.2 ⟨h1, by rwa [h2]⟩, by rw [fn_trans h1, h2]; exact h4⟩
      fix_locus := fun τ _ e he q hq => by
        obtain ⟨⟨h1, -⟩, -⟩ := hmaps τ e he (q, OpenCone.apex) (hball q hq) (by simpa using hr₀)
        rw [hRfn h1, hlocus τ e he q hq]
        exact hsymm _ (q, OpenCone.apex) }
  refine ⟨F, rfl, rfl, rfl, fun τ e he x hx hx' w hw => ?_⟩
  show R.fn _ = _
  rw [hRfn (hmaps τ e he x (hball _ hx) hx').1.1, hw]
  exact hsymm _ w

end Topology

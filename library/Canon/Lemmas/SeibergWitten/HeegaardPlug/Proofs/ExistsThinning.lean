/-
Fields of a plug with thinner and thinner handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Back
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FieldOfRealisation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LongLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OuterForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Page
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.ExistsRealisation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RealisedTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Thinning
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Winding

/-!
# Fields of a plug with thinner and thinner handles

The exact fields with smaller and smaller handles on an ellipsoid with a plug form a thinning
sequence of fields of the plug.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isThinning`
-/

open Complex Filter HeegaardFloer Manifold Metric Module Set Topology
open SeibergWitten.VortexLine
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) X} {T s : ℝ}
  {E : Ellipsoid o' T} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} {β : OpenPartialHomeomorph (ℂ × ℝ) X}
  [T2Space M] [CompactSpace M] [T2Space X] [CompactSpace X]

/-- Fields of the plug with thinner and thinner handles. -/
theorem exists_isThinning [ConnectedSpace X] [CompactSpace S] (hT : 6 < T) (hs : 0 < s)
    (hs1 : s < 1 / 8) (hβ : E.IsBox s β) (P : Plug o ι a b c μ β)
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2))
    (ha : ∀ i, Continuous (a i)) (hb : ∀ i, Continuous (b i)) (hμ : IsAreaPrimitive a b c μ)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : IsPositiveFrame o e)
    (hel : ∀ i, IsCoordinateFrame (P.lower i) e) (heu : ∀ i, IsCoordinateFrame (P.upper i) e)
    {C : ℝ} (hC : ∀ x ∈ core β P.outer, ∀ v : EuclideanSpace ℝ (Fin 3),
      (∀ w, extDeriv (𝓡 3) P.form x ![v, w] = 0) →
        |P.form x fun _ => v| ≤ C * |(show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.time x v)|)
    (hsC : s ^ 2 / (4 * π) * C < 1) :
    ∃ (thin : ℕ → Set (S × ℝ)) (R : ∀ n, Realisation E P (s ^ 2 / (4 * π)) (thin n))
      (F : ∀ n, PlugField o ι a b c (thin n) T (T / 2 - 2)), IsThinning F ∧
        ∀ n, (F n).toExactField = (R n).toExactField ∧
          JoinedFrames (range (P.lower · 0) ∪ range (P.upper · 0)) e (R n).frame ∧
          (∀ q ∈ P.strip.source, q.2 ∈ Ioo (3 / 4) (9 / 4) → (F n).page q = P.strip q) ∧
          (∀ x ∈ core β P.outer, ‖(F n).winding x‖ = 1) ∧
          (∀ t, (F n).density ((F n).short (t, 0)) = E.density (E.short (t, 0))) ∧
          (∀ q ∈ (F n).back.source, (F n).back q = P.outer (E.line (1 / 2 + s * q.1, q.2))) ∧
          (∀ t, (F n).short (t, 0) = P.outer (E.short (t, 0))) ∧ (F n).HasTime := by
  have hu : 0 < s ^ 2 / (4 * π) := by positivity
  obtain ⟨thin, R, hthin, hshort, hframe, hhandles, hjoined⟩ :=
    exists_realisations hT hs hs1 hβ P hμ hc hct hca hcb ha hb he hel heu
  obtain ⟨page, hp, hps, hpq, hpw⟩ := P.exists_page hT hs hs1 hβ hc hct hca hcb
  obtain ⟨back, hb, hbs, hbq⟩ := P.exists_back hT hs hs1 hβ
  obtain ⟨W, hW, hWc, hWo⟩ := P.exists_winding hs hs1 hβ
  have hex (n : ℕ) := (R n).exists_plugField hu hT hs hs1 hβ hc hct hca hcb hμ hp hps hpq hpw hb hbs
    hbq hW hWc hWo ((R n).lines hT hs hs1 rfl hβ hμ hC hsC).1
      ((R n).lines hT hs hs1 rfl hβ hμ hC hsC).2 (by
        obtain ⟨K, k, hk, h⟩ := (R n).exists_energy hu hC hsC
        refine ⟨K, k, hk, fun ε hε => ?_⟩
        obtain ⟨f, hf, -, h1⟩ := h ε hε
        exact ⟨f, hf, h1⟩)
  choose F hFR hFh hFp hFH hFb hFB hFW hFs hFs' using hex
  have hFf (n : ℕ) : (F n).form = (R n).form := congrArg ExactField.form (hFR n)
  have hFr (n : ℕ) : (F n).frame = (R n).frame := congrArg ExactField.frame (hFR n)
  have hvis (x) (hx : x ∈ (F 0).page.target ∪ (F 0).back.target ∪
      (F 0).short.image (F 0).short.radius) : ∃ N, ∀ᶠ y in 𝓝 x, ∀ n ≥ N,
        y ∉ (R n).handles ∧ ∀ k, (R n).frame k y = (R N).frame k y := by
    refine hframe x ?_
    rcases hx with (hx | hx) | ⟨p, hp, rfl⟩
    · left
      rw [hFp] at hx
      have hq := page.map_target hx
      rw [← page.right_inv hx]
      set q := page.symm x
      rw [hps] at hq
      by_cases hn : q.1 ∈ c.symm '' closedBall 0 1
      · obtain ⟨w, hw, hwq⟩ := hn
        have hw1 := mem_closedBall_zero_iff.1 hw
        have hw0 : w ≠ 0 := by
          rintro rfl
          exact hq.1 hwq.symm
        right
        rw [← Prod.mk.eta (p := q), ← hwq, hpw w hw0 (by linarith) q.2 hq.2.1]
        exact mem_image_of_mem _ (P.line_mem_source_diff hT hs hs1 hβ (q := (w⁻¹, q.2))
          ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩ fun _ => by
            rw [norm_inv]
            exact (one_le_inv₀ (norm_pos_iff.2 hw0)).2 hw1)
      · have hqs : q ∈ P.strip.source := by
          rw [P.strip_source]
          exact ⟨hn, ⟨by linarith [hq.2.1.1], by linarith [hq.2.1.2]⟩, hq.2.2⟩
        left
        rw [hpq q hqs hq.2.1]
        exact mem_image_of_mem _ ⟨hqs, hq.2.1⟩
    · left; right
      rw [hFb] at hx
      have hq := back.map_target hx
      rw [← back.right_inv hx, hbq _ hq]
      rw [hbs] at hq
      exact mem_image_of_mem _ (P.line_mem_source_diff hT hs hs1 hβ hq.1 fun h => (hq.2 h).le)
    · right
      rw [hFs']
      exact ⟨p, hp.trans_eq (hFs 0), rfl⟩
  have hW1 (n) (x) (hx : x ∈ core β P.outer) : ‖(F n).winding x‖ = 1 := by
    rw [hFW, hWc x hx, ← norm_exp_ofReal_mul_I (2 * π / T * P.time x)]
    push_cast
    ring_nf
  refine ⟨thin, R, F, ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_,
    fun n => ?_, fun q hq => ?_, fun x hx => ?_, fun x hx => ?_, fun n => ?_, fun ε hε => ?_⟩,
      fun n => ⟨hFR n, hjoined n, fun q hq ht => ?_, hW1 n, fun t => ?_, fun q hq => ?_,
        fun t => ?_, (R n).hasTime hu (by linarith) (hFR n) (hFh n) fun x hx => ?_⟩⟩
  · rw [hFf, hFf, (R n).form_eq (R 0)]
  · rw [hFp, hFp]
  · rw [hFH, hFH]
  · rw [hFb, hFb]
  · rw [hFB, hFB]
  · rw [hFW, hFW]
  · rw [hFs, hFs]
    exact ⟨(hshort n).1, fun p => by rw [hFs', hFs', (hshort n).2]⟩
  · rw [hFp, hps] at hq
    exact hthin q hq
  · obtain ⟨N, hN⟩ := hvis x hx
    refine ⟨N, hN.mono fun y hy n hn k => ?_⟩
    rw [hFr, hFr, (hy n hn).2 k]
  · obtain ⟨N, hN⟩ := hvis x hx
    filter_upwards [(eventually_ge_atTop N).prod_mk hN] with p hp
    rw [hFh]
    exact (hp.2 p.1 hp.1).1
  · rw [hFh]
    exact fun x hx => interior_mono (hW1 0) ((R n).handles_subset hx).1
  · filter_upwards [hhandles ε hε] with n hn x hx
    rw [hFh] at hx
    refine ⟨P.time x, hn x hx, ?_⟩
    rw [hFW]
    exact hWc x (interior_subset ((R n).handles_subset hx).1)
  · rw [hFp, hpq q hq ht]
  · obtain ⟨r, hr, -, -, -, h⟩ := hβ.exists_radius hs hs1
    rw [hFs', (R n).short_apply, hFR]
    exact (R n).density_outer fun hx => (h _ hx).1 ⟨(t, 0), by simpa using hr, rfl⟩
  · rw [hFb] at hq ⊢
    exact hbq q hq
  · rw [hFs', (R n).short_apply]
  · rw [hFW]
    exact hWc x hx

end SeibergWitten.HeegaardPlug

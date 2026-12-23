/-
The zeros of a limit near the short orbit and outside the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Basepoint
import Canon.Lemmas.SeibergWitten.HeegaardPlug.OutsidePlug
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortZeros

/-!
# The polynomials of a limit

The limit of a sequence of solutions near a generator of the Floer complex of a Heegaard diagram is
given near the short orbit by polynomials in the exponential of the complex time. Outside the plug
it consists of whole pages.

## Main results

* `SeibergWitten.HeegaardPlug.exists_hasPolynomials`
* `SeibergWitten.HeegaardPlug.IsLevelSequence.eq_zero_or_eq_top`
-/

open Complex Filter HeegaardFloer Metric Set SymmetricProductSpace
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : ℕ → Set (S × ℝ)}
  {T L : ℝ} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}
  {N : ℂ → S → ℕ∞} {B E : ℂ → ℂ → ℕ∞} {ε : ℝ} {x : SymmetricProductSpace S g} {k : ℕ}

/-- **The polynomials** of a limit near the short orbit, for solutions that are near a generator at
all positive times. -/
theorem exists_hasPolynomials {thin : Set (S × ℝ)} {F : PlugField o ι a b c thin T L}
    (hD : IsPlugDiagram a b c T) (hε : F.IsFine ε)
    (hx : x ∈ (torus fun j => range (a j)) ∩ torus fun j => range (b j)) (hk : k < T)
    (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.IsSteadyAt D (F.backMap q).2 ∧
      P.IsBoxAt F.backMap q ∧ P.TendstoAt F.backMap B q)
    (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
      P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q)
    (hn : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, IsNearLabel P F ε x k n s) :
    ∃ δ η k₀ f, HasPolynomials F B E k δ η k₀ f := by
  obtain ⟨η, k₀, δ, hk₀, hδ, hδ1, hη, hη0, hη1, hW, hF⟩ :=
    F.exists_backMap_eq_tubeMap hD.closedBall_subset hD.lt hD.irrational
  obtain ⟨p, -, hp, rfl⟩ := hD.exists_mk_eq hx
  have hR := F.short.radius_pos
  obtain ⟨f, hf, hf', hfB, hfE⟩ := exists_polynomial_of_tendstoAt F hk₀ hδ1 hη hη0 hη1 hF hk
    (fun q hq => (hB q hq).2.2) (fun q hq => (hE q hq).2.2) (fun y ⟨q, hq, hqy⟩ => by
      have h1 := (hE (-q.1, exp (-(q.1 * F.short.rotation 0) * I) * q.2)
        (by simpa [norm_exp] using hq)).1
      simpa [PlugField.tubeMap, ← mul_assoc, ← exp_add, hqy] using h1) (fun s₁ => by
      filter_upwards [hn s₁] with n hn s hs t w hw hw'
      have hwR : ‖w‖ < F.short.radius := by linarith
      refine (hn s hs).notMem s (by simp) _ (.inr ⟨(t, w), hw', rfl⟩) ?_
        fun q hq q' hq' t' ht' hy => ?_
      · by_contra! h1
        obtain ⟨p, hp, hpw⟩ := hε.mem_short _ h1.le
        have h2 : ‖p.2‖ < F.short.radius / 4 := hp
        rw [((F.short.eq_iff p (t, w) (h2.trans (by linarith)) hwR).1 hpw).1] at h2
        exact hw.not_gt h2
      · obtain ⟨i, rfl⟩ := mem_points_mk.1 hq
        exact F.page_ne_short hD.lt hD.irrational
          ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset)
            (hε.notMem_basepoint (q := q') (hp i)
              (image_mono (ball_subset_ball (by linarith [hε.pos])) hq')) ht' hwR hy.symm)
    fun s₁ => (hn s₁).mono fun n h s hs => (h s hs).integral_short
  refine ⟨δ, η, k₀, f, ⟨hδ, hk₀, hη, hη0, hη1, hf, hf', hfB, hfE, fun σ Z q hσ h0 hq hZ => ?_, hW⟩⟩
  -- whether the limit contains a point does not depend on the coordinates
  obtain ⟨h3, h4⟩ := hF σ Z q hσ h0 hq hZ
  obtain ⟨h5, h6, h7⟩ := hB (2 + I * σ, q⁻¹) (by
    have h6 : 2 - (2 + I * σ).re = σ.im := by simp
    rw [h6]
    exact F.mem_back_source h0 (hq.trans hδ1) hσ)
  obtain ⟨h8, h9, h10⟩ := hE (I * Z, k₀ * exp (2 * π * (σ - Z) / T)) (h3.trans (half_lt_self hR))
  rw [h7.eq_zero_iff h5 h6.map_nhds, h10.eq_zero_iff h8 h9.map_nhds, h4]

/-- The polynomials for a sequence on a manifold with a plug. -/
theorem IsLevelSequence.exists_hasPolynomials (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E) :
    ∃ δ η k₀ f, HasPolynomials (F 0) B E k δ η k₀ f :=
  HeegaardPlug.exists_hasPolynomials hD h.isFine h.mem_torus h.lt
    (fun q hq => ⟨h.isSteadyAt (.inl (.inr ((F 0).back.map_source hq))), h.isBoxAt_backMap hq,
      hL.back q hq⟩)
    (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq, hL.short q hq⟩)
    h.eventually_forall_isNearLabel

/-- **No sheets outside the plug**: there the limit has only whole pages. -/
theorem IsLevelSequence.eq_zero_or_eq_top (hD : IsPlugDiagram a b c T)
    (h : IsLevelSequence F A D P ε x k) (hL : HasLimit P (F 0) N B E) {ζ : ℂ}
    (hζ : 2 - ζ.re ∈ Ioo (5 / 2) (T + 1 / 2)) (w : ℂ) : B ζ w = 0 ∨ B ζ w = ⊤ := by
  obtain ⟨δ, η, k₀, f, hf⟩ := h.exists_hasPolynomials hD hL
  exact hf.eq_zero_or_eq_top hD.lt h.isFine (fun p => h.mem_circleSet)
    (fun q hq => ⟨h.isSteadyAt (.inl (.inr ((F 0).back.map_source hq))), h.isBoxAt_backMap hq,
      hL.back q hq⟩)
    (fun q hq => ⟨h.isSteadyAt_tubeMap hq, h.isBoxAt_tubeMap hq, hL.short q hq⟩)
    h.eventually_forall_isNearLabel hζ w

end SeibergWitten.HeegaardPlug

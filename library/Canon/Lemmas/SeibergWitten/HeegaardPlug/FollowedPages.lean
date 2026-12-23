/-
The zeros of the spinors of a sequence of solutions follow the points of its limit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedPhase
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Solutions follow the points of their limit

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.eventually_notMem`: there are no zeros near
  points that are not on the limit.
* `SeibergWitten.HeegaardPlug.PathSequence.eventually_integral_discDensity_eq`: the number of zeros
  in a disc.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.followsPoints`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M]
  [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ω S]
  {o : Manifold.Orientation (𝓡 3) M} {D : ℝ} {P : PathSequence o}

namespace PathSequence

variable {Φ : ℂ × S → ℝ × M} {N : ℂ → S → ℕ∞}

omit [IsManifold 𝓘(ℂ) ω S] in
/-- **Near points that are not on the limit** the spinors have no zeros. -/
theorem TendstoAt.eventually_notMem {q : ℂ × S} (h : P.TendstoAt Φ N q)
    (hs : P.IsSteadyAt D (Φ q).2) (hΦ : P.IsBoxAt Φ q) (h0 : N q.1 q.2 = 0) :
    ∀ᶠ y in atTop ×ˢ 𝓝 q, Φ y.2 ∉ P.smallSet y.1 :=
  (tendsto_fst.prodMk ((show Tendsto Φ _ _ from hΦ.map_nhds.le).comp tendsto_snd)).eventually
    ((h.eq_zero_iff hs hΦ.map_nhds).1 h0)

/-- **The number of zeros in a disc** is that of the points of the limit. -/
theorem eventually_integral_discDensity_eq {ζ : ℂ} {p : S} {r : ℝ} (hr : 0 < r)
    (hpr : closedBall (chartAt ℂ p p) r ⊆ (chartAt ℂ p).target) {N' : S → ℕ}
    (h : ∀ q ∈ (chartAt ℂ p).symm '' closedBall (chartAt ℂ p p) r, P.IsSteadyAt D (Φ (ζ, q)).2 ∧
      P.IsBoxAt Φ (ζ, q) ∧ P.TendstoAt Φ N (ζ, q) ∧ N ζ q = N' q)
    (h0 : ∀ w ∈ sphere (chartAt ℂ p p) r, N' ((chartAt ℂ p).symm w) = 0) :
    ∀ᶠ n in atTop, ∫ w in ball 0 1, discDensity (P.form n) (fun w => Φ (ζ,
      (chartAt ℂ p).symm (chartAt ℂ p p + r * w))) w =
        (∑ᶠ w ∈ ball (chartAt ℂ p p) r, N' ((chartAt ℂ p).symm w) : ℕ) := by
  have h1 (w) (hw : w ∈ closedBall (chartAt ℂ p p) r) := h _ ⟨w, hw, rfl⟩
  obtain ⟨-, Q, hQ, h3⟩ := exists_eventually_discDensity_eq
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p) hr hpr
    (fun w hw => (h1 w hw).1) (fun w hw => (h1 w hw).2.1) (fun w hw => (h1 w hw).2.2.1)
    fun w hw => by rw [(h1 w (sphere_subset_closedBall hw)).2.2.2, h0 w hw, Nat.cast_zero]
  refine h3.curry.mono fun n hn => hn.self_of_nhds.trans ?_
  rw [finsum_mem_eq_sum_of_inter_support_eq (t := Q), Nat.cast_sum]
  · refine Finset.sum_congr rfl fun w hw => ?_
    rw [(h1 w (ball_subset_closedBall ((hQ w).1 hw).1)).2.2.2, ENat.toNat_natCast]
  · ext w
    refine ⟨fun hw => ⟨(hQ w).2 ⟨hw.1, ?_⟩, hw.2⟩, fun hw => ⟨((hQ w).1 hw.1).1, hw.2⟩⟩
    rw [(h1 w (ball_subset_closedBall hw.1)).2.2.2]
    exact Nat.cast_ne_zero.2 hw.2

end PathSequence

variable {g : ℕ} {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : ℕ → Set (S × ℝ)} {T L : ℝ} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}

/-- On a line over which the limit has no whole pages, solutions **follow its points**. -/
theorem IsPlugSequence.followsPoints (h : IsPlugSequence F A D P) {N : ℂ → S → ℕ∞}
    {B E : ℂ → ℂ → ℕ∞} (hL : HasLimit P (F 0) N B E) {x : ℝ} {J : Set ℝ} {K : Set S}
    (hx : ∀ p ∈ K, (p, 2 - x) ∈ (F 0).page.source) {N' : ℝ → S → ℕ}
    (hN : ∀ t ∈ J, ∀ p ∈ K, N (x + t * I) p = N' t p) :
    FollowsPoints atTop P.field P.direction (F 0).pageMap x J K N' P.path := by
  have h1 (t) (ht : t ∈ J) (p) (hp : p ∈ K) :
      P.IsSteadyAt D ((F 0).pageMap (x + t * I, p)).2 ∧ P.IsBoxAt (F 0).pageMap (x + t * I, p) ∧
      P.TendstoAt (F 0).pageMap N (x + t * I, p) ∧ N (x + t * I) p = N' t p := by
    have h2 : (p, 2 - ((x + t * I : ℂ), p).1.re) ∈ (F 0).page.source := by simpa using hx p hp
    exact ⟨h.isSteadyAt (.inl (.inl ((F 0).page.map_source h2))), h.isBoxAt_pageMap h2,
      hL.page _ h2, hN t ht p hp⟩
  refine ⟨h.eventually_isSmoothFamily, fun t ht p hp h0 => ?_, P.form, .of_forall P.isWindingForm,
    fun t ht p r hr hpr hK h0 => PathSequence.eventually_integral_discDensity_eq hr hpr
      (fun q hq => h1 t ht q (hK hq)) h0⟩
  obtain ⟨h2, h3, h4, h5⟩ := h1 t ht p hp
  exact (tendsto_fst.prodMk ((Continuous.tendsto' (by fun_prop : Continuous fun y : ℝ × S =>
    ((x + y.1 * I : ℂ), y.2)) (t, p) _ rfl).comp (tendsto_snd.mono_right
      nhdsWithin_le_nhds))).eventually (h4.eventually_notMem h2 h3 (by rw [h5, h0, Nat.cast_zero]))

end SeibergWitten.HeegaardPlug

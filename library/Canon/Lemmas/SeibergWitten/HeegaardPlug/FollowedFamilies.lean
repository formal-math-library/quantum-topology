/-
Families of paths whose sequences follow given points.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CarriedPhase
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscNumbers
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LimitPoints
import Canon.Lemmas.SeibergWitten.LargeField.WindingFormExists

/-!
# Families of paths that follow points

## Main results

* `SeibergWitten.HeegaardPlug.eventually_of_forall_frequently`: properties of families of paths.
* `SeibergWitten.HeegaardPlug.followsPoints_of_forall_exists`: a family of paths follows given
  points if this holds for its sequences, after the choice of subsequences.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o} {d : M → Fin 3 → ℝ}
  {w : ℝ → ℝ → MonopoleFloer.Field M} (hd : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d)
  (hd1 : ∀ y, d y ⬝ᵥ d y = 1) (hw : ∀ᶠ r in atTop, MonopoleFloer.IsSmoothFamily (w r))
include hd hd1

/-- The two-forms of the zeros of a family of paths. -/
private theorem exists_forall_isWindingForm (G : ExactField o) (w : ℝ → ℝ → MonopoleFloer.Field M) :
    ∃ τ : ℝ → ℝ × M → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ,
      ∀ r, MonopoleFloer.IsSmoothFamily (w r) → LargeField.IsWindingForm G.isFrame
        (fun y => G.vector (d y) y) G.field (w r) (τ r) := by
  have hdir : direction G.isFrame (fun y => G.vector (d y) y) = d :=
    funext fun y => direction_sum_smul _ (by simpa only [dotProduct, ← sq] using hd1 y)
  have h (r : ℝ) (hr : MonopoleFloer.IsSmoothFamily (w r)) :=
    LargeField.exists_isWindingForm (he := G.isFrame) (u := fun y => G.vector (d y) y)
      (v := G.field) (hdir.symm ▸ hd) (fun y => by rw [hdir, hd1]) G.contMDiff hr
  choose! τ hτ using h
  exact ⟨τ, hτ⟩

include hw

/-- What holds for members of each sequence of a family of paths holds in the end. -/
theorem eventually_of_forall_frequently {p : ℝ → Prop} (h : ∀ P : PathSequence o,
    (∀ n, P.field n = G) → P.direction = d → (∀ n, P.path n = w (P.strength n)) →
      ∃ᶠ n in atTop, p (P.strength n)) : ∀ᶠ r in atTop, p r := by
  obtain ⟨τ, hτ⟩ := exists_forall_isWindingForm hd hd1 G w
  by_contra hcon
  obtain ⟨r, hr, h1⟩ := exists_seq_forall_of_frequently
    ((not_eventually.1 hcon).and_eventually hw)
  obtain ⟨n, hn⟩ := (h ⟨fun _ => G, d, r, fun n => w (r n), fun n => τ (r n), hd, hd1, hr,
    fun n => hτ _ (h1 n).2⟩ (fun _ => rfl) rfl fun _ => rfl).exists
  exact (h1 n).1 hn

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [CompactSpace S]
  [IsManifold 𝓘(ℂ) ω S] {Φ : ℂ × S → ℝ × M} {x : ℝ} {J : Set ℝ} {K : Set S} {N' : ℝ → S → ℕ}

/-- A family of paths **follows given points** if each sequence of its members has a subsequence
whose zeros tend to them. -/
theorem followsPoints_of_forall_exists (h : ∀ P : PathSequence o, (∀ n, P.field n = G) →
    P.direction = d → (∀ n, P.path n = w (P.strength n)) → ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (D : ℝ)
      (N : ℂ → S → ℕ∞), ∀ t ∈ J, ∀ p ∈ K, N (x + t * I) p = N' t p ∧
        (P.comp hφ).IsSteadyAt D (Φ (x + t * I, p)).2 ∧ (P.comp hφ).IsBoxAt Φ (x + t * I, p) ∧
          (P.comp hφ).TendstoAt Φ N (x + t * I, p)) :
    FollowsPoints atTop (fun _ => G) d Φ x J K N' w := by
  have : SecondCountableTopology S := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  obtain ⟨τ, hτ⟩ := exists_forall_isWindingForm hd hd1 G w
  have key (r : ℕ → ℝ) (hr : Tendsto r atTop atTop)
      (hs : ∀ n, MonopoleFloer.IsSmoothFamily (w (r n))) :=
    h ⟨fun _ => G, d, r, fun n => w (r n), fun n => τ (r n), hd, hd1, hr, fun n => hτ _ (hs n)⟩
      (fun _ => rfl) rfl fun _ => rfl
  refine ⟨hw, fun t ht p hp h0 => ?_, τ, hw.mono hτ, fun t ht p ρ hρ hpρ hK h0 => ?_⟩
  · by_contra hcon
    obtain ⟨s, hs, h1⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually (tendsto_fst.eventually hw))
    obtain ⟨φ, hφ, D, N, h2⟩ := key _ (tendsto_fst.comp hs) fun n => (h1 n).2
    obtain ⟨hN, h3, h4, h5⟩ := h2 t ht p hp
    have h6 := (h5.eq_zero_iff h3 h4.map_nhds).1 (by rw [hN, h0, Nat.cast_zero])
    have h7 : Tendsto (fun n => Φ (x + (s (φ n)).2.1 * I, (s (φ n)).2.2)) atTop
        (𝓝 (Φ (x + t * I, p))) :=
      ((show Tendsto _ _ _ from h4.map_nhds.le).comp (Continuous.tendsto' (by fun_prop :
        Continuous fun y : ℝ × S => ((x + y.1 * I : ℂ), y.2)) (t, p) _ rfl)).comp
          (((tendsto_snd.comp hs).mono_right nhdsWithin_le_nhds).comp hφ.tendsto_atTop)
    obtain ⟨n, hn⟩ := ((tendsto_id.prodMk h7).eventually h6).exists
    exact (h1 (φ n)).1 hn
  · by_contra hcon
    obtain ⟨r, hr, h1⟩ := exists_seq_forall_of_frequently
      ((not_eventually.1 hcon).and_eventually hw)
    obtain ⟨φ, hφ, D, N, h2⟩ := key r hr fun n => (h1 n).2
    have h3 (v) (hv : v ∈ closedBall (chartAt ℂ p p) ρ) := h2 t ht _ (hK ⟨v, hv, rfl⟩)
    obtain ⟨-, Q, hQ, h4⟩ := PathSequence.exists_eventually_discDensity_eq
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p) hρ hpρ (fun v hv => (h3 v hv).2.1)
      (fun v hv => (h3 v hv).2.2.1) (fun v hv => (h3 v hv).2.2.2)
      fun v hv => by rw [(h3 v (sphere_subset_closedBall hv)).1, h0 v hv, Nat.cast_zero]
    obtain ⟨n, hn⟩ := h4.curry.exists
    refine (h1 (φ n)).1 (hn.self_of_nhds.trans ?_)
    rw [finsum_mem_eq_sum_of_inter_support_eq (t := Q), Nat.cast_sum]
    · refine Finset.sum_congr rfl fun v hv => ?_
      rw [(h3 v (ball_subset_closedBall ((hQ v).1 hv).1)).1, ENat.toNat_natCast]
    · ext v
      refine ⟨fun hv => ⟨(hQ v).2 ⟨hv.1, ?_⟩, hv.2⟩, fun hv => ⟨((hQ v).1 hv.1).1, hv.2⟩⟩
      rw [(h3 v (ball_subset_closedBall hv.1)).1]
      exact Nat.cast_ne_zero.2 hv.2

end SeibergWitten.HeegaardPlug

/-
The points where solutions of the Seiberg-Witten equations near a holomorphic current are small.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Action
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation
import Canon.Lemmas.SeibergWitten.VortexPosition.ThickLimit

/-!
# Small points near a current

The zeros of trajectories of the Seiberg-Witten equations with large perturbations converge to a
holomorphic current. So each sequence of points where these spinors are small has a subsequence that
converges to a point of the current, or goes to one of the ends and converges to a cylinder over an
orbit there.

## Main results

* `EmbeddedContact.TendstoCurve.ne_zero_of_tendsto`: limits of points of a sequence of sets.
* `SeibergWitten.VortexPosition.HasThickLimit.exists_tendsto`: limits of small points.
-/

open EmbeddedContact Filter Manifold MonopoleFloer SeibergWitten.LargeField Set Topology
open FarFloer.Taubes (Space)
open SeibergWitten.VortexSurface (leftMul)
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
  {a : ℕ → ℝ} {m : ℝ × M → ℕ}

/-- **Limits of points** of a sequence of sets are points of the limit. -/
theorem TendstoCurve.ne_zero_of_tendsto (h : TendstoCurve α X univ Z c a m)
    (hm : IsClosed {x | m x ≠ 0}) {q : ℕ → ℝ × M} {x : ℝ × M} (hq : Tendsto q atTop (𝓝 x))
    (hZ : ∃ᶠ n in atTop, raise (a n) (q n) ∈ Z n) : m x ≠ 0 := by
  intro h0
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hq.eventually_mem (hm.isOpen_compl.mem_nhds (not_not.2 h0)))
  have h1 := (hq.comp (tendsto_add_atTop_nat N)).isCompact_insert_range
  have h2 := h.eventually_notMem _ h1 (subset_univ _) (by
    rintro _ (rfl | ⟨n, rfl⟩)
    · exact h0
    · exact not_not.1 (hN (n + N) (Nat.le_add_left N n)))
  obtain ⟨n, hn, hn', hnN⟩ := (hZ.and_eventually (h2.and (eventually_ge_atTop N))).exists
  exact hn' (q n) (mem_insert_of_mem _ ⟨n - N, by simp [Nat.sub_add_cancel hnN]⟩) hn

end EmbeddedContact

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : Manifold3.IsContactForm o α) {E : ℝ}
  {r a : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ} {𝒞 : Set (ℝ × Y) →₀ ℕ}
  (h : HasThickLimit he u v b α E r a z p m 𝒞)

include hα h in
/-- **The points where the spinors are small** have limits on the current, or on the cylinders at
its ends. -/
theorem HasThickLimit.exists_tendsto {φ : ℕ → ℕ} (hφ : StrictMono φ) {q : ℕ → ℝ × Y}
    (hq : ∀ n, raise (a (φ n)) (q n) ∈ smallSet he u v (z (φ n))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ y, Tendsto (fun n => (q (ψ n)).2) atTop (𝓝 y) ∧
      ((∃ t, Tendsto (fun n => (q (ψ n)).1) atTop (𝓝 t) ∧ currentWeight 𝒞 (t, y) ≠ 0) ∨
        (Tendsto (fun n => (q (ψ n)).1) atTop atTop ∧ cylinderWeight p (0, y) ≠ 0) ∨
        (Tendsto (fun n => (q (ψ n)).1) atTop atBot ∧ cylinderWeight m (0, y) ≠ 0)) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨c, hc, hb⟩ := h.exists_isBrokenLimit
  obtain ⟨⟨t, y⟩, ψ, hψ, hψq⟩ := SeqCompactSpace.tendsto_subseq
    fun n => (((q n).1 : EReal), (q n).2)
  have h1 : Tendsto (fun n => ((q (ψ n)).1 : EReal)) atTop (𝓝 t) := hψq.fst_nhds
  have h2 : Tendsto (fun n => (q (ψ n)).2) atTop (𝓝 y) := hψq.snd_nhds
  have h3 := hφ.comp hψ
  obtain ⟨hp, hm⟩ := (hb.isTamedCurrent 0).isOrbitSet
  refine ⟨ψ, hψ, y, h2, ?_⟩
  have key {k : Set Y →₀ ℕ} (hk : Manifold3.IsOrbitSet α k)
      (h4 : TendstoCurve α (leftMul he v) univ ((fun n => smallSet he u v (z n)) ∘ φ ∘ ψ)
        (c ∘ φ ∘ ψ) (fun n => (q (ψ n)).1 + a (φ (ψ n))) (cylinderWeight k)) :
      cylinderWeight k (0, y) ≠ 0 := by
    refine h4.ne_zero_of_tendsto (isClosed_setOf_cylinderWeight_ne_zero hα hk)
      (q := fun n => (0, (q (ψ n)).2)) (tendsto_const_nhds.prodMk_nhds h2) (.of_forall fun n => ?_)
    simpa [raise] using hq (ψ n)
  induction t with
  | bot =>
    have h4 := EReal.tendsto_coe_nhds_bot_iff.1 h1
    refine .inr (.inr ⟨h4, key hm (hb.tendstoCurve_between (φ ∘ ψ) _ 0 h3 (by simp) fun i _ => ?_)⟩)
    refine (tendsto_neg_atBot_atTop.comp h4).congr fun n => ?_
    simp
  | top =>
    have h4 := EReal.tendsto_coe_nhds_top_iff.1 h1
    refine .inr (.inl ⟨h4, key hp (hb.tendstoCurve_between (φ ∘ ψ) _ 1 h3 (fun i _ => ?_) ?_)⟩)
    · refine h4.congr fun n => ?_
      simp
    · simp
  | coe t =>
    have h4 := EReal.tendsto_coe.1 h1
    refine .inl ⟨t, h4, ?_⟩
    refine ((hb.tendstoCurve 0).comp h3).ne_zero_of_tendsto ((hb.isTamedCurrent 0).isClosed hα)
      (h4.prodMk_nhds h2) (.of_forall fun n => hq (ψ n))

end SeibergWitten.VortexPosition

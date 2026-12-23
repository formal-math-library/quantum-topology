/-
The zeros of trajectories near the limit current.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Semicontinuity
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisClose
import Canon.Lemmas.SeibergWitten.VortexPosition.AxisLine
import Canon.Lemmas.SeibergWitten.VortexPosition.Displacement
import Canon.Lemmas.SeibergWitten.VortexPosition.SimplePoints
import Canon.Lemmas.SeibergWitten.VortexPosition.SmallPoints

/-!
# Zeros near simple parts of the limit

Let the zeros of trajectories converge to a current, and let them be within `δ n` of it, where
`δ n √(r n)` is bounded below. Their displacement in units of `δ n` has a limit, which solves the
linearised equation. If all bounded solutions are tangent, the zeros are within `o(δ n)` of the
current.

## Main results

* `SeibergWitten.VortexPosition.exists_subseq_simplePart`: zeros near simple points. Here also the
  direction of time solves the equation, but the trajectories have a zero on a given line.
* `SeibergWitten.VortexPosition.exists_subseq_end`: zeros far out, near orbits of multiplicity one.
-/

open EmbeddedContact Filter Manifold Metric MonopoleFloer SeibergWitten.LargeField Set
open SeibergWitten.VortexSurface (IsReebFrame leftMul)
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {N : ℕ}
  {κ : Y → EuclideanSpace ℝ (Fin N)}

/-- Points near a compact set lie in a given neighbourhood of it. -/
theorem exists_forall_dist_le_mem (hκ : Continuous κ) (hi : Function.Injective κ)
    {Q Ω : Set (ℝ × Y)} (hQ : IsCompact Q) (hΩ : IsOpen Ω) (hQΩ : Q ⊆ Ω) :
    ∃ ε > 0, ∀ p ∈ Q, ∀ q : ℝ × Y, dist (p.1, κ p.2) (q.1, κ q.2) ≤ ε → q ∈ Ω := by
  have h1 : Topology.IsClosedEmbedding (Prod.map id κ : ℝ × Y → ℝ × EuclideanSpace ℝ (Fin N)) :=
    Topology.IsClosedEmbedding.id.prodMap (hκ.isClosedEmbedding hi)
  obtain ⟨ε, hε, h2⟩ := Metric.exists_pos_forall_lt_edist (hQ.image h1.continuous)
    (h1.isClosedMap _ hΩ.isClosed_compl) (disjoint_image_of_injective h1.injective
      (disjoint_compl_right_iff_subset.2 hQΩ))
  refine ⟨ε, hε, fun p hp q hq => by_contra fun h => ?_⟩
  have h3 := h2 _ (mem_image_of_mem _ hp) _ (mem_image_of_mem _ h)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at h3
  exact hq.not_gt (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.2 |>.1 h3)

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {o : Manifold.Orientation (𝓡 3) Y}
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hα : IsReebFrame o he α v)
  (hκ : ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ κ ∧ Function.Injective κ ∧
    ∀ y, Function.Injective (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) κ y))
  {E E₀ : ℝ} {r a δ : ℕ → ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y} {p m : Set Y →₀ ℕ}
  {𝒞 : Set (ℝ × Y) →₀ ℕ} (h : HasThickLimit he u v b α E₀ r a z p m 𝒞)
  (hz : ∀ n, IsThickPath he u v b E (r n) (z n)) (hδ : Tendsto δ atTop (𝓝 0))
  (hδ0 : ∀ n, 0 < δ n) (hδr : ∀ n, 1 ≤ E * δ n * √(r n)) (hS : ∀ n (p : ℝ × Y),
    alphaPath he u v (z n) (p.1 + a n) p.2 = 0 →
      ∃ q, currentWeight 𝒞 q ≠ 0 ∧ dist (p.1, κ p.2) (q.1, κ q.2) ≤ δ n)

include hdir hn hb hα hκ h hz hδ hδ0 hδr hS

/-- **Zeros near the simple part** of a rigid current. -/
theorem exists_subseq_simplePart
    (hW : ∀ p ∈ simplePart 𝒞, ∃ K Ψ J, Ψ 0 = p ∧ IsAxisChart he v K (simplePart 𝒞) Ψ J)
    (hker : ∀ V, IsNormalSolution he v (simplePart 𝒞) V → (∃ M, ∀ p, ‖V p‖ ≤ M) → ∃ c : ℝ,
      ∀ K Ψ J, IsAxisChart he v K (simplePart 𝒞) Ψ J →
        ∃ a, boxQuaternion he Ψ 0 (a, 0) = V (Ψ 0) - c)
    {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΨ : IsAxisChart he v K (simplePart 𝒞) Ψ J) {x₁ : ℂ}
    (hx₁ : ∀ (s t : ℝ) (c : ℂ), boxQuaternion he Ψ 0 (c, t * x₁) = s → s = 0 ∧ t = 0)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) (h0 : ∀ᶠ n in atTop,
      alphaPath he u v (z n) ((Ψ (0, t n * x₁)).1 + a n) (Ψ (0, t n * x₁)).2 = 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ Q, IsCompact Q → (∀ w ∈ Q, currentWeight 𝒞 w ≤ 1) → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ w ∈ Q, alphaPath he u v (z (φ n)) (w.1 + a (φ n)) w.2 = 0 →
        ∃ q ∈ simplePart 𝒞, dist (w.1, κ w.2) (q.1, κ q.2) ≤ ε * δ (φ n) := by
  obtain ⟨c, hc, hlim⟩ := h.exists_isBrokenLimit
  have hT := hlim.isTamedCurrent 0
  have hΩ : IsOpen {p | currentWeight 𝒞 p ≤ 1} := isOpen_iff_eventually.2 fun p hp =>
    (hT.eventually_currentWeight_le hα.isContactForm p).mono fun q hq => hq.trans hp
  obtain ⟨φ, V, hφ, hV, h1⟩ := exists_subseq_displacement hdir hn hα.contMDiff hα.dotProduct_self hb
    hα hκ h.tendsto_atTop hz hc (Z := fun _ => simplePart 𝒞) (Z' := simplePart 𝒞) hΩ
    (fun p hp => ⟨id, fun hp' => by
      have h2 : currentWeight 𝒞 p ≠ 1 := hp'
      have h3 : currentWeight 𝒞 p ≤ 1 := hp
      omega⟩) ((hlim.tendstoCurve 0).mono (subset_univ _)) (fun p hp => by
        obtain ⟨K, Ψ, J, h2, h3⟩ := hW p hp.1
        exact ⟨fun _ => Ψ, Ψ, h2, K, fun _ => J, J, h3, .of_forall fun _ => h3,
          fun _ _ => tendsto_const_nhds⟩) hδ hδr fun Q hQ hQΩ => by
        obtain ⟨ε, hε, h2⟩ := exists_forall_dist_le_mem hκ.1.continuous hκ.2.1 hQ hΩ hQΩ
        filter_upwards [hδ.eventually_le_const hε] with n hn p hp h0
        obtain ⟨q, hq, hqp⟩ := hS n p h0
        exact ⟨q, le_antisymm (h2 p hp q (hqp.trans hn)) (Nat.one_le_iff_ne_zero.2 hq), hqp⟩
  have hmem {w : ℝ × Y} (hw : w ∈ simplePart 𝒞) : w ∈ simplePart 𝒞 ∩ {p | currentWeight 𝒞 p ≤ 1} :=
    ⟨hw, le_of_eq hw⟩
  obtain ⟨c₀, hc₀⟩ := hker V (fun p hp => by
    obtain ⟨K, -, Ψ', J', g, h2, h3, h4, -⟩ := h1 p (hmem hp)
    exact ⟨K, Ψ', J', g, h2, h3, h4⟩) hV
  have hb0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  -- the field is tangent up to a multiple of the translation
  have key {K' : ℝ} {Ψ' : ℂ × ℂ → ℝ × Y} {J' : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {g : ℂ → ℂ}
      (h3 : IsAxisChart he v K' (simplePart 𝒞) Ψ' J') (h4 : IsNormalFunction he Ψ' J' V g) :
      ∃ a, boxQuaternion he Ψ' 0 (a, g 0) = c₀ := by
    obtain ⟨a₁, h5⟩ := h4.exists_eq 0 hb0
    obtain ⟨a₂, h6⟩ := hc₀ _ _ _ h3
    refine ⟨a₁ - a₂, ?_⟩
    rw [show (a₁ - a₂, g 0) = (a₁, g 0) - (a₂, 0) by simp, map_sub, h6]
    exact (congrArg (· - _) h5).trans (sub_sub_cancel _ _)
  obtain rfl : c₀ = 0 := by
    obtain ⟨K', Ψn, Ψ', J', g, h2, h3, h4, h5, h6⟩ :=
      h1 (Ψ 0) (hmem ((hΨ.mem_iff 0 (mem_ball_self two_pos)).2 rfl))
    obtain ⟨a₁, h7⟩ := key h3 h4
    refine hΨ.eq_zero_of_eventually h3 h2.symm hx₁ (ht.comp hφ.tendsto_atTop) (δ := δ ∘ φ)
      (.of_forall fun n => hδ0 (φ n)) (fun ε hε => ?_) h7
    · have h8 := h5.eventually_norm_sub_le (D := fun n => {p | alphaPath he u v (z (φ n))
        (p.1 + a (φ n)) p.2 = 0}) (δ := δ ∘ φ) (h4.contDiffOn.continuousOn.continuousAt
          (ball_mem_nhds 0 one_pos)) h6 hε
      filter_upwards [h8, tendsto_fst.eventually (hφ.tendsto_atTop.eventually h0)] with x hx hx0 hxΨ
      refine hx ?_
      rw [hxΨ]
      exact hx0
  refine ⟨φ, hφ, fun Q hQ hQ1 ε hε => ?_⟩
  refine (Eventually.curry (hQ.mem_prod_nhdsSet_of_forall (l := atTop) (s := {x : ℕ × (ℝ × Y) |
    alphaPath he u v (z (φ x.1)) (x.2.1 + a (φ x.1)) x.2.2 = 0 → ∃ q ∈ simplePart 𝒞,
      dist (x.2.1, κ x.2.2) (q.1, κ q.2) ≤ ε * δ (φ x.1)}) fun w hw => ?_)).mono
        fun n hn => hn.self_of_nhdsSet
  by_cases hw1 : currentWeight 𝒞 w ≠ 1
  · have hw0 : w ∈ {x | currentWeight 𝒞 x ≠ 0}ᶜ := fun h' => by
      have h2 : currentWeight 𝒞 w ≠ 0 := h'
      have h3 := hQ1 w hw
      omega
    obtain ⟨B, hB, hwB, hB0⟩ :=
      exists_compact_subset (hT.isClosed hα.isContactForm).isOpen_compl hw0
    obtain ⟨ε', hε', h2⟩ := exists_forall_dist_le_mem hκ.1.continuous hκ.2.1 hB
      (hT.isClosed hα.isContactForm).isOpen_compl hB0
    filter_upwards [(hφ.tendsto_atTop.eventually (hδ.eventually_le_const hε')).prod_mk
      (mem_interior_iff_mem_nhds.1 hwB)] with x hx hx0
    obtain ⟨q, hq, hqx⟩ := hS _ _ hx0
    exact (h2 _ hx.2 q (hqx.trans hx.1) hq).elim
  obtain ⟨K', Ψn, Ψ', J', g, rfl, h3, h4, h5, h6⟩ := h1 w (hmem (not_not.1 hw1))
  obtain ⟨a₁, h7⟩ := key h3 h4
  have hg : g 0 = 0 := by
    have h8 := h3.norm_le 0 (mem_ball_self two_pos) (a₁, g 0)
    rw [h7] at h8
    simp at h8
    exact h8.2
  have h8 := h5.eventually_exists_norm_sub_le (D := fun n => {p | alphaPath he u v (z (φ n))
    (p.1 + a (φ n)) p.2 = 0}) (δ := δ ∘ φ) (h4.contDiffOn.continuousOn.continuousAt
      (ball_mem_nhds 0 one_pos)) hg h6 (F := fun p => (p.1, κ p.2)) ?_ hε
  · filter_upwards [h8] with x hx hx0
    obtain ⟨q, hq, hqx⟩ := hx hx0
    exact ⟨q, hq, (dist_eq_norm _ _).trans_le hqx⟩
  · exact (contMDiff_fst.prodMk_space (hκ.1.comp contMDiff_snd)).contMDiffAt.of_le (by simp)

omit hδ0 in
/-- **Zeros near the simple ends** of a rigid current. -/
theorem exists_subseq_end {σ : ℤˣ} {q : Set Y →₀ ℕ} (hq : q = if σ = 1 then p else m) {C U : Set Y}
    (hC : C ∈ Manifold3.reebOrbits α) (hqC : q C = 1) (hU : IsOpen U) (hCU : C ⊆ U)
    (hUq : ∀ D ∈ q.support, D ≠ C → Disjoint U D)
    (hU1 : ∀ x : ℝ × Y, x.2 ∈ U → currentWeight 𝒞 x ≤ 1) {t : ℕ → ℝ}
    (ht : Tendsto (fun n => ((σ : ℤ) : ℝ) * t n) atTop atTop)
    (hZ : ∀ x : ℝ × Y, x.2 ∈ C → ∃ Ψ Ψ', Ψ' 0 = x ∧ TendstoAxisChart he v
      (fun n => {x | raise (t n) x ∈ simplePart 𝒞}) (univ ×ˢ C) Ψ Ψ')
    (hker : ∀ V, IsNormalSolution he v (univ ×ˢ C) V → (∃ M, ∀ p, ‖V p‖ ≤ M) → ∀ K Ψ J,
      IsAxisChart he v K (univ ×ˢ C) Ψ J → ∃ a, boxQuaternion he Ψ 0 (a, 0) = V (Ψ 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ y ∈ C, ∀ ε > 0, ∀ᶠ x : ℕ × (ℝ × Y) in atTop ×ˢ 𝓝 (0, y),
      alphaPath he u v (z (φ x.1)) (x.2.1 + (t (φ x.1) + a (φ x.1))) x.2.2 = 0 →
        ∃ q ∈ simplePart 𝒞, dist (x.2.1 + t (φ x.1), κ x.2.2) (q.1, κ q.2) ≤ ε * δ (φ x.1) := by
  obtain ⟨c, hc, hlim⟩ := h.exists_isBrokenLimit
  have hqo : Manifold3.IsOrbitSet α q := by
    obtain ⟨h1, h2⟩ := (hlim.isTamedCurrent 0).isOrbitSet
    rw [hq]
    split_ifs
    exacts [h1, h2]
  have hlim' : TendstoCurve α (leftMul he v) univ (fun n => smallSet he u v (z n)) c
      (fun n => t n + a n) (cylinderWeight q) := by
    rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [if_pos rfl] at hq
      subst hq
      refine hlim.tendstoCurve_between id _ 1 strictMono_id (fun i _ => ?_) (by simp)
      simpa using ht
    · rw [if_neg (by decide)] at hq
      subst hq
      refine hlim.tendstoCurve_between id _ 0 strictMono_id (by simp) fun i _ => ?_
      simpa using ht
  have hm (x : ℝ × Y) (hx : x ∈ (univ : Set ℝ) ×ˢ U) (hxC : x ∉ (univ : Set ℝ) ×ˢ C) :
      cylinderWeight q x = 0 := by
    by_contra h2
    obtain ⟨D, hD, hxD⟩ := cylinderWeight_ne_zero_iff.1 h2
    exact disjoint_left.1 (hUq D hD fun h3 => hxC ⟨trivial, h3 ▸ hxD⟩) hx.2 hxD
  obtain ⟨φ, V, hφ, hV, h1⟩ := exists_subseq_displacement hdir hn hα.contMDiff hα.dotProduct_self hb
    hα hκ h.tendsto_atTop hz hc (Z := fun n => {x | raise (t n) x ∈ simplePart 𝒞})
    (isOpen_univ.prod hU) (fun x hx => ⟨fun hxC =>
      (cylinderWeight_eq hα.isContactForm hqo hC hxC.2).trans hqC, hm x hx⟩)
    (hlim'.mono (subset_univ _)) (fun x hx => hZ x hx.1.2) hδ hδr fun Q hQ hQU => by
      obtain ⟨ε, hε, h2⟩ := exists_forall_dist_le_mem hκ.1.continuous hκ.2.1 hQ
        (isOpen_univ.prod hU) hQU
      filter_upwards [hδ.eventually_le_const hε] with n hn p hp h0
      obtain ⟨q, hq, hqp⟩ := hS n (p.1 + t n, p.2) (by simpa [add_assoc] using h0)
      have h3 : dist (p.1, κ p.2) (q.1 - t n, κ q.2) = dist (p.1 + t n, κ p.2) (q.1, κ q.2) := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        ext1
        · simp
          ring
        · rfl
      have h4 := h2 p hp (q.1 - t n, q.2) (h3.trans_le (hqp.trans hn))
      refine ⟨(q.1 - t n, q.2), ?_, h3.trans_le hqp⟩
      have h5 : raise (t n) (q.1 - t n, q.2) = q := by simp [raise]
      refine (congrArg (· ∈ simplePart 𝒞) h5).mpr ?_
      exact le_antisymm (hU1 q h4.2) (Nat.one_le_iff_ne_zero.2 hq)
  have hmem {w : ℝ × Y} (hw : w ∈ (univ : Set ℝ) ×ˢ C) : w ∈ (univ ×ˢ C) ∩ (univ ×ˢ U) :=
    ⟨hw, trivial, hCU hw.2⟩
  refine ⟨φ, hφ, fun y hy ε hε => ?_⟩
  obtain ⟨K', Ψn, Ψ', J', g, h2, h3, h4, h5, h6⟩ := h1 (0, y) (hmem ⟨trivial, hy⟩)
  obtain ⟨a₁, h7⟩ := h4.exists_eq 0 (mem_ball_self one_pos)
  obtain ⟨a₂, h8⟩ := hker V (fun p hp => by
    obtain ⟨K, -, Ψ', J', g, h2, h3, h4, -⟩ := h1 p (hmem hp)
    exact ⟨K, Ψ', J', g, h2, h3, h4⟩) hV _ _ _ h3
  have hg : g 0 = 0 := by
    have h9 : boxQuaternion he Ψ' 0 (a₁ - a₂, g 0) = 0 := by
      rw [show (a₁ - a₂, g 0) = (a₁, g 0) - (a₂, 0) by simp, map_sub, h8]
      exact sub_eq_zero.2 h7
    have h10 := h3.norm_le 0 (mem_ball_self two_pos) (a₁ - a₂, g 0)
    rw [h9] at h10
    simp at h10
    exact h10.2
  have h9 := h5.eventually_exists_norm_sub_le (D := fun n => {p | alphaPath he u v (z (φ n))
    (p.1 + (t (φ n) + a (φ n))) p.2 = 0}) (δ := δ ∘ φ) (h4.contDiffOn.continuousOn.continuousAt
      (ball_mem_nhds 0 one_pos)) hg h6 (F := fun p => (p.1, κ p.2)) ?_ hε
  · rw [h2] at h9
    filter_upwards [h9] with x hx hx0
    obtain ⟨q, hq, hqx⟩ := hx hx0
    refine ⟨_, hq, (dist_eq_norm _ _).trans_le (le_trans (le_of_eq ?_) hqx)⟩
    simp [raise]
  · exact (contMDiff_fst.prodMk_space (hκ.1.comp contMDiff_snd)).contMDiffAt.of_le (by simp)

end SeibergWitten.VortexPosition

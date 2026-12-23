/-
A lane through a chain of walls.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.LaneExtend

/-!
# Chains of walls

Boxes about walls, each joined to the next through a region of its own between the walls, give one
lane which crosses the walls in that order, near each of them as a product in its box, and meets
them nowhere else: the lane is extended wall by wall, each time inside the next region.

## Main results

* `Sutured.GoodSurface.exists_lane_chain`: the lane.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M]

/-- Finitely many properties near the centre hold on one small square. -/
private theorem exists_radius {P : ℕ → ℝ × ℝ → Prop} (N : ℕ)
    (hP : ∀ m ≤ N, ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), P m q) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r > 0, r ≤ ρ ∧ ∀ m ≤ N, ∀ q : ℝ × ℝ, |q.1| ≤ r → |q.2| ≤ r → P m q := by
  have h : ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), ∀ m ∈ Finset.range (N + 1), P m q :=
    (Finset.eventually_all _).2 fun m hm => hP m (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  refine ⟨min r ρ, lt_min hr hρ, min_le_right _ _, fun m hm q h1 h2 =>
    hball ?_ m (Finset.mem_range.2 (Nat.lt_succ_of_le hm))⟩
  rw [Metric.mem_closedBall, Prod.dist_eq]
  simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
  exact max_le (h1.trans (min_le_left _ _)) (h2.trans (min_le_left _ _))

/-- **The chain.**  Boxes `B m` about walls, with the side below `B (m + 1)` joined in the boundary
off `K` to the side above `B m`, these regions being different for different `m` and not reached
from below `B 0`, give a lane through all of them in order. -/
theorem exists_lane_chain {K : Set M} (hK : IsClosed K) {N : ℕ}
    {B : ℕ → EuclideanHalfSpace 3 → M} (hB : ∀ m ≤ N, IsBox (B m)) {g : ℕ → M}
    (hQ : ∀ m ≤ N, ∀ᶠ q : ℝ × ℝ in 𝓝 0, B m (point 0 q.1 q.2) ∈ K ↔ q.2 = 0)
    (hdist : ∀ j ≤ N, ∀ k ≤ N, j ≠ k → B j (point 0 0 0) ≠ B k (point 0 0 0))
    (hup : ∀ m < N, ∀ᶠ q : ℝ × ℝ in 𝓝 0, 0 < q.2 →
      JoinedIn ((𝓡∂ 3).boundary M \ K) (g m) (B m (point 0 q.1 q.2)))
    (hdown : ∀ m < N, ∀ᶠ q : ℝ × ℝ in 𝓝 0, q.2 < 0 →
      JoinedIn ((𝓡∂ 3).boundary M \ K) (g m) (B (m + 1) (point 0 q.1 q.2)))
    (hsep : ∀ j k, j < k → k < N → ¬JoinedIn ((𝓡∂ 3).boundary M \ K) (g j) (g k))
    (hstart : ∀ k < N, ∀ᶠ q : ℝ × ℝ in 𝓝 0, q.2 < 0 →
      ¬JoinedIn ((𝓡∂ 3).boundary M \ K) (g k) (B 0 (point 0 q.1 q.2)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (L : EuclideanHalfSpace 3 → M) (A T : ℝ) (p θ s : ℕ → ℝ),
      IsLaneOn L A T ∧ A < p 0 ∧ p N < T ∧ (∀ k < N, p k < p (k + 1)) ∧
      (∀ k ≤ N, s k ≠ 0 ∧ |θ k| < ρ ∧ ∀ᶠ x in 𝓝 (point 0 0 (p k)),
        L x = B k (point (x.1 0) (θ k + s k * x.1 1) (x.1 2 - p k))) ∧
      ∀ v ∈ Icc A T, L (point 0 0 v) ∈ K → ∃ k ≤ N, v = p k := by
  set U : Set M := (𝓡∂ 3).boundary M \ K
  have hsqc : ∀ m ≤ N, Continuous fun q : ℝ × ℝ => B m (point 0 q.1 q.2) := fun m hm =>
    (hB m hm).contMDiff.continuous.comp (continuous_point.comp
      (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
  obtain ⟨r, hr, hrρ, hsmall⟩ := exists_radius N (P := fun m q =>
      (B m (point 0 q.1 q.2) ∈ K ↔ q.2 = 0) ∧
      (∀ k ∈ Finset.range (N + 1), k ≠ m → B m (point 0 q.1 0) ≠ B k (point 0 0 0)) ∧
      (m < N → 0 < q.2 → JoinedIn U (g m) (B m (point 0 q.1 q.2))) ∧
      (∀ k < N, k + 1 = m → q.2 < 0 → JoinedIn U (g k) (B m (point 0 q.1 q.2))) ∧
      (m = 0 → ∀ k ∈ Finset.range N, q.2 < 0 → ¬JoinedIn U (g k) (B m (point 0 q.1 q.2))))
    (fun m hm => by
      refine (hQ m hm).and (Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_ ?_)))
      · refine (Finset.eventually_all _).2 fun k hk => ?_
        by_cases hkm : k = m
        · exact Eventually.of_forall fun _ h => absurd hkm h
        · have hne := hdist m hm k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) (Ne.symm hkm)
          refine (((hsqc m hm).comp (continuous_fst.prodMk
            (continuous_const (y := (0 : ℝ))))).continuousAt.eventually
              (p := fun z => z ≠ B k (point 0 0 0)) (isOpen_ne.mem_nhds ?_)).mono fun q hq _ => hq
          exact hne
      · by_cases hmN : m < N
        · exact (hup m hmN).mono fun q hq _ => hq
        · exact Eventually.of_forall fun _ h => absurd h hmN
      · cases m with
        | zero => exact Eventually.of_forall fun _ k _ h => absurd h (Nat.succ_ne_zero k)
        | succ m =>
          refine (hdown m (by omega)).mono fun q hq k _ hk => ?_
          obtain rfl : k = m := by omega
          exact hq
      · by_cases hm0 : m = 0
        · subst hm0
          exact ((Finset.eventually_all _).2 fun k hk =>
            hstart k (Finset.mem_range.1 hk)).mono fun q hq _ => hq
        · exact Eventually.of_forall fun _ h => absurd h hm0) hρ
  suffices h : ∀ m ≤ N, ∃ (L : EuclideanHalfSpace 3 → M) (A e : ℝ) (p θ s : ℕ → ℝ),
      IsLaneOn L A (p m + e) ∧ 0 < e ∧ A < p 0 ∧ (∀ k < m, p k < p (k + 1)) ∧
      (∀ k ≤ m, s k ≠ 0 ∧ |θ k| < r ∧ p k ∈ Icc A (p m) ∧ ∀ᶠ x in 𝓝 (point 0 0 (p k)),
        L x = B k (point (x.1 0) (θ k + s k * x.1 1) (x.1 2 - p k))) ∧
      ∀ v ∈ Icc A (p m + e), (L (point 0 0 v) ∈ K ∧ ∃ k ≤ m, v = p k) ∨
        (v < p 0 ∧ L (point 0 0 v) ∉ K ∧ ∀ k < N, ¬JoinedIn U (g k) (L (point 0 0 v))) ∨
        (∃ k < m, v < p (k + 1) ∧ JoinedIn U (g k) (L (point 0 0 v))) ∨
        (p m < v ∧ L (point 0 0 v) ∉ K ∧ (m < N → JoinedIn U (g m) (L (point 0 0 v)))) by
    obtain ⟨L, A, e, p, θ, s, hL, he, hA, hp, hnode, hreg⟩ := h N le_rfl
    refine ⟨L, A, p N + e, p, θ, s, hL, hA, by linarith, hp, fun k hk =>
      ⟨(hnode k hk).1, (hnode k hk).2.1.trans_le hrρ, (hnode k hk).2.2.2⟩, fun v hv hvK => ?_⟩
    rcases hreg v hv with ⟨-, h⟩ | ⟨-, h, -⟩ | ⟨k, -, -, h⟩ | ⟨-, h, -⟩
    · exact h
    · exact absurd hvK h
    · exact absurd hvK h.mem.2.2
    · exact absurd hvK h
  intro m
  induction m with
  | zero =>
    intro _
    have hz : ∀ v : ℝ, B 0 (point 0 0 v) = B 0 (point 0 ((0 : ℝ), v).1 ((0 : ℝ), v).2) :=
      fun v => rfl
    refine ⟨B 0, -r, r, fun _ => 0, fun _ => 0, fun _ => 1, ?_, hr, by simpa using hr,
      fun k hk => absurd hk (Nat.not_lt_zero k), fun k hk => ?_, fun v hv => ?_⟩
    · exact IsLaneOn.of_embedding (hB 0 (Nat.zero_le _)).isOpenEmbedding.injective
        (hB 0 (Nat.zero_le _)).contMDiff (hB 0 (Nat.zero_le _)).bijective
        (hB 0 (Nat.zero_le _)).boundary _ _
    · obtain rfl : k = 0 := by omega
      refine ⟨one_ne_zero, by simpa using hr, ⟨by simpa using hr.le, le_rfl⟩,
        Eventually.of_forall fun x => ?_⟩
      simp [point_coords]
    · obtain ⟨hiff, -, hu, -, hd⟩ := hsmall 0 (Nat.zero_le _) (0, v) (by simpa using hr.le)
        (abs_le.2 ⟨hv.1, by simpa using hv.2⟩)
      rcases lt_trichotomy v 0 with h | h | h
      · exact Or.inr (Or.inl ⟨h, fun hc => h.ne (hiff.1 hc), fun k hk =>
          hd rfl k (Finset.mem_range.2 hk) h⟩)
      · exact Or.inl ⟨hiff.2 h, 0, le_rfl, h⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h, fun hc => h.ne' (hiff.1 hc), fun hN => hu hN h⟩))
  | succ m ih =>
    intro hmN
    obtain ⟨L, A, e, p, θ, s, hL, he, hA, hp, hnode, hreg⟩ := ih (by omega)
    have hpm : p m ∈ Icc A (p m + e) := ⟨(hnode m le_rfl).2.2.1.1, by linarith⟩
    have hself : ∀ k ≤ m, L (point 0 0 (p k)) = B k (point 0 (θ k) 0) := fun k hk => by
      have := (hnode k hk).2.2.2.self_of_nhds
      simpa using this
    have hG : ∀ v, v ∈ Ioc (p m) (p m + e) →
        JoinedIn U (g m) (L (point 0 0 v)) := fun v hv => by
      rcases hreg v ⟨hpm.1.trans hv.1.le, hv.2⟩ with ⟨-, k, hk, rfl⟩ | ⟨h, -, -⟩ |
          ⟨k, hk, h, -⟩ | ⟨-, -, h⟩
      · linarith [(hnode k hk).2.2.1.2, hv.1]
      · linarith [(hnode 0 (Nat.zero_le _)).2.2.1.2, hv.1]
      · linarith [(hnode (k + 1) hk).2.2.1.2, hv.1]
      · exact h (by omega)
    have hold : ∀ v ∈ Icc A (p m), ¬JoinedIn U (g m) (L (point 0 0 v)) := fun v hv h => by
      rcases hreg v ⟨hv.1, hv.2.trans (by linarith)⟩ with ⟨hvK, -⟩ | ⟨-, -, h'⟩ |
          ⟨k, hk, -, h'⟩ | ⟨h', -, -⟩
      · exact h.mem.2.2 hvK
      · exact h' m (by omega) h
      · exact hsep k m hk (by omega) (h'.trans h.symm)
      · linarith [hv.2]
    obtain ⟨L', p₁, η, θ₁, s₁, hp₁, hη, hηr, hθ₁, hs₁, hL', hkeep, hform, htail, honly⟩ :=
      exists_extend (B := B (m + 1)) (K := K) hL (hB _ hmN) hpm.1 he hr hK
        (hQ _ hmN) (fun v hv hvK => by
          rcases hreg v hv with ⟨-, k, hk, rfl⟩ | ⟨-, h, -⟩ | ⟨k, -, -, h⟩ | ⟨-, h, -⟩
          · exact (hnode k hk).2.2.1.2
          · exact absurd hvK h
          · exact absurd hvK h.mem.2.2
          · exact absurd hvK h)
        (fun v hv hvB => by
          have hBK : B (m + 1) (point 0 0 0) ∈ K :=
            (hsmall (m + 1) hmN (0, 0) (by simpa using hr.le) (by simpa using hr.le)).1.2 rfl
          rcases hreg v hv with ⟨-, k, hk, rfl⟩ | ⟨-, h, -⟩ | ⟨k, -, -, h⟩ | ⟨-, h, -⟩
          · refine (hsmall k (by omega) (θ k, 0) (hnode k hk).2.1.le (by simpa using hr.le)).2.1
              (m + 1) (Finset.mem_range.2 (by omega)) (by omega) ?_
            rw [← hself k hk]
            exact hvB
          · exact h (hvB ▸ hBK)
          · exact h.mem.2.2 (hvB ▸ hBK)
          · exact h (hvB ▸ hBK))
        (by
          filter_upwards [Ioc_mem_nhdsGT (show p m < p m + e by linarith)] with v hv
          filter_upwards [Ioo_mem_nhdsLT (show -r < (0 : ℝ) by linarith)] with b hb
          have h2 := (hsmall (m + 1) hmN (0, b) (by simpa using hr.le)
            (abs_le.2 ⟨hb.1.le, by linarith [hb.2]⟩)).2.2.2.1 m (by omega) rfl hb.2
          refine ((isPathConnected_pathComponentIn (hG v hv).mem.1).joinedIn _ (hG v hv) _ h2).mono
            fun y hy => ⟨(JoinedIn.mem hy).2.1, ?_⟩
          rintro (hc | ⟨w, hw, rfl⟩)
          · exact (JoinedIn.mem hy).2.2 hc
          · exact hold w hw hy)
    have hlow : ∀ v ∈ Ioo (p m) p₁, JoinedIn U (g m) (L' (point 0 0 v)) := by
      -- the new piece is one path, which ends below the next wall
      obtain ⟨w, hw, hwv⟩ : ∃ w, L' (point 0 0 w) = B (m + 1) (point 0 θ₁ (w - p₁)) ∧
          w ∈ Ioo (max (p m) (p₁ - r)) p₁ :=
        ((((continuous_axisPoint.continuousAt (x := p₁)).eventually hform).filter_mono
          (nhdsWithin_le_nhds (s := Iio p₁))).and
            (Ioo_mem_nhdsLT (max_lt hp₁ (by linarith)))).exists.imp fun w h =>
          ⟨by simpa using h.1, h.2⟩
      rw [mem_Ioo, max_lt_iff] at hwv
      have hwj : JoinedIn U (g m) (L' (point 0 0 w)) := by
        rw [hw]
        exact (hsmall (m + 1) hmN (θ₁, w - p₁) (hθ₁.le.trans hηr)
          (abs_le.2 ⟨by linarith, by linarith⟩)).2.2.2.1 m (by omega) rfl (by linarith)
      intro v hv
      have hsub : Ioo (p m) p₁ ⊆ Icc A (p₁ + η) := fun u hu =>
        ⟨hpm.1.trans hu.1.le, by linarith [hu.2]⟩
      refine hwj.trans ((((convex_Ioo _ _).isPathConnected ⟨w, hwv.1.1, hwv.2⟩).image'
        (hL'.continuousOn_axis.mono hsub)).joinedIn _ (mem_image_of_mem _ ⟨hwv.1.1, hwv.2⟩) _
        (mem_image_of_mem _ hv) |>.mono ?_)
      rintro _ ⟨u, hu, rfl⟩
      exact ⟨hL'.axis_mem_boundary (hsub hu), fun hc => hu.2.ne
        (honly u ⟨hu.1, by linarith [hu.2]⟩ hc)⟩
    have hhigh : ∀ v ∈ Ioc p₁ (p₁ + η), L' (point 0 0 v) ∉ K ∧
        (m + 1 < N → JoinedIn U (g (m + 1)) (L' (point 0 0 v))) := fun v hv => by
      rw [htail v hv.1.le hv.2]
      have hs' := hsmall (m + 1) hmN (θ₁, v - p₁) (hθ₁.le.trans hηr)
        (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      exact ⟨fun hc => (sub_pos.2 hv.1).ne' (hs'.1.1 hc), fun h => hs'.2.2.1 h (sub_pos.2 hv.1)⟩
    refine ⟨L', A, η, update p (m + 1) p₁, update θ (m + 1) θ₁, update s (m + 1) s₁, ?_, hη, ?_,
      fun k hk => ?_, fun k hk => ?_, fun v hv => ?_⟩
    · rwa [update_self]
    · rwa [update_of_ne (Nat.succ_ne_zero m).symm]
    · rw [update_of_ne (by omega : k ≠ m + 1)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | rfl
      · rw [update_of_ne (by omega : k + 1 ≠ m + 1)]
        exact hp k h
      · rwa [update_self]
    · rw [update_self]
      rcases Nat.lt_or_eq_of_le hk with h | rfl
      · have hne : k ≠ m + 1 := by omega
        rw [update_of_ne hne, update_of_ne hne, update_of_ne hne]
        obtain ⟨h1, h2, h3, h4⟩ := hnode k (by omega)
        exact ⟨h1, h2, ⟨h3.1, h3.2.trans hp₁.le⟩,
          ((hkeep (p k) h3).and h4).mono fun x hx => hx.1.trans hx.2⟩
      · simp only [update_self]
        exact ⟨hs₁, hθ₁.trans_le hηr, ⟨hpm.1.trans hp₁.le, le_rfl⟩, hform⟩
    rw [update_self] at hv ⊢
    have hupd : ∀ k ≤ m, update p (m + 1) p₁ k = p k := fun k hk => update_of_ne (by omega) _ _
    rcases le_or_gt v (p m) with h | h
    · rw [(hkeep v ⟨hv.1, h⟩).self_of_nhds]
      rcases hreg v ⟨hv.1, by linarith⟩ with ⟨h1, k, hk, rfl⟩ | ⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩ |
          ⟨h1, -, -⟩
      · exact Or.inl ⟨h1, k, by omega, (hupd k hk).symm⟩
      · exact Or.inr (Or.inl ⟨by rwa [hupd 0 (Nat.zero_le m)], h2⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨k, by omega, by rwa [hupd _ hk], h2⟩))
      · linarith
    rcases lt_trichotomy v p₁ with h' | rfl | h'
    · exact Or.inr (Or.inr (Or.inl ⟨m, by omega, by rwa [update_self], hlow v ⟨h, h'⟩⟩))
    · refine Or.inl ⟨?_, m + 1, le_rfl, (update_self (f := p) ..).symm⟩
      rw [htail _ le_rfl (by linarith), sub_self]
      exact (hsmall (m + 1) hmN (θ₁, 0) (hθ₁.le.trans hηr) (by simpa using hr.le)).1.2 rfl
    · exact Or.inr (Or.inr (Or.inr ⟨h', hhigh v ⟨h', hv.2⟩⟩))

end Sutured.GoodSurface

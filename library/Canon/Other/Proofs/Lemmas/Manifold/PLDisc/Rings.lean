import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Fan
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.Split
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fine discs on inscribed polygons of the round circle

Splitting the spokes of the fan ring by ring gives discs that span an inscribed polygon, cover
its hull, and consist of small triangles with a corner at which the angle is far from flat.

## Main results

* `Canon.PLDisc.IsPartition.exists_fine`
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Canon.PLDisc

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The round circle, parametrised by turns. -/
private abbrev circ : ℝ → E := Link.unitCircleAt 0

variable {N : ℕ} {τ : ℕ → ℝ} {M : ℕ} {L : ℕ → ℕ} {T : Finset (Finset E)}

/-- The point at a given ring on a given spoke. -/
def ringNode (M : ℕ) (τ : ℕ → ℝ) (r k : ℕ) : E := ((r : ℝ) / M) • circ (τ k)

/-- A triangle with a radial side on spoke `k`, the third corner on spoke `l` at one of the two
levels, the spokes being neighbours. -/
def IsRingTriangle (N M : ℕ) (τ : ℕ → ℝ) (t : Finset E) : Prop :=
  ∃ k l r r', (l = k + 1 ∧ l ≤ N ∨ k = l + 1 ∧ k ≤ N) ∧ r + 1 ≤ M ∧ 1 ≤ r' ∧
    (r' = r ∨ r' = r + 1) ∧ t = {ringNode M τ r k, ringNode M τ (r + 1) k, ringNode M τ r' l}

/-- A triangle from the centre to neighbouring spokes at the levels given by `L`. -/
def IsInnerTriangle (N M : ℕ) (τ : ℕ → ℝ) (L : ℕ → ℕ) (t : Finset E) : Prop :=
  ∃ k < N, t = {0, ringNode M τ (L k) k, ringNode M τ (L (k + 1)) (k + 1)}

/-- The state of the construction: rings outside the levels `L` are done. -/
structure IsRingState (N M : ℕ) (τ : ℕ → ℝ) (L : ℕ → ℕ) (T : Finset (Finset E)) : Prop where
  disc : IsSpanningDisc T id N fun k => circ (τ k)
  tri : ∀ t ∈ T, IsInnerTriangle N M τ L t ∨
    IsRingTriangle N M τ t ∧ (0 : E) ∉ t
  spoke : ∀ k < N, ({0, ringNode M τ (L k) k} : Finset E) ∈ TriangleSurface.edges T
  inside : ∀ t ∈ T, (t : Set E) ⊆ convexHull ℝ ((fun k => circ (τ k)) '' Iio N ∪ {0})
  cover : ∀ z ∈ convexHull ℝ ((fun k => circ (τ k)) '' Iio N ∪ {0}),
    ∃ t ∈ T, z ∈ convexHull ℝ (id '' (t : Set E))

/-- The levels with the first `j` spokes one lower, read cyclically. -/
def ringLevel (N r j k : ℕ) : ℕ := if k % N < j then r else r + 1

/-- The level of a lowered spoke. -/
theorem ringLevel_succ (r j k : ℕ) :
    ringLevel N r (j + 1) k = if k % N = j then r else ringLevel N r j k := by
  simp only [ringLevel]
  split_ifs <;> omega

variable (h : IsPartition N τ)
include h

/-- The closing vertex is the first. -/
theorem IsPartition.ringNode_mod {k : ℕ} (hk : k ≤ N) (r : ℕ) :
    ringNode M τ r k = ringNode M τ r (k % N) := by
  rcases hk.lt_or_eq with hk | rfl
  · rw [Nat.mod_eq_of_lt hk]
  · rw [Nat.mod_self, ringNode, ringNode]
    exact congrArg _ h.isEmbedded_polygon.closed

/-- Nodes off the centre are known by level and spoke. -/
theorem IsPartition.eq_of_ringNode_eq (hM : 0 < M) {r r' k l : ℕ} (hr : 0 < r) (hk : k ≤ N)
    (hl : l ≤ N) (e : ringNode M τ r k = ringNode M τ r' l) : r = r' ∧ k % N = l % N := by
  have hN := h.eight_le
  have hn := congrArg (‖·‖) e
  simp only [ringNode, norm_smul, norm_unitCircleAt, mul_one, Real.norm_eq_abs, abs_div,
    Nat.abs_cast] at hn
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  rw [div_left_inj' hMR.ne', Nat.cast_inj] at hn
  subst hn
  refine ⟨rfl, ?_⟩
  rw [h.ringNode_mod hk, h.ringNode_mod hl] at e
  exact h.eq_of_circ_eq (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (smul_right_injective E (div_ne_zero (Nat.cast_ne_zero.2 hr.ne') hMR.ne') e)

omit h in
/-- A node off the centre is not the centre. -/
theorem ringNode_ne_zero (hM : 0 < M) {r : ℕ} (hr : 0 < r) (k : ℕ) : ringNode M τ r k ≠ 0 :=
  smul_ne_zero (div_ne_zero (Nat.cast_ne_zero.2 hr.ne') (Nat.cast_ne_zero.2 hM.ne'))
    (unitCircleAt_ne_zero _)

/-- The fan is the first state. -/
theorem IsPartition.isRingState_fan (hM : 0 < M) :
    IsRingState N M τ (fun _ => M) (fan N τ) := by
  have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hnode : ∀ k, ringNode M τ M k = circ (τ k) := fun k => by simp [ringNode, hMR]
  have hmem : ∀ k ≤ N, circ (τ k) ∈ (fun k => circ (τ k)) '' Iio N ∪ {0} := fun k hk => by
    have hN := h.eight_le
    rcases hk.lt_or_eq with hk | rfl
    · exact .inl ⟨k, hk, rfl⟩
    · exact .inl ⟨0, mem_Iio.2 (by omega), h.isEmbedded_polygon.closed.symm⟩
  refine ⟨h.isSpanningDisc_fan, fun t ht => ?_, fun k hk => ?_, fun t ht v hv => ?_,
    fun z hz => h.exists_mem_fan hz⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    exact .inl ⟨k, Finset.mem_range.1 hk, by rw [hnode, hnode]; rfl⟩
  · rw [hnode]
    exact TriangleSurface.mem_edges.2 ⟨Finset.card_pair (unitCircleAt_ne_zero _).symm, wedge τ k,
      Finset.mem_image_of_mem _ (Finset.mem_range.2 hk), by simp [wedge, Finset.insert_subset_iff]⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 ht
    rw [Finset.mem_range] at hk
    simp only [wedge, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact subset_convexHull ℝ _ (.inr rfl)
    · exact subset_convexHull ℝ _ (hmem k hk.le)
    · exact subset_convexHull ℝ _ (hmem (k + 1) hk)

/-- One spoke is lowered by splitting it. -/
theorem IsRingState.lower {r j : ℕ} (hr : 0 < r) (hrM : r + 1 ≤ M) (hj : j < N)
    (hT : IsRingState N M τ (ringLevel N r j) T) :
    ∃ T', IsRingState N M τ (ringLevel N r (j + 1)) T' := by
  classical
  have hN := h.eight_le
  have hM : 0 < M := by omega
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  set L := ringLevel N r j with hL
  have hLj : L j = r + 1 := by simp [hL, ringLevel, Nat.mod_eq_of_lt hj]
  have hLr : ∀ k, L k = r ∨ L k = r + 1 := fun k => by simp only [hL, ringLevel]; split_ifs <;> simp
  have hLper : ∀ k, k % N = j → L k = r + 1 := fun k hk => by simp [hL, ringLevel, hk]
  set b := ringNode M τ (r + 1) j with hb
  have he : ({0, b} : Finset E) ∈ TriangleSurface.edges T := by
    rw [hb, ← hLj]; exact hT.spoke j hj
  set θ : ℝ := r / (r + 1)
  have hθ : θ ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one (by positivity)).2 (lt_add_one _)⟩
  set w := (1 - θ) • (0 : E) + θ • b with hw
  have hwn : w = ringNode M τ r j := by
    rw [hw, smul_zero, zero_add, hb, ringNode, ringNode, smul_smul]
    congr 1
    simp only [θ]
    push_cast
    field_simp
  have h0b : (0 : E) ≠ b := (ringNode_ne_zero hM r.succ_pos j).symm
  have hs : TriangleSurface.IsSplittable T 0 b w :=
    ⟨hT.disc.card_eq, h0b, he, fun hwv => hT.disc.edgePoint_ne he hθ hwv rfl⟩
  have hnb : ({0, b} : Finset E) ∉ TriangleSurface.boundary T := fun hbd => by
    obtain ⟨i, -, hi⟩ := hT.disc.boundary_image.le ⟨_, Finset.mem_coe.2 hbd, rfl⟩
    simp only at hi
    have h0 : (0 : E) ∈ ({circ (τ i), circ (τ (i + 1))} : Set E) := hi ▸ by simp
    rcases h0 with h0 | h0 <;> exact unitCircleAt_ne_zero _ h0.symm
  have hb' : ∀ k ≤ N, k % N = j → ringNode M τ (L k) k = b := fun k hk e => by
    rw [hLper k e, hb, h.ringNode_mod hk, e]
  have hfind : ∀ k ≤ N, b = ringNode M τ (L k) k → k % N = j := fun k hk e => by
    rw [(h.eq_of_ringNode_eq hM r.succ_pos hj.le hk e).2.symm, Nat.mod_eq_of_lt hj]
  set L' := ringLevel N r (j + 1) with hL'
  have hsame : ∀ k, k % N ≠ j → L' k = L k := fun k hk => by rw [hL', ringLevel_succ, if_neg hk]
  have hlow : ∀ k, k % N = j → L' k = r := fun k hk => by rw [hL', ringLevel_succ, if_pos hk]
  have hlt : ∀ k < N, ¬(k % N = j ∧ (k + 1) % N = j) := fun k hk ⟨h1, h2⟩ => by
    rw [Nat.mod_eq_of_lt hk] at h1
    rcases Nat.lt_or_ge (k + 1) N with h' | h'
    · rw [Nat.mod_eq_of_lt h'] at h2; omega
    · rw [show k + 1 = N by omega, Nat.mod_self] at h2; omega
  refine ⟨TriangleSurface.splitEdge T 0 b w, ⟨?_, fun s hs' => ?_, fun k hk => ?_,
    fun s hs' => ?_, fun z hz => ?_⟩⟩
  · -- the same polygon is spanned
    have hchi := (TriangleSurface.isAcyclic_iff_eulerChar_eq_one hT.disc.card_eq
      hT.disc.degree_le hT.disc.connected ?_).1 hT.disc.acyclic
    · refine ⟨hT.disc.toIsEmbedded.splitEdge hs hθ rfl, hs.degree_le hT.disc.degree_le,
        hs.isConnected hT.disc.connected,
        (TriangleSurface.isAcyclic_iff_eulerChar_eq_one hs.card_eq_three
          (hs.degree_le hT.disc.degree_le) (hs.isConnected hT.disc.connected) ?_).2
            (by rw [hs.eulerChar_splitEdge]; exact hchi),
        by rw [hs.boundary_splitEdge, if_neg hnb]; exact hT.disc.boundary_image⟩
      rw [hs.boundary_splitEdge, if_neg hnb]
      obtain ⟨e, he', -⟩ := hT.disc.boundary_image.ge ⟨0, mem_Iio.2 (show 0 < N by omega), rfl⟩
      exact ⟨e, Finset.mem_coe.1 he'⟩
    · obtain ⟨e, he', -⟩ := hT.disc.boundary_image.ge ⟨0, mem_Iio.2 (show 0 < N by omega), rfl⟩
      exact ⟨e, Finset.mem_coe.1 he'⟩
  · obtain ⟨t, ht, ⟨hn, rfl⟩ | ⟨h0t, hbt, hst⟩⟩ := TriangleSurface.mem_splitEdge.1 hs'
    · rcases hT.tri s ht with ⟨k, hk, rfl⟩ | hg
      · refine .inl ⟨k, hk, ?_⟩
        have h1 : k % N ≠ j := fun e => hn ⟨by simp, by simp [← hb' k hk.le e]⟩
        have h2 : (k + 1) % N ≠ j := fun e => hn ⟨by simp, by simp [← hb' (k + 1) hk e]⟩
        rw [hsame k h1, hsame (k + 1) h2]
      · exact .inr hg
    · rcases hT.tri t ht with ⟨k, hk, rfl⟩ | ⟨-, h0⟩
      swap
      · exact absurd h0t h0
      set P := ringNode M τ (L k) k
      set Q := ringNode M τ (L (k + 1)) (k + 1)
      have hP : (0 : E) ≠ P :=
        (ringNode_ne_zero hM (by rcases hLr k with e | e <;> omega) k).symm
      have hQ : (0 : E) ≠ Q :=
        (ringNode_ne_zero hM (by rcases hLr (k + 1) with e | e <;> omega) (k + 1)).symm
      have he0 : ({0, P, Q} : Finset E).erase 0 = {P, Q} := Finset.erase_insert (by simp [hP, hQ])
      have h3 := hT.disc.card_eq _ ht
      have hPQ : P ≠ Q := fun e => by
        rw [e] at h3
        simp [hQ] at h3
      have hbcase : (k % N = j ∧ P = b ∧ ({0, P, Q} : Finset E).erase b = {0, Q}) ∨
          ((k + 1) % N = j ∧ Q = b ∧ ({0, P, Q} : Finset E).erase b = {0, P}) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, h0b.symm, false_or] at hbt
        rcases hbt with e | e
        · refine .inl ⟨hfind k hk.le e, e.symm, ?_⟩
          rw [← e, Finset.erase_insert_of_ne h0b, Finset.erase_insert (by simp [e, hPQ])]
        · refine .inr ⟨hfind (k + 1) hk e, e.symm, ?_⟩
          rw [e]
          ext v
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun ⟨hne, hv⟩ => hv.imp_right fun hv => hv.resolve_right hne,
            fun hv => ⟨fun e => hv.elim (fun hv => hQ (hv.symm.trans e))
              (fun hv => hPQ (hv.symm.trans e)), hv.imp_right .inl⟩⟩
      rcases hbcase with ⟨hkj, hPb, heb⟩ | ⟨hkj, hQb, heb⟩
      · have h2 : (k + 1) % N ≠ j := fun e => hlt k hk ⟨hkj, e⟩
        have hwk : w = ringNode M τ r k := by rw [hwn, h.ringNode_mod hk.le, hkj]
        rcases hst with rfl | rfl
        · refine .inr ⟨⟨k, k + 1, r, L (k + 1), .inl ⟨rfl, hk⟩, hrM,
            by rcases hLr (k + 1) with e | e <;> omega, hLr (k + 1), ?_⟩, ?_⟩
          · rw [he0, hwk, show ringNode M τ (r + 1) k = P by rw [← hLper k hkj]]
          · rw [he0]
            simp [hP, hQ, hs.ne_ends.1.symm]
        · exact .inl ⟨k, hk, by rw [heb, hlow k hkj, hsame (k + 1) h2, ← hwk, Finset.insert_comm]⟩
      · have h1 : k % N ≠ j := fun e => hlt k hk ⟨e, hkj⟩
        have hwk : w = ringNode M τ r (k + 1) := by rw [hwn, h.ringNode_mod hk, hkj]
        rcases hst with rfl | rfl
        · refine .inr ⟨⟨k + 1, k, r, L k, .inr ⟨rfl, hk⟩, hrM,
            by rcases hLr k with e | e <;> omega, hLr k, ?_⟩, ?_⟩
          · rw [he0, hwk, show ringNode M τ (r + 1) (k + 1) = Q by rw [← hLper (k + 1) hkj],
              Finset.pair_comm P Q]
          · rw [he0]
            simp [hP, hQ, hs.ne_ends.1.symm]
        · refine .inl ⟨k, hk, ?_⟩
          rw [heb, hlow (k + 1) hkj, hsame k h1, ← hwk]
          ext v
          simp only [Finset.mem_insert, Finset.mem_singleton]
          grind
  · rw [hs.edges_splitEdge, Finset.mem_union]
    by_cases hkj : k % N = j
    · refine .inr (Finset.mem_image.2 ⟨0, ?_, ?_⟩)
      · obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
        exact TriangleSurface.IsSplittable.mem_corners.2
          ⟨t, ht, het (by simp), het (by simp), het (by simp)⟩
      · rw [hlow k hkj, Finset.pair_comm, hwn, h.ringNode_mod (M := M) hk.le, hkj]
    · refine .inl (Finset.mem_erase.2 ⟨fun e => ?_, by rw [hsame k hkj]; exact hT.spoke k hk⟩)
      have hbm : b ∈ ({0, ringNode M τ (L' k) k} : Finset E) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton, h0b.symm, false_or] at hbm
      rw [hsame k hkj] at hbm
      exact hkj (hfind k hk.le hbm)
  · obtain ⟨t, ht, hst⟩ := TriangleSurface.mem_splitEdge.1 hs'
    obtain ⟨-, t₀, ht₀, het⟩ := TriangleSurface.mem_edges.1 he
    have hwin : w ∈ convexHull ℝ ((fun k => circ (τ k)) '' Iio N ∪ {0}) :=
      (convex_convexHull ℝ _) (hT.inside t₀ ht₀ (het (by simp)))
        (hT.inside t₀ ht₀ (het (by simp : b ∈ ({0, b} : Finset E))))
        (sub_nonneg.2 hθ.2.le) hθ.1.le (sub_add_cancel 1 θ)
    intro v hv
    rw [Finset.mem_coe] at hv
    rcases hst with ⟨-, rfl⟩ | ⟨-, -, rfl | rfl⟩
    · exact hT.inside s ht hv
    all_goals
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact hwin
      · exact hT.inside t ht (Finset.mem_of_mem_erase hv')
  · obtain ⟨t, ht, hzt⟩ := hT.cover z hz
    exact exists_mem_splitEdge hs hθ rfl ht hzt

/-- Every ring is reached. -/
theorem IsPartition.exists_isRingState (hM : 0 < M) :
    ∀ d r, r + d = M → 0 < r → ∃ T, IsRingState N M τ (fun _ => r) T := by
  intro d
  induction d with
  | zero => intro r hr _; exact ⟨fan N τ, by rw [show r = M from hr]; exact h.isRingState_fan hM⟩
  | succ d ih =>
    intro r hr hr0
    obtain ⟨T, hT⟩ := ih (r + 1) (by omega) (by omega)
    have hN := h.eight_le
    have step : ∀ j ≤ N, ∃ T', IsRingState N M τ (ringLevel N r j) T' := by
      intro j
      induction j with
      | zero =>
        exact fun _ => ⟨T, by
          rwa [show ringLevel N r 0 = fun _ => r + 1 from funext fun k => by simp [ringLevel]]⟩
      | succ j ihj =>
        intro hj
        obtain ⟨T', hT'⟩ := ihj (by omega)
        exact hT'.lower h hr0 (by omega) (by omega)
    obtain ⟨T', hT'⟩ := step N le_rfl
    refine ⟨T', ?_⟩
    rwa [show ringLevel N r N = fun _ => r from funext fun k => by
      simp [ringLevel, Nat.mod_lt k (show N > 0 by omega)]] at hT'

/-- An inscribed polygon of finely spaced vertices spans discs with small, fat triangles that
cover its hull. -/
theorem IsPartition.exists_fine {η : ℝ} (hgap : ∀ k < N, τ (k + 1) - τ k ≤ η) (hM : 0 < M) :
    ∃ T : Finset (Finset E), IsSpanningDisc T id N (fun k => circ (τ k)) ∧
      (∀ t ∈ T, (t : Set E) ⊆ convexHull ℝ ((fun k => circ (τ k)) '' Iio N ∪ {0})) ∧
      (∀ z ∈ convexHull ℝ ((fun k => circ (τ k)) '' Iio N ∪ {0}),
        ∃ t ∈ T, z ∈ convexHull ℝ (id '' (t : Set E))) ∧
      ∀ t ∈ T, ∃ x y z : E, t = {x, y, z} ∧ ‖y - x‖ ≤ 1 / M + 2 * Real.pi * η ∧
        ‖z - x‖ ≤ 1 / M + 2 * Real.pi * η ∧
        |⟪y - x, z - x⟫| ≤ ‖y - x‖ * ‖z - x‖ / 2 := by
  obtain ⟨T, hT⟩ := h.exists_isRingState hM (M - 1) 1 (by omega) one_pos
  refine ⟨T, hT.disc, hT.inside, hT.cover, fun t ht => ?_⟩
  have hring : IsRingTriangle N M τ t := by
    rcases hT.tri t ht with ⟨k, hk, rfl⟩ | ⟨hg, -⟩
    · exact ⟨k, k + 1, 0, 1, .inl ⟨rfl, hk⟩, hM, le_rfl, .inr rfl, by simp [ringNode]⟩
    · exact hg
  obtain ⟨k, l, r, r', hkl, hrM, hr1, hr', rfl⟩ := hring
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  -- the two short sides at the corner
  set n := ‖circ (τ l) - circ (τ k)‖
  have hd : |τ l - τ k| ≤ η ∧ |τ l - τ k| ≤ 1 / 8 := by
    rcases hkl with ⟨rfl, hl⟩ | ⟨rfl, hk⟩
    · rw [abs_of_pos (sub_pos.2 (h.lt k (by omega)))]
      exact ⟨hgap k (by omega), h.gap_le k (by omega)⟩
    · rw [abs_sub_comm, abs_of_pos (sub_pos.2 (h.lt l (by omega)))]
      exact ⟨hgap l (by omega), h.gap_le l (by omega)⟩
  have hn2 : n ^ 2 = 2 * (1 - Real.cos (2 * Real.pi * (τ l - τ k))) := by
    rw [norm_sub_sq_real, norm_unitCircleAt, norm_unitCircleAt, real_inner_comm,
      inner_unitCircleAt]
    ring
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * (τ l - τ k))
  have hnb : n ≤ 2 * Real.pi * η := by
    have hη : 0 ≤ η := (abs_nonneg _).trans hd.1
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have := mul_self_le_mul_self (abs_nonneg _) hd.1
    rw [abs_mul_abs_self] at this
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (2 * Real.pi))]
  have hn1 : n ≤ 1 := by
    refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
    have := mul_self_le_mul_self (abs_nonneg _) hd.2
    rw [abs_mul_abs_self] at this
    nlinarith [Real.pi_pos, Real.pi_le_four, mul_le_mul Real.pi_le_four Real.pi_le_four
      Real.pi_pos.le (by norm_num)]
  have hinner : ⟪circ (τ k), circ (τ l) - circ (τ k)⟫ = -(n ^ 2 / 2) := by
    rw [inner_sub_right, inner_unitCircleAt, inner_unitCircleAt, hn2]
    simp
  have hu : (r' : ℝ) / M ≤ 1 := (div_le_one hMR).2 (by exact_mod_cast (by omega : r' ≤ M))
  have hu0 : 0 ≤ (r' : ℝ) / M := by positivity
  have key : ∀ x y : E, x = ringNode M τ r' k → y - x = ((1 : ℝ) / M) • circ (τ k) ∨
      y - x = -(((1 : ℝ) / M) • circ (τ k)) →
      ‖y - x‖ ≤ 1 / M + 2 * Real.pi * η ∧
      ‖ringNode M τ r' l - x‖ ≤ 1 / M + 2 * Real.pi * η ∧
        |⟪y - x, ringNode M τ r' l - x⟫| ≤ ‖y - x‖ * ‖ringNode M τ r' l - x‖ / 2 := by
    rintro x y rfl hy
    have hzx : ringNode M τ r' l - ringNode M τ r' k =
        ((r' : ℝ) / M) • (circ (τ l) - circ (τ k)) := (smul_sub _ _ _).symm
    have hy1 : ‖y - ringNode M τ r' k‖ = 1 / M := by
      rcases hy with e | e <;>
        simp [e, norm_smul, norm_unitCircleAt]
    have hi : |⟪y - ringNode M τ r' k, ringNode M τ r' l - ringNode M τ r' k⟫| =
        1 / M * ((r' : ℝ) / M) * (n ^ 2 / 2) := by
      rcases hy with e | e <;>
        rw [hzx, e] <;>
        simp only [inner_neg_left, real_inner_smul_left, real_inner_smul_right, hinner, abs_neg,
          abs_mul, abs_div, Nat.abs_cast, abs_one] <;>
        rw [abs_pow, abs_norm, abs_two] <;> ring
    have hzn : ‖ringNode M τ r' l - ringNode M τ r' k‖ = (r' : ℝ) / M * n := by
      rw [hzx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
    have hη : 0 ≤ η := (abs_nonneg _).trans hd.1
    have hpos : 0 ≤ 2 * Real.pi * η := by positivity
    have hM0 : (0 : ℝ) ≤ 1 / M := by positivity
    refine ⟨by linarith, ?_, ?_⟩
    · rw [hzn]
      calc (r' : ℝ) / M * n ≤ 1 * n := mul_le_mul_of_nonneg_right hu (norm_nonneg _)
        _ ≤ _ := by linarith
    · rw [hi, hy1, hzn]
      have : n ^ 2 ≤ n := by nlinarith [norm_nonneg (circ (τ l) - circ (τ k))]
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hM0 hu0)
      nlinarith
  rcases hr' with rfl | rfl
  · exact ⟨ringNode M τ r' k, ringNode M τ (r' + 1) k, ringNode M τ r' l, rfl,
      key _ _ rfl (.inl (by simp only [ringNode]; push_cast; rw [← sub_smul]; ring_nf))⟩
  · refine ⟨ringNode M τ (r + 1) k, ringNode M τ r k, ringNode M τ (r + 1) l,
      Finset.insert_comm _ _ _,
      key _ _ rfl (.inr (by simp only [ringNode]; push_cast; rw [← sub_smul, ← neg_smul]; ring_nf))⟩

end Canon.PLDisc

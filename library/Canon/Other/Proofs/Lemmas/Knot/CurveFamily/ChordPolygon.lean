import Canon.Other.Proofs.Knot.Link.Basic
import Canon.Other.Proofs.Lemmas.Manifold.PL.ComplexMotion
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Chord polygons of moving links

The chord polygon of mesh `1 / N` of a family of closed curves joins the points at consecutive
multiples of `1 / N`. Along a continuous motion of smooth links these polygons are straight
complexes
for all large `N`, so they are carried to one another by piecewise affine homeomorphisms of space.
Isotopic links therefore have chord polygons related by such homeomorphisms.

## Main results

* `Canon.eventually_isStraightComplex_chord`: chord polygons of a moving link are embedded.
* `Canon.Link.IsIsotopic.eventually_complexCarries_chord`: those of isotopic links correspond.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Canon

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}

/-- The edges of closed polygons with vertices numbered modulo `N`. -/
def cycleEdges (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N] :
    Finset (Finset (ι × Fin N)) :=
  Finset.univ.image fun v => {v, (v.1, v.2 + 1)}

/-- The vertices of the chord polygons of mesh `1 / N`. -/
def chordVertices (γ : ι → ℝ → E) (N : ℕ) (v : ι × Fin N) : E := γ v.1 ((v.2 : ℕ) / N)

/-- The chord polygon of mesh `1 / N` of a curve, in the parameter of the curve. -/
def chordPolygon (N : ℕ) (γ : ℝ → E) (s : ℝ) : E :=
  (1 - Int.fract (N * s)) • γ (⌊N * s⌋ / N) + Int.fract (N * s) • γ ((⌊N * s⌋ + 1) / N)

/-- The chord polygon on the piece after a node. -/
theorem chordPolygon_eq {N : ℕ} (hN : N ≠ 0) (γ : ℝ → E) (k : ℤ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    chordPolygon N γ ((k + a) / N) = (1 - a) • γ (k / N) + a • γ ((k + 1) / N) := by
  rw [chordPolygon, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN)]
  rcases ha.2.lt_or_eq with h | rfl
  · rw [Int.fract_intCast_add, Int.floor_intCast_add, Int.fract_eq_self.2 ⟨ha.1, h⟩,
      Int.floor_eq_zero_iff.2 ⟨ha.1, h⟩, add_zero]
  · rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; rfl, Int.fract_intCast,
      Int.floor_intCast]
    simp

/-- The chord polygon of a curve of period one has period one. -/
theorem chordPolygon_periodic {N : ℕ} (hN : N ≠ 0) {γ : ℝ → E} (hγ : Periodic γ 1) :
    Periodic (chordPolygon N γ) 1 := fun s => by
  have e : (N : ℝ) * (s + 1) = N * s + (N : ℤ) := by push_cast; ring
  simp only [chordPolygon, e, Int.fract_add_intCast, Int.floor_add_intCast]
  have h : ∀ x : ℝ, γ ((x + N) / N) = γ (x / N) := fun x => by
    rw [add_div, div_self (Nat.cast_ne_zero.2 hN), hγ]
  push_cast
  rw [h, show (⌊(N : ℝ) * s⌋ : ℝ) + N + 1 = ⌊(N : ℝ) * s⌋ + 1 + N by ring, h]

/-- The nodes beside a parameter are near it. -/
theorem abs_node_sub_le {N : ℕ} (hN : N ≠ 0) (s : ℝ) :
    |(⌊(N : ℝ) * s⌋ : ℝ) / N - s| ≤ 1 / N ∧ |((⌊(N : ℝ) * s⌋ : ℝ) + 1) / N - s| ≤ 1 / N := by
  have hN' : (0 : ℝ) < N := by positivity
  have h1 := Int.floor_le ((N : ℝ) * s)
  have h2 := Int.lt_floor_add_one ((N : ℝ) * s)
  simp only [abs_le, div_sub' hN'.ne', ← neg_div, div_le_div_iff_of_pos_right hN']
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- Where a linear height increases along the nodes, it increases along the chord polygon. -/
theorem strictMonoOn_inner_chordPolygon {N : ℕ} (hN : N ≠ 0) {γ : ℝ → E} {v : E} {c r : ℝ}
    (h : StrictMonoOn (fun t => ⟪v, γ t⟫) (Metric.ball c r)) (hr : 1 / (N : ℝ) ≤ r / 2) :
    StrictMonoOn (fun s => ⟪v, chordPolygon N γ s⟫) (Metric.ball c (r / 2)) := by
  intro s hs s' hs' hlt
  have hN' : (0 : ℝ) < N := by positivity
  have mem : ∀ {x t : ℝ}, t ∈ Metric.ball c (r / 2) → |x - t| ≤ 1 / N → x ∈ Metric.ball c r :=
    fun {x t} ht hx => by
      rw [Metric.mem_ball, Real.dist_eq] at ht ⊢
      linarith [abs_sub_le x t c]
  set k := ⌊(N : ℝ) * s⌋
  set k' := ⌊(N : ℝ) * s'⌋
  have hk := abs_node_sub_le hN s
  have hk' := abs_node_sub_le hN s'
  have hinc : ⟪v, γ (k / N)⟫ < ⟪v, γ ((k + 1) / N)⟫ :=
    h (mem hs hk.1) (mem hs hk.2) (by gcongr; linarith)
  have hinc' : ⟪v, γ (k' / N)⟫ < ⟪v, γ ((k' + 1) / N)⟫ :=
    h (mem hs' hk'.1) (mem hs' hk'.2) (by gcongr; linarith)
  have hval : ∀ t : ℝ, ⟪v, chordPolygon N γ t⟫ = ⟪v, γ (⌊(N : ℝ) * t⌋ / N)⟫ + Int.fract (N * t) *
      (⟪v, γ ((⌊(N : ℝ) * t⌋ + 1) / N)⟫ - ⟪v, γ (⌊(N : ℝ) * t⌋ / N)⟫) := fun t => by
    rw [chordPolygon, inner_add_right, inner_smul_right, inner_smul_right]
    ring
  show ⟪v, chordPolygon N γ s⟫ < ⟪v, chordPolygon N γ s'⟫
  rw [hval, hval]
  rcases (Int.floor_mono (mul_le_mul_of_nonneg_left hlt.le hN'.le)).lt_or_eq with hkk | hkk
  · have hle : ⟪v, γ ((k + 1) / N)⟫ ≤ ⟪v, γ (k' / N)⟫ := h.monotoneOn (mem hs hk.2) (mem hs' hk'.1)
      (by gcongr; exact_mod_cast hkk)
    nlinarith [Int.fract_lt_one ((N : ℝ) * s), Int.fract_nonneg ((N : ℝ) * s')]
  · have hf : Int.fract ((N : ℝ) * s) < Int.fract (N * s') := by
      simp only [Int.fract, hkk]
      linarith [mul_lt_mul_of_pos_left hlt hN']
    simp only [k, k', hkk] at hinc hinc' ⊢
    nlinarith

variable [Fintype ι] [DecidableEq ι]

/-- The chord polygons of fine mesh of a continuous motion of disjoint injective closed curves,
each near every parameter monotone in some direction, are straight complexes. -/
theorem eventually_isStraightComplex_chord {H : ℝ → ι → ℝ → E}
    (hH : ∀ i, Continuous fun z : ℝ × ℝ => H z.1 i z.2)
    (hmono : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ i s₀, ∃ (v : E) (r : ℝ), 0 < r ∧
      ∀ u ∈ Icc (0 : ℝ) 1, dist u u₀ < r →
        StrictMonoOn (fun t => ⟪v, H u i t⟫) (Metric.ball s₀ r))
    (hper : ∀ u i, Periodic (H u i) 1)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, H u i s = H u j t → i = j ∧ ∃ k : ℤ, t = s + k) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), ∀ u ∈ Icc (0 : ℝ) 1,
      IsStraightComplex (cycleEdges ι N) (chordVertices (H u) N) := by
  suffices h : ∀ᶠ N : ℕ in atTop, ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ Icc (0 : ℝ) 1,
      ∀ t ∈ Icc (0 : ℝ) 1, chordPolygon N (H u i) s = chordPolygon N (H u j) t →
        i = j ∧ ∃ k : ℤ, t = s + k by
    filter_upwards [h, eventually_ge_atTop 2] with N hN hN2 hne0 u hu
    have hN' : (0 : ℝ) < N := by positivity
    have hpoint : ∀ (v : ι × Fin N) (a : ℝ), a ∈ Icc (0 : ℝ) 1 →
        (1 - a) • chordVertices (H u) N v + a • chordVertices (H u) N (v.1, v.2 + 1) =
            chordPolygon N (H u v.1) (((v.2 : ℕ) + a) / N) ∧
          ((v.2 : ℕ) + a) / N ∈ Icc (0 : ℝ) 1 := fun v a ha => by
      have hv := v.2.isLt
      refine ⟨?_, div_nonneg (by linarith [ha.1]) hN'.le, (div_le_one hN').2 ?_⟩
      · rw [show ((v.2 : ℕ) : ℝ) = ((v.2 : ℕ) : ℤ) by simp,
          chordPolygon_eq (NeZero.ne N) _ _ ha]
        simp only [chordVertices, Int.cast_natCast]
        congr 2
        rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (show 1 < N by omega)]
        rcases Nat.lt_or_ge ((v.2 : ℕ) + 1) N with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt]; push_cast; rfl
        · rw [show (v.2 : ℕ) + 1 = N by omega, Nat.mod_self, Nat.cast_zero, zero_div,
            show ((v.2 : ℕ) : ℝ) + 1 = N by exact_mod_cast (show (v.2 : ℕ) + 1 = N by omega),
            div_self hN'.ne']
          simpa using (hper u v.1 0).symm
      · have : ((v.2 : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast hv
        linarith [ha.2]
    have hmeet : ∀ v w : ι × Fin N, ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        (1 - a) • chordVertices (H u) N v + a • chordVertices (H u) N (v.1, v.2 + 1) =
          (1 - b) • chordVertices (H u) N w + b • chordVertices (H u) N (w.1, w.2 + 1) →
        v.1 = w.1 ∧ ((a = b ∧ v.2 = w.2) ∨ (a = 1 ∧ b = 0 ∧ v.2 + 1 = w.2) ∨
          (a = 0 ∧ b = 1 ∧ w.2 + 1 = v.2)) := fun v w a ha b hb e => by
      rw [(hpoint v a ha).1, (hpoint w b hb).1] at e
      obtain ⟨hij, k, hk⟩ := hN u hu _ _ _ (hpoint v a ha).2 _ (hpoint w b hb).2 e
      refine ⟨hij, ?_⟩
      rw [div_add' _ _ _ hN'.ne', div_left_inj' hN'.ne'] at hk
      obtain ⟨d, hd⟩ : ∃ d : ℤ, b - a = d :=
        ⟨(v.2 : ℕ) + k * N - (w.2 : ℕ), by push_cast; linarith⟩
      have hd1 : d ≤ 1 := by
        have : (d : ℝ) ≤ 1 := by linarith [ha.1, hb.2]
        exact_mod_cast this
      have hd2 : -1 ≤ d := by
        have : (-1 : ℝ) ≤ d := by linarith [ha.2, hb.1]
        exact_mod_cast this
      have hwv : ((w.2 : ℕ) : ℤ) + d = (v.2 : ℕ) + k * N := by
        have : ((w.2 : ℕ) : ℝ) + d = (v.2 : ℕ) + k * N := by linarith
        exact_mod_cast this
      have hfin : ∀ (x y : Fin N) (m : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * N → x = y :=
        fun x y m hm => Fin.ext (by
          have hx := x.isLt
          have hy := y.isLt
          rcases lt_trichotomy m 0 with h | rfl | h
          · nlinarith
          · simpa using hm
          · nlinarith)
      have hone : ((1 : Fin N) : ℕ) = 1 := by
        rw [Fin.coe_ofNat_eq_mod]; exact Nat.mod_eq_of_lt (by omega)
      have hsucc : ∀ x : Fin N, ∃ m : ℤ, (((x + 1 : Fin N) : ℕ) : ℤ) = (x : ℕ) + 1 + m * N :=
        fun x => ⟨-((((x : ℕ) + 1) / N : ℕ) : ℤ), by
          rw [Fin.val_add, hone]
          push_cast
          rw [Int.emod_def]
          ring⟩
      obtain rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = -1 := by omega
      · exact .inl ⟨by push_cast at hd; linarith, (hfin _ _ k (by simpa using hwv)).symm⟩
      · push_cast at hd
        refine .inr (.inr ⟨by linarith [ha.1, hb.2], by linarith [ha.1, hb.2], ?_⟩)
        obtain ⟨m, hm⟩ := hsucc w.2
        exact hfin _ _ (k + m) (by rw [hm]; linarith)
      · push_cast at hd
        refine .inr (.inl ⟨by linarith [ha.2, hb.1], by linarith [ha.2, hb.1], ?_⟩)
        obtain ⟨m, hm⟩ := hsucc v.2
        exact hfin _ _ (m - k) (by rw [hm]; linarith)
    have hinj' : Injective (chordVertices (H u) N) := fun v w e => by
      obtain ⟨h1, ⟨-, h2⟩ | ⟨h2, -⟩ | ⟨-, h2, -⟩⟩ :=
        hmeet v w 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one) (by simpa using e)
      · exact Prod.ext h1 h2
      all_goals exact absurd h2 zero_ne_one
    refine ⟨hinj', ?_, ?_⟩
    · intro e he
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 he
      refine affineIndependent_image_pair (hinj'.ne fun h => ?_)
      have := congrArg (fun x => ((x : ι × Fin N).2 : Fin N)) h
      rw [left_eq_add, Fin.ext_iff, Fin.coe_ofNat_eq_mod,
        Nat.mod_eq_of_lt (show 1 < N by omega)] at this
      simp at this
    · intro e he f hf hef x hx
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hf
      simp only [Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair,
        segment_eq_image] at hx
      obtain ⟨⟨a, ha, rfl⟩, b, hb, hab⟩ := hx
      obtain ⟨h1, ⟨-, h2⟩ | ⟨rfl, -, h2⟩ | ⟨rfl, -, h2⟩⟩ := hmeet v w a ha b hb hab.symm
      · exact absurd (by rw [Prod.ext h1 h2]) hef
      · exact subset_convexHull ℝ _
          ⟨(v.1, v.2 + 1), ⟨by simp, by simp [Prod.ext_iff, h1, h2]⟩, by simp⟩
      · exact subset_convexHull ℝ _
          ⟨v, ⟨by simp, by simp [Prod.ext_iff, h1, h2]⟩, by simp⟩
  -- local injectivity and separation
  let S : Set (ℝ × ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1
  suffices h : ∀ i j, ∀ᶠ N : ℕ in atTop, ∀ z ∈ S,
      chordPolygon N (H z.1 i) z.2.1 = chordPolygon N (H z.1 j) z.2.2 →
        i = j ∧ ∃ k : ℤ, z.2.2 = z.2.1 + k by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 (h i)] with N hN u hu i j s hs t ht
    exact hN i j (u, s, t) ⟨hu, hs, ht⟩
  intro i j
  refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).induction_on
    (p := fun T => ∀ᶠ N : ℕ in atTop, ∀ z ∈ T,
      chordPolygon N (H z.1 i) z.2.1 = chordPolygon N (H z.1 j) z.2.2 →
        i = j ∧ ∃ k : ℤ, z.2.2 = z.2.1 + k) (by simp) (fun s t hst ht => ht.mono
      fun N hN z hz => hN z (hst hz)) (fun s t hs ht => (hs.and ht).mono
      fun N hN z hz => hz.elim (hN.1 z) (hN.2 z)) ?_
  rintro ⟨u₀, s₀, t₀⟩ ⟨hu₀, -, -⟩
  -- the polygon is near the curve
  have hnear : ∀ l (u₀ s₀ : ℝ) (ε : ℝ), 0 < ε → ∃ T ∈ 𝓝 (u₀, s₀), ∀ᶠ N : ℕ in atTop,
      ∀ z ∈ T, ‖chordPolygon N (H z.1 l) z.2 - H u₀ l s₀‖ < ε := by
    intro l u₀ s₀ ε hε
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hH l).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (H u₀ l s₀) hε) (x := (u₀, s₀)))
    refine ⟨Metric.ball (u₀, s₀) (r / 2), Metric.ball_mem_nhds _ (half_pos hr), ?_⟩
    filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (half_pos hr),
      eventually_ge_atTop 1] with N hN hN1 z hz
    have hn := abs_node_sub_le (show N ≠ 0 by omega) z.2
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hz
    have mem : ∀ x, |x - z.2| ≤ 1 / N → H z.1 l x ∈ Metric.ball (H u₀ l s₀) ε := fun x hx =>
      hball (show (z.1, x) ∈ Metric.ball (u₀, s₀) r by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        refine ⟨hz.1.trans (half_lt_self hr), ?_⟩
        have := hz.2
        rw [Real.dist_eq] at this ⊢
        linarith [abs_sub_le x z.2 s₀])
    rw [← dist_eq_norm, ← Metric.mem_ball]
    exact (convex_ball _ _) (mem _ hn.1) (mem _ hn.2) (by linarith [Int.fract_lt_one ((N:ℝ) * z.2)])
      (Int.fract_nonneg _) (sub_add_cancel _ _)
  by_cases heq : H u₀ i s₀ = H u₀ j t₀
  swap
  · obtain ⟨T, hT, hTN⟩ := hnear i u₀ s₀ _ (half_pos (norm_pos_iff.2 (sub_ne_zero.2 heq)))
    obtain ⟨T', hT', hTN'⟩ := hnear j u₀ t₀ _ (half_pos (norm_pos_iff.2 (sub_ne_zero.2 heq)))
    refine ⟨(fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) ⁻¹' T ∩ (fun z => (z.1, z.2.2)) ⁻¹' T',
      mem_nhdsWithin_of_mem_nhds (inter_mem (ContinuousAt.preimage_mem_nhds (by fun_prop) hT)
        (ContinuousAt.preimage_mem_nhds (by fun_prop) hT')), ?_⟩
    filter_upwards [hTN, hTN'] with N h1 h2 z hz hz'
    have a := h1 _ hz.1
    have b := h2 _ hz.2
    simp only [hz'] at a
    exact absurd (norm_sub_le_norm_sub_add_norm_sub (H u₀ i s₀)
      (chordPolygon N (H z.1 j) z.2.2) (H u₀ j t₀)) (by rw [norm_sub_rev] at a; linarith)
  obtain ⟨rfl, k, rfl⟩ := hinj u₀ hu₀ i j s₀ t₀ heq
  obtain ⟨v, r, hr, hball⟩ := hmono u₀ hu₀ i s₀
  refine ⟨Metric.ball (u₀, s₀, s₀ + k) (r / 2) ∩ S, inter_mem
    (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (half_pos hr))) self_mem_nhdsWithin, ?_⟩
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (half_pos hr),
    eventually_ge_atTop 1] with N hN hN1 z hz₀ he
  obtain ⟨hz, hzS⟩ := hz₀
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hz
  have hm := hball z.1 hzS.1 (hz.1.trans (half_lt_self hr))
  have hN0 : N ≠ 0 := by omega
  have hsh : chordPolygon N (H z.1 i) (z.2.2 - k) = chordPolygon N (H z.1 i) z.2.2 := by
    simpa using (chordPolygon_periodic hN0 (hper z.1 i)).sub_int_mul_eq k (x := z.2.2)
  refine ⟨rfl, k, (eq_add_of_sub_eq
    ((strictMonoOn_inner_chordPolygon hN0 hm hN.le).injOn ?_ ?_ ?_).symm)⟩
  · exact Metric.mem_ball.2 hz.2.1
  · rw [Metric.mem_ball, Real.dist_eq, sub_sub, add_comm (k : ℝ) s₀, ← Real.dist_eq]
    exact hz.2.2
  · simp only [hsh, he]

/-- A moving link carries its fine chord polygons by a piecewise affine homeomorphism of space. -/
theorem eventually_complexCarries_chord [FiniteDimensional ℝ E] {H : ℝ → ι → ℝ → E}
    (hH : ∀ i, Continuous fun z : ℝ × ℝ => H z.1 i z.2)
    (hmono : ∀ u₀ ∈ Icc (0 : ℝ) 1, ∀ i s₀, ∃ (v : E) (r : ℝ), 0 < r ∧
      ∀ u ∈ Icc (0 : ℝ) 1, dist u u₀ < r →
        StrictMonoOn (fun t => ⟪v, H u i t⟫) (Metric.ball s₀ r))
    (hper : ∀ u i, Periodic (H u i) 1)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, H u i s = H u j t → i = j ∧ ∃ k : ℤ, t = s + k) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      ComplexCarries (cycleEdges ι N) (chordVertices (H 0) N) (chordVertices (H 1) N) := by
  filter_upwards [eventually_isStraightComplex_chord hH hmono hper hinj] with N hN hN0
  exact complexCarries_of_motion (P := fun (u : unitInterval) v => chordVertices (H u) N v)
    (continuous_pi fun v => (hH v.1).comp (continuous_subtype_val.prodMk continuous_const))
    (fun u => hN hN0 _ u.2) 0 1

end

/-- A continuous family of curves whose velocities vanish nowhere and vary continuously is near
every parameter monotone in the direction of the velocity there. -/
theorem exists_strictMonoOn_inner_of_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {H : ℝ → ℝ → E} (hdiff : ∀ u, Differentiable ℝ (H u))
    (hH : Continuous fun z : ℝ × ℝ => deriv (H z.1) z.2) {u₀ s₀ : ℝ}
    (hne : deriv (H u₀) s₀ ≠ 0) :
    ∃ (v : E) (r : ℝ), 0 < r ∧ ∀ u, dist u u₀ < r →
      StrictMonoOn (fun t => ⟪v, H u t⟫) (Metric.ball s₀ r) := by
  have hpos : ∀ᶠ z : ℝ × ℝ in 𝓝 (u₀, s₀), 0 < ⟪deriv (H u₀) s₀, deriv (H z.1) z.2⟫ :=
    (continuous_const.inner hH).continuousAt.eventually
      (lt_mem_nhds (real_inner_self_pos.2 hne))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hpos
  refine ⟨deriv (H u₀) s₀, r, hr, fun u hu => strictMonoOn_of_deriv_pos (convex_ball _ _)
    (continuous_const.inner (hdiff u).continuous).continuousOn fun t ht => ?_⟩
  rw [interior_eq_iff_isOpen.2 Metric.isOpen_ball] at ht
  have hd : HasDerivAt (fun t => ⟪deriv (H u₀) s₀, H u t⟫) ⟪deriv (H u₀) s₀, deriv (H u) t⟫ t := by
    simpa using (hasDerivAt_const t (deriv (H u₀) s₀)).inner ℝ ((hdiff u) t).hasDerivAt
  rw [hd.deriv]
  refine hball (y := (u, t)) ?_
  rw [Prod.dist_eq, max_lt_iff]
  exact ⟨hu, Metric.mem_ball.1 ht⟩

/-- The velocities of a smooth family of curves are continuous. -/
private theorem continuous_deriv_curves {F : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiff ℝ ∞ (uncurry F)) : Continuous fun z : ℝ × ℝ => deriv (F z.1) z.2 := by
  have e : (fun z : ℝ × ℝ => deriv (F z.1) z.2) = fun z => fderiv ℝ (uncurry F) z (0, 1) := by
    funext z
    have h := ((hF.differentiable (by simp)) z).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
    exact h.deriv
  rw [e]
  exact (hF.continuous_fderiv (by simp)).clm_apply continuous_const

/-- An isotopy of links is two smooth motions of regular, injective closed curves: the first
moves the curves by the isotopy, the second moves their parameters. -/
theorem Link.IsIsotopic.exists_smooth_motions {L L' : Link} (h : L.IsIsotopic L') :
    ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
      (F G : ℝ → Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)),
      (∀ K ∈ ({F, G} : Set _), (∀ i, ContDiff ℝ ∞ (uncurry fun u => K u i)) ∧
        (∀ u i, Periodic (K u i) 1) ∧ (∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (K u i) t ≠ 0) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, K u i s = K u j t → i = j ∧ ∃ k : ℤ, t = s + k) ∧
      F 0 = L.curve ∧ F 1 = G 0 ∧ G 1 = fun i => L'.curve (e i) := by
  obtain ⟨e, ψ, g, hg⟩ := h
  let F : ℝ → Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u i t => ψ.toFun u (L.curve i t)
  let G : ℝ → Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun u i t => L'.curve (e i) ((1 - u) * (g i).toFun t + u * t)
  have hFs : ∀ i, ContDiff ℝ ∞ (uncurry fun u => F u i) := fun i =>
    ψ.smooth.comp (contDiff_fst.prodMk ((L.smooth i).comp contDiff_snd))
  have hGs : ∀ i, ContDiff ℝ ∞ (uncurry fun u => G u i) := fun i =>
    (L'.smooth (e i)).comp (((contDiff_const.sub contDiff_fst).mul
      ((g i).smooth.comp contDiff_snd)).add (contDiff_fst.mul contDiff_snd))
  have hcurves : ∀ {K : ℝ → Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)},
      (∀ i, ContDiff ℝ ∞ (uncurry fun u => K u i)) → ∀ u i, Differentiable ℝ (K u i) :=
    fun hK u i => ((hK i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hphi : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, 0 < (1 - u) * deriv (g i).toFun t + u * 1 ∧
      HasDerivAt (fun t => (1 - u) * (g i).toFun t + u * t)
        ((1 - u) * deriv (g i).toFun t + u * 1) t := fun u hu i t => by
    refine ⟨?_, ((((g i).differentiable t).hasDerivAt).const_mul _).add
      ((hasDerivAt_id t).const_mul u)⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using (g i).deriv_pos t
    · nlinarith [(g i).deriv_pos t, hu.2]
  have hFne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (F u i) t ≠ 0 := fun u _ i t h0 => by
    have hid : L.curve i = fun t => ψ.invFun u (F u i t) :=
      funext fun t => (ψ.left_inv u _).symm
    have hd := (((ψ.smooth_inv.comp ((contDiff_const (c := u)).prodMk contDiff_id)).differentiable
      (by simp) (F u i t)).hasFDerivAt.comp_hasDerivAt t ((hcurves hFs u i) t).hasDerivAt).deriv
    simp only [h0, map_zero] at hd
    exact L.deriv_ne_zero i t (by rw [hid]; exact hd)
  have hFinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, F u i s = F u j t →
      i = j ∧ ∃ k : ℤ, t = s + k := fun u _ i j s t he =>
    L.eq_imp i j s t (by simpa [F, ψ.left_inv] using congrArg (ψ.invFun u) he)
  have hshift : ∀ (u : ℝ) i t (k : ℤ),
      (1 - u) * (g i).toFun (t + k) + u * (t + k) = (1 - u) * (g i).toFun t + u * t + k :=
    fun u i t k => by rw [(g i).map_add_int]; ring
  have hGper : ∀ u i, Periodic (G u i) 1 := fun u i t => by
    have := hshift u i t 1
    push_cast at this
    simp only [G, this, L'.periodic (e i) _]
  have hGne : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, deriv (G u i) t ≠ 0 := fun u hu i t => by
    obtain ⟨hpos, hd⟩ := hphi u hu i t
    have := ((((L'.smooth (e i)).differentiable (by simp)) _).hasDerivAt.scomp t hd).deriv
    exact fun h0 => smul_ne_zero hpos.ne' (L'.deriv_ne_zero _ _) (this.symm.trans h0)
  have hGinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i j s t, G u i s = G u j t →
      i = j ∧ ∃ k : ℤ, t = s + k := fun u hu i j s t he => by
    obtain ⟨hij, k, hk⟩ := L'.eq_imp _ _ _ _ he
    obtain rfl := e.injective hij
    have hm : StrictMono fun t => (1 - u) * (g i).toFun t + u * t :=
      strictMono_of_deriv_pos fun x => by rw [(hphi u hu i x).2.deriv]; exact (hphi u hu i x).1
    exact ⟨rfl, k, hm.injective (hk.trans (hshift u i s k).symm)⟩
  refine ⟨e, F, G, ?_, funext fun i => funext fun t => by simp [F, ψ.map_zero],
    funext fun i => funext fun t => by simp [F, G, hg], funext fun i => funext fun t => by simp [G]⟩
  rintro K (rfl | rfl)
  exacts [⟨hFs, fun u i t => by simp only [F, L.periodic i t], hFne, hFinj⟩,
    ⟨hGs, hGper, hGne, hGinj⟩]

/-- Fine chord polygons of isotopic links correspond, component by component, under a piecewise
affine homeomorphism of space that is the identity outside a bounded set. -/
theorem Link.IsIsotopic.eventually_complexCarries_chord {L L' : Link} (h : L.IsIsotopic L') :
    ∃ e : Fin L.numComponents ≃ Fin L'.numComponents, ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      ComplexCarries (cycleEdges (Fin L.numComponents) N) (chordVertices L.curve N)
        (chordVertices (fun i => L'.curve (e i)) N) := by
  obtain ⟨e, F, G, hK, hF0, hF1, hG1⟩ := h.exists_smooth_motions
  refine ⟨e, ?_⟩
  have hcarry : ∀ K ∈ ({F, G} : Set _), ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      ComplexCarries (cycleEdges (Fin L.numComponents) N) (chordVertices (K 0) N)
        (chordVertices (K 1) N) := fun K hmem => by
    obtain ⟨hs, hper, hne, hinj⟩ := hK K hmem
    exact Canon.eventually_complexCarries_chord (fun i => (hs i).continuous)
      (fun u₀ hu₀ i s₀ =>
        let ⟨v, r, hr, h⟩ := exists_strictMonoOn_inner_of_deriv (H := fun u => K u i)
          (fun u => ((hs i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp))
          (continuous_deriv_curves (hs i)) (hne u₀ hu₀ i s₀)
        ⟨v, r, hr, fun u _ => h u⟩) hper hinj
  filter_upwards [hcarry F (by simp), hcarry G (by simp)] with N h1 h2 hN
  have h1' := h1 hN
  rw [hF0, hF1] at h1'
  have h2' := h2 hN
  rw [hG1] at h2'
  exact h1'.trans h2'

end Canon

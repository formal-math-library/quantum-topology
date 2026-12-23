/-
Closed curves near polygons together with their velocities.
-/
import Canon.Diagram.Plane
import Canon.Lemmas.Reidemeister.CrossingBox
import Canon.Lemmas.Reidemeister.EdgeData
import Canon.Lemmas.Reidemeister.Periodic
import Canon.Lemmas.Reidemeister.PolyCurve
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Curves near polygons

Closed curves of period `m` are near polygons with `m` vertices when they are near them point by
point, their velocities are near those of the edges away from the vertices, and near the segment
between the velocities of the two edges everywhere round a vertex.  Polygons with rounded corners
are of this kind.  Double points of such curves lie near double points of the polygons, they are
unique and transversal near a crossing of two edges, and there is none near a vertex at which the
polygon does not fold back.

## Main definitions and results

* `LowDimensionalTopology.IsNearPolygon`.
* `LowDimensionalTopology.exists_double_near`, `LowDimensionalTopology.exists_triple_near`: double and triple points
  lie near those of the polygons.
* `LowDimensionalTopology.exists_injOn_window`, `LowDimensionalTopology.exists_injOn_vertices`: near vertices without
  fold the curves are embedded.
* `LowDimensionalTopology.exists_transversal_window`: near a crossing they cross once.
-/

open Set Reidemeister

noncomputable section

namespace LowDimensionalTopology

variable {κ : Type*} {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed curves `c` of period `m` are within `η` of the polygons `v`, together with their
velocities: at distance `η` from the vertices the velocity is within `η` of that of the edge, and
round a vertex within `η` of the segment between those of its two edges. -/
structure IsNearPolygon (η : ℝ) (v : κ × ZMod m → E) (c : κ → ℝ → E) : Prop where
  /-- The curves are of class `C¹`. -/
  contDiff : ∀ i, ContDiff ℝ 1 (c i)
  /-- The curves have period `m`. -/
  periodic : ∀ i, Function.Periodic (c i) (m : ℝ)
  /-- The curves are near the polygons. -/
  norm_sub_le : ∀ i x, ‖c i x - polyCurve v i x‖ ≤ η
  /-- The velocities near the edges are near the edge vectors. -/
  deriv_edge : ∀ i (K : ℤ), ∀ x ∈ Icc ((K : ℝ) + η) (K + 1 - η),
    ‖deriv (c i) x - (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m)))‖ ≤ η
  /-- The velocities round a vertex are near the segment between the two edge vectors. -/
  deriv_vertex : ∀ i (K : ℤ), ∀ x ∈ Icc ((K : ℝ) - 1 + η) (K + 1 - η),
    ∃ w ∈ segment ℝ (v (i, (K : ZMod m)) - v (i, ((K - 1 : ℤ) : ZMod m)))
      (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m))), ‖deriv (c i) x - w‖ ≤ η

/-- Nearer curves are near. -/
theorem IsNearPolygon.mono {η η' : ℝ} {v : κ × ZMod m → E} {c : κ → ℝ → E}
    (h : IsNearPolygon η v c) (hη : η ≤ η') : IsNearPolygon η' v c :=
  ⟨h.contDiff, h.periodic, fun i x => (h.norm_sub_le i x).trans hη,
    fun i K x hx => (h.deriv_edge i K x ⟨by linarith [hx.1], by linarith [hx.2]⟩).trans hη,
    fun i K x hx =>
      (h.deriv_vertex i K x ⟨by linarith [hx.1], by linarith [hx.2]⟩).imp fun _ hw =>
        ⟨hw.1, hw.2.trans hη⟩⟩

/-- A small enough `η` works for finitely many conditions at once. -/
theorem exists_pos_forall_isNearPolygon {ι : Type*} [Finite ι] (v : κ × ZMod m → E)
    {P : ι → (κ → ℝ → E) → Prop} (h : ∀ a, ∃ η > 0, ∀ c, IsNearPolygon η v c → P a c) :
    ∃ η > 0, ∀ c, IsNearPolygon η v c → ∀ a, P a c := by
  choose η hη h using h
  cases nonempty_fintype ι
  by_cases hne : Nonempty ι
  · exact ⟨Finset.univ.inf' Finset.univ_nonempty η, by simp [hη],
      fun c hc a => h a c (hc.mono (Finset.inf'_le η (Finset.mem_univ a)))⟩
  · exact ⟨1, one_pos, fun _ _ a => (hne ⟨a⟩).elim⟩

/-- **Double points of near curves lie near double points of the polygons.** -/
theorem exists_double_near [Finite κ] [NeZero m] (v : κ × ZMod m → E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ c, IsNearPolygon η v c → ∀ i j x y, c i x = c j y →
      ∃ x' y', |x - x'| < ρ ∧ |y - y'| < ρ ∧ polyCurve v i x' = polyCurve v j y' := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  suffices h : ∀ q : κ × κ, ∃ η > 0, ∀ c, IsNearPolygon η v c → ∀ x y, c q.1 x = c q.2 y →
      ∃ x' y', |x - x'| < ρ ∧ |y - y'| < ρ ∧ polyCurve v q.1 x' = polyCurve v q.2 y' by
    obtain ⟨η, hη, h⟩ := exists_pos_forall_isNearPolygon v h
    exact ⟨η, hη, fun c hc i j => h c hc (i, j)⟩
  rintro ⟨i, j⟩
  set f : ℝ × ℝ → ℝ := fun p => ‖polyCurve v i p.1 - polyCurve v j p.2‖
  set S : Set (ℝ × ℝ) := Icc 0 (m : ℝ) ×ˢ Icc 0 (m : ℝ) ∩ {p | ∀ x' y',
    polyCurve v i x' = polyCurve v j y' → ρ ≤ |p.1 - x'| ∨ ρ ≤ |p.2 - y'|}
  have hS : IsCompact S := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x' => isClosed_iInter fun y' => isClosed_iInter fun _ =>
      (isClosed_le continuous_const (continuous_fst.sub continuous_const).abs).union
        (isClosed_le continuous_const (continuous_snd.sub continuous_const).abs)
  have hpos : ∀ p ∈ S, 0 < f p := fun p hp => norm_pos_iff.2 <| sub_ne_zero.2 fun e => by
    rcases hp.2 _ _ e with h | h <;> simp at h <;> linarith
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ p ∈ S, η < f p := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn h
      (((continuous_polyCurve v i).comp continuous_fst).sub
        ((continuous_polyCurve v j).comp continuous_snd)).norm.continuousOn
    exact ⟨f p₀ / 2, half_pos (hpos p₀ hp₀),
      fun p hp => (half_lt_self (hpos p₀ hp₀)).trans_le (hmin hp)⟩
  refine ⟨η / 2, half_pos hη, fun c hc x y hxy => ?_⟩
  by_contra hcon
  push Not at hcon
  set a := toIcoDiv hm 0 x
  set b := toIcoDiv hm 0 y
  have hx := sub_toIcoDiv_zsmul_mem_Ico hm 0 x
  have hy := sub_toIcoDiv_zsmul_mem_Ico hm 0 y
  simp only [zero_add, zsmul_eq_mul] at hx hy
  have hp : (x - a * m, y - b * m) ∈ S := by
    refine ⟨⟨⟨hx.1, hx.2.le⟩, ⟨hy.1, hy.2.le⟩⟩, fun x' y' e => ?_⟩
    by_contra hlt
    push Not at hlt
    refine hcon (x' + a * m) (y' + b * m) ?_ ?_ ?_
    · rw [show x - (x' + a * m) = x - a * m - x' by ring]; exact hlt.1
    · rw [show y - (y' + b * m) = y - b * m - y' by ring]; exact hlt.2
    · rw [(periodic_polyCurve v i).int_mul a x', (periodic_polyCurve v j).int_mul b y', e]
  have e : c i (x - a * m) = c j (y - b * m) := by
    rw [(hc.periodic i).sub_int_mul_eq a, (hc.periodic j).sub_int_mul_eq b, hxy]
  have h1 := norm_sub_le_norm_sub_add_norm_sub (polyCurve v i (x - a * m)) (c i (x - a * m))
    (polyCurve v j (y - b * m))
  rw [norm_sub_rev _ (c i _)] at h1
  have h2 := hc.norm_sub_le i (x - a * m)
  have h3 := hc.norm_sub_le j (y - b * m)
  have h4 := hle _ hp
  rw [e] at h1 h2
  simp only [f] at h4
  linarith

/-- **Triple points of near curves lie near triple points of the polygons.** -/
theorem exists_triple_near [Finite κ] [NeZero m] (v : κ × ZMod m → E) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ c, IsNearPolygon η v c → ∀ i j l x y z, c i x = c j y → c j y = c l z →
      ∃ x' y' z', |x - x'| < ρ ∧ |y - y'| < ρ ∧ |z - z'| < ρ ∧
        polyCurve v i x' = polyCurve v j y' ∧ polyCurve v j y' = polyCurve v l z' := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  suffices h : ∀ q : κ × κ × κ, ∃ η > 0, ∀ c, IsNearPolygon η v c → ∀ x y z,
      c q.1 x = c q.2.1 y → c q.2.1 y = c q.2.2 z →
      ∃ x' y' z', |x - x'| < ρ ∧ |y - y'| < ρ ∧ |z - z'| < ρ ∧
        polyCurve v q.1 x' = polyCurve v q.2.1 y' ∧
          polyCurve v q.2.1 y' = polyCurve v q.2.2 z' by
    obtain ⟨η, hη, h⟩ := exists_pos_forall_isNearPolygon v h
    exact ⟨η, hη, fun c hc i j l => h c hc (i, j, l)⟩
  rintro ⟨i, j, l⟩
  set f : ℝ × ℝ × ℝ → ℝ := fun p =>
    ‖polyCurve v i p.1 - polyCurve v j p.2.1‖ + ‖polyCurve v j p.2.1 - polyCurve v l p.2.2‖
  set S : Set (ℝ × ℝ × ℝ) := Icc 0 (m : ℝ) ×ˢ (Icc 0 (m : ℝ) ×ˢ Icc 0 (m : ℝ)) ∩
    {p | ∀ x' y' z', polyCurve v i x' = polyCurve v j y' →
      polyCurve v j y' = polyCurve v l z' →
      ρ ≤ |p.1 - x'| ∨ ρ ≤ |p.2.1 - y'| ∨ ρ ≤ |p.2.2 - z'|}
  have hS : IsCompact S := by
    refine (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right ?_
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x' => isClosed_iInter fun y' => isClosed_iInter fun z' =>
      isClosed_iInter fun _ => isClosed_iInter fun _ =>
        (isClosed_le continuous_const (continuous_fst.sub continuous_const).abs).union
        ((isClosed_le continuous_const
          ((continuous_fst.comp continuous_snd).sub continuous_const).abs).union
        (isClosed_le continuous_const
          ((continuous_snd.comp continuous_snd).sub continuous_const).abs))
  have hpos : ∀ p ∈ S, 0 < f p := fun p hp => by
    by_contra h0
    have h1 := norm_nonneg (polyCurve v i p.1 - polyCurve v j p.2.1)
    have h2 := norm_nonneg (polyCurve v j p.2.1 - polyCurve v l p.2.2)
    simp only [f] at h0
    rcases hp.2 p.1 p.2.1 p.2.2 (sub_eq_zero.1 (norm_eq_zero.1 (by linarith)))
      (sub_eq_zero.1 (norm_eq_zero.1 (by linarith))) with h | h | h <;> simp at h <;> linarith
  obtain ⟨η, hη, hle⟩ : ∃ η > 0, ∀ p ∈ S, η < f p := by
    rcases S.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := hS.exists_isMinOn h (Continuous.continuousOn (f := f)
      ((((continuous_polyCurve v i).comp continuous_fst).sub
        ((continuous_polyCurve v j).comp (continuous_fst.comp continuous_snd))).norm.add
      (((continuous_polyCurve v j).comp (continuous_fst.comp continuous_snd)).sub
        ((continuous_polyCurve v l).comp (continuous_snd.comp continuous_snd))).norm))
    exact ⟨f p₀ / 2, half_pos (hpos p₀ hp₀),
      fun p hp => (half_lt_self (hpos p₀ hp₀)).trans_le (hmin hp)⟩
  refine ⟨η / 4, by positivity, fun c hc x y z hxy hyz => ?_⟩
  by_contra hcon
  push Not at hcon
  set a := toIcoDiv hm 0 x
  set b := toIcoDiv hm 0 y
  set d := toIcoDiv hm 0 z
  have hx := sub_toIcoDiv_zsmul_mem_Ico hm 0 x
  have hy := sub_toIcoDiv_zsmul_mem_Ico hm 0 y
  have hz := sub_toIcoDiv_zsmul_mem_Ico hm 0 z
  simp only [zero_add, zsmul_eq_mul] at hx hy hz
  have hp : (x - a * m, y - b * m, z - d * m) ∈ S := by
    refine ⟨⟨⟨hx.1, hx.2.le⟩, ⟨hy.1, hy.2.le⟩, ⟨hz.1, hz.2.le⟩⟩, fun x' y' z' e e' => ?_⟩
    by_contra hlt
    push Not at hlt
    refine hcon (x' + a * m) (y' + b * m) (z' + d * m) ?_ ?_ ?_ ?_ ?_
    · rw [show x - (x' + a * m) = x - a * m - x' by ring]; exact hlt.1
    · rw [show y - (y' + b * m) = y - b * m - y' by ring]; exact hlt.2.1
    · rw [show z - (z' + d * m) = z - d * m - z' by ring]; exact hlt.2.2
    · rw [(periodic_polyCurve v i).int_mul a x', (periodic_polyCurve v j).int_mul b y', e]
    · rw [(periodic_polyCurve v j).int_mul b y', (periodic_polyCurve v l).int_mul d z', e']
  have e : c i (x - a * m) = c j (y - b * m) := by
    rw [(hc.periodic i).sub_int_mul_eq a, (hc.periodic j).sub_int_mul_eq b, hxy]
  have e' : c j (y - b * m) = c l (z - d * m) := by
    rw [(hc.periodic j).sub_int_mul_eq b, (hc.periodic l).sub_int_mul_eq d, hyz]
  have h1 := norm_sub_le_norm_sub_add_norm_sub (polyCurve v i (x - a * m)) (c i (x - a * m))
    (polyCurve v j (y - b * m))
  have h5 := norm_sub_le_norm_sub_add_norm_sub (polyCurve v j (y - b * m)) (c j (y - b * m))
    (polyCurve v l (z - d * m))
  rw [norm_sub_rev _ (c i _)] at h1
  rw [norm_sub_rev _ (c j _)] at h5
  have h2 := hc.norm_sub_le i (x - a * m)
  have h3 := hc.norm_sub_le j (y - b * m)
  have h6 := hc.norm_sub_le l (z - d * m)
  have h4 := hle _ hp
  rw [e] at h1 h2
  have h7 : ‖c j (y - b * m) - polyCurve v l (z - d * m)‖ ≤ η / 4 := e' ▸ h6
  simp only [f] at h4
  linarith

/-- **Near a vertex without fold the near curves are embedded and immersed.** -/
theorem exists_injOn_window (v : κ × ZMod m → E) (i : κ) (K : ℤ)
    (h0 : (0 : E) ∉ segment ℝ (v (i, (K : ZMod m)) - v (i, ((K - 1 : ℤ) : ZMod m)))
      (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m)))) :
    ∃ η > 0, ∀ c, IsNearPolygon η v c →
      InjOn (c i) (Icc ((K : ℝ) - 3 / 4) (K + 3 / 4)) ∧
      ∀ x ∈ Icc ((K : ℝ) - 3 / 4) (K + 3 / 4), deriv (c i) x ≠ 0 := by
  obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed (convex_segment _ _)
    (by rw [segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).isClosed) h0
  rw [map_zero] at hfu
  have hC : 0 < ‖f‖ + 1 := by positivity
  refine ⟨min (1 / 4) (u / (‖f‖ + 1)), lt_min (by norm_num) (div_pos hfu hC), fun c hc => ?_⟩
  have h4 := min_le_left (1 / 4 : ℝ) (u / (‖f‖ + 1))
  have hdiff : Differentiable ℝ (c i) := (hc.contDiff i).differentiable one_ne_zero
  have hpos : ∀ x ∈ Icc ((K : ℝ) - 3 / 4) (K + 3 / 4), 0 < f (deriv (c i) x) := by
    intro x hx
    obtain ⟨w, hw, hxw⟩ := hc.deriv_vertex i K x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h1 : |f (deriv (c i) x - w)| ≤ u := by
      refine (f.le_opNorm _).trans ?_
      calc ‖f‖ * ‖deriv (c i) x - w‖ ≤ (‖f‖ + 1) * (u / (‖f‖ + 1)) :=
            mul_le_mul (by linarith) (hxw.trans (min_le_right _ _)) (norm_nonneg _) hC.le
        _ = u := by field_simp
    rw [map_sub] at h1
    linarith [hu w hw, (abs_le.1 h1).1]
  refine ⟨fun x hx y hy e => ?_, fun x hx h => ?_⟩
  · have hmono : StrictMonoOn (fun x => f (c i x)) (Icc ((K : ℝ) - 3 / 4) (K + 3 / 4)) :=
      strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (f.continuous.comp hdiff.continuous).continuousOn fun x hx => by
          have h : HasDerivAt (fun x => f (c i x)) (f (deriv (c i) x)) x :=
            f.hasFDerivAt.comp_hasDerivAt x (hdiff x).hasDerivAt
          rw [h.deriv]
          exact hpos x (interior_subset hx)
    exact hmono.injOn hx hy (congrArg f e)
  · exact (hpos x hx).ne' (by rw [h, map_zero])

/-- An integer differs from the value of its class by a multiple of the period. -/
theorem exists_intCast_eq_val_add (m : ℕ) [NeZero m] (K : ℤ) :
    ∃ l : ℤ, (K : ℝ) = ((K : ZMod m).val : ℝ) + l * m := by
  obtain ⟨l, hl⟩ : ((m : ℕ) : ℤ) ∣ K - ((K : ZMod m).val : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ m).1 (by simp)
  refine ⟨l, ?_⟩
  have : (K : ℝ) - (((K : ZMod m).val : ℤ) : ℝ) = (m : ℝ) * l := by exact_mod_cast hl
  push_cast at this
  linarith

/-- **Away from the folds the near curves are embedded and immersed round every vertex.** -/
theorem exists_injOn_vertices [Finite κ] [NeZero m] (v : κ × ZMod m → E) (F : κ × ZMod m → Prop)
    (h0 : ∀ i (K : ℤ), ¬ F (i, (K : ZMod m)) →
      (0 : E) ∉ segment ℝ (v (i, (K : ZMod m)) - v (i, ((K - 1 : ℤ) : ZMod m)))
        (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m)))) :
    ∃ η > 0, ∀ c, IsNearPolygon η v c → ∀ i (K : ℤ), ¬ F (i, (K : ZMod m)) →
      InjOn (c i) (Icc ((K : ℝ) - 3 / 4) (K + 3 / 4)) ∧
      ∀ x ∈ Icc ((K : ℝ) - 3 / 4) (K + 3 / 4), deriv (c i) x ≠ 0 := by
  suffices h : ∀ a : κ × ZMod m, ∃ η > 0, ∀ c, IsNearPolygon η v c →
      ¬ F a → InjOn (c a.1) (Icc ((a.2.val : ℝ) - 3 / 4) (a.2.val + 3 / 4)) ∧
        ∀ x ∈ Icc ((a.2.val : ℝ) - 3 / 4) (a.2.val + 3 / 4), deriv (c a.1) x ≠ 0 by
    obtain ⟨η, hη, h⟩ := exists_pos_forall_isNearPolygon v h
    refine ⟨η, hη, fun c hc i K hK => ?_⟩
    obtain ⟨h1, h2⟩ := h c hc (i, (K : ZMod m)) hK
    obtain ⟨l, e⟩ := exists_intCast_eq_val_add m K
    have hp : Function.Periodic (c i) ((l : ℝ) * m) := (hc.periodic i).int_mul l
    have hd : Function.Periodic (deriv (c i)) ((l : ℝ) * m) :=
      Reidemeister.periodic_deriv hp
    refine ⟨fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · have := h1 (show x - l * m ∈ _ from ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        (show y - l * m ∈ _ from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        (by rw [hp.sub_eq, hp.sub_eq, hxy])
      linarith
    · rw [← hd.sub_eq]
      exact h2 _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rintro ⟨i, K⟩
  by_cases hK : F (i, K)
  · exact ⟨1, one_pos, fun _ _ h => absurd hK h⟩
  obtain ⟨η, hη, h⟩ := exists_injOn_window v i (K.val : ℤ) (h0 i _ (by simpa using hK))
  exact ⟨η, hη, fun c hc _ => by simpa using h c hc⟩

/-- Along an edge a near curve moves nearly by the edge vector. -/
theorem IsNearPolygon.norm_sub_sub_le {η : ℝ} {v : κ × ZMod m → E} {c : κ → ℝ → E}
    (hc : IsNearPolygon η v c) (i : κ) (K : ℤ) {x x' : ℝ}
    (hx : x ∈ Icc ((K : ℝ) + η) (K + 1 - η)) (hx' : x' ∈ Icc ((K : ℝ) + η) (K + 1 - η)) :
    ‖c i x' - c i x - (x' - x) • (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m)))‖ ≤
      η * |x' - x| := by
  set e := v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m))
  have hd : Differentiable ℝ (c i) := (hc.contDiff i).differentiable one_ne_zero
  have hg : ∀ z, HasDerivAt (fun z => c i z - z • e) (deriv (c i) z - e) z := fun z =>
    ((hd z).hasDerivAt.sub ((hasDerivAt_id z).smul_const e)).congr_deriv (by simp)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun z => c i z - z • e)
    (fun z _ => (hg z).differentiableAt) (C := η)
    (fun z hz => by rw [(hg z).deriv]; exact hc.deriv_edge i K z hz) (convex_Icc _ _) hx hx'
  rw [Real.norm_eq_abs] at h
  convert h using 2
  simp only [sub_smul]
  abel

/-- **Near a crossing of two edges the near curves cross once, transversally.** -/
theorem exists_transversal_window (v : κ × ZMod m → EuclideanSpace ℝ (Fin 2)) (i j : κ)
    (K L : ℤ)
    (hdet : Diagram.planeDet (v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m)))
      (v (j, ((L + 1 : ℤ) : ZMod m)) - v (j, (L : ZMod m))) ≠ 0) :
    ∃ η₀ > 0, ∀ η ≤ η₀, ∀ c, IsNearPolygon η v c →
      ∀ x ∈ Icc ((K : ℝ) + η) (K + 1 - η), ∀ y ∈ Icc ((L : ℝ) + η) (L + 1 - η), c i x = c j y →
        Diagram.planeDet (deriv (c i) x) (deriv (c j) y) ≠ 0 ∧
          ∀ x' ∈ Icc ((K : ℝ) + η) (K + 1 - η), ∀ y' ∈ Icc ((L : ℝ) + η) (L + 1 - η),
            c i x' = c j y' → x' = x ∧ y' = y := by
  set A := v (i, ((K + 1 : ℤ) : ZMod m)) - v (i, (K : ZMod m))
  set B := v (j, ((L + 1 : ℤ) : ZMod m)) - v (j, (L : ZMod m))
  set d := |Diagram.planeDet A B| with hd
  have hd0 : 0 < d := abs_pos.2 hdet
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      Diagram.planeDet p.1 p.2 ≠ 0} :=
    isOpen_ne_fun Reidemeister.continuous_planeDet continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (A, B) hdet
  set C := ‖A‖ + ‖B‖ + 1 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨min (r / 2) (d / (4 * C)), lt_min (half_pos hr) (by positivity),
    fun η hη c hc x hx y hy e => ⟨?_, fun x' hx' y' hy' e' => ?_⟩⟩
  · apply hball (a := (deriv (c i) x, deriv (c j) y))
    rw [Metric.mem_ball, Prod.dist_eq]
    refine lt_of_le_of_lt ?_ (half_lt_self hr)
    rw [dist_eq_norm, dist_eq_norm]
    exact max_le ((hc.deriv_edge i K x hx).trans (hη.trans (min_le_left _ _)))
      ((hc.deriv_edge j L y hy).trans (hη.trans (min_le_left _ _)))
  · have hη : η * (4 * C) ≤ d :=
      (le_div_iff₀ (by positivity)).1 (hη.trans (min_le_right _ _))
    have ha := hc.norm_sub_sub_le i K hx hx'
    have hb := hc.norm_sub_sub_le j L hy hy'
    set a := c i x' - c i x - (x' - x) • A
    set b := c j y' - c j y - (y' - y) • B
    have key : (x' - x) • A - (y' - y) • B = b - a := by
      simp only [a, b, e, e']
      abel
    have k1 : (x' - x) * Diagram.planeDet A B = Diagram.planeDet (b - a) B := by
      rw [← key]
      simp [Diagram.planeDet]
      ring
    have k2 : (y' - y) * Diagram.planeDet A B = Diagram.planeDet (b - a) A := by
      rw [← key]
      simp [Diagram.planeDet]
      ring
    have bound : ∀ w, ‖w‖ ≤ C → |Diagram.planeDet (b - a) w| ≤
        η * (|x' - x| + |y' - y|) * C := fun w hw =>
      (Reidemeister.abs_planeDet_le _ _).trans (mul_le_mul
        ((norm_sub_le b a).trans (by linarith)) hw
        (norm_nonneg _) ((norm_nonneg (b - a)).trans ((norm_sub_le b a).trans (by linarith))))
    have b1 := bound B (by simp only [C]; linarith [norm_nonneg A])
    have b2 := bound A (by simp only [C]; linarith [norm_nonneg B])
    rw [← k1, abs_mul] at b1
    rw [← k2, abs_mul] at b2
    have hsum : (|x' - x| + |y' - y|) * d ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_left hη
        (add_nonneg (abs_nonneg (x' - x)) (abs_nonneg (y' - y)))]
    have h0 : |x' - x| + |y' - y| ≤ 0 := nonpos_of_mul_nonpos_left hsum hd0
    exact ⟨sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith [abs_nonneg (y' - y)])),
      sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith [abs_nonneg (x' - x)]))⟩

end LowDimensionalTopology

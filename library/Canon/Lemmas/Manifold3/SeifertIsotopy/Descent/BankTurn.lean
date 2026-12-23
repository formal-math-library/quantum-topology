/-
A level return closed along the bottom circle is homotopic to a band line.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.EndLift
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NullBigon
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TurnLine
import Canon.Lemmas.Surface.LoopHomotopic

/-!
# The turn of a level return at the bank

A return to a translate of its spot that keeps a level in a part is closed by an arc of the
bottom circle. For one of the two arcs the circle is homotopic in the
level to a band line: trim the return at a small radius; in polar coordinates across the bank the
arc between the ends goes linearly to the arc of the turn line.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.chart_add_lattice`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_closure_of_segment`,
  `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_closure`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_closures`
* `Manifold3.SeifertIsotopy.LevelFrame.IsReturn.exists_bandLine`
-/

open Set Function Filter Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The direction of a point of the turn circle. -/
theorem turnPoint_eq_exp (P : ℂ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (r φ : ℝ) :
    turnPoint P σ r φ = P + (r : ℂ) * Circle.exp (σ * φ + (1 - σ) * (π / 2)) := by
  rw [Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases hσ with rfl | rfl
  · rw [show ((1 : ℤ) : ℝ) * φ + (1 - ((1 : ℤ) : ℝ)) * (π / 2) = φ by push_cast; ring]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  · rw [show ((-1 : ℤ) : ℝ) * φ + (1 - ((-1 : ℤ) : ℝ)) * (π / 2) = π - φ by push_cast; ring,
      Real.cos_pi_sub, Real.sin_pi_sub]
    apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- Translates of a point by the periods have the same image. -/
theorem chart_add_lattice {z : ℂ} (hz : z ∉ spots) (m n : ℤ) :
    F.chart (z + (m + n * I)) = F.chart z := by
  refine ((F.chart_eq_iff z hz _ ?_).2 ⟨m, n, rfl⟩).symm
  rintro ⟨a, b, ha, hb⟩
  simp at ha hb
  exact hz ⟨a - 2 * m, b - n, by push_cast; linarith, by push_cast; linarith⟩

theorem bankMap_add_lattice {P w : ℂ} (hP : P ∈ spots) (hw : w ∈ bankBand) (h1 : ‖w‖ ≤ 1) (m n : ℤ) :
    F.bankMap (P + (m + n * I)) w = F.bankMap P w := by
  rcases h1.eq_or_lt with h | h
  · have e : ∀ Q, F.bankMap Q w = F.bank Q ⟨w, mem_sphere_zero_iff_norm.2 h⟩ := fun Q =>
      F.bankMap_circle Q ⟨w, mem_sphere_zero_iff_norm.2 h⟩
    rw [e, e, F.bank_add P hP m n]
  · rw [F.bankMap_inside h, F.bankMap_inside h, add_right_comm,
      F.chart_add_lattice (notMem_inside hP hw h)]

/-- A periodic homotopy off the spots gives a homotopy of loops of the level. -/
theorem loopHomotopic_chart {p q : ℤ} {g g' : ℝ → ℂ}
    (h : IsPeriodicHomotopy spots (p + q * I) g g') {γ γ' : ℝ → L}
    (hγ : ∀ t, (γ t : M) = F.chart (g t)) (hγ' : ∀ t, (γ' t : M) = F.chart (g' t)) :
    Surface.LoopHomotopic γ γ' := by
  obtain ⟨G, hG, h0, h1, hp, hs⟩ := h
  refine ⟨fun x => ⟨F.chart (G x), (F.chart_mem (hs x.1 x.2)).1⟩, Continuous.subtype_mk
    (continuous_iff_continuousAt.2 fun x => (F.continuousAt_chart (hs x.1 x.2)).comp hG.continuousAt) _,
    fun t => Subtype.ext ?_, fun t => Subtype.ext ?_, fun s t => Subtype.ext ?_⟩
  · simp only [h0, hγ]
  · simp only [h1, hγ']
  · simp only [hp, F.chart_add_lattice (hs s t)]

/-- Loops that in polar coordinates of a bank differ only in where they pass from the segment to
the arc are homotopic. -/
private theorem loopHomotopic_turn {e : ℝ → L} (he : Continuous e) {P : ℂ} (hP : P ∈ spots)
    {a b t₁ t₂ : ℝ} (h₁ : a ≤ t₁) (h₂ : t₂ ≤ b) {ρ θ ρ' θ' : ℝ → ℝ}
    (hρ : ContinuousOn ρ (Icc a t₁)) (hθ : ContinuousOn θ (Icc a t₁))
    (hρ' : ContinuousOn ρ' (Icc t₂ b)) (hθ' : ContinuousOn θ' (Icc t₂ b))
    (hea : ∀ t ∈ Icc a t₁,
      ρ t ∈ Ioc (4 / 5 : ℝ) 1 ∧ (e t : M) = F.bankMap P (polarPoint (ρ t) (θ t)))
    (heb : ∀ t ∈ Icc t₂ b,
      ρ' t ∈ Ioc (4 / 5 : ℝ) 1 ∧ (e t : M) = F.bankMap P (polarPoint (ρ' t) (θ' t)))
    {γ₀ γ₁ : ℝ → L}
    (h0 : ∀ x ∈ Ico (0 : ℝ) 1, (γ₀ x : M) = if x ≤ 1 / 2 then (e (a + 2 * x * (b - a)) : M)
      else F.bankMap P (polarPoint (ρ' b + (2 * x - 1) * (ρ a - ρ' b))
        (θ' b + (2 * x - 1) * (θ a - θ' b))))
    (h1 : ∀ x ∈ Ico (0 : ℝ) 1, (γ₁ x : M) = if x ≤ 1 / 2 then (e (t₁ + 2 * x * (t₂ - t₁)) : M)
      else F.bankMap P (polarPoint (ρ' t₂ + (2 * x - 1) * (ρ t₁ - ρ' t₂))
        (θ' t₂ + (2 * x - 1) * (θ t₁ - θ' t₂))))
    (hp0 : Periodic γ₀ 1) (hp1 : Periodic γ₁ 1) : Surface.LoopHomotopic γ₀ γ₁ := by
  set U : ℝ → ℝ := fun s => a + (projIcc 0 1 zero_le_one s : ℝ) * (t₁ - a) with hU
  set V : ℝ → ℝ := fun s => b + (projIcc 0 1 zero_le_one s : ℝ) * (t₂ - b) with hV
  have hUI : ∀ s, U s ∈ Icc a t₁ := fun s => by
    obtain ⟨g1, g2⟩ := (projIcc 0 1 zero_le_one s).2
    constructor <;> simp only [U] <;> nlinarith
  have hVI : ∀ s, V s ∈ Icc t₂ b := fun s => by
    obtain ⟨g1, g2⟩ := (projIcc 0 1 zero_le_one s).2
    constructor <;> simp only [V] <;> nlinarith
  have hUc : Continuous U := by fun_prop
  have hVc : Continuous V := by fun_prop
  set l : ℝ → ℝ := fun x => (projIcc 0 1 zero_le_one (2 * x - 1) : ℝ) with hl
  have hlc : Continuous l := by fun_prop
  set R : ℝ → ℝ → ℝ := fun s x => ρ' (V s) + l x * (ρ (U s) - ρ' (V s))
  set Θ : ℝ → ℝ → ℝ := fun s x => θ' (V s) + l x * (θ (U s) - θ' (V s))
  have hR : ∀ s x, R s x ∈ Ioc (4 / 5 : ℝ) 1 := fun s x => by
    obtain ⟨g1, g2⟩ := (projIcc 0 1 zero_le_one (2 * x - 1)).2
    exact (convex_Ioc _ _).add_smul_sub_mem (heb _ (hVI s)).1 (hea _ (hUI s)).1 ⟨g1, g2⟩
  have hband : ∀ s x, polarPoint (R s x) (Θ s x) ∈ bankBand := fun s x =>
    polarPoint_mem_band ⟨(hR s x).1, (hR s x).2.trans_lt (by norm_num)⟩
  set J : ℝ → ℝ → M := fun s x => if x ≤ 1 / 2 then (e (U s + 2 * x * (V s - U s)) : M)
    else F.bankMap P (polarPoint (R s x) (Θ s x))
  have hmem : ∀ s x, J s x ∈ L := fun s x => by
    simp only [J]
    split_ifs
    exacts [(e _).2, (F.bankMap_mem hP (hband s x)).1]
  have hRc : Continuous (uncurry R) :=
    ((hρ'.comp_continuous hVc hVI).comp continuous_fst).add ((hlc.comp continuous_snd).mul
      (((hρ.comp_continuous hUc hUI).comp continuous_fst).sub
        ((hρ'.comp_continuous hVc hVI).comp continuous_fst)))
  have hΘc : Continuous (uncurry Θ) :=
    ((hθ'.comp_continuous hVc hVI).comp continuous_fst).add ((hlc.comp continuous_snd).mul
      (((hθ.comp_continuous hUc hUI).comp continuous_fst).sub
        ((hθ'.comp_continuous hVc hVI).comp continuous_fst)))
  have hJ : Continuous (uncurry J) := by
    refine Continuous.if_le ((continuous_subtype_val.comp he).comp (by fun_prop))
      ((F.continuousOn_bankMap hP).comp_continuous
        (continuous_polarPoint.comp (hRc.prodMk hΘc)) fun x => hband x.1 x.2)
      continuous_snd continuous_const fun x hx => ?_
    have hl0 : l x.2 = 0 := by
      simp only [l, hx]
      norm_num
    show (e (U x.1 + 2 * x.2 * (V x.1 - U x.1)) : M) = F.bankMap P (polarPoint (R x.1 x.2) (Θ x.1 x.2))
    simp only [R, Θ, hl0, zero_mul, add_zero]
    rw [hx, show U x.1 + 2 * (1 / 2) * (V x.1 - U x.1) = V x.1 by ring, (heb _ (hVI x.1)).2]
  have hends : ∀ s, J s 0 = J s 1 := fun s => by
    have hl1 : l 1 = 1 := by simp only [l]; norm_num
    simp only [J, if_pos (show (0 : ℝ) ≤ 1 / 2 by norm_num), mul_zero, zero_mul, add_zero,
      if_neg (show ¬(1 : ℝ) ≤ 1 / 2 by norm_num), (hea _ (hUI s)).2, R, Θ, hl1, one_mul,
      add_sub_cancel]
  have hper : ∀ {γ : ℝ → L}, Periodic γ 1 → ∀ t, γ (Int.fract t) = γ t := fun hγ t => by
    have := hγ.sub_int_mul_eq ⌊t⌋ (x := t)
    rwa [mul_one, Int.self_sub_floor] at this
  refine ⟨fun x => ⟨J x.1 (Int.fract x.2), hmem _ _⟩, Continuous.subtype_mk
    ((hJ.continuousOn.comp_fract' (f := J)) hends |>.comp (continuous_fst.prodMk continuous_snd)) _,
    fun t => ?_, fun t => ?_, fun s t => Subtype.ext ?_⟩
  · rw [← hper hp0 t]
    refine Subtype.ext ?_
    rw [h0 _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
    simp only [J, R, Θ, U, V, projIcc_left, zero_mul, add_zero]
    split_ifs with g
    · rfl
    · rw [show l (Int.fract t) = 2 * Int.fract t - 1 from
        congrArg Subtype.val (projIcc_of_mem zero_le_one
          ⟨by linarith [not_le.1 g], by linarith [Int.fract_lt_one t]⟩)]
  · rw [← hper hp1 t]
    refine Subtype.ext ?_
    rw [h1 _ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
    simp only [J, R, Θ, U, V, projIcc_right, one_mul, add_sub_cancel]
    split_ifs with g
    · rfl
    · rw [show l (Int.fract t) = 2 * Int.fract t - 1 from
        congrArg Subtype.val (projIcc_of_mem zero_le_one
          ⟨by linarith [not_le.1 g], by linarith [Int.fract_lt_one t]⟩)]
  · show J s (Int.fract (t + 1)) = J s (Int.fract t)
    rw [Int.fract_add_one]

namespace IsReturn

variable {F} {i : Fin 3} {a b : ℝ} {c : ℝ → ℂ} {e : ℝ → L}

omit [TopologicalSpace M] in
/-- A trimming radius: below it, the segment is outside the discs between the ends. -/
private theorem exists_radius {u w : ℝ} (hc : ContinuousOn c (Icc u w))
    (hoff : ∀ t ∈ Icc u w, c t ∉ spots) :
    ∃ r > 0, r < 1 / 4 ∧ ∀ t ∈ Icc u w, ∀ s ∈ spots, r < ‖c t - s‖ := by
  obtain ⟨r, hr, hd⟩ := Metric.exists_pos_forall_lt_edist
    (isCompact_Icc.image_of_continuousOn hc) isClosed_spots
    (disjoint_left.2 fun _ ⟨t, ht, e⟩ hs => hoff t ht (e ▸ hs))
  refine ⟨min (r : ℝ) (1 / 8), lt_min (NNReal.coe_pos.2 hr) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun t ht s hs => ?_⟩
  have := hd _ (mem_image_of_mem c ht) s hs
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg r.coe_nonneg,
    dist_eq_norm] at this
  exact (min_le_left _ _).trans_lt this

omit [TopologicalSpace M] in
/-- The last time at which a curve from `Q` is within `r` of it. -/
private theorem exists_last {Q : ℂ} {u w r : ℝ} (huw : u ≤ w) (hc : ContinuousOn c (Icc u w))
    (hu : c u = Q) (hr : 0 < r) (hw : r < ‖c w - Q‖) :
    ∃ t₁ ∈ Ioo u w, ‖c t₁ - Q‖ = r ∧ ∀ t ∈ Ioc t₁ w, r < ‖c t - Q‖ := by
  have hf : ContinuousOn (fun t => ‖c t - Q‖) (Icc u w) := (hc.sub continuousOn_const).norm
  obtain ⟨t₁, ⟨ht, htr⟩, hmax⟩ := (isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left).exists_isGreatest
    (show (Icc u w ∩ (fun t => ‖c t - Q‖) ⁻¹' Iic r).Nonempty from
      ⟨u, left_mem_Icc.2 huw, by simp [hu, hr.le]⟩)
  have hlast : ∀ t ∈ Ioc t₁ w, r < ‖c t - Q‖ := fun t h' =>
    not_le.1 fun g => (hmax ⟨⟨ht.1.trans h'.1.le, h'.2⟩, g⟩).not_gt h'.1
  obtain ⟨t', ht', he⟩ := intermediate_value_Icc ht.2 (hf.mono (Icc_subset_Icc_left ht.1))
    (show r ∈ Icc ‖c t₁ - Q‖ ‖c w - Q‖ from ⟨htr, hw.le⟩)
  obtain rfl : t' = t₁ := ht'.1.antisymm' (hmax ⟨⟨ht.1.trans ht'.1, ht'.2⟩, he.le⟩)
  refine ⟨t', ⟨lt_of_le_of_ne ht.1 fun g => ?_, lt_of_le_of_ne ht.2 fun g => ?_⟩, he, hlast⟩
  · subst g
    simp [hu] at he
    linarith
  · subst g
    linarith

/-- A point at distance `r` has an angle. -/
private theorem exists_exp {Q z : ℂ} {r : ℝ} (h : ‖z - Q‖ = r) :
    ∃ t : ℝ, z = Q + (r : ℂ) * Circle.exp t :=
  ⟨arg (z - Q), by rw [Circle.coe_exp, ← h, Complex.norm_mul_exp_arg_mul_I]; ring⟩

/-- A gap about the differences of two angles keeps angles that are close to ones less than a
turn apart less than a turn apart and distinct. -/
private theorem ne_and_abs_sub_lt {A B A' B' η : ℝ} (hη : 0 < η)
    (hgap : ∀ m : ℤ, η ≤ |A - B - 2 * π * m|) (hA : |A - A'| < η / 4) (hB : |B - B'| < η / 4)
    (h : |A' - B'| < 2 * π) : A ≠ B ∧ |A - B| < 2 * π := by
  rw [abs_lt] at hA hB h ⊢
  refine ⟨fun g => ?_, ?_, ?_⟩
  · have := hgap 0
    simp [g] at this
    linarith
  · by_contra hge
    have := hgap (-1)
    push_cast at this
    rcases le_abs.1 this with g | g <;> linarith
  · by_contra hge
    have := hgap 1
    push_cast at this
    rcases le_abs.1 this with g | g <;> linarith

/-- The bottom circle runs through an arc of directions less than a turn long. -/
private theorem exists_bankParam {P : ℂ} (hPs : P ∈ spots) {A B : ℝ}
    (hAB : A ≠ B ∧ |A - B| < 2 * π) :
    ∃ (θ : ℝ → L) (u w : ℝ), Continuous θ ∧ Periodic θ 1 ∧ InjOn θ (Ico 0 1) ∧
      range θ = {x : L | (x : M) ∈ D} ∧ u < w ∧ w < u + 1 ∧
      ∀ y, (θ (w + y * (u - w)) : M) = F.bank P (Circle.exp (B + y * (A - B))) := by
  set s : ℝ := if A < B then 1 else -1 with hs
  have hs1 : s = 1 ∨ s = -1 := by rw [hs]; split_ifs <;> simp
  have hss : s * s = 1 := by rcases hs1 with g | g <;> rw [g] <;> norm_num
  have hs0 : s ≠ 0 := fun g => by simp [g] at hss
  let θ : ℝ → L := fun z => ⟨F.bank P (Circle.exp (s * (2 * π * z))),
    ((F.range_bank P hPs).le (mem_range_self _)).2⟩
  have hθcont : Continuous θ := Continuous.subtype_mk (by fun_prop) _
  have hθper : Periodic θ 1 := fun z => Subtype.ext <| congrArg (F.bank P) <| Circle.exp_eq_exp.2 <| by
    rcases eq_or_ne s 1 with g | g
    · exact ⟨1, by rw [g]; push_cast; ring⟩
    · have : s = -1 := hs1.resolve_left g
      exact ⟨-1, by rw [this]; push_cast; ring⟩
  have hθinj : InjOn θ (Ico 0 1) := fun x hx y hy g => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (F.injective_bank P hPs (congrArg Subtype.val g))
    have : x - y = s * m := by
      have := Real.pi_pos
      field_simp at hm ⊢
      linear_combination s * hm - (x - y) * hss
    have hlt : |s * (m : ℝ)| < 1 := by
      rw [← this, abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hm0 : m = 0 := by
      rw [abs_mul, show |s| = 1 by rcases hs1 with g | g <;> rw [g] <;> norm_num, one_mul] at hlt
      exact Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    rw [hm0, Int.cast_zero, mul_zero, sub_eq_zero] at this
    exact this
  have hθrange : range θ = {x : L | (x : M) ∈ D} := by
    ext ⟨x, hx⟩
    refine ⟨fun ⟨z, hz⟩ => ?_, fun hxD => ?_⟩
    · rw [← hz]
      exact ((F.range_bank P hPs).le (mem_range_self _)).1
    · obtain ⟨u, hu⟩ := (F.range_bank P hPs).ge ⟨hxD, hx⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective u
      refine ⟨s * t / (2 * π), Subtype.ext ?_⟩
      simp only [θ]
      rw [show s * (2 * π * (s * t / (2 * π))) = t by field_simp; linear_combination t * hss]
      exact hu
  have hθval : ∀ z, (θ (s * z / (2 * π)) : M) = F.bank P (Circle.exp z) := fun z => by
    simp only [θ]
    rw [show s * (2 * π * (s * z / (2 * π))) = z by field_simp; linear_combination z * hss]
  have huw : s * A / (2 * π) < s * B / (2 * π) ∧ s * B / (2 * π) < s * A / (2 * π) + 1 := by
    have h2 := Real.two_pi_pos
    rw [div_lt_div_iff_of_pos_right h2, div_lt_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne', hs]
    obtain ⟨g1, g2⟩ := abs_lt.1 hAB.2
    split_ifs with g
    · constructor <;> linarith
    · have := lt_of_le_of_ne (not_lt.1 g) (Ne.symm hAB.1)
      constructor <;> linarith
  refine ⟨θ, s * A / (2 * π), s * B / (2 * π), hθcont, hθper, hθinj, hθrange, huw.1, huw.2,
    fun y => ?_⟩
  rw [← hθval]
  congr 2
  ring

/-- **Trimming a return.** Small enough radii trim a return to a trimmed segment, whose
ends have lifts in polar coordinates up to the bottom circle, with little variation. -/
private theorem exists_trimmed (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    {p q : ℤ} (hv : c b = c a + (p + q * I)) (hp : 2 ≤ |p|)
    {η : ℝ} (hη0 : 0 < η) :
    ∃ r t₁ t₂ : ℝ, IsTrimmedSegment p q (c a) r c t₁ t₂ ∧
      t₁ ∈ Ioo a b ∧ t₂ ∈ Ioo a b ∧
      (∀ α₁ : ℝ, c t₁ = c a + (r : ℂ) * Circle.exp α₁ →
        ∃ ρ θ : ℝ → ℝ, ContinuousOn ρ (Icc a t₁) ∧ ContinuousOn θ (Icc a t₁) ∧ ρ a = 1 ∧
          (∀ t ∈ Icc a t₁, ρ t ∈ Ioc (4 / 5 : ℝ) 1 ∧
            (e t : M) = F.bankMap (c a) (polarPoint (ρ t) (θ t))) ∧
          ρ t₁ = (1 + r)⁻¹ ∧ θ t₁ = α₁ ∧ |θ a - α₁| < η) ∧
      ∀ α₂ : ℝ, c t₂ = c a + (p + q * I) + (r : ℂ) * Circle.exp α₂ →
        ∃ ρ θ : ℝ → ℝ, ContinuousOn ρ (Icc t₂ b) ∧ ContinuousOn θ (Icc t₂ b) ∧ ρ b = 1 ∧
          (∀ t ∈ Icc t₂ b, ρ t ∈ Ioc (4 / 5 : ℝ) 1 ∧
            (e t : M) = F.bankMap (c a) (polarPoint (ρ t) (θ t))) ∧
          ρ t₂ = (1 + r)⁻¹ ∧ θ t₂ = α₂ ∧ |θ b - α₂| < η := by
  set P := c a with hP
  set v : ℂ := (p : ℂ) + (q : ℂ) * I with hvd
  have hPs : P ∈ spots := h.mem_start
  have hQs : P + v ∈ spots := by
    obtain ⟨m, n, hm, hn⟩ := hPs
    exact ⟨m + 2 * p, n + q, by simp [hvd, hm]; ring, by simp [hvd, hn]⟩
  -- near the ends
  obtain ⟨εa, hεa, hεa', hclosea, hlifta⟩ := F.exists_endLift hS he hPs h.lt h.continuousOn rfl heD
    h.lift (η := η) hη0
  have hrev : ∀ {t}, t ∈ Icc a b → a + b - t ∈ Icc a b := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨εb, hεb, hεb', hcloseb, hliftb⟩ := F.exists_endLift hS
    (e := fun t => e (a + b - t)) (he.comp (by fun_prop)) hQs (c := fun t => c (a + b - t)) h.lt
    (h.continuousOn.comp (by fun_prop) fun t ht => hrev ht)
    (by rw [add_sub_cancel_left, hv]) (by simpa using heD')
    (fun t ht => h.lift _ ⟨by linarith [ht.2], by linarith [ht.1]⟩) (η := η) hη0
  set ε := min (min εa εb) ((b - a) / 3)
  have hε0 : 0 < ε := lt_min (lt_min hεa hεb) (by linarith [h.lt])
  have hε1 : ε ≤ εa := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ εb := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ (b - a) / 3 := min_le_right _ _
  have hmid : Icc (a + ε) (b - ε) ⊆ Ioo a b := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨r, hr, hr4, hfar⟩ := exists_radius (c := c)
    (h.continuousOn.mono (hmid.trans Ioo_subset_Icc_self)) fun t ht => (h.lift t (hmid ht)).1
  obtain ⟨t₁, ht₁, hr₁, hlast₁⟩ := exists_last (c := c) (Q := P) (u := a) (w := a + ε)
    (by linarith) (h.continuousOn.mono (Icc_subset_Icc_right (by linarith [h.lt]))) rfl hr
    (hfar _ ⟨le_rfl, by linarith⟩ P hPs)
  obtain ⟨s₂, hs₂, hr₂, hlast₂⟩ := exists_last (c := fun t => c (a + b - t)) (Q := P + v)
    (u := a) (w := a + ε) (by linarith)
    ((h.continuousOn.comp (by fun_prop) fun t ht => hrev ht).mono
      (Icc_subset_Icc_right (by linarith [h.lt]))) (by rw [add_sub_cancel_left, hv]) hr
    (hfar _ ⟨by linarith, by linarith⟩ _ hQs)
  set t₂ := a + b - s₂ with ht₂
  have h12 : t₁ < t₂ := by linarith [ht₁.2, hs₂.2]
  have hin : Icc t₁ t₂ ⊆ Ioo a b := fun t ht =>
    ⟨ht₁.1.trans_le ht.1, ht.2.trans_lt (by linarith [hs₂.1])⟩
  have hfar' : ∀ t ∈ Ioo t₁ t₂, ∀ s ∈ spots, r < ‖c t - s‖ := fun t ht s hs => by
    have hnear : ∀ {Q : ℂ}, Q ∈ spots → ‖c t - Q‖ < 1 / 4 → r < ‖c t - Q‖ → r < ‖c t - s‖ :=
      fun {Q} hQ hc hlt => by
        by_contra hle
        rw [eq_of_mem_spots hQ hs (by
          linarith [norm_sub_le_norm_sub_add_norm_sub s (c t) Q, norm_sub_rev s (c t),
            not_lt.1 hle])] at hle
        exact hle hlt
    rcases le_total t (a + ε) with g | g
    · exact hnear hPs (hclosea t ⟨by linarith [ht₁.1, ht.1], by linarith⟩) (hlast₁ t ⟨ht.1, g⟩)
    rcases le_total t (b - ε) with g' | g'
    · exact hfar t ⟨g, g'⟩ s hs
    · refine hnear hQs ?_ ?_
      · simpa using hcloseb (a + b - t) ⟨by linarith [hs₂.1, ht.2], by linarith⟩
      · simpa using hlast₂ (a + b - t) ⟨by linarith [ht.2], by linarith⟩
  -- the level
  have hcI : ContinuousOn c (Icc t₁ t₂) := h.continuousOn.mono (hin.trans Ioo_subset_Icc_self)
  have htrim : IsTrimmedSegment p q P r c t₁ t₂ :=
    ⟨hPs, h12, hr, hr4, hp, hcI, hr₁, hr₂, hfar'⟩
  refine ⟨r, t₁, t₂, htrim, hin (left_mem_Icc.2 h12.le), hin (right_mem_Icc.2 h12.le),
    fun α₁ hα₁ => ?_, fun α₂ hα₂ => ?_⟩
  · have := hlifta t₁ ⟨ht₁.1, by linarith [ht₁.2]⟩ α₁ (by rw [hr₁]; exact hα₁)
    rwa [hr₁] at this
  · obtain ⟨ρ, θ, hρc, hθc, hρb, heb, hρ₂, hθ₂, hvar⟩ :=
      hliftb s₂ ⟨hs₂.1, by linarith [hs₂.2]⟩ α₂ (by rw [hr₂]; exact hα₂)
    have hmaps : MapsTo (fun t => a + b - t) (Icc t₂ b) (Icc a s₂) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine ⟨fun t => ρ (a + b - t), fun t => θ (a + b - t), hρc.comp (by fun_prop) hmaps,
      hθc.comp (by fun_prop) hmaps, by simpa using hρb, fun t ht => ?_,
      by rw [hr₂] at hρ₂; simpa [ht₂] using hρ₂, by simpa [ht₂] using hθ₂, by simpa using hvar⟩
    obtain ⟨g1, g2⟩ := heb (a + b - t) (hmaps ht)
    rw [sub_sub_cancel, F.bankMap_add_lattice hPs (polarPoint_mem_band
      ⟨g1.1, g1.2.trans_lt (by norm_num)⟩) (by rw [norm_polarPoint (by linarith [g1.1])]; exact g1.2)]
      at g2
    exact ⟨g1, g2⟩

/-- The segment trimmed from a return of a simple arc with a level is simple and level. -/
theorem isTrimmed_of_segment (h : F.IsReturn (fun t => (e t : M)) a b c)
    (hinj : InjOn e (Ioo a b)) {d : ℤ} (hlevel : IsLevelThrough d i c a b) {p q : ℤ} {P : ℂ}
    {r t₁ t₂ : ℝ} (hseg : IsTrimmedSegment p q P r c t₁ t₂) (ht₁ : t₁ ∈ Ioo a b)
    (ht₂ : t₂ ∈ Ioo a b) : IsTrimmed i d p q P r c t₁ t₂ := by
  refine ⟨hseg, fun s hs t ht m n g => ?_, fun k s t hk hs hst ht hsS htS hI =>
    hlevel k s t hk (ht₁.1.trans_le hs) hst (ht.trans_lt ht₂.2) hsS htS hI⟩
  have hin : Icc t₁ t₂ ⊆ Ioo a b := fun z hz => ⟨ht₁.1.trans_le hz.1, hz.2.trans_lt ht₂.2⟩
  obtain ⟨hns, hchs⟩ := h.lift s (hin hs)
  obtain ⟨hnt, hcht⟩ := h.lift t (hin ht)
  have := (F.chart_eq_iff _ hns _ hnt).2 ⟨m, n, g⟩
  rw [hchs, hcht] at this
  exact hinj (hin hs) (hin ht) (Subtype.ext this)

/-- For given angles at the ends of a trimmed segment the return closed by the arc between the
lifted angles of its ends is homotopic to the turn line. -/
private theorem closure_of_angles (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) {A₀ B₀ η : ℝ} (hη0 : 0 < η)
    (hgap : ∀ m : ℤ, η ≤ |A₀ - B₀ - 2 * π * m|)
    (hua : F.bank (c a) (Circle.exp A₀) = e a) (hub : F.bank (c a) (Circle.exp B₀) = e b)
    {p q : ℤ} {r t₁ t₂ : ℝ} (htrim : IsTrimmedSegment p q (c a) r c t₁ t₂)
    (ht₁ : t₁ ∈ Ioo a b) (ht₂ : t₂ ∈ Ioo a b)
    (hlifta : ∀ α₁ : ℝ, c t₁ = c a + (r : ℂ) * Circle.exp α₁ →
        ∃ ρ θ : ℝ → ℝ, ContinuousOn ρ (Icc a t₁) ∧ ContinuousOn θ (Icc a t₁) ∧ ρ a = 1 ∧
          (∀ t ∈ Icc a t₁, ρ t ∈ Ioc (4 / 5 : ℝ) 1 ∧
            (e t : M) = F.bankMap (c a) (polarPoint (ρ t) (θ t))) ∧
          ρ t₁ = (1 + r)⁻¹ ∧ θ t₁ = α₁ ∧ |θ a - α₁| < η / 4)
    (hliftb : ∀ α₂ : ℝ, c t₂ = c a + (p + q * I) + (r : ℂ) * Circle.exp α₂ →
        ∃ ρ θ : ℝ → ℝ, ContinuousOn ρ (Icc t₂ b) ∧ ContinuousOn θ (Icc t₂ b) ∧ ρ b = 1 ∧
          (∀ t ∈ Icc t₂ b, ρ t ∈ Ioc (4 / 5 : ℝ) 1 ∧
            (e t : M) = F.bankMap (c a) (polarPoint (ρ t) (θ t))) ∧
          ρ t₂ = (1 + r)⁻¹ ∧ θ t₂ = α₂ ∧ |θ b - α₂| < η / 4)
    {σ : ℤ} {φ ψ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hlt2 : |φ - ψ| < 2 * π)
    (hφ : turnPoint (c a) σ r φ = c t₁) (hψ : turnPoint (c a + (p + q * I)) σ r ψ = c t₂)
    (hTmem : ∀ t, turnLine c t₁ t₂ (c a) (p + q * I) σ r φ ψ t ∉ spots) :
    ∃ (A B : ℝ) (θ : ℝ → L) (u w : ℝ),
      |A - (σ * φ + (1 - σ) * (π / 2))| < η / 4 ∧ |B - (σ * ψ + (1 - σ) * (π / 2))| < η / 4 ∧
      (∃ m : ℤ, A = A₀ + m * (2 * π)) ∧ (∃ m : ℤ, B = B₀ + m * (2 * π)) ∧
      (A ≠ B ∧ |A - B| < 2 * π) ∧
      (fun t => (θ t : M)) '' Ioo u w = (fun z => F.bank (c a) (Circle.exp z)) '' uIoo A B ∧
      Continuous θ ∧ Periodic θ 1 ∧ InjOn θ (Ico 0 1) ∧
      range θ = {x : L | (x : M) ∈ D} ∧ u < w ∧ w < u + 1 ∧ θ u = e a ∧ θ w = e b ∧
      ∃ hmem : ∀ t, F.chart (turnLine c t₁ t₂ (c a) (p + q * I) σ r φ ψ t) ∈ L,
        Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ (w + (2 * Int.fract t - 1) * (u - w)))
          (fun t => ⟨F.chart (turnLine c t₁ t₂ (c a) (p + q * I) σ r φ ψ t), hmem t⟩) := by
  have hPs : c a ∈ spots := h.mem_start
  have hr := htrim.pos
  set ang : ℝ → ℝ := fun z => σ * z + (1 - σ) * (π / 2) with hang
  obtain ⟨ρ, θa, hρc, hθc, hρa, hea, hρ₁, hθ₁, hva⟩ :=
    hlifta (ang φ) (hφ.symm.trans (turnPoint_eq_exp _ hσ r φ))
  obtain ⟨ρ', θb, hρc', hθc', hρb, heb, hρ₂, hθ₂, hvb⟩ :=
    hliftb (ang ψ) (hψ.symm.trans (turnPoint_eq_exp _ hσ r ψ))
  have hA : F.bank (c a) (Circle.exp (θa a)) = e a := by
    rw [(hea a (left_mem_Icc.2 ht₁.1.le)).2, hρa, F.bankMap_polarPoint_one]
  have hB : F.bank (c a) (Circle.exp (θb b)) = e b := by
    rw [(heb b (right_mem_Icc.2 ht₂.2.le)).2, hρb, F.bankMap_polarPoint_one]
  obtain ⟨mA, hmA⟩ := Circle.exp_eq_exp.1 (F.injective_bank _ hPs (hA.trans hua.symm))
  obtain ⟨mB, hmB⟩ := Circle.exp_eq_exp.1 (F.injective_bank _ hPs (hB.trans hub.symm))
  have hAB : θa a ≠ θb b ∧ |θa a - θb b| < 2 * π := by
    refine ne_and_abs_sub_lt hη0 (fun m => ?_) hva hvb ?_
    · have := hgap (m - mA + mB)
      push_cast at this
      rwa [hmA, hmB, show A₀ + mA * (2 * π) - (B₀ + mB * (2 * π)) - 2 * π * m =
        A₀ - B₀ - 2 * π * (m - mA + mB) by ring]
    · simp only [ang]
      rcases hσ with rfl | rfl <;> push_cast
      · convert hlt2 using 2; ring
      · rw [abs_sub_comm] at hlt2; convert hlt2 using 2; ring
  obtain ⟨θ, u, w, hθcont, hθper, hθinj, hθrange, huw, hwu, hθval⟩ :=
    exists_bankParam (F := F) hPs hAB
  have hgmem : ∀ t, F.chart (turnLine c t₁ t₂ (c a) (p + q * I) σ r φ ψ t) ∈ L := fun t =>
    (F.chart_mem (hTmem t)).1
  refine ⟨θa a, θb b, θ, u, w, hva, hvb, ⟨mA, hmA⟩, ⟨mB, hmB⟩, hAB, ?_, hθcont, hθper, hθinj,
    hθrange, huw, hwu, Subtype.ext ?_, Subtype.ext ?_, hgmem, ?_⟩
  · rw [← openSegment_eq_Ioo huw, openSegment_symm, openSegment_eq_image', image_image,
      uIoo_comm, uIoo, ← openSegment_eq_Ioo' hAB.1.symm, openSegment_eq_image', image_image]
    exact congrArg (· '' _) (funext fun y => by simp only [smul_eq_mul]; exact hθval y)
  · have := hθval 1
    rw [one_mul, one_mul, add_sub_cancel, add_sub_cancel, hA] at this
    exact this
  · have := hθval 0
    rw [zero_mul, zero_mul, add_zero, add_zero, hB] at this
    exact this
  set v : ℂ := (p : ℂ) + (q : ℂ) * I with hvd
  refine (F.loopHomotopic_turn he hPs ht₁.1.le ht₂.2.le hρc hθc hρc' hθc' hea heb
    (γ₁ := fun t => ⟨F.chart (turnLine c t₁ t₂ (c a) v σ r φ ψ t), (F.chart_mem (hTmem t)).1⟩)
    (fun x hx => ?_) (fun x hx => ?_) (fun t => by simp only [Int.fract_add_one])
    (fun t => Subtype.ext ?_))
  · simp only [Int.fract_eq_self.2 ⟨hx.1, hx.2⟩]
    split_ifs
    · rfl
    · rw [hρb, hρa, sub_self, mul_zero, add_zero, F.bankMap_polarPoint_one]
      exact hθval _
  · show F.chart (turnLine c t₁ t₂ (c a) v σ r φ ψ x) = _
    split_ifs with g
    · rw [turnLine_of_mem_segment c t₁ t₂ (c a) v σ r φ ψ ⟨hx.1, g⟩,
        (h.lift _ ⟨by nlinarith [ht₁.1, htrim.lt, hx.1],
          by nlinarith [ht₂.2, htrim.lt, hx.1]⟩).2]
    · rw [turnLine_of_mem_arc hφ hψ ⟨(not_le.1 g).le, hx.2.le⟩, turnPoint_eq_exp _ hσ,
        hρ₂, hρ₁, sub_self, mul_zero, add_zero, hθ₂, hθ₁,
        F.bankMap_polarPoint_of_lt _ _ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)),
        inv_inv, add_sub_cancel_left, hvd, add_right_comm,
        F.chart_add_lattice (add_notMem_spots hPs ?_ ?_)]
      · congr 5
        simp only [ang]
        ring
      · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
        linarith [htrim.small]
      · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
  · show F.chart (turnLine c t₁ t₂ (c a) v σ r φ ψ (t + 1)) =
      F.chart (turnLine c t₁ t₂ (c a) v σ r φ ψ t)
    have := turnLine_add_int c t₁ t₂ (c a) v σ r φ ψ t 1
    simp only [Int.cast_one, one_mul] at this
    rw [this, hvd, F.chart_add_lattice (hTmem t)]

/-- **The closure of a trimmed return.** Given angles at the ends of each trimmed segment of it, a
return to a translate of its spot closed by one of the two arcs of the bottom circle is homotopic in the
level to the turn line with the angles. -/
theorem exists_closure_of_segment (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    (hne : e a ≠ e b) {p q : ℤ} (hv : c b = c a + (p + q * I)) (hp : 2 ≤ |p|)
    {R : (ℝ → ℂ) → Prop}
    (hturn : ∀ r t₁ t₂, IsTrimmedSegment p q (c a) r c t₁ t₂ → t₁ ∈ Ioo a b → t₂ ∈ Ioo a b →
      ∃ (σ : ℤ) (φ ψ : ℝ), (σ = 1 ∨ σ = -1) ∧ φ ≠ ψ ∧ |φ - ψ| < 2 * π ∧
        turnPoint (c a) σ r φ = c t₁ ∧ turnPoint (c a + (p + q * I)) σ r ψ = c t₂ ∧
        (∀ t, turnLine c t₁ t₂ (c a) (p + q * I) σ r φ ψ t ∉ spots) ∧
        R (turnLine c t₁ t₂ (c a) (p + q * I) σ r φ ψ)) :
    ∃ g : ℝ → ℂ, R g ∧
      ∃ (θ : ℝ → L) (u w : ℝ), Continuous θ ∧ Periodic θ 1 ∧ InjOn θ (Ico 0 1) ∧
        range θ = {x : L | (x : M) ∈ D} ∧ u < w ∧ w < u + 1 ∧ θ u = e a ∧ θ w = e b ∧
        ∃ hmem : ∀ t, F.chart (g t) ∈ L, Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ (w + (2 * Int.fract t - 1) * (u - w)))
          (fun t => ⟨F.chart (g t), hmem t⟩) := by
  obtain ⟨ua, hua⟩ := (F.range_bank _ h.mem_start).ge ⟨heD, (e a).2⟩
  obtain ⟨ub, hub⟩ := (F.range_bank _ h.mem_start).ge ⟨heD', (e b).2⟩
  obtain ⟨A₀, rfl⟩ := Circle.exp_surjective ua
  obtain ⟨B₀, rfl⟩ := Circle.exp_surjective ub
  set fr := Int.fract ((A₀ - B₀) / (2 * π)) with hfr
  have hfr0 : 0 < fr := by
    refine (Int.fract_nonneg _).lt_of_ne fun g => hne (Subtype.ext ?_)
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 g.symm
    rw [← hua, ← hub, Circle.exp_eq_exp.2 ⟨m, ?_⟩]
    field_simp at hm
    linarith
  set η := 2 * π * min fr (1 - fr) with hη
  have hη0 : 0 < η := by
    have := Int.fract_lt_one ((A₀ - B₀) / (2 * π))
    have := lt_min hfr0 (show 0 < 1 - fr by linarith)
    positivity
  have hgap : ∀ m : ℤ, η ≤ |A₀ - B₀ - 2 * π * m| := fun m => by
    rw [show A₀ - B₀ - 2 * π * m = 2 * π * ((A₀ - B₀) / (2 * π) - m) by field_simp, abs_mul,
      abs_of_pos Real.two_pi_pos, hη, hfr, ← abs_sub_round_eq_min]
    exact mul_le_mul_of_nonneg_left (round_le _ m) Real.two_pi_pos.le
  obtain ⟨r, t₁, t₂, htrim, ht₁, ht₂, hlifta, hliftb⟩ :=
    exists_trimmed hS he h heD heD' hv hp (η := η / 4) (by linarith)
  obtain ⟨σ, φ, ψ, hσ, -, hlt2, hφ, hψ, hTmem, hR⟩ := hturn r t₁ t₂ htrim ht₁ ht₂
  obtain ⟨A, B, θ, u, w, -, -, -, -, -, -, hrest⟩ := closure_of_angles he h hη0 hgap hua hub
    htrim ht₁ ht₂ hlifta hliftb hσ hlt2 hφ hψ hTmem
  exact ⟨_, hR, θ, u, w, hrest⟩

/-- **The closure of a return.** Given angles at the ends of each trimmed segment of it, a return
to a translate of its spot closed by one of the two arcs of the bottom circle is homotopic in the
level to the turn line with the angles. -/
theorem exists_closure (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    (hne : e a ≠ e b) (hinj : InjOn e (Ioo a b)) {d : ℤ}
    (hlevel : IsLevelThrough d i c a b) {p q : ℤ} (hv : c b = c a + (p + q * I)) (hp : 2 ≤ |p|)
    {R : (ℝ → ℂ) → Prop}
    (hturn : ∀ r t₁ t₂, IsTrimmed i d p q (c a) r c t₁ t₂ → t₁ ∈ Ioo a b → t₂ ∈ Ioo a b →
      ∃ (σ : ℤ) (φ ψ : ℝ), (σ = 1 ∨ σ = -1) ∧ φ ≠ ψ ∧ |φ - ψ| < 2 * π ∧
        turnPoint (c a) σ r φ = c t₁ ∧ turnPoint (c a + (p + q * I)) σ r ψ = c t₂ ∧
        (∀ t, turnLine c t₁ t₂ (c a) (p + q * I) σ r φ ψ t ∉ spots) ∧
        R (turnLine c t₁ t₂ (c a) (p + q * I) σ r φ ψ)) :
    ∃ g : ℝ → ℂ, R g ∧
      ∃ (θ : ℝ → L) (u w : ℝ), Continuous θ ∧ Periodic θ 1 ∧ InjOn θ (Ico 0 1) ∧
        range θ = {x : L | (x : M) ∈ D} ∧ u < w ∧ w < u + 1 ∧ θ u = e a ∧ θ w = e b ∧
        ∃ hmem : ∀ t, F.chart (g t) ∈ L, Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ (w + (2 * Int.fract t - 1) * (u - w)))
          (fun t => ⟨F.chart (g t), hmem t⟩) := by
  exact h.exists_closure_of_segment hS he heD heD' hne hv hp fun r t₁ t₂ hseg ht₁ ht₂ =>
    hturn r t₁ t₂ (h.isTrimmed_of_segment hinj hlevel hseg ht₁ ht₂) ht₁ ht₂

/-- **The two closures of a return.** Given on each trimmed segment of it two angles a turn apart
at the start, the return is closed by two arcs of the bottom circle without common inner points to
loops homotopic to the two turn lines. -/
theorem exists_closures (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    (hne : e a ≠ e b) {p q : ℤ} (hv : c b = c a + (p + q * I)) (hp : 2 ≤ |p|)
    {R : Bool → (ℝ → ℂ) → Prop}
    (hturn : ∀ r t₁ t₂, IsTrimmedSegment p q (c a) r c t₁ t₂ → t₁ ∈ Ioo a b → t₂ ∈ Ioo a b →
      ∃ (σ : ℤ) (φ : Bool → ℝ) (ψ : ℝ), (σ = 1 ∨ σ = -1) ∧ φ true = φ false + 2 * π ∧
        turnPoint (c a + (p + q * I)) σ r ψ = c t₂ ∧
        ∀ i, |φ i - ψ| < 2 * π ∧ turnPoint (c a) σ r (φ i) = c t₁ ∧
          (∀ t, turnLine c t₁ t₂ (c a) (p + q * I) σ r (φ i) ψ t ∉ spots) ∧
          R i (turnLine c t₁ t₂ (c a) (p + q * I) σ r (φ i) ψ)) :
    ∃ (g : Bool → ℝ → ℂ) (θ : Bool → ℝ → L) (u w : Bool → ℝ),
      (∀ i, R i (g i) ∧ Continuous (θ i) ∧ Periodic (θ i) 1 ∧ InjOn (θ i) (Ico 0 1) ∧
        range (θ i) = {x : L | (x : M) ∈ D} ∧ u i < w i ∧ w i < u i + 1 ∧
        θ i (u i) = e a ∧ θ i (w i) = e b ∧
        ∃ hmem : ∀ t, F.chart (g i t) ∈ L, Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ i (w i + (2 * Int.fract t - 1) * (u i - w i)))
          (fun t => ⟨F.chart (g i t), hmem t⟩)) ∧
      Disjoint (θ false '' Ioo (u false) (w false)) (θ true '' Ioo (u true) (w true)) := by
  obtain ⟨ua, hua⟩ := (F.range_bank _ h.mem_start).ge ⟨heD, (e a).2⟩
  obtain ⟨ub, hub⟩ := (F.range_bank _ h.mem_start).ge ⟨heD', (e b).2⟩
  obtain ⟨A₀, rfl⟩ := Circle.exp_surjective ua
  obtain ⟨B₀, rfl⟩ := Circle.exp_surjective ub
  set fr := Int.fract ((A₀ - B₀) / (2 * π)) with hfr
  have hfr0 : 0 < fr := by
    refine (Int.fract_nonneg _).lt_of_ne fun g => hne (Subtype.ext ?_)
    obtain ⟨m, hm⟩ := Int.fract_eq_zero_iff.1 g.symm
    rw [← hua, ← hub, Circle.exp_eq_exp.2 ⟨m, ?_⟩]
    field_simp at hm
    linarith
  set η := 2 * π * min fr (1 - fr) with hη
  have hη0 : 0 < η := by
    have := Int.fract_lt_one ((A₀ - B₀) / (2 * π))
    have := lt_min hfr0 (show 0 < 1 - fr by linarith)
    positivity
  have hgap : ∀ m : ℤ, η ≤ |A₀ - B₀ - 2 * π * m| := fun m => by
    rw [show A₀ - B₀ - 2 * π * m = 2 * π * ((A₀ - B₀) / (2 * π) - m) by field_simp, abs_mul,
      abs_of_pos Real.two_pi_pos, hη, hfr, ← abs_sub_round_eq_min]
    exact mul_le_mul_of_nonneg_left (round_le _ m) Real.two_pi_pos.le
  obtain ⟨r, t₁, t₂, htrim, ht₁, ht₂, hlifta, hliftb⟩ :=
    exists_trimmed hS he h heD heD' hv hp (η := η / 4) (by linarith)
  obtain ⟨σ, φ, ψ, hσ, hφ2, hψ, hφ⟩ := hturn r t₁ t₂ htrim ht₁ ht₂
  choose hlt hφ hTmem hR using hφ
  have key := fun i => closure_of_angles he h hη0 hgap hua hub htrim ht₁ ht₂ hlifta hliftb hσ
    (hlt i) (hφ i) hψ (hTmem i)
  choose A B θ u w hA hB hA₀ hB₀ hAB himg hrest using key
  refine ⟨_, θ, u, w, fun i => ⟨hR i, hrest i⟩, ?_⟩
  have hpi := Real.pi_pos
  have hη' : η ≤ 2 * π := by
    have := min_le_left fr (1 - fr)
    have := Int.fract_lt_one ((A₀ - B₀) / (2 * π))
    nlinarith [min_le_left fr (1 - fr)]
  -- the lifts at the end agree and those at the start are a turn apart
  have hmod : ∀ {x y z : ℝ} {k : ℤ}, (∃ m : ℤ, x = z + m * (2 * π)) →
      (∃ m : ℤ, y = z + m * (2 * π)) → |x - y - k * (2 * π)| < η / 2 →
      x = y + k * (2 * π) := fun {x y z k} ⟨m, hm⟩ ⟨m', hm'⟩ hlt => by
    rw [hm, hm'] at hlt ⊢
    have h1 : |((m - m' - k : ℤ) : ℝ)| < 1 := by
      rw [show z + m * (2 * π) - (z + m' * (2 * π)) - k * (2 * π) =
        ((m - m' - k : ℤ) : ℝ) * (2 * π) by push_cast; ring, abs_mul,
        abs_of_pos Real.two_pi_pos] at hlt
      nlinarith
    have h0 : m - m' - k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
    rw [show m = m' + k by omega]
    push_cast
    ring
  have hBeq : B true = B false := by
    simpa using hmod (k := 0) (hB₀ true) (hB₀ false) (by
      have h1 := abs_lt.1 (hB true)
      have h2 := abs_lt.1 (hB false)
      rw [abs_lt]
      push_cast
      constructor <;> linarith)
  have hAeq : A true = A false + σ * (2 * π) := hmod (k := σ) (hA₀ true) (hA₀ false) (by
    have h1 := abs_lt.1 (hA true)
    have h2 := abs_lt.1 (hA false)
    rw [hφ2] at h1
    rw [abs_lt]
    constructor <;> linarith)
  -- so the inner angles are in one interval of length a turn
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
  obtain ⟨zx, hzx, ex⟩ := (himg false).le ⟨x, hx, rfl⟩
  obtain ⟨zy, hzy, ey⟩ := (himg true).le ⟨y, hy, rfl⟩
  have hxy' : (θ true y : M) = θ false x := congrArg Subtype.val hxy
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
    (F.injective_bank _ h.mem_start (ex.trans (hxy'.symm.trans ey.symm)))
  obtain ⟨n0, n1⟩ := abs_lt.1 (hAB false).2
  obtain ⟨n2, n3⟩ := abs_lt.1 (hAB true).2
  have hm0 : (zx - zy = m * (2 * π)) ∧ ((-(2 * π) < zx - zy ∧ zx - zy < 0) ∨
      (0 < zx - zy ∧ zx - zy < 2 * π)) := by
    refine ⟨by linarith, ?_⟩
    rcases hσ with rfl | rfl <;> push_cast at hAeq
    · rw [uIoo_of_le (show A false ≤ B false by linarith)] at hzx
      rw [uIoo_of_ge (show B true ≤ A true by linarith)] at hzy
      exact Or.inl ⟨by linarith [hzx.1, hzy.2], by linarith [hzx.2, hzy.1]⟩
    · rw [uIoo_of_ge (show B false ≤ A false by linarith)] at hzx
      rw [uIoo_of_le (show A true ≤ B true by linarith)] at hzy
      exact Or.inr ⟨by linarith [hzx.1, hzy.2], by linarith [hzx.2, hzy.1]⟩
  obtain ⟨he', hlo | hlo⟩ := hm0 <;> rw [he'] at hlo
  · have h1 : -1 < m ∧ m < 0 :=
      ⟨by exact_mod_cast (show (-1 : ℝ) < m by nlinarith [hlo.1]),
        by exact_mod_cast (show (m : ℝ) < 0 by nlinarith [hlo.2])⟩
    omega
  · have h1 : 0 < m ∧ m < 1 :=
      ⟨by exact_mod_cast (show (0 : ℝ) < m by nlinarith [hlo.1]),
        by exact_mod_cast (show (m : ℝ) < 1 by nlinarith [hlo.2])⟩
    omega

/-- **The circle of a level return.** A level return to a translate of its spot, closed by one of
the two arcs of the bottom circle, is homotopic in the level to a band line. -/
theorem exists_bandLine (hS : Port.HasPlaneCharts L) (he : Continuous e)
    (h : F.IsReturn (fun t => (e t : M)) a b c) (heD : (e a : M) ∈ D) (heD' : (e b : M) ∈ D)
    (hne : e a ≠ e b) (hinj : InjOn e (Ioo a b)) (hi : i ≠ 0) {d : ℤ}
    (hlevel : IsLevelThrough d i c a b) {p q : ℤ} (hv : c b = c a + (p + q * I)) (hp : 2 ≤ |p|) :
    ∃ g₁ : ℝ → ℂ, IsBandLine i d (p + q * I) g₁ ∧
      ∃ (θ : ℝ → L) (u w : ℝ), Continuous θ ∧ Periodic θ 1 ∧ InjOn θ (Ico 0 1) ∧
        range θ = {x : L | (x : M) ∈ D} ∧ u < w ∧ w < u + 1 ∧ θ u = e a ∧ θ w = e b ∧
        ∃ hmem : ∀ t, F.chart (g₁ t) ∈ L, Surface.LoopHomotopic
          (fun t => if Int.fract t ≤ 1 / 2 then e (a + 2 * Int.fract t * (b - a))
            else θ (w + (2 * Int.fract t - 1) * (u - w)))
          (fun t => ⟨F.chart (g₁ t), hmem t⟩) := by
  obtain ⟨g, ⟨g₁, hg₁, hhom⟩, θ, u, w, hθc, hθp, hθi, hθD, huw, hwu, hu, hw, hmem, hl⟩ :=
    h.exists_closure hS he heD heD' hne hinj hlevel hv hp
      (R := fun g => ∃ g₁, IsBandLine i d (p + q * I) g₁ ∧
        IsPeriodicHomotopy spots (p + q * I) g g₁) fun r t₁ t₂ htrim _ _ => by
      obtain ⟨σ, φ, ψ, hσ, hφψ, hlt, hφ, hψ, g₁, hg₁, hhom⟩ := htrim.exists_turn hi
      obtain ⟨G, hG, h0, h1, hper, hoff⟩ := id hhom
      exact ⟨σ, φ, ψ, hσ, hφψ, hlt, hφ, hψ, fun t => h0 t ▸ hoff 0 t, g₁, hg₁, hhom⟩
  exact ⟨g₁, hg₁, θ, u, w, hθc, hθp, hθi, hθD, huw, hwu, hu, hw,
    fun t => (F.chart_mem fun hs => hg₁.notMem t (spots_subset_barriers hi d hs)).1,
    hl.trans (F.loopHomotopic_chart hhom (fun _ => rfl) fun _ => rfl)⟩

end IsReturn

end LevelFrame

end Manifold3.SeifertIsotopy

end

/-
The degree of a saddle between two strands.
-/
import Canon.Models.FurtherTheorems.TangleMovie.SaddleValues
import Canon.Lemmas.Bordism.EulerContractible

/-!
# The degree of a saddle

The surface of the saddle that turns two vertical strands into two arches is contractible: it is
pushed into the part between the tops of the arches, and then into a graph over a square.

## Main results

* `FurtherTheorems.TangleMovie.contractibleSpace_surface_saddle`: the surface is contractible.
* `FurtherTheorems.TangleMovie.degreeShift_saddleCobordism`: the degree of the saddle.
-/

open Set
open scoped unitInterval

namespace FurtherTheorems.TangleMovie

/-- The time of the saddle is strictly increasing between `1/4` and `5/8`. -/
theorem strictMonoOn_saddleTime : StrictMonoOn Knot.saddleTime (Icc (1 / 4) (5 / 8)) := by
  intro t ht t' ht' h
  have hs : 0 < Knot.smoothStep (1 / 4) (7 / 16) t' := Real.smoothTransition.pos_of_pos
    (div_pos (by linarith [ht.1]) (by norm_num))
  have hs₁ := Knot.monotone_smoothStep (show (1 / 4 : ℝ) < 7 / 16 by norm_num) h.le
  have hs₂ := Knot.monotone_smoothStep (show (9 / 16 : ℝ) < 5 / 8 by norm_num) h.le
  have hlt : Knot.smoothStep (9 / 16) (5 / 8) t < 1 := Real.smoothTransition.lt_one_of_lt_one
    ((div_lt_one (by norm_num)).2 (by linarith [ht'.2]))
  have h0 := Knot.smoothStep_nonneg (1 / 4) (7 / 16) t
  have h1 := Knot.smoothStep_le_one (1 / 4) (7 / 16) t
  have h2 := Knot.smoothStep_le_one (9 / 16) (5 / 8) t'
  unfold Knot.saddleTime
  generalize Knot.smoothStep (1 / 4) (7 / 16) t = s₁ at *
  generalize Knot.smoothStep (1 / 4) (7 / 16) t' = s₁' at *
  generalize Knot.smoothStep (9 / 16) (5 / 8) t = s₂ at *
  generalize Knot.smoothStep (9 / 16) (5 / 8) t' = s₂' at *
  have hB : (11 / 16 + t / 2) * s₁ < (11 / 16 + t' / 2) * s₁' := by nlinarith [ht.1]
  have hB1 : (11 / 16 + t / 2) * s₁ < 1 := by nlinarith [ht.1, ht'.2]
  generalize (11 / 16 + t / 2) * s₁ = B at *
  generalize (11 / 16 + t' / 2) * s₁' = B' at *
  rcases h2.lt_or_eq with h3 | h3
  · nlinarith [mul_pos (sub_pos.2 hB) (sub_pos.2 h3), mul_nonneg (sub_nonneg.2 hs₂)
      (sub_nonneg.2 hB1.le)]
  · rw [h3]
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hB1)]

/-- The points of the surface of the saddle. -/
theorem mem_surface_saddle {p : (ℝ × ℝ × ℝ) × ℝ} : p ∈ saddleCobordism.surface ↔ p.1.2.1 = 0 ∧
    (p.1.1 - 1) ^ 2 = bandSq p.1.2.2 p.2 ∧ p.1.2.2 ∈ Icc (0 : ℝ) 2 ∧ p.2 ∈ Icc (0 : ℝ) 1 := by
  rw [TangleCobordism.surface, closure_openBox]
  constructor
  · rintro ⟨⟨hy, h⟩, ⟨-, -, hz⟩, ht⟩
    exact ⟨hy, (sub_eq_zero.1 h).symm, hz, ht⟩
  · rintro ⟨hy, h, hz, ht⟩
    have h1 := h.le.trans (bandSq_le _ _)
    exact ⟨⟨hy, sub_eq_zero.2 h.symm⟩, ⟨⟨by nlinarith, show _ ≤ (2 : ℝ) by nlinarith⟩,
      ⟨by rw [hy]; norm_num, by rw [hy]; norm_num⟩, hz⟩, ht⟩

/-- The height `z` on its way into the interval `[1/2, 3/2]` between the tops of the arches. -/
noncomputable def towards (s z : ℝ) : ℝ := (1 - s) * z + s * max (1 / 2) (min z (3 / 2))

theorem towards_of_sq_le {z : ℝ} (h : (z - 1) ^ 2 ≤ 1 / 4) (s : ℝ) : towards s z = z := by
  rw [towards, min_eq_left (by nlinarith), max_eq_right (by nlinarith)]
  ring

/-- On the way the surface is not left. -/
theorem bandSq_towards_nonneg {s z t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 0 ≤ bandSq z t) :
    0 ≤ bandSq (towards s z) t := by
  rcases le_total ((z - 1) ^ 2) (1 / 4) with h1 | h1
  · rwa [towards_of_sq_le h1]
  · have h2 : 1 / 4 ≤ (towards s z - 1) ^ 2 := by
      rcases le_total z 1 with h2 | h2
      · have h3 : towards s z ≤ 1 / 2 := by
          rw [towards, min_eq_left (by linarith), max_eq_left (by nlinarith)]
          nlinarith [hs.1, hs.2]
        nlinarith
      · have h3 : 3 / 2 ≤ towards s z := by
          rw [towards, min_eq_right (by nlinarith), max_eq_right (by norm_num)]
          nlinarith [hs.1, hs.2]
        nlinarith
    rcases h2.lt_or_eq with h3 | h3
    · exact (bandSq_pos_of_lt h3 t).le
    · have h4 := Knot.saddleTime_le_one t
      rw [bandSq_of_sq_le (by linarith), ← h3]
      linarith

theorem towards_one_mem (z : ℝ) : (towards 1 z - 1) ^ 2 ≤ 1 / 4 := by
  have h1 : (1 / 2 : ℝ) ≤ towards 1 z := by simp [towards]
  have h2 : towards 1 z ≤ 3 / 2 := by
    rw [towards, sub_self, zero_mul, zero_add, one_mul]
    exact max_le (by norm_num) (min_le_right _ _)
  nlinarith

/-- The surface is pushed into the part between the tops of the arches. -/
theorem exists_homotopic_push : ∃ r : C(saddleCobordism.surface, saddleCobordism.surface),
    (ContinuousMap.id _).Homotopic r ∧ ∀ p, ((r p).1.1.2.2 - 1) ^ 2 ≤ 1 / 4 := by
  let b (q : I × saddleCobordism.surface) : ℝ := bandSq (towards q.1 q.2.1.1.2.2) q.2.1.2
  have hz : Continuous fun q : I × saddleCobordism.surface => towards q.1 q.2.1.1.2.2 := by
    unfold towards
    fun_prop
  have hb : Continuous b := contDiff_bandSq.continuous.comp (hz.prodMk (by fun_prop))
  have hb0 : ∀ q, 0 ≤ b q := fun q => bandSq_towards_nonneg q.1.2 (by
    rw [← (mem_surface_saddle.1 q.2.2).2.1]
    exact sq_nonneg _)
  have hm (q : I × saddleCobordism.surface) : towards q.1 q.2.1.1.2.2 ∈ Icc (0 : ℝ) 2 := by
    obtain ⟨-, -, hz, -⟩ := mem_surface_saddle.1 q.2.2
    refine convex_Icc (𝕜 := ℝ) 0 2 hz (y := max (1 / 2) (min q.2.1.1.2.2 (3 / 2)))
      ⟨le_max_of_le_left (by norm_num), max_le (by norm_num) (min_le_of_left_le hz.2)⟩
      (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)
  let F : C(I × saddleCobordism.surface, saddleCobordism.surface) :=
    { toFun q := ⟨((if 1 ≤ q.2.1.1.1 then 1 + √(b q) else 1 - √(b q), 0, towards q.1 q.2.1.1.2.2),
        q.2.1.2), by
          obtain ⟨-, -, -, ht⟩ := mem_surface_saddle.1 q.2.2
          refine mem_surface_saddle.2 ⟨rfl, ?_, hm q, ht⟩
          show (ite _ _ _ - 1) ^ 2 = b q
          have h := Real.sq_sqrt (hb0 q)
          split_ifs <;> linear_combination h⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (((Continuous.if_le (by fun_prop) (by fun_prop) (by fun_prop)
          (by fun_prop) fun q hq => ?_).prodMk (continuous_const.prodMk hz)).prodMk (by fun_prop)) _
        obtain ⟨-, h, -, -⟩ := mem_surface_saddle.1 q.2.2
        rw [← hq, sub_self, zero_pow two_ne_zero] at h
        have h1 : (q.2.1.1.2.2 - 1) ^ 2 ≤ 1 / 4 := by
          by_contra hcon
          exact (bandSq_pos_of_lt (not_le.1 hcon) q.2.1.2).ne h
        have h2 : b q = 0 := by
          show bandSq (towards _ _) _ = 0
          rw [towards_of_sq_le h1, h]
        rw [h2, Real.sqrt_zero]
        norm_num }
  refine ⟨⟨fun p => F (1, p), by fun_prop⟩, ⟨⟨F, fun p => ?_, fun p => rfl⟩⟩,
    fun p => towards_one_mem _⟩
  obtain ⟨hy, h, -, -⟩ := mem_surface_saddle.1 p.2
  have h1 : towards ((0 : I) : ℝ) p.1.1.2.2 = p.1.1.2.2 := by simp [towards]
  have h2 : √(b (0, p)) = |p.1.1.1 - 1| := by
    rw [← Real.sqrt_sq_eq_abs, h]
    show √(bandSq (towards _ _) _) = _
    rw [h1]
  refine Subtype.ext (Prod.ext (Prod.ext ?_ (Prod.ext hy.symm h1)) rfl)
  show ite _ _ _ = p.1.1.1
  rw [h2]
  split_ifs with h3
  · rw [abs_of_nonneg (sub_nonneg.2 h3)]
    ring
  · rw [abs_of_neg (sub_neg.2 (not_le.1 h3))]
    ring

theorem bandSq_clamp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (z t : ℝ) :
    bandSq z ((1 - s) * t + s * max (1 / 4) (min t (5 / 8))) = bandSq z t := by
  have key : Knot.saddleTime ((1 - s) * t + s * max (1 / 4) (min t (5 / 8))) =
      Knot.saddleTime t := by
    rcases le_total t (1 / 4) with h | h
    · rw [min_eq_left (by linarith), max_eq_left h, Knot.saddleTime_of_le h,
        Knot.saddleTime_of_le (by nlinarith [hs.1, hs.2])]
    rcases le_total t (5 / 8) with h' | h'
    · rw [min_eq_left h', max_eq_right h]
      congr 1
      ring
    · rw [min_eq_right h', max_eq_right (by norm_num), Knot.saddleTime_of_ge h',
        Knot.saddleTime_of_ge (by nlinarith [hs.1, hs.2])]
  rw [bandSq, bandSq, key]

/-- The surface is pushed along the time into the part between the times `1/4` and `5/8`. -/
theorem exists_homotopic_clamp : ∃ r : C(saddleCobordism.surface, saddleCobordism.surface),
    (ContinuousMap.id _).Homotopic r ∧ (∀ p, (r p).1.1 = p.1.1) ∧
      ∀ p, (r p).1.2 ∈ Icc (1 / 4 : ℝ) (5 / 8) := by
  let F : C(I × saddleCobordism.surface, saddleCobordism.surface) :=
    { toFun q := ⟨(q.2.1.1, (1 - q.1) * q.2.1.2 + q.1 * max (1 / 4) (min q.2.1.2 (5 / 8))), by
          obtain ⟨hy, h, hz, ht⟩ := mem_surface_saddle.1 q.2.2
          exact mem_surface_saddle.2 ⟨hy, h.trans (bandSq_clamp q.1.2 _ _).symm, hz,
            convex_Icc (𝕜 := ℝ) 0 1 ht (y := max (1 / 4) (min q.2.1.2 (5 / 8)))
              ⟨le_max_of_le_left (by norm_num), max_le (by norm_num) (min_le_of_left_le ht.2)⟩
              (sub_nonneg.2 q.1.2.2) q.1.2.1 (sub_add_cancel _ _)⟩⟩
      continuous_toFun := by fun_prop }
  refine ⟨⟨fun p => F (1, p), by fun_prop⟩, ⟨⟨F, fun p => ?_, fun p => rfl⟩⟩, fun p => rfl,
    fun p => ?_⟩
  · refine Subtype.ext (Prod.ext rfl ?_)
    show (1 - ((0 : I) : ℝ)) * p.1.2 + ((0 : I) : ℝ) * _ = p.1.2
    rw [Icc.coe_zero]
    ring
  · show (1 - ((1 : I) : ℝ)) * p.1.2 + ((1 : I) : ℝ) * _ ∈ _
    rw [Icc.coe_one, sub_self, zero_mul, zero_add, one_mul]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

/-- The part of the surface that is a graph over a square. -/
def saddleSquare : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  saddleCobordism.surface ∩ ({p | (p.1.2.2 - 1) ^ 2 ≤ 1 / 4} ∩ {p | p.2 ∈ Icc (1 / 4 : ℝ) (5 / 8)})

theorem contractibleSpace_saddleSquare : ContractibleSpace saddleSquare := by
  let Q : Set (ℝ × ℝ) := Icc (1 / 2) (3 / 2) ×ˢ Icc (1 / 2) (3 / 2)
  have hQ : ContractibleSpace Q := ((convex_Icc _ _).prod (convex_Icc _ _)).contractibleSpace
    ⟨(1, 1), by norm_num [Q]⟩
  have hc : IsCompact saddleSquare := by
    refine IsCompact.inter_right ?_ ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_Icc.preimage continuous_snd))
    rw [TangleCobordism.surface, closure_openBox]
    exact ((isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod isCompact_Icc).inter_left
      saddleCobordism.isClosed'
  have hI : ∀ {x : ℝ}, (x - 1) ^ 2 ≤ 1 / 4 ↔ x ∈ Icc (1 / 2 : ℝ) (3 / 2) := fun {x} =>
    ⟨fun h => ⟨by nlinarith, by nlinarith⟩, fun h => by nlinarith [h.1, h.2]⟩
  let f (p : saddleSquare) : Q := ⟨(p.1.1.1, p.1.1.2.2),
    hI.1 ((mem_surface_saddle.1 p.2.1).2.1.le.trans (bandSq_le _ _)), hI.1 p.2.2.1⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨p, hp, hz, ht⟩ ⟨q, hq, _, ht'⟩ h
      obtain ⟨hy, hx, -, -⟩ := mem_surface_saddle.1 hp
      obtain ⟨hy', hx', -, -⟩ := mem_surface_saddle.1 hq
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
      change p.1.1 = q.1.1 at h1
      change p.1.2.2 = q.1.2.2 at h2
      have hz' : (p.1.2.2 - 1) ^ 2 ≤ 3 / 8 := (show _ ≤ (1 / 4 : ℝ) from hz).trans (by norm_num)
      rw [bandSq_of_sq_le hz'] at hx
      rw [← h1, ← h2, hx, bandSq_of_sq_le hz'] at hx'
      have h3 : Knot.saddleTime p.2 = Knot.saddleTime q.2 :=
        mul_right_cancel₀ (show 4 - (p.1.2.2 - 1) ^ 2 ≠ 0 by linarith) (by linarith)
      exact Subtype.ext (Prod.ext (Prod.ext h1 (Prod.ext (hy.trans hy'.symm) h2))
        (strictMonoOn_saddleTime.injOn ht ht' h3))
    · rintro ⟨⟨x, z⟩, hx, hz⟩
      replace hx := hI.2 hx
      replace hz := hI.2 hz
      change (x - 1) ^ 2 ≤ 1 / 4 at hx
      change (z - 1) ^ 2 ≤ 1 / 4 at hz
      obtain ⟨t, ht, h⟩ := intermediate_value_Icc (show (1 / 4 : ℝ) ≤ 5 / 8 by norm_num)
        Knot.contDiff_saddleTime.continuous.continuousOn
        (show 15 * (1 / 4 - (x - 1) ^ 2) / (4 - (z - 1) ^ 2) ∈
            Icc (Knot.saddleTime (1 / 4)) (Knot.saddleTime (5 / 8)) by
          rw [Knot.saddleTime_of_le le_rfl, Knot.saddleTime_of_ge le_rfl]
          exact ⟨div_nonneg (by linarith) (by linarith),
            (div_le_one (by linarith)).2 (by nlinarith [sq_nonneg (x - 1)])⟩)
      rw [eq_div_iff (by linarith)] at h
      have hz' := hI.1 hz
      refine ⟨⟨((x, 0, z), t), mem_surface_saddle.2 ⟨rfl, ?_, ⟨by linarith [hz'.1],
        by linarith [hz'.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩, hz, ht⟩, rfl⟩
      show (x - 1) ^ 2 = bandSq z t
      rw [bandSq_of_sq_le (by linarith)]
      linarith
  have := isCompact_iff_compactSpace.1 hc
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    (show Continuous f by fun_prop)).contractibleSpace

/-- The surface of the saddle is contractible. -/
theorem contractibleSpace_surface_saddle : ContractibleSpace saddleCobordism.surface := by
  obtain ⟨r₁, h₁, h₁'⟩ := exists_homotopic_push
  obtain ⟨r₂, h₂, h₂', h₂''⟩ := exists_homotopic_clamp
  rw [contractible_iff_id_nullhomotopic]
  have := contractibleSpace_saddleSquare
  let r : C(saddleCobordism.surface, saddleSquare) :=
    ⟨fun p => ⟨(r₂ (r₁ p)).1, (r₂ (r₁ p)).2,
      (congrArg (fun x : ℝ × ℝ × ℝ => (x.2.2 - 1) ^ 2) (h₂' (r₁ p))).trans_le (h₁' p), h₂'' _⟩,
      by fun_prop⟩
  let i : C(saddleSquare, saddleCobordism.surface) := ⟨fun p => ⟨p.1, p.2.1⟩, by fun_prop⟩
  obtain ⟨p, hp⟩ := ((id_nullhomotopic saddleSquare).comp_left r).comp_right i
  exact ⟨p, (h₂.comp h₁).trans hp⟩

/-- The degree of the saddle. -/
theorem degreeShift_saddleCobordism (n : ℕ) : saddleCobordism.degreeShift n = 1 - n := by
  have := contractibleSpace_surface_saddle
  rw [TangleCobordism.degreeShift, BordismB.eulerCharacteristic_eq_one_of_contractibleSpace]
  push_cast
  ring

end FurtherTheorems.TangleMovie

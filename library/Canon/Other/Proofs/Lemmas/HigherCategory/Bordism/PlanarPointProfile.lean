import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.CutPattern
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarProfile

/-!
# Planar profiles at points

A family of functions cut by increasing ends is a planar profile for thin intervals round the
centres of the standard ones. The margin, an explicit half clearance, is the greatest width used;
it depends continuously on the parameter and only on the member there. The pattern is the same at
all parameters.

## Main definitions

* `Canon.Bordism.PointProfile`: families of functions cut by increasing ends.
* `Canon.Bordism.PointProfile.margin`: the margin.
* `Canon.Bordism.PointProfile.profile`: the planar profile of a width up to the margin.

## Main results

* `Canon.Bordism.PointProfile.pattern_eq`: the pattern does not depend on the parameter.
-/

open CategoryTheory Set Filter Topology

namespace Canon.Bordism

variable {a b l : ℕ} {c d : SimplexCategory}

/-- A family of functions of the time, each cut by increasing ends. -/
@[ext]
structure PointProfile (a b l : ℕ) where
  /-- The ends. -/
  ends : C(TopologicalSimplex l, Fin (2 * a + 2) → ℝ)
  /-- The functions. -/
  fn : ℝ × TopologicalSimplex l → ℝ
  smooth : IsSmoothAlongFibres fn univ
  slice : ∀ s, IsCutSlice b (ends s) fun t ↦ fn (t, s)

/-- The intervals of the standard length shrunk to the half-length `ε` round their centres. -/
noncomputable def thinLevels (b : ℕ) (ε : C(TopologicalSimplex l, ℝ)) (h : ∀ s, 0 < ε s) :
    IntervalFamily b l where
  lo p s := cutLevel b p - ε s
  hi p s := cutLevel b p + ε s
  continuous_lo _ := continuous_const.sub ε.continuous
  continuous_hi _ := continuous_const.add ε.continuous
  lo_lt_hi p s := by linarith [h s]
  monotone_lo s _ _ hp := sub_le_sub_right (monotone_cutLevel b hp) _
  monotone_hi s _ _ hp := add_le_add_left (monotone_cutLevel b hp) _ |>.trans_eq rfl

/-- The clearance at the point `w` of the hull and of the `i`-th interval from the `p`-th
centre. -/
noncomputable def cutClearance (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ)
    (y : ℝ × Fin (b + 1) × Fin (a + 1)) : ℝ :=
  min (max |q ((1 - y.1) * e 0 + y.1 * e (Fin.last _)) - cutLevel b y.2.1|
      |deriv q ((1 - y.1) * e 0 + y.1 * e (Fin.last _))|)
    |q ((1 - y.1) * e (IntervalFamily.leftNode y.2.2) +
      y.1 * e (IntervalFamily.rightNode y.2.2)) - cutLevel b y.2.1|

/-- The margin of a function cut by ends: the smaller of half a standard interval and half the
least clearance. -/
noncomputable def cutMargin (b : ℕ) (e : Fin (2 * a + 2) → ℝ) (q : ℝ → ℝ) : ℝ :=
  min (cutHalf b) (sInf (cutClearance b e q '' Icc 0 1 ×ˢ univ) / 2)

theorem exists_mem_Icc_eq {x y t : ℝ} (h : x < y) (ht : t ∈ Icc x y) :
    ∃ w ∈ Icc (0 : ℝ) 1, (1 - w) * x + w * y = t := by
  have h' := sub_pos.2 h
  refine ⟨(t - x) / (y - x), ⟨div_nonneg (sub_nonneg.2 ht.1) h'.le,
    (div_le_one h').2 (by linarith [ht.2])⟩, ?_⟩
  field_simp
  ring

namespace PointProfile

variable (x : PointProfile a b l)

theorem continuous_fn : Continuous x.fn := continuousOn_univ.1 x.smooth.continuousOn

theorem continuous_deriv :
    Continuous fun y : ℝ × TopologicalSimplex l ↦ deriv (fun t ↦ x.fn (t, y.2)) y.1 := by
  have h : Continuous fun y ↦ fibreDeriv x.fn y (1 : ℝ) :=
    (continuous_eval_const (1 : ℝ)).comp
      (continuousOn_univ.1 (x.smooth.fibreDeriv isOpen_univ).continuousOn)
  exact h.congr fun y ↦ rfl

theorem isRegularOn : IsRegularOn (fun y : ℝ × TopologicalSimplex l ↦
      knotFunction b (x.ends y.2) (fun t ↦ x.fn (t, y.2)) y.1)
    (fun s ↦ x.ends s 0) (fun s ↦ x.ends s (Fin.last _)) := by
  have hq := x.continuous_fn
  have hq' := x.continuous_deriv
  have he := x.ends.continuous
  have hf : ∀ z, Continuous fun y : ℝ × TopologicalSimplex l ↦
      knotFactor b (x.ends y.2) (fun t ↦ x.fn (t, y.2)) z y.1 := by
    rintro (p | i) <;> simp only [knotFactor, innerEnd] <;> fun_prop
  refine ⟨by fun_prop, by fun_prop, fun s ↦ (x.slice s).strictMono (Fin.lt_def.2 (by simp)),
    continuous_finsetProd _ fun z _ ↦ hf z,
    fun s t ↦ ((x.slice s).hasDerivAt_knotFunction t).differentiableAt, ?_,
    fun s ↦ (x.slice s).knotFunction_simple.1, fun s ↦ (x.slice s).knotFunction_simple.2.1,
    fun s ↦ (x.slice s).knotFunction_simple.2.2⟩
  refine (show Continuous fun y : ℝ × TopologicalSimplex l ↦
      ∑ z, (∏ z' ∈ Finset.univ.erase z, knotFactor b (x.ends y.2) (fun t ↦ x.fn (t, y.2)) z' y.1) *
        Sum.elim (fun _ ↦ deriv (fun t ↦ x.fn (t, y.2)) y.1) (fun _ ↦ 1) z from
    continuous_finsetSum _ fun z _ ↦ (continuous_finsetProd _ fun z' _ ↦ hf z').mul
      (by rcases z with p | i; exacts [hq', continuous_const])).congr fun y ↦ ?_
  exact ((x.slice y.2).hasDerivAt_knotFunction y.1).deriv.symm

theorem preconnectedSpace_simplex (l : ℕ) : PreconnectedSpace (TopologicalSimplex l) :=
  isPreconnected_iff_preconnectedSpace.1 (convex_stdSimplex ℝ (Fin (l + 1))).isPreconnected

/-- The pattern of the member at a parameter. -/
noncomputable def pattern (s : TopologicalSimplex l) : CutPattern a b :=
  cutPattern b (x.ends s) fun t ↦ x.fn (t, s)

theorem num_eq (s s' : TopologicalSimplex l) : (x.pattern s).num = (x.pattern s').num := by
  have := preconnectedSpace_simplex l
  exact congrArg (· - 2) (x.isRegularOn.ncard_knotSet_eq s s')

/-- The knots of the member at a parameter, counted as at the parameter `s₀`. -/
noncomputable def knots (N : ℕ) (s : TopologicalSimplex l) : Fin (N + 2) → ℝ :=
  cutKnot b (x.ends s) (fun t ↦ x.fn (t, s)) N

theorem knots_spec {N : ℕ} {s₀ : TopologicalSimplex l} (hN : N = (x.pattern s₀).num)
    (s : TopologicalSimplex l) :
    StrictMono (x.knots N s) ∧ range (x.knots N s) = cutKnots b (x.ends s) (fun t ↦ x.fn (t, s)) ∧
      x.knots N s 0 = x.ends s 0 ∧ x.knots N s (Fin.last _) = x.ends s (Fin.last _) := by
  obtain rfl : N = (x.pattern s).num := hN.trans (x.num_eq s₀ s)
  exact (x.slice s).cutKnot_spec.2

theorem continuous_knots {N : ℕ} {s₀ : TopologicalSimplex l} (hN : N = (x.pattern s₀).num) :
    Continuous (x.knots N) :=
  x.isRegularOn.continuous_knot fun s ↦ by
    obtain rfl : N = (x.pattern s).num := hN.trans (x.num_eq s₀ s)
    exact (x.slice s).cutKnot_spec.1

/-- The pattern does not depend on the parameter. -/
theorem pattern_eq (s₀ s : TopologicalSimplex l) : x.pattern s = x.pattern s₀ := by
  have := preconnectedSpace_simplex l
  obtain ⟨N, hN⟩ : ∃ N, N = (x.pattern s₀).num := ⟨_, rfl⟩
  have hat : ∀ s, x.pattern s = cutPatternAt b (x.ends s) (fun t ↦ x.fn (t, s)) N := fun s ↦ by
    rw [hN.trans (x.num_eq s₀ s)]; rfl
  have hc := x.continuous_knots hN
  have hq := x.continuous_fn
  have he := x.ends.continuous
  have hnode : ∀ i, IsLocallyConstant fun s ↦ Function.invFun (x.knots N s) (x.ends s i) :=
    fun i ↦ (IsLocallyConstant.iff_eventually_eq _).2 fun s₁ ↦ by
      have hk : ∀ s, x.knots N s (Function.invFun (x.knots N s) (x.ends s i)) = x.ends s i :=
        fun s ↦ Function.invFun_eq ((x.knots_spec hN s).2.1.symm.subset
          ((x.slice s).end_mem_cutKnots i))
      set k₀ := Function.invFun (x.knots N s₁) (x.ends s₁ i)
      have : ∀ᶠ s in 𝓝 s₁, ∀ k, k ≠ k₀ → x.knots N s k ≠ x.ends s i :=
        eventually_all.2 fun k ↦ by
          by_cases hkk : k = k₀
          · exact .of_forall fun _ h ↦ absurd hkk h
          · have hne : x.knots N s₁ k ≠ x.ends s₁ i := fun e ↦
              hkk ((x.knots_spec hN s₁).1.injective (e.trans (hk s₁).symm))
            exact ((isOpen_ne_fun ((continuous_apply k).comp hc)
              ((continuous_apply i).comp he)).eventually_mem hne).mono fun _ h _ ↦ h
      exact this.mono fun s hs ↦ by_contra fun hne ↦ hs _ hne (hk s)
  have habove : ∀ p (k : Fin (N + 1)) s,
      (cutLevel b p < x.fn ((x.knots N s k.castSucc + x.knots N s k.succ) / 2, s)) ↔
      cutLevel b p < x.fn ((x.knots N s₀ k.castSucc + x.knots N s₀ k.succ) / 2, s₀) := by
    intro p k s
    have hne : ∀ s, x.fn ((x.knots N s k.castSucc + x.knots N s k.succ) / 2, s) ≠ cutLevel b p :=
      fun s ↦ (x.slice s).level_ne_of_mem_Ioo (x.knots_spec hN s).1 (x.knots_spec hN s).2.1
        (k := k) (by
          have := (x.knots_spec hN s).1 (Fin.castSucc_lt_succ (i := k))
          constructor <;> linarith) p
    have hg : Continuous fun s ↦
        x.fn ((x.knots N s k.castSucc + x.knots N s k.succ) / 2, s) := by fun_prop
    have key : ∀ s s', cutLevel b p < x.fn ((x.knots N s k.castSucc + x.knots N s k.succ) / 2, s) →
        cutLevel b p < x.fn ((x.knots N s' k.castSucc + x.knots N s' k.succ) / 2, s') := by
      intro s s' h
      by_contra h'
      obtain ⟨u, hu⟩ := intermediate_value_univ₂ (a := s') (b := s) hg
        (continuous_const (y := cutLevel b p)) (not_lt.1 h') h.le
      exact hne u hu
    exact ⟨key s s₀, key s₀ s⟩
  rw [hat, hat]
  exact congrArg₂ (CutPattern.mk N) (funext fun i ↦ (hnode i).apply_eq_of_preconnectedSpace s s₀)
    (funext fun p ↦ funext fun k ↦ propext (habove p k s))

theorem continuous_cutClearance : Continuous fun z : TopologicalSimplex l ×
    (ℝ × Fin (b + 1) × Fin (a + 1)) ↦
      cutClearance b (x.ends z.1) (fun t ↦ x.fn (t, z.1)) z.2 := by
  have key : Continuous fun z : (TopologicalSimplex l × ℝ) × (Fin (b + 1) × Fin (a + 1)) ↦
      cutClearance b (x.ends z.1.1) (fun t ↦ x.fn (t, z.1.1)) (z.1.2, z.2) := by
    refine continuous_prod_of_discrete_right.2 fun y ↦ ?_
    have hq := x.continuous_fn
    have hq' := x.continuous_deriv
    have he := x.ends.continuous
    simp only [cutClearance]
    refine Continuous.min (Continuous.max (by fun_prop) (Continuous.abs ?_)) (by fun_prop)
    exact hq'.comp (show Continuous fun z : TopologicalSimplex l × ℝ ↦
      ((1 - z.2) * x.ends z.1 0 + z.2 * x.ends z.1 (Fin.last _), z.1) by fun_prop)
  exact key.comp ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd))

/-- The margin of a family. -/
noncomputable def margin : C(TopologicalSimplex l, ℝ) where
  toFun s := cutMargin b (x.ends s) fun t ↦ x.fn (t, s)
  continuous_toFun := continuous_const.min
    (((isCompact_Icc.prod isCompact_univ).continuous_sInf (f := fun s y ↦
      cutClearance b (x.ends s) (fun t ↦ x.fn (t, s)) y) x.continuous_cutClearance).div_const 2)

theorem margin_spec (s : TopologicalSimplex l) : 0 < x.margin s ∧ x.margin s ≤ cutHalf b ∧
    ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set (Fin (b + 1) × Fin (a + 1))),
      2 * x.margin s ≤ cutClearance b (x.ends s) (fun t ↦ x.fn (t, s)) y := by
  set K := Icc (0 : ℝ) 1 ×ˢ (univ : Set (Fin (b + 1) × Fin (a + 1)))
  set g := cutClearance b (x.ends s) (fun t ↦ x.fn (t, s))
  have hK : IsCompact (g '' K) := (isCompact_Icc.prod isCompact_univ).image
    (x.continuous_cutClearance.comp (Continuous.prodMk_right s))
  have hne : (g '' K).Nonempty := ⟨g (0, 0, 0), mem_image_of_mem g ⟨by simp, trivial⟩⟩
  have hm := hK.sInf_mem hne
  have hle : ∀ y ∈ K, sInf (g '' K) ≤ g y := fun y hy ↦
    csInf_le hK.bddBelow (mem_image_of_mem g hy)
  have h0 : 0 < sInf (g '' K) := by
    obtain ⟨⟨w, p, i⟩, ⟨hw, -⟩, e⟩ := hm
    rw [← e]
    have hs := x.slice s
    have hseg : ∀ {u v : ℝ}, u ≤ v → (1 - w) * u + w * v ∈ Icc u v := fun huv ↦
      ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
    refine lt_min ?_ (abs_pos.2 (sub_ne_zero.2 (hs.level_ne (hseg (hs.strictMono.monotone
      (Fin.le_def.2 (Nat.le_succ _)))) p)))
    by_cases h : x.fn ((1 - w) * x.ends s 0 + w * x.ends s (Fin.last _), s) = cutLevel b p
    · exact lt_max_of_lt_right (abs_pos.2 (hs.regular _
        (hseg (hs.strictMono.monotone (Fin.zero_le _))) p h))
    · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 h))
  refine ⟨lt_min (cutHalf_pos b) (by positivity), min_le_left _ _, fun y hy ↦ ?_⟩
  have : x.margin s ≤ sInf (g '' K) / 2 := min_le_right _ _
  linarith [hle y hy]

/-- The intervals between the ends of the pairs. -/
def intervals : IntervalFamily a l where
  lo i s := x.ends s (IntervalFamily.leftNode i)
  hi i s := x.ends s (IntervalFamily.rightNode i)
  continuous_lo _ := (continuous_apply _).comp x.ends.continuous
  continuous_hi _ := (continuous_apply _).comp x.ends.continuous
  lo_lt_hi _ s := (x.slice s).strictMono (Fin.lt_def.2 (Nat.lt_succ_self _))
  monotone_lo s _ _ h := (x.slice s).strictMono.monotone (Nat.mul_le_mul_left 2 h)
  monotone_hi s _ _ h :=
    (x.slice s).strictMono.monotone (Nat.succ_le_succ (Nat.mul_le_mul_left 2 h))

/-- The planar profile of a width up to the margin. -/
noncomputable def profile (ε : C(TopologicalSimplex l, ℝ)) (h₀ : ∀ s, 0 < ε s)
    (h₁ : ∀ s, ε s ≤ x.margin s) : PlanarProfile x.intervals (thinLevels b ε h₀) where
  width := ε
  fn := x.fn
  width_pos := h₀
  smooth := x.smooth
  regular s t ht p t' ht' h := by
    have he0 : IntervalFamily.leftNode (0 : Fin (a + 1)) = (0 : Fin (2 * a + 2)) := rfl
    have hel : IntervalFamily.rightNode (Fin.last a) = Fin.last (2 * a + 1) := rfl
    simp only [intervals, he0, hel] at ht
    obtain ⟨w, hw, rfl⟩ := exists_mem_Icc_eq ((x.slice s).strictMono (Fin.lt_def.2 (by simp))) ht
    have hcl := ((x.margin_spec s).2.2 (w, p, 0) ⟨hw, trivial⟩).trans (min_le_left _ _)
    intro hd
    have hd' : |deriv (fun u ↦ x.fn (u, s)) ((1 - w) * x.ends s 0 + w * x.ends s
        (Fin.last _))| = 0 :=
      by rw [hd, abs_zero]
    simp only [thinLevels] at ht'
    rw [hd', max_eq_left (abs_nonneg _)] at hcl
    have := abs_sub_lt_iff.1 h
    rcases abs_cases (x.fn ((1 - w) * x.ends s 0 + w * x.ends s (Fin.last _), s) - cutLevel b p)
      with h' | h' <;> linarith [h₁ s, ht'.1, ht'.2, this.1, this.2, h₀ s]
  side s i := by
    refine ((x.slice s).side i).imp (fun H t ht ↦ ?_) fun H t ht ↦ ?_
    · obtain ⟨w, hw, rfl⟩ := exists_mem_Icc_eq (x.intervals.lo_lt_hi i s) ht
      have hcl := ((x.margin_spec s).2.2 (w, Fin.last b, i) ⟨hw, trivial⟩).trans (min_le_right _ _)
      have hpos := H _ ht (Fin.last b)
      simp only [intervals, thinLevels] at hcl hpos ⊢
      rw [abs_of_pos (sub_pos.2 hpos)] at hcl
      linarith [h₁ s]
    · obtain ⟨w, hw, rfl⟩ := exists_mem_Icc_eq (x.intervals.lo_lt_hi i s) ht
      have hcl := ((x.margin_spec s).2.2 (w, 0, i) ⟨hw, trivial⟩).trans (min_le_right _ _)
      have hneg := H _ ht 0
      simp only [intervals, thinLevels] at hcl hneg ⊢
      rw [abs_of_neg (sub_neg.2 hneg)] at hcl
      linarith [h₁ s]

/-- Pulling a family back along a map of simplices. -/
noncomputable def reindex (x : PointProfile a b d.len) (f : c ⟶ d) : PointProfile a b c.len where
  ends := x.ends.comp (TopologicalSimplex.map f)
  fn y := x.fn (y.1, TopologicalSimplex.map f y.2)
  smooth := (x.smooth.pullback (TopologicalSimplex.map f).continuous).mono (subset_univ _)
  slice s := x.slice (TopologicalSimplex.map f s)

end PointProfile

end Canon.Bordism

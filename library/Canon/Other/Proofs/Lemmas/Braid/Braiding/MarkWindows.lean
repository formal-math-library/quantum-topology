import Canon.Other.Proofs.Lemmas.Braid.Braiding.Heights
import Canon.Other.Proofs.Lemmas.Knot.CircleParameters
import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.SmallTilt

/-!
# Windows about marked parameters of a link

A window about a parameter of a link consists of the parameters on the same component near it
round the circle. Small enough windows about the two visits of transversal crossings are
disjoint, see these crossings alone, and keep the angular momentum and the heights. A link stays
a link under small tilts along functions.

## Main definitions

* `Canon.Braiding.paramWindow`: the window about a parameter of a link.

## Main results

* `Canon.Braiding.exists_window_radius`
* `Canon.Braiding.eventually_exists_link_tilted`
-/

noncomputable section

open scoped Topology ContDiff
open Set Filter Function

namespace Canon.Braiding

open CircleParam

variable {n : ℕ}

/-- The parameters on the component of `x` within `δ` of it round the circle. -/
def paramWindow (x : Fin n × ℝ) (δ : ℝ) : Set (Fin n × ℝ) :=
  {y | y.1 = x.1 ∧ ∃ k : ℤ, |y.2 - x.2 - k| < δ}

/-- The parameter moved into `[0, 1)` by a whole number of turns. -/
def reduceParam (x : Fin n × ℝ) : Fin n × ℝ := (x.1, Int.fract x.2)

/-- A reduced parameter is reduced. -/
theorem reduceParam_mem (x : Fin n × ℝ) : (reduceParam x).2 ∈ Ico (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- Parameters in `[0, 1)` are their own reductions. -/
theorem reduceParam_of_mem {x : Fin n × ℝ} (h : x.2 ∈ Ico (0 : ℝ) 1) : reduceParam x = x :=
  Prod.ext rfl (Int.fract_eq_self.2 h)

/-- Parameters have one reduction exactly when they agree round the circle of one component. -/
theorem reduceParam_eq_iff {x y : Fin n × ℝ} :
    reduceParam x = reduceParam y ↔ x.1 = y.1 ∧ ∃ k : ℤ, x.2 - y.2 = k := by
  rw [reduceParam, reduceParam, Prod.mk_inj, Int.fract_eq_fract]

/-- Periodic functions on the components take one value at parameters with one reduction. -/
theorem apply_eq_of_reduceParam {X : Type*} {g : Fin n → ℝ → X} (hg : ∀ i, Periodic (g i) 1)
    {x y : Fin n × ℝ} (h : reduceParam x = reduceParam y) : g x.1 x.2 = g y.1 y.2 := by
  obtain ⟨hi, k, hk⟩ := reduceParam_eq_iff.1 h
  rw [hi, show x.2 = y.2 + (k : ℝ) by linarith]
  simpa using ((hg y.1).int_mul k) y.2

/-- A parameter is in the windows about it. -/
theorem mem_paramWindow_self {x : Fin n × ℝ} {δ : ℝ} (hδ : 0 < δ) : x ∈ paramWindow x δ :=
  ⟨rfl, 0, by simpa using hδ⟩

/-- Parameters with the reduction of `x` are in its windows. -/
theorem mem_paramWindow_of_reduceParam {x y : Fin n × ℝ} {δ : ℝ} (hδ : 0 < δ)
    (h : reduceParam y = reduceParam x) : y ∈ paramWindow x δ := by
  obtain ⟨hi, k, hk⟩ := reduceParam_eq_iff.1 h
  exact ⟨hi, k, by simpa [hk] using hδ⟩

/-- The reduction is in a window when the parameter is. -/
theorem reduceParam_mem_paramWindow {x y : Fin n × ℝ} {δ : ℝ} (h : y ∈ paramWindow x δ) :
    reduceParam y ∈ paramWindow x δ := by
  obtain ⟨hi, k, hk⟩ := h
  exact ⟨hi, k - ⌊y.2⌋, by
    simp only [reduceParam, Int.fract]; push_cast; convert hk using 2; ring⟩

/-- Windows grow with the radius. -/
theorem paramWindow_subset {x : Fin n × ℝ} {δ δ' : ℝ} (h : δ ≤ δ') :
    paramWindow x δ ⊆ paramWindow x δ' :=
  fun _ ⟨hi, k, hk⟩ => ⟨hi, k, hk.trans_le h⟩

/-- The trace of a window on one component is open. -/
theorem isOpen_preimage_paramWindow (i : Fin n) (x : Fin n × ℝ) (δ : ℝ) :
    IsOpen (Prod.mk i ⁻¹' paramWindow x δ) := by
  by_cases h : i = x.1
  · have : Prod.mk i ⁻¹' paramWindow x δ = ⋃ k : ℤ, {t : ℝ | |t - x.2 - k| < δ} := by
      ext t
      simp [paramWindow, h]
    rw [this]
    exact isOpen_iUnion fun k => isOpen_lt (by fun_prop) continuous_const
  · have : Prod.mk i ⁻¹' paramWindow x δ = ∅ := by
      ext t
      simp [paramWindow, h]
    rw [this]
    exact isOpen_empty

/-- Whole turns keep a window. -/
theorem add_int_mem_paramWindow {i : Fin n} {t : ℝ} {x : Fin n × ℝ} {δ : ℝ}
    (h : (i, t) ∈ paramWindow x δ) (m : ℤ) : (i, t + m) ∈ paramWindow x δ := by
  obtain ⟨hi, k, hk⟩ := h
  exact ⟨hi, k + m, by push_cast; convert hk using 2; ring⟩

variable (L : Link)

/-- Continuity near one parameter of a component is continuity on its small windows. -/
theorem eventually_forall_mem_paramWindow {x : Fin L.numComponents × ℝ} {q : ℝ → Prop}
    (hper : ∀ (t : ℝ) (k : ℤ), q (t + k) → q t) (h : ∀ᶠ t in 𝓝 x.2, q t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ paramWindow x δ, q y.2 := by
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioc_mem_nhdsGT hd] with δ hδ
  rintro y ⟨-, k, hk⟩
  refine hper y.2 (-k) (hd' ?_)
  rw [Real.dist_eq]
  push_cast
  exact (lt_of_eq_of_lt (by ring_nf) hk).trans_le hδ.2

/-- Small enough windows about marked parameters see the values of the angular momentum, the
shadow and the height there, and windows about different partners are disjoint. -/
theorem exists_window_radius {ι : Type*} [Finite ι] (a b : ι → Fin L.numComponents × ℝ)
    (hab : ∀ p, reduceParam (a p) ≠ reduceParam (b p))
    {r τ η D : ι → ℝ} (hr : ∀ p, 0 < r p) (hτ : ∀ p, 0 < τ p) (hη : ∀ p, 0 < η p)
    (hD : ∀ p, 0 < D p) :
    ∃ δ > 0, ∀ p, δ ≤ r p ∧ Disjoint (paramWindow (a p) δ) (paramWindow (b p) δ) ∧
      ∀ y ∈ paramWindow (a p) δ, |L.turn y.1 y.2 - L.turn (a p).1 (a p).2| < τ p ∧
          ‖L.shadow y.1 y.2 - L.shadow (a p).1 (a p).2‖ < η p ∧
          |L.curve y.1 y.2 2 - L.curve (a p).1 (a p).2 2| < D p := by
  refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (eventually_all.2 fun p => ?_)).exists
  have hdisj : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Disjoint (paramWindow (a p) δ) (paramWindow (b p) δ) := by
    by_cases hi : (a p).1 = (b p).1
    · have hd : 0 < |(a p).2 - (b p).2 - round ((a p).2 - (b p).2)| := abs_pos.2 fun e =>
        hab p (reduceParam_eq_iff.2 ⟨hi, round ((a p).2 - (b p).2), by linarith⟩)
      filter_upwards [Ioc_mem_nhdsGT (half_pos hd)] with δ hδ
      refine disjoint_left.2 ?_
      rintro y ⟨-, k, hk⟩ ⟨-, j, hj⟩
      have h₁ : |(a p).2 - (b p).2 - ((j - k : ℤ) : ℝ)| < 2 * δ := by
        have h₁ := abs_lt.1 hk
        have h₂ := abs_lt.1 hj
        push_cast
        rw [abs_lt]; constructor <;> linarith
      linarith [round_le ((a p).2 - (b p).2) (j - k), hδ.2]
    · exact Eventually.of_forall fun δ => disjoint_left.2 fun y hy hy' =>
        hi (hy.1.symm.trans hy'.1)
  have hc := L.contDiff_shadow_infty (a p).1
  have hval : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ y ∈ paramWindow (a p) δ,
      |L.turn y.1 y.2 - L.turn (a p).1 (a p).2| < τ p ∧
        ‖L.shadow y.1 y.2 - L.shadow (a p).1 (a p).2‖ < η p ∧
        |L.curve y.1 y.2 2 - L.curve (a p).1 (a p).2 2| < D p := eventually_forall_mem_paramWindow L
    (x := a p) (q := fun t => |L.turn (a p).1 t - L.turn (a p).1 (a p).2| < τ p ∧
      ‖L.shadow (a p).1 t - L.shadow (a p).1 (a p).2‖ < η p ∧
      |L.curve (a p).1 t 2 - L.curve (a p).1 (a p).2 2| < D p)
    (fun t k h => by rwa [L.turn_add_int, L.shadow_add_int, L.curve_add_int] at h)
    ((((L.continuous_turn (a p).1).tendsto _).eventually (Metric.ball_mem_nhds _ (hτ p))).and
      (((hc.continuous.tendsto _).eventually (Metric.ball_mem_nhds _ (hη p))).and
      (((contDiff_curve_two L (a p).1).continuous.tendsto _).eventually
        (Metric.ball_mem_nhds _ (hD p))))) |>.mono fun δ h y hy => by
      obtain ⟨h₁, h₂, h₃⟩ := h y hy
      rw [hy.1]
      exact ⟨h₁, h₂, h₃⟩
  exact (eventually_of_mem (Ioc_mem_nhdsGT (hr p)) fun _ h => h.2).and (hdisj.and hval)

/-- Near a component its shadow has no double point, also after a small shear by the height. -/
theorem exists_forall_shear_injective (hL : ∀ i t, deriv (L.shadow i) t ≠ 0) :
    ∃ r > 0, ∀ v : ℝ × ℝ, ‖v‖ < r → ∀ i s t, |s - t| < r →
      L.shadow i s + L.curve i s 2 • v = L.shadow i t + L.curve i t 2 • v → s = t := by
  have hone : ∀ i, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : ℝ × ℝ, ‖v‖ < r → ∀ s t, |s - t| < r →
      L.shadow i s + L.curve i s 2 • v = L.shadow i t + L.curve i t 2 • v → s = t := fun i => by
    have hz := contDiff_curve_two L i
    obtain ⟨M, hM⟩ : ∃ M, ∀ t, ‖deriv (fun x => L.curve i x 2) t‖ ≤ M := by
      have hp : Periodic (deriv fun x => L.curve i x 2) 1 := fun t => by
        rw [← deriv_comp_add_const (fun x => L.curve i x 2) 1 t]
        simp only [L.periodic i _]
      obtain ⟨M, hM⟩ := (hp.comp norm).isBounded_of_continuous one_ne_zero
        (hz.continuous_deriv (by simp)).norm |>.bddAbove
      exact ⟨M, fun t => hM (mem_range_self t)⟩
    obtain ⟨ρ, hρc, hρ⟩ := ((Cutting.eventually_le_norm_dslope L hL i).and
      eventually_mem_nhdsWithin).exists
    obtain ⟨c, hc, hc0⟩ := (hρc.and eventually_mem_nhdsWithin).exists
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    have hρ' : 0 < min ρ (c / (M + 1)) := lt_min hρ (div_pos hc0 (by linarith))
    filter_upwards [Ioc_mem_nhdsGT hρ'] with r hr v hv s t hst e
    by_contra hne
    have h₁ := hc s t ((hst.le.trans hr.2).trans (min_le_left _ _))
    have h₂ : |dslope (fun x => L.curve i x 2) s t| ≤ M :=
      norm_dslope_le (hz.differentiable (by simp)) hM s t
    have h₃ : dslope (L.shadow i) s t = -(dslope (fun x => L.curve i x 2) s t) • v := by
      rw [dslope_of_ne _ (Ne.symm hne), dslope_of_ne _ (Ne.symm hne), slope_def_module,
        slope_def_field, neg_smul, div_eq_inv_mul, mul_smul, ← smul_neg]
      congr 1
      linear_combination (norm := module) (-1 : ℝ) • e
    rw [h₃, norm_smul, norm_neg, Real.norm_eq_abs] at h₁
    have hv' := (lt_div_iff₀ (by linarith : 0 < M + 1)).1
      ((hv.trans_le hr.2).trans_le (min_le_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right h₂ (norm_nonneg v), norm_nonneg v]
  obtain ⟨r, hr, h⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
    (eventually_all.2 hone)).exists
  exact ⟨r, hr, fun v hv i => h i v hv⟩

/-- A link stays a link under small tilts of its components along functions. -/
theorem eventually_exists_link_tilted (h : Fin L.numComponents → ℝ → ℝ)
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hp : ∀ i, Periodic (h i) 1) :
    ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∃ (N : Link) (e : Fin L.numComponents ≃ Fin N.numComponents),
      ∀ i, N.curve (e i) = tilted (L.curve i) (h i) v := by
  have hc : ∀ i v, ContDiff ℝ ∞ (tilted (L.curve i) (h i) v) := fun i v =>
    (L.smooth i).add ((hh i).smul contDiff_const)
  have hper : ∀ i v, Periodic (tilted (L.curve i) (h i) v) 1 := fun i v t => by
    simp [tilted, L.periodic i t, hp i t]
  have hone : ∀ i, ∀ᶠ v in 𝓝 (0 : ℝ × ℝ),
      (∀ s t, tilted (L.curve i) (h i) v s = tilted (L.curve i) (h i) v t →
        (s : UnitAddCircle) = t) ∧ ∀ t, deriv (tilted (L.curve i) (h i) v) t ≠ 0 := fun i =>
    eventually_embedded_tilted (L.smooth i) (L.periodic i) (L.deriv_ne_zero i)
      (fun s t e => by
        obtain ⟨-, k, hk⟩ := L.eq_imp i i s t e
        rw [hk, coe_add_int]) (hh i) (hp i)
  have htwo : ∀ i j, i ≠ j → ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      tilted (L.curve i) (h i) v x.1 ≠ tilted (L.curve j) (h j) v x.2 := fun i j hij => by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun x _ => ?_
    have := (L.smooth i).continuous
    have := (L.smooth j).continuous
    have := (hh i).continuous
    have := (hh j).continuous
    have hvec : Continuous fun v : ℝ × ℝ => (!₂[v.1, v.2, 0] : EuclideanSpace ℝ (Fin 3)) :=
      (contDiff_euclidean.2 fun l => by fin_cases l <;> simp <;> fun_prop :
        ContDiff ℝ ∞ fun v : ℝ × ℝ => (!₂[v.1, v.2, 0] : EuclideanSpace ℝ (Fin 3))).continuous
    refine ContinuousAt.eventually_ne (g := fun p : (ℝ × ℝ) × ℝ × ℝ =>
      tilted (L.curve i) (h i) p.1 p.2.1 - tilted (L.curve j) (h j) p.1 p.2.2) (y := 0) ?_ ?_
      |>.mono fun p hp => sub_ne_zero.1 hp
    · unfold tilted
      fun_prop
    · rw [sub_ne_zero]
      intro e
      refine hij (L.eq_imp i j x.1 x.2 ?_).1
      simpa [tilted, show (!₂[(0 : ℝ), 0, 0] : EuclideanSpace ℝ (Fin 3)) = 0 from by
        ext l; fin_cases l <;> simp] using e
  filter_upwards [eventually_all.2 hone, eventually_all.2 fun i => eventually_all.2 fun j =>
    show ∀ᶠ v in 𝓝 (0 : ℝ × ℝ), i ≠ j → _ from if hij : i = j
      then Eventually.of_forall fun _ hne => absurd hij hne
      else (htwo i j hij).mono fun _ hv _ => hv] with v hv hv'
  refine ⟨{ numComponents := L.numComponents
            curve := fun i => tilted (L.curve i) (h i) v
            smooth := fun i => hc i v
            periodic := fun i => hper i v
            deriv_ne_zero := fun i => (hv i).2
            eq_imp := fun i j s t e => ?_ }, Equiv.refl _, fun i => rfl⟩
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp
      ((QuotientAddGroup.eq).mp ((hv i).1 s t e))
    simp at hk
    exact ⟨rfl, k, by linarith⟩
  · refine absurd ?_ (hv' i j hij (Int.fract s, Int.fract t)
      ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩)
    rw [eq_of_coe_eq (hper i v) (coe_fract s), eq_of_coe_eq (hper j v) (coe_fract t)]
    exact e

end Canon.Braiding

end

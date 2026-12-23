import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Cancel
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.FlatTools
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.GraphLeaf

/-!
# An outer leaf can be made flat without change of height

An outer leaf from which the knot descends inside is crossed by the rays from the origin after an
isotopy keeping the norm; turned off the omitted half axis it is a graph, and a slab just below
the saddle, without events, is made vertical off a zone about the boundary of the lobe, which
holds nothing but the graph. A cancellation of the two critical points completes the flat leaf.

## Main results

* `Canon.BridgeSphere.IsGraphLeaf.exists_vertical_slab`;
* `Canon.BridgeSphere.exists_isFlatLeaf`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Real

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Knot} {down : Bool} {φ : AmbientIsotopy} {σ m : E} {D : Set E}
  {Ω : Set (ℝ × ℝ)} {P : ℝ × ℝ → ℝ} {L : Set (ℝ × ℝ)} {s₀ m₀ : ℝ × ℝ} {ε : ℝ}

/-- The point over a foot at a height is the multiple by the exponential of the directed height of
the one at height zero, which is a unit vector. -/
lemma directedPolar_vec (down : Bool) (x : ℝ × ℝ) (z : ℝ) :
    directedPolar down !₂[x.1, x.2, z] = exp (sign down * z) • directedPolar down !₂[x.1, x.2, 0] ∧
      ‖directedPolar down !₂[x.1, x.2, 0]‖ = 1 := by
  refine ⟨?_, by simp [norm_directedPolar]⟩
  rw [← directedPolar_add_up]
  congr 1
  ext i; fin_cases i <;> simp

/-- A point off the omitted half axis of the direction. -/
lemma mem_range_directedPolar_of_ne {down : Bool} {y : E} (hy : y ≠ 0)
    (h : ‖y‖⁻¹ • y ≠ -EuclideanSpace.single 2 1) : y ∈ range (directedPolar down) := by
  rw [range_directedPolar, polar_mem_range_iff]
  by_contra hle
  rw [not_lt] at hle
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hsq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := Tie.norm_sq_coords y
  have h2 : ‖y‖ ≤ -y 2 := by linarith
  have h3 : ‖y‖ ^ 2 ≤ (-y 2) ^ 2 := pow_le_pow_left₀ hn.le h2 2
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0)]
  have h1 : y 1 = 0 := by nlinarith [sq_nonneg (y 1), sq_nonneg (y 0)]
  have h22 : y 2 = -‖y‖ := by nlinarith
  refine h ?_
  ext i; fin_cases i <;> simp [h0, h1, h22, hn.ne']

namespace IsGraphLeaf

variable (hg : IsGraphLeaf M down φ Ω P L s₀ m₀ ε)

include hg

/-- The graph is on the placed sphere. -/
lemma mem_placed {x : ℝ × ℝ} (hx : x ∈ Ω) :
    directedPolar down !₂[x.1, x.2, P x] ∈ φ.toFun 1 '' Metric.sphere 0 1 :=
  (hg.graph !₂[x.1, x.2, P x] (by simpa using hx) (by simpa using hg.pos.le)).2 (by simp)

/-- The lobe is the component of the summit above the saddle in every part of `Ω` around it. -/
lemma lobe_eq_component {Ω' : Set (ℝ × ℝ)} (hsub : closure L ⊆ Ω') :
    L = connectedComponentIn {x ∈ Ω' | P s₀ < P x} m₀ := by
  have hLS : L ⊆ {x ∈ Ω' | P s₀ < P x} := fun x hx => ⟨hsub (subset_closure hx), hg.lt x hx⟩
  refine (hg.isPreconnected_lobe.subset_connectedComponentIn hg.mem_lobe hLS).antisymm ?_
  refine IsPreconnected.subset_left_of_subset_union hg.isOpen_lobe (isClosed_closure (s := L)).isOpen_compl
    ?_ ?_ ?_ isPreconnected_connectedComponentIn
  · exact disjoint_compl_right_iff_subset.2 subset_closure
  · intro x hx
    by_cases hxL : x ∈ closure L
    · refine Or.inl (by_contra fun hn => ?_)
      exact (connectedComponentIn_subset _ _ hx).2.ne' (hg.boundary x hxL hn)
    · exact Or.inr hxL
  · exact ⟨m₀, mem_connectedComponentIn (hLS hg.mem_lobe), hg.mem_lobe⟩

/-- Over a neighbourhood of the closed lobe a slab just below the saddle is made vertical without
change of the height and of the graph, and what is between it and the graph stays over the closed
lobe. -/
theorem exists_vertical_slab (h : IsPosition M φ)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0) {c : ℝ}
    (hc : c < sign down * exp (2 * sign down * P s₀)) :
    ∃ φ' Ω' lo' lo hi ε', radialHeight φ' = radialHeight φ ∧ IsOpen Ω' ∧ closure L ⊆ Ω' ∧
      Ω' ⊆ Ω ∧ lo' < lo ∧ 0 < ε' ∧ (∀ x ∈ Ω', lo < P x ∧ P x < hi) ∧
      (∀ p : E, (p 0, p 1) ∈ Ω' → |p 2 - P (p 0, p 1)| ≤ ε' →
        (p ∈ placed down φ' (Metric.sphere 0 1) ↔ p 2 = P (p 0, p 1)) ∧
        (p ∈ placed down φ' (range M.curve) ↔ p ∈ placed down φ (range M.curve)) ∧
        |p 2 - P (p 0, p 1)| ≤ ε) ∧
      (∀ p : E, (p 0, p 1) ∈ Ω' → lo ≤ p 2 → p 2 < P (p 0, p 1) →
        p ∈ placed down φ' (Metric.sphere 0 1) ∪ placed down φ' (range M.curve) →
          (p 0, p 1) ∈ closure L) ∧
      VerticalOn (placed down φ' (Metric.sphere 0 1)) (column Ω' (Icc lo' lo)) ∧
      VerticalOn (placed down φ' (range M.curve)) (column Ω' (Icc lo' lo)) ∧
      ∀ z ∈ Icc lo' lo, c < sign down * exp (2 * sign down * z) ∧
        sign down * exp (2 * sign down * z) < sign down * exp (2 * sign down * P s₀) ∧
        (∀ x ∈ sphereCritical (radialHeight φ), radialHeight φ x ≠ exp (2 * sign down * z)) ∧
        ∀ t, ‖M.curve t‖ = 1 → radialHeight φ (M.curve t) ≠ exp (2 * sign down * z) := by
  obtain ⟨Z, hZ, hZL, hknot⟩ := hg.knot
  -- a margin below the saddle
  obtain ⟨η, hη, hηε, hηc⟩ : ∃ η > 0, 4 * η ≤ ε ∧
      c < sign down * exp (2 * sign down * (P s₀ - 4 * η)) := by
    have hcont : Continuous fun η : ℝ => sign down * exp (2 * sign down * (P s₀ - 4 * η)) := by
      fun_prop
    have h0 : c < sign down * exp (2 * sign down * (P s₀ - 4 * (0 : ℝ))) := by simpa using hc
    obtain ⟨η, hη1, hη2⟩ := (((hcont.continuousAt.eventually (lt_mem_nhds h0)).filter_mono
      nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT (show (0 : ℝ) < ε / 4 by linarith [hg.pos]))).exists
    exact ⟨η, hη2.1, by linarith [hη2.2], hη1⟩
  set Γ := closure L \ L
  have hΓ : IsCompact Γ := hg.isCompact_closure.diff hg.isOpen_lobe
  obtain ⟨N, hNc, hΓN, hNV⟩ := exists_compact_between hΓ
    ((hg.isOpen.inter hZ.isClosed.isOpen_compl).inter (isOpen_lt
      (hg.smooth.continuous.sub continuous_const).abs (continuous_const (y := η / 2))))
    (fun x hx => ⟨⟨hg.subset hx.1, fun hz => hx.2 (hZL hz)⟩, by
      show |P x - P s₀| < η / 2
      rw [hg.boundary x hx.1 hx.2, sub_self, abs_zero]
      linarith⟩)
  set Ω' := L ∪ interior N
  have hΩ' : IsOpen Ω' := hg.isOpen_lobe.union isOpen_interior
  have hLΩ' : closure L ⊆ Ω' := fun x hx => by
    by_cases hxL : x ∈ L
    exacts [Or.inl hxL, Or.inr (hΓN ⟨hx, hxL⟩)]
  have hΩ'Ω : Ω' ⊆ Ω := union_subset (fun x hx => hg.subset (subset_closure hx))
    fun x hx => (hNV (interior_subset hx)).1.1
  have hNP : ∀ x ∈ N, |P x - P s₀| < η / 2 := fun x hx => (hNV hx).2
  have hPlow : ∀ x ∈ Ω', P s₀ - η / 2 < P x := by
    rintro x (hx | hx)
    · linarith [hg.lt x hx]
    · linarith [(abs_lt.1 (hNP x (interior_subset hx))).1]
  -- a band of radii without events
  obtain ⟨r₁, r₂, hr₁, hr₁₂, hband⟩ : ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ ∀ z : ℝ,
      exp (sign down * z) ∈ Icc r₁ r₂ → z ∈ Icc (P s₀ - 3 * η) (P s₀ - 2 * η) := by
    cases down
    · refine ⟨exp (P s₀ - 3 * η), exp (P s₀ - 2 * η), exp_pos _, exp_lt_exp.2 (by linarith),
        fun z hz => ?_⟩
      simpa [sign] using hz
    · refine ⟨exp (-(P s₀ - 2 * η)), exp (-(P s₀ - 3 * η)), exp_pos _,
        exp_lt_exp.2 (by linarith), fun z hz => ?_⟩
      simp [sign] at hz
      exact ⟨by linarith [hz.2], by linarith [hz.1]⟩
  obtain ⟨a, b, hra, hab, hbr, hS, hK⟩ := exists_regular_radii h ht hr₁ hr₁₂
  have ha : 0 < a := hr₁.trans hra
  set a' := (2 * a + b) / 3 with ha'
  set b' := (a + 2 * b) / 3 with hb'
  have haa' : a < a' := by rw [ha']; linarith
  have hab' : a' < b' := by rw [ha', hb']; linarith
  have hbb' : b' < b := by rw [hb']; linarith
  set j : ℝ × ℝ → E := fun x => directedPolar down !₂[x.1, x.2, 0]
  have hjc : Continuous j := (contDiff_directedPolar down).continuous.comp
    ((contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop :
      ContDiff ℝ ∞ fun x : ℝ × ℝ => (!₂[x.1, x.2, (0 : ℝ)] : E)).continuous)
  have hfree : ∀ r ∈ Icc a b, ∀ q ∈ j '' N,
      insideFun φ (r • q) ≠ 0 ∧ r • q ∉ range (M.move φ).curve := by
    rintro r hr _ ⟨x, hx, rfl⟩
    set z := sign down * log r
    have hexp : exp (sign down * z) = r := by
      rw [← mul_assoc, sign_mul_self, one_mul, exp_log (ha.trans_le hr.1)]
    have hzI := hband z (by rw [hexp]; exact ⟨hra.le.trans hr.1, hr.2.trans hbr.le⟩)
    have hrq : r • j x = directedPolar down !₂[x.1, x.2, z] := by
      rw [(directedPolar_vec down x z).1, hexp]
    have hxN := abs_lt.1 (hNP x hx)
    have hxV := (hNV hx).1
    set p : E := !₂[x.1, x.2, z]
    have hpΩ : (p 0, p 1) ∈ Ω := by simpa [p] using hxV.1
    have hpε : |p 2 - P (p 0, p 1)| ≤ ε := by
      simp only [p]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [abs_le]
      constructor <;> linarith [hzI.1, hzI.2]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · rw [hrq, insideFun_eq_zero_iff] at e
      have := (hg.graph p hpΩ hpε).1 e
      simp [p] at this
      linarith [hzI.2]
    · rw [hrq] at e
      obtain ⟨t, ht'⟩ := e
      rw [Knot.move_curve_apply] at ht'
      have := (hknot p hpΩ hpε).1 ⟨_, mem_range_self t, ht'⟩
      exact hxV.2 (by simpa [p] using this)
  obtain ⟨ψ, hψn, hψoff, hψQ, hψv⟩ := exists_straighten_shell_fixed (M.move φ)
    (contDiff_insideFun φ) (hNc.image hjc)
    (by rintro _ ⟨x, -, rfl⟩; exact (directedPolar_vec down x 0).2)
    ha haa' hab'.le hbb' hS hK hfree
  set φ' := φ.trans ψ.symm
  have hφ' : ∀ x, φ'.toFun 1 x = ψ.invFun 1 (φ.toFun 1 x) := fun x => rfl
  have hrh : radialHeight φ' = radialHeight φ := funext fun x => by
    simp only [radialHeight, hφ']
    rw [← hψn 1 (ψ.invFun 1 _), ψ.right_inv]
  have hplaced : ∀ (A : Set E) (p : E),
      p ∈ placed down φ' A ↔ ψ.toFun 1 (directedPolar down p) ∈ φ.toFun 1 '' A := fun A p => by
    constructor
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, by rw [← he, hφ', ψ.right_inv]⟩
    · rintro ⟨x, hx, he⟩
      exact ⟨x, hx, by rw [hφ', he, ψ.left_inv]⟩
  have hfix : ∀ p : E, (p 0, p 1) ∈ N ∨ p 2 ∉ Icc (P s₀ - 3 * η) (P s₀ - 2 * η) →
      ∀ A : Set E, p ∈ placed down φ' A ↔ p ∈ placed down φ A := fun p hp A => by
    rw [hplaced, show ψ.toFun 1 (directedPolar down p) = directedPolar down p from ?_]
    · rfl
    rcases hp with hp | hp
    · refine hψQ 1 _ ⟨_, hp, ?_⟩
      rw [direction_eq_of_foot_eq down (q := !₂[p 0, p 1, (0 : ℝ)]) (by simp [foot])]
      have := (directedPolar_vec down (p 0, p 1) 0).2
      simp only at this
      simp [j, this]
    · refine hψoff 1 _ ?_
      rw [norm_directedPolar]
      by_contra hin
      rw [not_or, not_le, not_le] at hin
      exact hp (hband _ ⟨hra.le.trans hin.1.le, hin.2.le.trans hbr.le⟩)
  set z₁ := sign down * log a'
  set z₂ := sign down * log b'
  have hz : ∀ z ∈ Icc (min z₁ z₂) (max z₁ z₂), exp (sign down * z) ∈ Icc a' b' := by
    intro z hz
    have ha'0 : 0 < a' := ha.trans haa'
    have hl : log a' < log b' := log_lt_log ha'0 hab'
    rw [mem_Icc, ← log_le_iff_le_exp ha'0, ← le_log_iff_exp_le (ha'0.trans hab')]
    cases down <;> simp [z₁, z₂, sign, hl.le] at hz ⊢ <;> constructor <;> linarith [hz.1, hz.2]
  have hlt : min z₁ z₂ < max z₁ z₂ := by
    rw [min_lt_max]
    intro e
    have hsg : sign down ≠ 0 := by cases down <;> simp [sign]
    exact (log_lt_log (ha.trans haa') hab').ne (mul_left_cancel₀ hsg e)
  have hzb : ∀ z ∈ Icc (min z₁ z₂) (max z₁ z₂), z ∈ Icc (P s₀ - 3 * η) (P s₀ - 2 * η) :=
    fun z hz' => hband z ⟨hra.le.trans (haa'.le.trans (hz z hz').1),
      ((hz z hz').2.trans hbb'.le).trans hbr.le⟩
  have hlo := hzb _ ⟨hlt.le, le_rfl⟩
  obtain ⟨B, hB⟩ := ((hg.isCompact_closure.union hNc).image hg.smooth.continuous).bddAbove
  refine ⟨φ', Ω', min z₁ z₂, max z₁ z₂, B + 1, η / 2, hrh, hΩ', hLΩ', hΩ'Ω, hlt, half_pos hη,
    fun x hx => ⟨by linarith [hPlow x hx, hlo.2], ?_⟩, fun p hp hpε => ?_, fun p hp hlp hpP hps => ?_,
    fun p hp q hq h0 h1 => ?_, fun p hp q hq h0 h1 => ?_, fun z hz' => ?_⟩
  · have : P x ≤ B := hB ⟨x, hx.imp (fun h => subset_closure h) (fun h => interior_subset h), rfl⟩
    linarith
  · have hout : p 2 ∉ Icc (P s₀ - 3 * η) (P s₀ - 2 * η) := fun hI => by
      linarith [hI.2, hPlow _ hp, (abs_le.1 hpε).1]
    have hpε' : |p 2 - P (p 0, p 1)| ≤ ε := hpε.trans (by linarith)
    exact ⟨(hfix p (Or.inr hout) _).trans (hg.graph p (hΩ'Ω hp) hpε'), hfix p (Or.inr hout) _,
      hpε'⟩
  · rcases hp with hp | hp
    · exact subset_closure hp
    have hpN := interior_subset hp
    have hxN := abs_lt.1 (hNP _ hpN)
    have hpε' : |p 2 - P (p 0, p 1)| ≤ ε := by
      rw [abs_le]
      constructor <;> linarith [hlo.1, hg.pos]
    rcases hps with hps | hps <;> rw [hfix p (Or.inl hpN)] at hps
    · exact absurd ((hg.graph p (hNV hpN).1.1 hpε').1 hps) hpP.ne
    · exact absurd ((hknot p (hNV hpN).1.1 hpε').1 hps) (hNV hpN).1.2
  rotate_right
  · obtain ⟨hzI₁, hzI₂⟩ := hzb z hz'
    have hr := hz z hz'
    have hsq : exp (2 * sign down * z) = exp (sign down * z) ^ 2 := by
      rw [← exp_nat_mul]; ring_nf
    have hnorm : ∀ x, radialHeight φ x = exp (2 * sign down * z) →
        ‖φ.toFun 1 x‖ ∈ Icc a b := fun x hx => by
      rw [radialHeight, hsq, pow_left_inj₀ (norm_nonneg _) (exp_pos _).le two_ne_zero] at hx
      rw [hx]
      exact ⟨haa'.le.trans hr.1, hr.2.trans hbb'.le⟩
    refine ⟨hηc.trans ((strictMono_sign_mul_exp down) (by linarith)),
      (strictMono_sign_mul_exp down) (by linarith), fun x hx e => ?_, fun t ht' e => ?_⟩
    · obtain ⟨v, hv, hne⟩ := hS _ (hnorm x e) (insideFun_eq_zero_iff φ |>.2
        ⟨x, by simpa using norm_of_mem_sphereCritical hx, rfl⟩)
      exact hne (fderiv_insideFun_perp_of_critical (h.ne_zero x (norm_of_mem_sphereCritical hx))
        hx hv)
    · refine (hK t (by rw [Knot.move_curve_apply]; exact hnorm _ e)).2 ?_
      rw [Knot.move_curve_apply]
      exact (insideFun_eq_zero_iff φ).2 ⟨_, by simpa using ht', rfl⟩
  all_goals
    have key : ∀ p : E, p ∈ column Ω' (Icc (min z₁ z₂) (max z₁ z₂)) →
        exp (sign down * p 2) ∈ Icc a' b' ∧
          directedPolar down p = exp (sign down * p 2) • j (p 0, p 1) := fun p hp => by
      refine ⟨hz _ hp.2, ?_⟩
      rw [← (directedPolar_vec down (p 0, p 1) (p 2)).1]
      congr 1
      ext i; fin_cases i <;> simp
    obtain ⟨hpr, hpe⟩ := key p hp
    obtain ⟨hqr, hqe⟩ := key q hq
    obtain ⟨hS', hK'⟩ := hψv (j (p 0, p 1)) (directedPolar_vec down (p 0, p 1) 0).2 _ hpr _ hqr
    rw [hplaced, hplaced, hpe, hqe, ← h0, ← h1]
  · rw [← insideFun_eq_zero_iff, ← insideFun_eq_zero_iff]
    exact hS'
  · have hr' : φ.toFun 1 '' range M.curve = range (M.move φ).curve := by
      rw [← range_comp]
      exact congrArg range (funext fun t => (Knot.move_curve_apply M φ t).symm)
    rw [hr']
    exact hK'

end IsGraphLeaf

/-- An outer leaf with at most one puncture, from which the knot descends inside, becomes flat by
an isotopy that does not change the height; the slab below it lies above any given lower level and
has no event, and saddle and summit go to points of the graph. -/
theorem exists_isFlatLeaf (h : IsPosition M φ) (hl : IsLeaf (directedHeight down φ) σ m D)
    (ho : IsOuter down φ σ D) (hd : DescendsInside down M φ σ D)
    (hp : (range M.curve ∩ closure D).Subsingleton)
    (ht : ∀ t, ‖M.curve t‖ = 1 → ⟪M.curve t, deriv M.curve t⟫ ≠ 0) {c : ℝ}
    (hc : c < directedHeight down φ σ) :
    ∃ φ' Ω C P d lo' lo hi ε, radialHeight φ' = radialHeight φ ∧
      IsFlatLeaf M down φ' Ω C P d lo' lo hi ε ∧
      (∀ z ∈ Icc lo' lo, c < sign down * exp (2 * sign down * z) ∧
        sign down * exp (2 * sign down * z) < directedHeight down φ σ ∧
        (∀ x ∈ sphereCritical (radialHeight φ), radialHeight φ x ≠ exp (2 * sign down * z)) ∧
        ∀ t, ‖M.curve t‖ = 1 → radialHeight φ (M.curve t) ≠ exp (2 * sign down * z)) ∧
      ((∀ t, M.curve t ∉ closure D) → ∀ p : E, (p 0, p 1) ∈ Ω → p 2 = P (p 0, p 1) →
        p ∉ placed down φ' (range M.curve)) ∧
      ∀ y, y = σ ∨ y = m → ∃ x ∈ Ω, φ'.toFun 1 y = directedPolar down !₂[x.1, x.2, P x] := by
  obtain ⟨φ₁, o, Z, hrh₁, hr₁⟩ := exists_isRadiallyCrossed h hl ho hd ht hp
  have h₁ := h.of_radialHeight_eq hrh₁
  have hdh : ∀ {ψ : AmbientIsotopy}, radialHeight ψ = radialHeight φ →
      directedHeight down ψ = directedHeight down φ := fun e =>
    funext fun x => by simp [directedHeight, e]
  have hl₁ : IsLeaf (directedHeight down φ₁) σ m D := by rwa [hdh hrh₁]
  obtain ⟨v, hv, hvD⟩ := hr₁.exists_direction_notMem h₁.ne_zero hl₁
  obtain ⟨R, hRn, hRh, hRv⟩ := exists_turn_down hv
  have hr₂ := hr₁.trans_turn R hRn hRh
  set φ₂ := φ₁.trans R
  have hrh₂ : radialHeight φ₂ = radialHeight φ :=
    (funext fun x => congrArg (· ^ 2) (hRn 1 _)).trans hrh₁
  have h₂ := h.of_radialHeight_eq hrh₂
  have hl₂ : IsLeaf (directedHeight down φ₂) σ m D := by rwa [hdh hrh₂]
  have hgc : Continuous (directedHeight down φ₁) :=
    (contDiff_const.mul (contDiff_radialHeight φ₁)).continuous
  have hchart : ∀ x ∈ closure D, φ₂.toFun 1 x ∈ range (directedPolar down) := fun x hx => by
    have hn := (hl₁.mem_closure_imp hgc hx).1
    refine mem_range_directedPolar_of_ne (h₂.ne_zero x hn) ?_
    show ‖R.toFun 1 (φ₁.toFun 1 x)‖⁻¹ • R.toFun 1 (φ₁.toFun 1 x) ≠ _
    rw [hRn, ← hRh, ← hRv]
    exact fun e => hvD x hx (R.injective_at 1 e)
  obtain ⟨Ω, P, L, s₀, m₀, ε, hg, hval, hLD⟩ := hr₂.exists_isGraphLeaf h₂ hl₂ hp hchart
  rw [hdh hrh₂] at hval
  obtain ⟨φ', Ω', lo', lo, hi, ε', hrh', hΩ', hLΩ', hΩ'Ω, hlt, hε', hwin, hloc, hbelow, hvS, hvK,
    hslab⟩ := hg.exists_vertical_slab h₂ ht (hval ▸ hc)
  have hgc' : ∀ x ∈ Ω', directedPolar down !₂[x.1, x.2, P x] ∈ φ₂.toFun 1 '' Metric.sphere 0 1 :=
    fun x hx => hg.mem_placed (hΩ'Ω hx)
  have hne : s₀ ≠ m₀ := fun e => (hg.lt m₀ hg.mem_lobe).ne (by rw [e])
  have hcrit : {x ∈ Ω' | fderiv ℝ P x = 0} = {s₀, m₀} := by
    ext x
    constructor
    · rintro ⟨hx, h0⟩
      exact (hg.critical x (hΩ'Ω hx)).1 ((graph_critical hΩ' hg.smooth hgc' hx).1.1 h0)
    · intro hx
      have hxΩ : x ∈ Ω' := hLΩ' (by
        rcases hx with rfl | rfl
        exacts [hg.mem_closure, subset_closure hg.mem_lobe])
      exact ⟨hxΩ, (graph_critical hΩ' hg.smooth hgc' hxΩ).1.2 ((hg.critical x (hΩ'Ω hxΩ)).2 hx)⟩
  have htwin : s₀ ∈ closure ({x ∈ Ω' | P s₀ < P x} \ L) := by
    refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨x, ⟨hxN, hxΩ⟩, ⟨-, hxP⟩, hxL⟩ := mem_closure_iff_nhds.1 hg.twin _
      (inter_mem hN (hΩ'.mem_nhds (hLΩ' hg.mem_closure)))
    exact ⟨x, hxN, ⟨hxΩ, hxP⟩, hxL⟩
  obtain ⟨d, hds, hdc, hdΩ, hdle, hdlo, hdne⟩ := exists_cancellation hg.smooth hΩ' hcrit
    ((graph_critical hΩ' hg.smooth hgc' (hLΩ' hg.mem_closure)).2 h₂.morse
      ((Set.ext_iff.1 hcrit s₀).2 (Or.inl rfl)).2)
    ((graph_critical hΩ' hg.smooth hgc' (hLΩ' (subset_closure hg.mem_lobe))).2 h₂.morse
      ((Set.ext_iff.1 hcrit m₀).2 (Or.inr rfl)).2)
    (hg.lt m₀ hg.mem_lobe) (hg.lobe_eq_component hLΩ') hg.isCompact_closure hLΩ' hg.mem_closure
    htwin fun x hx => (hwin x hx).1
  have habs : ∀ p : E, P (p 0, p 1) - ε' ≤ p 2 → p 2 ≤ P (p 0, p 1) + ε' →
      |p 2 - P (p 0, p 1)| ≤ ε' := fun p h1 h2 => abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨Z₁, hZ₁, hZ₁L, hknot⟩ := hg.knot
  refine ⟨φ', Ω', closure L, P, d, lo', lo, hi, ε', hrh'.trans hrh₂,
    ⟨hΩ', hg.isCompact_closure, hLΩ', hlt, hε', hg.smooth, hds, hdc, hdΩ, hwin, hdle, hdlo,
      by rw [hcrit, ncard_pair hne], hdne,
      fun p hp h1 h2 => (hloc p hp (habs p h1 h2)).1,
      ⟨Z₁, hZ₁, fun p hp h1 h2 => ?_⟩, hbelow, hvS, hvK⟩,
    fun z hz => ?_, fun hfree p hpΩ hpP hpK => ?_, fun y hy => ?_⟩
  · obtain ⟨-, hk, hε⟩ := hloc p hp (habs p h1 h2)
    exact hk.trans (hknot p (hΩ'Ω hp) hε)
  · obtain ⟨a, b, e, f⟩ := hslab z hz
    exact ⟨a, hval ▸ b, hrh₂ ▸ e, hrh₂ ▸ f⟩
  · obtain ⟨-, hk, hε⟩ := hloc p hpΩ (habs p (by linarith) (by linarith))
    have hx : (p 0, p 1) ∈ L := hZ₁L ((hknot p (hΩ'Ω hpΩ) hε).1 (hk.1 hpK))
    obtain ⟨_, ⟨t, rfl⟩, he⟩ := hk.1 hpK
    have hD := hLD _ hx
    rw [show (!₂[p 0, p 1, P (p 0, p 1)] : E) = p by
      rw [← hpP]; ext i; fin_cases i <;> simp, ← he, φ₂.left_inv] at hD
    exact hfree t (subset_closure hD)
  · -- the two critical points of the graph are the placed saddle and summit
    have hgc₁ : ∀ x ∈ Ω', directedPolar down !₂[x.1, x.2, P x] ∈
        φ'.toFun 1 '' Metric.sphere 0 1 := fun x hx => by
      have := (hloc !₂[x.1, x.2, P x] (by simpa using hx) (by simp [hε'.le])).1.2 (by simp)
      exact this
    have hdh' : directedHeight down φ' = directedHeight down φ := hdh (hrh'.trans hrh₂)
    have key : ∀ x ∈ Ω', fderiv ℝ P x = 0 →
        ∀ z ∈ sphereCritical (radialHeight φ),
        directedHeight down φ z = sign down * exp (2 * sign down * P x) →
        φ'.toFun 1 z = directedPolar down !₂[x.1, x.2, P x] := by
      intro x hx h0 z hz hzh
      set w := φ'.invFun 1 (directedPolar down !₂[x.1, x.2, P x]) with hw
      have hwc : w ∈ sphereCritical (radialHeight φ) := by
        rw [← hrh'.trans hrh₂]
        exact (graph_critical hΩ' hg.smooth hgc₁ hx).1.1 h0
      have hwh : directedHeight down φ w = sign down * exp (2 * sign down * P x) := by
        rw [← hdh', directedHeight_of_eq_directedPolar (φ'.right_inv 1 _)]
        simp
      have hsg : sign down ≠ 0 := by cases down <;> simp [sign]
      have e : z = w := h.injOn hz hwc (mul_left_cancel₀ hsg (hzh.trans hwh.symm))
      rw [e, hw, φ'.right_inv]
    rcases hy with rfl | rfl
    · have hs := (Set.ext_iff.1 hcrit s₀).2 (Or.inl rfl)
      exact ⟨s₀, hs.1, key s₀ hs.1 hs.2 _ (by
        rw [← sphereCritical_directedHeight down]; exact hl.saddle) hval⟩
    · have hs := (Set.ext_iff.1 hcrit m₀).2 (Or.inr rfl)
      set w := φ₂.invFun 1 (directedPolar down !₂[m₀.1, m₀.2, P m₀]) with hw
      have hwm : w = y := by
        have hwc : w ∈ sphereCritical (directedHeight down φ) ∩ D := by
          refine ⟨?_, hLD m₀ hg.mem_lobe⟩
          rw [sphereCritical_directedHeight, ← hrh₂]
          exact (hg.critical m₀ (hΩ'Ω hs.1)).2 (Or.inr rfl)
        rwa [hl.critical] at hwc
      refine ⟨m₀, hs.1, key m₀ hs.1 hs.2 _ ?_ ?_⟩
      · rw [← sphereCritical_directedHeight down]
        exact (Set.ext_iff.1 hl.critical y).2 rfl |>.1
      · rw [← hwm, ← hdh hrh₂, directedHeight_of_eq_directedPolar (φ₂.right_inv 1 _)]
        simp

end Canon.BridgeSphere

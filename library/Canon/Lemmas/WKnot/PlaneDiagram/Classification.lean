import Canon.Lemmas.WKnot.PlaneDiagram.Homotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# The Gauss diagram determines the long v-knot diagram

Two long v-knot diagrams with one Gauss diagram are joined by a homotopy that keeps the real
crossings.

## Main results

* `WKnot.PlaneDiagram.virtuallyHomotopic_of_hasGaussDiagram`
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace WKnot.PlaneDiagram

/-- A family of curves can be changed near finitely many moving parameters so that the new curves
have prescribed values and velocities there.  Where the old curve has these values and
velocities, nothing changes. -/
theorem exists_family_of_jets {ι : Type*} (S : Finset ι) {τ : ι → ℝ → ℝ} {P V : ι → ℝ → ℂ}
    {E : ℝ → ℝ → ℂ} (hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2)
    (hτ : ∀ i, ContDiff ℝ ∞ (τ i)) (hP : ∀ i, ContDiff ℝ ∞ (P i)) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    {r : ℝ} (hr : 0 < r) : ∃ c : ℝ → ℝ → ℂ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => c p.1 p.2) ∧
      (∀ u, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → r < |τ i u - τ j u|) →
        ∀ i ∈ S, c u (τ i u) = P i u ∧ deriv (c u) (τ i u) = V i u) ∧
      (∀ u, (∀ i ∈ S, E u (τ i u) = P i u ∧ deriv (E u) (τ i u) = V i u) → c u = E u) ∧
      ∀ u t, (∀ i ∈ S, r ≤ |t - τ i u|) → c u t = E u t := by
  let b : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hb0 (x : ℝ) (hx : r ≤ |x|) : b x = 0 :=
    b.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs])
  let A (i : ι) (u : ℝ) : ℂ := P i u - E u (τ i u)
  let B (i : ι) (u : ℝ) : ℂ := V i u - deriv (E u) (τ i u)
  have hA (i : ι) : ContDiff ℝ ∞ (A i) := (hP i).sub (hE.comp (contDiff_id.prodMk (hτ i)))
  have hB (i : ι) : ContDiff ℝ ∞ (B i) :=
    (hV i).sub ((Knot.contDiff_deriv_slice hE).comp (contDiff_id.prodMk (hτ i)))
  let c (u t : ℝ) : ℂ := E u t + ∑ i ∈ S, (b (t - τ i u) : ℂ) * (A i u + (t - τ i u : ℝ) * B i u)
  have hsub (i : ι) : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 - τ i p.1 :=
    contDiff_snd.sub ((hτ i).comp contDiff_fst)
  refine ⟨c, ?_, fun u hu i hi => ?_, fun u hu => ?_, fun u t ht => ?_⟩
  · refine hE.add (ContDiff.sum fun i _ => ?_)
    exact (Complex.ofRealCLM.contDiff.comp (b.contDiff.comp (hsub i))).mul
      (((hA i).comp contDiff_fst).add ((Complex.ofRealCLM.contDiff.comp (hsub i)).mul
        ((hB i).comp contDiff_fst)))
  · have hev : c u =ᶠ[𝓝 (τ i u)] fun t => E u t + (A i u + (t - τ i u : ℝ) * B i u) := by
      have h1 : ∀ᶠ t in 𝓝 (τ i u), b (t - τ i u) = 1 := by
        have : Tendsto (fun t => t - τ i u) (𝓝 (τ i u)) (𝓝 0) := by
          simpa using (continuous_id.sub continuous_const).tendsto (τ i u) (f := fun t => t - τ i u)
        exact this.eventually b.eventuallyEq_one
      have h2 : ∀ᶠ t in 𝓝 (τ i u), ∀ j ∈ S, j ≠ i → b (t - τ j u) = 0 := by
        refine (eventually_all_finset _).2 fun j hj => ?_
        by_cases hji : j = i
        · exact Eventually.of_forall fun t h => absurd hji h
        · have hcon : Continuous fun t => |t - τ j u| := by fun_prop
          have : ∀ᶠ t in 𝓝 (τ i u), r < |t - τ j u| :=
            hcon.continuousAt.eventually_const_lt (hu i hi j hj (Ne.symm hji))
          exact this.mono fun t ht _ => hb0 _ ht.le
      filter_upwards [h1, h2] with t h1 h2
      change E u t + _ = _
      rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => by rw [h2 j hj hji]; simp, h1]
      simp
    refine ⟨?_, ?_⟩
    · rw [hev.eq_of_nhds]
      simp [A]
    · rw [hev.deriv_eq]
      have h1 := Knot.hasDerivAt_slice (hE.differentiable (by simp)) u (τ i u)
      have h2 : HasDerivAt (fun t : ℝ => A i u + (t - τ i u : ℝ) * B i u) (B i u) (τ i u) := by
        have h3 := (((hasDerivAt_id (τ i u)).sub_const (τ i u)).ofReal_comp.mul_const (B i u))
        simpa using h3.const_add (A i u)
      rw [(h1.fun_add h2).deriv, ← h1.deriv]
      simp [B]
  · funext t
    change E u t + _ = _
    rw [Finset.sum_eq_zero fun i hi => by simp [A, B, hu i hi], add_zero]
  · change E u t + _ = _
    rw [Finset.sum_eq_zero fun i hi => by rw [hb0 _ (ht i hi)]; simp, add_zero]

/-- Two nonzero vectors of the plane are joined by a path of parabolic shape that avoids the
origin, unless the parabola has one special width. -/
theorem eventually_forall_ne_zero {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∀ᶠ l : ℝ in cofinite, ∀ u : ℝ,
      a + ((u : ℂ) + ((l * (u * (1 - u)) : ℝ) : ℂ) * Complex.I) * (b - a) ≠ 0 := by
  rcases eq_or_ne a b with rfl | hab
  · exact Eventually.of_forall fun l u => by simpa using ha
  set z := a / (a - b) with hz
  refine (eventually_cofinite_ne (z.im / (z.re * (1 - z.re)))).mono fun l hl u h => hl ?_
  have h1 : (u : ℂ) + ((l * (u * (1 - u)) : ℝ) : ℂ) * Complex.I = z := by
    rw [hz, eq_div_iff (sub_ne_zero.2 hab)]
    linear_combination -h
  have hre : u = z.re := by simpa using congrArg Complex.re h1
  have him : l * (u * (1 - u)) = z.im := by simpa using congrArg Complex.im h1
  have h0 : u ≠ 0 := by
    rintro rfl
    exact ha (by simpa using h)
  have h2 : u ≠ 1 := by
    rintro rfl
    exact hb (by simpa using h)
  rw [← hre, ← him, mul_div_assoc, div_self (mul_ne_zero h0 (sub_ne_zero.2 h2.symm)), mul_one]

/-- The determinant of a vector and its product with a complex number. -/
theorem conj_mul_mul_im (v z : ℂ) : (conj v * (v * z)).im = Complex.normSq v * z.im := by
  rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.im_ofReal_mul]

variable {D D' : PlaneDiagram} {G : LongGaussDiagram}

/-- The real crossings of two diagrams with one Gauss diagram correspond: the signs agree, and the
arcs pass through them in one order. -/
theorem HasGaussDiagram.exists_matching (h : D.HasGaussDiagram G) (h' : D'.HasGaussDiagram G) :
    ∃ f : ℝ × ℝ → ℝ × ℝ, D.real.image f = D'.real ∧ Set.InjOn f D.real ∧
      (∀ x ∈ D.real, 0 < (conj (deriv D.curve x.1) * deriv D.curve x.2).im *
        (conj (deriv D'.curve (f x).1) * deriv D'.curve (f x).2).im) ∧
      ∀ x ∈ D.real, ∀ y ∈ D.real, ∀ i j, strand i x < strand j y →
        strand i (f x) < strand j (f y) := by
  obtain ⟨w, hw, hmem, rfl⟩ := h
  obtain ⟨w', hw', hmem', e⟩ := h'
  obtain ⟨F, hF, rfl⟩ := LongGaussDiagram.exists_map_eq_of_ofWord_eq (D.valid_word hw hmem)
    (D'.valid_word hw' hmem') e
  choose! ε hε using fun x (hx : x ∈ D.real) => D.exists_isSigned hx
  have hsigned (a : (ℝ × ℝ) × ℤˣ) (ha : D.IsSigned a) : D'.IsSigned (F a) :=
    (hmem' (Sum.inl (F a))).1 (List.mem_map.2 ⟨Sum.inl a, (hmem _).2 ha, rfl⟩)
  have hinj := List.inj_on_of_nodup_map (List.Nodup.of_map _ (hw'.imp ne_of_lt))
  refine ⟨fun x => (F (x, ε x)).1, ?_, fun x hx y hy hxy => ?_, fun x hx => ?_, ?_⟩
  · ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hsigned _ (hε x hx)).1
    · intro hy
      obtain ⟨ε', hε'⟩ := D'.exists_isSigned hy
      obtain ⟨a | a, ha, h⟩ := List.mem_map.1 ((hmem' (Sum.inl (y, ε'))).2 hε')
      · have ha' := (hmem _).1 ha
        refine ⟨a.1, ha'.1, ?_⟩
        rw [show (a.1, ε a.1) = a from IsSigned.eq (hε _ ha'.1) ha' rfl, Sum.inl_injective h]
      · simp at h
  · have h1 := IsSigned.eq (hsigned _ (hε x hx)) (hsigned _ (hε y hy)) hxy
    have h2 := hinj ((hmem (Sum.inl (x, ε x))).2 (hε x hx)) ((hmem (Sum.inl (y, ε y))).2 (hε y hy))
      (congrArg Sum.inl h1)
    exact congrArg Prod.fst (Sum.inl_injective h2)
  · have h1 := (hε x hx).2
    have h2 := (hsigned _ (hε x hx)).2
    rw [hF _ (mem_arrows_of_mem_tails (mem_tails.2 ((hmem (Sum.inl (x, ε x))).2 (hε x hx))))] at h2
    have h3 := mul_pos h1 h2
    rcases Int.units_eq_one_or (ε x) with h4 | h4 <;>
      simpa only [h4, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul,
        neg_mul_neg, neg_neg, mul_neg] using h3
  · intro x hx y hy i j hxy
    let l (i : Bool) (x : ℝ × ℝ) : ((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ) :=
      cond i (Sum.inl (x, ε x)) (Sum.inr (x, ε x))
    have hl (i : Bool) (x : ℝ × ℝ) (hx : x ∈ D.real) : l i x ∈ w ∧ passage (l i x) = strand i x ∧
        passage (Sum.map F F (l i x)) = strand i (F (x, ε x)).1 := by
      cases i <;> exact ⟨(hmem _).2 (hε x hx), rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := hl i x hx
    obtain ⟨h1', h2', h3'⟩ := hl j y hy
    rw [← h2, ← h2'] at hxy
    rw [← h3, ← h3']
    rw [List.map_map, List.pairwise_map] at hw'
    have h4 := (List.pairwise_map.1 hw).and hw'
    let R (x y : ((ℝ × ℝ) × ℤˣ) ⊕ ((ℝ × ℝ) × ℤˣ)) : Prop := (passage x < passage y ∧
      passage (Sum.map F F x) < passage (Sum.map F F y)) ∨ (passage y < passage x ∧
        passage (Sum.map F F y) < passage (Sum.map F F x))
    have : Std.Symm R := ⟨fun _ _ => Or.symm⟩
    have h5 : w.Pairwise R := h4.imp Or.inl
    have h6 := h5.forall h1 h1' fun e => hxy.ne (by rw [e])
    exact (h6.resolve_right fun h => hxy.not_gt h.1).2

/-- **The Gauss diagram determines the diagram up to virtual homotopy.** -/
theorem virtuallyHomotopic_of_hasGaussDiagram (h : D.HasGaussDiagram G)
    (h' : D'.HasGaussDiagram G) : D.VirtuallyHomotopic D' := by
  obtain ⟨f, himage, hinj, hdet, hord⟩ := h.exists_matching h'
  have hf (x) (hx : x ∈ D.real) : f x ∈ D'.real := himage ▸ Finset.mem_image_of_mem f hx
  let S : Finset ((ℝ × ℝ) × Bool) := D.real ×ˢ Finset.univ
  have hS (k) (hk : k ∈ S) : k.1 ∈ D.real := (Finset.mem_product.1 hk).1
  -- the parameters of the real crossings during the homotopy
  let τ (k : (ℝ × ℝ) × Bool) (u : ℝ) : ℝ := (1 - u) * strand k.2 k.1 + u * strand k.2 (f k.1)
  obtain ⟨r, hgap, hr⟩ : ∃ r : ℝ, (∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1,
      r < |τ i u - τ j u|) ∧ 0 < r := by
    have key (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hij : i ≠ j) :
        ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ u ∈ Icc (0 : ℝ) 1, r < |τ i u - τ j u| := by
      wlog hlt : strand i.2 i.1 < strand j.2 j.1 generalizing i j
      · have h1 : strand i.2 i.1 ≠ strand j.2 j.1 := fun e => hij
          (Prod.ext (strand_inj (hS i hi) (hS j hj) e).1 (strand_inj (hS i hi) (hS j hj) e).2)
        simpa only [abs_sub_comm] using this j hj i hi hij.symm (h1.lt_or_gt.resolve_left hlt)
      have h0 := sub_pos.2 hlt
      have h1 := sub_pos.2 (hord _ (hS i hi) _ (hS j hj) _ _ hlt)
      filter_upwards [(eventually_lt_nhds h0).filter_mono nhdsWithin_le_nhds,
        (eventually_lt_nhds h1).filter_mono nhdsWithin_le_nhds] with r hr0 hr1 u hu
      refine lt_of_lt_of_le ?_ (neg_le_abs _)
      have h2 := convex_Ioi r (mem_Ioi.2 hr0) (mem_Ioi.2 hr1) (sub_nonneg.2 hu.2) hu.1
        (sub_add_cancel _ _)
      refine h2.trans_eq ?_
      simp only [τ, smul_eq_mul]
      ring
    have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ u ∈ Icc (0 : ℝ) 1,
        r < |τ i u - τ j u| :=
      (eventually_all_finset _).2 fun i hi => (eventually_all_finset _).2 fun j hj => by
        by_cases hij : i = j
        · exact Eventually.of_forall fun r h => absurd hij h
        · exact (key i hi j hj hij).mono fun r h _ => h
    exact (hall.and self_mem_nhdsWithin).exists
  -- paths of the crossings and of their velocities
  have hpt (x) (hx : x ∈ D.real) (y) (hy : y ∈ D.real) (hxy : x ≠ y) :
      D.curve x.1 - D.curve y.1 ≠ 0 ∧ D'.curve (f x).1 - D'.curve (f y).1 ≠ 0 :=
    ⟨fun e => hxy (D.eq_of_curve_eq hx hy (sub_eq_zero.1 e)),
      fun e => hxy (hinj hx hy (D'.eq_of_curve_eq (hf x hx) (hf y hy) (sub_eq_zero.1 e)))⟩
  obtain ⟨l, hl, hl'⟩ : ∃ l : ℝ, (∀ x ∈ D.real, ∀ y ∈ D.real, x ≠ y → ∀ u : ℝ,
      D.curve x.1 - D.curve y.1 + ((u : ℂ) + ((l * (u * (1 - u)) : ℝ) : ℂ) * Complex.I) *
        (D'.curve (f x).1 - D'.curve (f y).1 - (D.curve x.1 - D.curve y.1)) ≠ 0) ∧
      ∀ x ∈ D.real, ∀ u : ℝ, deriv D.curve x.1 +
        ((u : ℂ) + ((l * (u * (1 - u)) : ℝ) : ℂ) * Complex.I) *
          (deriv D'.curve (f x).1 - deriv D.curve x.1) ≠ 0 := by
    refine (((eventually_all_finset _).2 fun x hx => (eventually_all_finset _).2 fun y hy => ?_).and
      ((eventually_all_finset _).2 fun x hx => eventually_forall_ne_zero (D.deriv_ne_zero _)
        (D'.deriv_ne_zero _))).exists
    by_cases hxy : x = y
    · exact Eventually.of_forall fun l h => absurd hxy h
    · exact (eventually_forall_ne_zero (hpt x hx y hy hxy).1 (hpt x hx y hy hxy).2).mono
        fun l h _ => h
  let γ (u : ℝ) : ℂ := (u : ℂ) + ((l * (u * (1 - u)) : ℝ) : ℂ) * Complex.I
  let q (x : ℝ × ℝ) (u : ℝ) : ℂ := D.curve x.1 + γ u * (D'.curve (f x).1 - D.curve x.1)
  let v (x : ℝ × ℝ) (u : ℝ) : ℂ :=
    deriv D.curve x.1 + γ u * (deriv D'.curve (f x).1 - deriv D.curve x.1)
  let ζ (x : ℝ × ℝ) (u : ℝ) : ℂ := (1 - u) * (deriv D.curve x.2 / deriv D.curve x.1) +
    u * (deriv D'.curve (f x).2 / deriv D'.curve (f x).1)
  let V (k : (ℝ × ℝ) × Bool) (u : ℝ) : ℂ := cond k.2 (v k.1 u) (v k.1 u * ζ k.1 u)
  let E (u t : ℝ) : ℂ := (1 - u) * D.curve t + u * D'.curve t
  have hγ : ContDiff ℝ ∞ γ := by
    have : ContDiff ℝ ∞ fun u : ℝ => (u : ℂ) := Complex.ofRealCLM.contDiff
    have h1 : ContDiff ℝ ∞ fun u : ℝ => l * (u * (1 - u)) := by fun_prop
    have h2 : ContDiff ℝ ∞ fun u : ℝ => ((l * (u * (1 - u)) : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp h1
    exact this.add (h2.mul contDiff_const)
  have hE : ContDiff ℝ ∞ fun p : ℝ × ℝ => E p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h1).mul (D.contDiff.comp contDiff_snd)).add
      (h1.mul (D'.contDiff.comp contDiff_snd))
  have hτ (k) : ContDiff ℝ ∞ (τ k) := by
    simp only [τ]
    fun_prop
  have hv (x) : ContDiff ℝ ∞ (v x) := contDiff_const.add (hγ.mul contDiff_const)
  have hV (k) : ContDiff ℝ ∞ (V k) := by
    obtain ⟨x, i⟩ := k
    cases i
    · have h1 : ContDiff ℝ ∞ fun u : ℝ => (u : ℂ) := Complex.ofRealCLM.contDiff
      exact (hv x).mul (((contDiff_const.sub h1).mul contDiff_const).add (h1.mul contDiff_const))
    · exact hv x
  obtain ⟨c, hc, hcross, hends, hfar⟩ := exists_family_of_jets S (P := fun k => q k.1) (V := V) hE
    hτ (fun k => contDiff_const.add (hγ.mul contDiff_const)) hV hr
  -- the ends of the homotopy
  have hE0 : E 0 = D.curve := funext fun t => by simp [E]
  have hE1 : E 1 = D'.curve := funext fun t => by simp [E]
  have hc0 : c 0 = D.curve := by
    refine (hends 0 fun k hk => ?_).trans hE0
    obtain ⟨x, i⟩ := k
    have hx := hS _ hk
    rw [hE0]
    cases i
    · simp [τ, strand, q, V, v, ζ, γ, D.curve_eq x hx, mul_div_cancel₀ _ (D.deriv_ne_zero x.1)]
    · simp [τ, strand, q, V, v, γ]
  have hc1 : c 1 = D'.curve := by
    refine (hends 1 fun k hk => ?_).trans hE1
    obtain ⟨x, i⟩ := k
    have hx := hf x (hS _ hk)
    rw [hE1]
    cases i
    · simp [τ, strand, q, V, v, ζ, γ, D'.curve_eq _ hx,
        mul_div_cancel₀ _ (D'.deriv_ne_zero (f x).1)]
    · simp [τ, strand, q, V, v, γ]
  refine ⟨c, fun x u => (τ (x, true) u, τ (x, false) u), hc, ?_, hc0, hc1, fun x hx => ⟨?_, ?_⟩, ?_,
    fun u hu => ⟨fun x hx => ?_, fun x hx y hy hxy => ?_⟩⟩
  · obtain ⟨R, hR⟩ := D.eq_line
    obtain ⟨R', hR'⟩ := D'.eq_line
    let M : ℝ := ∑ k ∈ S, (|strand k.2 k.1| + |strand k.2 (f k.1)|)
    refine ⟨max (max R R') (M + r), fun u hu t ht => ?_⟩
    rw [max_le_iff, max_le_iff] at ht
    rw [hfar u t fun k hk => ?_]
    · simp only [E, hR t ht.1.1, hR' t ht.1.2]
      ring
    · have h1 : |strand k.2 k.1| + |strand k.2 (f k.1)| ≤ M :=
        Finset.single_le_sum
          (f := fun k : (ℝ × ℝ) × Bool => |strand k.2 k.1| + |strand k.2 (f k.1)|)
          (fun k _ => by positivity) hk
      have h2 : |τ k u| ≤ |strand k.2 k.1| + |strand k.2 (f k.1)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
          exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [hu.1])
        · rw [abs_mul, abs_of_nonneg hu.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hu.2
      linarith [abs_sub_abs_le_abs_sub t (τ k u)]
  · exact (hτ _).continuous.prodMk (hτ _).continuous
  · simp [τ, strand]
  · rw [← himage]
    refine Finset.image_congr fun x hx => ?_
    simp [τ, strand]
  · have h1 := hcross u (fun i hi j hj hij => hgap i hi j hj hij u hu)
    obtain ⟨h2, h3⟩ := h1 (x, true) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
    obtain ⟨h4, h5⟩ := h1 (x, false) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)
    refine ⟨h2.trans h4.symm, ?_⟩
    rw [h3, h5]
    change (conj (v x u) * (v x u * ζ x u)).im ≠ 0
    rw [conj_mul_mul_im]
    refine mul_ne_zero (Complex.normSq_pos.2 (hl' x hx u)).ne' ?_
    have h6 := hdet x hx
    rw [← mul_div_cancel₀ (deriv D.curve x.2) (D.deriv_ne_zero x.1), conj_mul_mul_im,
      ← mul_div_cancel₀ (deriv D'.curve (f x).2) (D'.deriv_ne_zero (f x).1), conj_mul_mul_im] at h6
    have h7 : (ζ x u).im = (1 - u) * (deriv D.curve x.2 / deriv D.curve x.1).im +
        u * (deriv D'.curve (f x).2 / deriv D'.curve (f x).1).im := by
      have h8 : (1 - u : ℂ) = ((1 - u : ℝ) : ℂ) := by push_cast; rfl
      simp only [ζ, h8, Complex.add_im, Complex.im_ofReal_mul]
    rw [h7]
    have hn := Complex.normSq_pos.2 (D.deriv_ne_zero x.1)
    have hn' := Complex.normSq_pos.2 (D'.deriv_ne_zero (f x).1)
    have hu0 := sub_nonneg.2 hu.2
    rcases mul_pos_iff.1 h6 with ⟨h8, h9⟩ | ⟨h8, h9⟩
    · exact (convex_Ioi (0 : ℝ) (mem_Ioi.2 (pos_of_mul_pos_right h8 hn.le))
        (mem_Ioi.2 (pos_of_mul_pos_right h9 hn'.le)) hu0 hu.1 (sub_add_cancel _ _)).ne'
    · exact (convex_Iio (0 : ℝ) (mem_Iio.2 (neg_of_mul_neg_right h8 hn.le))
        (mem_Iio.2 (neg_of_mul_neg_right h9 hn'.le)) hu0 hu.1 (sub_add_cancel _ _)).ne
  · have h1 := hcross u (fun i hi j hj hij => hgap i hi j hj hij u hu)
    have h2 : q x u = q y u := by
      rw [← (h1 (x, true) (Finset.mem_product.2 ⟨hx, Finset.mem_univ _⟩)).1,
        ← (h1 (y, true) (Finset.mem_product.2 ⟨hy, Finset.mem_univ _⟩)).1]
      exact hxy
    by_contra hne
    refine hl x hx y hy hne u ?_
    linear_combination h2

end WKnot.PlaneDiagram

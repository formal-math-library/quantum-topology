/-
The alternating sum of the multiplicities of a chain round a point of the boundary of its boundary.
-/
import Canon.Lemmas.FloerAnalysis.MOV.SplitDomain
import Canon.Lemmas.SingularHomology.CornerBalance
import Canon.Lemmas.SingularHomology.SurfaceClass.Basic

/-!
# The corner formula

Let two curves on a surface cross at a point, and let the boundary of a 2-chain be the sum of a
chain on the first curve and a chain on the second.  Then the alternating sum of the multiplicities
of the 2-chain in the four quarters is up to sign the multiplicity of the point in the boundary of
the second chain.  For a triangle in one quarter, with two sides on the curves, has these
multiplicities one, and without a multiple of it the second chain has no boundary at the point.

## Main results

* `SingularSubdivision.exists_triangle`: the triangle.
* `SingularSubdivision.exists_alternatingSum_eq`: the formula in a chart.
* `SingularSubdivision.exists_sum_cornerSet_eq`: the formula for the four quarters at a crossing.
-/

open AlgebraicTopology Set Topology Metric TopManifold

noncomputable section

namespace SingularSubdivision

variable {S : Type} [TopologicalSpace S] {e : OpenPartialHomeomorph S ℂ} {r : ℝ}

/-- **A triangle at a crossing.**  In a disc of a chart there is a 2-chain with multiplicity one, up
to sign, in the first quarter near the centre and zero in the others.  Its boundary is the sum of a
chain that is near the centre on the real axis and a chain that is there on the imaginary axis, and
the latter ends at the centre. -/
theorem exists_triangle [T2Space S] (μ : ROrientation ℤ 2 S) (hr0 : 0 < r)
    (hr : closedBall 0 r ⊆ e.target) : ∃ (T : SChain S 2) (a b : SChain S 1) (u : ℤˣ),
      sbdry S 1 T = a + b ∧ sbdry S 0 b = Finsupp.single (.const _ (e.symm 0)) 1 -
        Finsupp.single (.const _ (e.symm ⟨0, r⟩)) 1 ∧
      (∀ σ ∈ a.support, ∀ w ∈ closedBall (0 : ℂ) (r / 3), e.symm w ∈ range σ → w.im = 0) ∧
      (∀ σ ∈ b.support, ∀ w ∈ closedBall (0 : ℂ) (r / 3), e.symm w ∈ range σ → w.re = 0) ∧
      ∀ w ∈ ball (0 : ℂ) (r / 3), w.re ≠ 0 → w.im ≠ 0 → relativeClass ({e.symm w}ᶜ : Set S) T =
        (if 0 < w.re ∧ 0 < w.im then (u : ℤ) else 0) • (μ.toFun (e.symm w)).val := by
  -- the triangle
  have h0 : ∀ (t : Splx 2) i, 0 ≤ t i := fun t i => t.2.1 i
  have h1 : ∀ t : Splx 2, t 0 + t 1 + t 2 = 1 := fun t => (Fin.sum_univ_three _).symm.trans t.2.2
  have hco : ∀ i, Continuous fun t : Splx 2 => r * t i := fun i =>
    continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)
  let c : Splx 2 → ℂ := fun t => ⟨r * t 1, r * t 2⟩
  have hc : Continuous c := Complex.equivRealProdCLM.symm.continuous.comp ((hco 1).prodMk (hco 2))
  have hcr : ∀ t, c t ∈ closedBall (0 : ℂ) r := fun t => by
    refine mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
    rw [abs_of_nonneg (mul_nonneg hr0.le (h0 t 1)), abs_of_nonneg (mul_nonneg hr0.le (h0 t 2)),
      ← mul_add]
    exact mul_le_of_le_one_right hr0.le (by linarith [h1 t, h0 t 0])
  let τ : C(Splx 2, S) :=
    ⟨fun t => e.symm (c t), e.continuousOn_symm.comp_continuous hc fun t => hr (hcr t)⟩
  have hτ : ∀ w ∈ closedBall (0 : ℂ) r, ∀ t, τ t = e.symm w → w = c t := fun w hw t h =>
    e.symm.injOn (hr hw) (hr (hcr t)) h.symm
  have hrr : closedBall (0 : ℂ) (r / 3) ⊆ closedBall 0 r :=
    closedBall_subset_closedBall (by linarith)
  -- its faces
  have hsum : ∀ t : Splx 1, t 0 + t 1 = 1 := fun t => (Fin.sum_univ_two _).symm.trans t.2.2
  have hf0 : ∀ t, (c (face 1 0 t)).re + (c (face 1 0 t)).im = r := fun t => by
    have h2 : face 1 0 t 0 = 0 := stdFace_apply_self 0 t
    show r * face 1 0 t 1 + r * face 1 0 t 2 = r
    rw [← mul_add, show face 1 0 t 1 + face 1 0 t 2 = 1 by linarith [h1 (face 1 0 t)], mul_one]
  have hf1 : ∀ t, (c (face 1 1 t)).re = 0 := fun t =>
    (congrArg (r * ·) (stdFace_apply_self 1 t)).trans (mul_zero r)
  have hf2 : ∀ t, (c (face 1 2 t)).im = 0 := fun t =>
    (congrArg (r * ·) (stdFace_apply_self 2 t)).trans (mul_zero r)
  have hb := sbdry_single (n := 1) τ
  rw [Fin.sum_univ_three] at hb
  have hbr : ∀ ρ ∈ (sbdry S 1 (Finsupp.single τ 1)).support, ∀ w ∈ closedBall (0 : ℂ) r,
      e.symm w ∈ range ρ → w.re + w.im = r ∨ w.re = 0 ∨ w.im = 0 := fun ρ hρ w hw hwρ => by
    classical
    rw [sbdry_single] at hρ
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hρ)
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset (Finsupp.support_smul hi))
    obtain ⟨t, ht⟩ := hwρ
    rw [hτ w hw _ ht]
    fin_cases i
    exacts [Or.inl (hf0 t), Or.inr (Or.inl (hf1 t)), Or.inr (Or.inr (hf2 t))]
  -- its inside
  let U : Set ℂ := {w | 0 < w.re} ∩ {w | 0 < w.im} ∩ {w | w.re + w.im < r}
  have hUo : IsOpen U := ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const)
  have hUc : IsPreconnected U := by
    refine (((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)).inter
      (convex_halfSpace_lt (f := fun w : ℂ => w.re + w.im) ?_ r)).isPreconnected
    exact (Complex.reLm + Complex.imLm).isLinear
  have hUr : U ⊆ ball (0 : ℂ) r := fun w hw => by
    rw [mem_ball_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im w).trans_lt ?_
    rw [abs_of_pos hw.1.1, abs_of_pos hw.1.2]
    exact hw.2
  have hUτ : e.symm '' U ⊆ range τ := by
    rintro _ ⟨w, hw, rfl⟩
    have hd : ∀ x : ℝ, r * (x / r) = x := fun x => mul_div_cancel₀ x hr0.ne'
    refine ⟨⟨![1 - (w.re + w.im) / r, w.re / r, w.im / r], fun i => ?_, ?_⟩, ?_⟩
    · fin_cases i
      · exact sub_nonneg.2 ((div_le_one hr0).2 (le_of_lt hw.2))
      · exact div_nonneg (le_of_lt hw.1.1) hr0.le
      · exact div_nonneg (le_of_lt hw.1.2) hr0.le
    · rw [Fin.sum_univ_three]
      simp
      ring
    · exact congrArg e.symm (Complex.ext (hd _) (hd _))
  obtain ⟨b₀, hb₀, hgen⟩ := relativeHomology.exists_bijective_smul_ofSimplex_of_mem_nhds 1
  have hb₀' : ∀ i, 0 < b₀ i := fun i => (h0 b₀ i).lt_of_ne' (hb₀ i)
  have hb₀U : c b₀ ∈ U := by
    refine ⟨⟨mul_pos hr0 (hb₀' 1), mul_pos hr0 (hb₀' 2)⟩, ?_⟩
    show r * b₀ 1 + r * b₀ 2 < r
    rw [← mul_add]
    exact mul_lt_of_lt_one_right hr0 (by linarith [h1 b₀, hb₀' 0])
  have hgen := hgen τ (τ.continuous.isClosedEmbedding (fun s t h => by
    have hst := hτ _ (hcr s) t h.symm
    have h1' : s 1 = t 1 := mul_left_cancel₀ hr0.ne' (congrArg Complex.re hst)
    have h2' : s 2 = t 2 := mul_left_cancel₀ hr0.ne' (congrArg Complex.im hst)
    have h0' : s 0 = t 0 := by linarith [h1 s, h1 t]
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    exacts [h0', h1', h2'])).isEmbedding (Filter.mem_of_superset
      ((e.symm.isOpen_image_of_subset_source hUo fun w hw => hr (ball_subset_closedBall (hUr hw))
        ).mem_nhds (mem_image_of_mem _ hb₀U)) hUτ)
  -- its class at the points inside
  have hinj : ∀ {w : ℂ}, w ∈ closedBall (0 : ℂ) r →
      Function.Bijective fun k : ℤ => k • (μ.toFun (e.symm w)).val := fun {w} hw => by
    obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ e
      (e.map_target (hr hw)) Complex.finrank_real_complex
    rw [← funext fun k => int_smul_eq_zsmul _ k (μ.toFun (e.symm w)).val]
    exact (span_singleton_eq_top_iff_bijective_smul h₀ _).1 (μ.toFun (e.symm w)).span_eq_top
  obtain ⟨k, hk⟩ := (hinj (hcr b₀)).2 (relativeClass ({τ b₀}ᶜ : Set S) (Finsupp.single τ 1))
  obtain ⟨l, hl⟩ := hgen.2 (μ.toFun (τ b₀)).val
  have hlk : l * k = 1 := (hinj (hcr b₀)).1 ((mul_zsmul _ _ _).trans ((congrArg (l • ·) (hk.trans
    (relativeClass_single _ τ))).trans (hl.trans (one_zsmul _).symm)))
  have h3 : ∀ w ∈ closedBall (0 : ℂ) (r / 3), w.re + w.im ≠ r := fun w hw h => by
    have h4 := mem_closedBall_zero_iff.1 hw
    linarith [(Complex.re_le_norm w).trans h4, (Complex.im_le_norm w).trans h4]
  refine ⟨Finsupp.single τ 1, Finsupp.single (τ.comp (face 1 0)) 1 +
    Finsupp.single (τ.comp (face 1 2)) 1, -Finsupp.single (τ.comp (face 1 1)) 1,
    ⟨k, l, by rw [mul_comm, hlk], hlk⟩, ?_, ?_, fun σ hσ w hw hwσ => ?_, fun σ hσ w hw hwσ => ?_,
    fun w hw h1 h2 => ?_⟩
  · rw [hb]
    simp
    abel
  · have hv0 : (τ.comp (face 1 1)).comp (face 0 0) = .const _ (e.symm ⟨0, r⟩) :=
      ContinuousMap.ext fun t => congrArg e.symm (Complex.ext (hf1 _) (by
        have h5 : face 0 0 t 0 = 0 := stdFace_apply_self 0 t
        refine (congrArg (r * ·) (stdFace_apply_succAbove 1 (face 0 0 t) 1)).trans ?_
        show r * face 0 0 t 1 = r
        rw [show face 0 0 t 1 = 1 by linarith [hsum (face 0 0 t)], mul_one]))
    have hv1 : (τ.comp (face 1 1)).comp (face 0 1) = .const _ (e.symm 0) :=
      ContinuousMap.ext fun t => congrArg e.symm (Complex.ext (hf1 _)
        ((congrArg (r * ·) ((stdFace_apply_succAbove 1 (face 0 1 t) 1).trans
          (stdFace_apply_self 1 t))).trans (mul_zero r)))
    rw [map_neg, sbdry_single, Fin.sum_univ_two, hv0, hv1]
    simp [sub_eq_add_neg]
  · classical
    rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
      obtain ⟨t, ht⟩ := hwσ
      exact (h3 w hw ((hτ w (hrr hw) _ ht).symm ▸ hf0 t)).elim
    · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset h)
      obtain ⟨t, ht⟩ := hwσ
      exact (hτ w (hrr hw) _ ht).symm ▸ hf2 t
  · rw [Finsupp.support_neg] at hσ
    obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hσ)
    obtain ⟨t, ht⟩ := hwσ
    exact (hτ w (hrr hw) _ ht).symm ▸ hf1 t
  · have hwr : w ∈ closedBall (0 : ℂ) r := hrr (ball_subset_closedBall hw)
    split_ifs with h
    · refine relativeClass_eq_smul_of_isPreconnected μ (hUc.image _ (e.continuousOn_symm.mono
        ((hUr.trans ball_subset_closedBall).trans hr))) (by
          rintro _ ⟨w, hw, rfl⟩
          exact ⟨e, e.map_target (hr (ball_subset_closedBall (hUr hw)))⟩) (Finsupp.single τ 1)
        (fun ρ hρ => disjoint_left.2 ?_) (mem_image_of_mem _ hb₀U) hk.symm
        (mem_image_of_mem _ ⟨⟨h.1, h.2⟩, ?_⟩)
      · rintro _ ⟨w, hw, rfl⟩ hwρ
        rcases hbr ρ hρ w (ball_subset_closedBall (hUr hw)) hwρ with h | h | h
        exacts [hw.2.ne h, hw.1.1.ne' h, hw.1.2.ne' h]
      · have h4 := mem_ball_zero_iff.1 hw
        show w.re + w.im < r
        linarith [(Complex.re_le_norm w).trans_lt h4, (Complex.im_le_norm w).trans_lt h4]
    · have hoff : ∀ ρ ∈ (sbdry S 1 (Finsupp.single τ 1)).support, range ρ ⊆ {e.symm w}ᶜ :=
        fun ρ hρ x hx hxw => by
          rcases hbr ρ hρ w hwr (mem_singleton_iff.1 hxw ▸ hx) with h' | h' | h'
          exacts [h3 w (ball_subset_closedBall hw) h', h1 h', h2 h']
      rw [zero_smul, relativeClass_eq_zero_iff _ hoff]
      refine ⟨0, Finsupp.single τ 1, by rw [map_zero, zero_add], fun ρ hρ x hx hxw => h ?_⟩
      obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hρ)
      obtain ⟨t, rfl⟩ := hx
      have hwt := hτ w hwr t hxw
      rw [hwt] at h1 h2 ⊢
      exact ⟨(mul_nonneg hr0.le (h0 t 1)).lt_of_ne' h1, (mul_nonneg hr0.le (h0 t 2)).lt_of_ne' h2⟩

/-- **The corner formula in a chart.**  Let the boundary of a 2-chain be the sum of a chain on the
set `A`, which in a disc of a chart is on the real axis, and a chain on the set `B`, which is there
on the imaginary axis, and let the boundary of the second chain meet the disc in the centre only.
Then the alternating sum of the multiplicities at the corners of a small square about the centre is
up to sign the multiplicity of the centre in the boundary of the second chain. -/
theorem exists_alternatingSum_eq [T2Space S] (μ : ROrientation ℤ 2 S) (hr0 : 0 < r)
    (hr : closedBall 0 r ⊆ e.target) {A B : Set S}
    (hA : ∀ w ∈ closedBall (0 : ℂ) r, e.symm w ∈ A → w.im = 0)
    (hB : ∀ w ∈ closedBall (0 : ℂ) r, e.symm w ∈ B → w.re = 0) {d : SChain S 2} {a b : SChain S 1}
    (hd : sbdry S 1 d = a + b)
    (hb0 : ∀ w ∈ closedBall (0 : ℂ) r, w ≠ 0 → sbdry S 0 b (.const _ (e.symm w)) = 0)
    (ha : ∀ σ ∈ a.support, range σ ⊆ A) (hb : ∀ σ ∈ b.support, range σ ⊆ B) {ε : ℝ} (hε : 0 < ε)
    (hεr : 9 * ε < r) {n : ℂ → ℤ}
    (hn : ∀ w : ℂ, |w.re| = ε → |w.im| = ε →
      relativeClass ({e.symm w}ᶜ : Set S) d = n w • (μ.toFun (e.symm w)).val) :
    ∃ u : ℤˣ, n ⟨ε, ε⟩ - n ⟨-ε, ε⟩ + n ⟨-ε, -ε⟩ - n ⟨ε, -ε⟩ =
      u * sbdry S 0 b (.const _ (e.symm 0)) := by
  classical
  obtain ⟨T, a', b', u, hT, hb', ha'', hb'', hcl⟩ := exists_triangle μ hr0 hr
  set m := sbdry S 0 b (.const _ (e.symm 0)) with hm
  have hrr : closedBall (0 : ℂ) (r / 3) ⊆ closedBall 0 r :=
    closedBall_subset_closedBall (by linarith)
  refine ⟨u, ?_⟩
  have key := alternatingSum_eq_zero (e := e) (r := r / 3) μ (hrr.trans hr)
    (A := {x | ∀ w ∈ closedBall (0 : ℂ) (r / 3), e.symm w = x → w.im = 0})
    (B := {x | ∀ w ∈ closedBall (0 : ℂ) (r / 3), e.symm w = x → w.re = 0})
    (fun w hw h => h w hw rfl) (fun w hw h => h w hw rfl) (d := d - m • T) (a := a - m • a')
    (b := b - m • b') (by rw [map_sub, map_zsmul, hd, hT, smul_add]; abel) ?_ ?_ ?_ hε (by linarith)
    (n := fun w => n w - m * if 0 < w.re ∧ 0 < w.im then (u : ℤ) else 0) ?_
  · have h1 : ¬ (0 : ℝ) < -ε := by linarith
    simp only [hε, h1, and_self, and_false, false_and, if_true, if_false, mul_zero, sub_zero] at key
    linarith
  · rintro σ hσ
    refine disjoint_left.2 ?_
    rintro _ ⟨t, ht⟩ ⟨w, hw, rfl⟩
    have hc : ∀ {x y : S}, (ContinuousMap.const (Splx 0) x = .const _ y) ↔ x = y := fun {x y} =>
      ⟨fun h => DFunLike.congr_fun h t, fun h => h ▸ rfl⟩
    obtain rfl : σ = .const _ (e.symm w) := ContinuousMap.ext fun s =>
      (congrArg σ (Subsingleton.elim s t)).trans ht
    refine Finsupp.mem_support_iff.1 hσ ?_
    have h0 : e.symm 0 = e.symm w ↔ w = 0 :=
      ⟨fun h => (e.symm.injOn (hr (by simp [hr0.le])) (hr (hrr hw)) h).symm, fun h => h ▸ rfl⟩
    have h1 : e.symm ⟨0, r⟩ ≠ e.symm w := fun h => by
      have hi : ‖(⟨0, r⟩ : ℂ)‖ = r := by
        rw [← Complex.abs_im_eq_norm.2 rfl, abs_of_pos hr0]
      have h2 := e.symm.injOn (hr (mem_closedBall_zero_iff.2 hi.le)) (hr (hrr hw)) h
      rw [← h2, mem_closedBall_zero_iff, hi] at hw
      linarith
    rw [map_sub, map_zsmul, hb', Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.sub_apply,
      Finsupp.single_apply, Finsupp.single_apply, if_neg fun h => h1 (hc.1 h)]
    by_cases hw0 : w = 0
    · rw [if_pos (hc.2 (h0.2 hw0)), hw0]
      simp [hm]
    · rw [if_neg fun h => hw0 (h0.1 (hc.1 h)), hb0 w (hrr hw) hw0]
      simp
  · intro σ hσ x hx w hw hwx
    rcases Finset.mem_union.1 (Finsupp.support_sub hσ) with h | h
    · exact hA w (hrr hw) (hwx ▸ ha σ h hx)
    · exact ha'' σ (Finsupp.support_smul h) w hw (hwx ▸ hx)
  · intro σ hσ x hx w hw hwx
    rcases Finset.mem_union.1 (Finsupp.support_sub hσ) with h | h
    · exact hB w (hrr hw) (hwx ▸ hb σ h hx)
    · exact hb'' σ (Finsupp.support_smul h) w hw (hwx ▸ hx)
  · intro w h1 h2
    have hw : w ∈ ball (0 : ℂ) (r / 3) := mem_ball_zero_iff.2
      ((Complex.norm_le_abs_re_add_abs_im w).trans_lt (by linarith))
    have h1' : w.re ≠ 0 := abs_pos.1 (h1 ▸ hε)
    have h2' : w.im ≠ 0 := abs_pos.1 (h2 ▸ hε)
    have hwr := hrr (ball_subset_closedBall hw)
    have hdoff : ∀ σ ∈ (sbdry S 1 d).support, range σ ⊆ ({e.symm w}ᶜ : Set S) :=
      fun σ hσ x hx h => by
        obtain rfl : x = e.symm w := h
        rw [hd] at hσ
        rcases Finset.mem_union.1 (Finsupp.support_add hσ) with h | h
        exacts [h2' (hA w hwr (ha σ h hx)), h1' (hB w hwr (hb σ h hx))]
    have hToff : ∀ k : ℤ, ∀ σ ∈ (sbdry S 1 (k • T)).support, range σ ⊆ ({e.symm w}ᶜ : Set S) :=
      fun k σ hσ x hx h => by
        obtain rfl : x = e.symm w := h
        rw [map_zsmul, hT] at hσ
        rcases Finset.mem_union.1 (Finsupp.support_add (Finsupp.support_smul hσ)) with h | h
        exacts [h2' (ha'' σ h w (ball_subset_closedBall hw) hx),
          h1' (hb'' σ h w (ball_subset_closedBall hw) hx)]
    have hmT := map_zsmul (AddMonoidHom.mk'
      (fun k : ℤ => relativeClass ({e.symm w}ᶜ : Set S) (k • T)) fun k k' => by
        rw [add_smul, relativeClass_add _ _ (hToff k) (hToff k')]) m 1
    simp only [AddMonoidHom.mk'_apply, smul_eq_mul, mul_one, one_smul] at hmT
    rw [relativeClass_sub _ _ hdoff (hToff m), hn w h1 h2, hmT, hcl w hw h1' h2', sub_zsmul,
      mul_zsmul, ← sub_eq_add_neg]

/-- **The corner formula for a chain.**  Let `A` and `B` cross at `p`, and let the boundary of a
2-chain be the sum of a chain on a set that is in `A` near `p` and a chain on `B`.  If the 2-chain
has near `p` the multiplicities `n`, constant on the components off `A` and `B`, then their
alternating sum over the four quarters is up to sign the multiplicity of `p` in the boundary of the
chain on `B`. -/
theorem exists_sum_cornerSet_eq [T2Space S] (μ : ROrientation ℤ 2 S) {A A' B : Set S} {p : S}
    {c : OpenPartialHomeomorph (univ : Set S) ℂ} (hc : Manifold3.IsCrossingChart univ A B p c)
    (hA' : ∀ᶠ x in 𝓝 p, x ∈ A' → x ∈ A) {d : SChain S 2} {a b : SChain S 1}
    (hd : sbdry S 1 d = a + b) (ha : ∀ σ ∈ a.support, range σ ⊆ A')
    (hb : ∀ σ ∈ b.support, range σ ⊆ B) {n : S → ℤ}
    (hn : ∀ x ∉ A ∪ B, ∀ y ∈ connectedComponentIn (A ∪ B)ᶜ x, n y = n x)
    (hμ : ∀ᶠ x in 𝓝 p, x ∉ A ∪ B →
      relativeClass ({x}ᶜ : Set S) d = n x • (μ.toFun x).val)
    {q : ZMod 4 → S} (hq : ∀ j, q j ∈ HeegaardFloer.cornerSet c j) :
    ∃ u : ℤˣ, ∑ j : ZMod 4, (-1) ^ j.val * n (q j) = u * sbdry S 0 b (.const _ p) := by
  have hfin : ∀ᶠ x in 𝓝 p, x ≠ p → sbdry S 0 b (.const _ x) = 0 := by
    have hF : {x | sbdry S 0 b (.const _ x) ≠ 0}.Finite :=
      ((sbdry S 0 b).support.finite_toSet.preimage (f := ContinuousMap.const (Splx 0))
        fun x _ y _ h => DFunLike.congr_fun h (stdSimplex.vertex 0)).subset fun x hx =>
          Finsupp.mem_support_iff.2 hx
    filter_upwards [(hF.sdiff (t := {p})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl]
      with x hx hxp
    by_contra h
    exact hx ⟨h, hxp⟩
  obtain ⟨e, het, he0, heAB, hcs⟩ := FloerAnalysis.exists_chart_of_isCrossingChart_univ hc
  have h0 : (0 : ℂ) ∈ e.target := by simp [het]
  obtain ⟨r, hr, hrV⟩ := nhds_basis_closedBall.mem_iff.1 (Filter.inter_mem
    ((e.continuousAt_symm h0).eventually (he0 ▸ (hA'.and hμ).and hfin))
    (ball_mem_nhds (0 : ℂ) one_pos))
  have hval : ∀ j, ∀ w ∈ HeegaardFloer.sector j, n (q j) = n (e.symm w) := fun j w hw => by
    have hwc : e.symm w ∈ HeegaardFloer.cornerSet c j := hcs j ▸ mem_image_of_mem _ hw
    have hsub : HeegaardFloer.cornerSet c j ⊆ (A ∪ B)ᶜ := fun y hy => (hc.cornerSet_subset j hy).2
    exact hn _ (hsub hwc) _ ((hc.isPreconnected_cornerSet j).subset_connectedComponentIn hwc hsub
      (hq j))
  have hball : ∀ {w : ℂ}, |w.re| = r / 12 → |w.im| = r / 12 → w ∈ closedBall (0 : ℂ) r :=
    fun {w} h1 h2 => mem_closedBall_zero_iff.2
      ((Complex.norm_le_abs_re_add_abs_im w).trans (by linarith))
  have hclass : ∀ w : ℂ, |w.re| = r / 12 → |w.im| = r / 12 →
      relativeClass ({e.symm w}ᶜ : Set S) d = n (e.symm w) • (μ.toFun (e.symm w)).val :=
    fun w h1 h2 => (hrV (hball h1 h2)).1.1.2 fun h => by
      have hw := heAB w (hrV (hball h1 h2)).2
      rcases h with h | h
      · rw [hw.1.1 h, abs_zero] at h2
        linarith
      · rw [hw.2.1 h, abs_zero] at h1
        linarith
  have hrt : closedBall 0 r ⊆ e.target := fun w hw => het ▸ (hrV hw).2
  obtain ⟨u, key⟩ := exists_alternatingSum_eq μ hr (e := e) (A := A') (B := B) (ε := r / 12)
    (n := fun w => n (e.symm w)) hrt (fun w hw h => (heAB w (hrV hw).2).1.1 ((hrV hw).1.1.1 h))
    (fun w hw h => (heAB w (hrV hw).2).2.1 h) hd
    (fun w hw hw0 => (hrV hw).1.2 fun h => hw0 (e.symm.injOn (hrt hw) h0 h)) ha hb
    (by linarith) (by linarith) hclass
  have h4 : |r / 12| = r / 12 := abs_of_pos (by linarith)
  have h4' : |-(r / 12)| = r / 12 := by rw [abs_neg, h4]
  have hcorner : ∀ (j : ZMod 4) (x y : ℝ), |x| = r / 12 → |y| = r / 12 →
      0 < (-1 : ℝ) ^ ((j.val + 1) / 2) * x → 0 < (-1 : ℝ) ^ (j.val / 2) * y →
      n (q j) = n (e.symm ⟨x, y⟩) := fun j x y hx hy h1 h2 =>
    hval j ⟨x, y⟩ ((Manifold3.mem_sector_iff j _).2
      ⟨mem_ball_zero_iff.1 (hrV (hball hx hy)).2, h1, h2⟩)
  have hp : 0 < r / 12 := by linarith
  refine ⟨u, ?_⟩
  rw [FloerAnalysis.sum_neg_one_pow_val_mul, hcorner 0 _ _ h4 h4 (by simpa) (by simpa),
    hcorner 1 _ _ h4' h4 (by simpa [show (1 : ZMod 4).val = 1 from rfl])
      (by simpa [show (1 : ZMod 4).val = 1 from rfl]),
    hcorner 2 _ _ h4' h4' (by simpa [show (2 : ZMod 4).val = 2 from rfl])
      (by simpa [show (2 : ZMod 4).val = 2 from rfl]),
    hcorner 3 _ _ h4 h4' (by simpa [show (3 : ZMod 4).val = 3 from rfl])
      (by simpa [show (3 : ZMod 4).val = 3 from rfl])]
  exact key.trans (by rw [he0])

end SingularSubdivision

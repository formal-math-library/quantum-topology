/-
Lemmas only: a positive domain does not jump along circles with tips of fingers at a zero.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.WindowTurns
import Canon.Lemmas.RefinedNotions.OpenBookClass.Exits
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.AdmissiblePosition

/-!
# Jumps along circles with tips

The tips of fingers of a circle at a point are reached by paths from the point that cross the circle
many times in either direction and the other circles not at all.  So a function that is zero at the
point and not negative at the tips does not jump along the circle.  For the domain of a class of
discs between generators on arcs this says that its boundary does not run round the circle.

## Main results

* `RefinedNotions.OpenBookClass.exists_sign_cut`: the jump of a cut function along its circle.
* `RefinedNotions.OpenBookClass.eq_zero_of_hasTips`: a function does not jump along circles with tips.
* `RefinedNotions.OpenBookClass.hasJump_zero_of_hasTips`: nor do domains between generators on arcs.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Isotopy
open FurtherProofs.ContactClass (HasTips)
open scoped Real Manifold Topology ComplexConjugate

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The side points lie on both sides of a cut. -/
theorem exists_sign_cut {c : Circle → S} (hc : IsCurveFamily fun _ : Fin 1 => c) {cut : S → ℝ}
    (h : IsCutFunction (range c) cut) : ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧
      ∀ θ, Tendsto (fun ε => cut (sidePoint c θ ε) - cut (sidePoint c θ (-ε))) (𝓝[>] 0)
        (𝓝 (κ : ℝ)) := by
  classical
  have hloc : ∀ θ₀ : ℝ, ∃ κ : ℤ, (κ = 1 ∨ κ = -1) ∧ ∀ᶠ θ in 𝓝 θ₀,
      Tendsto (fun ε => cut (sidePoint c θ ε) - cut (sidePoint c θ (-ε))) (𝓝[>] 0)
        (𝓝 (κ : ℝ)) := by
    intro θ₀
    obtain ⟨U, Up, Um, G, hU, hpU, -, hUp, hUm, hcp, hcm, hd, hun, hclp, hclm, hG, hGp, hGm⟩ :=
      h.sides (c (Circle.exp θ₀)) (mem_range_self _) univ univ_mem
    let f : S → ℤ := fun x => if x ∈ Up then 1 else 0
    have hcut : ∀ x ∈ U, cut x = G x - f x := fun x hx => by
      by_cases hxp : x ∈ Up
      · simp [f, hxp, hGp x hxp]
      · simp [f, hxp, hGm x ⟨hx, hxp⟩]
    obtain ⟨L, R, hLR⟩ := exists_sides (hc.injective 0) (hc.contMDiff 0) (hc.velocity_ne_zero 0)
      (mem_chart_source ℂ (c (Circle.exp θ₀))) (f := f) (by
        filter_upwards [hU.mem_nhds hpU] with y hy hyc
        rcases hun.symm.subset ⟨hy, hyc⟩ with hy | hy
        · filter_upwards [hUp.mem_nhds hy] with z hz
          simp [f, hz, hy]
        · filter_upwards [hUm.mem_nhds hy] with z hz
          simp [f, disjoint_right.1 hd hz, disjoint_right.1 hd hy])
    have hf : ∀ x, f x = 0 ∨ f x = 1 := fun x => by
      by_cases hx : x ∈ Up <;> simp [f, hx]
    have h0 : ∀ θ, sidePoint c θ 0 = c (Circle.exp θ) := fun θ => by
      simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
      exact (chartAt ℂ _).left_inv (mem_chart_source ℂ _)
    have hside : ∀ θ, c (Circle.exp θ) ∈ (chartAt ℂ (c (Circle.exp θ₀))).source →
        0 < (conj (coordVelocity c (c (Circle.exp θ₀)) (Circle.exp θ)) *
          (Complex.I * coordVelocity c (c (Circle.exp θ₀)) (Circle.exp θ))).im := fun θ hθ => by
      rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
      exact Complex.normSq_pos.2 (coordVelocity_ne_zero (hc.velocity_ne_zero 0 _) hθ)
    have hlim : ∀ᶠ θ in 𝓝 θ₀, Tendsto
        (fun ε => cut (sidePoint c θ ε) - cut (sidePoint c θ (-ε))) (𝓝[>] 0)
          (𝓝 ((R - L : ℤ) : ℝ)) := by
      filter_upwards [hLR, ((hc.contMDiff 0).continuous.continuousAt (x := θ₀)).preimage_mem_nhds
        (hU.mem_nhds hpU)] with θ ⟨hs, hσ⟩ hθU
      have h₁ : Tendsto (sidePoint c θ) (𝓝[>] 0) (𝓝 (c (Circle.exp θ))) :=
        (tendsto_sidePoint c θ).mono_left nhdsWithin_le_nhds
      have h₂ : Tendsto (fun ε => sidePoint c θ (-ε)) (𝓝[>] 0) (𝓝 (c (Circle.exp θ))) :=
        (tendsto_sidePoint c θ).comp (((continuous_neg.tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds).trans_eq (by rw [neg_zero]))
      have hGc := (hG.continuousAt (hU.mem_nhds hθU)).tendsto
      have h₃ := ((hGc.comp h₁).sub (hGc.comp h₂)).add_const ((R - L : ℤ) : ℝ)
      rw [sub_self, zero_add] at h₃
      refine h₃.congr' ?_
      filter_upwards [hσ (sidePoint c θ) (h0 θ)
        (by rw [ContinuousAt, h0]; exact tendsto_sidePoint c θ) _ (hasDerivAt_chartAt_sidePoint hs)
        (hside θ hs), h₁.eventually (hU.mem_nhds hθU), h₂.eventually (hU.mem_nhds hθU)]
        with ε ⟨_, _, e1, e2⟩ e3 e4
      simp only [Function.comp_apply]
      rw [hcut _ e3, hcut _ e4, e1, e2]
      push_cast
      ring
    -- both values are taken near the point, and a path through a straightening finds them
    obtain ⟨r, Ψ, hr, -, hΨ, hΨU, hcurve, haxis⟩ := exists_straightening_arc one_ne_zero hc
      hc.contMDiff 0 θ₀ (hU.mem_nhds hpU)
    rw [iUnion_const] at haxis
    have hfc : ContinuousOn f (U \ range c) := fun x hx => by
      refine (tendsto_nhds_of_eventually_eq ?_).mono_left nhdsWithin_le_nhds
      rcases hun.symm.subset hx with hy | hy
      · filter_upwards [hUp.mem_nhds hy] with z hz
        simp [f, hz, hy]
      · filter_upwards [hUm.mem_nhds hy] with z hz
        simp [f, disjoint_right.1 hd hz, disjoint_right.1 hd hy]
    have hval : ∀ s : ℝ, ∀ z ∈ Metric.ball (0 : ℂ) 1 ∩ {z | 0 < s * z.im},
        ∀ z' ∈ Metric.ball (0 : ℂ) 1 ∩ {z | 0 < s * z.im}, f (Ψ.symm z) = f (Ψ.symm z') := by
      intro s z hz z' hz'
      refine (((convex_ball 0 1).inter (convex_halfSpace_gt
        (s • Complex.imCLM).toLinearMap.isLinear 0)).isPreconnected).constant
          (hfc.comp (Ψ.continuousOn_symm.mono fun z hz => hΨ.target_eq.symm.subset hz.1)
            fun z hz => ?_) hz hz'
      have hzt : z ∈ Ψ.target := hΨ.target_eq.symm.subset hz.1
      refine ⟨hΨU (Ψ.map_target hzt), fun hm => ?_⟩
      have h1 := (haxis _ (Ψ.map_target hzt)).1 hm
      rw [Ψ.right_inv hzt] at h1
      have h2 : 0 < s * z.im := hz.2
      simp [h1] at h2
    have h0t : (0 : ℂ) ∈ Ψ.target := by simp [hΨ.target_eq]
    have hσ0 : Ψ.symm ((0 : ℝ) * Complex.I) = c (Circle.exp θ₀) := by
      rw [Complex.ofReal_zero, zero_mul, ← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
    have hD : HasFDerivAt (chartAt ℂ (c (Circle.exp θ₀)) ∘ Ψ.symm)
        (fderiv ℝ (chartAt ℂ (c (Circle.exp θ₀)) ∘ Ψ.symm) 0) 0 :=
      ((hΨ.contDiffOn.differentiableOn one_ne_zero).differentiableAt
        (Metric.ball_mem_nhds (0 : ℂ) one_pos)).hasFDerivAt
    set D := fderiv ℝ (chartAt ℂ (c (Circle.exp θ₀)) ∘ Ψ.symm) 0
    have hD1 : D 1 = (r : ℂ) * velocity c (Circle.exp θ₀) := by
      have h2 : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
      refine (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using hD) h2).unique
        ((hasDerivAt_curve (hc.contMDiff 0) θ₀ r).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with u hu
      simp only [Function.comp_apply, hcurve u (abs_lt.2 hu)]
    have hpos : 0 < (conj (coordVelocity c (c (Circle.exp θ₀)) (Circle.exp θ₀)) *
        D Complex.I).im := by
      have hdet := hΨ.det_pos 0 (Metric.mem_ball_self one_pos)
      have heq : D = Complex.reCLM.smulRight (D 1) + Complex.imCLM.smulRight (D Complex.I) := by
        ext z
        conv_lhs => rw [show z = z.re • (1 : ℂ) + z.im • Complex.I by simp [Complex.re_add_im]]
        rw [map_add, map_smul, map_smul]
        simp
      rw [show fderiv ℝ (chartAt ℂ (c (Circle.exp θ₀)) ∘ Ψ.symm) 0 = D from rfl, heq,
        det_reCLM_smulRight_add, hD1, map_mul, Complex.conj_ofReal, mul_assoc,
        Complex.im_ofReal_mul] at hdet
      rw [show coordVelocity c (c (Circle.exp θ₀)) (Circle.exp θ₀) = velocity c (Circle.exp θ₀) from
        tangentCoordChange_self (mem_extChartAt_source _)]
      exact pos_of_mul_pos_right hdet hr.le
    have hline : HasDerivAt (fun ε : ℝ => (ε : ℂ) * Complex.I) Complex.I 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
    have hw : HasDerivAt (fun ε : ℝ => chartAt ℂ (c (Circle.exp θ₀)) (Ψ.symm (ε * Complex.I)))
        (D Complex.I) 0 := by
      have hD' : HasFDerivAt (chartAt ℂ (c (Circle.exp θ₀)) ∘ Ψ.symm) D ((0 : ℝ) * Complex.I) := by
        rwa [Complex.ofReal_zero, zero_mul]
      exact hD'.comp_hasDerivAt (0 : ℝ) hline
    have hσ := hLR.self_of_nhds.2 (fun ε => Ψ.symm (ε * Complex.I)) hσ0
      (ContinuousAt.comp (g := Ψ.symm) (by simpa using Ψ.continuousAt_symm h0t) (by fun_prop))
      _ hw hpos
    obtain ⟨ε, ⟨-, -, hL, hR⟩, hε, hε1⟩ := (hσ.and (Ioo_mem_nhdsGT one_pos)).exists
    have hL' := hf (Ψ.symm (ε * Complex.I))
    have hR' := hf (Ψ.symm ((-ε : ℝ) * Complex.I))
    rw [hL] at hL'
    rw [hR] at hR'
    have hne : L ≠ R := by
      intro hLR
      have hoff : ∀ x ∈ Ψ.source, x ∉ range c → f x = L := fun x hx hxc => by
        have hxt : Ψ x ∈ Metric.ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hx
        have hx0 : (Ψ x).im ≠ 0 := fun h => hxc ((haxis x hx).2 h)
        have hball : ((ε : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 ∧
            (((-ε : ℝ) : ℂ) * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
          constructor <;> simpa [abs_of_pos hε] using hε1
        rw [← Ψ.left_inv hx]
        rcases lt_or_gt_of_ne hx0 with h | h
        · rw [hLR, ← hR]
          exact hval (-1) _ ⟨hxt, by simpa using h⟩ _ ⟨hball.2, by simpa using hε⟩
        · rw [← hL]
          exact hval 1 _ ⟨hxt, by simpa using h⟩ _ ⟨hball.1, by simpa using hε⟩
      obtain ⟨x, hx, hxp⟩ := mem_closure_iff_nhds.1 hclp _ (Ψ.open_source.mem_nhds hΨ.mem_source)
      obtain ⟨y, hy, hym⟩ := mem_closure_iff_nhds.1 hclm _ (Ψ.open_source.mem_nhds hΨ.mem_source)
      have h1 := hoff x hx (hun.subset (.inl hxp)).2
      have h2 := hoff y hy (hun.subset (.inr hym)).2
      simp only [f, if_pos hxp, if_neg (disjoint_right.1 hd hym)] at h1 h2
      omega
    exact ⟨R - L, by omega, hlim⟩
  choose κ hκ hκt using hloc
  refine ⟨κ 0, hκ 0, fun θ => ?_⟩
  rw [isPreconnected_univ.constant (f := κ) (fun θ₀ _ => ?_) (mem_univ 0) (mem_univ θ)]
  · exact (hκt θ).self_of_nhds
  · refine (tendsto_nhds_of_eventually_eq ?_).mono_left nhdsWithin_le_nhds
    filter_upwards [hκt θ₀] with θ hθ
    exact_mod_cast tendsto_nhds_unique (hκt θ).self_of_nhds hθ

variable {d : ℕ} {a b : Fin d → Circle → S}

/-- **Tips of fingers stop jumps.**  Let a function be constant off the circles `b` near the points
of an open set `U`, not negative there and zero at `w`, and let it jump along each of these circles
in `U` by one number.  This number is zero for the circles with tips of fingers at `w` in `U`. -/
theorem eq_zero_of_hasTips (ha : IsCurveFamily a) (hb : IsCurveFamily b) {U : Set S}
    (hU : IsOpen U) (hUa : ∀ p ∈ U, ∀ i, p ∉ range (a i)) {g : S → ℤ}
    (hg : ∀ p ∈ U ∩ offCurves (range ∘ a) (range ∘ b), ∀ᶠ z in 𝓝 p, g z = g p)
    (hpos : ∀ p ∈ U ∩ offCurves (range ∘ a) (range ∘ b), 0 ≤ g p) {w : S}
    (hw : w ∈ offCurves (range ∘ a) (range ∘ b)) (hw0 : g w = 0) {n : Fin d → ℤ}
    (hn : ∀ l θ, b l (Circle.exp θ) ∈ U → HasJump g (b l) θ (n l)) {i₀ : Fin d} {N : ℕ}
    (hN : 0 < N) (ht : HasTips b i₀ U w N) {i : Fin d} (hi : i ≠ i₀) : n i = 0 := by
  classical
  obtain ⟨F, hF, ht⟩ := ht
  have hoff : ∀ p ∈ U, p ∉ F.union → p ∈ offCurves (range ∘ a) (range ∘ b) := by
    rintro p hp hpF (h | h)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hUa p hp j hj
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact hpF (F.mem_union.2 ⟨j, (hF j).symm ▸ hj⟩)
  choose κ hκ hκt using fun l => exists_sign_cut (c := b l) ⟨fun _ => hb.injective l,
    Subsingleton.pairwise, fun _ => hb.contMDiff l, fun _ => hb.velocity_ne_zero l⟩
    (hF l ▸ F.isCut l)
  let m : Fin d → ℤ := fun l => -(κ l * n l)
  let E : S → ℝ := fun x => g x + F.combo m x
  -- with a combination of the cut functions the function has limits in `U`
  have hlim : ∀ p ∈ U, ∃ e, Tendsto E (𝓝[F.unionᶜ] p) (𝓝 e) := fun p hp => by
    obtain ⟨W, k, R, hW, hpW, hWU, hR, h⟩ := F.exists_localLift hU (f := g) (fun x hx =>
      (tendsto_nhds_of_eventually_eq (hg x ⟨hx.1, hoff x hx.1 hx.2⟩)).mono_left
        nhdsWithin_le_nhds) hp
    have hRp := (hR.continuousAt (hW.mem_nhds hpW)).tendsto
    have hk : ∀ l, p ∈ F.curve l → (m - k) l = 0 := fun l hl => by
      obtain ⟨u, hu⟩ := (hF l).subset hl
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      have h₁ : Tendsto (sidePoint (b l) θ) (𝓝[>] 0) (𝓝 p) :=
        hu ▸ (tendsto_sidePoint (b l) θ).mono_left nhdsWithin_le_nhds
      have h₂ : Tendsto (fun ε => sidePoint (b l) θ (-ε)) (𝓝[>] 0) (𝓝 p) :=
        hu ▸ (tendsto_sidePoint (b l) θ).comp (((continuous_neg.tendsto (0 : ℝ)).mono_left
          nhdsWithin_le_nhds).trans_eq (by rw [neg_zero]))
      have hrest : ContinuousAt (F.combo (Function.update k l 0)) p :=
        F.continuousAt_combo _ fun j hj => by simp [F.eq_of_mem hj hl]
      have h₃ := (((hRp.sub hrest.tendsto).comp h₁).sub ((hRp.sub hrest.tendsto).comp h₂))
      rw [sub_self] at h₃
      have h₄ := ((hκt l θ).const_mul (k l : ℝ)).const_add (n l : ℝ)
      have h₅ := tendsto_nhds_unique (h₄.congr' ?_) h₃
      · have h₆ : n l + k l * κ l = 0 := by exact_mod_cast h₅
        simp only [Pi.sub_apply, m]
        rcases hκ l with e | e <;> rw [e] at h₆ ⊢ <;> linarith
      · have hside := Stab.eventually_sidePoint_mem_offCurves hb ha (k := l) (θ := θ)
          (hu ▸ hUa p hp)
        filter_upwards [hn l θ (hu ▸ hp), hside, h₁.eventually (hW.mem_nhds hpW),
          h₂.eventually (hW.mem_nhds hpW)] with ε e₁ e₂ e₃ e₄
        have hF' : ∀ x ∈ offCurves (range ∘ b) (range ∘ a), x ∉ F.union := fun x hx hxF => by
          obtain ⟨j, hj⟩ := F.mem_union.1 hxF
          exact hx (.inl (mem_iUnion.2 ⟨j, (hF j).subset hj⟩))
        have e₅ := h _ e₃ (hF' _ e₂.1)
        have e₆ := h _ e₄ (hF' _ e₂.2)
        have e₇ : (g (sidePoint (b l) θ ε) : ℝ) - g (sidePoint (b l) θ (-ε)) = n l := by
          exact_mod_cast e₁
        simp only [Function.comp_apply]
        rw [← e₅, ← e₆, F.combo_eq_add k l, F.combo_eq_add k l (sidePoint (b l) θ (-ε)), ← e₇]
        ring
    refine ⟨R p + F.combo (m - k) p, ((hRp.add (F.continuousAt_combo _ hk).tendsto).mono_left
      nhdsWithin_le_nhds).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hW.mem_nhds hpW)] with x hx hxW
    rw [← h x hxW hx, F.combo_sub]
    ring
  have hd := F.dense_compl_union
  let L : S → ℝ := extendFrom F.unionᶜ E
  have hL : ContinuousOn L U := continuousOn_extendFrom (fun p _ => hd p) hlim
  have hLe : ∀ p ∈ U, p ∉ F.union → L p = g p + F.combo m p := fun p hp hpF => by
    obtain ⟨e, he⟩ := hlim p hp
    exact (extendFrom_eq (hd p) he).trans (tendsto_nhds_unique
      (he.mono_left (pure_le_nhdsWithin hpF)) (tendsto_pure_nhds E p))
  have hLm : ∀ p ∈ U, (L p : AddCircle (1 : ℝ)) = (F.combo m p : AddCircle (1 : ℝ)) :=
    fun p hp => by
    have := mem_closure_iff_nhdsWithin_neBot.1 (hd p)
    obtain ⟨e, he⟩ := hlim p hp
    rw [show L p = e from extendFrom_eq (hd p) he]
    refine tendsto_nhds_unique (((AddCircle.continuous_mk' 1).tendsto e).comp he)
      ((((F.continuous_coe_combo m).tendsto p).mono_left nhdsWithin_le_nhds).congr fun x => ?_)
    show _ = ((g x + F.combo m x : ℝ) : AddCircle (1 : ℝ))
    rw [AddCircle.coe_add, (AddCircle.coe_eq_zero_iff 1 (x := (g x : ℝ))).2 ⟨g x, by simp⟩,
      zero_add]
  -- along the paths to the tips it changes by the coefficient
  have key : ∀ e : ℝ, e = 1 ∨ e = -1 → 0 ≤ (m i : ℝ) * (e * N) := fun e he => by
    obtain ⟨y, hy, γ, hγ, h1, h2⟩ := ht i hi e he
    have hwF : w ∉ F.union := fun h => by
      obtain ⟨j, hj⟩ := F.mem_union.1 h
      exact hw (.inr (mem_iUnion.2 ⟨j, (hF j).subset hj⟩))
    have hyU : y ∈ U := by simpa using hγ 1
    have hwU : w ∈ U := by simpa using hγ 0
    have h := sum_mul_crossing F m γ ⟨fun t => L (γ t), hL.comp_continuous γ.continuous hγ⟩
      fun t => hLm _ (hγ t)
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [h2 j hj, mul_zero])
      fun h => absurd (Finset.mem_univ i) h, h1] at h
    simp only [ContinuousMap.coe_mk, Path.target, Path.source, hLe y hyU hy, hLe w hwU hwF, hw0,
      add_sub_cancel_right, Int.cast_zero, sub_zero] at h
    rw [h]
    exact_mod_cast hpos y ⟨hyU, hoff y hyU hy⟩
  have h1 := key 1 (Or.inl rfl)
  have h2 := key (-1) (Or.inr rfl)
  have h3 : (m i : ℝ) * N = 0 := by linarith
  have h4 : κ i * n i = 0 := by
    simpa [m, hN.ne'] using h3
  refine (mul_eq_zero.1 h4).resolve_left fun h => ?_
  have := hκ i
  omega

variable [Nonempty S] {y : SymmetricProductSpace S d} {t τ : Fin d → ℝ} {P : Fin d → Set ℝ}

/-- **No turns round circles with tips.**  The boundary of a class with positive domain between
generators on arcs does not run round the circles with tips of fingers, when the domain is zero at
`w` and the tips are off the arcs. -/
theorem hasJump_zero_of_hasTips (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    {ψ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) y
      (SymmetricProductSpace.mk fun k => b k (Circle.exp (t k)))} {g : S → ℤ}
    (hg : IsDomain (range ∘ a) (range ∘ b) ψ g)
    (hpos : ∀ p ∈ offCurves (range ∘ a) (range ∘ b), 0 ≤ g p) {w : S}
    (hw : w ∈ offCurves (range ∘ a) (range ∘ b)) (hw0 : g w = 0)
    (hP : ∀ l, (P l).OrdConnected) (hPτ : ∀ l, P l ⊆ Ioo (τ l) (τ l + 2 * π))
    (ht : ∀ l, t l ∈ P l) (hτ : ∀ l i, b l (Circle.exp (τ l)) ∉ range (a i))
    (hy : ∃ q, SymmetricProductSpace.mk q = y ∧ ∀ k, ∃ l, ∃ θ ∈ P l, q k = b l (Circle.exp θ))
    {U : Set S} (hU : IsOpen U) (hUa : ∀ p ∈ U, ∀ i, p ∉ range (a i))
    (hUP : ∀ l, ∀ θ ∈ P l, b l (Circle.exp θ) ∉ U) {i₀ : Fin d} {N : ℕ} (hN : 0 < N)
    (htip : HasTips b i₀ U w N) {l : Fin d} (hl : l ≠ i₀) : HasJump g (b l) (τ l) 0 := by
  obtain ⟨φ, m, hφ, -, -, -, hj⟩ := exists_turns ha hb hg hy
  have hzero : ∀ l θ, (∀ n : ℤ, θ + n * (2 * π) ∉ P l) → crossCount θ (t l) (φ l) = 0 :=
    fun l θ h => FarFloer.Cosmetic.crossCount_eq_zero fun n hn =>
      h n ((hP l).uIcc_subset (ht l) (hφ l) hn)
  have hm := eq_zero_of_hasTips ha hb hU hUa (fun p hp => hg.eventually_eq ha hb hp.2)
    (fun p hp => hpos p hp.2) hw hw0 (n := m) (fun l θ hθ => by
      have h0 := hzero l θ fun n hn => hUP l _ hn
        ((congrArg (b l) (Circle.exp_eq_exp.2 ⟨n, rfl⟩)).symm ▸ hθ)
      simpa only [h0, zero_add] using hj l θ (hUa _ hθ)) hN htip hl
  have h := hj l (τ l) (hτ l)
  rwa [hm, add_zero, hzero l (τ l) fun n hn => ?_] at h
  have h1 := (hPτ l hn).1
  have h2 := (hPτ l hn).2
  have hπ := Real.two_pi_pos
  have h3 : (0 : ℝ) < n := by nlinarith
  have h4 : (n : ℝ) < 1 := by nlinarith
  have h3 : 0 < n := by exact_mod_cast h3
  have h4 : n < 1 := by exact_mod_cast h4
  omega

end RefinedNotions.OpenBookClass

end

import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Chord

/-!
# Bigons that can be pushed off, and discs cleared of curves

Inside a bigon of two crossing curve systems there is one whose open lower side misses the first
system and into whose corners that system does not run. A disc whose rim lies in the second system
is missed by the first when there is no bigon and no trivial circle.

## Main results

* `Canon.Sutured.IsBigon.exists_free`
* `Canon.Sutured.Piece.disjoint_image_closedBall`
* `Canon.Sutured.IsBigon.mapsTo_diff_straight`
-/

noncomputable section

open Set Filter Function Metric Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured

/-- A point of the lower half of the circle has an angle between `π` and `2π`. -/
private theorem exists_angle {v : ℂ} (hv : ‖v‖ = 1) (him : v.im ≤ 0) :
    ∃ a ∈ Icc π (2 * π), (Circle.exp a : ℂ) = v := by
  have hexp : (Circle.exp v.arg : ℂ) = v := by
    rw [Circle.coe_exp]
    simpa [hv] using Complex.norm_mul_exp_arg_mul_I v
  rcases lt_or_ge v.arg 0 with h | h
  · exact ⟨v.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg v], by linarith⟩, by
      rwa [Circle.exp_add, Circle.exp_two_pi, mul_one]⟩
  · rcases eq_or_ne v.arg 0 with h0 | h0
    · exact ⟨2 * π, ⟨by linarith [Real.pi_pos], le_rfl⟩, by
        rwa [Circle.exp_two_pi, ← Circle.exp_zero, ← h0]⟩
    · have hz : v.im = 0 := le_antisymm him (Complex.arg_nonneg_iff.1 h)
      have hre : v.re < 0 := by
        by_contra hre
        exact h0 (Complex.arg_eq_zero_iff.2 ⟨not_lt.1 hre, hz⟩)
      exact ⟨π, ⟨le_rfl, by linarith [Real.pi_pos]⟩, by
        rwa [← Complex.arg_eq_pi_iff.2 ⟨hre, hz⟩]⟩

/-- The imaginary part of a point of the lower half circle. -/
private theorem im_exp_nonpos {a : ℝ} (ha : a ∈ Icc π (2 * π)) :
    (Circle.exp a : ℂ).im ≤ 0 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have := Real.sin_nonneg_of_nonneg_of_le_pi (x := a - π) (by linarith [ha.1]) (by linarith [ha.2])
  rw [Real.sin_sub_pi] at this
  linarith

/-- The imaginary part of an inner point of the lower half circle. -/
private theorem im_exp_neg {a : ℝ} (ha : a ∈ Ioo π (2 * π)) : (Circle.exp a : ℂ).im < 0 := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have := Real.sin_pos_of_pos_of_lt_pi (x := a - π) (by linarith [ha.1]) (by linarith [ha.2])
  rw [Real.sin_sub_pi] at this
  linarith

/-- A lower point of a bigon other than its corners. -/
private theorem ne_corners {z : ℂ} (hz : z.im < 0) : z ≠ 1 ∧ z ≠ -1 :=
  ⟨fun e => by simp [e] at hz, fun e => by simp [e] at hz⟩

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
variable {P : Piece N} {A B : Set N} {g : ℂ → N}

/-- Through a point of a curve inside a disc runs a chord when the component of the curve meets
the rim twice. -/
theorem IsCurve.exists_chord_through (hA : P.IsCurve A) (hg : IsDiscMap g)
    (hgE : MapsTo g (closedBall 0 1) P.edge) {u : ℂ} (hu : u ∈ ball 0 1) (huA : g u ∈ A)
    (hmeet : (connectedComponentIn A (g u) ∩ g '' sphere 0 1).Nontrivial) :
    ∃ e : ℝ → ℂ, IsDiscArc e ∧ MapsTo (g ∘ e) (Icc 0 1) A := by
  classical
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have hZ : HasPlaneCharts {y : N // P.height y = 0} := hasPlaneCharts_of_chartedSpace_euclidean
  have huc : u ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hu
  set gZ : ℂ → {y : N // P.height y = 0} := fun v =>
    if h : v ∈ closedBall (0 : ℂ) 1 then ⟨g v, hgE h⟩ else ⟨g u, hgE huc⟩
  have hgv : ∀ v ∈ closedBall (0 : ℂ) 1, (gZ v : N) = g v := fun v hv => by
    simp only [gZ, dif_pos hv]
  have hgZ : IsDiscMap gZ :=
    ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hg.continuousOn.congr hgv),
      fun v hv w hw h => hg.injOn hv hw (by rw [← hgv v hv, ← hgv w hw, h])⟩
  set I := gZ '' ball 0 1
  have hIo : IsOpen I := hgZ.isOpen_image_ball hZ
  obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq
    (P.isCompact_edge.of_isClosed_subset hA.isClosed hA.subset_edge) hA.hasArcs huA
  obtain ⟨θ, hθ⟩ : g u ∈ range γ := hγr ▸ mem_connectedComponentIn huA
  obtain ⟨y, -, rfl⟩ := exists_exp_pi_mul_eq θ
  have hγA : ∀ v, γ v ∈ A := fun v =>
    connectedComponentIn_subset A (g u) (hγr.subset (mem_range_self v))
  set τ : ℝ → {y : N // P.height y = 0} := fun t =>
    ⟨γ (Circle.exp (π * y + 2 * π * t)), hA.subset_edge (hγA _)⟩
  have hτc : Continuous τ := (γ.continuous.comp (by fun_prop)).subtype_mk _
  have hτ0 : τ 0 = gZ u := Subtype.ext (by simp [τ, hθ, hgv u huc])
  have hτp : ∀ t, τ (t + 1) = τ t := fun t => Subtype.ext (by
    simp only [τ, mul_add, mul_one, ← add_assoc, Circle.exp_add, Circle.exp_two_pi])
  have hτi : ∀ s t, |s - t| < 1 → τ s = τ t → s = t := fun s t hst h => by
    have := eq_of_exp_eq_exp (a := π * y + 2 * π * s) (b := π * y + 2 * π * t) (by
      rw [show π * y + 2 * π * s - (π * y + 2 * π * t) = 2 * π * (s - t) by ring, abs_mul,
        abs_of_pos Real.two_pi_pos]
      exact mul_lt_of_lt_one_right Real.two_pi_pos hst) (hγi (congrArg Subtype.val h))
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (add_left_cancel this)
  have hτ0I : τ 0 ∈ I := hτ0 ▸ mem_image_of_mem gZ hu
  -- times of the points of the rim
  have hrim : ∀ p ∈ connectedComponentIn A (g u) ∩ g '' sphere 0 1,
      ∃ t ∈ Icc (0 : ℝ) 1, τ t ∉ I ∧ (τ t : N) = p := fun p ⟨hp, v, hv, hvp⟩ => by
    obtain ⟨θ', hθ'⟩ := hγr.symm.subset hp
    obtain ⟨x, -, rfl⟩ := exists_exp_pi_mul_eq θ'
    set t := toIcoMod one_pos 0 ((π * x - π * y) / (2 * π))
    have ht := toIcoMod_mem_Ico one_pos (0 : ℝ) ((π * x - π * y) / (2 * π))
    have hτt : (τ t : N) = p := by
      show γ (Circle.exp (π * y + 2 * π * t)) = p
      rw [← hθ']
      refine congrArg γ (Circle.exp_eq_exp.2 ⟨-toIcoDiv one_pos 0 ((π * x - π * y) / (2 * π)), ?_⟩)
      simp only [t, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, mul_one]
      field_simp
      push_cast
      ring
    refine ⟨t, ⟨ht.1, by linarith [ht.2]⟩, ?_, hτt⟩
    rintro ⟨v', hv', e⟩
    have hvv : v' = v := hg.injOn (ball_subset_closedBall hv') (sphere_subset_closedBall hv)
      (by rw [← hgv v' (ball_subset_closedBall hv'), e, hτt, hvp])
    rw [hvv, mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hv] at hv'
    exact lt_irrefl _ hv'
  set S := Icc (0 : ℝ) 1 ∩ τ ⁻¹' Iᶜ
  have hScl : IsClosed S := isClosed_Icc.inter (hIo.isClosed_compl.preimage hτc)
  obtain ⟨p, hp, p', hp', hpp⟩ := hmeet
  obtain ⟨t, ht, htI, htp⟩ := hrim p hp
  obtain ⟨t', ht', htI', htp'⟩ := hrim p' hp'
  have hSne : S.Nonempty := ⟨t, ht, htI⟩
  have hSb : BddBelow S := ⟨0, fun t h => h.1.1⟩
  have hSa : BddAbove S := ⟨1, fun t h => h.1.2⟩
  set T₁ := sInf S
  set T₂ := sSup S
  have hT₁ : T₁ ∈ S := hScl.csInf_mem hSne hSb
  have hT₂ : T₂ ∈ S := hScl.csSup_mem hSne hSa
  have hT12 : T₁ < T₂ := by
    rcases (csInf_le_csSup hSne hSb hSa).lt_or_eq with h | h
    · exact h
    · have e1 : t = T₁ := le_antisymm ((le_csSup hSa ⟨ht, htI⟩).trans h.ge)
        (csInf_le hSb ⟨ht, htI⟩)
      have e2 : t' = T₁ := le_antisymm ((le_csSup hSa ⟨ht', htI'⟩).trans h.ge)
        (csInf_le hSb ⟨ht', htI'⟩)
      exact absurd (htp.symm.trans ((e1.trans e2.symm) ▸ htp')) hpp
  have h1I : τ 1 ∈ I := by rw [show (1 : ℝ) = 0 + 1 by ring, hτp]; exact hτ0I
  have hT₁0 : 0 < T₁ := lt_of_le_of_ne hT₁.1.1 fun e => hT₁.2 (e ▸ hτ0I)
  have hT₂1 : T₂ < 1 := lt_of_le_of_ne hT₂.1.2 fun e => hT₂.2 (e ▸ h1I)
  have hmid : ∀ s ∈ Ioo (T₂ - 1) T₁, τ s ∈ I := fun s hs => by
    by_contra h
    rcases le_or_gt 0 s with h0 | h0
    · exact hs.2.not_ge (csInf_le hSb ⟨⟨h0, by linarith [hs.2, hT₁.1.2]⟩, h⟩)
    · have := le_csSup hSa (show s + 1 ∈ S from
        ⟨⟨by linarith [hs.1, hT₂.1.1], by linarith⟩, by rw [mem_preimage, hτp]; exact h⟩)
      linarith [hs.1]
  set σ : ℝ → {y : N // P.height y = 0} := fun s => τ (T₂ - 1 + s * (T₁ - T₂ + 1))
  have hlen : 0 < T₁ - T₂ + 1 := by linarith
  have hσc : Continuous σ := hτc.comp (by fun_prop)
  have hσI : ∀ s ∈ Ioo (0 : ℝ) 1, σ s ∈ I := fun s hs =>
    hmid _ ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hσcl : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ gZ '' closedBall 0 1 := fun s hs =>
    closure_minimal (image_mono ball_subset_closedBall) hgZ.isCompact_image.isClosed
      (map_mem_closure hσc (by rwa [closure_Ioo zero_ne_one] : s ∈ closure (Ioo (0 : ℝ) 1)) hσI)
  set e : ℝ → ℂ := fun s => invFunOn gZ (closedBall 0 1) (σ s)
  have hev : ∀ s ∈ Icc (0 : ℝ) 1, gZ (e s) = σ s ∧ e s ∈ closedBall 0 1 := fun s hs =>
    ⟨invFunOn_eq (hσcl s hs), invFunOn_mem (hσcl s hs)⟩
  have hend : ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ I → ‖e s‖ = 1 := fun s hs hsI => by
    obtain ⟨h1, h2⟩ := hev s hs
    rcases (mem_closedBall_zero_iff.1 h2).lt_or_eq with h | h
    · exact absurd ⟨_, mem_ball_zero_iff.2 h, h1⟩ hsI
    · exact h
  refine ⟨e, ⟨?_, fun a ha b hb h => ?_, hend 0 (left_mem_Icc.2 zero_le_one) ?_,
    hend 1 (right_mem_Icc.2 zero_le_one) ?_, fun s hs => ?_⟩, fun s hs => ?_⟩
  · exact (continuousOn_invFunOn (isCompact_closedBall _ _) hgZ.continuousOn hgZ.injOn).comp
      hσc.continuousOn hσcl
  · have h' : σ a = σ b := by rw [← (hev a ha).1, h, (hev b hb).1]
    have hab : |(a - b) * (T₁ - T₂ + 1)| < 1 := by
      have h1 : |a - b| ≤ 1 := abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      rw [abs_mul, abs_of_pos hlen]
      nlinarith
    have := hτi _ _ (by rwa [show T₂ - 1 + a * (T₁ - T₂ + 1) - (T₂ - 1 + b * (T₁ - T₂ + 1)) =
      (a - b) * (T₁ - T₂ + 1) by ring]) h'
    exact mul_right_cancel₀ hlen.ne' (add_left_cancel this)
  · show τ (T₂ - 1 + 0 * _) ∉ I
    rw [zero_mul, add_zero, ← hτp, sub_add_cancel]
    exact hT₂.2
  · show τ (T₂ - 1 + 1 * _) ∉ I
    rw [show T₂ - 1 + 1 * (T₁ - T₂ + 1) = T₁ by ring]
    exact hT₁.2
  · obtain ⟨h1, h2⟩ := hev s (Ioo_subset_Icc_self hs)
    obtain ⟨v, hv, hvσ⟩ := hσI s hs
    rwa [hgZ.injOn h2 (ball_subset_closedBall hv) (h1.trans hvσ.symm)]
  · obtain ⟨h1, h2⟩ := hev s hs
    rw [comp_apply, ← hgv _ h2, h1]
    exact hγA _

omit [T2Space N] in
/-- Near a point of an open rim arc that lies in a curve system the system is that arc. -/
theorem IsCurve.exists_isOpen_inter_subset_rimArc (hA : P.IsCurve A) (hg : IsDiscMap g) {a b : ℝ}
    (hab : b ≤ a + 2 * π) (hsub : MapsTo (fun s => g (Circle.exp s)) (Ioo a b) A) {s : ℝ}
    (hs : s ∈ Ioo a b) :
    ∃ O, IsOpen O ∧ g (Circle.exp s) ∈ O ∧
      A ∩ O ⊆ (fun s => g (Circle.exp s)) '' Ioo a b := by
  classical
  set F : ℝ → A := fun t => if h : g (Circle.exp t) ∈ A then ⟨_, h⟩ else ⟨_, hsub hs⟩
  have hF : ∀ t ∈ Ioo a b, (F t : N) = g (Circle.exp t) := fun t ht => by
    simp only [F, dif_pos (show g (Circle.exp t) ∈ A from hsub ht)]
  have hFc : ContinuousOn F (Ioo a b) := IsInducing.subtypeVal.continuousOn_iff.2
    ((hg.continuousOn.comp (Continuous.continuousOn (by fun_prop))
      fun t _ => mem_closedBall_zero_iff.2 (Circle.norm_coe (Circle.exp t)).le).congr hF)
  have hFi : InjOn F (Ioo a b) := fun x hx y hy h => by
    have h' := congrArg Subtype.val h
    rw [hF x hx, hF y hy] at h'
    exact eq_of_exp_eq_exp (abs_lt.2 ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩)
      (Subtype.ext (hg.injOn (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
        (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le) h'))
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hA.hasArcs.isOpen_image isOpen_Ioo hFc hFi)
  refine ⟨O, hO, ?_, ?_⟩
  · have : F s ∈ Subtype.val ⁻¹' O := hOe.ge (mem_image_of_mem F hs)
    rwa [mem_preimage, hF s hs] at this
  · rintro x ⟨hxA, hxO⟩
    obtain ⟨t, ht, htx⟩ : (⟨x, hxA⟩ : A) ∈ F '' Ioo a b := hOe.le hxO
    exact ⟨t, ht, (hF t ht).symm.trans (congrArg Subtype.val htx)⟩

omit [T2Space N] in
/-- A chord does not end inside a side of the rim that lies in the curve. -/
private theorem im_end_nonpos (hA : P.IsCurve A) (hg : IsDiscMap g)
    (hup : MapsTo g {z | ‖z‖ = 1 ∧ 0 ≤ z.im} A) {e : ℝ → ℂ} (he : IsDiscArc e)
    (heA : MapsTo (g ∘ e) (Icc 0 1) A) : (e 1).im ≤ 0 := by
  by_contra him
  push Not at him
  have harg : (e 1).arg ∈ Ioo 0 π := ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.2 him.le) fun h => by
    have := Complex.arg_eq_zero_iff.1 h.symm
    linarith [this.2], Complex.arg_lt_pi_iff.2 (.inr him.ne')⟩
  have hexp : (Circle.exp (e 1).arg : ℂ) = e 1 := by
    rw [Circle.coe_exp]
    simpa [he.norm_one] using Complex.norm_mul_exp_arg_mul_I (e 1)
  obtain ⟨O, hO, hend, hOs⟩ := hA.exists_isOpen_inter_subset_rimArc hg
    (a := 0) (b := π) (by linarith [Real.pi_pos]) (fun s hs => hup ⟨Circle.norm_coe _, by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le hs.2.le⟩) harg
  rw [hexp] at hend
  have hmaps : MapsTo e (Icc 0 1) (closedBall 0 1) := fun t ht => by
    rcases eq_or_ne t 0 with rfl | h0
    · exact mem_closedBall_zero_iff.2 he.norm_zero.le
    rcases eq_or_ne t 1 with rfl | h1
    · exact mem_closedBall_zero_iff.2 he.norm_one.le
    exact ball_subset_closedBall
      (he.mapsTo ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩)
  have hev : ∀ᶠ t in 𝓝[Ioo 0 1] (1 : ℝ), g (e t) ∈ O :=
    ((hg.continuousOn.comp he.continuousOn hmaps) 1 (right_mem_Icc.2 zero_le_one)).mono
      Ioo_subset_Icc_self (hO.mem_nhds hend)
  have : (𝓝[Ioo 0 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
  obtain ⟨t, htO, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨s, hs, hst⟩ := hOs ⟨heA (Ioo_subset_Icc_self ht), htO⟩
  have h := hg.injOn (ball_subset_closedBall (he.mapsTo ht))
    (mem_closedBall_zero_iff.2 (Circle.norm_coe (Circle.exp s)).le)
    hst.symm
  exact (mem_ball_zero_iff.1 (he.mapsTo ht)).ne (h ▸ Circle.norm_coe _)

/-- Inside a bigon there is one whose open lower side misses the first system. -/
private theorem exists_lower_free (hA : P.IsCurve A) (hB : P.IsCurve B) (hAB : P.Crosses A B)
    (hg : IsBigon A B g) (hgE : MapsTo g (closedBall 0 1) P.edge) :
    ∃ g', IsBigon A B g' ∧ g' '' closedBall 0 1 ⊆ g '' closedBall 0 1 ∧
      ∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → g' z ∉ A := by
  have hfin := finite_inter hA hB hAB
  induction hk : ((A ∩ B) ∩ g '' {z : ℂ | ‖z‖ = 1 ∧ z.im < 0}).ncard using Nat.strong_induction_on
    generalizing g with
  | _ k ih =>
    by_cases hfree : ∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → g z ∉ A
    · exact ⟨g, hg, subset_rfl, hfree⟩
    push Not at hfree
    obtain ⟨w, hw, hwim, hwA⟩ := hfree
    obtain ⟨e, he, he0, heA⟩ := hA.exists_chord hAB hg.isDiscMap hgE hw hwA (by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hwim)] with v hv hv'
      exact hg.lower ⟨mem_sphere_zero_iff_norm.1 hv, le_of_lt hv'⟩)
    have he1 := im_end_nonpos hA hg.isDiscMap hg.upper he heA
    obtain ⟨a, ha, hae⟩ := exists_angle hw hwim.le
    obtain ⟨b, hb, hbe⟩ := exists_angle he.norm_one he1
    have haI : a ∈ Ioo π (2 * π) := ⟨lt_of_le_of_ne ha.1 fun h => by
        rw [← hae, ← h] at hwim
        simp [Circle.coe_exp, Complex.exp_pi_mul_I] at hwim,
      lt_of_le_of_ne ha.2 fun h => by
        rw [← hae, h, Circle.exp_two_pi] at hwim
        simp at hwim⟩
    have hab : a ≠ b := fun h => zero_ne_one (α := ℝ) (he.injOn (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (by rw [he0, ← hae, h, hbe]))
    obtain ⟨e', he', heA', α, β, hαβ, hα, hβ, hor, hαe, hβe⟩ : ∃ e' : ℝ → ℂ, IsDiscArc e' ∧
        MapsTo (g ∘ e') (Icc 0 1) A ∧ ∃ α β, α < β ∧ π ≤ α ∧ β ≤ 2 * π ∧ (α = a ∨ β = a) ∧
          (Circle.exp α : ℂ) = e' 0 ∧ (Circle.exp β : ℂ) = e' 1 := by
      rcases hab.lt_or_gt with h | h
      · exact ⟨e, he, heA, a, b, h, ha.1, hb.2, .inl rfl, hae.trans he0.symm, hbe⟩
      · exact ⟨_, he.reverse, fun t ht => heA ⟨by linarith [ht.2], by linarith [ht.1]⟩, b, a, h,
          hb.1, ha.2, .inr rfl, by simpa using hbe, by simpa [he0] using hae⟩
    obtain ⟨g', hg', hsub, h1, h2, -⟩ := exists_isBigon_of_chord hg.isDiscMap he' hαβ
      (by linarith [Real.pi_pos]) hαe hβe
    have hlow : (fun s => g (Circle.exp s)) '' Icc α β ⊆ B := by
      rintro _ ⟨s, hs, rfl⟩
      exact hg.lower ⟨Circle.norm_coe _, im_exp_nonpos ⟨hα.trans hs.1, hs.2.trans hβ⟩⟩
    have hg'' : IsBigon A B g' := hg'.mono (image_subset_iff.2 heA') hlow
    have hinner : ∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → ∃ s ∈ Ioo α β, g' z = g (Circle.exp s) :=
      fun z hz hzim => by
        obtain ⟨s, hs, hsz⟩ := hg'.lower ⟨hz, hzim.le⟩
        have hzc := mem_closedBall_zero_iff.2 hz.le
        obtain ⟨n1, n2⟩ := ne_corners hzim
        refine ⟨s, ⟨lt_of_le_of_ne hs.1 fun h => n1 (hg'.isDiscMap.injOn hzc (by simp) ?_),
          lt_of_le_of_ne hs.2 fun h => n2 (hg'.isDiscMap.injOn hzc (by simp) ?_)⟩, hsz.symm⟩
        · rw [h1, ← hαe, ← hsz, h]
        · rw [h2, ← hβe, ← hsz, h]
    obtain ⟨g'', hb'', hs'', hf''⟩ :
        ∃ g'', IsBigon A B g'' ∧ g'' '' closedBall 0 1 ⊆ g' '' closedBall 0 1 ∧
          ∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → g'' z ∉ A := by
      refine ih _ ?_ hg'' (fun z hz => ?_) rfl
      swap
      · obtain ⟨v, hv, e⟩ := hsub (mem_image_of_mem g' hz)
        exact e ▸ hgE hv
      rw [← hk]
      refine ncard_lt_ncard ⟨fun x hx => ?_, fun hle => ?_⟩ (hfin.subset inter_subset_left)
      · obtain ⟨z, ⟨hz, hzim⟩, rfl⟩ := hx.2
        obtain ⟨s, hs, hsz⟩ := hinner z hz hzim
        exact ⟨hx.1, ⟨_, ⟨Circle.norm_coe _,
          im_exp_neg ⟨hα.trans_lt hs.1, hs.2.trans_le hβ⟩⟩, hsz.symm⟩⟩
      · obtain ⟨z, ⟨hz, hzim⟩, hzw⟩ :=
          (hle ⟨⟨hwA, hg.lower ⟨hw, hwim.le⟩⟩, w, ⟨hw, hwim⟩, rfl⟩).2
        obtain ⟨s, hs, hsz⟩ := hinner z hz hzim
        have hsa : s = a := eq_of_exp_eq_exp (abs_lt.2 ⟨by linarith [hs.1, haI.2, Real.pi_pos],
          by linarith [hs.2, haI.1, Real.pi_pos]⟩) (Subtype.ext (by
            rw [hae]
            exact hg.isDiscMap.injOn (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
              (mem_closedBall_zero_iff.2 hw.le) (hsz.symm.trans hzw)))
        rcases hor with h | h
        · linarith [hs.1]
        · linarith [hs.2]
    exact ⟨g'', hb'', hs''.trans hsub, hf''⟩

end Piece

namespace IsBigon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
variable {P : Piece N} {A B : Set N} {g : ℂ → N}

/-- Inside a bigon of crossing systems there is one whose open lower side misses the first and
into whose corners the first does not run. -/
theorem exists_free (hA : P.IsCurve A) (hB : P.IsCurve B) (hAB : P.Crosses A B)
    (hg : IsBigon A B g) (hgE : MapsTo g (closedBall 0 1) P.edge) :
    ∃ g', IsBigon A B g' ∧ g' '' closedBall 0 1 ⊆ g '' closedBall 0 1 ∧
      (∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → g' z ∉ A) ∧
      ∀ z : ℂ, (z = 1 ∨ z = -1) → g' z ∉ closure (A ∩ g' '' ball 0 1) := by
  obtain ⟨g₁, hg₁, hsub₁, hfree⟩ := Piece.exists_lower_free hA hB hAB hg hgE
  have hgE₁ : MapsTo g₁ (closedBall 0 1) P.edge := fun z hz => by
    obtain ⟨v, hv, e⟩ := hsub₁ (mem_image_of_mem g₁ hz)
    exact e ▸ hgE hv
  -- a component that misses the inside is not near it
  have hclean : ∀ (h : ℂ → N) (z : ℂ), h z ∈ A →
      Disjoint (connectedComponentIn A (h z)) (h '' ball 0 1) →
      h z ∉ closure (A ∩ h '' ball 0 1) := fun h z hzA hd hcl => by
    obtain ⟨O, hO, hzO, hOc⟩ := hA.exists_nhds_subset_component hzA
    obtain ⟨x, hxO, hxA, hxb⟩ := mem_closure_iff.1 hcl O hO hzO
    exact disjoint_left.1 hd (hOc ⟨hxA, hxO⟩) hxb
  have hup : ∀ z : ℂ, (z = 1 ∨ z = -1) → ‖z‖ = 1 ∧ 0 ≤ z.im := by
    rintro z (rfl | rfl) <;> simp
  have hcomp : ∀ z : ℂ, (z = 1 ∨ z = -1) →
      connectedComponentIn A (g₁ z) = connectedComponentIn A (g₁ 1) := fun z hz => by
    have harc : IsPreconnected ((fun s => g₁ (Circle.exp s)) '' Icc 0 π) :=
      isPreconnected_Icc.image _ (hg₁.isDiscMap.continuousOn.comp
        (Continuous.continuousOn (by fun_prop))
        fun s _ => mem_closedBall_zero_iff.2 (Circle.norm_coe (Circle.exp s)).le)
    have hsubA : (fun s => g₁ (Circle.exp s)) '' Icc 0 π ⊆ A := by
      rintro _ ⟨s, hs, rfl⟩
      refine hg₁.upper ⟨Circle.norm_coe _, ?_⟩
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    have h1 : g₁ 1 ∈ (fun s => g₁ (Circle.exp s)) '' Icc 0 π :=
      ⟨0, left_mem_Icc.2 Real.pi_pos.le, by simp⟩
    have hzm : g₁ z ∈ (fun s => g₁ (Circle.exp s)) '' Icc 0 π := by
      rcases hz with rfl | rfl
      exacts [h1, ⟨π, right_mem_Icc.2 Real.pi_pos.le, by simp⟩]
    exact (connectedComponentIn_eq (harc.subset_connectedComponentIn h1 hsubA hzm)).symm
  have h1A : g₁ 1 ∈ A := hg₁.upper (hup 1 (.inl rfl))
  by_cases hin : Disjoint (connectedComponentIn A (g₁ 1)) (g₁ '' ball 0 1)
  · exact ⟨g₁, hg₁, hsub₁, hfree,
      fun z hz => hclean g₁ z (hg₁.upper (hup z hz)) (hcomp z hz ▸ hin)⟩
  obtain ⟨_, hxC, u, hu, rfl⟩ := not_disjoint_iff.1 hin
  have hmeet : (connectedComponentIn A (g₁ u) ∩ g₁ '' sphere 0 1).Nontrivial := by
    rw [← connectedComponentIn_eq hxC]
    refine ⟨g₁ 1, ⟨mem_connectedComponentIn h1A, mem_image_of_mem _ (by simp)⟩, g₁ (-1),
      ⟨hcomp (-1) (.inr rfl) ▸ mem_connectedComponentIn (hg₁.upper (hup _ (.inr rfl))),
        mem_image_of_mem _ (by simp)⟩, fun h => ?_⟩
    have := hg₁.isDiscMap.injOn (by simp) (by simp) h
    norm_num at this
  obtain ⟨e, he, heA⟩ := hA.exists_chord_through hg₁.isDiscMap hgE₁ hu
    (connectedComponentIn_subset A (g₁ 1) hxC) hmeet
  have hend : ∀ e : ℝ → ℂ, IsDiscArc e → MapsTo (g₁ ∘ e) (Icc 0 1) A →
      e 1 = 1 ∨ e 1 = -1 := fun e he heA => by
    have him : (e 1).im = 0 := le_antisymm (Piece.im_end_nonpos hA hg₁.isDiscMap hg₁.upper he heA)
      (not_lt.1 fun h => hfree _ he.norm_one h (heA (right_mem_Icc.2 zero_le_one)))
    have hre : |(e 1).re| = 1 := by rw [Complex.abs_re_eq_norm.2 him, he.norm_one]
    rcases abs_eq zero_le_one |>.1 hre with h | h
    exacts [.inl (Complex.ext (by simp [h]) (by simp [him])),
      .inr (Complex.ext (by simp [h]) (by simp [him]))]
  obtain ⟨e', he', heA', h0', h1'⟩ : ∃ e' : ℝ → ℂ, IsDiscArc e' ∧
      MapsTo (g₁ ∘ e') (Icc 0 1) A ∧ e' 0 = -1 ∧ e' 1 = 1 := by
    have hrA : MapsTo (g₁ ∘ fun t => e (1 - t)) (Icc 0 1) A :=
      fun t ht => heA ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hne : e 0 ≠ e 1 := fun h => zero_ne_one (α := ℝ)
      (he.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
    have hr := hend _ he.reverse hrA
    simp only [sub_self] at hr
    rcases hend e he heA with h | h <;> rcases hr with h' | h'
    · exact absurd (h'.trans h.symm) hne
    · exact ⟨e, he, heA, h', h⟩
    · exact ⟨_, he.reverse, hrA, by simpa using h, by simpa using h'⟩
    · exact absurd (h'.trans h.symm) hne
  obtain ⟨g₂, hg₂, hsub₂, h21, h22, hball⟩ := exists_isBigon_of_chord hg₁.isDiscMap he'
    (α := π) (β := 2 * π) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    (by simp [h0']) (by simp [h1'])
  refine ⟨g₂, hg₂.mono (image_subset_iff.2 heA') ?_, hsub₂.trans hsub₁, fun z hz hzim hzA => ?_,
    fun z hz => ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hg₁.lower ⟨Circle.norm_coe _, im_exp_nonpos hs⟩
  · obtain ⟨s, hs, hsz⟩ := hg₂.lower ⟨hz, hzim.le⟩
    have hzc := mem_closedBall_zero_iff.2 hz.le
    obtain ⟨n1, n2⟩ := ne_corners hzim
    have hsI : s ∈ Ioo π (2 * π) :=
      ⟨lt_of_le_of_ne hs.1 fun h => n1 (hg₂.isDiscMap.injOn hzc (by simp)
        (by rw [h21, h0', ← hsz, ← h]; simp [Circle.coe_exp, Complex.exp_pi_mul_I])),
      lt_of_le_of_ne hs.2 fun h => n2 (hg₂.isDiscMap.injOn hzc (by simp)
        (by rw [h22, h1', ← hsz]; simp [h]))⟩
    rw [← hsz] at hzA
    exact hfree _ (Circle.norm_coe _) (im_exp_neg hsI) hzA
  · -- the upper arc and the chord make up the component
    set up : ℝ → ℂ := fun s => Circle.exp (π * s)
    have j1 : up 1 = e' 0 := by simp [up, h0']
    have j2 : e' 1 = up 0 := by simp [up, h1']
    have hem : MapsTo e' (Icc 0 1) (closedBall 0 1) := fun t ht => by
      rcases eq_or_ne t 0 with rfl | k0
      · exact mem_closedBall_zero_iff.2 he'.norm_zero.le
      rcases eq_or_ne t 1 with rfl | k1
      · exact mem_closedBall_zero_iff.2 he'.norm_one.le
      exact ball_subset_closedBall
        (he'.mapsTo ⟨lt_of_le_of_ne ht.1 (Ne.symm k0), lt_of_le_of_ne ht.2 k1⟩)
    have hupc : ∀ s, up s ∈ closedBall (0 : ℂ) 1 :=
      fun s => mem_closedBall_zero_iff.2 (Circle.norm_coe _).le
    set J := joinCurve up e'
    have hJc : Continuous J :=
      continuous_joinCurve j1 j2 (Continuous.continuousOn (by fun_prop)) he'.continuousOn
    have hJi : Injective J := injective_joinCurve j1 j2
      (fun s hs t ht h => by
        have := eq_of_exp_eq_exp (a := π * s) (b := π * t) (by
          rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
          have : |s - t| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩
          nlinarith [Real.pi_pos]) (Subtype.ext h)
        exact mul_left_cancel₀ Real.pi_ne_zero this) he'.injOn
      fun s hs t _ h => by
        have := mem_ball_zero_iff.1 (he'.mapsTo hs)
        rw [h, Circle.norm_coe] at this
        exact lt_irrefl _ this
    have hJr : range J = up '' Icc 0 1 ∪ e' '' Icc 0 1 := range_joinCurve j1 j2
    have hJm : ∀ θ, J θ ∈ closedBall (0 : ℂ) 1 := fun θ => by
      rcases hJr.subset (mem_range_self θ) with ⟨s, -, h⟩ | ⟨s, hs, h⟩
      exacts [h ▸ hupc s, h ▸ hem hs]
    have hJA : ∀ θ, g₁ (J θ) ∈ A := fun θ => by
      rcases hJr.subset (mem_range_self θ) with ⟨s, hs, h⟩ | ⟨s, hs, h⟩
      · rw [← h]
        refine hg₁.upper ⟨Circle.norm_coe _, ?_⟩
        show 0 ≤ (Circle.exp (π * s) : ℂ).im
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hs.1, Real.pi_pos])
          (by nlinarith [hs.2, Real.pi_pos])
      · exact h ▸ heA' hs
    have hgJc : Continuous (g₁ ∘ J) := hg₁.isDiscMap.continuousOn.comp_continuous hJc hJm
    have hgJi : Injective (g₁ ∘ J) := fun a b h =>
      hJi (hg₁.isDiscMap.injOn (hJm a) (hJm b) h)
    have hKC : range (g₁ ∘ J) ⊆ connectedComponentIn A (g₁ 1) :=
      (isPreconnected_range hgJc).subset_connectedComponentIn (by
        obtain ⟨θ, hθ⟩ : (1 : ℂ) ∈ range J :=
          hJr.ge (.inl ⟨0, left_mem_Icc.2 zero_le_one, by simp [up]⟩)
        exact ⟨θ, by rw [comp_apply, hθ]⟩) (range_subset_iff.2 hJA)
    obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq
      (P.isCompact_edge.of_isClosed_subset hA.isClosed hA.subset_edge) hA.hasArcs h1A
    set Γ := (γ.continuous.isClosedEmbedding hγi).isEmbedding.toHomeomorph
    set φ : Circle → Circle := fun θ =>
      Γ.symm ⟨g₁ (J θ), hγr.symm.subset (hKC (mem_range_self θ))⟩
    have hφ : Surjective φ := surjective_of_injective_circle
      (Γ.symm.continuous.comp (hgJc.subtype_mk _))
      fun a b h => hgJi (congrArg Subtype.val (Γ.symm.injective h))
    have hz' : g₂ z = g₁ 1 ∨ g₂ z = g₁ (-1) := by
      rcases hz with rfl | rfl
      exacts [.inr (by rw [h21, h0']), .inl (by rw [h22, h1'])]
    have hC : connectedComponentIn A (g₂ z) = connectedComponentIn A (g₁ 1) := by
      rcases hz' with h | h <;> rw [h]
      exact hcomp (-1) (.inr rfl)
    refine hclean g₂ z ((hg₂.upper (hup z hz)) |> fun h => image_subset_iff.2 heA' h) ?_
    rw [hC]
    refine disjoint_left.2 fun x hxC hxb => ?_
    obtain ⟨θ, rfl⟩ := hγr.symm.subset hxC
    obtain ⟨θ', hθ'⟩ := hφ θ
    have hval : g₁ (J θ') = γ θ := by
      have := congrArg (fun c => ((Γ c : range γ) : N)) hθ'
      simpa [φ, Γ] using this
    obtain ⟨v, ⟨hvb, hve⟩, hvx⟩ := hball hxb
    have hvJ : v = J θ' :=
      hg₁.isDiscMap.injOn (ball_subset_closedBall hvb) (hJm θ') (hvx.trans hval.symm)
    rcases hJr.subset (mem_range_self θ') with ⟨s, -, h⟩ | h
    · rw [hvJ, ← h, mem_ball_zero_iff, Circle.norm_coe] at hvb
      exact lt_irrefl _ hvb
    · exact hve (hvJ ▸ h)

/-- A bigon in the edge off the filled sutures misses a set joined to them by connected pieces,
each inside the second system or off it, when the first system misses the set. -/
theorem mapsTo_diff_straight (hB : P.IsCurve B) (hg : IsBigon A B g)
    (hgU : MapsTo g (closedBall 0 1) (P.edge \ P.filled)) {F : Set N} (hFE : F ⊆ P.edge)
    (hAF : Disjoint A F)
    (hF : ∀ x ∈ F, ∃ K ⊆ F, IsPreconnected K ∧ x ∈ K ∧ (K ∩ P.filled).Nonempty ∧
      (K ⊆ B ∨ Disjoint K B)) :
    MapsTo g (closedBall 0 1) (P.edge \ F) := by
  classical
  intro v₀ hv₀
  refine ⟨(hgU hv₀).1, fun hx => ?_⟩
  obtain ⟨K, hKF, hKc, hxK, ⟨w, hwK, hwF⟩, hKB⟩ := hF _ hx
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have hZ : HasPlaneCharts {y : N // P.height y = 0} := hasPlaneCharts_of_chartedSpace_euclidean
  set gZ : ℂ → {y : N // P.height y = 0} := fun v =>
    if h : v ∈ closedBall (0 : ℂ) 1 then ⟨g v, (hgU h).1⟩ else ⟨g v₀, (hgU hv₀).1⟩
  have hgv : ∀ v ∈ closedBall (0 : ℂ) 1, (gZ v : N) = g v := fun v hv => by
    simp only [gZ, dif_pos hv]
  have hgZ : IsDiscMap gZ :=
    ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hg.isDiscMap.continuousOn.congr hgv),
      fun v hv v' hv' h => hg.isDiscMap.injOn hv hv' (by rw [← hgv v hv, ← hgv v' hv', h])⟩
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (hgZ.isOpen_image_ball hZ)
  set D := g '' closedBall 0 1
  -- around a point of the disc the piece stays in the disc
  have hloc : ∀ y ∈ K ∩ D, ∃ U, IsOpen U ∧ y ∈ U ∧ K ∩ U ⊆ D := by
    rintro _ ⟨hyK, v, hv, rfl⟩
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hv1 | hv1
    · have hvO : gZ v ∈ Subtype.val ⁻¹' O :=
        hOe.ge (mem_image_of_mem gZ (mem_ball_zero_iff.2 hv1))
      rw [mem_preimage, hgv v hv] at hvO
      refine ⟨O, hO, hvO, fun z hz => ?_⟩
      obtain ⟨u, hu, huz⟩ : (⟨z, hFE (hKF hz.1)⟩ : {y : N // P.height y = 0}) ∈
          gZ '' ball 0 1 := hOe.le hz.2
      exact ⟨u, ball_subset_closedBall hu,
        (hgv u (ball_subset_closedBall hu)).symm.trans (congrArg Subtype.val huz)⟩
    · rcases le_or_gt 0 v.im with him | him
      · exact absurd (hKF hyK) (disjoint_left.1 hAF (hg.upper ⟨hv1, him⟩))
      have hvB : g v ∈ B := hg.lower ⟨hv1, him.le⟩
      have hKB' : K ⊆ B := hKB.resolve_right fun h => disjoint_left.1 h hyK hvB
      obtain ⟨s, hs, hsv⟩ := exists_angle hv1 him.le
      have hsI : s ∈ Ioo π (2 * π) := ⟨lt_of_le_of_ne hs.1 fun h => by
          rw [← hsv, ← h] at him
          simp [Circle.coe_exp, Complex.exp_pi_mul_I] at him,
        lt_of_le_of_ne hs.2 fun h => by
          rw [← hsv, h, Circle.exp_two_pi] at him
          simp at him⟩
      obtain ⟨U, hU, hvU, hUs⟩ := hB.exists_isOpen_inter_subset_rimArc hg.isDiscMap
        (a := π) (b := 2 * π) (by linarith [Real.pi_pos])
        (fun t ht => hg.lower ⟨Circle.norm_coe _, (im_exp_neg ht).le⟩) hsI
      refine ⟨U, hU, hsv ▸ hvU, fun z hz => ?_⟩
      obtain ⟨t, -, rfl⟩ := hUs ⟨hKB' hz.1, hz.2⟩
      exact mem_image_of_mem g (mem_closedBall_zero_iff.2 (Circle.norm_coe _).le)
  choose! U hU hyU hUD using hloc
  have hDc : IsClosed D := ((isCompact_closedBall _ _).image_of_continuousOn
    hg.isDiscMap.continuousOn).isClosed
  obtain ⟨z, hzK, hzU, hzD⟩ := hKc (⋃ y ∈ K ∩ D, U y) Dᶜ
    (isOpen_biUnion fun y hy => hU y hy) hDc.isOpen_compl
    (fun y hy => (em (y ∈ D)).imp (fun hyD => mem_biUnion ⟨hy, hyD⟩ (hyU y ⟨hy, hyD⟩)) id)
    ⟨g v₀, hxK, mem_biUnion ⟨hxK, mem_image_of_mem g hv₀⟩
      (hyU _ ⟨hxK, mem_image_of_mem g hv₀⟩)⟩
    ⟨w, hwK, fun ⟨u, hu, huw⟩ => (hgU hu).2 (huw ▸ hwF)⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzU
  exact hzD (hUD y hy ⟨hzK, hzy⟩)

end IsBigon

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]
variable {P : Piece N} {A B : Set N} {g : ℂ → N}

/-- A disc whose rim lies in `B` is missed by `A` when neither a bigon with `B` nor a trivial
circle of `A` lies in it. -/
theorem disjoint_image_closedBall (hA : P.IsCurve A) (hAB : P.Crosses A B)
    (hA₀ : NoTrivialCircle (g '' closedBall 0 1) A) (hno : ¬ HasBigon (g '' closedBall 0 1) A B)
    (hg : IsDiscMap g) (hgE : MapsTo g (closedBall 0 1) P.edge)
    (hgB : MapsTo g (sphere 0 1) B) : Disjoint A (g '' closedBall 0 1) := by
  have hrim : ∀ w : ℂ, ‖w‖ = 1 → g w ∉ A := fun w hw hwA => by
    obtain ⟨e, he, he0, heA⟩ := hA.exists_chord hAB hg hgE hw hwA
      (eventually_nhdsWithin_of_forall fun v hv => hgB hv)
    obtain ⟨a, -, ha⟩ := exists_exp_pi_mul_eq (⟨w, mem_sphere_zero_iff_norm.2 hw⟩ : Circle)
    obtain ⟨b', -, hb'⟩ :=
      exists_exp_pi_mul_eq (⟨e 1, mem_sphere_zero_iff_norm.2 he.norm_one⟩ : Circle)
    set β := toIcoMod Real.two_pi_pos (π * a) (π * b')
    have hβ := toIcoMod_mem_Ico Real.two_pi_pos (π * a) (π * b')
    have hβe : (Circle.exp β : ℂ) = e 1 := by
      rw [show e 1 = (Circle.exp (π * b') : ℂ) from (congrArg Subtype.val hb').symm]
      refine congrArg Subtype.val (Circle.exp_eq_exp.2
        ⟨-toIcoDiv Real.two_pi_pos (π * a) (π * b'), ?_⟩)
      simp only [β, ← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
      push_cast
      ring
    have hae : (Circle.exp (π * a) : ℂ) = e 0 := by
      rw [he0]
      exact congrArg Subtype.val ha
    have hlt : π * a < β := lt_of_le_of_ne hβ.1 fun h => zero_ne_one (α := ℝ)
      (he.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)
        (by rw [← hae, h, hβe]))
    obtain ⟨g', hg', hsub, -⟩ := exists_isBigon_of_chord hg he hlt hβ.2 hae hβe
    exact hno ⟨g', hg'.mono (image_subset_iff.2 heA) (by
        rintro _ ⟨s, -, rfl⟩
        exact hgB (mem_sphere_zero_iff_norm.2 (Circle.norm_coe _))),
      fun z hz => hsub (mem_image_of_mem g' hz)⟩
  refine disjoint_right.2 ?_
  rintro _ ⟨u, hu, rfl⟩ huA
  have hub : ‖u‖ < 1 := (mem_closedBall_zero_iff.1 hu).lt_of_ne fun h => hrim u h huA
  obtain ⟨γ, hγi, hγr⟩ := exists_circle_range_eq
    (P.isCompact_edge.of_isClosed_subset hA.isClosed hA.subset_edge) hA.hasArcs huA
  -- the component stays inside
  obtain ⟨_, hι⟩ := exists_isSurfaceIn_zeros P.isCompactSide.contMDiff P.isCompactSide.regular
  have hZ : HasPlaneCharts {y : N // P.height y = 0} := hasPlaneCharts_of_chartedSpace_euclidean
  have hin : range γ ⊆ g '' ball 0 1 := by
    set gZ : ℂ → {y : N // P.height y = 0} := fun v =>
      if h : P.height (g v) = 0 then ⟨g v, h⟩ else ⟨g u, hgE hu⟩
    have hgv : ∀ v ∈ closedBall (0 : ℂ) 1, (gZ v : N) = g v := fun v hv => by
      simp only [gZ, dif_pos (show P.height (g v) = 0 from hgE hv)]
    have hgZ : IsDiscMap gZ :=
      ⟨IsInducing.subtypeVal.continuousOn_iff.2 (hg.continuousOn.congr hgv),
        fun v hv w hw h => hg.injOn hv hw (by rw [← hgv v hv, ← hgv w hw, h])⟩
    set γZ : Circle → {y : N // P.height y = 0} := fun θ =>
      ⟨γ θ, hA.subset_edge (connectedComponentIn_subset A _ (hγr.subset (mem_range_self θ)))⟩
    have hsubU : range γZ ⊆ gZ '' ball 0 1 ∪ (gZ '' closedBall 0 1)ᶜ := by
      rintro _ ⟨θ, rfl⟩
      by_cases h : γZ θ ∈ gZ '' closedBall 0 1
      · obtain ⟨v, hv, e⟩ := h
        refine .inl ⟨v, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hv).lt_of_ne fun h =>
          hrim v h ?_), e⟩
        rw [← hgv v hv, e]
        exact connectedComponentIn_subset A _ (hγr.subset (mem_range_self θ))
      · exact .inr h
    obtain ⟨θu, hθu⟩ : g u ∈ range γ := hγr ▸ mem_connectedComponentIn huA
    have := (isPreconnected_range (γ.continuous.subtype_mk _ : Continuous γZ))
      |>.subset_left_of_subset_union (hgZ.isOpen_image_ball hZ)
        hgZ.isCompact_image.isClosed.isOpen_compl
        (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hsubU
        ⟨γZ θu, mem_range_self θu, ⟨u, mem_ball_zero_iff.2 hub, Subtype.ext (by
          rw [hgv u hu]; exact hθu.symm)⟩⟩
    rintro _ ⟨θ, rfl⟩
    obtain ⟨v, hv, e⟩ := this (mem_range_self θ)
    exact ⟨v, hv, (hgv v (ball_subset_closedBall hv)).symm.trans (congrArg Subtype.val e)⟩
  -- read in the plane it bounds a disc
  set δ : Circle → ℂ := fun θ => invFunOn g (ball 0 1) (γ θ)
  have hδ : ∀ θ, g (δ θ) = γ θ ∧ δ θ ∈ ball (0 : ℂ) 1 := fun θ =>
    ⟨invFunOn_eq (hin (mem_range_self θ)), invFunOn_mem (hin (mem_range_self θ))⟩
  have hδeq : δ = fun θ => invFunOn g (closedBall 0 1) (γ θ) := funext fun θ =>
    hg.injOn (ball_subset_closedBall (hδ θ).2)
      (invFunOn_mem (image_mono ball_subset_closedBall (hin (mem_range_self θ))))
      ((hδ θ).1.trans (invFunOn_eq (image_mono ball_subset_closedBall
        (hin (mem_range_self θ)))).symm)
  have hδc : Continuous δ := hδeq ▸ (continuousOn_invFunOn (isCompact_closedBall _ _)
    hg.continuousOn hg.injOn).comp_continuous γ.continuous
      fun θ => image_mono ball_subset_closedBall (hin (mem_range_self θ))
  have hδi : Injective δ := fun a b h => hγi (by rw [← (hδ a).1, h, (hδ b).1])
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, -, hFf⟩ := exists_jordan_disc hδc hδi
  have hcompl : IsPreconnected (closedBall (0 : ℂ) 1)ᶜ := by
    rw [show (closedBall (0 : ℂ) 1)ᶜ =
      (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (Ioi 1 ×ˢ sphere 0 1) from Set.ext fun z => by
      constructor
      · intro hz
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
        refine ⟨(‖z‖, z / ‖z‖), ⟨hz, ?_⟩, ?_⟩
        · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
            div_self (by linarith : ‖z‖ ≠ 0)]
        · exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.2 (by linarith))
      · rintro ⟨⟨t, v⟩, ⟨ht, hv⟩, rfl⟩
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 hv, mul_one]
        exact (mem_Ioi.1 ht).trans_le (le_abs_self t)]
    exact (isPreconnected_Ioi.prod (isPreconnected_sphere (by simp [Complex.rank_real_complex])
      0 1)).image _ (Continuous.continuousOn (by fun_prop))
  have hFsub : MapsTo F (closedBall 0 1) (closedBall 0 1) := fun v hv => by
    refine closure_subset_of_frontier_subset isBounded_closedBall hcompl hFo hFb
      (hFf ▸ range_subset_iff.2 fun θ => ball_subset_closedBall (hδ θ).2) ?_
    refine ((hFc v hv).mono ball_subset_closedBall).mem_closure_image ?_
    rwa [closure_ball _ one_ne_zero]
  refine hA₀ (g ∘ F) (hg.comp ⟨hFc, hFi⟩ hFsub) (fun v hv => mem_image_of_mem g (hFsub hv))
    fun v hv => ?_
  obtain ⟨θ, hθ⟩ := hFS.subset (mem_image_of_mem F hv)
  rw [comp_apply, ← hθ, (hδ θ).1]
  exact connectedComponentIn_subset A _ (hγr.subset (mem_range_self θ))

end Piece

end Canon.Sutured

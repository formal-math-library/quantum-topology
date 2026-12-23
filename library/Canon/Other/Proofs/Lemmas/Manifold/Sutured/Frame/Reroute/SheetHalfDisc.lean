import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.CarriedDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Pockets.Closure
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Reroute.HalfDisc
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CornerCharts

/-!
# Discs of the sheet that are half discs beside a disc of the frame

A disc of the sheet with the inside off the edge, the lower half of its rim in the rim of the sheet
and nothing but the upper half in the discs of the frame is open in the sheet and lies on one side
of the disc it meets: it is a half disc.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_side_nhd_sheet`
* `Canon.Sutured.Frame.exists_isHalfDisc`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {O : Set N} {P : Piece N} {φ : N → ℂ}

/-- Near a point of its rim the sheet off the edge is connected and comes to all of the sheet. -/
theorem Piece.IsSheet.exists_side_nhd_sheet (hφ : P.IsSheet φ) {x : N} (hx : x ∈ P.rim φ)
    {U : Set N} (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 x, W ⊆ U ∧ IsPreconnected (W ∩ {y | y ∈ P.sheet φ ∧ 0 < P.height y}) ∧
      W ∩ P.sheet φ ⊆ closure (W ∩ {y | y ∈ P.sheet φ ∧ 0 < P.height y}) := by
  obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox hφ.contMDiff_im hx.1.ge
    (fun hne => absurd hx.1 hne) (fun _ => hφ.transverse x hx.1 hx.2)
    (inter_mem hU ((isOpen_lt continuous_const
      (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show 0 < (φ x).re by simp [hx.2])))
  have heq : {y | y ∈ W ∧ 0 < P.height y ∧ (φ y).im ∈ ({0} : Set ℝ)} =
      W ∩ {y | y ∈ P.sheet φ ∧ 0 < P.height y} := Set.ext fun y =>
    ⟨fun h => ⟨h.1, ⟨h.2.1.le, hφ.eq_one_of_im_eq_zero h.2.1.le h.2.2 (hWU h.1).2.le⟩, h.2.1⟩,
      fun h => ⟨h.1, h.2.2, show (φ y).im = 0 by rw [h.2.1.2]; rfl⟩⟩
  obtain ⟨hc, hcl⟩ := hbox _ (convex_singleton (0 : ℝ))
  rw [heq] at hc hcl
  refine ⟨W, hW.mem_nhds hxW, fun y hy => (hWU hy).1, hc, fun y hy => hcl y hy.1 hy.2.1 ?_⟩
  simp [hy.2.2]

variable [T2Space N] {F : Frame O P}

/-- A disc of the sheet with the inside off the edge, the lower half of the rim in the rim of the
sheet and only the upper half in the discs is a half disc beside the disc it meets. -/
theorem Frame.exists_isHalfDisc (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ discSet P F.core F.disc, φ x = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (F.disc y).im)) x))
    (htre : ∀ x ∈ discSet P F.core F.disc, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, (φ y).im, (F.disc y).im)) x))
    {f : ℂ → N} (hf : IsDiscMap f)
    (hball : MapsTo f (ball 0 1) {x | x ∈ P.sheet φ ∧ 0 < P.height x})
    (hopen : MapsTo f {w | ‖w‖ = 1 ∧ 0 < w.im} {x | x ∈ P.sheet φ ∧ 0 < P.height x})
    (hlow : MapsTo f {w | ‖w‖ = 1 ∧ w.im ≤ 0} (P.rim φ))
    (hdisc : f '' closedBall 0 1 ∩ discSet P F.core F.disc = f '' {w | ‖w‖ = 1 ∧ 0 ≤ w.im})
    (hneg : ∀ x ∈ f '' closedBall 0 1, ∀ i, F.core i x < 0)
    (hoff : Disjoint (f '' closedBall 0 1) P.sutures) :
    ∃ (D : Set N) (s : ℝ), F.IsHalfDisc φ D s f := by
  classical
  set U := {w : ℂ | ‖w‖ = 1 ∧ 0 ≤ w.im}
  set L := {w : ℂ | ‖w‖ = 1 ∧ w.im ≤ 0}
  set X := {x : N | x ∈ P.sheet φ ∧ 0 < P.height x}
  have hX : HasPlaneCharts X := hφ.hasPlaneCharts_sheet
  have hUb : U ⊆ closedBall 0 1 := fun w hw => mem_closedBall_zero_iff.2 hw.1.le
  have hcases : ∀ w ∈ closedBall (0 : ℂ) 1,
      w ∈ ball (0 : ℂ) 1 ∨ (‖w‖ = 1 ∧ 0 < w.im) ∨ w ∈ L := fun w hw =>
    (mem_closedBall_zero_iff.1 hw).lt_or_eq.imp mem_ball_zero_iff.2 fun h =>
      (lt_or_ge 0 w.im).imp (fun hi => ⟨h, hi⟩) fun hi => ⟨h, hi⟩
  have hsheet : f '' closedBall 0 1 ⊆ P.sheet φ := by
    rintro _ ⟨w, hw, rfl⟩
    rcases hcases w hw with h | h | h
    exacts [(hball h).1, (hopen h).1, ⟨(hlow h).1.ge, (hlow h).2⟩]
  have hsph : ∀ y ∈ f '' sphere 0 1, y ∈ f '' U ∨ P.height y = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hw
    exact (le_total 0 w.im).imp (fun hi => mem_image_of_mem f ⟨hw, hi⟩)
      fun hi => (hlow ⟨hw, hi⟩).1
  have hUD : f '' U ⊆ discSet P F.core F.disc := hdisc.ge.trans inter_subset_right
  have hU1 : ∀ x ∈ f '' U, φ x = 1 := fun x hx => (hsheet (image_mono hUb hx)).2
  have hUc : IsCompact U := by
    rw [show U = sphere (0 : ℂ) 1 ∩ {w | 0 ≤ w.im} by ext w; simp [U]]
    exact (isCompact_sphere _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have hUp : IsPreconnected U := by
    have hre : ∀ w : ℂ, ‖w‖ = 1 → w.re ^ 2 + w.im ^ 2 = 1 := fun w hw => by
      have := Complex.sq_norm w
      rw [hw, Complex.normSq_apply] at this
      linarith
    have : U = (fun t : ℝ => (⟨t, √(1 - t ^ 2)⟩ : ℂ)) '' Icc (-1) 1 := by
      refine Subset.antisymm (fun w hw => ⟨w.re,
        abs_le.1 ((Complex.abs_re_le_norm w).trans hw.1.le), Complex.ext rfl ?_⟩) ?_
      · show √(1 - w.re ^ 2) = w.im
        rw [← hre w hw.1, add_sub_cancel_left, Real.sqrt_sq hw.2]
      · rintro _ ⟨t, ht, rfl⟩
        refine ⟨?_, Real.sqrt_nonneg _⟩
        rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sq_sqrt (by nlinarith [ht.1, ht.2] :
          (0 : ℝ) ≤ 1 - t ^ 2), Real.sqrt_eq_one]
        ring
    rw [this]
    exact isPreconnected_Icc.image _ (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk (continuous_const.sub (continuous_id.pow 2)).sqrt)).continuousOn
  have hD : ∀ x ∈ f '' U, x ∈ connectedComponentIn (discSet P F.core F.disc) (f 1) := fun x hx =>
    (hUp.image f (hf.continuousOn.mono hUb)).subset_connectedComponentIn
      (mem_image_of_mem f ⟨norm_one, le_rfl⟩) hUD hx
  -- at a point of the straight side the disc is on exactly one side
  set Q : N → ℝ → Prop := fun x s => ∀ᶠ y in 𝓝 x,
    y ∈ P.sheet φ → (y ∈ f '' closedBall 0 1 ↔ 0 ≤ s * (F.disc y).im)
  have key : ∀ x ∈ f '' U, (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Q x s) ∧ ¬ (Q x 1 ∧ Q x (-1)) := by
    intro x hx
    have hxS := hUD hx
    have hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
      Complex.imCLM.contMDiff.comp F.contMDiff
    have hxneg := hneg x (image_mono hUb hx)
    have hev := F.eventually_mem_discSet_iff hxS
    obtain ⟨W, hW, hxW, hWU, hbox⟩ := Piece.exists_sideBox (hφ.contMDiff_im.prodMk_space hd)
      (hsheet (image_mono hUb hx)).1 (fun _ => htr x hxS (hU1 x hx))
      (fun h0 => htre x hxS h0 (hU1 x hx))
      (inter_mem ((isOpen_lt continuous_const
        (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
          (show 0 < (φ x).re by simp [hU1 x hx])) hev)
    have hdW : ∀ y ∈ W, (F.disc y).im = 0 → 0 ≤ P.height y → y ∈ discSet P F.core F.disc :=
      fun y hy hi h0 => (hWU hy).2.2 ⟨h0, fun i hi' => absurd hi' (hxneg i).ne, hi⟩
    set Z : ℝ → Set N := fun s => {y | y ∈ W ∧ 0 < P.height y ∧
      ((φ y).im, (F.disc y).im) ∈ ({0} : Set ℝ) ×ˢ {a : ℝ | 0 < s * a}}
    have hconv : ∀ s : ℝ, Convex ℝ (({0} : Set ℝ) ×ˢ {a : ℝ | 0 < s * a}) := fun s =>
      (convex_singleton _).prod
        ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s))
    have hZ : ∀ s, ∀ y ∈ Z s, y ∈ X ∧ y ∉ discSet P F.core F.disc := fun s y ⟨hy, h0, hi, hd'⟩ =>
      ⟨⟨⟨h0.le, hφ.eq_one_of_im_eq_zero h0.le hi (le_of_lt (hWU hy).1)⟩, h0⟩, fun hS => by
        have : (F.disc y).im = 0 := by rw [show F.disc y = 1 from hS.2]; rfl
        simp [this] at hd'⟩
    have hmemZ : ∀ s, ∀ y ∈ W, y ∈ X → 0 < s * (F.disc y).im → y ∈ Z s := fun s y hy hyX hd' =>
      ⟨hy, hyX.2, show (φ y).im = 0 by rw [hyX.1.2]; rfl, hd'⟩
    have hZin : ∀ s, (Z s ∩ f '' closedBall 0 1).Nonempty → Z s ⊆ f '' ball 0 1 := fun s hne =>
      hf.subset_image_ball_of_meets hX hball (hbox _ (hconv s)).1 (fun y hy => (hZ s y hy).1)
        (disjoint_left.2 fun y hy hys => (hsph y hys).elim
          (fun h => (hZ s y hy).2 (hUD h)) fun h => hy.2.1.ne' h) hne
    have hcl : ∀ s : ℝ, s ≠ 0 → ∀ y ∈ W, y ∈ P.sheet φ → 0 ≤ s * (F.disc y).im →
        y ∈ closure (Z s) := fun s hs y hy hy' hd' => by
      refine (hbox _ (hconv s)).2 y hy hy'.1 ?_
      rw [closure_prod_eq, closure_singleton]
      refine ⟨show (φ y).im = 0 by rw [hy'.2]; rfl,
        mem_closure_of_tendsto (f := fun t => (F.disc y).im + t * s) (b := 𝓝[>] (0 : ℝ))
          (((continuous_const.add (continuous_id.mul continuous_const)).tendsto' 0 _
            (by simp)).mono_left nhdsWithin_le_nhds) ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      show 0 < s * ((F.disc y).im + t * s)
      nlinarith [mul_pos ht (mul_self_pos.2 hs)]
    obtain ⟨u, hu, rfl⟩ := hx
    have hball_ne : ∀ y ∈ W, y ∈ f '' ball 0 1 → (F.disc y).im ≠ 0 := fun y hy hyb h0 => by
      obtain ⟨v, hv, rfl⟩ := hyb
      obtain ⟨v', hv', e⟩ := hdisc.le ⟨mem_image_of_mem f (ball_subset_closedBall hv),
        hdW _ hy h0 (hball hv).2.le⟩
      rw [hf.injOn (hUb hv') (ball_subset_closedBall hv) e] at hv'
      exact (mem_ball_zero_iff.1 hv).ne hv'.1
    obtain ⟨z, hzW, hzb⟩ := mem_closure_iff_nhds.1 (hf.mem_closure_image_ball hu.1.le) W
      (hW.mem_nhds hxW)
    have hz0 := hball_ne z hzW hzb
    have hzX : z ∈ X := by obtain ⟨v, hv, rfl⟩ := hzb; exact hball hv
    -- not both sides lie in the disc
    have hboth : ¬ (Z 1 ⊆ f '' ball 0 1 ∧ Z (-1) ⊆ f '' ball 0 1) := fun ⟨h1, h2⟩ => by
      have hWX : W ∩ X ⊆ f '' closedBall 0 1 := fun y hy => by
        rcases le_total 0 (F.disc y).im with h | h
        · exact closure_minimal (h1.trans (image_mono ball_subset_closedBall))
            hf.isCompact_image.isClosed (hcl 1 one_ne_zero y hy.1 hy.2.1 (by simpa using h))
        · exact closure_minimal (h2.trans (image_mono ball_subset_closedBall))
            hf.isCompact_image.isClosed (hcl (-1) (by norm_num) y hy.1 hy.2.1 (by simpa using h))
      -- a point of the open straight side would be inside
      obtain ⟨v, hv, hvW⟩ : ∃ v, (‖v‖ = 1 ∧ 0 < v.im) ∧ f v ∈ W := by
        rcases hu.2.lt_or_eq with hi | hi
        · exact ⟨u, ⟨hu.1, hi⟩, hxW⟩
        have hc : Continuous fun t : ℝ => (⟨u.re * √(1 - t ^ 2), t⟩ : ℂ) :=
          Complex.equivRealProdCLM.symm.continuous.comp
            ((continuous_const.mul (continuous_const.sub (continuous_id.pow 2)).sqrt).prodMk
              continuous_id)
        have hu0 : (fun t : ℝ => (⟨u.re * √(1 - t ^ 2), t⟩ : ℂ)) 0 = u := by
          refine Complex.ext ?_ (by simp [← hi])
          simp
        have hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ‖(⟨u.re * √(1 - t ^ 2), t⟩ : ℂ)‖ = 1 := fun t ht => by
          have hur : u.re ^ 2 = 1 := by
            rw [← sq_abs, Complex.abs_re_eq_norm.2 hi.symm, hu.1, one_pow]
          rw [Complex.norm_eq_sqrt_sq_add_sq, mul_pow, hur, Real.sq_sqrt (by
            nlinarith [ht.1, ht.2] : (0 : ℝ) ≤ 1 - t ^ 2), Real.sqrt_eq_one]
          ring
        have ht : Tendsto (fun t : ℝ => (⟨u.re * √(1 - t ^ 2), t⟩ : ℂ)) (𝓝[>] 0)
            (𝓝[closedBall 0 1] u) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((hc.tendsto' 0 u hu0).mono_left nhdsWithin_le_nhds)
            (mem_of_superset (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1)) fun t ht =>
              mem_closedBall_zero_iff.2 (hnorm t (Ioo_subset_Icc_self ht)).le)
        obtain ⟨t, ht', hI⟩ := ((((hf.continuousOn u (hUb hu)).tendsto.comp ht).eventually
          (hW.mem_nhds hxW)).and (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
        exact ⟨_, ⟨hnorm t (Ioo_subset_Icc_self hI), hI.1⟩, ht'⟩
      set T : Set X := Subtype.val ⁻¹' W
      have hTsub : ∀ y ∈ T, (y : N) ∈ f '' closedBall 0 1 := fun y hy => hWX ⟨hy, y.2⟩
      set R : X → ℂ := fun y => invFunOn f (closedBall 0 1) y
      have hRo : IsOpen (R '' T) := isOpen_image_of_planeCharts hX hasPlaneCharts_plane
        (hW.preimage continuous_subtype_val)
        ((continuousOn_invFunOn (isCompact_closedBall _ _) hf.continuousOn hf.injOn).comp
          continuous_subtype_val.continuousOn hTsub)
        fun a ha b hb e => Subtype.ext (by
          rw [← invFunOn_eq (hTsub a ha), ← invFunOn_eq (hTsub b hb)]
          exact congrArg f e)
      have hvT : (⟨f v, hopen hv⟩ : X) ∈ T := hvW
      have hmem : R ⟨f v, hopen hv⟩ = v := hf.injOn (invFunOn_mem (hTsub _ hvT))
        (mem_closedBall_zero_iff.2 hv.1.le) (invFunOn_eq (hTsub _ hvT))
      have hint : v ∈ interior (closedBall (0 : ℂ) 1) := interior_maximal
        (image_subset_iff.2 fun y hy => invFunOn_mem (hTsub y hy)) hRo
        (hmem ▸ mem_image_of_mem R hvT)
      rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hint
      exact hint.ne hv.1
    have main : ∀ s : ℝ, (s = 1 ∨ s = -1) → 0 < s * (F.disc z).im →
        Q (f u) s ∧ ¬ Z (-s) ⊆ f '' ball 0 1 := fun s hs hzs => by
      have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
      have hin := hZin s ⟨z, hmemZ s z hzW hzX hzs, image_mono ball_subset_closedBall hzb⟩
      have hnot : ¬ Z (-s) ⊆ f '' ball 0 1 := fun h => hboth (by
        rcases hs with rfl | rfl
        · exact ⟨hin, h⟩
        · exact ⟨by simpa using h, hin⟩)
      refine ⟨?_, hnot⟩
      filter_upwards [hW.mem_nhds hxW] with y hy hys
      refine ⟨fun hyf => ?_, fun hys' => closure_minimal (hin.trans (image_mono
        ball_subset_closedBall)) hf.isCompact_image.isClosed (hcl s hs0 y hy hys hys')⟩
      by_contra! hlt
      obtain ⟨v, hv, rfl⟩ := hyf
      have hop : IsOpen (W ∩ {y | s * (F.disc y).im < 0}) := hW.inter
        (isOpen_lt (continuous_const.mul hd.continuous) continuous_const)
      obtain ⟨y, ⟨hyW, hyd⟩, hyb⟩ := mem_closure_iff.1
        (hf.mem_closure_image_ball (mem_closedBall_zero_iff.1 hv)) _ hop ⟨hy, hlt⟩
      refine hnot (hZin (-s) ⟨y, hmemZ (-s) y hyW ?_ (by simpa using hyd),
        image_mono ball_subset_closedBall hyb⟩)
      obtain ⟨v', hv', rfl⟩ := hyb
      exact hball hv'
    refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
    · rcases hz0.lt_or_gt with h | h
      · exact ⟨-1, .inr rfl, (main (-1) (.inr rfl) (by simpa using h)).1⟩
      · exact ⟨1, .inl rfl, (main 1 (.inl rfl) (by simpa using h)).1⟩
    · obtain ⟨y, ⟨⟨hy1, hy2⟩, hyW⟩, hyb⟩ := mem_closure_iff_nhds.1
        (hf.mem_closure_image_ball hu.1.le) _ (inter_mem (inter_mem h1 h2) (hW.mem_nhds hxW))
      have hys := hsheet (image_mono ball_subset_closedBall hyb)
      have hb := image_mono ball_subset_closedBall hyb
      exact hball_ne y hyW hyb (le_antisymm (by simpa using (hy2 hys).1 hb)
        (by simpa using (hy1 hys).1 hb))
  -- the side is the same along the straight side
  obtain ⟨⟨s, hs, hQ⟩, -⟩ := key (f 1) ⟨1, ⟨norm_one, le_rfl⟩, rfl⟩
  have hall : ∀ x ∈ f '' U, Q x s := fun x hx => by
    have hloc : ∀ a ∈ f '' U, ∀ᶠ b in 𝓝[f '' U] a, Q a s ↔ Q b s := fun a ha => by
      obtain ⟨⟨r, hr, hQr⟩, hna⟩ := key a ha
      filter_upwards [nhdsWithin_le_nhds (Filter.Eventually.eventually_nhds hQr),
        self_mem_nhdsWithin] with b hb hbU
      have hnb := (key b hbU).2
      rcases hs with rfl | rfl <;> rcases hr with rfl | rfl
      · exact iff_of_true hQr hb
      · exact iff_of_false (fun h => hna ⟨h, hQr⟩) fun h => hnb ⟨h, hb⟩
      · exact iff_of_false (fun h => hna ⟨hQr, h⟩) fun h => hnb ⟨hb, h⟩
      · exact iff_of_true hQr hb
    exact ((hUp.image f (hf.continuousOn.mono hUb)).induction₂' (fun a b => Q a s ↔ Q b s)
      (fun a ha => (hloc a ha).mono fun b hb => ⟨hb, hb.symm⟩) (fun a b c _ _ _ => Iff.trans)
      ⟨1, ⟨norm_one, le_rfl⟩, rfl⟩ hx).1 hQ
  refine ⟨_, s, mem_image_of_mem _ (hUD ⟨1, ⟨norm_one, le_rfl⟩, rfl⟩), hs, hf, hsheet, hdisc,
    hD, ?_, hneg, hoff, fun x hx => htr x (hUD hx) (hU1 x hx),
    fun x hx h0 => htre x (hUD hx) h0 (hU1 x hx), ?_, hall⟩
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, hE⟩
      rcases hcases w hw with h | h | h
      exacts [absurd hE (hball h).2.ne', absurd hE (hopen h).2.ne', mem_image_of_mem f h]
    · obtain ⟨w, hw, rfl⟩ := hy
      exact ⟨mem_image_of_mem f (mem_closedBall_zero_iff.2 hw.1.le), (hlow hw).1⟩
  · rintro _ ⟨w, hw, rfl⟩ hwU
    obtain ⟨O', hO', hOe⟩ := hf.exists_isOpen_inter_eq_of_ball hX hball
    rcases hcases w hw with h | h | h
    · filter_upwards [hO'.mem_nhds (hOe.ge (mem_image_of_mem f h)).2,
        (isOpen_lt continuous_const P.continuous_height).mem_nhds (hball h).2] with y hy hy0 hys
      exact image_mono ball_subset_closedBall (hOe.le ⟨⟨hys, hy0⟩, hy⟩)
    · exact absurd (mem_image_of_mem f (show w ∈ U from ⟨h.1, h.2.le⟩)) hwU
    · obtain ⟨W, hW, hWU, hWc, hWcl⟩ := hφ.exists_side_nhd_sheet (hlow h)
        ((hUc.image_of_continuousOn (hf.continuousOn.mono hUb)).isClosed.isOpen_compl.mem_nhds hwU)
      obtain ⟨y, hyW, hyb⟩ := mem_closure_iff_nhds.1 (hf.mem_closure_image_ball h.1.le) W hW
      have hsub := hf.subset_image_ball_of_meets hX hball hWc inter_subset_right
        (disjoint_left.2 fun v hv hvs => (hsph v hvs).elim (fun h => hWU hv.1 h)
          fun h => hv.2.2.ne' h)
        ⟨y, ⟨hyW, by obtain ⟨v, hv, rfl⟩ := hyb; exact hball hv⟩,
          image_mono ball_subset_closedBall hyb⟩
      filter_upwards [hW] with v hv hvs
      exact closure_minimal (hsub.trans (image_mono ball_subset_closedBall))
        hf.isCompact_image.isClosed (hWcl ⟨hv, hvs⟩)

end Canon.Sutured

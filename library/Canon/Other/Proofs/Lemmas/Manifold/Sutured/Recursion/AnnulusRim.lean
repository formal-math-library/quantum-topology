import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Incompressible
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.DiscClasses
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Recursion.EdgeLift
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Stage.ProductSheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.ClosedComponents
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.NormalRim

/-!
# The rim of an annulus from one part of the edge to the other

In a taut piece with sutures a rim circle of such an annulus with a class that is not zero bounds no
disc in the piece: else both circles would bound discs in the edge off the sutures, off which the
class has a lift on the edge, so in a simply connected space on the piece. With at most one circle
parallel to a filled suture the rim is normal for the annulus or its conjugate.

## Main results

* `Canon.Sutured.Piece.IsSheet.hasLiftOn_edge_of_discs`
* `Canon.Sutured.Piece.exists_disc_other_end`
* `Canon.Sutured.Piece.IsSheet.exists_annulus_ends`
* `Canon.Sutured.Piece.IsSheet.isProductAnnulus`
* `Canon.Sutured.IsProductAnnulus.hasNormalRim`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real unitInterval

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ : N → ℂ}

/-- The angle of `-z` shifted by a half turn, about one. -/
private theorem arg_neg_add_pi {z : ℂ} {s : ℝ} (hs : s = 1 ∨ s = -1)
    (h : s * z.im < 0) : Complex.arg (-z) + π = Complex.arg z + π * (1 + s) := by
  rcases hs with rfl | rfl
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg (by linarith)]
    ring
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by linarith)]
    ring

/-- Near the boundary of a disc of the edge that is a circle of the rim, with no rim inside, the
disc is one side of the sheet, and the angle that is zero on the boundary is the principal one
there. -/
private theorem exists_discAngle (hφ : P.IsSheet φ) {g : ℂ → N} (hg : IsDiscMap g)
    [T2Space N] (hgE : MapsTo g (closedBall 0 1) P.edge) (hgS : MapsTo g (sphere 0 1) (P.rim φ))
    (hgB : ∀ z ∈ ball (0 : ℂ) 1, φ (g z) ≠ 1) :
    ∃ (A : N → ℝ) (s : ℝ), (s = 1 ∨ s = -1) ∧ ContinuousOn A (g '' closedBall 0 1) ∧
      (∀ y ∈ g '' closedBall 0 1, (Circle.exp (A y) : ℂ) = φ y) ∧
      ∀ x ∈ g '' sphere 0 1, ∀ᶠ y in 𝓝[P.edge] x,
        (y ∈ g '' closedBall 0 1 → A y = Complex.arg (φ y)) ∧
          (y ∉ g '' closedBall 0 1 → φ y ≠ 1 → s * (φ y).im < 0) := by
  obtain ⟨α, hα, hαe⟩ := exists_angle_of_isDiscMap hg hφ hgE
  set D := g '' closedBall 0 1
  have hone : ∀ z ∈ sphere (0 : ℂ) 1, ∃ n : ℤ, α z = n * (2 * π) := fun z hz =>
    Circle.exp_eq_one.1 (Subtype.ext ((hαe z (sphere_subset_closedBall hz)).trans (hgS hz).2))
  obtain ⟨n, hn⟩ := hone 1 (by simp)
  have hS : IsPreconnected (sphere (0 : ℂ) 1) :=
    isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1
  have hnS : ∀ z ∈ sphere (0 : ℂ) 1, α z = n * (2 * π) := fun z hz => by
    have hcount : (α '' sphere 0 1).Countable :=
      (Set.countable_range fun i : ℤ => (i : ℝ) * (2 * π)).mono <| by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨i, hi⟩ := hone w hw
        exact ⟨i, hi.symm⟩
    rw [← hn]
    exact hcount.isTotallyDisconnected _ subset_rfl
      (hS.image α (hα.mono sphere_subset_closedBall)) (mem_image_of_mem _ hz)
      (mem_image_of_mem _ (by simp))
  set β : ℂ → ℝ := fun z => α z - n * (2 * π)
  have hβ : ContinuousOn β (closedBall 0 1) := hα.sub continuousOn_const
  have hβe : ∀ z ∈ closedBall (0 : ℂ) 1, (Circle.exp (β z) : ℂ) = φ (g z) := fun z hz => by
    rw [Circle.exp_sub, Circle.exp_eq_one.2 ⟨n, rfl⟩, div_one]
    exact hαe z hz
  have hβ0 : ∀ z ∈ sphere (0 : ℂ) 1, β z = 0 := fun z hz => sub_eq_zero.2 (hnS z hz)
  have hne : ∀ z ∈ ball (0 : ℂ) 1, β z ≠ 0 := fun z hz h => hgB z hz (by
    rw [← hβe z (ball_subset_closedBall hz), h, Circle.exp_zero, Circle.coe_one])
  obtain ⟨s, hs, hsb⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ ball (0 : ℂ) 1, 0 < s * β z := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc := (convex_ball (0 : ℂ) 1).isPreconnected
    have hβb := hβ.mono (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
    rcases (hne 0 h0).lt_or_gt with h | h
    · refine ⟨-1, Or.inr rfl, fun z hz => ?_⟩
      by_contra! hle
      obtain ⟨w, hw, hw0⟩ := hc.intermediate_value h0 hz hβb
        (show (0 : ℝ) ∈ Icc (β 0) (β z) from ⟨h.le, by linarith⟩)
      exact hne w hw hw0
    · refine ⟨1, Or.inl rfl, fun z hz => ?_⟩
      by_contra! hle
      obtain ⟨w, hw, hw0⟩ := hc.intermediate_value hz h0 hβb
        (show (0 : ℝ) ∈ Icc (β z) (β 0) from ⟨by linarith, h.le⟩)
      exact hne w hw hw0
  set R := invFunOn g (closedBall 0 1)
  have hR : ∀ z ∈ closedBall (0 : ℂ) 1, R (g z) = z := fun z hz =>
    hg.injOn.leftInvOn_invFunOn hz
  have hA : ContinuousOn (β ∘ R) D := hβ.comp
    (continuousOn_invFunOn (isCompact_closedBall _ _) hg.continuousOn hg.injOn)
    fun y hy => invFunOn_mem hy
  refine ⟨β ∘ R, s, hs, hA, fun y ⟨z, hz, hy⟩ => by rw [← hy, comp_apply, hR z hz, hβe z hz], ?_⟩
  rintro x ⟨z₀, hz₀, rfl⟩
  have hx : g z₀ ∈ D := mem_image_of_mem g (sphere_subset_closedBall hz₀)
  have hrim : g z₀ ∈ P.rim φ := hgS hz₀
  obtain ⟨V, hV, hVs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ((hA _ hx).eventually_mem
    (Ioo_mem_nhds (show -(π / 2) < β (R (g z₀)) by
      rw [hR _ (sphere_subset_closedBall hz₀), hβ0 _ hz₀]; linarith [Real.pi_pos])
      (show β (R (g z₀)) < π / 2 by
      rw [hR _ (sphere_subset_closedBall hz₀), hβ0 _ hz₀]; linarith [Real.pi_pos])))
  have harg : ∀ y ∈ V ∩ D, (β ∘ R) y = Complex.arg (φ y) ∧
      (φ y ≠ 1 → 0 < s * (φ y).im) := by
    rintro _ ⟨hy, z, hz, rfl⟩
    have hlt : -(π / 2) < β z ∧ β z < π / 2 := by
      have := hVs ⟨hy, mem_image_of_mem g hz⟩
      rwa [mem_ofPred, comp_apply, hR z hz, mem_Ioo] at this
    have he : φ (g z) = Complex.exp (β z * Complex.I) := by
      rw [← hβe z hz, Circle.coe_exp]
    refine ⟨?_, fun h1 => ?_⟩
    · rw [comp_apply, hR z hz, he, Complex.arg_exp_mul_I, eq_comm, toIocMod_eq_self]
      exact ⟨by linarith [Real.pi_pos, hlt.1], by linarith [Real.pi_pos, hlt.2]⟩
    · have hzb : z ∈ ball (0 : ℂ) 1 := by
        rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
        · exact absurd (hgS (mem_sphere_zero_iff_norm.2 h)).2 h1
        · exact mem_ball_zero_iff.2 h
      rw [he, Complex.exp_ofReal_mul_I_im]
      have hsβ := hsb z hzb
      rcases hs with rfl | rfl
      · rw [one_mul] at hsβ ⊢
        exact Real.sin_pos_of_pos_of_lt_pi hsβ (by linarith [Real.pi_pos, hlt.2])
      · rw [neg_one_mul, neg_pos] at hsβ ⊢
        exact Real.sin_neg_of_neg_of_neg_pi_lt hsβ (by linarith [Real.pi_pos, hlt.1])
  obtain ⟨O, hO, hOe⟩ := hg.exists_isOpen_inter_eq P.hasPlaneCharts_edge hgE
  obtain ⟨W, hW, hxW, hWV, -, -, hbox⟩ := exists_submersion_box
    (P.isCompactSide.contMDiff.prodMk_space (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff))
    (hφ.transverse _ hrim.1 hrim.2) (inter_mem hV
      ((isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
        (show 0 < (φ (g z₀)).re by simp [hrim.2])))
  have hcv : Convex ℝ (({0} : Set ℝ) ×ˢ {t : ℝ | 0 < s * t}) :=
    (convex_singleton 0).prod ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.mulLeft ℝ s))
  set T := W ∩ (fun y => (P.height y, (φ y).im)) ⁻¹' (({0} : Set ℝ) ×ˢ {t : ℝ | 0 < s * t})
  have hT : ∀ y, y ∈ T ↔ y ∈ W ∧ y ∈ P.edge ∧ 0 < s * (φ y).im := fun _ => Iff.rfl
  have hTD : T ⊆ D := by
    obtain ⟨w, hwW, hwb⟩ := mem_closure_iff.1
      (hg.mem_closure_image_ball (z := z₀) (mem_sphere_zero_iff_norm.1 hz₀).le) W hW hxW
    have hwT : w ∈ T := by
      obtain ⟨z, hz, rfl⟩ := hwb
      exact (hT _).2 ⟨hwW, hgE (ball_subset_closedBall hz),
        (harg _ ⟨(hWV hwW).1, mem_image_of_mem g (ball_subset_closedBall hz)⟩).2 (hgB z hz)⟩
    have hbd : ∀ y ∈ T, y ∈ D → y ∈ O := by
      rintro y hyT ⟨z, hz, rfl⟩
      rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
      · have := ((hT _).1 hyT).2.2
        rw [(hgS (mem_sphere_zero_iff_norm.2 h)).2] at this
        simp at this
      · exact (hOe.ge (mem_image_of_mem g (mem_ball_zero_iff.2 h))).2
    intro y hyT
    by_contra hyD
    obtain ⟨v, hvT, hvO, hvD⟩ := (hbox _ hcv).1 O Dᶜ hO hg.isCompact_image.isClosed.isOpen_compl
      (fun v hv => (em (v ∈ D)).elim (fun h => Or.inl (hbd v hv h)) Or.inr)
      ⟨w, hwT, (hOe.ge hwb).2⟩ ⟨y, hyT, hyD⟩
    exact hvD (image_mono ball_subset_closedBall (hOe.le ⟨((hT v).1 hvT).2.1, hvO⟩))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW), self_mem_nhdsWithin]
    with y hyW hyE
  refine ⟨fun hy => (harg y ⟨(hWV hyW).1, hy⟩).1, fun hy h1 => ?_⟩
  by_contra! hle
  rcases hle.eq_or_lt with h | h
  · refine h1 (hφ.eq_one_of_im_eq_zero (edge_subset_side hyE) ?_ (hWV hyW).2.le)
    rcases hs with rfl | rfl <;> linarith
  · exact hy (hTD ((hT y).2 ⟨hyW, hyE, h⟩))

variable [T2Space N]

/-- If the rim consists of the boundaries of finitely many disjoint discs of the edge with no rim
inside, the class of the sheet has a lift on the edge. -/
theorem IsSheet.hasLiftOn_edge_of_discs (hφ : P.IsSheet φ) {ι : Type*} [Finite ι] {g : ι → ℂ → N}
    (hg : ∀ i, IsDiscMap (g i)) (hgE : ∀ i, MapsTo (g i) (closedBall 0 1) P.edge)
    (hgS : ∀ i, MapsTo (g i) (sphere 0 1) (P.rim φ))
    (hgB : ∀ i, ∀ z ∈ ball (0 : ℂ) 1, φ (g i z) ≠ 1)
    (hd : Pairwise fun i j => Disjoint (g i '' closedBall 0 1) (g j '' closedBall 0 1))
    (hrim : P.rim φ ⊆ ⋃ i, g i '' sphere 0 1) :
    HasLiftOn (sheetClass φ) P.edge := by
  classical
  choose A s hs hA hAe hAn using fun i => exists_discAngle hφ (hg i) (hgE i) (hgS i) (hgB i)
  set D : ι → Set N := fun i => g i '' closedBall 0 1
  have hDc : ∀ i, IsClosed (D i) := fun i => (hg i).isCompact_image.isClosed
  set θ : N → ℝ := fun y => if h : ∃ i, y ∈ D i then A h.choose y + π * (1 + s h.choose) else
    Complex.arg (-φ y) + π
  have hdisj : ∀ i y, y ∈ D i → ∀ j, j ≠ i → y ∉ D j := fun i y hy j hj hy' =>
    disjoint_left.1 (hd hj) hy' hy
  have hin : ∀ i y, y ∈ D i → θ y = A i y + π * (1 + s i) := fun i y hy => by
    have h : ∃ i, y ∈ D i := ⟨i, hy⟩
    rw [show θ y = _ from dif_pos h,
      show h.choose = i from by_contra fun hne => hdisj i y hy _ hne h.choose_spec]
  have hout : ∀ y, (∀ i, y ∉ D i) → θ y = Complex.arg (-φ y) + π := fun y hy =>
    dif_neg fun h => hy _ h.choose_spec
  have hn : ∀ y ∈ P.edge, ‖φ y‖ = 1 := fun y hy => hφ.norm_eq_one y (edge_subset_side hy)
  have hslit : ∀ y ∈ P.edge, φ y ≠ 1 → -φ y ∈ Complex.slitPlane := fun y hy h1 => by
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, neg_pos, neg_ne_zero]
    by_contra! hc
    exact h1 (hφ.eq_one_of_im_eq_zero (edge_subset_side hy) hc.2 hc.1)
  have hne : ∀ y ∈ P.edge, (∀ i, y ∉ g i '' sphere 0 1) → φ y ≠ 1 := fun y hy hyS h1 => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hrim ⟨hy, h1⟩)
    exact hyS i hi
  refine ⟨θ, fun y hyE => ?_, fun y hyE => ?_⟩
  · by_cases hy : ∃ i, y ∈ D i
    · obtain ⟨i, z, hz, rfl⟩ := hy
      have hyD : g i z ∈ D i := mem_image_of_mem (g i) hz
      have hoff : ∀ᶠ w in 𝓝[P.edge] (g i z), ∀ j, j ≠ i → w ∉ D j :=
        eventually_all.2 fun j => (em (j = i)).elim (fun h => .of_forall fun w hj => absurd h hj)
          fun h => (eventually_of_mem (nhdsWithin_le_nhds
            ((hDc j).isOpen_compl.mem_nhds (hdisj i _ hyD j h))) fun w hw _ => hw)
      rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
      · have hzS : g i z ∈ g i '' sphere 0 1 := ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩
        have h1 : φ (g i z) = 1 := (hgS i (mem_sphere_zero_iff_norm.2 h)).2
        have key : θ =ᶠ[𝓝[P.edge] (g i z)] fun w => Complex.arg (φ w) + π * (1 + s i) := by
          filter_upwards [hoff, hAn i _ hzS, self_mem_nhdsWithin,
            mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const
              (Complex.continuous_re.comp hφ.contMDiff.continuous)).mem_nhds
              (show 0 < (φ (g i z)).re by simp [h1]))] with w hw hwn hwE hwre
          by_cases hwi : w ∈ D i
          · rw [hin i w hwi, hwn.1 hwi]
          · have hall : ∀ j, w ∉ D j := fun j =>
              (em (j = i)).elim (fun h => h ▸ hwi) (hw j)
            have hw1 : φ w ≠ 1 := hne w hwE fun j hj =>
              hall j (image_mono sphere_subset_closedBall hj)
            have him := hwn.2 hwi hw1
            rw [hout w hall, arg_neg_add_pi (hs i) him]
        refine ContinuousWithinAt.congr_of_eventuallyEq
          (ContinuousAt.continuousWithinAt ?_) key (key.eq_of_nhdsWithin hyE)
        exact ((Complex.continuousAt_arg (by rw [h1]; simp)).comp
          hφ.contMDiff.continuous.continuousAt).add continuousAt_const
      · obtain ⟨O, hO, hOe⟩ := (hg i).exists_isOpen_inter_eq P.hasPlaneCharts_edge (hgE i)
        have hmem : D i ∈ 𝓝[P.edge] (g i z) := mem_nhdsWithin.2 ⟨O, hO,
          (hOe.ge (mem_image_of_mem (g i) (mem_ball_zero_iff.2 h))).2,
          fun w hw => image_mono ball_subset_closedBall (hOe.le ⟨hw.2, hw.1⟩)⟩
        refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hmem
        exact ((hA i _ hyD).add continuousWithinAt_const).congr (hin i) (hin i _ hyD)
    · push Not at hy
      have key : θ =ᶠ[𝓝[P.edge] y] fun w => Complex.arg (-φ w) + π := by
        filter_upwards [eventually_all.2 fun i =>
          nhdsWithin_le_nhds ((hDc i).isOpen_compl.mem_nhds (hy i))] with w hw
        exact hout w hw
      refine ContinuousWithinAt.congr_of_eventuallyEq
        (ContinuousAt.continuousWithinAt ?_) key (hout y hy)
      exact (((Complex.continuousAt_arg (hslit y hyE (hne y hyE fun i h =>
        hy i (image_mono sphere_subset_closedBall h)))).comp (f := fun w => -φ w)
          hφ.contMDiff.continuous.neg.continuousAt)).add continuousAt_const
  · refine Circle.ext ?_
    rw [coe_sheetClass (hn y hyE)]
    have hturn : ∀ i, Circle.exp (π * (1 + s i)) = 1 := fun i => by
      rcases hs i with h | h <;> rw [h]
      · exact Circle.exp_eq_one.2 ⟨1, by push_cast; ring⟩
      · simp
    by_cases hy : ∃ i, y ∈ D i
    · obtain ⟨i, hi⟩ := hy
      rw [hin i y hi, Circle.exp_add, hturn, mul_one, hAe i y hi]
    · push Not at hy
      have h1 := Complex.norm_mul_exp_arg_mul_I (-φ y)
      rw [norm_neg, hn y hyE, Complex.ofReal_one, one_mul] at h1
      rw [hout y hy, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add, h1,
        Complex.exp_pi_mul_I]
      ring

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- A disc bounded by one end of an annulus, continued along it to the other end. -/
theorem exists_disc_other_end {e : Circle × I → N} (he : Continuous e) (hi : Injective e)
    {f : ℂ → N} (hf : ContinuousOn f (closedBall 0 1)) (hfi : InjOn f (sphere 0 1)) (i j : I)
    (hfS : f '' sphere 0 1 = range fun u => e (u, i)) :
    ∃ f' : ℂ → N, ContinuousOn f' (closedBall 0 1) ∧ InjOn f' (sphere 0 1) ∧
      f' '' closedBall 0 1 ⊆ f '' closedBall 0 1 ∪ range e ∧
      f' '' sphere 0 1 = range fun u => e (u, j) := by
  classical
  have hec : Continuous fun u => e (u, i) := he.comp (Continuous.prodMk_left i)
  have hmem : ∀ v : Circle, ∃ u, e (u, i) = f v := fun v =>
    hfS.le ⟨_, mem_sphere_zero_iff_norm.2 (Circle.norm_coe v), rfl⟩
  choose k hk using hmem
  have hkc : Continuous k := by
    refine (hec.isClosedEmbedding fun a b h => (Prod.ext_iff.1 (hi h)).1).isEmbedding
      |>.continuous_iff.2 ?_
    rw [show (fun u => e (u, i)) ∘ k = fun v : Circle => f v from funext hk]
    exact hf.comp_continuous continuous_subtype_val fun v =>
      mem_closedBall_zero_iff.2 (Circle.norm_coe v).le
  have hki : Injective k := fun a b h => Circle.ext (hfi
    (mem_sphere_zero_iff_norm.2 (Circle.norm_coe a))
    (mem_sphere_zero_iff_norm.2 (Circle.norm_coe b)) (by rw [← hk a, ← hk b, h]))
  have hks := surjective_of_injective_circle hkc hki
  let m : ℂ → I := fun z => projIcc 0 1 zero_le_one
    ((2 - 2 * ‖z‖) * (i : ℝ) + (2 * ‖z‖ - 1) * (j : ℝ))
  let d : ℂ → Circle := fun z => Circle.exp (Complex.arg z)
  have hd : ∀ {z : ℂ}, z ≠ 0 → (d z : ℂ) = z / (‖z‖ : ℂ) := fun {z} hz => by
    rw [eq_div_iff (by simpa using hz), mul_comm, Circle.coe_exp]
    exact Complex.norm_mul_exp_arg_mul_I z
  let f' : ℂ → N := fun z => if ‖z‖ ≤ 1 / 2 then f (2 * z) else e (k (d z), m z)
  have hhalf : ∀ z : ℂ, ‖z‖ = 1 / 2 → f (2 * z) = e (k (d z), m z) := fun z hz => by
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have hm : m z = i := by
      simp only [m, hz]
      rw [show (2 - 2 * (1 / 2 : ℝ)) * (i : ℝ) + (2 * (1 / 2) - 1) * (j : ℝ) = i by ring]
      exact projIcc_val _ i
    rw [hm, hk, hd hz0, hz]
    norm_num
    ring_nf
  have hdc : ContinuousOn d {z | z ≠ 0} := IsInducing.subtypeVal.continuousOn_iff.2
    ((continuousOn_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousOn
      fun z (hz : z ≠ 0) => by simpa using hz).congr fun z hz => hd hz)
  have hf' : ContinuousOn f' (closedBall 0 1) := by
    refine ContinuousOn.if (fun z hz => hhalf z (frontier_le_subset_eq continuous_norm
      continuous_const hz.2)) ?_ ?_
    · rw [(isClosed_le continuous_norm continuous_const).closure_eq]
      refine hf.comp (continuous_const.mul continuous_id).continuousOn fun z hz => ?_
      rw [mem_closedBall_zero_iff]
      show ‖2 * z‖ ≤ 1
      rw [norm_mul, Complex.norm_ofNat]
      linarith [show ‖z‖ ≤ 1 / 2 from hz.2]
    · refine ((he.comp (hkc.prodMap continuous_id)).comp_continuousOn
        ((hdc.mono fun z hz => ?_).prodMk (Continuous.continuousOn (by fun_prop))))
      have hge : (1 : ℝ) / 2 ≤ ‖z‖ := closure_lt_subset_le continuous_const continuous_norm
        (closure_mono (fun w (hw : ¬ ‖w‖ ≤ 1 / 2) => not_le.1 hw) hz.2)
      exact fun h => by rw [h, norm_zero] at hge; linarith
  have hm1 : ∀ z : ℂ, ‖z‖ = 1 → f' z = e (k (d z), j) := fun z hz => by
    have hm : m z = j := by
      simp only [m, hz]
      rw [show (2 - 2 * (1 : ℝ)) * (i : ℝ) + (2 * 1 - 1) * (j : ℝ) = j by ring]
      exact projIcc_val _ j
    rw [← hm]
    exact if_neg (by rw [hz]; norm_num)
  have hdu : ∀ u : Circle, d u = u := fun u => Circle.ext (by
    rw [hd (Circle.coe_ne_zero u), Circle.norm_coe, Complex.ofReal_one, div_one])
  refine ⟨f', hf', fun z hz w hw h => ?_, ?_, Set.ext fun y => ⟨?_, ?_⟩⟩
  · rw [mem_sphere_zero_iff_norm] at hz hw
    rw [hm1 z hz, hm1 w hw] at h
    have h' := congrArg Subtype.val (hki (Prod.ext_iff.1 (hi h)).1)
    rwa [hd (norm_ne_zero_iff.1 (hz ▸ one_ne_zero)), hd (norm_ne_zero_iff.1 (hw ▸ one_ne_zero)),
      hz, hw, Complex.ofReal_one, div_one, div_one] at h'
  · rintro _ ⟨z, -, rfl⟩
    simp only [f']
    split_ifs with h
    · refine Or.inl (mem_image_of_mem f (mem_closedBall_zero_iff.2 ?_))
      rw [norm_mul, Complex.norm_ofNat]
      linarith
    · exact Or.inr (mem_range_self _)
  · rintro ⟨z, hz, rfl⟩
    exact ⟨k (d z), (hm1 z (mem_sphere_zero_iff_norm.1 hz)).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := hks u
    exact ⟨v, mem_sphere_zero_iff_norm.2 (Circle.norm_coe v), by
      rw [hm1 v (Circle.norm_coe v), hdu]⟩

variable [SigmaCompactSpace N]

/-- The rim of an annulus off the sutures from one part of the edge to the other consists of two
components, the images of the ends, one in each part. -/
theorem IsSheet.exists_annulus_ends (hφ : P.IsSheet φ)
    (hA : Nonempty (P.sheet φ ≃ₜ Circle × Icc (0 : ℝ) 1)) (hd : Disjoint (P.rim φ) P.sutures)
    (hp : (P.rim φ ∩ P.rPlus).Nonempty) (hm : (P.rim φ ∩ P.rMinus).Nonempty) :
    ∃ e : Circle × I → N, IsEmbedding e ∧ range e = P.sheet φ ∧
      P.rim φ = (range fun u => e (u, 0)) ∪ range (fun u => e (u, 1)) ∧
      (∀ u, 0 < P.sign (e (u, 0)) ∧ P.sign (e (u, 1)) < 0) ∧
      ∀ u, connectedComponentIn (P.rim φ) (e (u, 0)) = (range fun v => e (v, 0)) ∧
        connectedComponentIn (P.rim φ) (e (u, 1)) = range fun v => e (v, 1) := by
  obtain ⟨h⟩ := hA
  obtain ⟨-, hB⟩ := hφ.isTopologicalManifoldWithBoundary_sheet
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  set e₀ : Circle × I → N := fun p => (h.symm p : N)
  have he₀ : IsEmbedding e₀ := IsEmbedding.subtypeVal.comp h.symm.isEmbedding
  have hr₀ : range e₀ = P.sheet φ := by
    rw [show e₀ = Subtype.val ∘ h.symm from rfl, range_comp, h.symm.surjective.range_eq,
      image_univ, Subtype.range_coe]
  have hrim : ∀ p, e₀ p ∈ P.rim φ ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := fun p => by
    have h1 : P.height (e₀ p) = 0 ↔ h.symm p ∈ manifoldBoundary 2 (P.sheet φ) := by rw [hB]; rfl
    rw [← Annulus.mem_boundary_iff p, ← (h.symm : Circle × I ≃ₜ P.sheet φ).injective.mem_set_image,
      image_manifoldBoundary, ← h1]
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, (h.symm p).2.2⟩⟩
  have hends : P.rim φ = (range fun u => e₀ (u, 0)) ∪ range (fun u => e₀ (u, 1)) := by
    refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
    · obtain ⟨⟨u, t⟩, rfl⟩ := hr₀.ge (show x ∈ P.sheet φ from ⟨(hx.1).ge, hx.2⟩)
      rcases (hrim (u, t)).1 hx with ht | ht
      · exact Or.inl ⟨u, by rw [show (0 : I) = t from Subtype.ext ht.symm]⟩
      · exact Or.inr ⟨u, by rw [show (1 : I) = t from Subtype.ext ht.symm]⟩
    · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩)
      · exact (hrim _).2 (Or.inl rfl)
      · exact (hrim _).2 (Or.inr rfl)
  have hsign : ∀ x ∈ P.rim φ, P.sign x ≠ 0 := fun x hx h0 => disjoint_left.1 hd hx ⟨hx.1, h0⟩
  have hend : ∀ i : I, IsPreconnected (range fun u => e₀ (u, i)) := fun i =>
    isPreconnected_range (he₀.continuous.comp (Continuous.prodMk_left i))
  have hone : ∀ S : Set N, IsPreconnected S → S ⊆ P.rim φ → ∀ x ∈ S, ∀ y ∈ S,
      0 < P.sign x → 0 < P.sign y := fun S hS hSr x hx y hy h0 => by
    by_contra! hle
    obtain ⟨w, hw, hw0⟩ := hS.intermediate_value hy hx P.continuous_sign.continuousOn ⟨hle, h0.le⟩
    exact hsign w (hSr hw) hw0
  have hsub : ∀ i : I, (i = 0 ∨ i = 1) → (range fun u => e₀ (u, i)) ⊆ P.rim φ := fun i hi => by
    rw [hends]; rcases hi with rfl | rfl
    exacts [subset_union_left, subset_union_right]
  obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : I, ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) ∧
      (∀ u, 0 < P.sign (e₀ (u, i))) ∧ ∀ u, P.sign (e₀ (u, j)) < 0 := by
    obtain ⟨x, hxr, hxp⟩ := hp
    obtain ⟨y, hyr, hym⟩ := hm
    have hx0 : 0 < P.sign x := hxp.2.lt_of_ne (hsign x hxr).symm
    have hy0 : P.sign y < 0 := hym.2.lt_of_ne (hsign y hyr)
    have key : ∀ i : I, (i = 0 ∨ i = 1) → (x ∈ range (fun u => e₀ (u, i)) →
        ∀ u, 0 < P.sign (e₀ (u, i))) ∧ (y ∈ range (fun u => e₀ (u, i)) →
          ∀ u, P.sign (e₀ (u, i)) < 0) := fun i hi =>
      ⟨fun hx u => hone _ (hend i) (hsub i hi) x hx _ (mem_range_self u) hx0, fun hy u =>
        lt_of_not_ge fun h => lt_irrefl (0 : ℝ) <|
          ((hone _ (hend i) (hsub i hi) _
            (mem_range_self u)
          y hy (h.lt_of_ne (hsign _ (hsub i hi (mem_range_self u))).symm))).trans hy0⟩
    obtain ⟨hx₀, hy₀⟩ := key 0 (Or.inl rfl)
    obtain ⟨hx₁, hy₁⟩ := key 1 (Or.inr rfl)
    rcases hends.le hxr with hx | hx <;> rcases hends.le hyr with hy | hy
    · exact absurd (hx₀ hx 1) (hy₀ hy 1).not_gt
    · exact ⟨0, 1, Or.inl ⟨rfl, rfl⟩, hx₀ hx, hy₁ hy⟩
    · exact ⟨1, 0, Or.inr ⟨rfl, rfl⟩, hx₁ hx, hy₀ hy⟩
    · exact absurd (hx₁ hx 1) (hy₁ hy 1).not_gt
  obtain ⟨flip, hflip0, hflip1⟩ : ∃ flip : Circle × I ≃ₜ Circle × I,
      (∀ u, flip (u, 0) = (u, i)) ∧ ∀ u, flip (u, 1) = (u, j) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Homeomorph.refl _, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨(Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph,
        fun _ => by simp, fun _ => by simp⟩
  have hrange : (P.rim φ) = (range fun u => e₀ (u, i)) ∪ range (fun u => e₀ (u, j)) := by
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hends
    · rw [hends, union_comm]
  refine ⟨e₀ ∘ flip, he₀.comp flip.isEmbedding, by rw [flip.surjective.range_comp, hr₀],
    by simp only [comp_apply, hflip0, hflip1]; exact hrange,
    fun u => by simp only [comp_apply, hflip0, hflip1]; exact ⟨hi u, hj u⟩, fun u => ?_⟩
  simp only [comp_apply, hflip0, hflip1]
  have hcomp : ∀ a b : I, P.rim φ = (range fun u => e₀ (u, a)) ∪ range (fun u => e₀ (u, b)) →
      (∀ u v, ¬ (0 < P.sign (e₀ (u, a)) ↔ 0 < P.sign (e₀ (v, b)))) → ∀ u,
      connectedComponentIn (P.rim φ) (e₀ (u, a)) = range fun v => e₀ (v, a) :=
      fun a b hr hne u => by
    have hmem : e₀ (u, a) ∈ P.rim φ := hr.ge (Or.inl (mem_range_self u))
    refine Subset.antisymm (fun z hz => ?_) ((hend a).subset_connectedComponentIn
      (mem_range_self u) (fun z hz => hr.ge (Or.inl hz)))
    rcases hr.le (connectedComponentIn_subset _ _ hz) with h | ⟨v, rfl⟩
    · exact h
    have hC := isPreconnected_connectedComponentIn (F := P.rim φ) (x := e₀ (u, a))
    exact absurd ⟨hone _ hC (connectedComponentIn_subset _ _) _ (mem_connectedComponentIn hmem) _
      hz, hone _ hC (connectedComponentIn_subset _ _) _ hz _ (mem_connectedComponentIn hmem)⟩
      (hne u v)
  exact ⟨hcomp i j hrange (fun u v h => (h.1 (hi u)).not_gt (hj v)) u,
    hcomp j i (hrange.trans (union_comm _ _)) (fun u v h => (h.2 (hi v)).not_gt (hj u)) u⟩

variable [NormalSpace N] [SimplyConnectedSpace N] [LocallyPathConnectedSpace N]

/-- In a taut piece with sutures an annulus from one part of the edge to the other with a class
that is not zero is a product annulus. -/
theorem IsSheet.isProductAnnulus (hN : IsOrientableManifold 3 N) (hP : P.IsTaut)
    (hsut : P.sutures.Nonempty) (hφ : P.IsSheet φ) (hc : IsConnected (P.sheet φ))
    (hne : ¬ IsNullSheet P φ) (hA : Nonempty (P.sheet φ ≃ₜ Circle × Icc (0 : ℝ) 1))
    (hd : Disjoint (P.rim φ) P.sutures) (hp : (P.rim φ ∩ P.rPlus).Nonempty)
    (hm : (P.rim φ ∩ P.rMinus).Nonempty) :
    IsProductAnnulus P φ := by
  refine ⟨hφ, hc, hne, hA, hd, hp, hm, fun x hx => ?_⟩
  have hinc : ∀ S ∈ ({P.rPlus, P.rMinus} : Set (Set N)), ∀ f : ℂ → N,
      ContinuousOn f (closedBall 0 1) → InjOn f (sphere 0 1) →
      MapsTo f (closedBall 0 1) P.side → MapsTo f (sphere 0 1) (S \ P.sutures) →
      ∃ D, IsDiscMap D ∧ MapsTo D (closedBall 0 1) (S \ P.sutures) ∧
        D '' sphere 0 1 = f '' sphere 0 1 := fun S hS f hf hi hm hb => by
    obtain ⟨D, hD, hDE, hDf⟩ := hP.exists_disc_edge hN hsut hf hm hi fun z hz =>
      ⟨by rcases hS with rfl | rfl <;> exact (hb hz).1.1, (hb hz).2⟩
    refine ⟨D, hD, fun z hz => ⟨?_, (hDE hz).2⟩, hDf⟩
    -- a connected set off the sutures stays in its part
    have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2 norm_one
    have hne : ∀ w ∈ closedBall (0 : ℂ) 1, P.sign (D w) ≠ 0 := fun w hw h =>
      (hDE hw).2 ⟨(hDE hw).1, h⟩
    obtain ⟨w, hw, hwS⟩ := hDf.le (mem_image_of_mem D h1)
    have hw' : D 1 ∈ S := hwS ▸ (hb hw).1
    have key : ∀ s : ℝ, 0 ≤ s * P.sign (D 1) → s ≠ 0 → 0 ≤ s * P.sign (D z) := fun s h1' hs => by
      by_contra! hlt
      obtain ⟨r, hr, hr0⟩ := (convex_closedBall (0 : ℂ) 1).isPreconnected.intermediate_value hz
        (sphere_subset_closedBall h1) (f := fun v => s * P.sign (D v))
        (continuousOn_const.mul (P.continuous_sign.comp_continuousOn hD.continuousOn))
        ⟨hlt.le, h1'⟩
      exact hne r hr ((mul_eq_zero.1 hr0).resolve_left hs)
    rcases hS with rfl | rfl
    · refine ⟨(hDE hz).1, ?_⟩
      linarith [key 1 (by linarith [hw'.2]) one_ne_zero]
    · refine ⟨(hDE hz).1, ?_⟩
      linarith [key (-1) (by linarith [hw'.2]) (by norm_num)]
  rintro ⟨f, hf, hfs, hfi, hfx⟩
  obtain ⟨e, he, her, hrim, hsign, hcomp⟩ := hφ.exists_annulus_ends hA hd hp hm
  obtain ⟨i, hfe⟩ : ∃ i : I, f '' sphere 0 1 = range fun u => e (u, i) := by
    rcases hrim.le hx with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact ⟨0, hfx.trans (hcomp u).1⟩
    · exact ⟨1, hfx.trans (hcomp u).2⟩
  have key : ∀ j : I, ∀ S ∈ ({P.rPlus, P.rMinus} : Set (Set N)),
      (∀ u, e (u, j) ∈ S \ P.sutures) → ∃ D, IsDiscMap D ∧
        MapsTo D (closedBall 0 1) (S \ P.sutures) ∧ D '' sphere 0 1 = range fun u => e (u, j) := by
    intro j S hS hj
    obtain ⟨f', hf', hfi', hsub, hfS⟩ :=
      exists_disc_other_end he.continuous he.injective hf hfi i j hfe
    obtain ⟨D, hD, hDS, hDf⟩ := hinc S hS f' hf' hfi' (fun z hz => by
      rcases hsub (mem_image_of_mem f' hz) with ⟨w, hw, hwz⟩ | hz'
      · exact hwz ▸ hfs hw
      · exact (her.le hz').1)
      fun z hz => by
        obtain ⟨u, hu⟩ := hfS.le (mem_image_of_mem f' hz)
        exact hu ▸ hj u
    exact ⟨D, hD, hDS, hDf.trans hfS⟩
  have hedge : ∀ u, P.height (e (u, 0)) = 0 ∧ P.height (e (u, 1)) = 0 := fun u =>
    ⟨(hrim.ge (Or.inl (mem_range_self u))).1, (hrim.ge (Or.inr (mem_range_self u))).1⟩
  obtain ⟨D₀, hD₀, hD₀S, hD₀e⟩ := key 0 P.rPlus (Or.inl rfl) fun u =>
    ⟨⟨(hedge u).1, (hsign u).1.le⟩, fun h => (hsign u).1.ne' h.2⟩
  obtain ⟨D₁, hD₁, hD₁S, hD₁e⟩ := key 1 P.rMinus (Or.inr rfl) fun u =>
    ⟨⟨(hedge u).2, (hsign u).2.le⟩, fun h => (hsign u).2.ne h.2⟩
  have hpos : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < P.sign (D₀ z) := fun z hz =>
    (hD₀S hz).1.2.lt_of_ne fun h => (hD₀S hz).2 ⟨(hD₀S hz).1.1, h.symm⟩
  have hneg : ∀ z ∈ closedBall (0 : ℂ) 1, P.sign (D₁ z) < 0 := fun z hz =>
    (hD₁S hz).1.2.lt_of_ne fun h => (hD₁S hz).2 ⟨(hD₁S hz).1.1, h⟩
  have hball : ∀ {D : ℂ → N} {j : I}, IsDiscMap D → (D '' sphere 0 1 = range fun u => e (u, j)) →
      ∀ z ∈ ball (0 : ℂ) 1, D z ∉ range fun u => e (u, j) := fun {D j} hD hDe z hz h => by
    obtain ⟨w, hw, hwz⟩ := hDe.ge h
    rw [hD.injOn (sphere_subset_closedBall hw) (ball_subset_closedBall hz) hwz] at hw
    exact (mem_ball_zero_iff.1 hz).ne (mem_sphere_zero_iff_norm.1 hw)
  have hlift : HasLiftOn (sheetClass φ) P.edge := by
    refine hφ.hasLiftOn_edge_of_discs (g := fun b => cond b D₁ D₀)
      (Bool.forall_bool.2 ⟨hD₀, hD₁⟩)
      (Bool.forall_bool.2 ⟨fun z hz => (hD₀S hz).1.1, fun z hz => (hD₁S hz).1.1⟩)
      (Bool.forall_bool.2 ⟨fun z hz => hrim.ge (Or.inl (hD₀e.le (mem_image_of_mem D₀ hz))),
        fun z hz => hrim.ge (Or.inr (hD₁e.le (mem_image_of_mem D₁ hz)))⟩)
      (Bool.forall_bool.2 ⟨fun z hz h => ?_, fun z hz h => ?_⟩) ?_ ?_
    · rcases hrim.le ⟨(hD₀S (ball_subset_closedBall hz)).1.1, h⟩ with h' | ⟨u, hu⟩
      · exact hball hD₀ hD₀e z hz h'
      · have h' := hpos z (ball_subset_closedBall hz)
        rw [show cond false D₁ D₀ = D₀ from rfl, ← hu] at *
        exact h'.not_gt (hsign u).2
    · rcases hrim.le ⟨(hD₁S (ball_subset_closedBall hz)).1.1, h⟩ with ⟨u, hu⟩ | h'
      · have h' := hneg z (ball_subset_closedBall hz)
        rw [← hu] at h'
        exact h'.not_gt (hsign u).1
      · exact hball hD₁ hD₁e z hz h'
    · have h : Disjoint (D₀ '' closedBall 0 1) (D₁ '' closedBall 0 1) := by
        refine disjoint_left.2 ?_
        rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
        exact (hpos z hz).not_gt ((show D₁ w = D₀ z from hwz) ▸ hneg w hw)
      rintro (_ | _) (_ | _) hij
      exacts [absurd rfl hij, h, h.symm, absurd rfl hij]
    · rw [hrim, ← hD₀e, ← hD₁e]
      exact union_subset (subset_iUnion_of_subset false subset_rfl)
        (subset_iUnion_of_subset true subset_rfl)
  obtain ⟨θ, hθ, hθe⟩ :=
    HasLiftOn.side_of_edge P.continuous_height hφ.continuousOn_sheetClass hlift
  exact hne ⟨θ, hθ, fun y hy => by
    rw [← Circle.coe_exp, hθe y hy, coe_sheetClass (hφ.norm_eq_one y hy)]⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] [NormalSpace N]
  [SimplyConnectedSpace N] [LocallyPathConnectedSpace N] in
/-- Conjugation keeps the rim. -/
theorem rim_conj : P.rim (fun x => starRingEnd ℂ (φ x)) = P.rim φ := by
  refine Set.ext fun y => and_congr_right fun _ => ?_
  show starRingEnd ℂ (φ y) = 1 ↔ φ y = 1
  rw [← map_one (starRingEnd ℂ), (starRingEnd ℂ).injective.eq_iff, map_one]

omit [NormalSpace N] [SimplyConnectedSpace N] [LocallyPathConnectedSpace N] in
/-- A product annulus not both circles of which are parallel to filled sutures has a normal rim,
or its conjugate has one: just off a parallel circle the sign of the product of the suture
function and the imaginary part is constant. -/
theorem _root_.Canon.Sutured.IsProductAnnulus.hasNormalRim (h : IsProductAnnulus P φ)
    (hns : ¬ ∀ x ∈ P.rim φ, P.IsParallelToFilled φ x) :
    P.HasNormalRim φ ∨ P.HasNormalRim fun x => starRingEnd ℂ (φ x) := by
  obtain ⟨hφ, -, -, hA, hd, hp, hm, hess⟩ := h
  obtain ⟨e, he, her, hrim, hsign, hcomp⟩ := hφ.exists_annulus_ends hA hd hp hm
  have hend : ∀ y ∈ P.rim φ, ∃ (i : I), (connectedComponentIn (P.rim φ) y = range fun u => e (u, i))
      ∧ (i = 0 ∨ i = 1) := fun y hy => by
    rcases hrim.le hy with ⟨u, rfl⟩ | ⟨u, rfl⟩
    exacts [⟨0, (hcomp u).1, Or.inl rfl⟩, ⟨1, (hcomp u).2, Or.inr rfl⟩]
  have hno : NoTrivialCircle (P.edge \ P.filled) (P.rim φ) := by
    intro g hg hgE hgS
    have hone : g 1 ∈ P.rim φ := hgS (mem_sphere_zero_iff_norm.2 norm_one)
    obtain ⟨i, hC, -⟩ := hend _ hone
    have hsub : g '' sphere 0 1 ⊆ range fun u => e (u, i) := by
      rw [← hC]
      exact ((isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1).image g
        (hg.continuousOn.mono sphere_subset_closedBall)).subset_connectedComponentIn
        (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 norm_one)) hgS.image_subset
    refine hess _ hone ⟨g, hg.continuousOn, fun z hz => edge_subset_side (hgE hz).1,
      hg.injOn.mono sphere_subset_closedBall, ?_⟩
    rw [hC]
    refine hsub.antisymm ?_
    choose k hk using fun v : Circle =>
      hsub ⟨v, mem_sphere_zero_iff_norm.2 (Circle.norm_coe v), rfl⟩
    have hkc : Continuous k := (he.comp (isEmbedding_prodMkLeft i)).continuous_iff.2 (by
      rw [show (e ∘ fun u => (u, i)) ∘ k = fun v : Circle => g v from funext hk]
      exact hg.continuousOn.comp_continuous continuous_subtype_val fun v =>
        mem_closedBall_zero_iff.2 (Circle.norm_coe v).le)
    have hki : Injective k := fun a b hab => Circle.ext (hg.injOn
      (mem_closedBall_zero_iff.2 (Circle.norm_coe a).le)
      (mem_closedBall_zero_iff.2 (Circle.norm_coe b).le) (by
        rw [← hk a, ← hk b, hab]))
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := surjective_of_injective_circle hkc hki u
    exact ⟨v, mem_sphere_zero_iff_norm.2 (Circle.norm_coe v), (hk v).symm⟩
  have hbig : ¬ HasBigon (P.edge \ P.filled) (P.rim φ) (P.sutures \ P.filled) := by
    rintro ⟨g, hg, -⟩
    exact disjoint_left.1 hd (hg.upper (show ‖(1 : ℂ)‖ = 1 ∧ 0 ≤ (1 : ℂ).im by simp))
      (hg.lower (show ‖(1 : ℂ)‖ = 1 ∧ (1 : ℂ).im ≤ 0 by simp)).1
  have hno' : NoTrivialCircle (P.edge \ P.filled) (P.rim fun x => starRingEnd ℂ (φ x)) := by
    rwa [rim_conj]
  have hbig' : ¬ HasBigon (P.edge \ P.filled) (P.rim fun x => starRingEnd ℂ (φ x))
      (P.sutures \ P.filled) := by rwa [rim_conj]
  by_cases hex : ∃ x, P.IsParallelToFilled φ x
  swap
  · exact Or.inl ⟨hno, hbig, fun x hx => absurd ⟨x, hx⟩ hex⟩
  obtain ⟨x, hxr, c, hc, hci, hcE, hc0, hc1, hcs⟩ := hex
  -- the parallel circles are one component
  have hsame : ∀ y, P.IsParallelToFilled φ y →
      connectedComponentIn (P.rim φ) y = connectedComponentIn (P.rim φ) x := by
    intro y hy
    by_contra hne
    refine hns fun z hz => ?_
    obtain ⟨i, hi, hi'⟩ := hend x hxr
    obtain ⟨j, hj, hj'⟩ := hend y hy.1
    obtain ⟨k, hk, hk'⟩ := hend z hz
    have hij : i ≠ j := fun h => hne (by rw [hj, hi, h])
    have hcase : k = i ∨ k = j := by
      rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;> rcases hk' with rfl | rfl <;>
        first
          | exact Or.inl rfl
          | exact Or.inr rfl
          | exact absurd rfl hij
    rcases hcase with rfl | rfl
    · exact ⟨hz, c, hc, hci, hcE, by rw [hk, ← hi]; exact hc0, hc1, hcs⟩
    · obtain ⟨-, d, h1, h2, h3, h4, h5, h6⟩ := hy
      exact ⟨hz, d, h1, h2, h3, by rw [hk, ← hj]; exact h4, h5, h6⟩
  -- just off the circle the imaginary part has no zero
  have hne1 : ∀ θ, ∀ s ∈ Ioo (0 : ℝ) 1, φ (c (θ, s)) ≠ 1 := fun θ s hs h1 => by
    have hmem : c (θ, s) ∈ P.rim φ := ⟨hcE ⟨mem_univ _, hs.1.le, hs.2.le⟩, h1⟩
    have hpath : IsPreconnected ((fun t => c (θ, t)) '' Icc 0 s) :=
      isPreconnected_Icc.image _ (hc.comp (Continuous.prodMk_right θ).continuousOn
        fun t ht => ⟨mem_univ _, ht.1, ht.2.trans hs.2.le⟩)
    have hc0x : c (θ, 0) ∈ connectedComponentIn (P.rim φ) x :=
      hc0.le ⟨(θ, 0), ⟨mem_univ _, rfl⟩, rfl⟩
    have hnz : ∀ y ∈ (fun t => c (θ, t)) '' Icc 0 s, P.sign y ≠ 0 := by
      rintro _ ⟨t, ht, rfl⟩
      exact hcs θ t ⟨ht.1, ht.2.trans_lt hs.2⟩
    obtain ⟨i, hi, hi'⟩ := hend x hxr
    rw [hi] at hc0x
    obtain ⟨a, ha⟩ := hc0x
    obtain ⟨j, hj, hj'⟩ := hend _ hmem
    obtain ⟨b, hb⟩ := hj.le (mem_connectedComponentIn hmem)
    by_cases hij : i = j
    · have hcx : c (θ, s) ∈ connectedComponentIn (P.rim φ) x := by
        rw [hi, hij, ← hj]
        exact mem_connectedComponentIn hmem
      obtain ⟨⟨θ', t⟩, ⟨-, ht⟩, hq⟩ := hc0.ge hcx
      rw [mem_singleton_iff] at ht
      subst ht
      have := hci ⟨mem_univ _, le_rfl, zero_le_one⟩ ⟨mem_univ _, hs.1.le, hs.2.le⟩ hq
      exact hs.1.ne (Prod.ext_iff.1 this).2
    · have hopp : P.sign (c (θ, 0)) * P.sign (c (θ, s)) < 0 := by
        rw [← ha, ← hb]
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · exact absurd rfl hij
        · exact mul_neg_of_pos_of_neg (hsign a).1 (hsign b).2
        · exact mul_neg_of_neg_of_pos (hsign a).2 (hsign b).1
        · exact absurd rfl hij
      rcases mul_neg_iff.1 hopp with ⟨h0, hs'⟩ | ⟨h0, hs'⟩
      · obtain ⟨y, hy, hy0⟩ := hpath.intermediate_value (f := P.sign) (a := c (θ, s))
          ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩ (b := c (θ, 0)) ⟨0, ⟨le_rfl, hs.1.le⟩, rfl⟩
          P.continuous_sign.continuousOn ⟨hs'.le, h0.le⟩
        exact hnz y hy hy0
      · obtain ⟨y, hy, hy0⟩ := hpath.intermediate_value (f := P.sign) (a := c (θ, 0))
          ⟨0, ⟨le_rfl, hs.1.le⟩, rfl⟩ (b := c (θ, s)) ⟨s, ⟨hs.1.le, le_rfl⟩, rfl⟩
          P.continuous_sign.continuousOn ⟨h0.le, hs'.le⟩
        exact hnz y hy hy0
  obtain ⟨η, hη, hre⟩ : ∃ η > (0 : ℝ), ∀ θ, ∀ s ∈ Ioo 0 η, s < 1 ∧ 0 < (φ (c (θ, s))).re := by
    have hK : IsCompact ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 ∩
        (fun q : Circle × ℝ => (φ (c q)).re) ⁻¹' Iic 0) :=
      (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
        (((Complex.continuous_re.comp hφ.contMDiff.continuous).comp_continuousOn hc)
          |>.preimage_isClosed_of_isClosed (isClosed_univ.prod isClosed_Icc) isClosed_Iic)
        inter_subset_left
    rcases ((univ : Set Circle) ×ˢ Icc (0 : ℝ) 1 ∩
        (fun q : Circle × ℝ => (φ (c q)).re) ⁻¹' Iic 0).eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun θ s hs => ⟨hs.2, lt_of_not_ge fun h => ?_⟩⟩
      exact (he.le ⟨⟨mem_univ θ, hs.1.le, hs.2.le⟩, h⟩ : (θ, s) ∈ (∅ : Set (Circle × ℝ)))
    · obtain ⟨q, ⟨⟨-, hq⟩, hq0⟩, hmin⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
      have hqpos : 0 < q.2 := hq.1.lt_of_ne fun h => by
        have h1 : φ (c q) = 1 := (connectedComponentIn_subset (P.rim φ) x
          (hc0.le ⟨q, ⟨mem_univ _, h.symm⟩, rfl⟩)).2
        rw [mem_preimage, h1] at hq0
        simp at hq0
        linarith
      refine ⟨q.2, hqpos, fun θ s hs => ⟨hs.2.trans_le hq.2, lt_of_not_ge fun h => ?_⟩⟩
      exact hs.2.not_ge (hmin (a := (θ, s)) ⟨⟨mem_univ θ, hs.1.le, hs.2.le.trans hq.2⟩, h⟩)
  set F : Circle × ℝ → ℝ := fun q => P.sign (c q) * (φ (c q)).im
  have hne0 : ∀ q ∈ (univ : Set Circle) ×ˢ Ioo (0 : ℝ) η, F q ≠ 0 := fun q hq => by
    obtain ⟨hlt, hre⟩ := hre q.1 q.2 hq.2
    exact mul_ne_zero (hcs q.1 q.2 ⟨hq.2.1.le, hlt⟩) fun h => hne1 q.1 q.2 ⟨hq.2.1, hlt⟩
      (hφ.eq_one_of_im_eq_zero (edge_subset_side (hcE ⟨mem_univ _, hq.2.1.le, hlt.le⟩)) h hre.le)
  have hsub : (univ : Set Circle) ×ˢ Ioo (0 : ℝ) η ⊆ univ ×ˢ Icc 0 1 := fun q hq =>
    ⟨mem_univ _, hq.2.1.le, (hre q.1 q.2 hq.2).1.le⟩
  have hF : ContinuousOn F (univ ×ˢ Ioo 0 η) :=
    ((P.continuous_sign.comp_continuousOn hc).mul ((Complex.continuous_im.comp
      hφ.contMDiff.continuous).comp_continuousOn hc)).mono hsub
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hQ : IsPreconnected ((univ : Set Circle) ×ˢ Ioo 0 η) :=
    isPreconnected_univ.prod (isPreconnected_Ioo (a := (0 : ℝ)) (b := η))
  have hcoh : ∀ (ψ : N → ℂ), P.rim ψ = P.rim φ → (∀ θ, ∀ s ∈ Ioo (0 : ℝ) η,
      P.sign (c (θ, s)) * (ψ (c (θ, s))).im < 0) → P.HasCoherentRim ψ := by
    intro ψ hψ hneg y hy
    have hy' : P.IsParallelToFilled φ y := by rwa [IsParallelToFilled, hψ] at hy
    refine ⟨c, hc, hci, hcE, by rw [hψ, hsame y hy']; exact hc0, hc1, hcs, fun θ => ?_⟩
    filter_upwards [Ioo_mem_nhdsGT hη] with s hs using hneg θ s hs
  by_cases hneg : F (1, η / 2) < 0
  · refine Or.inl ⟨hno, hbig, hcoh φ rfl fun θ s hs => ?_⟩
    by_contra! hle
    obtain ⟨q, hq, hq0⟩ := hQ.intermediate_value (a := ((1 : Circle), η / 2))
      ⟨mem_univ _, by linarith, by linarith⟩ (b := (θ, s)) ⟨mem_univ θ, hs⟩ hF ⟨hneg.le, hle⟩
    exact hne0 q hq hq0
  · refine Or.inr ⟨hno', hbig', hcoh _ rim_conj fun θ s hs => ?_⟩
    rw [Complex.conj_im, mul_neg, neg_neg_iff_pos]
    by_contra! hle
    obtain ⟨q, hq, hq0⟩ := hQ.intermediate_value (a := (θ, s)) ⟨mem_univ θ, hs⟩
      (b := ((1 : Circle), η / 2)) ⟨mem_univ _, by linarith, by linarith⟩ hF
      ⟨hle, not_lt.1 hneg⟩
    exact hne0 q hq hq0

end Canon.Sutured.Piece

end

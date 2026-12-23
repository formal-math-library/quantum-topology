/-
An arc system about one disc of a closed surface moved to another disc.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.ArcSystem
import Canon.Lemmas.Jordan.Annulus
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Topology.CircleFamily

/-!
# Moving arc systems

On a closed connected surface a system of arcs about one disc, with marked points off a larger
disc, goes over into a system about any other disc with any marked points of the same number off
it, and the ends of its arcs can be turned away from any finite set.

## Main results

* `Manifold3.SeifertIsotopy.exists_homeomorph_radial_disc`: a homeomorphism between the discs
  that is radial near the unit discs.
* `Manifold3.SeifertIsotopy.ArcSystem.exists_align`: the moved system.
-/

open Set Function Topology Metric
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {B : Type*} [TopologicalSpace B] [CompactSpace B] [T2Space B] {G J : ℂ → B}

/-- **Radial correction.** A homeomorphism that carries an open disc of one chart onto that of
another is changed inside it into one that is radial up to a smaller radius, by a map of the
circle that may be turned at will. -/
theorem exists_homeomorph_radial_disc (hG : IsOpenEmbedding G) (hJ : IsOpenEmbedding J)
    {R : ℝ} (hR : 1 < R) (h : B ≃ₜ B) (hh : h '' (G '' ball 0 R) = J '' ball 0 R) :
    ∃ σ₀ : Circle ≃ₜ Circle, ∀ z : Circle, ∃ k : B ≃ₜ B,
      (∀ (t : ℝ) (u : Circle), t ∈ Icc 0 (1 + (R - 1) / 2) →
        k (G ((t : ℂ) * (u : ℂ))) = J ((t : ℂ) * ((z * σ₀ u : Circle) : ℂ))) ∧
      ∀ x ∉ G '' ball 0 R, k x = h x := by
  have hR0 : 0 < R := one_pos.trans hR
  have hclosed : h '' (G '' closedBall 0 R) = J '' closedBall 0 R := by
    have hc : closure (ball (0 : ℂ) R) = closedBall 0 R := closure_ball 0 hR0.ne'
    have hK : IsCompact (closure (ball (0 : ℂ) R)) := hc ▸ isCompact_closedBall _ _
    rw [← hc, ← image_comp,
      image_closure_of_isCompact hK (h.continuous.comp hG.continuous).continuousOn,
      image_closure_of_isCompact hK hJ.continuous.continuousOn, ← hh, image_comp]
  -- the map of the rims
  set ψ : Circle → ℂ := fun u => invFun J (h (G ((R : ℂ) * (u : ℂ)))) with hψdef
  have hψmem : ∀ u : Circle, J (ψ u) = h (G ((R : ℂ) * (u : ℂ))) ∧ ‖ψ u‖ = R := by
    intro u
    have hn : ‖(R : ℂ) * (u : ℂ)‖ = R := Jordan.norm_ofReal_mul_circle hR0.le u
    obtain ⟨w, hw, hwe⟩ : h (G ((R : ℂ) * (u : ℂ))) ∈ J '' closedBall 0 R :=
      hclosed ▸ mem_image_of_mem h (mem_image_of_mem G (mem_closedBall_zero_iff.2 hn.le))
    have hJψ : J (ψ u) = h (G ((R : ℂ) * (u : ℂ))) := invFun_eq ⟨w, hwe⟩
    refine ⟨hJψ, le_antisymm ?_ (not_lt.1 fun hlt => ?_)⟩
    · rw [hJ.injective (hJψ.trans hwe.symm)]
      exact mem_closedBall_zero_iff.1 hw
    · have : J (ψ u) ∈ h '' (G '' ball 0 R) :=
        hh ▸ mem_image_of_mem J (mem_ball_zero_iff.2 hlt)
      rw [hJψ, h.injective.mem_set_image, hG.injective.mem_set_image, mem_ball_zero_iff, hn]
        at this
      exact lt_irrefl _ this
  have hψne : ∀ u, ψ u ≠ 0 := fun u h0 => by
    have := (hψmem u).2
    rw [h0, norm_zero] at this
    exact hR0.ne this
  have hψc : Continuous ψ := hJ.isInducing.continuous_iff.2 <| by
    rw [show J ∘ ψ = fun u : Circle => h (G ((R : ℂ) * (u : ℂ))) from
      funext fun u => (hψmem u).1]
    exact h.continuous.comp (hG.continuous.comp (continuous_const.mul continuous_subtype_val))
  have hgc : Continuous fun q : ℝ × Circle => dir (ψ q.2) :=
    (Jordan.continuousOn_dir.comp_continuous hψc fun u => hψne u).comp continuous_snd
  have hginj : ∀ t : ℝ, Injective fun v : Circle => dir (ψ ((t, v) : ℝ × Circle).2) := by
    intro t u v huv
    have he : ψ u = ψ v := by
      have h1 := Jordan.coe_dir (hψne u)
      have h2 := Jordan.coe_dir (hψne v)
      rw [(hψmem _).2] at h1 h2
      exact (div_left_inj' (Complex.ofReal_ne_zero.2 hR0.ne')).1
        (h1.symm.trans ((congrArg Subtype.val huv).trans h2))
    have := hG.injective (h.injective ((hψmem u).1.symm.trans ((congrArg J he).trans (hψmem v).1)))
    exact Subtype.coe_injective (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hR0.ne') this)
  obtain ⟨σ, H, hσ, hHc, hH1, hH0, hHb⟩ := Circle.exists_bijective_deformation hgc hginj
  have hinv : Involutive σ := by
    rcases hσ with rfl | rfl <;> intro u <;> simp
  have hσc : Continuous σ := by
    rcases hσ with rfl | rfl
    exacts [continuous_id, continuous_inv]
  let σ₀ : Circle ≃ₜ Circle := ⟨hinv.toPerm, hσc, hσc⟩
  refine ⟨σ₀, fun z => ?_⟩
  obtain ⟨α, rfl⟩ : ∃ α, Circle.exp α = z := Circle.exp_surjective z
  -- the angle map of radius `t`
  let lev : ℝ → ℝ := fun t => max 0 (min 1 ((R - t) / ((R - 1) / 2)))
  have hlev : ∀ t, lev t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let F : ℝ → Circle → Circle := fun l u => Circle.exp (l * α) * H ((l, 0), σ u)
  have hFb : ∀ t, Bijective (F (lev t)) := fun t =>
    (Equiv.mulLeft _).bijective.comp ((hHb _ (hlev t) 0).comp hinv.bijective)
  let Θ : ℂ → ℂ := fun v => (‖v‖ : ℂ) * (F (lev ‖v‖) (dir v) : ℂ)
  have hΘn : ∀ v, ‖Θ v‖ = ‖v‖ := fun v => Jordan.norm_ofReal_mul_circle (norm_nonneg v) _
  have hΘpolar : ∀ (t : ℝ) (u : Circle), 0 ≤ t →
      Θ ((t : ℂ) * (u : ℂ)) = (t : ℂ) * (F (lev t) u : ℂ) := by
    intro t u ht
    simp only [Θ, Jordan.norm_ofReal_mul_circle ht]
    rcases ht.eq_or_lt with rfl | h
    · simp
    · rw [Jordan.dir_ofReal_mul h]
  have hpolar : ∀ v : ℂ, v = (‖v‖ : ℂ) * (dir v : ℂ) := by
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · rw [Jordan.coe_dir hv, mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv))]
  have hΘc : Continuous Θ := by
    rw [continuous_iff_continuousAt]
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · rw [ContinuousAt, show Θ 0 = 0 by simp [Θ], tendsto_zero_iff_norm_tendsto_zero]
      simpa only [hΘn, norm_zero] using (continuous_norm.tendsto (0 : ℂ))
    · have hd : ContinuousAt dir v :=
        Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hv)
      have hl : ContinuousAt (fun w : ℂ => lev ‖w‖) v := by fun_prop
      have hF : ContinuousAt (fun w : ℂ => F (lev ‖w‖) (dir w)) v :=
        (Circle.exp.continuous.continuousAt.comp (hl.mul continuousAt_const)).mul
          (hHc.continuousAt.comp ((hl.prodMk continuousAt_const).prodMk
            (hσc.continuousAt.comp hd)))
      exact (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt).mul
        (continuous_subtype_val.continuousAt.comp hF)
  have hΘinj : Injective Θ := by
    intro v w hvw
    have hn : ‖v‖ = ‖w‖ := by rw [← hΘn v, hvw, hΘn]
    rcases eq_or_ne v 0 with rfl | hv
    · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
    · simp only [Θ] at hvw
      rw [← hn] at hvw
      have := (hFb ‖v‖).injective (Subtype.coe_injective
        (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)) hvw))
      rw [hpolar v, hpolar w, ← hn, this]
  have hΘsurj : ∀ w, ∃ v, ‖v‖ = ‖w‖ ∧ Θ v = w := by
    intro w
    obtain ⟨u, hu⟩ := (hFb ‖w‖).surjective (dir w)
    refine ⟨(‖w‖ : ℂ) * (u : ℂ), Jordan.norm_ofReal_mul_circle (norm_nonneg w) u, ?_⟩
    rw [hΘpolar _ _ (norm_nonneg w), hu, ← hpolar]
  have hrim : ∀ v, ‖v‖ = R → J (Θ v) = h (G v) := by
    intro v hv
    have hl : lev R = 0 := by simp [lev]
    have he : Θ v = ψ (dir v) := by
      conv_rhs => rw [hpolar (ψ (dir v)), (hψmem _).2]
      simp only [Θ, hv, hl, F, zero_mul, Circle.exp_zero, one_mul, hH0, hinv (dir v)]
    rw [he, (hψmem _).1, ← hv, ← hpolar]
  classical
  let k : B → B := (G '' ball 0 R).piecewise (fun x => J (Θ (invFun G x))) h
  have hk_in : ∀ v ∈ closedBall (0 : ℂ) R, k (G v) = J (Θ v) := by
    intro v hv
    rcases (mem_closedBall_zero_iff.1 hv).lt_or_eq with hlt | heq
    · rw [show k (G v) = _ from piecewise_eq_of_mem _ _ _
        (mem_image_of_mem G (mem_ball_zero_iff.2 hlt)), leftInverse_invFun hG.injective v]
    · rw [show k (G v) = _ from piecewise_eq_of_notMem _ _ _ (by
        rw [hG.injective.mem_set_image, mem_ball_zero_iff, heq]; exact lt_irrefl R), hrim v heq]
  have hk_out : ∀ x ∉ G '' ball 0 R, k x = h x := fun x hx => piecewise_eq_of_notMem _ _ _ hx
  have hkc : Continuous k := by
    have hi : ContinuousOn (invFun G) (range G) :=
      hG.isInducing.continuousOn_iff.2 (continuousOn_id.congr fun x hx => invFun_eq hx)
    have h1 : ContinuousOn k (G '' closedBall 0 R) :=
      ((hJ.continuous.comp hΘc).comp_continuousOn (hi.mono (image_subset_range _ _))).congr
        fun x ⟨v, hv, hx⟩ => by
          subst hx
          rw [hk_in v hv, comp_apply, comp_apply, leftInverse_invFun hG.injective v]
    have h2 : ContinuousOn k (G '' ball 0 R)ᶜ := h.continuous.continuousOn.congr hk_out
    rw [← continuousOn_univ]
    refine (h1.union_of_isClosed h2 ((isCompact_closedBall _ _).image hG.continuous).isClosed
      (hG.isOpenMap _ isOpen_ball).isClosed_compl).mono fun x _ => ?_
    exact (em (x ∈ G '' ball 0 R)).imp (fun hx => image_mono ball_subset_closedBall hx) id
  have hball : ∀ v ∈ ball (0 : ℂ) R, J (Θ v) ∈ h '' (G '' ball 0 R) := fun v hv =>
    hh ▸ mem_image_of_mem J (mem_ball_zero_iff.2 ((hΘn v).trans_lt (mem_ball_zero_iff.1 hv)))
  have hkinj : Injective k := by
    intro x y hxy
    by_cases hx : x ∈ G '' ball 0 R <;> by_cases hy : y ∈ G '' ball 0 R
    · obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨w, hw, rfl⟩ := hy
      rw [hk_in v (ball_subset_closedBall hv), hk_in w (ball_subset_closedBall hw)] at hxy
      exact congrArg G (hΘinj (hJ.injective hxy))
    · obtain ⟨v, hv, rfl⟩ := hx
      rw [hk_in v (ball_subset_closedBall hv), hk_out y hy] at hxy
      exact absurd (h.injective.mem_set_image.1 (hxy ▸ hball v hv)) hy
    · obtain ⟨w, hw, rfl⟩ := hy
      rw [hk_in w (ball_subset_closedBall hw), hk_out x hx] at hxy
      exact absurd (h.injective.mem_set_image.1 (hxy.symm ▸ hball w hw)) hx
    · rw [hk_out x hx, hk_out y hy] at hxy
      exact h.injective hxy
  have hksurj : Surjective k := by
    intro y
    by_cases hy : y ∈ J '' ball 0 R
    · obtain ⟨w, hw, rfl⟩ := hy
      obtain ⟨v, hv, rfl⟩ := hΘsurj w
      exact ⟨G v, hk_in v (mem_closedBall_zero_iff.2
        (hv.trans_le (mem_ball_zero_iff.1 hw).le))⟩
    · refine ⟨h.symm y, (hk_out _ fun hx => hy ?_).trans (h.apply_symm_apply y)⟩
      exact hh ▸ ⟨_, hx, h.apply_symm_apply y⟩
  refine ⟨hkc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨hkinj, hksurj⟩),
    fun t u ht => ?_, hk_out⟩
  have hl : lev t = 1 := by
    have : 1 ≤ (R - t) / ((R - 1) / 2) := by
      rw [one_le_div (by linarith)]
      linarith [ht.2]
    simp [lev, this]
  show k (G _) = _
  rw [hk_in _ (mem_closedBall_zero_iff.2 ((Jordan.norm_ofReal_mul_circle ht.1 u).trans_le
    (by linarith [ht.2]))), hΘpolar _ _ ht.1, hl]
  simp [F, hH1, σ₀]
  rfl

/-- **A system moved to another disc**, with ends off a given finite set. -/
theorem ArcSystem.exists_align [ConnectedSpace B] (hB : ∀ x : B, Surface.IsPlanarAt x)
    (hG : IsOpenEmbedding G) (hJ : IsOpenEmbedding J) {R : ℝ} (hR : 1 < R) {P C : Finset B}
    (hP : Disjoint (G '' closedBall 0 R) (P : Set B))
    (hC : Disjoint (J '' closedBall 0 1) (C : Set B)) (hcard : P.card = C.card)
    (A : ArcSystem G (P : Set B)) {Q : Set B} (hQ : Q.Finite) :
    ∃ A' : ArcSystem J (C : Set B), Disjoint A'.endSet Q := by
  obtain ⟨r, hr1, hrR, hCr⟩ : ∃ r, 1 < r ∧ r ≤ R ∧ Disjoint (J '' closedBall 0 r) (C : Set B) := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
      (C.finite_toSet.isClosed.isOpen_compl.preimage hJ.continuous)
      fun v hv hvC => disjoint_left.1 hC (mem_image_of_mem J hv) hvC
    rw [cthickening_closedBall hδ.le zero_le_one] at hsub
    refine ⟨min R (δ + 1), lt_min hR (by linarith), min_le_left _ _, disjoint_left.2 ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact hsub (closedBall_subset_closedBall (min_le_right _ _) hv)
  have hr0 : 0 < r := one_pos.trans hr1
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  let s : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => (r : ℂ) * e v
  have hs : IsOpenEmbedding s :=
    ((Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr0.ne')).isOpenEmbedding).comp
      e.toHomeomorph.isOpenEmbedding
  have hsn : ∀ v, ‖s v‖ = r * ‖v‖ := fun v => by
    simp [s, Complex.norm_real, abs_of_pos hr0]
  have hsurj : ∀ w : ℂ, ∃ v, s v = w := fun w =>
    ⟨e.symm ((r : ℂ)⁻¹ * w), by simp [s, hr0.ne']⟩
  have hsball : s '' ball 0 1 = ball 0 r := by
    ext w
    obtain ⟨v, rfl⟩ := hsurj w
    simp [hs.injective.mem_set_image, hsn, mul_lt_iff_lt_one_right hr0]
  have hscl : s '' closedBall 0 1 = closedBall 0 r := by
    ext w
    obtain ⟨v, rfl⟩ := hsurj w
    simp [hs.injective.mem_set_image, hsn, mul_le_iff_le_one_right hr0]
  have hpw : ∀ D : Fin 1 → EuclideanSpace ℝ (Fin 2) → B,
      Pairwise fun i j => Disjoint (D i '' closedBall 0 1) (D j '' closedBall 0 1) :=
    fun D i j hij => absurd (Subsingleton.elim i j) hij
  obtain ⟨h, hh, hPC⟩ := Surface.exists_homeomorph_discs hB (n := 1) (D := fun _ => G ∘ s)
    (D' := fun _ => J ∘ s) (fun _ => hG.comp hs) (fun _ => hJ.comp hs) (hpw _) (hpw _)
    (P := P) (P' := C)
    (fun _ => by
      rw [image_comp, hscl]
      exact hP.mono_left (image_mono (closedBall_subset_closedBall hrR)))
    (fun _ => by rw [image_comp, hscl]; exact hCr) hcard
  have hh0 := hh 0
  simp only [image_comp, hsball] at hh0
  obtain ⟨σ₀, hσ₀⟩ := exists_homeomorph_radial_disc hG hJ hr1 h hh0
  -- a turn that moves the ends off `Q`
  have : Infinite Circle := Infinite.of_injective (fun n : ℕ => Circle.exp (1 / (n + 1)))
    fun m n hmn => by
      have hb : ∀ k : ℕ, (1 / (k + 1) : ℝ) ∈ Ico (0 : ℝ) (2 * Real.pi) := fun k => by
        refine ⟨by positivity, lt_of_le_of_lt (div_le_one_of_le₀ (by simp) (by positivity)) ?_⟩
        linarith [Real.two_le_pi]
      obtain ⟨i, hi⟩ := Circle.exp_eq_exp.1 hmn
      obtain rfl : i = 0 := by
        have h1 : (i : ℝ) < 1 := by nlinarith [(hb m).2, (hb n).1, Real.pi_pos]
        have h2 : (-1 : ℝ) < i := by nlinarith [(hb n).2, (hb m).1, Real.pi_pos]
        have h1' : i < 1 := by exact_mod_cast h1
        have h2' : -1 < i := by exact_mod_cast h2
        omega
      simpa [inv_inj] using hi
  obtain ⟨z, hz⟩ := ((A.finite_endSet.prod hQ).image
    fun p : B × B => dir (invFun J p.2) * (σ₀ (dir (invFun G p.1)))⁻¹).exists_notMem
  obtain ⟨k, hk, hkout⟩ := hσ₀ z
  suffices H : ∀ C' : Set B, C' = k '' (P : Set B) →
      ∃ A' : ArcSystem J C', Disjoint A'.endSet Q by
    refine H _ ?_
    rw [← hPC]
    refine image_congr fun x hx => (hkout x fun hx' => ?_).symm
    exact disjoint_left.1 hP
      (image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR)) hx') hx
  rintro _ rfl
  refine ⟨A.map k (η := (r - 1) / 2) (by linarith) (σ₀.trans (Homeomorph.mulLeft z)) hk,
    disjoint_left.2 ?_⟩
  rintro y hy hyQ
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  obtain ⟨ε, hε, a, b, -, -, hab⟩ := A.radial i
  have key : ∀ (x : B) (u : Circle), x ∈ A.endSet → x = G (u : ℂ) → y = k x → False := by
    intro x u hx hxu hyx
    have hyu : y = J ((z * σ₀ u : Circle) : ℂ) := by
      have := hk 1 u ⟨zero_le_one, by linarith⟩
      simp only [Complex.ofReal_one, one_mul] at this
      rw [hyx, hxu, this]
    refine hz ⟨(x, y), ⟨hx, hyQ⟩, ?_⟩
    have hd : ∀ v : Circle, dir (v : ℂ) = v := fun v => by
      simpa using Jordan.dir_ofReal_mul one_pos v
    simp only [hxu, hyu, leftInverse_invFun hG.injective _, leftInverse_invFun hJ.injective _, hd,
      mul_inv_cancel_right]
  rcases hi with hi | hi
  · refine key _ (a 0) (mem_iUnion.2 ⟨i, Or.inl rfl⟩) ?_ hi
    simpa using (hab 0 0).1 ⟨le_rfl, hε.le⟩
  · refine key _ (b 0) (mem_iUnion.2 ⟨i, Or.inr rfl⟩) ?_ hi
    rw [(hab 1 0).2 ⟨by linarith, le_rfl⟩]
    norm_num

end Manifold3.SeifertIsotopy

end

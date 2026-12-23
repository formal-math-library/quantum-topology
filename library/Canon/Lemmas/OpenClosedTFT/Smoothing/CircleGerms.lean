/-
Diffeomorphisms of closed one-manifolds with prescribed germs along arcs and on circles.
-/
import Canon.Lemmas.OpenClosedTFT.Boundary.ManifoldArcs
import Canon.Lemmas.Manifold.Orientation.Circle
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Analysis.ReparamGluing
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.FiniteGeneration.ArcSystem

/-!
# Diffeomorphisms of circles with prescribed germs along arcs

Let two closed oriented one-manifolds carry disjoint positive smooth arcs with the same index
set and the same successor, and parametrisations of some circles without arcs.  If the numbers of
circles without arcs agree, an orientation-preserving diffeomorphism carries each arc to the
corresponding one near `[-1, 1]`, respecting the parameters, and each parametrised circle to the
corresponding one.  Between two successive arcs the map is a monotone interpolation of the two
prescribed germs.

## Main results

* `OpenClosedTFT.CircleArcs.exists_mem_Ico`, `OpenClosedTFT.CircleArcs.eq_of_mem_Ico`: the
  intervals from the first point of an arc to the first point of the next cover the circles with
  arcs once.
* `OpenClosedTFT.ArcFamily.exists_smooth_lift`: smooth lifts of smooth arcs.
* `OpenClosedTFT.exists_diffeomorph_of_arcs`: the diffeomorphism.
-/

open Function Set Filter Real Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace OpenClosedTFT

open BordismB
open Manifold (lineOrientation)

namespace CircleArcs

variable {P I : Type*} [TopologicalSpace P] [DiscreteTopology P] [Finite I] (A : CircleArcs P I)

omit [TopologicalSpace P] [DiscreteTopology P] [Finite I] in
/-- A gap ends before the arc comes back. -/
theorem IsGap.le_lo_add {A : CircleArcs P I} {i j : I} {z : ℝ} (g : A.IsGap i j z) :
    z ≤ A.lo i + 2 * π :=
  g.le i _ rfl (Circle.exp_add_two_pi _) (A.hi_lt i)

/-- Every point of a circle with arcs lies between the first point of an arc and that of its
successor. -/
theorem exists_mem_Ico {z : I → ℝ} (hz : ∀ i, A.IsGap i (A.boundaryArcs.succ i) (z i))
    {c : P} (w : Circle) {k₀ : I} (h₀ : A.comp k₀ = c) :
    ∃ i, ∃ t ∈ Ico (A.lo i) (z i), A.comp i = c ∧ Circle.exp t = w := by
  by_cases hf : (c, w) ∈ A.free
  · obtain ⟨i, hi⟩ := A.exists_mk_eq_finish ⟨(c, w), hf⟩ h₀
    obtain ⟨h1, t, ht, h2⟩ := ((hz i).mk_eq_iff ⟨(c, w), hf⟩).1 hi
    rcases ht.2.eq_or_lt with rfl | hlt
    · exact ⟨A.boundaryArcs.succ i, A.lo _, ⟨le_rfl, ((A.lo_lt_hi _).trans (hz _).lt)⟩,
        (hz i).comp_eq.trans h1.symm, (hz i).exp_eq.symm.trans h2⟩
    · exact ⟨i, t, ⟨by linarith [ht.1, A.lo_lt_hi i], hlt⟩, h1.symm, h2⟩
  · simp only [free, mem_ofPred, not_forall, not_not] at hf
    obtain ⟨i, t, ht, h⟩ := hf
    exact ⟨i, t, ⟨ht.1.le, ht.2.trans (hz i).lt⟩, (Prod.ext_iff.1 h).1.symm,
      (Prod.ext_iff.1 h).2.symm⟩

/-- A point of a circle lies only once between the first point of an arc and that of its
successor. -/
theorem eq_of_mem_Ico {z : I → ℝ} (hz : ∀ i, A.IsGap i (A.boundaryArcs.succ i) (z i))
    {i j : I} {t s : ℝ} (ht : t ∈ Ico (A.lo i) (z i)) (hs : s ∈ Ico (A.lo j) (z j))
    (hc : A.comp i = A.comp j) (he : Circle.exp t = Circle.exp s) : i = j ∧ t = s := by
  -- a point strictly inside a gap lies in no closed arc
  have key : ∀ (i j : I) (t s : ℝ), t ∈ Ioo (A.hi i) (z i) → s ∈ Icc (A.lo j) (A.hi j) →
      A.comp i = A.comp j → Circle.exp t ≠ Circle.exp s := by
    intro i j t s ht hs hc he
    rcases hs.1.eq_or_lt with rfl | h1
    · exact absurd ((hz i).le j t hc.symm he ht.1) (not_le.2 ht.2)
    rcases hs.2.eq_or_lt with rfl | h2
    · obtain rfl := (hz i).eq_of_finish (Ioo_subset_Icc_self ht) hc.symm he
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
      have := (hz j).le_lo_add
      have h3 : (0 : ℝ) < m := by nlinarith [ht.1, pi_pos]
      have h4 : (1 : ℝ) ≤ m := by
        exact_mod_cast (show (1 : ℤ) ≤ m from by exact_mod_cast h3)
      nlinarith [ht.2, A.lo_lt_hi j, pi_pos]
    exact (hz i).mem_free (Ioo_subset_Icc_self ht) j s ⟨h1, h2⟩ (Prod.ext hc he)
  rcases le_or_gt t (A.hi i) with h | h <;> rcases le_or_gt s (A.hi j) with h' | h'
  · obtain rfl := A.disjoint i j t s ⟨ht.1, h⟩ ⟨hs.1, h'⟩ hc he
    exact ⟨rfl, A.eq_of_exp_eq ⟨ht.1, h⟩ ⟨hs.1, h'⟩ he⟩
  · exact absurd he.symm (key j i s t ⟨h', hs.2⟩ ⟨ht.1, h⟩ hc.symm)
  · exact absurd he (key i j t s ⟨h, ht.2⟩ ⟨hs.1, h'⟩ hc)
  · have hti : t ∈ Icc (A.hi i) (z i) := ⟨h.le, ht.2.le⟩
    have hsj : s ∈ Icc (A.hi j) (z j) := ⟨h'.le, hs.2.le⟩
    have e1 := ((hz i).mk_eq_iff ⟨_, (hz i).mem_free hti⟩).2 ⟨rfl, t, hti, rfl⟩
    have e2 := ((hz j).mk_eq_iff ⟨_, (hz j).mem_free hsj⟩).2 ⟨rfl, s, hsj, rfl⟩
    obtain rfl : i = j := by
      refine A.boundaryArcs.injective_mk_finish (e1.symm.trans (Eq.trans ?_ e2))
      exact congrArg ConnectedComponents.mk (Subtype.ext (Prod.ext hc he))
    refine ⟨rfl, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have := (hz i).le_lo_add
    have hlt := A.lo_lt_hi i
    have h1 : (m : ℝ) < 1 := by nlinarith [hti.1, hti.2, hsj.1, hsj.2, pi_pos]
    have h2 : (-1 : ℝ) < m := by nlinarith [hti.1, hti.2, hsj.1, hsj.2, pi_pos]
    have : m = 0 := le_antisymm (Int.lt_add_one_iff.1 (by exact_mod_cast h1))
      (Int.lt_iff_add_one_le.1 (by exact_mod_cast h2 : (-1 : ℤ) < m))
    simpa [this] using hm

end CircleArcs

/-- The parameter of a circle by the real line. -/
def circleLine (L : ClosedOrientedManifold 1) (c : ConnectedComponents L.carrier) (u : ℝ) :
    L.carrier :=
  L.param c (Circle.exp u)

/-- The parameter by the real line is a local diffeomorphism. -/
theorem isLocalDiffeomorph_circleLine (L : ClosedOrientedManifold 1)
    (c : ConnectedComponents L.carrier) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (circleLine L c) := fun u =>
  IsLocalDiffeomorphAt.comp (hf := Manifold.isLocalDiffeomorph_circleExp u)
    (hg := (L.isParam_param c).isLocalDiffeomorph _)

/-- The parameter by the real line preserves orientation. -/
theorem preservesAt_circleLine (L : ClosedOrientedManifold 1)
    (c : ConnectedComponents L.carrier) (u : ℝ) :
    lineOrientation.PreservesAt L.orientation (circleLine L c) u :=
  Manifold.Orientation.PreservesAt.comp (M' := circle.carrier) (o' := circle.orientation)
    (g := L.param c) ((L.isParam_param c).preserves _) (Surface.preserves_circleExp u)
    ((L.isParam_param c).isLocalDiffeomorph.mdifferentiable (by simp) _)
    (Manifold.mdifferentiableAt_circleExp _)

/-- **Smooth lifts of smooth arcs**, with positive derivative, which extend the chosen lifts. -/
theorem ArcFamily.exists_smooth_lift {L : ClosedOrientedManifold 1} {I : Type*}
    (A : ArcFamily L I) {i : I} (hA : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (A.arc i)) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ (∀ t, 0 < deriv h t) ∧ h (-1) = A.circleArcs.lo i ∧
      h 1 = A.circleArcs.hi i ∧ ∀ t, A.arc i t = circleLine L (A.comp i) (h t) := by
  set γ := A.arc i with hγdef
  have hγ : Continuous γ := hA.contMDiff.continuous
  have hfst : ∀ x, ((circlesHomeomorph L).symm x).1 = ConnectedComponents.mk x := fun x => by
    obtain ⟨p, rfl⟩ := (circlesHomeomorph L).surjective x
    rw [Homeomorph.symm_apply_apply, circlesHomeomorph_apply, ClosedOrientedManifold.mk_param]
  have hcomp : ∀ t, ((circlesHomeomorph L).symm (γ t)).1 = A.comp i := fun t => by
    rw [hfst]
    refine ((isPreconnected_range (ConnectedComponents.continuous_coe.comp hγ)).subsingleton
      ⟨t, rfl⟩ ⟨0, rfl⟩).trans ?_
    show ConnectedComponents.mk (γ 0) = A.comp i
    rw [hγdef, A.arc_eq i (by norm_num), ClosedOrientedManifold.mk_param]
  set z : ℝ → Circle := fun t => ((circlesHomeomorph L).symm (γ t)).2 with hz
  have hzc : Continuous z := by fun_prop
  have hγz : ∀ t, γ t = L.param (A.comp i) (z t) := fun t => by
    conv_lhs => rw [← (circlesHomeomorph L).apply_symm_apply (γ t)]
    rw [circlesHomeomorph_apply, hcomp]
  have hlift : ∀ t ∈ Icc (-1 : ℝ) 1, Circle.exp (A.lift i t) = z t := fun t ht =>
    (L.isParam_param (A.comp i)).injective ((A.arc_eq i ht).symm.trans (hγz t))
  obtain ⟨G, ⟨hG0, hG⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨z, hzc⟩ 0 (A.lift i 0) (hlift 0 (by norm_num))
  have hGz : ∀ t, Circle.exp (G t) = z t := congrFun hG
  have hGe : EqOn G (A.lift i) (Icc (-1) 1) :=
    Circle.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc G.continuous.continuousOn
      (A.continuousOn_lift i) (fun t ht => (hGz t).trans (hlift t ht).symm)
      (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num) hG0
  have hγG : ∀ t, γ t = circleLine L (A.comp i) (G t) := fun t => by
    rw [hγz, circleLine, hGz]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hloc : ∀ t, ContDiffAt ℝ ∞ G t := fun t => by
    have hk := isLocalDiffeomorph_circleLine L (A.comp i) (G t)
    have e : (G : ℝ → ℝ) =ᶠ[𝓝 t] fun s => hk.localInverse (γ s) := by
      filter_upwards [G.continuous.continuousAt.eventually hk.localInverse_eventuallyEq_left]
        with s hs
      rw [hγG]
      exact hs.symm
    refine ContMDiffAt.contDiffAt (ContMDiffAt.congr_of_eventuallyEq ?_ e)
    exact ((hγG t).symm ▸ hk.localInverse_contMDiffAt).comp t hA.contMDiff.contMDiffAt
  have hGd : ContDiff ℝ ∞ G := contDiff_iff_contDiffAt.2 hloc
  have hne : ∀ t, deriv G t ≠ 0 := fun t h0 => by
    have e1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (1 : ℝ) = mfderiv 𝓘(ℝ, ℝ) (𝓡 1) γ t (0 : ℝ) := by
      rw [show γ = circleLine L (A.comp i) ∘ G from funext hγG,
        mfderiv_comp t ((isLocalDiffeomorph_circleLine L _ _).mdifferentiableAt hn)
          ((hloc t).differentiableAt hn).mdifferentiableAt, mfderiv_eq_fderiv]
      refine congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (circleLine L (A.comp i)) (G t)) ?_
      show fderiv ℝ G t 1 = fderiv ℝ G t 0
      rw [fderiv_apply_one_eq_deriv, h0, map_zero]
    exact one_ne_zero (α := ℝ) (((hA t).bijective_mfderiv hn).1 e1)
  have hpos : ∀ t, 0 < deriv G t := by
    have hmono : MonotoneOn G (Icc (-1 : ℝ) 1) :=
      ((A.strictMonoOn_lift i).congr fun t ht => (hGe ht).symm).monotoneOn
    have h0 : 0 < deriv G 0 := by
      refine lt_of_le_of_ne ?_ (hne 0).symm
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1))]
      exact hmono.derivWithin_nonneg
    intro t
    by_contra! h
    obtain ⟨s, -, hs⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ (0 : ℝ))
      (hGd.continuous_deriv (by simp)).continuousOn ⟨h, h0.le⟩
    exact hne s hs
  exact ⟨G, hGd, hpos, hGe (by norm_num), hGe (by norm_num), hγG⟩

/-- The map between two stretches from an arc to the next one: an increasing function which
takes the germs of the two arcs to the germs of the corresponding arcs. -/
theorem exists_stretch_map {h h' g g' : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hhd : ∀ t, 0 < deriv h t)
    (hh' : ContDiff ℝ ∞ h') (hhd' : ∀ t, 0 < deriv h' t) (hg : ContDiff ℝ ∞ g)
    (hgd : ∀ t, 0 < deriv g t) (hg' : ContDiff ℝ ∞ g') (hgd' : ∀ t, 0 < deriv g' t) {T T' : ℝ}
    (hlt : h 1 < g (-1) + T) (hlt' : h' 1 < g' (-1) + T') :
    ∃ κ G : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ t, 0 < deriv κ t) ∧
      (∀ s, s ≤ 1 → G (h s) = h' s) ∧ (∀ t, h 1 < t → G t = κ t) ∧
      (∀ᶠ s in 𝓝 (1 : ℝ), G (h s) = h' s) ∧
      (∀ᶠ s in 𝓝 (-1 : ℝ), G (g s + T) = g' s + T') ∧
      StrictMonoOn G (Icc (h (-1)) (g (-1) + T)) ∧ ContinuousOn G (Icc (h (-1)) (g (-1) + T)) := by
  classical
  set f : ℝ → ℝ := fun t => h' (invFun h t) with hf
  set φ : ℝ → ℝ := fun t => g' (invFun g (t - T)) + T' with hφ
  have inv : ∀ s, invFun h (h s) = s := MonotoneInterpolation.invFun_apply hhd
  have invg : ∀ s, invFun g (g s) = s := MonotoneInterpolation.invFun_apply hgd
  have hfs : ∀ s, ContDiffAt ℝ ∞ f (h s) := fun s =>
    (hh'.contDiffAt).comp (h s) (MonotoneInterpolation.contDiffAt_invFun hh hhd ⟨s, rfl⟩)
  have hfd : ∀ s, 0 < deriv f (h s) := fun s => by
    have h1 := (MonotoneInterpolation.hasDerivAt_of_contDiff hh' (invFun h (h s))).comp (h s)
      (MonotoneInterpolation.hasDerivAt_invFun hh hhd s)
    rw [show f = h' ∘ invFun h from rfl, h1.deriv, inv]
    exact mul_pos (hhd' s) (inv_pos.2 (hhd s))
  have hφs : ∀ s, ContDiffAt ℝ ∞ φ (g s + T) := fun s => by
    refine ContDiffAt.add ((hg'.contDiffAt).comp (g s + T) ?_) contDiffAt_const
    refine ContDiffAt.comp (g s + T) (g := invFun g) ?_ (contDiffAt_id.sub contDiffAt_const)
    show ContDiffAt ℝ ∞ (invFun g) (g s + T - T)
    rw [add_sub_cancel_right]
    exact MonotoneInterpolation.contDiffAt_invFun hg hgd ⟨s, rfl⟩
  have hφd : ∀ s, 0 < deriv φ (g s + T) := fun s => by
    have h0 : HasDerivAt (fun t => t - T) 1 (g s + T) := (hasDerivAt_id _).sub_const T
    have h1 : HasDerivAt (invFun g) (deriv g s)⁻¹ (g s + T - T) := by
      rw [add_sub_cancel_right]
      exact MonotoneInterpolation.hasDerivAt_invFun hg hgd s
    have h2 := ((MonotoneInterpolation.hasDerivAt_of_contDiff hg' _).comp (g s + T)
      (h1.comp (g s + T) h0)).add_const T'
    rw [show φ = fun t => (g' ∘ (invFun g ∘ fun t => t - T)) t + T' from rfl, h2.deriv]
    simp only [comp_apply, add_sub_cancel_right, invg, mul_one]
    exact mul_pos (hgd' s) (inv_pos.2 (hgd s))
  have ev : ∀ᶠ t in 𝓝 (h 1), ContDiffAt ℝ ∞ f t :=
    Filter.eventually_of_mem ((MonotoneInterpolation.isOpen_range_of_deriv_pos hh hhd).mem_nhds
      ⟨1, rfl⟩) fun t ⟨s, hs⟩ => hs ▸ hfs s
  have evφ : ∀ᶠ t in 𝓝 (g (-1) + T), ContDiffAt ℝ ∞ φ t := by
    have hopen : IsOpen ((fun t => t - T) ⁻¹' range g) :=
      (MonotoneInterpolation.isOpen_range_of_deriv_pos hg hgd).preimage (by fun_prop)
    refine Filter.eventually_of_mem (hopen.mem_nhds ⟨-1, by simp⟩) fun t ⟨s, hs⟩ => ?_
    obtain rfl : t = g s + T := by linarith
    exact hφs s
  obtain ⟨κ, hκ, hκd, hκ0, hκ1⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_between hlt ev evφ
    (by simpa [hf, hφ, inv, invg] using hlt') (hfd 1) (hφd (-1))
  set G : ℝ → ℝ := fun t => if t ≤ h 1 then f t else κ t with hG
  have hhm := strictMono_of_deriv_pos hhd
  have hκm := strictMono_of_deriv_pos hκd
  have hle : ∀ s, s ≤ 1 → G (h s) = h' s := fun s hs => by
    rw [hG]
    simp only [if_pos (hhm.monotone hs), hf, inv]
  have hκ1' : κ (h 1) = h' 1 := hκ0.self_of_nhds.trans (by simp [hf, inv])
  refine ⟨κ, G, hκ, hκd, hle, fun t ht => if_neg (not_le.2 ht), ?_, ?_, ?_, ?_⟩
  · filter_upwards [(hh.continuous.tendsto 1).eventually hκ0] with s hs
    rcases le_or_gt s 1 with h1 | h1
    · exact hle s h1
    · rw [hG]
      simp only [if_neg (not_le.2 (hhm h1)), hs, hf, inv]
  · have hc : ContinuousAt (fun s => g s + T) (-1) :=
      (hg.continuous.add continuous_const).continuousAt
    filter_upwards [hc.eventually hκ1, hc.eventually (lt_mem_nhds hlt)] with s hs hs'
    rw [hG]
    simp only [if_neg (not_le.2 hs'), hs, hφ, add_sub_cancel_right, invg]
  · have hmem : ∀ a ∈ Icc (h (-1)) (g (-1) + T), a ≤ h 1 → ∃ s, s ≤ 1 ∧ h s = a :=
      fun a ha ha1 => by
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        hh.continuous.continuousOn ⟨ha.1, ha1⟩
      exact ⟨s, hs.2, rfl⟩
    have hh'm := strictMono_of_deriv_pos hhd'
    intro a ha b hb hab
    rcases le_or_gt b (h 1) with hb1 | hb1
    · obtain ⟨r, hr, rfl⟩ := hmem b hb hb1
      obtain ⟨s, hs, rfl⟩ := hmem a ha (hab.le.trans hb1)
      rw [hle s hs, hle r hr]
      exact hh'm (hhm.lt_iff_lt.1 hab)
    · have eb : G b = κ b := if_neg (not_le.2 hb1)
      rw [eb]
      rcases le_or_gt a (h 1) with ha1 | ha1
      · obtain ⟨s, hs, rfl⟩ := hmem a ha ha1
        rw [hle s hs]
        exact (hh'm.monotone hs).trans_lt (hκ1' ▸ hκm hb1)
      · rw [show G a = κ a from if_neg (not_le.2 ha1)]
        exact hκm hab
  · refine ContinuousOn.if (fun a ha => ?_) ?_ hκ.continuous.continuousOn
    · obtain rfl : a = h 1 := by
        have := ha.2
        rw [show {a : ℝ | a ≤ h 1} = Iic (h 1) from rfl, frontier_Iic] at this
        exact this
      exact (hκ0.self_of_nhds).symm
    · intro a ha
      have ha1 : a ≤ h 1 := by
        have := ha.2
        rwa [show {a : ℝ | a ≤ h 1} = Iic (h 1) from rfl, closure_Iic] at this
      obtain ⟨s, -, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
        hh.continuous.continuousOn ⟨ha.1.1, ha1⟩
      exact (hfs s).continuousAt.continuousWithinAt

/-- An injective local diffeomorphism of the circle runs once round one component. -/
theorem range_eq_preimage_mk {L : ClosedOrientedManifold 1} (p : C(Circle, L.carrier))
    (hp : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ p) :
    range p = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (p 1)} := by
  rw [connectedComponents_preimage_singleton]
  refine Subset.antisymm ((isPreconnected_range p.continuous).subset_connectedComponent ⟨1, rfl⟩)
    ?_
  exact IsClopen.connectedComponent_subset
    ⟨(isCompact_range p.continuous).isClosed, hp.isOpen_range⟩ ⟨1, rfl⟩

/-- Two injections into finite sets of equal size extend to a bijection. -/
theorem exists_equiv_comp_eq {α β κ : Type*} [Finite α] [Finite β] {j : κ → α} {j' : κ → β}
    (hj : Injective j) (hj' : Injective j') (h : Nat.card α = Nat.card β) :
    ∃ e : α ≃ β, ∀ k, e (j k) = j' k := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  obtain ⟨e₀⟩ := Finite.card_eq.1 h
  let f : {x // x ∈ range fun k => e₀ (j k)} ≃ {x // x ∈ range j'} :=
    ((Equiv.ofInjective _ (e₀.injective.comp hj)).symm).trans (Equiv.ofInjective _ hj')
  refine ⟨e₀.trans f.extendSubtype, fun k => ?_⟩
  have e : (Equiv.ofInjective _ (e₀.injective.comp hj)).symm ⟨e₀ (j k), k, rfl⟩ = k :=
    Equiv.ofInjective_symm_apply _ k
  rw [Equiv.trans_apply, Equiv.extendSubtype_apply_of_mem _ _ ⟨k, rfl⟩]
  simp [f, e]

/-- Parametrisations of the circles without arcs of two one-manifolds along a bijection, which
extend given ones and have the same orientation behaviour. -/
theorem exists_circle_params {L L' : ClosedOrientedManifold 1}
    {P : ConnectedComponents L.carrier → Prop} {P' : ConnectedComponents L'.carrier → Prop}
    {κ : Type*} (p : κ → C(Circle, L.carrier)) (p' : κ → C(Circle, L'.carrier))
    (hp : ∀ k, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (p k))
    (hp' : ∀ k, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (p' k))
    (hpi : ∀ k, Injective (p k)) (hpi' : ∀ k, Injective (p' k))
    (hpo : ∀ k, circle.orientation.Reverses L.orientation (p k))
    (hpo' : ∀ k, circle.orientation.Reverses L'.orientation (p' k))
    (hj : ∀ k, P (ConnectedComponents.mk (p k 1)))
    (hj' : ∀ k, P' (ConnectedComponents.mk (p' k 1)))
    (hinj : Injective fun k => ConnectedComponents.mk (p k 1))
    (hinj' : Injective fun k => ConnectedComponents.mk (p' k 1))
    (hcard : Nat.card {c // P c} = Nat.card {c // P' c}) :
    ∃ (e : {c // P c} ≃ {c // P' c}) (φ : {c // P c} → C(Circle, L.carrier))
      (φ' : {c // P c} → C(Circle, L'.carrier)),
      (∀ k, φ ⟨_, hj k⟩ = p k ∧ φ' ⟨_, hj k⟩ = p' k) ∧
      (∀ c, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (φ c) ∧ Injective (φ c) ∧
        range (φ c) = ConnectedComponents.mk ⁻¹' {c.1}) ∧
      (∀ c, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (φ' c) ∧ Injective (φ' c) ∧
        range (φ' c) = ConnectedComponents.mk ⁻¹' {(e c).1}) ∧
      ∀ c, ∃ o₀ : Manifold.Orientation (𝓡 1) Circle,
        o₀.Preserves L.orientation (φ c) ∧ o₀.Preserves L'.orientation (φ' c) := by
  classical
  obtain ⟨e, he⟩ := exists_equiv_comp_eq (j := fun k => (⟨_, hj k⟩ : {c // P c}))
    (j' := fun k => (⟨_, hj' k⟩ : {c // P' c})) (fun a b h => hinj (congrArg Subtype.val h))
    (fun a b h => hinj' (congrArg Subtype.val h)) hcard
  have key : ∀ c : {c // P c}, ∃ (φ : C(Circle, L.carrier)) (φ' : C(Circle, L'.carrier)),
      (∀ k, ConnectedComponents.mk (p k 1) = c.1 → φ = p k ∧ φ' = p' k) ∧
      (IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ φ ∧ Injective φ ∧
        range φ = ConnectedComponents.mk ⁻¹' {c.1}) ∧
      (IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ φ' ∧ Injective φ' ∧
        range φ' = ConnectedComponents.mk ⁻¹' {(e c).1}) ∧
      ∃ o₀ : Manifold.Orientation (𝓡 1) Circle,
        o₀.Preserves L.orientation φ ∧ o₀.Preserves L'.orientation φ' := by
    intro c
    by_cases h : ∃ k, ConnectedComponents.mk (p k 1) = c.1
    · obtain ⟨k, hk⟩ := h
      refine ⟨p k, p' k, fun k' hk' => ?_, ⟨hp k, hpi k, hk ▸ range_eq_preimage_mk (p k) (hp k)⟩,
        ⟨hp' k, hpi' k, ?_⟩, -circle.orientation, fun x => ?_, fun x => ?_⟩
      · obtain rfl := hinj (hk'.trans hk.symm)
        exact ⟨rfl, rfl⟩
      · rw [show c = ⟨_, hj k⟩ from Subtype.ext hk.symm, he k]
        exact range_eq_preimage_mk (p' k) (hp' k)
      · have := Manifold.Orientation.PreservesAt.neg_neg (hpo k x)
        rw [Manifold.Orientation.neg_neg] at this
        exact this
      · have := Manifold.Orientation.PreservesAt.neg_neg (hpo' k x)
        rw [Manifold.Orientation.neg_neg] at this
        exact this
    · exact ⟨L.param c.1, L'.param (e c).1, fun k hk => (h ⟨k, hk⟩).elim,
        ⟨(L.isParam_param _).isLocalDiffeomorph, (L.isParam_param _).injective,
          (L.isParam_param _).range_eq⟩,
        ⟨(L'.isParam_param _).isLocalDiffeomorph, (L'.isParam_param _).injective,
          (L'.isParam_param _).range_eq⟩,
        circle.orientation, (L.isParam_param _).preserves, (L'.isParam_param _).preserves⟩
  choose φ φ' h1 h2 h3 h4 using key
  exact ⟨e, φ, φ', fun k => h1 _ k rfl, h2, h3, h4⟩

/-- **Circles with arcs.**  Given smooth positive arcs and reversing parametrisations of circles
without arcs in two closed oriented one-manifolds, with the same successor and equally many
circles without arcs, an orientation-preserving diffeomorphism carries the arcs to the arcs near
`[-1, 1]` and the parametrised circles to the parametrised circles. -/
theorem exists_diffeomorph_of_arcs {L L' : ClosedOrientedManifold 1} {ι κ : Type*} [Finite ι]
    (A : ArcFamily L ι) (A' : ArcFamily L' ι)
    (hA : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (A.arc i))
    (hA' : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (A'.arc i))
    (hsucc : A.circleArcs.boundaryArcs.succ = A'.circleArcs.boundaryArcs.succ)
    (hcard : Nat.card {c // ∀ i, A.comp i ≠ c} = Nat.card {c // ∀ i, A'.comp i ≠ c})
    (p : κ → C(Circle, L.carrier)) (p' : κ → C(Circle, L'.carrier))
    (hp : ∀ k, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (p k))
    (hp' : ∀ k, IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ (p' k))
    (hpi : ∀ k, Injective (p k)) (hpi' : ∀ k, Injective (p' k))
    (hpo : ∀ k, circle.orientation.Reverses L.orientation (p k))
    (hpo' : ∀ k, circle.orientation.Reverses L'.orientation (p' k))
    (hpd : Pairwise (Disjoint on fun k => range (p k)))
    (hpd' : Pairwise (Disjoint on fun k => range (p' k)))
    (hpA : ∀ k i, A.arc i 0 ∉ range (p k)) (hpA' : ∀ k i, A'.arc i 0 ∉ range (p' k)) :
    ∃ d : L.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ L'.carrier, L.orientation.Preserves L'.orientation d ∧
      (∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ s in 𝓝 t, d (A.arc i s) = A'.arc i s) ∧
      ∀ k w, d (p k w) = p' k w := by
  classical
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  choose h hh hhd hlo hhi harc using fun i => A.exists_smooth_lift (hA i)
  choose h' hh' hhd' hlo' hhi' harc' using fun i => A'.exists_smooth_lift (hA' i)
  set σ := A.circleArcs.boundaryArcs.succ with hσ
  choose z hz using A.circleArcs.exists_gap
  choose z' hz' using A'.circleArcs.exists_gap
  rw [← hsucc] at hz'
  choose m hm using fun i => Circle.exp_eq_exp.1 (hz i).exp_eq
  choose m' hm' using fun i => Circle.exp_eq_exp.1 (hz' i).exp_eq
  have hzT : ∀ i, h (σ i) (-1) + m i * (2 * π) = z i := fun i => by rw [hlo, hm i]
  have hzT' : ∀ i, h' (σ i) (-1) + m' i * (2 * π) = z' i := fun i => by rw [hlo', hm' i]
  choose κ G hκ hκd hGle hGκ hG1 hGm hGmono hGc using fun i =>
    exists_stretch_map (hh i) (hhd i) (hh' i) (hhd' i) (hh (σ i)) (hhd (σ i)) (hh' (σ i))
      (hhd' (σ i)) (T := m i * (2 * π)) (T' := m' i * (2 * π))
      (by rw [hzT, hhi]; exact (hz i).lt) (by rw [hzT', hhi']; exact (hz' i).lt)
  simp only [hzT] at hGmono hGc
  have hGlo : ∀ i, G i (A.circleArcs.lo i) = A'.circleArcs.lo i := fun i => by
    rw [← hlo, hGle i (-1) (by norm_num), hlo']
  have hGz : ∀ i, G i (z i) = z' i := fun i => by
    rw [← hzT, (hGm i).self_of_nhds, hzT']
  have hlt : ∀ i, A.circleArcs.lo i < z i := fun i =>
    (A.circleArcs.lo_lt_hi i).trans (hz i).lt
  have hGbij : ∀ i, BijOn (G i) (Ico (A.circleArcs.lo i) (z i))
      (Ico (A'.circleArcs.lo i) (z' i)) := fun i => by
    simp only [hlo] at hGmono hGc
    refine ⟨fun t ht => ⟨?_, ?_⟩, ((hGmono i).mono Ico_subset_Icc_self).injOn, fun t ht => ?_⟩
    · rw [← hGlo]
      exact (hGmono i).monotoneOn (left_mem_Icc.2 (hlt i).le) (Ico_subset_Icc_self ht) ht.1
    · rw [← hGz]
      exact hGmono i (Ico_subset_Icc_self ht) (right_mem_Icc.2 (hlt i).le) ht.2
    · obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (hlt i).le (hGc i)
        (by rw [hGlo, hGz]; exact Ico_subset_Icc_self ht)
      refine ⟨u, ⟨hu.1, hu.2.lt_of_ne fun e => ?_⟩, rfl⟩
      subst e
      exact ht.2.ne (hGz i)
  -- the circles without arcs
  have hno : ∀ k i, A.comp i ≠ ConnectedComponents.mk (p k 1) := fun k i e => by
    refine hpA k i ?_
    rw [range_eq_preimage_mk (p k) (hp k), mem_preimage, A.arc_eq i (by norm_num),
      ClosedOrientedManifold.mk_param, e]
    rfl
  have hno' : ∀ k i, A'.comp i ≠ ConnectedComponents.mk (p' k 1) := fun k i e => by
    refine hpA' k i ?_
    rw [range_eq_preimage_mk (p' k) (hp' k), mem_preimage, A'.arc_eq i (by norm_num),
      ClosedOrientedManifold.mk_param, e]
    rfl
  obtain ⟨e, φ, φ', hφp, hφ, hφ', hφo⟩ := exists_circle_params p p' hp hp' hpi hpi' hpo hpo'
    hno hno'
    (fun a b hab => by
      by_contra hne
      have ha : p b 1 ∈ range (p a) := by
        rw [range_eq_preimage_mk (p a) (hp a)]
        exact hab.symm
      exact Set.disjoint_left.1 (hpd hne) ha ⟨1, rfl⟩)
    (fun a b hab => by
      by_contra hne
      have ha : p' b 1 ∈ range (p' a) := by
        rw [range_eq_preimage_mk (p' a) (hp' a)]
        exact hab.symm
      exact Set.disjoint_left.1 (hpd' hne) ha ⟨1, rfl⟩) hcard
  -- the two parametrisations by the stretches and the other circles
  let T := (Σ i : ι, Ico (A.circleArcs.lo i) (z i)) ⊕
    ({c : ConnectedComponents L.carrier // ∀ i, A.comp i ≠ c} × Circle)
  let R : T → L.carrier :=
    Sum.elim (fun q => circleLine L (A.comp q.1) q.2) fun q => φ q.1 q.2
  let R' : T → L'.carrier :=
    Sum.elim (fun q => circleLine L' (A'.comp q.1) (G q.1 q.2)) fun q => φ' q.1 q.2
  have hmkφ : ∀ c w, ConnectedComponents.mk (φ c w) = c.1 := fun c w => by
    have := mem_range_self (f := φ c) w
    rw [(hφ c).2.2] at this
    exact this
  have hmkφ' : ∀ c w, ConnectedComponents.mk (φ' c w) = (e c).1 := fun c w => by
    have := mem_range_self (f := φ' c) w
    rw [(hφ' c).2.2] at this
    exact this
  have hinj : Injective R := by
    rintro (⟨i, t⟩ | ⟨c, w⟩) (⟨j, s⟩ | ⟨c', w'⟩) hab
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((circlesHomeomorph L).injective
        (a₁ := (A.comp i, Circle.exp t)) (a₂ := (A.comp j, Circle.exp s)) hab)
      obtain ⟨rfl, h3⟩ := A.circleArcs.eq_of_mem_Ico hz t.2 s.2 h1 h2
      rw [Subtype.ext h3]
    · refine (c'.2 i ?_).elim
      rw [← hmkφ c' w', ← (show circleLine L (A.comp i) t = φ c' w' from hab)]
      exact (ClosedOrientedManifold.mk_param _ _ _).symm
    · refine (c.2 j ?_).elim
      rw [← hmkφ c w, show φ c w = circleLine L (A.comp j) s from hab]
      exact (ClosedOrientedManifold.mk_param _ _ _).symm
    · have hab' : φ c w = φ c' w' := hab
      obtain rfl : c = c' := Subtype.ext (by rw [← hmkφ c w, hab', hmkφ])
      rw [(hφ c).2.1 hab']
  have hinj' : Injective R' := by
    rintro (⟨i, t⟩ | ⟨c, w⟩) (⟨j, s⟩ | ⟨c', w'⟩) hab
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((circlesHomeomorph L').injective
        (a₁ := (A'.comp i, Circle.exp (G i t))) (a₂ := (A'.comp j, Circle.exp (G j s))) hab)
      obtain ⟨rfl, h3⟩ := A'.circleArcs.eq_of_mem_Ico (z := z')
        (fun i => by rw [← hsucc]; exact hz' i) ((hGbij i).mapsTo t.2) ((hGbij j).mapsTo s.2) h1 h2
      rw [Subtype.ext ((hGbij i).injOn t.2 s.2 h3)]
    · refine ((e c').2 i ?_).elim
      rw [← hmkφ' c' w', ← (show circleLine L' (A'.comp i) (G i t) = φ' c' w' from hab)]
      exact (ClosedOrientedManifold.mk_param _ _ _).symm
    · refine ((e c).2 j ?_).elim
      rw [← hmkφ' c w, show φ' c w = circleLine L' (A'.comp j) (G j s) from hab]
      exact (ClosedOrientedManifold.mk_param _ _ _).symm
    · have hab' : φ' c w = φ' c' w' := hab
      obtain rfl : c = c' := e.injective (Subtype.ext (by rw [← hmkφ' c w, hab', hmkφ']))
      rw [(hφ' c).2.1 hab']
  have hsurj : Surjective R := fun x => by
    obtain ⟨⟨c, w⟩, rfl⟩ := (circlesHomeomorph L).surjective x
    by_cases hc : ∀ i, A.comp i ≠ c
    · obtain ⟨u, hu⟩ : L.param c w ∈ range (φ ⟨c, hc⟩) := by
        rw [(hφ _).2.2]
        exact ClosedOrientedManifold.mk_param _ _ _
      exact ⟨Sum.inr (⟨c, hc⟩, u), hu⟩
    · push Not at hc
      obtain ⟨k₀, hk⟩ := hc
      obtain ⟨i, t, ht, hi, he⟩ := A.circleArcs.exists_mem_Ico hz w hk
      exact ⟨Sum.inl ⟨i, t, ht⟩, by
        rw [circlesHomeomorph_apply, ← hi, ← he]
        rfl⟩
  have hsurj' : Surjective R' := fun x => by
    obtain ⟨⟨c, w⟩, rfl⟩ := (circlesHomeomorph L').surjective x
    by_cases hc : ∀ i, A'.comp i ≠ c
    · obtain ⟨d, hd⟩ := e.surjective ⟨c, hc⟩
      obtain ⟨u, hu⟩ : L'.param c w ∈ range (φ' d) := by
        rw [(hφ' _).2.2, hd]
        exact ClosedOrientedManifold.mk_param _ _ _
      exact ⟨Sum.inr (d, u), hu⟩
    · push Not at hc
      obtain ⟨k₀, hk⟩ := hc
      obtain ⟨i, t, ht, hi, he⟩ := A'.circleArcs.exists_mem_Ico (z := z')
        (fun i => by rw [← hsucc]; exact hz' i) w hk
      obtain ⟨u, hu, rfl⟩ := (hGbij i).surjOn ht
      exact ⟨Sum.inl ⟨i, u, hu⟩, by
        rw [circlesHomeomorph_apply, ← hi, ← he]
        rfl⟩
  let D : L.carrier → L'.carrier :=
    R' ∘ (Equiv.ofBijective R ⟨hinj, hsurj⟩).symm
  have hDR : ∀ q, D (R q) = R' q := fun q =>
    congrArg R' ((Equiv.ofBijective R ⟨hinj, hsurj⟩).symm_apply_apply q)
  have hbij : Bijective D := Bijective.comp (⟨hinj', hsurj'⟩ : Bijective R') (Equiv.bijective _)
  have hshift : ∀ (M : ClosedOrientedManifold 1) (c : ConnectedComponents M.carrier) (u : ℝ)
      (k : ℤ), circleLine M c (u + k * (2 * π)) = circleLine M c u := fun M c u k => by
    rw [circleLine, circleLine, Circle.exp_eq_exp.2 ⟨k, rfl⟩]
  -- the germs along the closed arcs
  have hDarc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ᶠ s in 𝓝 t, D (A.arc i s) = A'.arc i s := by
    intro i t ht
    have hup : ∀ᶠ s in 𝓝 t, h i s < z i :=
      (hh i).continuous.continuousAt.eventually_lt_const
        (((strictMono_of_deriv_pos (hhd i)).monotone ht.2).trans_lt (by rw [hhi]; exact (hz i).lt))
    have hmid : ∀ᶠ s in 𝓝 t, -1 ≤ s → D (A.arc i s) = A'.arc i s := by
      have h1 : ∀ᶠ s in 𝓝 t, G i (h i s) = h' i s := by
        rcases ht.2.eq_or_lt with rfl | h1
        · exact hG1 i
        · filter_upwards [gt_mem_nhds h1] with s hs using hGle i s hs.le
      filter_upwards [hup, h1] with s hs hs' hge
      have hmem : h i s ∈ Ico (A.circleArcs.lo i) (z i) :=
        ⟨hlo i ▸ (strictMono_of_deriv_pos (hhd i)).monotone hge, hs⟩
      rw [harc, harc', ← hs']
      exact hDR (Sum.inl ⟨i, h i s, hmem⟩)
    rcases ht.1.eq_or_lt with rfl | hlt'
    · obtain ⟨j, rfl⟩ := σ.surjective i
      have hin : ∀ᶠ s in 𝓝 (-1 : ℝ),
          A.circleArcs.hi j < h (σ j) s + m j * (2 * π) :=
        ((hh (σ j)).continuous.add continuous_const).continuousAt.eventually_const_lt
          (show A.circleArcs.hi j < h (σ j) (-1) + m j * (2 * π) by
            rw [hzT]; exact (hz j).lt)
      filter_upwards [hmid, hin, hGm j] with s hs hsin hsG
      rcases le_or_gt (-1) s with h1 | h1
      · exact hs h1
      · have hmem : h (σ j) s + m j * (2 * π) ∈ Ico (A.circleArcs.lo j) (z j) := by
          refine ⟨by linarith [A.circleArcs.lo_lt_hi j], ?_⟩
          rw [← hzT]
          linarith [(strictMono_of_deriv_pos (hhd (σ j))) h1]
        rw [harc, harc', ← hshift L _ _ (m j), ← hshift L' _ _ (m' j), ← hsG,
          show A.comp (σ j) = A.comp j from (hz j).comp_eq,
          show A'.comp (σ j) = A'.comp j from (hz' j).comp_eq]
        exact hDR (Sum.inl ⟨j, _, hmem⟩)
    · filter_upwards [hmid, lt_mem_nhds hlt'] with s hs hs' using hs hs'.le
  have hline : ∀ (ψ : ℝ → ℝ) (c : ConnectedComponents L'.carrier), ContDiff ℝ ∞ ψ →
      (∀ t, 0 < deriv ψ t) → IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ (circleLine L' c ∘ ψ) ∧
        ∀ t, lineOrientation.PreservesAt L'.orientation (circleLine L' c ∘ ψ) t := by
    intro ψ c hψ hψd
    refine ⟨fun t => (Manifold.isLocalDiffeomorph_of_deriv_ne_zero hψ
      (fun t => (hψd t).ne') t).comp (K := 𝓡 1) (P := L'.carrier)
      (isLocalDiffeomorph_circleLine L' c _), fun t => ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (preservesAt_circleLine L' c _)
      (Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl (hψd t))
      ((isLocalDiffeomorph_circleLine L' c _).mdifferentiableAt hn)
      ((hψ.differentiable hn).differentiableAt.mdifferentiableAt)
  -- near every point a parametrisation goes to a parametrisation
  have hlocal : ∀ x, IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ D x ∧
      L.orientation.PreservesAt L'.orientation D x := by
    intro x
    obtain ⟨q, rfl⟩ := hsurj x
    rcases q with ⟨i, t, ht⟩ | ⟨c, w⟩
    · show IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ D (circleLine L (A.comp i) t) ∧
        L.orientation.PreservesAt L'.orientation D (circleLine L (A.comp i) t)
      rcases le_or_gt t (A.circleArcs.hi i) with h1 | h1
      · obtain ⟨s, hs, rfl⟩ : ∃ s ∈ Icc (-1 : ℝ) 1, h i s = t :=
          intermediate_value_Icc (by norm_num) (hh i).continuous.continuousOn
            ⟨hlo i ▸ ht.1, hhi i ▸ h1⟩
        have hev : (D ∘ A.arc i) =ᶠ[𝓝 s] A'.arc i := hDarc i s hs
        rw [← harc]
        have hld := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hA i s) (hA' i s) hev
        have hpres : ∀ (M : ClosedOrientedManifold 1) (B : ArcFamily M ι)
            (g : ι → ℝ → ℝ), ContDiff ℝ ∞ (g i) → 0 < deriv (g i) s →
            (∀ u, B.arc i u = circleLine M (B.comp i) (g i u)) →
            lineOrientation.PreservesAt M.orientation (B.arc i) s := fun M B g hg hgd hB => by
          rw [show B.arc i = circleLine M (B.comp i) ∘ g i from funext hB]
          exact Manifold.Orientation.PreservesAt.comp (preservesAt_circleLine M _ _)
            (Manifold.Orientation.preservesAt_real_of_deriv_pos rfl rfl hgd)
            ((isLocalDiffeomorph_circleLine M _ _).mdifferentiableAt hn)
            ((hg.differentiable hn).differentiableAt.mdifferentiableAt)
        exact ⟨hld, Manifold.Orientation.PreservesAt.of_comp_right
          (hpres L A h (hh i) (hhd i s) (harc i))
          ((hpres L' A' h' (hh' i) (hhd' i s) (harc' i)).congr_of_eventuallyEq hev.symm)
          (hld.mdifferentiableAt hn) ((hA i s).mdifferentiableAt hn)⟩
      · have hev : (D ∘ circleLine L (A.comp i)) =ᶠ[𝓝 t] (circleLine L' (A'.comp i) ∘ κ i) := by
          filter_upwards [Ioo_mem_nhds h1 ht.2] with s hs
          rw [comp_apply, comp_apply, ← hGκ i s (hhi i ▸ hs.1)]
          exact hDR (Sum.inl ⟨i, s, by linarith [hs.1, A.circleArcs.lo_lt_hi i], hs.2⟩)
        obtain ⟨hl, ho⟩ := hline (κ i) (A'.comp i) (hκ i) (hκd i)
        have hld := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq
          (isLocalDiffeomorph_circleLine L (A.comp i) t) (hl t) hev
        exact ⟨hld, Manifold.Orientation.PreservesAt.of_comp_right
          (preservesAt_circleLine L _ t) ((ho t).congr_of_eventuallyEq hev.symm)
          (hld.mdifferentiableAt hn)
          ((isLocalDiffeomorph_circleLine L _ t).mdifferentiableAt hn)⟩
    · show IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ D (φ c w) ∧
        L.orientation.PreservesAt L'.orientation D (φ c w)
      have hev : (D ∘ φ c) =ᶠ[𝓝 w] φ' c :=
        Eventually.of_forall fun u => hDR (Sum.inr (c, u))
      obtain ⟨o₀, h1, h2⟩ := hφo c
      have hld := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq ((hφ c).1 w) ((hφ' c).1 w) hev
      exact ⟨hld, Manifold.Orientation.PreservesAt.of_comp_right (h1 w)
        ((h2 w).congr_of_eventuallyEq hev.symm) (hld.mdifferentiableAt hn)
        (((hφ c).1 w).mdifferentiableAt hn)⟩
  refine ⟨IsLocalDiffeomorph.diffeomorphOfBijective (fun x => (hlocal x).1) hbij,
    fun x => (hlocal x).2, hDarc, fun k w => ?_⟩
  obtain ⟨e1, e2⟩ := hφp k
  show D (p k w) = p' k w
  rw [← e1, ← e2]
  exact hDR (Sum.inr (_, w))

end OpenClosedTFT

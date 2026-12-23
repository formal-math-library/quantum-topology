/-
The disc theorem with pushes, for germs of discs at finitely many points.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.SignDet
import Canon.Lemmas.Manifold.Push
import Canon.Lemmas.Manifold.SupportedHomogeneity
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph

/-!
# Discs are carried to one another by pushes

In an oriented manifold without boundary two germs of discs with the same orientation, with
centres in a connected open set, correspond under a push supported in that set.  In dimension at
least two this holds for finitely many germs at once with distinct centres, also when the push is
to avoid a finite set.

The centres are moved by pushes in charts.  Two germs at one point are then compared in a ball
chart of the second: by the disc theorem in the vector space the chart is pushed onto each of
them at every small scale.

## Main results

* `Manifold.exists_isPush_apply_eq`: two points of a connected open set are joined by a push.
* `Manifold.exists_isPush_comp_eventuallyEq`: the disc theorem for germs.
* `Manifold.exists_isPush_forall_comp_eventuallyEq`: finitely many germs at once.
-/

open Set Function Filter Metric Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : Orientation 𝓘(ℝ, E) M} {W : Set M}

omit [FiniteDimensional ℝ E] in
/-- The contraction of the space onto a ball about the origin has positive Jacobian there. -/
theorem det_fderiv_univBall_pos {r : ℝ} (hr : 0 < r) :
    0 < (fderiv ℝ (OpenPartialHomeomorph.univBall (0 : E) r) 0).det := by
  have hfun : ⇑(OpenPartialHomeomorph.univBall (0 : E) r) =
      fun x => r • ((√(1 + ‖x‖ ^ 2))⁻¹ • x) := by
    ext x
    rw [OpenPartialHomeomorph.univBall, dif_pos hr]
    show OpenPartialHomeomorph.unitBallBall (0 : E) r hr (OpenPartialHomeomorph.univUnitBall x) = _
    simp [OpenPartialHomeomorph.univUnitBall_apply]
  have hc : DifferentiableAt ℝ (fun x : E => (√(1 + ‖x‖ ^ 2))⁻¹) 0 :=
    (((contDiff_const.add (contDiff_norm_sq ℝ (n := 1))).differentiable (by simp) 0).sqrt
      (by simp)).inv (by simp)
  have hd : HasFDerivAt (fun x : E => r • ((√(1 + ‖x‖ ^ 2))⁻¹ • x))
      (r • ContinuousLinearMap.id ℝ E) 0 := by
    simpa [Pi.smul_def] using (hc.hasFDerivAt.fun_smul (hasFDerivAt_id (0 : E))).const_smul r
  rw [hfun, hd.fderiv]
  simp only [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul,
    LinearMap.det_smul, ContinuousLinearMap.coe_id, LinearMap.det_id, mul_one]
  positivity

/-- **Two points of a connected open set are joined by a push** supported in it. -/
theorem exists_isPush_apply_eq (o : Orientation 𝓘(ℝ, E) M) (hWo : IsOpen W)
    (hW : IsPreconnected W) {a b : M} (ha : a ∈ W) (hb : b ∈ W) :
    ∃ Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsPush o W Φ ∧ Φ a = b := by
  refine hW.induction₂' (fun x y => ∃ Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsPush o W Φ ∧ Φ x = y)
    (fun x hx => ?_) ?_ ha hb
  · obtain ⟨q, hq, hqi, rfl⟩ := exists_ballChart (E := E) x
    obtain ⟨oE, hor⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp) hq o
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 (hWo.preimage hq.contMDiff.continuous) 0 hx
    have hopen : IsOpen (q '' ball 0 r) := hq.isLocalHomeomorph.isOpenMap _ isOpen_ball
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (hopen.mem_nhds (mem_image_of_mem q (mem_ball_self hr)))] with y hy
    obtain ⟨z, hz, rfl⟩ := hy
    obtain ⟨Θ, hΘ, hz1⟩ := exists_isSupportedFamily_apply_eq isOpen_ball
      (convex_ball (0 : E) r).isPreconnected (mem_ball_self hr) hz
    obtain ⟨Φ, hΦ, hΦe⟩ := hΘ.exists_isPush oE isOpen_ball hq.contMDiff.contMDiffOn
      (fun y _ => hor y) hqi.injOn
    have hΦW := hΦ.mono (image_subset_iff.2 hrW)
    have h0 : Φ (q 0) = q z := by rw [hΦe 0 (mem_ball_self hr), hz1]
    exact ⟨⟨Φ, hΦW, h0⟩, Φ.symm, hΦW.symm,
      (congrArg Φ.symm h0.symm).trans (Φ.symm_apply_apply _)⟩
  · rintro x y z - - - ⟨Φ, hΦ, hxy⟩ ⟨Ψ, hΨ, hyz⟩
    exact ⟨Φ.trans Ψ, hΦ.trans hΨ, by simp [hxy, hyz]⟩

/-- A germ of a disc centred in a ball is, at every small scale, the image of the ball under a
push inside it. -/
theorem eventually_exists_isPush_comp_smul {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))}
    {q f : E → M} (hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q) (hqi : Injective q)
    (hqo : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves o q)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f)
    (hfo : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o f 0) (hf0 : f 0 ∈ range q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsPush o (range q) Φ ∧
      ∀ v ∈ closedBall (0 : E) 1, Φ (q v) = f (ε • v) := by
  have hqr : IsOpen (range q) := hq.isLocalHomeomorph.isOpenMap.isOpen_range
  obtain ⟨u, hu, hui⟩ := (hfo.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall hf)).exists_injOn
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hu ((hf.continuous.continuousAt).preimage_mem_nhds (hqr.mem_nhds hf0)))
      (hfo.eventually ((hf 0).of_le (by simp))))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hδ))] with ε (hε : 0 < ε) (hεδ : ε < δ / 2)
  let S : E →L[ℝ] E := ε • ContinuousLinearMap.id ℝ E
  have hS : ∀ z, S z = ε • z := fun z => rfl
  have hSdet : 0 < LinearMap.det (S : E →ₗ[ℝ] E) := by simp [S]; positivity
  set W₂ : Set E := ball 0 2
  have hmem : ∀ z ∈ W₂, S z ∈ ball (0 : E) δ := fun z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [hS, norm_smul, Real.norm_of_nonneg hε.le]
    nlinarith [norm_nonneg z]
  set ψ : E → E := fun z => invFun q (f (S z)) with hψdef
  have hqψ : ∀ z ∈ W₂, q (ψ z) = f (S z) := fun z hz => invFun_eq (hball (hmem z hz)).1.2
  have hψs : ∀ z ∈ W₂, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ z := by
    intro z hz
    have hl := hq (ψ z)
    have hinv : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (invFun q) (f (S z)) := by
      rw [← hqψ z hz]
      refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
      exact hqi ((invFun_eq ⟨_, hl.localInverse_right_inv hy⟩).trans
        (hl.localInverse_right_inv hy).symm)
    exact hinv.comp z ((hf.comp S.contDiff.contMDiff).contMDiffAt)
  have hψi : InjOn ψ W₂ := by
    intro z hz w hw h
    have h' := congrArg q h
    rw [hqψ z hz, hqψ w hw] at h'
    exact smul_right_injective E hε.ne' (hui (hball (hmem z hz)).1.1 (hball (hmem w hw)).1.1 h')
  have hψdet : ∀ z ∈ W₂, 0 < (fderiv ℝ ψ z).det := by
    intro z hz
    have hψd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ z := (hψs z hz).mdifferentiableAt (by simp)
    have hSd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) S z :=
      (S.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) f (S z) := hf.mdifferentiableAt (by simp)
    have h1 : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o (f ∘ S) z :=
      (hball (hmem z hz)).2.comp (Orientation.preservesAt_ofModel_of_det_pos oE
        (by rw [ContinuousLinearMap.fderiv]; exact hSdet)) hfd hSd
    have h2 : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o (q ∘ ψ) z := by
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using (hqψ w hw).symm
    have h3 := (hqo (ψ z)).of_comp_left h2 ((hq.contMDiff _).mdifferentiableAt (by simp)) hψd
    have h4 := (carriesOrientation_iff_sign_det oE oE oE
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ z)).1 h3
    simp only [if_true, one_mul, mfderiv_eq_fderiv] at h4
    exact sign_eq_one_iff.1 h4.symm
  obtain ⟨Θ, hΘ, hΘ1⟩ := exists_supportedFamily_eqOn_ball (isOpen_ball : IsOpen W₂)
    (closedBall_subset_ball one_lt_two)
    (fun z hz => (contMDiffAt_iff_contDiffAt.1 (hψs z hz)).contDiffWithinAt) hψi
    (fun z hz => (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _
      (hψdet z hz).ne').bijective) (hψdet 0 (mem_ball_self two_pos))
  obtain ⟨Φ, hΦ, hΦe⟩ := hΘ.exists_isPush oE isOpen_univ hq.contMDiff.contMDiffOn
    (fun z _ => hqo z) hqi.injOn
  rw [image_univ] at hΦ
  exact ⟨Φ, hΦ, fun v hv => by
    rw [hΦe v (mem_univ v), hΘ1.self_of_nhdsSet v hv,
      hqψ v (closedBall_subset_ball one_lt_two hv), hS]⟩

/-- **The disc theorem for germs.**  Two germs of discs with the same orientation and centres in
a connected open set correspond under a push supported in that set. -/
theorem exists_isPush_comp_eventuallyEq (hWo : IsOpen W) (hW : IsPreconnected W)
    {oE : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {f g : E → M}
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g)
    (hfo : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o f 0)
    (hgo : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o g 0) (hfW : f 0 ∈ W) (hgW : g 0 ∈ W) :
    ∃ Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsPush o W Φ ∧ ∀ᶠ v in 𝓝 0, Φ (f v) = g v := by
  obtain ⟨Φ₀, hΦ₀, h0⟩ := exists_isPush_apply_eq o hWo hW hfW hgW
  have hgl := hgo.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall hg)
  obtain ⟨u, hu, hui⟩ := hgl.exists_injOn
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    (inter_mem (inter_mem hu (hg.continuous.continuousAt.preimage_mem_nhds (hWo.mem_nhds hgW)))
      (hgo.eventually ((hg 0).of_le (by simp))))
  set φ := OpenPartialHomeomorph.univBall (0 : E) r with hφdef
  have hφ0 : φ 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 r
  have hφb : ∀ z, φ z ∈ ball (0 : E) r := fun z => by
    have := φ.map_source (x := z) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at this
  set q : E → M := g ∘ φ with hqdef
  have hφl : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ := fun z =>
    (partialDiffeomorphUnivBall (0 : E) hr).isLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      (by simp [partialDiffeomorphUnivBall])
  have hq : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ q := fun z =>
    IsLocalDiffeomorphAt.comp 𝓘(ℝ, E) M (hφl z) ((hball (hφb z)).2.isLocalDiffeomorphAt
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall hg))
  have hqi : Injective q := fun z w h =>
    φ.injOn (by simp [φ]) (by simp [φ]) (hui (hball (hφb z)).1.1 (hball (hφb w)).1.1 h)
  have hqo : (Orientation.ofModel 𝓘(ℝ, E) oE).Preserves o q := by
    have h : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o q 0 :=
      Orientation.PreservesAt.comp (by rw [hφ0]; exact hgo)
        (Orientation.preservesAt_ofModel_of_det_pos oE (det_fderiv_univBall_pos hr))
        (hg.mdifferentiableAt (by simp)) (hφl.contMDiff.mdifferentiableAt (by simp))
    exact fun z => Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ ((hq.contMDiff.of_le (by simp)).contMDiffOn)
      (fun y _ => ((hq y).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (mem_univ 0) h (mem_univ z)
  have hqW : range q ⊆ W := range_subset_iff.2 fun z => (hball (hφb z)).1.2
  have hq0 : g 0 ∈ range q := ⟨0, by rw [hqdef, comp_apply, hφ0]⟩
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Φ₀ ∘ f) := Φ₀.contMDiff.comp hf
  have hfo' : (Orientation.ofModel 𝓘(ℝ, E) oE).PreservesAt o (Φ₀ ∘ f) 0 :=
    (hΦ₀.preserves (f 0)).comp hfo (Φ₀.contMDiff.mdifferentiableAt (by simp))
      (hf.mdifferentiableAt (by simp))
  obtain ⟨ε, ⟨Φ₁, hΦ₁, h1⟩, ⟨Φ₂, hΦ₂, h2⟩, hε : 0 < ε⟩ :=
    ((eventually_exists_isPush_comp_smul hq hqi hqo hf' hfo' (by simpa [h0] using hq0)).and
      ((eventually_exists_isPush_comp_smul hq hqi hqo hg hgo hq0).and
        self_mem_nhdsWithin)).exists
  refine ⟨(Φ₀.trans Φ₁.symm).trans Φ₂,
    (hΦ₀.trans (hΦ₁.symm.mono hqW)).trans (hΦ₂.mono hqW), ?_⟩
  filter_upwards [closedBall_mem_nhds (0 : E) hε] with v hv
  rw [mem_closedBall_zero_iff] at hv
  have hv' : ε⁻¹ • v ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
      inv_mul_le_iff₀ hε, mul_one]
    exact hv
  have e1 : Φ₁.symm (Φ₀ (f v)) = q (ε⁻¹ • v) := by
    have e := h1 _ hv'
    rw [smul_inv_smul₀ hε.ne', comp_apply] at e
    rw [← e, Φ₁.symm_apply_apply]
  simp only [Diffeomorph.coe_trans, comp_apply]
  rw [e1, h2 _ hv', smul_inv_smul₀ hε.ne']

/-- **Finitely many germs at once.**  In dimension at least two, finitely many germs of discs
correspond to as many others with the same orientations, the centres being distinct, under a
push supported in a connected open set that contains the centres, less a finite set without
them. -/
theorem exists_isPush_forall_comp_eventuallyEq (hE : 1 < finrank ℝ E) (hWo : IsOpen W)
    (hW : IsPreconnected W) {P : Set M} (hP : P.Finite) {ι : Type*} [Finite ι]
    {oE : ι → _root_.Orientation ℝ E (Fin (finrank ℝ E))} {f g : ι → E → M}
    (hf : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (f i)) (hg : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (g i))
    (hfo : ∀ i, (Orientation.ofModel 𝓘(ℝ, E) (oE i)).PreservesAt o (f i) 0)
    (hgo : ∀ i, (Orientation.ofModel 𝓘(ℝ, E) (oE i)).PreservesAt o (g i) 0)
    (hfi : Injective fun i => f i 0) (hgi : Injective fun i => g i 0)
    (hfW : ∀ i, f i 0 ∈ W \ P) (hgW : ∀ i, g i 0 ∈ W \ P) :
    ∃ Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsPush o (W \ P) Φ ∧
      ∀ i, ∀ᶠ v in 𝓝 0, Φ (f i v) = g i v := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, ∃ Φ : M ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M, IsPush o (W \ P) Φ ∧
      ∀ i ∈ s, ∀ᶠ v in 𝓝 0, Φ (f i v) = g i v by
    obtain ⟨Φ, h, h'⟩ := key Finset.univ
    exact ⟨Φ, h, fun i => h' i (Finset.mem_univ i)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Diffeomorph.refl _ M ∞, IsPush.refl _, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨Φ, hΦ, hΦe⟩ := ih
    set F : Set M := P ∪ (fun i => g i 0) '' (s : Set ι)
    have hF : F.Finite := hP.union (s.finite_toSet.image _)
    have hjW : Φ (f j 0) ∈ W \ F := by
      obtain ⟨hW', hP'⟩ := (hΦ.mem_iff _).2 (hfW j)
      refine ⟨hW', ?_⟩
      rintro (h | ⟨i, hi, h⟩)
      · exact hP' h
      · exact hj (hfi (Φ.injective (h.symm.trans (hΦe i hi).self_of_nhds.symm)) ▸ hi)
    have hgjW : g j 0 ∈ W \ F := by
      refine ⟨(hgW j).1, ?_⟩
      rintro (h | ⟨i, hi, h⟩)
      · exact (hgW j).2 h
      · exact hj (hgi h ▸ hi)
    obtain ⟨Ψ, hΨ, hΨe⟩ := exists_isPush_comp_eventuallyEq (hWo.sdiff hF.isClosed)
      (isPreconnected_diff_finite (I := 𝓘(ℝ, E)) (one_lt_rank_of_one_lt_finrank hE) hWo hW
        (fun _ _ => BoundarylessManifold.isInteriorPoint) hF)
      (f := Φ ∘ f j) (Φ.contMDiff.comp (hf j)) (hg j)
      ((hΦ.preserves (f j 0)).comp (hfo j) (Φ.contMDiff.mdifferentiableAt (by simp))
        ((hf j).mdifferentiableAt (by simp))) (hgo j) hjW hgjW
    refine ⟨Φ.trans Ψ, hΦ.trans (hΨ.mono (sdiff_subset_sdiff_right subset_union_left)),
      fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hΨe
    · obtain ⟨ψ, -, -, -, -, h1, C, hC, hCW, hid⟩ := hΨ
      have hgi0 : g i 0 ∉ C := fun h => (hCW h).2 (Or.inr ⟨i, hi, rfl⟩)
      filter_upwards [hΦe i hi, (hg i).continuous.continuousAt.preimage_mem_nhds
        (hC.isClosed.isOpen_compl.mem_nhds hgi0)] with v hv hvC
      rw [Diffeomorph.coe_trans, comp_apply, hv, ← h1, hid 1 _ hvC]

end Manifold

end

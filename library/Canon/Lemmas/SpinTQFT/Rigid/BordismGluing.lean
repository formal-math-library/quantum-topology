/-
Spin structures in rigid form on gluings of bordisms.
-/
import Canon.Bordism.SpinBordism
import Canon.Lemmas.SpinTQFT.Rigid.Gluing
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.Bordism.GluingMaps
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Manifold.Orientation.Pullback

/-!
# Gluing spin structures of bordisms

A gluing of bordisms is a seam cover by its two pieces, and the adapted frames of the middle
manifold at the two ends have one image.  So structures with one restriction to the middle glue,
uniquely up to a change of marks fixed on the frames of the ends.

## Main results

* `BordismB.IsGluing.exists_isSeamCover`
* `BordismB.IsGluing.exists_spin`: the glued structure.
* `BordismB.IsGluing.exists_gauge_of_spin`: two glued structures.
-/

open Set Function Filter Topology Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ}

section EndFrame

variable {M N P : ClosedOrientedManifold m} {W : BordismB M N}

/-- There is one adapted frame over a frame of an end. -/
theorem IsEndFrame.eq {c : EuclideanHalfSpace 1 × P.carrier → W.carrier} {s : ℝ}
    {p : OrientedFrameBundle P.orientation} {a b : OrientedFrameBundle W.orientation}
    (ha : W.IsEndFrame c s p a) (hb : W.IsEndFrame c s p b) : a = b := by
  refine Subtype.ext (Prod.ext (ha.1.trans hb.1.symm) (funext fun k => ?_))
  obtain ⟨l, rfl⟩ : ∃ l : Fin (m + 1), k = Fin.cast finrank_euclideanSpace_fin.symm l :=
    ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
  cases l using Fin.cases with
  | zero => exact ha.2.1.trans hb.2.1.symm
  | succ i => exact (ha.2.2 i).trans (hb.2.2 i).symm

variable (W) in
/-- The frame map of the outgoing end gives the adapted frames. -/
theorem isEndFrame_outFrame
    (h : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))
    (p : OrientedFrameBundle N.orientation) :
    W.IsEndFrame W.outCollar (-1) p (W.outFrame h p) := by
  refine ⟨rfl, ?_, fun i => ?_⟩
  · have hv : W.outFrameVec h p (Fin.cast finrank_euclideanSpace_fin.symm 0) =
        W.outFrameVec h p (Fin.cast h 0) := congrArg _ (Fin.ext rfl)
    refine (hv.trans (W.outFrameVec_zero h p)).trans (Bundle.TotalSpace.ext rfl (heq_of_eq ?_))
    show W.outCollarDeriv p.1.1 (-(EuclideanSpace.single 0 1), 0) =
      mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => W.outCollar (t, p.1.1)) (halfLineMk 0)
        ((-1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
    have hd : mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => W.outCollar (t, p.1.1)) (halfLineMk 0) =
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (halfLineMk 0, p.1.1)).comp
          (mfderiv (𝓡∂ 1) ((𝓡∂ 1).prod (𝓡 m)) (fun t => (t, p.1.1)) (halfLineMk 0)) :=
      mfderiv_comp (halfLineMk 0) (W.mdifferentiableAt_outCollar _)
        (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
    rw [hd, mfderiv_prod_left, neg_one_smul]
    rfl
  · let i' : Fin (finrank ℝ (EuclideanSpace ℝ (Fin m))) :=
      Fin.cast finrank_euclideanSpace_fin.symm i
    have hv : W.outFrameVec h p (Fin.cast finrank_euclideanSpace_fin.symm i.succ) =
        W.outFrameVec h p (Fin.cast h i'.succ) := congrArg _ (Fin.ext rfl)
    refine (hv.trans (W.outFrameVec_succ h p i')).trans ?_
    show _ = tangentMap (𝓡 m) (𝓡∂ (m + 1)) W.outEnd (p.1.2 i')
    rw [← OrientedFrameBundle.totalSpaceMk_vec p i']
    rfl

end EndFrame

namespace IsGluing

variable {M N P : ClosedOrientedManifold m} {W₁ : BordismB M N} {W₂ : BordismB N P}
  {X : BordismB M P} {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
  (h : IsGluing W₁ W₂ X j₁ j₂)
include h

/-- The inclusion of the first piece preserves orientation, also at the seam. -/
theorem preserves_left : W₁.orientation.Preserves X.orientation j₁ := by
  intro w
  by_cases hw : w ∈ W₁.outCollar '' {p | p.1.1 0 = 0}
  · have hinj : Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ w) := h.injective_mfderiv_left w
    refine Orientation.preservesAt_of_mem_closure (h.contMDiff_left.of_le (by simp) w)
      ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := EuclideanSpace ℝ (Fin (m + 1)))
        (f := (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
          mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ w).toLinearMap)).1 hinj⟩ ?_
    obtain ⟨y, rfl⟩ := (mem_outSeam_iff W₁ w).1 hw
    have hc : Continuous fun s : ℝ => W₁.outCollar (halfLineMk s, y) :=
      W₁.isLocalDiffeomorph_outCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    refine h.preservesAt_left _ fun hmem => ?_
    obtain ⟨y', hy'⟩ := (mem_outSeam_iff W₁ _).1 hmem
    have h1 := congrArg halfLineCoord (Prod.mk.inj (W₁.injective_outCollar hy')).1
    rw [halfLineCoord_mk_of_nonneg hs.le, halfLineCoord_mk_of_nonneg le_rfl] at h1
    exact hs.ne' h1
  · exact h.preservesAt_left w hw

/-- The inclusion of the second piece preserves orientation, also at the seam. -/
theorem preserves_right : W₂.orientation.Preserves X.orientation j₂ := by
  intro w
  by_cases hw : w ∈ W₂.inCollar '' {p | p.1.1 0 = 0}
  · have hinj : Injective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ w) := h.injective_mfderiv_right w
    refine Orientation.preservesAt_of_mem_closure (h.contMDiff_right.of_le (by simp) w)
      ⟨hinj, (LinearMap.injective_iff_surjective (K := ℝ) (V := EuclideanSpace ℝ (Fin (m + 1)))
        (f := (show EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) from
          mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ w).toLinearMap)).1 hinj⟩ ?_
    obtain ⟨y, rfl⟩ := (mem_inSeam_iff W₂ w).1 hw
    have hc : Continuous fun s : ℝ => W₂.inCollar (halfLineMk s, y) :=
      W₂.isLocalDiffeomorph_inCollar.contMDiff.continuous.comp
        (continuous_halfLineMk.prodMk continuous_const)
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
      ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    refine h.preservesAt_right _ fun hmem => ?_
    obtain ⟨y', hy'⟩ := (mem_inSeam_iff W₂ _).1 hmem
    have h1 := congrArg halfLineCoord (Prod.mk.inj (W₂.injective_inCollar hy')).1
    rw [halfLineCoord_mk_of_nonneg hs.le, halfLineCoord_mk_of_nonneg le_rfl] at h1
    exact hs.ne' h1
  · exact h.preservesAt_right w hw

/-- **A gluing of bordisms is a seam cover**, by the bicollar. -/
theorem exists_isSeamCover : ∃ oT : Orientation (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N.carrier),
    IsSeamCover X.orientation W₁.orientation W₂.orientation oT j₁ j₂
      (bicollar W₁ W₂ j₁ j₂) := by
  have hd := h.isLocalDiffeomorph_bicollar
  have hb : ∀ p, Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1))
      (bicollar W₁ W₂ j₁ j₂) p) := fun p =>
    ((hd p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨oT, hoT, -⟩ :=
    Orientation.existsUnique_preserves X.orientation (hd.contMDiff.of_le (by simp)) hb
  refine ⟨oT, ⟨h.preserves_left, h.preserves_right, h.contMDiff_left.of_le (by simp),
    h.contMDiff_right.of_le (by simp),
    h.continuous_left.isClosedEmbedding h.injective_left,
    h.continuous_right.isClosedEmbedding h.injective_right, h.range_union, ?_,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hd.contMDiff.continuous
      h.injective_bicollar hd.isOpenMap,
    fun p => ?_, hoT,
    fun t y ht => (h.bicollar_mem_range_left_iff (t, y)).2 ht,
    fun t y ht => (h.bicollar_mem_range_right_iff (t, y)).2 ht⟩⟩
  on_goal 2 =>
    obtain ⟨Φ, hp, he⟩ := hd p
    exact ⟨⟨Φ.toPartialEquiv, Φ.open_source, Φ.open_target,
      Φ.contMDiffOn_toFun.of_le (by simp), Φ.contMDiffOn_invFun.of_le (by simp)⟩, hp, he⟩
  refine Subset.antisymm ?_ (range_subset_iff.2 fun y =>
    ⟨(h.bicollar_mem_range_left_iff (0, y)).2 le_rfl,
      (h.bicollar_mem_range_right_iff (0, y)).2 le_rfl⟩)
  rintro _ ⟨⟨a, rfl⟩, ⟨b, hb'⟩⟩
  obtain ⟨y, rfl, -⟩ := (h.eq_iff a b).1 hb'.symm
  exact ⟨y, h.bicollar_zero y⟩

/-- The two inclusions carry the two normals of a point of the seam to one vector. -/
theorem tangentMap_normal (y : N.carrier) :
    tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁
        (tangentMap (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => W₁.outCollar (t, y))
          ⟨halfLineMk 0, ((-1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))⟩) =
      tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂
        (tangentMap (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => W₂.inCollar (t, y))
          ⟨halfLineMk 0, ((1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))⟩) := by
  have h₁ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => W₁.outCollar (t, y)) (halfLineMk 0) :=
    (W₁.isLocalDiffeomorph_outCollar.contMDiff.mdifferentiable (by simp) _).comp _
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  have h₂ : MDifferentiableAt (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => W₂.inCollar (t, y)) (halfLineMk 0) :=
    (W₂.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable (by simp) _).comp _
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)
  rw [← tangentMap_comp_at _ (h.contMDiff_left.mdifferentiable (by simp) _) h₁,
    ← tangentMap_comp_at _ (h.contMDiff_right.mdifferentiable (by simp) _) h₂]
  refine Bundle.TotalSpace.ext (h.seam y) (heq_of_eq ?_)
  let β := bicollar W₁ W₂ j₁ j₂
  have e₁ : (j₁ ∘ fun t => W₁.outCollar (t, y)) = β ∘ fun t => (-halfLineCoord t, y) :=
    funext fun t => congrFun comp_outCollar_eq (t, y)
  have e₂ : (j₂ ∘ fun t => W₂.inCollar (t, y)) = β ∘ fun t => (halfLineCoord t, y) :=
    funext fun t => congrFun h.comp_inCollar_eq (t, y)
  have hβ : MDifferentiable (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β :=
    h.isLocalDiffeomorph_bicollar.contMDiff.mdifferentiable (by simp)
  have hc : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk 0) :=
    (contMDiff_halfLineCoord (n := ∞)).mdifferentiableAt (by simp)
  show mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (j₁ ∘ fun t => W₁.outCollar (t, y)) (halfLineMk 0)
      ((-1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) =
    mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (j₂ ∘ fun t => W₂.inCollar (t, y)) (halfLineMk 0)
      ((1 : ℝ) • EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))
  have hn : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t => -halfLineCoord t) (halfLineMk 0) := hc.neg
  have hy : MDifferentiableAt (𝓡∂ 1) (𝓡 m) (fun _ : EuclideanHalfSpace 1 => y) (halfLineMk 0) :=
    mdifferentiableAt_const
  have d₁ : mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (β ∘ fun t => (-halfLineCoord t, y)) (halfLineMk 0) =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β (-halfLineCoord (halfLineMk 0), y)).comp
        ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t => -halfLineCoord t) (halfLineMk 0)).prod
          (mfderiv (𝓡∂ 1) (𝓡 m) (fun _ => y) (halfLineMk 0))) :=
    (mfderiv_comp _ (hβ _) (hn.prodMk hy)).trans (by rw [hn.mfderiv_prod hy]; rfl)
  have d₂ : mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (β ∘ fun t => (halfLineCoord t, y)) (halfLineMk 0) =
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β (halfLineCoord (halfLineMk 0), y)).comp
        ((mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk 0)).prod
          (mfderiv (𝓡∂ 1) (𝓡 m) (fun _ => y) (halfLineMk 0))) :=
    (mfderiv_comp _ (hβ _) (hc.prodMk hy)).trans (by rw [hc.mfderiv_prod hy]; rfl)
  have d₃ : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t => -halfLineCoord t) (halfLineMk 0) =
      -mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk 0) := mfderiv_neg
  rw [e₁, e₂, d₁, d₂, d₃, mfderiv_const]
  have h0 : (-halfLineCoord (halfLineMk 0), y) = (halfLineCoord (halfLineMk 0), y) := by simp
  rw [h0, one_smul, neg_one_smul]
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord (halfLineMk 0)
  let B : ℝ × EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β (halfLineCoord (halfLineMk 0), y)
  show B ((-D) (-EuclideanSpace.single 0 1), 0) = B (D (EuclideanSpace.single 0 1), 0)
  rw [neg_apply, map_neg, neg_neg]

/-- The adapted frames of the middle manifold at the two ends have one image. -/
theorem exists_inFrame {oT : Orientation (𝓘(ℝ, ℝ).prod (𝓡 m)) (ℝ × N.carrier)}
    (hS : IsSeamCover X.orientation W₁.orientation W₂.orientation oT j₁ j₂
      (bicollar W₁ W₂ j₁ j₂))
    (hm : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (m + 1)))) :
    ∃ a₂ : C(OrientedFrameBundle N.orientation, OrientedFrameBundle W₂.orientation),
      (∀ p, W₂.IsEndFrame W₂.inCollar 1 p (a₂ p)) ∧
      ∀ p, OrientedFrameBundle.push hS.preserves₁ hS.contMDiff₁ (W₁.outFrame hm p) =
        OrientedFrameBundle.push hS.preserves₂ hS.contMDiff₂ (a₂ p) := by
  let P₁ := OrientedFrameBundle.push hS.preserves₁ hS.contMDiff₁
  let P₂ := OrientedFrameBundle.push hS.preserves₂ hS.contMDiff₂
  have hP₂ := OrientedFrameBundle.isEmbedding_push hS.preserves₂ hS.contMDiff₂
    hS.isClosedEmbedding₂.isEmbedding
  let a₂ := (P₁.comp (W₁.outFrame hm)).liftOfEmbedding hP₂ fun p =>
    OrientedFrameBundle.mem_range_push _ _ _
      ⟨W₂.inCollar (halfLineMk 0, p.1.1), (h.seam p.1.1).symm⟩
  have ha : ∀ p, P₁ (W₁.outFrame hm p) = P₂ (a₂ p) := fun p =>
    (ContinuousMap.apply_liftOfEmbedding hP₂ (P₁.comp (W₁.outFrame hm)) _ p).symm
  refine ⟨a₂, fun p => ?_, ha⟩
  obtain ⟨o0, o1, o2⟩ := W₁.isEndFrame_outFrame hm p
  have hT : Injective (tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂) :=
    (isEmbedding_tangentMap hS.isClosedEmbedding₂.isEmbedding hS.contMDiff₂
      (OrientedFrameBundle.injective_mfderiv_of_preserves hS.preserves₂)).injective
  have hvec : ∀ k, tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₂ ((a₂ p).1.2 k) =
      tangentMap (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j₁ ((W₁.outFrame hm p).1.2 k) := fun k =>
    congrArg (fun q : OrientedFrameBundle X.orientation => q.1.2 k) (ha p).symm
  refine ⟨h.injective_right ?_, hT ?_, fun i => hT ?_⟩
  · refine (congrArg (fun q : OrientedFrameBundle X.orientation => q.1.1) (ha p).symm).trans ?_
    show j₁ (W₁.outFrame hm p).1.1 = _
    rw [o0]
    exact h.seam _
  · rw [hvec, o1]
    exact h.tangentMap_normal _
  · rw [hvec, o2 i]
    have hs₁ : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ fun x => W₁.outCollar (halfLineMk 0, x) :=
      W₁.isLocalDiffeomorph_outCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    have hs₂ : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ fun x => W₂.inCollar (halfLineMk 0, x) :=
      W₂.isLocalDiffeomorph_inCollar.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
    rw [← tangentMap_comp_at _ (h.contMDiff_left.mdifferentiable (by simp) _)
        (hs₁.mdifferentiable (by simp) _),
      ← tangentMap_comp_at _ (h.contMDiff_right.mdifferentiable (by simp) _)
        (hs₂.mdifferentiable (by simp) _),
      show (j₁ ∘ fun x => W₁.outCollar (halfLineMk 0, x)) =
        j₂ ∘ fun x => W₂.inCollar (halfLineMk 0, x) from funext h.seam]

variable (hm : 0 < m)
include hm

/-- **Structures with one restriction to the middle glue**, by pull-backs relative to the frames
of the ends. -/
theorem exists_spin (q₁ : RigidSpinStructure W₁.orientation)
    (q₂ : RigidSpinStructure W₂.orientation) (σ : RigidSpinStructure N.orientation)
    (h₁ : W₁.IsSpinRestriction W₁.outCollar (-1) q₁ σ)
    (h₂ : W₂.IsSpinRestriction W₂.inCollar 1 q₂ σ) :
    ∃ q : RigidSpinStructure X.orientation,
      q₁.IsPullback j₁ q W₁.endFrames ∧ q₂.IsPullback j₂ q W₂.endFrames := by
  obtain ⟨oT, hS⟩ := h.exists_isSeamCover
  have hr : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  obtain ⟨a₂, hin, ha⟩ := h.exists_inFrame hS hr
  have hσ₁ : q₁.transport.comap (W₁.outFrame hr) = σ.transport := by
    refine PathTransport.ext' fun {p p'} γ => ?_
    obtain ⟨_, _, γ', hγ', hv⟩ := h₁ p p' γ
    refine Eq.trans ?_ hv
    exact q₁.transport.toFun_congr _ _ fun t => (W₁.isEndFrame_outFrame hr (γ t)).eq (hγ' t)
  have hσ₂ : q₂.transport.comap a₂ = σ.transport := by
    refine PathTransport.ext' fun {p p'} γ => ?_
    obtain ⟨_, _, γ', hγ', hv⟩ := h₂ p p' γ
    refine Eq.trans ?_ hv
    exact q₂.transport.toFun_congr _ _ fun t => (hin (γ t)).eq (hγ' t)
  obtain ⟨q, hq₁, hq₂⟩ := hS.exists_glue q₁ q₂ (W₁.outFrame hr) a₂ ha
    (fun p => (h.bicollar_zero _).symm)
    (fun y => OrientedFrameBundle.exists_proj_eq N.orientation (by simpa using hm) y)
    (hσ₁.trans hσ₂.symm) W₂.endFrames (by
      rintro p (⟨p₀, hp₀⟩ | ⟨p₀, hp₀⟩) hmem
      · exact ⟨p₀, (hin p₀).eq hp₀⟩
      · exfalso
        obtain ⟨a, hea⟩ := hmem
        obtain ⟨y, -, hy⟩ := (h.eq_iff _ _).1 hea
        exact W₂.inCollar_ne_outCollar _ _ (hy.symm.trans hp₀.1))
  exact ⟨q, (RigidSpinStructure.isPullback_iff hS.preserves₁ hS.contMDiff₁).2
    ⟨fun _ => 1, fun _ _ => rfl, by
      rw [← RigidSpinStructure.transport_comap, hq₁]
      exact (PathTransport.gauge_one _).symm⟩, hq₂⟩

/-- **Two glued structures differ by marks that fix the frames of the outer and middle ends.** -/
theorem exists_gauge_of_spin {q₁ : RigidSpinStructure W₁.orientation}
    {q₂ : RigidSpinStructure W₂.orientation} {q q' : RigidSpinStructure X.orientation}
    (hq₁ : q₁.IsPullback j₁ q W₁.endFrames) (hq₂ : q₂.IsPullback j₂ q W₂.endFrames)
    (hq₁' : q₁.IsPullback j₁ q' W₁.endFrames) (hq₂' : q₂.IsPullback j₂ q' W₂.endFrames) :
    ∃ k : OrientedFrameBundle X.orientation → ℤˣ,
      (∀ p ∈ W₁.endFrames,
        k (OrientedFrameBundle.push h.preserves_left (h.contMDiff_left.of_le (by simp)) p) = 1) ∧
      (∀ p ∈ W₂.endFrames,
        k (OrientedFrameBundle.push h.preserves_right (h.contMDiff_right.of_le (by simp)) p) = 1) ∧
      q' = q.gauge k := by
  obtain ⟨oT, hS⟩ := h.exists_isSeamCover
  have hr : finrank ℝ (EuclideanSpace ℝ (Fin m)) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by simp
  obtain ⟨a₂, hin, ha⟩ := h.exists_inFrame hS hr
  refine hS.exists_gauge_of_glue (fun y => ?_) hq₁ hq₂ hq₁' hq₂'
  obtain ⟨p, rfl⟩ := OrientedFrameBundle.exists_proj_eq N.orientation (by simpa using hm) y
  exact ⟨_, Or.inr ⟨p, W₁.isEndFrame_outFrame hr p⟩, _, Or.inl ⟨p, hin p⟩,
    (h.bicollar_zero _).symm, ha p⟩

end IsGluing

end BordismB

/-
A box only sees the part of the surgery over it.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Numbers.Proofs.StepData

/-!
# Locality of the boxes

If two surgeries on the same manifold have the same components over an open set and the framings
of the results correspond there, the boxes over a closed part of the open set have equal
integrals.

## Main results

* `BordismPresentation.Signature.HandleCobordism.StepData.boxIntegral_eq`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module BordismB
open Canon (coreCircle IsFramedSurgeryGluing)
open Canon.RokhlinTrace
open Manifold (TangentData neckCoframe)

noncomputable section

namespace BordismPresentation.Signature.HandleCobordism

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

variable {N N' N₂ : BordismB.ClosedOrientedManifold 3} [Nonempty N.carrier] {ι ι₂ : Type}
  {τ : ι → Circle × ℂ → N.carrier} {σ : ι → Circle × ℂ → N'.carrier}
  {ψ : N.carrier → N'.carrier}
  {g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ}
  {τ₂ : ι₂ → Circle × ℂ → N.carrier} {σ₂ : ι₂ → Circle × ℂ → N₂.carrier}
  {ψ₂ : N.carrier → N₂.carrier}
  {g₂ : IsFramedSurgeryGluing N.toOther.orientation N₂.toOther.orientation τ₂ σ₂ ψ₂}
  {T : (p : N.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {T' : (p : N'.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {T₂ : (p : N₂.carrier) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {V B S S₂ : Set N.carrier} {e : ι₂ → ι}

/-- **Two boxes over the same part of the manifold have equal integrals.** -/
theorem StepData.boxIntegral_eq (Z : StepData g T T' S) (Z₂ : StepData g₂ T T₂ S₂)
    (he : Injective e) (hτ : ∀ i, τ (e i) = τ₂ i)
    (hJ : ∀ i w, ‖w.2‖ < 1 → τ₂ i w ∈ V)
    (hJ' : ∀ j ∉ range e, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ j w ∉ V)
    (hV : IsOpen V) (hB : IsClosed B) (hBV : B ⊆ V) (hS : S ∩ V ⊆ B) (hS₂ : S₂ ∩ V ⊆ B)
    {tr : N'.carrier → N₂.carrier}
    (htr : ∀ x ∈ V, x ∉ (⋃ i, coreCircle (τ i)) → tr (ψ x) = ψ₂ x)
    (htr' : ∀ i z, tr (σ (e i) (z, 0)) = σ₂ i (z, 0))
    (hT : ∀ y, ((∃ x ∈ V, x ∉ (⋃ i, coreCircle (τ i)) ∧ ψ x = y) ∨
        ∃ i z, σ (e i) (z, 0) = y) →
      MDifferentiableAt (𝓡 3) (𝓡 3) tr y ∧
        ∀ v, (T₂ (tr y) v : E₃) = mfderiv (𝓡 3) (𝓡 3) tr y (T' y v)) :
    Z.boxIntegral (box g B (range e)) = Z₂.boxIntegral (box g₂ B univ) := by
  classical
  have : Nonempty (Carrier g) := ⟨level g (-1, Classical.arbitrary _)⟩
  set L : Carrier g → Carrier g₂ := lift g g₂ V e
  set O : Set Z.space.carrier := Z.incl '' region g V (range e)
  set f : Z.space.carrier → Z₂.space.carrier := Z₂.incl ∘ L ∘ invFun Z.incl
  have hfi : ∀ z, f (Z.incl z) = Z₂.incl (L z) := fun z =>
    congrArg (fun w => Z₂.incl (L w)) (leftInverse_invFun Z.injective_incl z)
  have hmemR : ∀ i ∈ range e, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∈ V := by
    rintro _ ⟨i, rfl⟩ w hw
    rw [hτ]
    exact hJ i w hw
  have hB' : ∀ j ∉ range e, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ j w ∉ B :=
    fun j hj w hw h => hJ' j hj w hw (hBV h)
  have hL : ∀ z ∈ region g V (range e), IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ L z := fun z hz =>
    isLocalDiffeomorphAt_lift g g₂ he hτ hJ hJ' hV hz
  have hf : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f x := by
    rintro _ ⟨z, hz, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := z)
      (Z.isLocalDiffeomorph_incl z) ((hL z hz).comp _ _ (Z₂.isLocalDiffeomorph_incl _))
      (Eventually.of_forall fun w => hfi w)
  have hO : IsOpen O := Z.isLocalDiffeomorph_incl.isOpenMap _ (isOpen_region g hV _)
  have hbox : IsCompact (Z.incl '' box g B (range e)) :=
    (isCompact_box g hB _).image Z.isLocalDiffeomorph_incl.contMDiff.continuous
  have himg : f '' (Z.incl '' box g B (range e)) = Z₂.incl '' box g₂ B univ := by
    rw [← lift_image_box g g₂ he hτ hJ hJ' hBV, image_image, image_image]
    exact image_congr fun z _ => hfi z
  have hinj : InjOn f O := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ h
    rw [hfi, hfi] at h
    exact congrArg Z.incl (injOn_lift g g₂ he hτ hJ hJ' hz hw (Z₂.injective_incl h))
  have ho : ∀ x ∈ O, Z.space.orientation.PreservesAt Z₂.space.orientation f x := by
    rintro _ ⟨z, hz, rfl⟩
    refine Manifold.Orientation.PreservesAt.of_comp_right (Z.preserves_incl z)
      ((((Z₂.preserves_incl (L z))).comp (preservesAt_lift g g₂ he hτ hJ hJ' hV hz)
        ((Z₂.isLocalDiffeomorph_incl _).contMDiffAt.mdifferentiableAt (by simp))
        ((hL z hz).mdifferentiableAt (by simp))).congr_of_eventuallyEq
          (Eventually.of_forall fun w => (hfi w).symm))
      ((hf _ (mem_image_of_mem _ hz)).mdifferentiableAt (by simp))
      ((Z.isLocalDiffeomorph_incl z).mdifferentiableAt (by simp))
  have hcores : ∀ x ∈ V, x ∉ (⋃ i, coreCircle (τ i)) → x ∉ ⋃ i, coreCircle (τ₂ i) := by
    intro x _ hx h
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    exact hx (mem_iUnion.2 ⟨e i, z, by rw [hτ]; exact hz⟩)
  -- the constants at a point off the box
  have hconst : ∀ z ∈ region g V (range e), z ∉ box g B (range e) →
      Z.data.projector (Z.incl z) = (ContinuousLinearMap.inl ℝ (ℝ × E₃) (Fin Z.dim → E₄)).comp
          (ContinuousLinearMap.fst ℝ (ℝ × E₃) (Fin Z.dim → E₄)) ∧
        Z₂.data.projector (f (Z.incl z)) =
          (ContinuousLinearMap.inl ℝ (ℝ × E₃) (Fin Z₂.dim → E₄)).comp
            (ContinuousLinearMap.fst ℝ (ℝ × E₃) (Fin Z₂.dim → E₄)) ∧
        (Z.data.incl (Z.incl z)).comp
            ((show E₄ →L[ℝ] E₄ from mfderiv (𝓡 4) (𝓡 4) f (Z.incl z)).inverse.comp
              (Z₂.data.proj (f (Z.incl z)))) =
          (ContinuousLinearMap.inl ℝ (ℝ × E₃) (Fin Z.dim → E₄)).comp
            (ContinuousLinearMap.fst ℝ (ℝ × E₃) (Fin Z₂.dim → E₄)) ∧
        (Z₂.data.incl (f (Z.incl z))).comp
            ((show E₄ →L[ℝ] E₄ from mfderiv (𝓡 4) (𝓡 4) f (Z.incl z)).comp
              (Z.data.proj (Z.incl z))) =
          (ContinuousLinearMap.inl ℝ (ℝ × E₃) (Fin Z₂.dim → E₄)).comp
            (ContinuousLinearMap.fst ℝ (ℝ × E₃) (Fin Z.dim → E₄)) := by
    intro z hz hzb
    have hfz := hf _ (mem_image_of_mem Z.incl hz)
    rcases lt_or_ge (7 / 4) (height g z) with h | h
    · obtain ⟨y, hy⟩ := exists_outPoint g (show 1 ≤ height g z by linarith)
      set t : ℝ := height g z
      have ht : t ∈ Ioo (7 / 4) 4 := ⟨h, hz.1.2⟩
      have hkey : ∀ u y', 1 ≤ u → outPoint g (u, y') ∈ region g V (range e) →
          outPoint g₂ (u, tr y') = L (outPoint g (u, y')) ∧
            ((∃ x ∈ V, x ∉ (⋃ i, coreCircle (τ i)) ∧ ψ x = y') ∨
              ∃ i w, σ (e i) (w, 0) = y') := by
        intro u y' hu hr
        obtain ⟨x, hx, rfl⟩ | ⟨j, w, rfl⟩ := exists_image_or_core g y'
        · rw [outPoint_image g hu hx] at hr
          have hxV := ((level_mem_region g hmemR
            (show (u, x) ∈ levelDomain g from .inr hx)).1 hr).2
          refine ⟨?_, .inl ⟨x, hxV, hx, rfl⟩⟩
          rw [htr x hxV hx, outPoint_image g₂ hu (hcores x hxV hx), outPoint_image g hu hx]
          exact (lift_level g g₂ (show (u, x) ∈ levelDomain g from .inr hx) hxV).symm
        · have hj : (newTubePoint (w, 0) (endProfile u)).1 = 0 := by
            simp [newTubePoint, handleUntube]
          have hout : outPoint g (u, σ j (w, 0)) = handle g j (newTubePoint (w, 0) (endProfile u)) :=
            topPoint_newTube g j (w, 0) (endProfile u)
          rw [hout] at hr ⊢
          obtain ⟨i, rfl⟩ : j ∈ range e := by
            rw [show newTubePoint (w, 0) (endProfile u) =
              (0, (newTubePoint (w, 0) (endProfile u)).2) from Prod.ext hj rfl] at hr
            exact ((handle_mem_region g).1 hr).2
          refine ⟨?_, .inr ⟨i, w, rfl⟩⟩
          rw [htr', outPoint, topPoint_newTube]
          exact (lift_handle g g₂ he hτ hJ i (by rw [hj]; simp)).symm
      obtain ⟨htd, hTy⟩ := hT y (hkey t y (by linarith) (by rw [hy]; exact hz)).2
      have hev : (Z₂.incl ∘ outPoint g₂) ∘ Prod.map id tr =ᶠ[𝓝 (t, y)]
          f ∘ (Z.incl ∘ outPoint g) := by
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
            (show (1 : ℝ) < (t, y).1 by show 1 < t; linarith),
          ((isOpen_region g hV (range e)).preimage
            (isLocalDiffeomorph_outPoint g).contMDiff.continuous).mem_nhds
              (show outPoint g (t, y) ∈ region g V (range e) by rw [hy]; exact hz)]
          with q hq1 hqr
        exact (congrArg Z₂.incl (hkey q.1 q.2 (le_of_lt hq1) hqr).1).trans (hfi _).symm
      have hrel : (neckCoframe T₂ (t, tr y)).comp (show ℝ × E₃ →L[ℝ] ℝ × E₃ from
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id tr) (t, y)) =
            neckCoframe T' (t, y) := by
        refine ContinuousLinearMap.ext fun v => ?_
        have hd : (show ℝ × E₃ →L[ℝ] ℝ × E₃ from
            mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id tr) (t, y)) v =
            (v.1, (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) tr y) v.2) := by
          rw [show (show ℝ × E₃ →L[ℝ] ℝ × E₃ from
              mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (Prod.map id tr) (t, y)) = _ from
            ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) t).prodMap htd.hasMFDerivAt).mfderiv, mfderiv_id]
          rfl
        refine Eq.trans (congrArg (neckCoframe T₂ (t, tr y)) hd) (Prod.ext rfl ?_)
        obtain ⟨u, hu⟩ : ∃ u, (T' y u : E₃) = v.2 :=
          ⟨(T' y).symm v.2, (T' y).apply_symm_apply v.2⟩
        show Manifold.framingCoframe T₂ (tr y) _ = Manifold.framingCoframe T' y v.2
        rw [← hu]
        exact (congrArg (Manifold.framingCoframe T₂ (tr y)) (hTy u).symm).trans
          ((Manifold.framingCoframe_apply T₂ _ u).trans
            (Manifold.framingCoframe_apply T' _ u).symm)
      have hp := Z.split_out (t, y) ht
      have hp₂ := Z₂.split_out (t, tr y) ht
      have hval : f (Z.incl z) = (Z₂.incl ∘ outPoint g₂) (t, tr y) := by
        rw [← hy]
        exact hev.self_of_nhds.symm
      obtain ⟨hc1, hc2⟩ := hp.composites_eq (f := f) (k := Prod.map id tr) hp₂
        (show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f (Z.incl (outPoint g (t, y))) by
          rw [hy]; exact hfz)
        (((isLocalDiffeomorph_outPoint g _).comp _ _
          (Z.isLocalDiffeomorph_incl _)).mdifferentiableAt (by simp))
        (((isLocalDiffeomorph_outPoint g₂ _).comp _ _
          (Z₂.isLocalDiffeomorph_incl _)).mdifferentiableAt (by simp))
        (mdifferentiableAt_id.prodMap htd) hev (Manifold.isInvertible_neckCoframe T' _)
        (Manifold.isInvertible_neckCoframe T₂ _) hrel
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← hy]
        exact hp.projector_eq (Manifold.isInvertible_neckCoframe T' _)
      · rw [hval]
        exact hp₂.projector_eq (Manifold.isInvertible_neckCoframe T₂ _)
      · rw [← hy]
        exact hc1
      · rw [← hy]
        exact hc2
    obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g z
    swap
    · obtain ⟨-, hi⟩ := (handle_mem_region g).1 hz
      rw [height_handle] at h
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at h
      exact absurd ((handle_mem_box g).2 ⟨⟨by linarith [sq_nonneg ‖w‖], h⟩, hi⟩) hzb
    obtain ⟨hq4, hqV⟩ := (level_mem_region g hmemR hq).1 hz
    rw [height_level g hq] at h
    have hoff : q.1 < -(7 / 4) ∨ q.2 ∉ B := by
      by_contra hc
      simp only [not_or, not_lt, not_not] at hc
      exact hzb ((level_mem_box g hB' hq).2 ⟨⟨hc.1, h⟩, hc.2⟩)
    have hq₂ := (mem_levelDomain_iff_of_mem g g₂ hτ hJ' hqV).1 hq
    have hev : (Z₂.incl ∘ level g₂) ∘ id =ᶠ[𝓝 q] f ∘ (Z.incl ∘ level g) := by
      filter_upwards [(levelDomain g).isOpen.mem_nhds hq,
        (hV.preimage continuous_snd).mem_nhds (show q.2 ∈ V from hqV)] with r hr hrV
      exact ((hfi _).trans (congrArg Z₂.incl (lift_level g g₂ hr hrV))).symm
    have hp := Z.split_level q hq hq4 (hoff.imp_right fun hn hS' => hn (hS ⟨hS', hqV⟩))
    have hp₂ := Z₂.split_level q hq₂ hq4 (hoff.imp_right fun hn hS' => hn (hS₂ ⟨hS', hqV⟩))
    obtain ⟨hc1, hc2⟩ := hp.composites_eq (f := f) (k := id) hp₂
      (show IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ f (Z.incl (level g q)) from hfz)
      (((isLocalDiffeomorphAt_level g hq).comp _ _
        (Z.isLocalDiffeomorph_incl _)).mdifferentiableAt (by simp))
      (((isLocalDiffeomorphAt_level g₂ hq₂).comp _ _
        (Z₂.isLocalDiffeomorph_incl _)).mdifferentiableAt (by simp))
      mdifferentiableAt_id hev (Manifold.isInvertible_neckCoframe T _)
      (Manifold.isInvertible_neckCoframe T _) (by
        rw [mfderiv_id]
        exact ContinuousLinearMap.comp_id _)
    refine ⟨hp.projector_eq (Manifold.isInvertible_neckCoframe T _), ?_, hc1, hc2⟩
    rw [show f (Z.incl (level g q)) = (Z₂.incl ∘ level g₂) q from hev.self_of_nhds.symm]
    exact hp₂.projector_eq (Manifold.isInvertible_neckCoframe T _)
  unfold StepData.boxIntegral
  rw [← himg]
  refine Z.data.integral_piecewise_eq Z₂.data finrank_euclideanSpace_fin Z.space.orientation
    Z₂.space.orientation hO hbox
    (image_mono (box_subset_region g hBV hmemR hB')) hf hinj ho fun x hx => ?_
  filter_upwards [(hO.sdiff hbox.isClosed).mem_nhds hx] with y hy
  obtain ⟨⟨z, hz, rfl⟩, hzb⟩ := hy
  obtain ⟨⟨w, hw, rfl⟩, hwb⟩ := hx
  obtain ⟨a1, a2, a3, a4⟩ := hconst z hz fun h => hzb (mem_image_of_mem _ h)
  obtain ⟨b1, b2, b3, b4⟩ := hconst w hw fun h => hwb (mem_image_of_mem _ h)
  exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm, a4.trans b4.symm⟩

end BordismPresentation.Signature.HandleCobordism

end

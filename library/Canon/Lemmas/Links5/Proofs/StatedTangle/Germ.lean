/-
Germs of tangles of bands along families of tangles of framed curves.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Arc
import Canon.Other.Proofs.Lemmas.Skein.Stated.TangleOpens

/-!
# Germs along families of framed curves

A smooth family of tangles of framed curves is followed by a smooth family of germs of tangles of
bands.  The cores are the curves, and the widths are the framings, made upright near the ends of
the arcs.

## Main results

* `Links5.isTangleGerm_of_coreFrame`: bands with upright ends whose framed cores form a tangle are
  a germ.
* `Links5.exists_isTangleGermFamily`: the family of germs.
-/

noncomputable section

open Set Function Filter Skein
open Canon (curveVelocity IsFramedLinkBand)
open Canon.Skein (FramedPoint IsTangleBand SameBoundaryEdge arcVelocity endTime thickeningModel)
open scoped Manifold ContDiff Topology

namespace Links5

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ### Fields along curves -/

/-- The velocities of a smooth family of arcs form a smooth field. -/
theorem contMDiffOn_arcVelocity_family {γ : ℝ × ℝ → F × ℝ}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ γ (univ ×ˢ Icc 0 1)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun p => (⟨γ p, arcVelocity (fun u => γ (p.1, u)) p.2⟩ : FramedPoint F))
      (univ ×ˢ Icc 0 1) := by
  have hu : UniqueDiffOn ℝ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one)
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
      (⟨p, ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
  refine ((hγ.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hu.uniqueMDiffOn).comp
    hs.contMDiffOn fun p hp => hp).congr fun p hp => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have h := mfderivWithin_comp p.2 (g := γ) (f := fun u => (p.1, u)) (s := Icc (0 : ℝ) 1)
    (u := univ ×ˢ Icc 0 1) ((hγ p hp).mdifferentiableWithinAt (by simp))
    (hasFDerivAt_prodMk_right p.1 p.2).hasMFDerivAt.mdifferentiableAt.mdifferentiableWithinAt
    (fun u hu => ⟨mem_univ _, hu⟩) ((uniqueDiffOn_Icc zero_lt_one) _ hp.2).uniqueMDiffWithinAt
  have e : mfderivWithin 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u : ℝ => (p.1, u)) (Icc (0 : ℝ) 1) p.2 =
      ContinuousLinearMap.inr ℝ ℝ ℝ :=
    ((hasFDerivAt_prodMk_right p.1 p.2).hasMFDerivAt.hasMFDerivWithinAt).mfderivWithin
      ((uniqueDiffOn_Icc zero_lt_one) _ hp.2).uniqueMDiffWithinAt
  rw [e] at h
  exact DFunLike.congr_fun h (1 : ℝ)

/-! ### A criterion for germs -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- The last coordinate of the width of a band is the velocity of the height of the transversal. -/
theorem bandWidth_snd {b : ℝ × ℝ → F × ℝ} {t : ℝ}
    (hb : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => b (t, s)) 0) :
    (bandWidth b t).2 = deriv (fun s => (b (t, s)).2) 0 := by
  let D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv 𝓘(ℝ) thickeningModel (fun s => b (t, s)) 0
  have h : HasFDerivAt (fun s => (b (t, s)).2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp D) 0 :=
    ((hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ)) (b (t, 0))).comp (0 : ℝ)
      hb.hasMFDerivAt).hasFDerivAt
  exact h.hasDerivAt.deriv.symm

variable {n m : ℕ}

/-- **Germs from framed cores.**  Smooth bands whose ends are vertical and which meet the boundary
only there are a germ of a tangle when their framed cores form a tangle. -/
theorem isTangleGerm_of_coreFrame {c : Fin n → ℝ × ℝ → F × ℝ} {a : Fin m → ℝ × ℝ → F × ℝ}
    (hc : IsBandGerm thickeningModel c)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞ (a j) (Icc (0 : ℝ) 1 ×ˢ univ))
    (hint : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s, (𝓡∂ 2).IsInteriorPoint (a j (t, s)).1)
    (hend : ∀ j b s, (a j (endTime b, s)).1 = (a j (endTime b, 0)).1)
    (h : IsTangleBand (fun i => coreFrame (c i)) fun j => coreFrame (a j)) :
    KRel.IsTangleGerm (𝓡∂ 2) ((𝓡∂ 2).boundary F) c a := by
  have hEnd : ∀ t ∈ ({0, 1} : Set ℝ), ∃ b, t = endTime b := by
    rintro t (rfl | rfl)
    exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
  have hd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j)
      (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0) := fun j t ht =>
    (ha j).mdifferentiableOn (by simp) _ ⟨ht, mem_univ _⟩
  refine ⟨hc, ha, fun j t ht => ?_, fun j j' t ht t' ht' e => h.injective j j' t ht t' ht' e,
    fun i s j t ht e => h.disjoint i j s t ht e, fun j t ht s => ?_, fun j t ht s => ?_,
    fun j t ht => ?_, fun j j' t ht t' ht' hcc e => ?_⟩
  · let D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) thickeningModel (a j) (Icc (0 : ℝ) 1 ×ˢ univ) (t, 0)
    have hi := h.independent j t ht
    have e1 : arcVelocity (fun u => (coreFrame (a j) u).proj) t = D (1, 0) :=
      arcVelocity_core ht (hd j t ht)
    have e2 : (coreFrame (a j) t).vector = D (0, 1) :=
      bandWidth_eq (Eventually.of_forall fun s => ⟨ht, mem_univ _⟩) (hd j t ht)
    rw [e1, e2] at hi
    show Injective D
    rw [injective_iff_map_eq_zero]
    rintro ⟨x, y⟩ hxy
    obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 hi x y (by
      rw [← map_smul, ← map_smul, ← map_add, ← hxy]
      simp)
    rfl
  · rw [mem_boundary_thickening]
    refine ⟨fun hb => ?_, ?_⟩
    · by_contra! hne
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hint j t ⟨ht.1.lt_of_ne' hne.1, ht.2.lt_of_ne hne.2⟩ s) hb
    · intro hte
      obtain ⟨b, rfl⟩ := hEnd t hte
      rw [hend j b]
      exact h.end_boundary j b
  · obtain ⟨b, rfl⟩ := hEnd t ht
    exact ⟨hend j b s, h.end_boundary j b⟩
  · obtain ⟨b, rfl⟩ := hEnd t ht
    obtain ⟨k, hk, e⟩ := h.vertical j b
    have hb : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => a j (endTime b, s)) 0 := by
      have := (ha j).comp (f := fun s : ℝ => (endTime b, s))
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn (s := univ)
        fun s _ => ⟨Canon.Skein.endTime_mem b, mem_univ _⟩
      exact (this.contMDiffAt univ_mem).mdifferentiableAt (by simp)
    rw [← bandWidth_snd hb, show bandWidth (a j) (endTime b) = (0, k) from e]
    exact hk
  · obtain ⟨b, rfl⟩ := hEnd t ht
    obtain ⟨b', rfl⟩ := hEnd t' ht'
    by_contra hne
    refine h.heights_ne (j, b) (j', b') (fun hp => ?_) ?_ e
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact hne ⟨rfl, rfl⟩
    · show (a j' (endTime b', 0)).1 ∈ connectedComponentIn _ (a j (endTime b, 0)).1
      rw [hcc]
      exact mem_connectedComponentIn (h.end_boundary j' b')

/-- A tangle with other framings of its curves. -/
theorem isTangleBand_reframe {loop loop' : Fin n → ℝ → FramedPoint F}
    {arc arc' : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc)
    (hl : IsFramedLinkBand loop') (hlp : ∀ i t, (loop' i t).proj = (loop i t).proj)
    (ha : ∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (arc' j) (Icc 0 1))
    (hap : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (arc' j t).proj = (arc j t).proj)
    (hi : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![arcVelocity (fun u => (arc j u).proj) t, (arc' j t).vector])
    (hv : ∀ j b, ∃ k > (0 : ℝ), (arc' j (endTime b)).vector = (0, k)) :
    IsTangleBand loop' arc' := by
  have he : ∀ j b, (arc' j (endTime b)).proj = (arc j (endTime b)).proj := fun j b =>
    hap j _ (Canon.Skein.endTime_mem b)
  have hvel : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, arcVelocity (fun u => (arc' j u).proj) t =
      arcVelocity (fun u => (arc j u).proj) t := fun j t ht => by
    show mfderivWithin 𝓘(ℝ) thickeningModel _ (Icc 0 1) t (1 : ℝ) = _
    rw [mfderivWithin_congr (hap j) (hap j t ht)]
    rfl
  refine ⟨hl, ha, fun i j s hs t ht e => h.injective i j s hs t ht ?_,
    fun i j s t ht e => h.disjoint i j s t ht ?_, fun i t => ?_, fun i t ht => ?_, fun i t => ?_,
    fun i t ht => ?_, fun i b => ?_, fun i b => ?_, fun i t ht => ?_, hv, fun p q hpq hs => ?_⟩
  · rwa [hap i s hs, hap j t ht] at e
  · rwa [hlp, hap j t ht] at e
  · show (loop' i t).proj.2 ∈ _
    rw [hlp]
    exact h.loop_height i t
  · show (arc' i t).proj.2 ∈ _
    rw [hap i t ht]
    exact h.arc_height i t ht
  · rw [hlp]
    exact h.loop_interior i t
  · rw [hap i t (Ioo_subset_Icc_self ht)]
    exact h.arc_interior i t ht
  · rw [he]
    exact h.end_boundary i b
  · rw [hvel i _ (Canon.Skein.endTime_mem b)]
    exact h.transverse i b
  · rw [hvel i t ht]
    exact hi i t ht
  · rw [he, he] at hs
    show (arc' p.1 (endTime p.2)).proj.2 ≠ (arc' q.1 (endTime q.2)).proj.2
    rw [he, he]
    exact h.heights_ne p q hpq hs

/-! ### The family of germs -/

/-- **Germs along a family of tangles.**  A smooth family of tangles of framed curves is followed
by a smooth family of germs of tangles of bands.  The cores of the bands are the curves, and the
widths are the framings, made upright near the ends of the arcs without becoming tangent. -/
theorem exists_isTangleGermFamily [T2Space F] {Φ : Fin n → ℝ × ℝ → FramedPoint F}
    {Ψ : Fin m → ℝ × ℝ → FramedPoint F}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Φ i))
    (hΨ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (Ψ j) (univ ×ˢ Icc 0 1))
    (h : ∀ v ∈ Icc (0 : ℝ) 1, IsTangleBand (fun i t => Φ i (v, t)) fun j t => Ψ j (v, t)) :
    ∃ η₀ > 0, ∀ η, 0 < η → η ≤ η₀ →
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
        IsBeside (arcVelocity (fun u => (Ψ j (v, u)).proj) t) (Ψ j (v, t)).vector
          (tilt (endCut η t) (Ψ j (v, t))).vector) ∧
      ∃ (C : ℝ → Fin n → ℝ × ℝ → F × ℝ) (A : ℝ → Fin m → ℝ × ℝ → F × ℝ),
        KRel.IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) C A ∧
        (∀ u i t, coreFrame (C u i) t = Φ i (Real.smoothTransition u, t)) ∧
        ∀ u j, ∀ t ∈ Icc (0 : ℝ) 1,
          coreFrame (A u j) t = tilt (endCut η t) (Ψ j (Real.smoothTransition u, t)) := by
  have hσ : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsub : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ univ ×ˢ Icc 0 1 := fun p hp => ⟨mem_univ _, hp.2⟩
  have hvert : ∀ v ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), (Ψ j (v, t)).vector.1 = 0 := by
    rintro v hv j t (rfl | rfl)
    · obtain ⟨k, -, e⟩ := (h v hv).vertical j false
      exact congrArg Prod.fst e
    · obtain ⟨k, -, e⟩ := (h v hv).vertical j true
      exact congrArg Prod.fst e
  choose η₀ hη₀ hη using fun j => exists_pos_forall_isBeside_tilt
    ((contMDiffOn_arcVelocity_family ((Bundle.contMDiff_proj _).comp_contMDiffOn
      (hΨ j))).continuousOn.mono hsub)
    ((hΨ j).continuousOn.mono hsub) ((hΨ j).continuousOn.mono hsub) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun p hp => isBeside_self.2 ((h p.1 hp.1).independent j p.2 hp.2))
    fun v hv t ht => hvert v hv j t ht
  obtain ⟨η₁, hη₁, hle⟩ := NormalBand.exists_pos_forall_le η₀ hη₀
  refine ⟨η₁, hη₁, fun η hη0 hηle => ⟨fun v hv j t ht => hη j η hη0 (hηle.trans (hle j)) v hv t ht,
    ?_⟩⟩
  have hint : ∀ i, ∀ v ∈ Icc (0 : ℝ) 1, ∀ t,
      thickeningModel.IsInteriorPoint (Φ i (v, t)).proj := fun i v hv t =>
    (thickeningModel.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ((h v hv).loop_interior i t)
        (mem_boundary_thickening.1 hb)
  obtain ⟨C, hC, hCg⟩ := OtherBridge.exists_germ_family Φ hΦ (fun v hv => (h v hv).loops) hint
  choose A hA hAc using fun j => exists_arcBand (hΨ j) (fun v hv => (h v hv).arc_interior j) hη0
  have hCf : ∀ u i t, coreFrame (C u i) t = Φ i (Real.smoothTransition u, t) := fun u i t => by
    rw [← (hCg u).2 i t]
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (C u i) (t, 0) :=
      ((hCg u).1.1 i).mdifferentiableAt (by simp)
    have e := bandWidth_eq (R := univ) (b := C u i) (t := t) (by simp) hd.mdifferentiableWithinAt
    rw [mfderivWithin_univ] at e
    exact Bundle.TotalSpace.ext rfl (heq_of_eq e)
  refine ⟨C, fun u j => A j u, ⟨hC, hA, fun u _ => isTangleGerm_of_coreFrame (hCg u).1
    (fun j => ?_) (fun j t ht => (hAc j u t (Ioo_subset_Icc_self ht)).2.1 ht) (fun j b s => ?_)
    ?_⟩, hCf, fun u j t ht => (hAc j u t ht).1⟩
  · exact (hA j).comp (f := fun p : ℝ × ℝ => (u, p))
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp⟩
  · have hb : endTime b = 0 ∨ endTime b = 1 := by cases b <;> simp [endTime]
    have e := (hAc j u (endTime b) (Canon.Skein.endTime_mem b)).2.2 hb
    exact (congrArg Prod.fst (e s)).trans (congrArg Prod.fst (e 0)).symm
  · have hu := h _ (hσ u)
    have hf : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
        coreFrame (A j u) t = tilt (endCut η t) (Ψ j (Real.smoothTransition u, t)) :=
      fun j t ht => (hAc j u t ht).1
    refine isTangleBand_reframe hu ?_ (fun i t => by rw [hCf]) (fun j => ?_)
      (fun j t ht => by rw [hf j t ht, tilt_proj]) (fun j t ht => ?_) fun j b => ?_
    · rw [show (fun i => coreFrame (C u i)) = fun i t => Φ i (Real.smoothTransition u, t) from
        funext₂ (hCf u)]
      exact hu.loops
    · exact (contMDiffOn_coreFrame (uniqueDiffOn_Icc zero_lt_one) (hA j)).comp
        (f := fun t : ℝ => (u, t)) (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
        fun t ht => ⟨mem_univ _, ht⟩
    · rw [hf j t ht]
      exact (hη j η hη0 (hηle.trans (hle j)) _ (hσ u) t ht).right
    · obtain ⟨k, hk, e⟩ := hu.vertical j b
      refine ⟨k, hk, ?_⟩
      rw [hf j _ (Canon.Skein.endTime_mem b), tilt_of_eq_zero _ (congrArg Prod.fst e), e]

end Links5

import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.BandTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedSurgerySublink
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.TubeGermGluing

/-!
# Surgery inside a bordism is symmetric

If a bordism is surgery on a link inside another one, then the other one is surgery on the new
cores inside the first, with their tubes conjugated to be oriented.

## Main results

* `Canon.Bordism.IsSurgeryAlong.isClosed_cores`
* `Canon.Bordism.IsSurgeryAlong.isLocalDiffeomorphAt`
* `Canon.Bordism.IsSurgeryAlong.symm`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Bordism.IsSurgeryAlong

open TubeGluing (lift basePoint preservesOrientationAt_lift exists_hasFDerivAt_lift
  exchangeCircles_solidTorusCoord isLocalDiffeomorph_solidTorusCoord)

variable {X Y : ClosedOrientedManifold 2} {W W' : Bordism X Y} {ι : Type*}
  {τ : ι → Circle × ℂ → W.carrier} {σ : ι → Circle × ℂ → W'.carrier}
  {ψ : W.carrier → W'.carrier}

/-- The cores of the tubes of a surgery inside a bordism form a closed set. -/
theorem isClosed_cores (h : W.IsSurgeryAlong W' τ σ ψ) :
    IsClosed (⋃ i, coreCircle (τ i)) :=
  have := h.gluing.link.finite
  isClosed_iUnion_of_finite fun i => (isCompact_range
    ((h.gluing.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed

private theorem notMem_cores (h : W.IsSurgeryAlong W' τ σ ψ) (i : ι) {q : Circle × ℂ}
    (hq : q.2 ≠ 0) : τ i q ∈ (⋃ j, coreCircle (τ j))ᶜ := fun hm => by
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  by_cases hij : i = j
  · exact (h.gluing.link.tube i).notMem hq (hij ▸ hj)
  · obtain ⟨z, hz⟩ := hj
    exact disjoint_left.1 (h.gluing.link.disjoint hij) (mem_range_self q) ⟨_, hz⟩

private theorem newTube_eq (h : W.IsSurgeryAlong W' τ σ ψ) (i : ι) {q : Circle × ℂ}
    (hq : q.2 ≠ 0) : σ i q = ψ (τ i (exchangeCircles q)) := by
  rw [h.gluing.gluing i (exchangeCircles q).1 _ (exchangeCircles_snd_ne_zero hq), Prod.mk.eta,
    exchangeCircles_exchangeCircles hq]

/-- Off the cores the gluing map of a surgery inside a bordism is a local diffeomorphism, at the
boundary too. -/
theorem isLocalDiffeomorphAt (h : W.IsSurgeryAlong W' τ σ ψ) {p : W.carrier}
    (hp : p ∈ (⋃ i, coreCircle (τ i))ᶜ) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ ψ p := by
  by_cases hb : (collarModel 2).IsBoundaryPoint p
  · rcases W.boundary_eq.subset hb with ⟨⟨x, a⟩, ha, rfl⟩ | ⟨⟨x, a⟩, ha, rfl⟩ <;>
      obtain rfl : a = 0 := ha
    · exact (W.isLocalDiffeomorph_inCollar _).of_comp_right
        ((W'.isLocalDiffeomorph_inCollar _).congr_of_eventuallyEq (h.comp_inCollar x))
    · exact (W.isLocalDiffeomorph_outCollar _).of_comp_right
        ((W'.isLocalDiffeomorph_outCollar _).congr_of_eventuallyEq (h.comp_outCollar x))
  · have hi : (collarModel 2).IsInteriorPoint p :=
      ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint p).2 hb
    have hi' : (collarModel 2).IsInteriorPoint (ψ p) := by
      refine ((collarModel 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hq => hb ?_
      have hin : ∀ w ∈ (collarModel 2).boundary W.carrier, w ∈ (⋃ i, coreCircle (τ i))ᶜ :=
        fun w hw hm => by
          obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hm
          exact disjoint_left.1 (collarModel 2).disjoint_interior_boundary
            (h.range_subset i (mem_range_self (z, 0))) hw
      rcases W'.boundary_eq.subset hq with ⟨⟨x, a⟩, ha, he⟩ | ⟨⟨x, a⟩, ha, he⟩ <;>
        obtain rfl : a = 0 := ha
      · have hw : W.inCollar (x, 0) ∈ (collarModel 2).boundary W.carrier :=
          W.boundary_eq ▸ Or.inl ⟨(x, 0), rfl, rfl⟩
        exact h.gluing.injOn (hin _ hw) hp ((h.comp_inCollar x).self_of_nhds.trans he) ▸ hw
      · have hw : W.outCollar (x, 0) ∈ (collarModel 2).boundary W.carrier :=
          W.boundary_eq ▸ Or.inr ⟨(x, 0), rfl, rfl⟩
        exact h.gluing.injOn (hin _ hw) hp ((h.comp_outCollar x).self_of_nhds.trans he) ▸ hw
    exact isLocalDiffeomorphAt_of_bijective_mfderiv_of_interior_image hi hi'
      (h.isClosed_cores.isOpen_compl.mem_nhds hp) h.gluing.contMDiffOn
      (PreservesOrientation.bijective (E := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        (F := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))
        (h.gluing.orientation p fun i hi' => hp (mem_iUnion.2 ⟨i, hi'⟩)))

/-- The conjugated new tubes are a framed link. -/
theorem isFramedLinkTubes_newTube (h : W.IsSurgeryAlong W' τ σ ψ) :
    IsFramedLinkTubes W'.orientation fun i => σ i ∘ discConj := by
  refine ⟨fun i => ?_, fun i j hij => ?_, h.gluing.link.finite⟩
  · rcases isOrientedTube_or_discConj (o := W'.orientation) (h.gluing.newTube_isOpenEmbedding i)
      (h.gluing.newTube_isLocalDiffeomorph i) (K := coreCircle (σ i)) rfl with hσ | hσ
    swap
    · rwa [coreCircle, hσ.range_core]
    exfalso
    have hv₀ : (⟨basePoint 1, basePoint 2⟩ : ℂ) ≠ 0 := by simp [basePoint, Complex.ext_iff]
    have hmem := h.notMem_cores i (q := solidTorusCoord basePoint) hv₀
    have hτ := h.gluing.link.tube i
    obtain ⟨D, hD, -⟩ := exists_hasFDerivAt_lift
    have h1 : PreservesOrientationAt (standardOrientation 3) W'.orientation
        (ψ ∘ (τ i ∘ solidTorusCoord)) basePoint :=
      PreservesOrientationAt.comp (h.gluing.orientation _
        fun j hj => hmem (mem_iUnion.2 ⟨j, hj⟩))
        (hτ.preservesOrientationAt_coord _)
        ((h.isLocalDiffeomorphAt hmem).mdifferentiableAt (by simp))
        (hτ.mdifferentiableAt_coord _)
    have h2 : PreservesOrientationAt (standardOrientation 3) (-W'.orientation)
        ((σ i ∘ solidTorusCoord) ∘ lift) basePoint :=
      PreservesOrientationAt.comp
        (preservesOrientationAt_neg_neg_iff.2 (hσ.preservesOrientationAt_coord _))
        preservesOrientationAt_lift (hσ.mdifferentiableAt_coord _)
        hD.differentiableAt.mdifferentiableAt
    refine h1.not_neg (h2.congr ?_)
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 3) | (⟨v 1, v 2⟩ : ℂ) ≠ 0} :=
      isOpen_ne.preimage (UnknotTube.contDiff_mk (UnknotTube.contDiff_coord 1)
        (UnknotTube.contDiff_coord 2)).continuous
    filter_upwards [hopen.mem_nhds hv₀] with v hv
    show ψ (τ i (solidTorusCoord v)) = σ i (solidTorusCoord (lift v))
    rw [← exchangeCircles_solidTorusCoord v hv]
    exact h.gluing.gluing i _ _ hv
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    change σ j (discConj q) = σ i (discConj p) at hq
    set p' := discConj p
    set q' := discConj q
    have hcore : ∀ (k l : ι) (r : Circle × ℂ), r.2 ≠ 0 → σ k r ∉ coreCircle (σ l) :=
      fun k l r hr hm => by
        rw [h.newTube_eq k hr] at hm
        exact h.gluing.image_compl.subset
          (mem_image_of_mem ψ (h.notMem_cores k (exchangeCircles_snd_ne_zero hr)))
          (mem_iUnion.2 ⟨l, hm⟩)
    have hmem : ∀ (k : ι) (r : Circle × ℂ), r.2 = 0 → σ k r ∈ coreCircle (σ k) :=
      fun k r hr => ⟨r.1, congrArg (σ k) (Prod.ext rfl hr.symm)⟩
    by_cases hp : p'.2 = 0
    · by_cases hq' : q'.2 = 0
      · exact disjoint_left.1 (h.gluing.newTube_disjoint hij) (hmem i p' hp)
          (hq ▸ hmem j q' hq')
      · exact hcore j i q' hq' (hq ▸ hmem i p' hp)
    · by_cases hq' : q'.2 = 0
      · exact hcore i j p' hp (hq ▸ hmem j q' hq')
      · rw [h.newTube_eq i hp, h.newTube_eq j hq'] at hq
        exact disjoint_left.1 (h.gluing.link.disjoint hij) (mem_range_self _)
          ⟨_, h.gluing.injOn (h.notMem_cores j (exchangeCircles_snd_ne_zero hq'))
            (h.notMem_cores i (exchangeCircles_snd_ne_zero hp)) hq⟩

/-- Surgery inside a bordism is undone by surgery on the new cores, with conjugated tubes. -/
theorem symm (h : W.IsSurgeryAlong W' τ σ ψ) :
    ∃ φ : W'.carrier → W.carrier,
      W'.IsSurgeryAlong W (fun i => σ i ∘ discConj) (fun i => τ i ∘ coreReversal) φ ∧
      ∀ p ∈ (⋃ i, coreCircle (τ i))ᶜ, φ (ψ p) = p := by
  by_cases hne : Nonempty W.carrier
  swap
  · have hW : IsEmpty W.carrier := not_nonempty_iff.1 hne
    have hι : IsEmpty ι := ⟨fun i => hW.false (τ i (1, 0))⟩
    have hW' : IsEmpty W'.carrier := ⟨fun y => by
      obtain ⟨p, -, -⟩ := h.gluing.image_compl.ge
        (show y ∈ (⋃ i, coreCircle (σ i))ᶜ by simp)
      exact hW.false p⟩
    refine ⟨isEmptyElim, ⟨⟨h.isFramedLinkTubes_newTube, isEmptyElim, isEmptyElim,
      fun i => isEmptyElim i, fun p => isEmptyElim p, fun p => isEmptyElim p,
      Subsingleton.elim _ _, fun p => isEmptyElim p, fun i => isEmptyElim i,
      fun p => isEmptyElim p⟩, isEmptyElim, isEmptyElim,
      fun x => isEmptyElim (W.inCollar (x, 0)), fun x => isEmptyElim (W.outCollar (x, 0))⟩,
      fun p => isEmptyElim p⟩
  set U : Set W.carrier := (⋃ i, coreCircle (τ i))ᶜ
  have hUo : IsOpen U := h.isClosed_cores.isOpen_compl
  set φ := invFunOn ψ U
  have hl : ∀ p ∈ U, φ (ψ p) = p := fun p hp => h.gluing.injOn.leftInvOn_invFunOn hp
  have hcoreσ : ⋃ i, coreCircle (σ i ∘ discConj) = ⋃ i, coreCircle (σ i) :=
    iUnion_congr fun i => congrArg range (funext fun z =>
      congrArg (σ i) (Prod.ext rfl (map_zero Complex.conjCLE)))
  have hcoreτ : ⋃ i, coreCircle (τ i ∘ coreReversal) = ⋃ i, coreCircle (τ i) := by
    refine iUnion_congr fun i => Subset.antisymm (range_subset_iff.2 fun z => ⟨z⁻¹, rfl⟩)
      (range_subset_iff.2 fun z => ⟨z⁻¹, ?_⟩)
    simp [coreReversal]
  have himg : ∀ y ∈ (⋃ i, coreCircle (σ i ∘ discConj))ᶜ, ∃ p ∈ U, ψ p = y := fun y hy =>
    h.gluing.image_compl.ge (hcoreσ ▸ hy)
  have hd : ∀ p ∈ U,
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ φ (ψ p) ∧
        PreservesOrientationAt W'.orientation W.orientation φ (ψ p) := fun p hp => by
    have he : φ ∘ ψ =ᶠ[𝓝 p] id := by
      filter_upwards [hUo.mem_nhds hp] with w hw using hl w hw
    have hdp := h.isLocalDiffeomorphAt hp
    have hdi : IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ φ (ψ p) :=
      hdp.of_comp_right
        (((Diffeomorph.refl (collarModel 2) W.carrier ∞).isLocalDiffeomorph p).congr_of_eventuallyEq
          he)
    exact ⟨hdi, PreservesOrientationAt.of_comp_right
      (h.gluing.orientation p fun i hi => hp (mem_iUnion.2 ⟨i, hi⟩))
      ((preservesOrientationAt_id p).congr he)
      (hdi.mdifferentiableAt (by simp)) (hdp.mdifferentiableAt (by simp))⟩
  refine ⟨φ, ⟨⟨h.isFramedLinkTubes_newTube, fun i => ?_, fun i q => ?_, fun i j hij => ?_,
    fun y hy => ?_, fun y hy y' hy' e => ?_, ?_, fun y hy => ?_, fun i z x hx => ?_,
    fun y hy _ => ?_⟩, fun i => (range_comp_subset_range _ _).trans (h.range_newTube_subset i),
    fun i => (range_comp_subset_range _ _).trans (h.range_subset i), fun x => ?_, fun x => ?_⟩,
    hl⟩
  · exact (h.gluing.link.tube i).isOpenEmbedding.comp
      coreReversalDiffeo.toHomeomorph.isOpenEmbedding
  · exact (coreReversalDiffeo.isLocalDiffeomorph q).comp _ _
      ((h.gluing.link.tube i).isLocalDiffeomorph _)
  · exact disjoint_left.2 fun _ ⟨z, hz⟩ ⟨w, hw⟩ => disjoint_left.1 (h.gluing.link.disjoint hij)
      ⟨_, hz⟩ ⟨_, hw⟩
  · obtain ⟨p, hp, rfl⟩ := himg y hy
    exact (hd p hp).1.contMDiffAt.contMDiffWithinAt
  · obtain ⟨p, hp, rfl⟩ := himg y hy
    obtain ⟨p', hp', rfl⟩ := himg y' hy'
    rw [hl p hp, hl p' hp'] at e
    rw [e]
  · rw [hcoreσ, hcoreτ, ← h.gluing.image_compl, image_image]
    exact (image_congr hl).trans (image_id' U)
  · obtain ⟨p, hp, rfl⟩ := himg y fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hy i hi
    exact (hd p hp).2
  · have hq : (discConj (z, x)).2 ≠ 0 := (map_ne_zero_iff _ Complex.conjCLE.injective).2 hx
    show φ (σ i (discConj (z, x))) = τ i (coreReversal (exchangeCircles (z, x)))
    rw [h.newTube_eq i hq, hl _ (h.notMem_cores i (exchangeCircles_snd_ne_zero hq))]
    refine congrArg (τ i) (Prod.ext (Circle.ext ?_) ?_)
    · show (Circle.exp (Complex.conjCLE x).arg : ℂ) = ((Circle.exp x.arg)⁻¹ : Circle)
      rw [Circle.coe_inv_eq_conj, Complex.conjCLE_apply, coe_exp_arg_eq_div (by simpa using hx),
        coe_exp_arg_eq_div hx, map_div₀, Complex.norm_conj, Complex.conj_ofReal]
    · show (‖Complex.conjCLE x‖ : ℂ) * (z : ℂ) = (‖x‖ : ℂ) * z
      simp
  · obtain ⟨p, hp, rfl⟩ := himg y fun hm => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      exact hy i hi
    obtain ⟨Φ, hΦp, hΦ⟩ := (hd p hp).1
    rw [Filter.map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦp) hΦ), hΦ hΦp]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hΦp).ge
  · have hx : W.inCollar (x, 0) ∈ U := fun hm => by
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (collarModel 2).disjoint_interior_boundary
        (h.range_subset i ⟨_, hz⟩) (W.boundary_eq ▸ Or.inl ⟨(x, 0), rfl, rfl⟩)
    filter_upwards [h.comp_inCollar x,
      W.isOpenEmbedding_inCollar.continuous.continuousAt (hUo.mem_nhds hx)] with q hq hqU
    show φ (W'.inCollar q) = W.inCollar q
    rw [← hq]
    exact hl _ hqU
  · have hx : W.outCollar (x, 0) ∈ U := fun hm => by
      obtain ⟨i, z, hz⟩ := mem_iUnion.1 hm
      exact disjoint_left.1 (collarModel 2).disjoint_interior_boundary
        (h.range_subset i ⟨_, hz⟩) (W.boundary_eq ▸ Or.inr ⟨(x, 0), rfl, rfl⟩)
    filter_upwards [h.comp_outCollar x,
      W.isOpenEmbedding_outCollar.continuous.continuousAt (hUo.mem_nhds hx)] with q hq hqU
    show φ (W'.outCollar q) = W.outCollar q
    rw [← hq]
    exact hl _ hqU

end Canon.Bordism.IsSurgeryAlong

end

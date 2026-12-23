import Canon.Other.Proofs.Lemmas.Manifold.Interior.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.SplitEquivOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MarkedDomain.Outside
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation

/-!
# Surgery steps between marked closed manifolds

A surgery step off a mark read backwards is one. After shrinking and reflecting, its tubes lie
outside the mark, so between the bordisms which the marks leave it is surgery on a framed link in
the interior, relative to the collar.

## Main results

* `Canon.Manifold.CollaredDomain.IsSurgeryStep.symm`
* `Canon.Manifold.CollaredDomain.IsSurgeryStep.exists_isSurgeryAlong`
-/

noncomputable section

open Set Filter Function Topology Module
open scoped Manifold ContDiff

namespace Canon

open SolidTorus (coverManifoldOrientation)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {o : ManifoldOrientation (𝓡 3) M} {τ : Fin n → ℝ × ℂ → M}

namespace IsTubeSystem

omit [IsManifold (𝓡 3) ∞ M] in
/-- A periodic tube read on the solid torus is an open embedding. -/
theorem isOpenEmbedding_onSolidTorus (h : IsTubeSystem τ) (i : Fin n) :
    IsOpenEmbedding (Link.onSolidTorus (τ i)) :=
  (h.isLocalDiffeomorph_onSolidTorus i).isOpenEmbedding (h.injective_onSolidTorus i)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The cores of tubes read on the solid torus are the cores. -/
theorem iUnion_coreCircle_onSolidTorus (h : IsTubeSystem τ) :
    ⋃ i, coreCircle (Link.onSolidTorus (τ i)) = tubeCores τ :=
  iUnion_congr fun i => Subset.antisymm (range_subset_iff.2 fun _ => ⟨_, rfl⟩)
    (range_subset_iff.2 fun t =>
      ⟨(Link.tubeCover (t, 0)).1, Link.onSolidTorus_tubeCover (h.periodic i) (t, 0)⟩)

/-- A positive tube read on the solid torus is an oriented tube. -/
theorem isOrientedTube_onSolidTorus (h : IsTubeSystem τ) {i : Fin n}
    (hp : ∀ p, PreservesOrientationAt coverManifoldOrientation o (τ i) p) :
    IsOrientedTube o (coreCircle (Link.onSolidTorus (τ i))) (Link.onSolidTorus (τ i)) := by
  refine IsOrientedTube.of_preservesOrientationAt (h.isOpenEmbedding_onSolidTorus i)
    (h.isLocalDiffeomorph_onSolidTorus i) rfl fun v => ?_
  have hS : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v :=
    (UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ)
      |>.differentiableAt.mdifferentiableAt
  have hc := SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
    (x := UnknotTube.splitEquiv v)
  have hl := (h.isLocalDiffeomorph_onSolidTorus i
    (SolidTorus.cover (UnknotTube.splitEquiv v))).mdifferentiableAt (by simp)
  have hs : PreservesOrientationAt (standardOrientation 3) coverManifoldOrientation
      UnknotTube.splitEquiv v := by
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv v =
      (UnknotTube.splitEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ) from
      mfderiv_eq_fderiv.trans UnknotTube.splitEquiv.fderiv]
    exact SolidTorus.preservesOrientation_splitEquiv
  exact PreservesOrientationAt.comp (g := Link.onSolidTorus (τ i) ∘ SolidTorus.cover)
    (f := UnknotTube.splitEquiv)
    (PreservesOrientationAt.comp (h.isOrientationPreserving_onSolidTorus hp _)
      (o := coverManifoldOrientation) (SolidTorus.preserves_orientation_cover _) hl hc)
    hs (hl.comp _ hc) hS

end IsTubeSystem

namespace Manifold.CollaredDomain

variable {S : ClosedOrientedManifold 2} {D : CollaredDomain 2 S.carrier}
  {C C' : ClosedOrientedManifold 3} {f : EuclideanSpace ℝ (Fin 3) → C.carrier}
  {f' : EuclideanSpace ℝ (Fin 3) → C'.carrier}
  {x x' : Bordism (ClosedOrientedManifold.empty 2) S} {j : x.carrier → C.carrier}
  {j' : x'.carrier → C'.carrier}

namespace IsPlacement

/-- Placed points near a point of the domain are off a closed set missing its image. -/
theorem eventually_notMem (hf : D.IsPlacement C f) {A : Set C.carrier} (hA : IsClosed A)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ D.carrier) (hvA : f v ∉ A) :
    ∀ᶠ w in 𝓝 v, f w ∉ A := by
  obtain ⟨V, -, hDV, -, hloc⟩ := hf
  exact (hloc v (hDV hv)).1.contMDiffAt.continuousAt.eventually (hA.isOpen_compl.mem_nhds hvA)

end IsPlacement

namespace IsOutside

/-- The collar at height zero goes to the marked boundary. -/
theorem apply_outCollar_zero (hx : D.IsOutside x C f j) (y : S.carrier) :
    j (x.outCollar (y, 0)) = f (D.collarMap (y, 0)) := by
  have h := (hx.comp_outCollar y).self_of_nhds
  simpa [halfLineCoord_zero] using h

/-- Interior points go off the mark. -/
theorem notMem_image (hx : D.IsOutside x C f j) {z : x.carrier}
    (hz : (collarModel 2).IsInteriorPoint z) : j z ∉ f '' D.carrier := by
  rintro ⟨v, hv, e⟩
  by_cases hb : v ∈ D.collarMap '' {p | p.2 = 0}
  · obtain ⟨⟨y, s⟩, (rfl : s = 0), rfl⟩ := hb
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).1 hz ?_
    show z ∈ (collarModel 2).boundary x.carrier
    rw [x.boundary_eq]
    exact .inr ⟨(y, 0), rfl, hx.injective ((hx.apply_outCollar_zero y).trans e)⟩
  · exact (hx.range_eq.subset (mem_range_self z)) ⟨v, ⟨hv, hb⟩, e⟩

/-- Points off the mark come from interior points. -/
theorem isInteriorPoint_of_notMem (hx : D.IsOutside x C f j) {z : x.carrier}
    (hz : j z ∉ f '' D.carrier) : (collarModel 2).IsInteriorPoint z := by
  refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint z).2 fun hb => hz ?_
  rcases x.boundary_eq.subset hb with ⟨p, -⟩ | ⟨⟨y, s⟩, (rfl : s = 0), rfl⟩
  · exact isEmptyElim p.1
  · exact ⟨_, (D.mem_carrier_iff (y, 0)).2 le_rfl, (hx.apply_outCollar_zero y).symm⟩

/-- In the interior the identification is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt (hx : D.IsOutside x C f j) {z : x.carrier}
    (hz : (collarModel 2).IsInteriorPoint z) :
    IsLocalDiffeomorphAt (collarModel 2) (𝓡 3) ∞ j z := by
  have h := PreservesOrientation.bijective (hx.isOrientationPreserving z)
  exact isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint hz univ_mem
    hx.contMDiff.contMDiffOn h

/-- Off the mark every point comes from the bordism. -/
theorem mem_range_of_notMem (hx : D.IsOutside x C f j) {p : C.carrier} (hp : p ∉ f '' D.carrier) :
    p ∈ range j :=
  hx.range_eq ▸ fun ⟨v, hv, e⟩ => hp ⟨v, hv.1, e⟩

variable [Nonempty x.carrier]

/-- Off the mark the inverse of the identification is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_invFun (hx : D.IsOutside x C f j) {p : C.carrier}
    (hp : p ∉ f '' D.carrier) :
    IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ (invFun j) p := by
  obtain ⟨z, rfl⟩ := hx.mem_range_of_notMem hp
  exact (hx.isLocalDiffeomorphAt (hx.isInteriorPoint_of_notMem hp)).of_comp_right
    (((Diffeomorph.refl (collarModel 2) x.carrier ∞).isLocalDiffeomorph z).congr_of_eventuallyEq
      (.of_forall fun w => leftInverse_invFun hx.injective w))

/-- Off the mark the inverse of the identification preserves orientation. -/
theorem preservesOrientationAt_invFun (hx : D.IsOutside x C f j) {p : C.carrier}
    (hp : p ∉ f '' D.carrier) :
    PreservesOrientationAt C.orientation x.orientation (invFun j) p := by
  obtain ⟨z, rfl⟩ := hx.mem_range_of_notMem hp
  exact PreservesOrientationAt.of_comp_right (f := j) (hx.isOrientationPreserving z)
    ((preservesOrientationAt_id _).congr
      (.of_forall fun w => leftInverse_invFun hx.injective w))
    ((hx.isLocalDiffeomorphAt_invFun hp).mdifferentiableAt (by simp))
    (hx.contMDiff.mdifferentiableAt (by simp))

omit [Nonempty x.carrier] in
/-- A tube off the mark is a tube in the interior of the bordism. -/
theorem exists_lift_tube (hx : D.IsOutside x C f j) {T : Circle × ℂ → C.carrier}
    (hT : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ T) (hinj : Injective T)
    (hU : range T ⊆ (f '' D.carrier)ᶜ) :
    ∃ T' : Circle × ℂ → x.carrier, j ∘ T' = T ∧ IsOpenEmbedding T' ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ T' ∧
      range T' ⊆ (collarModel 2).interior x.carrier ∧
      (IsOrientedTube C.orientation (coreCircle T) T →
        IsOrientedTube x.orientation (coreCircle T') T') := by
  obtain ⟨z₀, -⟩ := hx.mem_range_of_notMem (hU (mem_range_self (1, 0)))
  have : Nonempty x.carrier := ⟨z₀⟩
  have hr : ∀ p, j (invFun j (T p)) = T p := fun p =>
    invFun_eq (hx.mem_range_of_notMem (hU (mem_range_self p)))
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (collarModel 2) ∞ (invFun j ∘ T) := fun p =>
    (hT p).comp _ _ (hx.isLocalDiffeomorphAt_invFun (hU (mem_range_self p)))
  have hinjU : InjOn (invFun j) (f '' D.carrier)ᶜ := fun a ha b hb e => by
    rw [← invFun_eq (hx.mem_range_of_notMem ha), e, invFun_eq (hx.mem_range_of_notMem hb)]
  refine ⟨invFun j ∘ T, funext hr, hl.isOpenEmbedding fun p q e => hinj ?_, hl,
    range_subset_iff.2 fun p => hx.isInteriorPoint_of_notMem ?_,
    fun h => h.comp_of_range_subset hU hinjU (fun p hp => hx.isLocalDiffeomorphAt_invFun hp)
      fun p hp => hx.preservesOrientationAt_invFun hp⟩
  · rw [← hr p, ← hr q]
    exact congrArg j e
  · rw [comp_apply, hr p]
    exact hU (mem_range_self p)

end IsOutside

namespace IsSurgeryStep

/-- The surgery map of a step carries a marked point to the new mark. -/
theorem apply_eq {ψ : C.carrier → C'.carrier} (h : ψ ∘ f =ᶠ[𝓝ˢ D.carrier] f')
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ D.carrier) : ψ (f v) = f' v :=
  (h.filter_mono (nhds_le_nhdsSet hv)).self_of_nhds

/-- A surgery step read backwards is one. -/
protected theorem symm [Nonempty C.carrier] (hf : D.IsPlacement C f)
    (h : D.IsSurgeryStep C C' f f') : D.IsSurgeryStep C' C f' f := by
  obtain ⟨n, τ, σ, ψ, hex, hd, heq⟩ := h
  refine ⟨n, σ, τ, _, hex.symm, ?_, ?_⟩
  · rw [disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ hm
    exact hex.notMem_tubeCores (disjoint_left.1 hd ⟨v, hv, rfl⟩) (apply_eq heq hv ▸ hm)
  · refine eventually_nhdsSet_iff_forall.2 fun v hv => ?_
    filter_upwards [heq.filter_mono (nhds_le_nhdsSet hv),
      hf.eventually_notMem hex.source_tubes.isCompact_tubeCores.isClosed hv
        (disjoint_left.1 hd ⟨v, hv, rfl⟩)] with w hw hoff
    show invFunOn ψ (tubeCores τ)ᶜ (f' w) = f w
    rw [← hw]
    exact hex.injOn.leftInvOn_invFunOn hoff

/-- The exchange of circles read through the covers. -/
theorem exchangeCircles_gluing {n : ℕ} {τ : Fin n → ℝ × ℂ → C.carrier}
    {σ : Fin n → ℝ × ℂ → C'.carrier} {ψ : C.carrier → C'.carrier}
    (hex : IsSurgeryExchange C.orientation C'.orientation τ σ ψ) (i : Fin n) (z : Circle) {w : ℂ}
    (hw : w ≠ 0) :
    ψ (Link.onSolidTorus (τ i) (z, w)) = Link.onSolidTorus (σ i) (exchangeCircles (z, w)) := by
  have hu : ∀ a : Circle, unitPoint (Complex.arg a / (2 * Real.pi)) = a := fun a => by
    rw [unitPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]
  have h := hex.exchange i (Complex.arg (Circle.exp w.arg : ℂ) / (2 * Real.pi))
    (Complex.arg z / (2 * Real.pi)) ‖w‖ (norm_pos_iff.2 hw)
  rw [hu, hu, Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I] at h
  rw [Link.onSolidTorus, Link.onSolidTorus, exchangeCircles]
  simpa [Circle.coe_exp] using h.symm

/-- Between the bordisms which the marks leave a surgery step is surgery on a framed link in the
interior, relative to the collar. -/
theorem exists_isSurgeryAlong (hf : D.IsPlacement C f)
    (hx : D.IsOutside x C f j) (hx' : D.IsOutside x' C' f' j')
    (h : D.IsSurgeryStep C C' f f') :
    ∃ (n : ℕ) (τ : Fin n → Circle × ℂ → x.carrier) (σ : Fin n → Circle × ℂ → x'.carrier)
      (ψ : x.carrier → x'.carrier), x.IsSurgeryAlong x' τ σ ψ := by
  obtain ⟨n, τ₀, σ₀, ψ, hex₀, hd₀, heq⟩ := h
  -- shrink the tubes off the mark, and make them positive
  obtain ⟨δ, hδ, hδU⟩ := hex₀.source_tubes.exists_shrink_subset hf.isClosed_image.isOpen_compl
    fun p hp hc => disjoint_left.1 hd₀ hc hp
  obtain ⟨τ, σ, hex, hpos, -, hτ₁, -⟩ := (hex₀.shrink hδ).exists_positive
  have hU : ∀ i p, τ i p ∉ f '' D.carrier := fun i p => by
    obtain ⟨q, hq⟩ := hτ₁ i p
    exact hq ▸ hδU i q
  have hd : ∀ v ∈ D.carrier, f v ∉ tubeCores τ := fun v hv hm => by
    obtain ⟨i, t, e⟩ := mem_iUnion.1 hm
    exact hU i (t, 0) ⟨v, hv, e.symm⟩
  have hU' : ∀ i p, σ i p ∉ f' '' D.carrier := fun i p ⟨v, hv, e⟩ => by
    rw [← apply_eq heq hv] at e
    by_cases hp : p.2 = 0
    · exact hex.notMem_tubeCores (hd v hv) (e ▸ hex.target_tubes.mem_tubeCores_iff.2 hp)
    · obtain ⟨q, hq, hqe⟩ := hex.exists_eq i hp
      exact hU i q ⟨v, hv, hex.injOn (hd v hv)
        (fun hm => hq (hex.source_tubes.mem_tubeCores_iff.1 hm)) (e.trans hqe)⟩
  -- the tubes in the bordisms
  choose T hTj _hTe _hTl hTint hTor using fun i => hx.exists_lift_tube
    (hex.source_tubes.isLocalDiffeomorph_onSolidTorus i)
    (hex.source_tubes.injective_onSolidTorus i) (range_subset_iff.2 fun p => hU i _)
  choose Sg hSj hSe hSl hSint _hSor using fun i => hx'.exists_lift_tube
    (hex.target_tubes.isLocalDiffeomorph_onSolidTorus i)
    (hex.target_tubes.injective_onSolidTorus i) (range_subset_iff.2 fun p => hU' i _)
  have hcore : ∀ z, (z ∈ ⋃ i, coreCircle (T i)) ↔ j z ∈ tubeCores τ := fun z => by
    rw [← hex.source_tubes.iUnion_coreCircle_onSolidTorus]
    simp only [mem_iUnion, coreCircle, mem_range, ← hTj, comp_apply, hx.injective.eq_iff]
  have hcore' : ∀ z, (z ∈ ⋃ i, coreCircle (Sg i)) ↔ j' z ∈ tubeCores σ := fun z => by
    rw [← hex.target_tubes.iUnion_coreCircle_onSolidTorus]
    simp only [mem_iUnion, coreCircle, mem_range, ← hSj, comp_apply, hx'.injective.eq_iff]
  -- the gluing map
  have hchoice : ∀ z, ∃ w, j z ∉ tubeCores τ → j' w = ψ (j z) := fun z => by
    by_cases hz : j z ∈ tubeCores τ
    · obtain ⟨i, -⟩ := mem_iUnion.1 hz
      exact ⟨Sg i (1, 0), fun h => absurd hz h⟩
    · have : ψ (j z) ∈ range j' := by
        rw [hx'.range_eq]
        rintro ⟨v, hv, e⟩
        rw [← apply_eq heq hv.1] at e
        exact hx.range_eq.subset (mem_range_self z) ⟨v, hv, hex.injOn (hd v hv.1) hz e⟩
      exact ⟨this.choose, fun _ => this.choose_spec⟩
  choose Ψ hΨ using hchoice
  have hopen : IsOpen {z | j z ∉ tubeCores τ} :=
    hex.source_tubes.isOpen_compl_tubeCores.preimage hx.contMDiff.continuous
  have hj' : IsEmbedding j' :=
    (hx'.contMDiff.continuous.isClosedEmbedding hx'.injective).isEmbedding
  have hcont : ∀ z, j z ∉ tubeCores τ → ContinuousAt Ψ z := fun z hz => by
    refine hj'.continuousAt_iff.2 ?_
    refine ((hex.isLocalDiffeomorphAt _ hz).contMDiffAt.continuousAt.comp
      hx.contMDiff.continuous.continuousAt).congr ?_
    filter_upwards [hopen.mem_nhds hz] with w hw
    exact (hΨ w hw).symm
  have hnear : ∀ y, Ψ ∘ x.outCollar =ᶠ[𝓝 (y, 0)] x'.outCollar := fun y => by
    have hv : D.collarMap (y, 0) ∈ D.carrier := (D.mem_carrier_iff _).2 le_rfl
    have ht : Tendsto (fun p : S.Collar => D.collarMap (p.1, -halfLineCoord p.2)) (𝓝 (y, 0))
        (𝓝 (D.collarMap (y, 0))) :=
      (D.isLocalDiffeomorph_collarMap.contMDiff.continuous.comp (continuous_fst.prodMk
        (continuous_halfLineCoord.comp continuous_snd).neg)).tendsto' _ _
          (by simp [halfLineCoord_zero])
    filter_upwards [hx.comp_outCollar y, hx'.comp_outCollar y,
      ht.eventually (heq.filter_mono (nhds_le_nhdsSet hv)),
      ht.eventually (hf.eventually_notMem hex.source_tubes.isCompact_tubeCores.isClosed hv
        (hd _ hv))] with p h₁ h₂ h₃ h₄
    simp only [comp_apply] at h₁ h₂ h₃ ⊢
    refine hx'.injective ?_
    rw [hΨ _ (by rwa [h₁]), h₁, h₃, h₂]
  have hzero : ∀ y, j (x.outCollar (y, 0)) ∉ tubeCores τ := fun y => by
    rw [hx.apply_outCollar_zero]
    exact hd _ ((D.mem_carrier_iff _).2 le_rfl)
  have hloc : ∀ z, j z ∉ tubeCores τ →
      IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ Ψ z := fun z hz => by
    rcases (collarModel 2).isInteriorPoint_or_isBoundaryPoint z with hi | hb
    · have hi' : (collarModel 2).IsInteriorPoint (Ψ z) := hx'.isInteriorPoint_of_notMem <| by
        rw [hΨ z hz]
        rintro ⟨v, hv, e⟩
        rw [← apply_eq heq hv] at e
        exact hx.notMem_image hi ⟨v, hv, hex.injOn (hd v hv) hz e⟩
      refine (hx'.isLocalDiffeomorphAt hi').of_comp (hcont z hz) ?_
      refine ((hx.isLocalDiffeomorphAt hi).comp _ _
        (hex.isLocalDiffeomorphAt _ hz)).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact hΨ w hw
    · rcases x.boundary_eq.subset hb with ⟨p, -⟩ | ⟨⟨y, s⟩, (rfl : s = 0), rfl⟩
      · exact isEmptyElim p.1
      · exact (x.isLocalDiffeomorph_outCollar _).of_comp_right
          ((x'.isLocalDiffeomorph_outCollar _).congr_of_eventuallyEq (hnear y))
  refine ⟨n, T, Sg, Ψ, ⟨?_, hTint, hSint, fun p => isEmptyElim p, hnear⟩⟩
  refine
    { link := ⟨fun i => hTor i (hex.source_tubes.isOrientedTube_onSolidTorus (hpos i)),
        fun a b hab => disjoint_left.2 ?_, inferInstance⟩
      newTube_isOpenEmbedding := hSe
      newTube_isLocalDiffeomorph := hSl
      newTube_disjoint := fun a b hab => disjoint_left.2 ?_
      contMDiffOn := fun z hz =>
        (hloc z fun h => hz ((hcore z).2 h)).contMDiffAt.contMDiffWithinAt
      injOn := fun a ha b hb e => ?_
      image_compl := ?_
      orientation := fun p hp => ?_
      gluing := fun i z w hw => ?_
      nhds_le_map := fun p hp _ => ?_ }
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have e := congrArg j hq
    rw [show j (T b q) = _ from congrFun (hTj b) q, show j (T a p) = _ from congrFun (hTj a) p] at e
    exact hab (hex.source_tubes.eq_imp b a _ _ e).1.symm
  · rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    have e := congrArg j' hq
    rw [show j' (Sg b (q, 0)) = _ from congrFun (hSj b) _,
      show j' (Sg a (p, 0)) = _ from congrFun (hSj a) _] at e
    exact hab (hex.target_tubes.eq_imp b a _ _ e).1.symm
  · have ha' : j a ∉ tubeCores τ := fun h => ha ((hcore a).2 h)
    have hb' : j b ∉ tubeCores τ := fun h => hb ((hcore b).2 h)
    refine hx.injective (hex.injOn ha' hb' ?_)
    rw [← hΨ a ha', ← hΨ b hb', e]
  · ext w
    rw [mem_compl_iff, hcore']
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz' : j z ∉ tubeCores τ := fun h => hz ((hcore z).2 h)
      rw [hΨ z hz']
      exact hex.notMem_tubeCores hz'
    · intro hw
      obtain ⟨q, hq, hqe⟩ := hex.image_compl.ge hw
      obtain ⟨z, rfl⟩ : q ∈ range j := by
        rw [hx.range_eq]
        rintro ⟨v, hv, rfl⟩
        exact hx'.range_eq.subset (mem_range_self w) ⟨v, hv, (apply_eq heq hv.1).symm.trans hqe⟩
      exact ⟨z, fun h => hq ((hcore z).1 h), hx'.injective ((hΨ z hq).trans hqe)⟩
  · have hp' : j p ∉ tubeCores τ := fun h => (mem_iUnion.1 ((hcore p).2 h)).elim hp
    refine PreservesOrientationAt.of_comp_left (g := j') (hx'.isOrientationPreserving _)
      (((hex.preservesOrientationAt hp').comp (hx.isOrientationPreserving p)
        ((hex.isLocalDiffeomorphAt _ hp').mdifferentiableAt (by simp))
        (hx.contMDiff.mdifferentiableAt (by simp))).congr ?_)
      (hx'.contMDiff.mdifferentiableAt (by simp)) ((hloc p hp').mdifferentiableAt (by simp))
    filter_upwards [hopen.mem_nhds hp'] with w hw
    exact hΨ w hw
  · have hTz : j (T i (z, w)) = Link.onSolidTorus (τ i) (z, w) := congrFun (hTj i) _
    refine hx'.injective ?_
    rw [hΨ _ (by rw [hTz]; exact fun h => hw (hex.source_tubes.mem_tubeCores_iff.1 h)), hTz,
      exchangeCircles_gluing hex i z hw]
    exact (congrFun (hSj i) _).symm
  · obtain ⟨Φ, hm, he⟩ := hloc p fun h => (mem_iUnion.1 ((hcore p).2 h)).elim hp
    rw [he hm, Filter.map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hm))]
    exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hm).ge

end IsSurgeryStep

end Manifold.CollaredDomain

end Canon

/-
Fillings of the unit ball and lasagna diagrams.
-/
import Canon.Lasagna.Transport
import Canon.Lemmas.Lasagna.Transport.Pushforward
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Models.LasagnaBall.Inclusion
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Fillings of the unit ball and lasagna diagrams

Let `W` be the closed unit ball with inclusion `j` and let the link `bd` in its boundary
correspond to the link `T` of the sphere.  Then `j` carries every filling of `(W, bd)` to a
diagram with output `T`, and every such diagram is the image of a filling.

## Main results

* `Lasagna.IsUnitBall.exists_diagram`: from a filling to a diagram.
* `Lasagna.IsUnitBall.exists_filling`: from a diagram to a filling.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Bundle

noncomputable section

namespace Lasagna

variable {W : Type} [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {j : W → EuclideanSpace ℝ (Fin 4)} {bd : OrientedFramedLink (𝓡∂ 4) W}
  {K : OrientedFramedLink (𝓡 4) (EuclideanSpace ℝ (Fin 4))} {T : SphereLink}
  {ι : Type} [Finite ι] {L : ι → SphereLink}

namespace IsUnitBall

omit [T2Space W] in
theorem injective_tangentMap (hj : IsUnitBall o j) : Injective (tangentMap (𝓡∂ 4) (𝓡 4) j) := by
  rintro ⟨x, a⟩ ⟨y, b⟩ h
  obtain rfl : x = y := hj.injective (congrArg TotalSpace.proj h)
  exact congrArg (fun c => (⟨x, c⟩ : TangentBundle (𝓡∂ 4) W))
    ((hj.bijective_mfderiv x).1 (eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp h).2))

omit [T2Space W] in
theorem tangentMap_tangentMapWithin_inv (hj : IsUnitBall o j)
    {v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (hv : v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    tangentMap (𝓡∂ 4) (𝓡 4) j (tangentMapWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1) v) = v := by
  obtain ⟨z, u⟩ := v
  obtain ⟨x, rfl⟩ : z ∈ range j := hj.range_eq.symm ▸ hv
  obtain ⟨y, b, hy⟩ : ∃ y b, tangentMapWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1)
      (⟨j x, u⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = ⟨y, b⟩ := ⟨_, _, rfl⟩
  obtain rfl : hj.inv (j x) = y := congrArg TotalSpace.proj hy
  have hb : mfderivWithin (𝓡 4) (𝓡∂ 4) hj.inv (closedBall 0 1) (j x) u = b :=
    eq_of_heq ((TotalSpace.mk.injEq _ _ _ _).mp hy).2
  rw [hy, ← hb]
  simp only [tangentMap]
  have key : ∀ (q : W) (c : EuclideanSpace ℝ (Fin 4)), q = x →
      mfderiv (𝓡∂ 4) (𝓡 4) j x c = u → (⟨j q, mfderiv (𝓡∂ 4) (𝓡 4) j q c⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = ⟨j x, u⟩ := by
    rintro q c rfl h
    rw [h]
  exact key _ _ (hj.inv_apply x) (hj.mfderiv_mfderivWithin_inv x u)

omit [T2Space W] in
theorem image_boundary_carrier (hbd : bd.IsMappedTo j K)
    (hT : T.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K) :
    j '' bd.carrier = Subtype.val '' T.carrier := by
  have h := congrArg (TotalSpace.proj '' ·) (hbd.1.trans hT.1.symm)
  simp only [OrientedFramedLink.carrier, image_image] at h ⊢
  exact h

omit [T2Space W] in
/-- The vectors of `W` that correspond to vectors of the sphere are tangent to the boundary. -/
theorem mem_boundaryTangentSpace (hj : IsUnitBall o j) {w : TangentBundle (𝓡∂ 4) W}
    {v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (q : EuclideanSpace ℝ (Fin 4))) v = tangentMap (𝓡∂ 4) (𝓡 4) j w) :
    w.2 ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) w.1 := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → W := fun p => hj.inv p
  have hjq : ∀ p, j (q p) = p := fun p => hj.apply_inv (sphere_subset_closedBall p.2)
  have hq : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ q :=
    hj.contMDiffOn_inv.comp_contMDiff contMDiff_coe_sphere fun p => sphere_subset_closedBall p.2
  obtain rfl : tangentMap (𝓡 3) (𝓡∂ 4) q v = w := hj.injective_tangentMap <| by
    rw [← h, ← tangentMap_comp_at v (hj.contMDiff.mdifferentiableAt (by simp))
      (hq.mdifferentiableAt (by simp))]
    exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 4) f v) (funext hjq)
  exact FurtherNotions.BoundaryTangent.mfderiv_mem_of_boundaryless Filter.univ_mem hq.contMDiffOn
    (fun p _ => (hj.isBoundaryPoint_iff _).2 (by rw [hjq]; exact norm_eq_of_mem_sphere p)) v.2

/-- **From a filling to a diagram.** -/
theorem exists_diagram (hj : IsUnitBall o j) (hbd : bd.IsMappedTo j K)
    (hT : T.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K) (F : Filling o bd L) :
    ∃ D : Diagram L T, IsImageUnder j F.ball F.surface D.ball D.surface := by
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := F.surface.exists_image uniqueMDiffOn_univ (subset_univ _)
    hj.contMDiff.contMDiffOn hj.injective.injOn
    fun x _ => by rw [mfderivWithin_univ]; exact (hj.bijective_mfderiv x).1
  rw [tangentMapWithin_univ] at hSf hSn
  choose b hb using fun i => (F.ball i).exists_image (o' := Manifold.Orientation.euclidean 4)
    isOpen_univ (subset_univ _) hj.contMDiff.contMDiffOn hj.injective.injOn
    (fun x _ _ => hj.2.2.2.2 x) fun x _ _ => BoundarylessManifold.isInteriorPoint
  have himg : ∀ i, (b i).image = j '' (F.ball i).image := fun i => by
    rw [Ball.image, Ball.image, hb, image_comp]
  have hsph : ∀ i, (b i).sphereMap = j ∘ (F.ball i).sphereMap := fun i => by
    funext p
    show (b i).toFun p = j ((F.ball i).toFun p)
    rw [hb]
    rfl
  have htan : ∀ i (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      tangentMap (𝓡 3) (𝓡 4) (b i).sphereMap v =
        tangentMap (𝓡∂ 4) (𝓡 4) j (tangentMap (𝓡 3) (𝓡∂ 4) (F.ball i).sphereMap v) := fun i v => by
    rw [hsph]
    exact tangentMap_comp_at v (hj.contMDiff.mdifferentiableAt (by simp))
      ((F.ball i).mdifferentiableAt_sphereMap v.proj)
  refine ⟨{
    ball := b
    surface := S
    disjoint' := fun i k h => by
      show Disjoint (b i).image (b k).image
      rw [himg, himg]
      exact (disjoint_image_iff hj.injective).2 (F.disjoint' h)
    inter_image' := fun i => by
      rw [hSc, himg, ← image_inter hj.injective, F.inter_image' i, hsph, image_comp]
    crosses' := fun i => ⟨?_, fun v hv => ?_, ?_⟩
    image_subset' := fun i => ?_
    carrier_subset' := by
      rw [hSc]
      rintro _ ⟨x, -, rfl⟩
      exact hj.mem_closedBall x
    crosses_standard' := ⟨?_, fun v hv => ?_, ?_⟩
    boundary_eq' := ?_ }, fun i p _ => congrFun (hb i) p, hSc.symm, hSf.symm, hSn.symm⟩
  · rw [hSc, hsph, range_comp, ← image_inter hj.injective, (F.crosses' i).1, image_comp]
  · obtain ⟨a, ha, hfr⟩ := (F.crosses' i).2.1 v hv
    refine ⟨a, ha, hSf ▸ ⟨_, hfr, Prod.ext ?_ (htan i v).symm⟩⟩
    rw [hb]
    exact (tangentMap_comp_at (I := 𝓡 4)
      (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (hj.contMDiff.mdifferentiableAt (by simp))
      ((F.ball i).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2))).symm
  · rintro _ ⟨v, hv, rfl⟩
    rw [htan, hSn]
    exact ⟨_, (F.crosses' i).2.2 ⟨v, hv, rfl⟩, rfl⟩
  · rw [himg]
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    obtain ⟨U, -, hcU, -, -, -, hint⟩ := (F.ball i).exists_open'
    exact mem_ball_zero_iff.2 ((hj.isInteriorPoint_iff _).1 (hint p (hcU hp)))
  · have hrange : range Ball.standard.sphereMap =
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Subtype.range_coe
    rw [hrange, show Ball.standard.sphereMap = Subtype.val from rfl,
      ← image_boundary_carrier hbd hT, hSc, ← F.inter_boundary']
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact ⟨x, ⟨hx, (hj.isBoundaryPoint_iff x).2 (mem_sphere_zero_iff_norm.1 hz)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, mem_sphere_zero_iff_norm.2 ((hj.isBoundaryPoint_iff x).1 hx')⟩
  · obtain ⟨w, hw, hwv⟩ : tangentMap (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) v ∈
        tangentMap (𝓡∂ 4) (𝓡 4) j '' bd.tangents :=
      (hbd.1.trans hT.1.symm).symm ▸ mem_image_of_mem _ hv
    obtain ⟨a, ha, hfr⟩ := F.crosses_boundary' w hw
    have hp : j w.proj = v.proj := congrArg TotalSpace.proj hwv
    have hn : ‖j w.proj‖ = 1 := hp ▸ mem_sphere_zero_iff_norm.1 v.proj.2
    let A : EuclideanSpace ℝ (Fin 4) := mfderiv (𝓡∂ 4) (𝓡 4) j w.proj a
    have hA : 0 < inner ℝ A (v.proj : EuclideanSpace ℝ (Fin 4)) := by
      have h := hj.inner_neg_of_inward hn ha
      let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        mfderiv (𝓡∂ 4) (𝓡 4) j w.proj
      change inner ℝ (j w.proj) (L (-a)) < 0 at h
      rw [map_neg, inner_neg_right, hp, real_inner_comm] at h
      show 0 < inner ℝ (L a) (v.proj : EuclideanSpace ℝ (Fin 4))
      linarith
    refine ⟨A, hA, hSf ▸ ⟨_, hfr, Prod.ext ?_ hwv⟩⟩
    show (⟨j w.proj, A⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
      ⟨(v.proj : EuclideanSpace ℝ (Fin 4)),
        mfderiv (𝓡 4) (𝓡 4) id (v.proj : EuclideanSpace ℝ (Fin 4)) A⟩
    rw [mfderiv_id, hp]
    rfl
  · show tangentMap (𝓡 3) (𝓡 4) Subtype.val '' T.framing ⊆ S.normal
    rw [hSn, hT.2, ← hbd.2]
    exact image_mono fun v hv => (F.framing_boundary' hv).1
  · rw [hSb, F.boundary_eq', image_union, image_iUnion,
      show Ball.standard.sphereMap = Subtype.val from rfl, image_boundary_carrier hbd hT]
    congr 1
    exact iUnion_congr fun i => by rw [hsph, image_comp]

/-- **From a diagram to a filling.** -/
theorem exists_filling (hj : IsUnitBall o j) (hbd : bd.IsMappedTo j K)
    (hT : T.IsMappedTo (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (x : EuclideanSpace ℝ (Fin 4))) K) (D : Diagram L T) :
    ∃ F : Filling o bd L, IsImageUnder j F.ball F.surface D.ball D.surface := by
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_image uniqueMDiffOn_closedBall
    D.carrier_subset' hj.contMDiffOn_inv
    (fun a ha b hb h => by
      have := congrArg j h
      rwa [hj.apply_inv (D.carrier_subset' ha), hj.apply_inv (D.carrier_subset' hb)] at this)
    fun x hx => hj.injective_mfderivWithin_inv (D.carrier_subset' hx)
  have hinvc : ∀ x, hj.inv (j x) = x := hj.inv_apply
  have hproj : ∀ v ∈ D.surface.normal, v.proj ∈ D.surface.carrier :=
    fun v hv => D.surface.proj_mem_carrier_of_mem_normal hv
  have hprojf : ∀ w ∈ D.surface.frames,
      w.1.proj ∈ D.surface.carrier ∧ w.2.proj ∈ D.surface.carrier :=
    fun w hw => D.surface.proj_mem_carrier_of_mem_frames hw
  have hj' : ∀ i, ∃ b : Ball o, b.toFun = hj.inv ∘ (D.ball i).toFun := fun i =>
    (D.ball i).exists_image isOpen_ball (D.image_subset' i)
      (hj.contMDiffOn_inv.mono ball_subset_closedBall)
      (fun a ha b hb h => by
        have := congrArg j h
        rwa [hj.apply_inv (ball_subset_closedBall ha),
          hj.apply_inv (ball_subset_closedBall hb)] at this)
      (fun z hz _ => by
        obtain ⟨x, rfl⟩ : z ∈ range j := hj.range_eq.symm ▸ ball_subset_closedBall hz
        refine Manifold.Orientation.PreservesAt.of_comp_right (hj.2.2.2.2 x) ?_
          ((hj.contMDiffOn_inv.contMDiffAt (Filter.mem_of_superset (isOpen_ball.mem_nhds hz)
            ball_subset_closedBall)).mdifferentiableAt (by simp))
          (hj.contMDiff.mdifferentiableAt (by simp))
        rw [show hj.inv ∘ j = id from funext hinvc]
        exact o.preservesAt_id x)
      fun z hz _ => by
        rw [hj.isInteriorPoint_iff, hj.apply_inv (ball_subset_closedBall hz)]
        exact mem_ball_zero_iff.1 hz
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  choose b hb using hj'
  have hjb : ∀ i, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      j ((b i).toFun p) = (D.ball i).toFun p := fun i p hp => by
    rw [hb]
    exact hj.apply_inv (ball_subset_closedBall (D.image_subset' i (mem_image_of_mem _ hp)))
  have himg : ∀ i, (b i).image = hj.inv '' (D.ball i).image := fun i => by
    rw [Ball.image, Ball.image, hb, image_comp]
  have hsph : ∀ i, (b i).sphereMap = hj.inv ∘ (D.ball i).sphereMap := fun i => by
    funext p
    show (b i).toFun p = _
    rw [hb]
    rfl
  -- a tangent vector of `D` at a point of a ball comes from `W`
  have htan : ∀ i, ∀ (p : EuclideanSpace ℝ (Fin 4)) (c : EuclideanSpace ℝ (Fin 4)),
      p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      tangentMap (𝓡∂ 4) (𝓡 4) j (tangentMap (𝓡 4) (𝓡∂ 4) (b i).toFun ⟨p, c⟩) =
        tangentMap (𝓡 4) (𝓡 4) (D.ball i).toFun ⟨p, c⟩ := fun i p c hp => by
    rw [← tangentMap_comp_at (I := 𝓡 4) (⟨p, c⟩ : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)))
      (hj.contMDiff.mdifferentiableAt (by simp)) ((b i).mdifferentiableAt_toFun hp)]
    obtain ⟨U, hU, hcU, hsm, -⟩ := (D.ball i).exists_open'
    have hpU : p ∈ U ∩ (D.ball i).toFun ⁻¹' ball 0 1 :=
      ⟨hcU hp, D.image_subset' i (mem_image_of_mem _ hp)⟩
    have hev : j ∘ (b i).toFun =ᶠ[𝓝 p] (D.ball i).toFun := by
      filter_upwards [(hsm.continuousOn.isOpen_inter_preimage hU isOpen_ball).mem_nhds hpU]
        with q hq
      rw [comp_apply, hb]
      exact hj.apply_inv (ball_subset_closedBall hq.2)
    simp only [tangentMap]
    rw [hev.mfderiv_eq, hev.self_of_nhds]
  have htans : ∀ i (v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      tangentMap (𝓡∂ 4) (𝓡 4) j (tangentMap (𝓡 3) (𝓡∂ 4) (b i).sphereMap v) =
        tangentMap (𝓡 3) (𝓡 4) (D.ball i).sphereMap v := fun i v => by
    have hd : MDifferentiableAt (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4)))
        v.proj :=
      (contMDiff_coe_sphere (m := ∞) v.proj).mdifferentiableAt (by simp)
    have e1 : tangentMap (𝓡 3) (𝓡∂ 4) (b i).sphereMap v = tangentMap (𝓡 4) (𝓡∂ 4) (b i).toFun
        (tangentMap (𝓡 3) (𝓡 4) Subtype.val v) :=
      tangentMap_comp_at v
        ((b i).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2)) hd
    have e2 : tangentMap (𝓡 3) (𝓡 4) (D.ball i).sphereMap v = tangentMap (𝓡 4) (𝓡 4)
        (D.ball i).toFun (tangentMap (𝓡 3) (𝓡 4) Subtype.val v) :=
      tangentMap_comp_at v
        ((D.ball i).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2)) hd
    rw [e1, e2]
    exact htan i _ _ (sphere_subset_closedBall v.proj.2)
  have hframes : ∀ w, Prod.map (tangentMap (𝓡∂ 4) (𝓡 4) j) (tangentMap (𝓡∂ 4) (𝓡 4) j) w ∈
      D.surface.frames → w ∈ S.frames := fun w hw => by
    refine hSf ▸ ⟨_, hw, Prod.ext ?_ ?_⟩ <;> apply hj.injective_tangentMap
    · exact hj.tangentMap_tangentMapWithin_inv (D.carrier_subset' (hprojf _ hw).1)
    · exact hj.tangentMap_tangentMapWithin_inv (D.carrier_subset' (hprojf _ hw).2)
  have hnormal : ∀ w, tangentMap (𝓡∂ 4) (𝓡 4) j w ∈ D.surface.normal → w ∈ S.normal :=
    fun w hw => hSn ▸ ⟨_, hw, hj.injective_tangentMap
      (hj.tangentMap_tangentMapWithin_inv (D.carrier_subset' (hproj _ hw)))⟩
  have hmemS : ∀ x, x ∈ S.carrier ↔ j x ∈ D.surface.carrier := fun x => by
    rw [hSc]
    refine ⟨?_, fun h => ⟨j x, h, hinvc x⟩⟩
    rintro ⟨z, hz, rfl⟩
    rwa [hj.apply_inv (D.carrier_subset' hz)]
  have hball : ∀ i x, x ∈ (b i).image ↔ j x ∈ (D.ball i).image := fun i x => by
    rw [himg]
    refine ⟨?_, fun h => ⟨j x, h, hinvc x⟩⟩
    rintro ⟨z, hz, rfl⟩
    rwa [hj.apply_inv (ball_subset_closedBall (D.image_subset' i hz))]
  have hjS : j '' S.carrier = D.surface.carrier := by
    rw [hSc, image_image]
    exact (image_congr fun z hz => hj.apply_inv (D.carrier_subset' hz)).trans (image_id' _)
  refine ⟨{
    ball := b
    surface := S
    disjoint' := fun i k h => Set.disjoint_left.2 fun x hx hx' =>
      Set.disjoint_left.1 (D.disjoint' h) ((hball i x).1 hx) ((hball k x).1 hx')
    inter_image' := fun i => ?_
    crosses' := fun i => ⟨?_, fun v hv => ?_, ?_⟩
    inter_boundary' := ?_
    crosses_boundary' := fun w hw => ?_
    framing_boundary' := fun w hw => ?_
    boundary_eq' := ?_ },
    fun i p hp => (hjb i p hp).symm, hjS, ?_, ?_⟩
  · rw [hsph, image_comp, ← D.inter_image' i]
    ext x
    refine ⟨fun hx => ⟨j x, ⟨(hmemS x).1 hx.1, (hball i x).1 hx.2⟩, hinvc x⟩, ?_⟩
    rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    have hz'' := hj.apply_inv (D.carrier_subset' hz)
    exact ⟨(hmemS _).2 (hz''.symm ▸ hz), (hball i _).2 (hz''.symm ▸ hz')⟩
  · rw [hsph, image_comp, ← (D.crosses' i).1]
    ext x
    constructor
    · rintro ⟨hx, ⟨p, hp⟩⟩
      refine ⟨j x, ⟨(hmemS x).1 hx, p, ?_⟩, hinvc x⟩
      rw [← hp]
      exact (hj.apply_inv (ball_subset_closedBall
        (D.image_subset' i ⟨p, sphere_subset_closedBall p.2, rfl⟩))).symm
    · rintro ⟨z, ⟨hz, p, rfl⟩, rfl⟩
      exact ⟨(hmemS _).2 ((hj.apply_inv (D.carrier_subset' hz)).symm ▸ hz), p, rfl⟩
  · obtain ⟨a, ha, hfr⟩ := (D.crosses' i).2.1 v hv
    refine ⟨a, ha, hframes _ ?_⟩
    have e : Prod.map (tangentMap (𝓡∂ 4) (𝓡 4) j) (tangentMap (𝓡∂ 4) (𝓡 4) j)
        (tangentMap (𝓡 4) (𝓡∂ 4) (b i).toFun
          (⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩ :
            TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))),
          tangentMap (𝓡 3) (𝓡∂ 4) (b i).sphereMap v) ∈ D.surface.frames := by
      rw [Prod.map_apply, htan i _ _ (sphere_subset_closedBall v.proj.2), htans]
      exact hfr
    exact e
  · rintro _ ⟨v, hv, rfl⟩
    exact hnormal _ ((htans i v).symm ▸ (D.crosses' i).2.2 ⟨v, hv, rfl⟩)
  · ext x
    have h := D.crosses_standard'.1
    rw [show range Ball.standard.sphereMap = sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 from
      Subtype.range_coe, show Ball.standard.sphereMap = Subtype.val from rfl,
      ← image_boundary_carrier hbd hT] at h
    rw [mem_inter_iff, hmemS, show x ∈ (𝓡∂ 4).boundary W ↔ _ from hj.isBoundaryPoint_iff x,
      ← mem_sphere_zero_iff_norm, ← mem_inter_iff, h, hj.injective.mem_set_image]
  · obtain ⟨v, hv, hvw⟩ : tangentMap (𝓡∂ 4) (𝓡 4) j w ∈ tangentMap (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) ''
          T.tangents :=
      (hT.1.trans hbd.1.symm).symm ▸ mem_image_of_mem _ hw
    obtain ⟨A, hA, hfr⟩ := D.crosses_standard'.2.1 v hv
    have hp : (v.proj : EuclideanSpace ℝ (Fin 4)) = j w.proj := congrArg TotalSpace.proj hvw
    obtain ⟨a, ha⟩ := (hj.bijective_mfderiv w.proj).2 A
    refine ⟨a, ?_, hframes _ ?_⟩
    · refine hj.inward_of_inner_neg (hp ▸ mem_sphere_zero_iff_norm.1 v.proj.2) (-a) ?_
      let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        mfderiv (𝓡∂ 4) (𝓡 4) j w.proj
      show inner ℝ (j w.proj) (L (-@id (EuclideanSpace ℝ (Fin 4)) a)) < 0
      rw [map_neg, inner_neg_right, show L (@id (EuclideanSpace ℝ (Fin 4)) a) = A from ha, ← hp,
        real_inner_comm]
      linarith
    · convert hfr using 1
      refine Prod.ext ?_ hvw.symm
      show (⟨j w.proj, mfderiv (𝓡∂ 4) (𝓡 4) j w.proj a⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) =
        ⟨(v.proj : EuclideanSpace ℝ (Fin 4)),
          mfderiv (𝓡 4) (𝓡 4) id (v.proj : EuclideanSpace ℝ (Fin 4)) A⟩
      rw [mfderiv_id, hp, ha]
      rfl
  · obtain ⟨v, hv, hvw⟩ : tangentMap (𝓡∂ 4) (𝓡 4) j w ∈ tangentMap (𝓡 3) (𝓡 4)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) ''
          T.framing :=
      (hT.2.trans hbd.2.symm).symm ▸ mem_image_of_mem _ hw
    exact ⟨hnormal _ (hvw ▸ D.crosses_standard'.2.2 ⟨v, hv, rfl⟩),
      hj.mem_boundaryTangentSpace hvw⟩
  · rw [hSb, D.boundary_eq', image_union, image_iUnion,
      show Ball.standard.sphereMap = Subtype.val from rfl, ← image_boundary_carrier hbd hT,
      image_image, image_congr fun x _ => hinvc x, image_id']
    congr 1
    exact iUnion_congr fun i => by rw [hsph, image_comp]
  · rw [hSf, ← image_comp]
    refine (image_congr fun w hw => ?_).trans (image_id _)
    exact Prod.ext (hj.tangentMap_tangentMapWithin_inv (D.carrier_subset' (hprojf _ hw).1))
      (hj.tangentMap_tangentMapWithin_inv (D.carrier_subset' (hprojf _ hw).2))
  · rw [hSn, ← image_comp]
    refine (image_congr fun w hw => ?_).trans (image_id _)
    exact hj.tangentMap_tangentMapWithin_inv (D.carrier_subset' (hproj _ hw))

end IsUnitBall

end Lasagna

end

/-
Fillings by parallel cores with a link in the boundary of the handlebody.
-/
import Canon.Lemmas.Kirby.ZeroTraceBoundary
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidMaps
import Canon.Lemmas.Lasagna.CoreFilling.HandleMaps
import Canon.Lemmas.Lasagna.CoreFilling.Position
import Canon.Lemmas.Lasagna.Cutting.Surface
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.Lasagna.HandleBall
import Canon.Lemmas.Lasagna.SphereSquare.Dots.SurfaceUnion
import Canon.Lemmas.Lasagna.Twist.Base.Cylinder
import Canon.Lemmas.Lasagna.Twist.Winding.LinkParts
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Lasagna.UnitBall.Image
import Canon.Models.LasagnaBall.Radial

/-!
# Cylinders over links in the boundary of a 2-handlebody

Let `g` and `η` exhibit `W` as the 2-handlebody of a tube `T`, and let `C` be a framed link of the
3-sphere off the closed tube.  Then `g` carries `C` to a framed link in the boundary of `W`, and
the shell of `C` between two radii to a surface that runs from a sphere in the 0-handle to this
link.  Added to parallel cores it gives a filling by cores relative to the link in the boundary,
and all of these arise in this way.

## Main results

* `FurtherNotions.exists_cylinder`: the image of the link and the cylinder.
* `FurtherNotions.exists_isAddedLink`: a link off the tube has an image in the boundary.
* `FurtherNotions.isCoreFilling_iff_cylinder`: the fillings by cores relative to a link in the boundary
  are parallel cores with the cylinder over the link.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Module Bundle

noncomputable section

namespace FurtherNotions

open Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The closed unit ball without the closed tube on its boundary sphere. -/
def offTube (T : Knot.Tube L) : Set (EuclideanSpace ℝ (Fin 4)) :=
  closedBall 0 1 \ Subtype.val '' T.closedTube

/-- The closed tube is a closed subset of the space around the sphere. -/
theorem isClosed_tube (T : Knot.Tube L) :
    IsClosed (Subtype.val '' T.closedTube : Set (EuclideanSpace ℝ (Fin 4))) :=
  (T.isCompact_closedTube.image continuous_subtype_val).isClosed

/-- The closed ball less the tube has unique derivatives at each of its points. -/
theorem uniqueMDiffOn_offTube (T : Knot.Tube L) : UniqueMDiffOn (𝓡 4) (offTube T) :=
  ((uniqueDiffOn_convex (convex_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩).inter
      (isClosed_tube T).isOpen_compl).uniqueMDiffOn

/-- A point inside the sphere is off the tube, and so are its neighbours. -/
theorem offTube_mem_nhds {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ < 1) : offTube T ∈ 𝓝 p := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hp)] with q hq
  refine ⟨ball_subset_closedBall hq, ?_⟩
  rintro ⟨x, -, rfl⟩
  exact (mem_ball_zero_iff.1 hq).ne (norm_eq_of_mem_sphere x)

/-- A point of the sphere is off the tube exactly when it is not in the closed tube. -/
theorem mem_offTube_coe {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    (x : EuclideanSpace ℝ (Fin 4)) ∈ offTube T ↔ x ∉ T.closedTube := by
  refine ⟨fun h hx => h.2 ⟨x, hx, rfl⟩, fun h => ⟨sphere_subset_closedBall x.2, ?_⟩⟩
  rintro ⟨y, hy, e⟩
  exact h (Subtype.ext e ▸ hy)

/-- Off the tube the map of the 0-handle is a local diffeomorphism up to the sphere. -/
theorem isLocalDiffeomorphWithinAt_offTube (h : IsHandleMaps o T g η)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offTube T) :
    Kirby.IsLocalDiffeomorphWithinAt (𝓡∂ 4) g (offTube T) p := by
  obtain ⟨φ, -, -, hgd, -⟩ := h
  obtain ⟨h1, A, hA, hb⟩ := hgd p ⟨hp.1, fun hU => hp.2 (by
    obtain ⟨i, x, ⟨y, ⟨-, hy⟩, rfl⟩, rfl⟩ := mem_iUnion.1 hU
    exact ⟨_, mem_iUnion.2 ⟨i, y, ⟨mem_univ _, sphere_subset_closedBall hy⟩, rfl⟩, rfl⟩)⟩
  exact ⟨h1.mono sdiff_subset, A, hA.mono sdiff_subset, hb⟩

/-- Off the tube the map of the 0-handle is smooth, also at the points of the sphere. -/
theorem contMDiffOn_offTube (h : IsHandleMaps o T g η) :
    ContMDiffOn (𝓡 4) (𝓡∂ 4) ∞ g (offTube T) := fun _ hp =>
  (isLocalDiffeomorphWithinAt_offTube h hp).1

/-- Off the tube the derivative of the map of the 0-handle is bijective. -/
theorem bijective_mfderivWithin_offTube (h : IsHandleMaps o T g η)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ offTube T) :
    Bijective (mfderivWithin (𝓡 4) (𝓡∂ 4) g (offTube T) p) := by
  obtain ⟨-, A, hA, hb⟩ := isLocalDiffeomorphWithinAt_offTube h hp
  rw [hA.mfderivWithin (uniqueMDiffOn_offTube T p hp)]
  exact hb

/-- The open ball goes to interior points. -/
theorem isInteriorPoint_ball (h : IsHandleMaps o T g η) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : ‖p‖ < 1) : (𝓡∂ 4).IsInteriorPoint (g p) := by
  have hn := offTube_mem_nhds (T := T) hp
  obtain ⟨hs, A, hA, hb⟩ := isLocalDiffeomorphWithinAt_offTube h (mem_of_mem_nhds hn)
  refine (hs.contMDiffAt hn).mdifferentiableAt (by simp)
    |>.isInteriorPoint_of_surjective_mfderiv ?_ BoundarylessManifold.isInteriorPoint
  rw [(hA.hasMFDerivAt hn).mfderiv]
  exact hb.2

/-- The points of the sphere off the tube go to boundary points. -/
theorem mem_boundary_sphere (h : IsHandleMaps o T g η)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ T.closedTube) :
    g x ∈ (𝓡∂ 4).boundary W := by
  obtain ⟨φ, hg, -⟩ := h
  have := Kirby.map_ball_mem_boundary_of_notMem_closedTube T φ x hx
  rw [← hg ⟨x, sphere_subset_closedBall x.2⟩] at this
  rwa [TopManifold.boundary_eq_modelBoundary] at this

/-- Vectors that point into the ball at a point of the sphere off the tube go to vectors that
point into `W`. -/
theorem mem_interior_posTangentConeAt (h : IsHandleMaps o T g η)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∉ T.closedTube)
    {w : EuclideanSpace ℝ (Fin 4)} (hw : inner ℝ w (x : EuclideanSpace ℝ (Fin 4)) < 0) :
    (mfderivWithin (𝓡 4) (𝓡∂ 4) g (offTube T) x w : EuclideanSpace ℝ (Fin 4)) ∈
      interior (posTangentConeAt (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) (g x) (g x))) := by
  have hxs := mem_offTube_coe.2 hx
  obtain ⟨-, A, hA, hb⟩ := isLocalDiffeomorphWithinAt_offTube h hxs
  rw [hA.mfderivWithin (uniqueMDiffOn_offTube T _ hxs)]
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) := A
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofBijective (B : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      hb).toContinuousLinearEquiv
  have hopen : IsOpen (e '' {v | inner ℝ v (x : EuclideanSpace ℝ (Fin 4)) < 0}) :=
    e.toHomeomorph.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  refine interior_maximal ?_ hopen ⟨w, hw, rfl⟩
  rintro _ ⟨v, hv, rfl⟩
  have hcone : v ∈ posTangentConeAt (offTube T) (x : EuclideanSpace ℝ (Fin 4)) := by
    refine mem_posTangentConeAt_of_frequently_mem (Filter.Eventually.frequently ?_)
    have hc : Continuous fun t : ℝ => (x : EuclideanSpace ℝ (Fin 4)) + t • v := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, (x : EuclideanSpace ℝ (Fin 4)) + t • v ∉
        Subtype.val '' T.closedTube :=
      nhdsWithin_le_nhds (hc.continuousAt.eventually ((isClosed_tube T).isOpen_compl.mem_nhds
        (by simpa using hxs.2)))
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t * ‖v‖ ^ 2 < -2 * inner ℝ v (x : EuclideanSpace ℝ (Fin 4)) :=
      nhdsWithin_le_nhds ((continuous_id.mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by
          have hv' : inner ℝ v (x : EuclideanSpace ℝ (Fin 4)) < 0 := hv
          show 0 * ‖v‖ ^ 2 < _
          rw [zero_mul]
          linarith))
    filter_upwards [h1, h2, self_mem_nhdsWithin] with t ht1 ht2 ht0
    refine ⟨mem_closedBall_zero_iff.2 ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_), ht1⟩
    have hx1 : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere x
    have := norm_add_sq_real (x : EuclideanSpace ℝ (Fin 4)) (t • v)
    rw [inner_smul_right, norm_smul, mul_pow, hx1, real_inner_comm] at this
    rw [this]
    have ht : 0 < t := ht0
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith
  have hd : HasFDerivWithinAt (fun y => extChartAt (𝓡∂ 4) (g x) (g y)) B (offTube T)
      (x : EuclideanSpace ℝ (Fin 4)) := hA.2.mono fun y hy => ⟨hy, y, rfl⟩
  exact hd.mapsTo_posTangentConeAt (t := range (𝓡∂ 4)) (fun y _ => by simp) hcone

section link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']

/-- **Images of framed links.**  A map that is smooth on an open set around a framed link, and
injective there with injective differential, carries it to a framed link. -/
theorem exists_isMappedTo (K : OrientedFramedLink I M) {f : M → M'} {U : Set M} (hU : IsOpen U)
    (hK : K.carrier ⊆ U) (hf : ContMDiffOn I I' ∞ f U) (hinj : InjOn f U)
    (hd : ∀ x ∈ U, Injective (mfderiv I I' f x)) :
    ∃ K' : OrientedFramedLink I' M', K.IsMappedTo f K' := by
  obtain ⟨n, L, ν, hν, hνper, hνp, hνt, hT, hF⟩ := K.exists_parametrization'
  have hLU : ∀ i t, L i t ∈ U := fun i t =>
    hK ⟨_, by rw [hT]; exact ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  have hfd : ∀ x ∈ U, MDifferentiableAt I I' f x := fun x hx =>
    (hf.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hv : ∀ i t (a : ℝ), tangentMap I I' f ⟨L i t, a • mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ)⟩ =
      ⟨f (L i t), a • mfderiv 𝓘(ℝ, ℝ) I' (fun s => f (L i s)) t (1 : ℝ)⟩ := fun i t a => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv I I' f (L i t) (a • mfderiv 𝓘(ℝ, ℝ) I (L i) t (1 : ℝ)) =
      a • mfderiv 𝓘(ℝ, ℝ) I' (f ∘ L i) t (1 : ℝ)
    rw [map_smul, mfderiv_comp t (hfd _ (hLU i t)) ((L.contMDiff i).mdifferentiable (by simp) t)]
    rfl
  have ht : ContMDiffOn I.tangent I'.tangent ∞ (tangentMap I I' f) (TotalSpace.proj ⁻¹' U) :=
    (hf.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hU.uniqueMDiffOn).congr fun q hq =>
      (tangentMapWithin_eq_tangentMap (hU.uniqueMDiffOn _ hq) (hfd _ hq)).symm
  refine ⟨{
    tangents := tangentMap I I' f '' K.tangents
    framing := tangentMap I I' f '' K.framing
    exists_parametrization' := ⟨n, {
        toFun := fun i t => f (L i t)
        contMDiff' := fun i => hf.comp_contMDiff (L.contMDiff i) (hLU i)
        periodic' := fun i t => congrArg f (L.periodic i t)
        mfderiv_ne_zero' := fun i t h => L.mfderiv_ne_zero i t ?_
        injective' := fun i j s t h => L.injective (hinj (hLU i s) (hLU j t) h) },
      fun i t => tangentMap I I' f (ν i t),
      fun i => ht.comp_contMDiff (hν i) fun t => by
        show (ν i t).proj ∈ U
        rw [hνp]
        exact hLU i t,
      fun i t => congrArg (tangentMap I I' f) (hνper i t), fun i t => congrArg f (hνp i t),
      fun i t c h => ?_, ?_, ?_⟩ }, rfl, rfl⟩
  · refine ContinuousLinearMap.ext fun v => hd _ (hLU i t) ?_
    have e := mfderiv_comp t (hfd _ (hLU i t)) ((L.contMDiff i).mdifferentiable (by simp) t)
    exact (DFunLike.congr_fun (e.symm.trans h) v).trans (map_zero _).symm
  · change tangentMap I I' f (ν i t) = _ at h
    have h' := h.trans (hv i t c).symm
    refine hνt i t c ?_
    have hp := hνp i t
    generalize ν i t = w at h' hp
    obtain ⟨y, b⟩ := w
    obtain rfl : y = L i t := hp
    exact congrArg (Bundle.TotalSpace.mk _)
      (hd _ (hLU i t) (eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h').2))
  · rw [hT]
    ext v
    constructor
    · rintro ⟨w, ⟨i, t, a, ha, rfl⟩, rfl⟩
      exact ⟨i, t, a, ha, hv i t a⟩
    · rintro ⟨i, t, a, ha, rfl⟩
      exact ⟨_, ⟨i, t, a, ha, rfl⟩, hv i t a⟩
  · rw [hF]
    ext v
    constructor
    · rintro ⟨w, ⟨i, t, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, rfl⟩, rfl⟩

end link

variable [T2Space W]

omit [T2Space W] in
/-- **Vectors along the rays.**  Over the points off the tube the map of the sphere of radius `ρ`
moves vectors as that of the 0-handle does, up to the boundary sphere. -/
theorem tangentMap_ray (h : IsHandleMaps o T g η) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    {v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hv : v.proj ∉ T.closedTube) :
    tangentMap (𝓡 3) (𝓡∂ 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        g (ρ • (p : EuclideanSpace ℝ (Fin 4)))) v =
      tangentMapWithin (𝓡 4) (𝓡∂ 4) g (offTube T)
        (tangentMap (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => ρ • q)
          (tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : _))
            v)) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hcoe : ContMDiff (𝓡 3) (𝓡 4) ∞
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (q : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_coe_sphere
  have hsmul : MDifferentiableAt (𝓡 4) (𝓡 4) (fun q : EuclideanSpace ℝ (Fin 4) => ρ • q)
      (v.proj : EuclideanSpace ℝ (Fin 4)) :=
    (contDiff_const_smul (n := ∞) ρ).contMDiff.mdifferentiableAt (by simp)
  have hmem : ∀ x ∉ T.closedTube, ρ • (x : EuclideanSpace ℝ (Fin 4)) ∈ offTube T := fun x hx => by
    rcases hρ.2.lt_or_eq with h1 | rfl
    · refine mem_of_mem_nhds (offTube_mem_nhds ?_)
      rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.1.le]
    · rw [one_smul]
      exact mem_offTube_coe.2 hx
  have hd := (((contMDiffOn_offTube h _ (hmem _ hv)).mdifferentiableWithinAt
    (by simp)).hasMFDerivWithinAt.comp v.proj
      (hsmul.hasMFDerivAt.comp v.proj
        (hcoe.mdifferentiableAt (by simp)).hasMFDerivAt).hasMFDerivWithinAt
        fun y hy => hmem y hy).hasMFDerivAt (T.isClosed_closedTube.isOpen_compl.mem_nhds hv)
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact DFunLike.congr_fun hd.mfderiv v.2

/-- **The cylinder over a link.**  A framed link `C` of the 3-sphere off the closed tube goes to a
framed link in the boundary of the handlebody, and the shell of `C` outside the ball of radius `r`
to a surface that runs from `C` on the sphere of a shrunk 0-handle to it, framed at every radius by
the image of the framing of `C`. -/
theorem exists_cylinder (h : IsHandleMaps o T g η) (C : SphereLink)
    (hC : Disjoint C.carrier T.closedTube) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) {b : Ball o}
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, b.toFun p = g (r • p)) :
    ∃ (K : OrientedFramedLink (𝓡∂ 4) W) (S : Surface (𝓡∂ 4) W),
      C.IsMappedTo (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g p) K ∧
      S.carrier = {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r 1,
        x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))} ∧
      S.carrier ∩ b.image = b.sphereMap '' C.carrier ∧ S.Crosses b C ∧
      S.carrier ∩ (𝓡∂ 4).boundary W = K.carrier ∧
      (∀ v ∈ K.tangents, ∃ a : EuclideanSpace ℝ (Fin 4),
        -a ∈ interior (posTangentConeAt (range (𝓡∂ 4)) (extChartAt (𝓡∂ 4) v.proj v.proj)) ∧
        ((⟨v.proj, a⟩ : TangentBundle (𝓡∂ 4) W), v) ∈ S.frames) ∧
      K.framing ⊆ {v ∈ S.normal | v.2 ∈ Manifold.boundaryTangentSpace (𝓡∂ 4) v.1} ∧
      S.boundary = K.carrier ∪ b.sphereMap '' C.carrier ∧
      ∀ ρ ∈ Icc r 1, tangentMap (𝓡 3) (𝓡∂ 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        g (ρ • (p : EuclideanSpace ℝ (Fin 4)))) '' C.framing ⊆ S.normal := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨D, ⟨r', -, -, hball, hcar, hnor⟩, hDb⟩ := Diagram.exists_isRadial C hr.1 hr.2
  obtain rfl : r' = r := by
    have e0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [PiLp.norm_single]
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0)
      ((hball _ e0).symm.trans (hDb _ e0))
    simpa using this
  have hoff : ∀ p ∈ C.carrier, p ∉ T.closedTube := fun p hp => disjoint_left.1 hC hp
  have hin (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      ‖r' • (p : EuclideanSpace ℝ (Fin 4))‖ < 1 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  have hmem : D.surface.carrier ⊆ offTube T := by
    rw [hcar]
    rintro _ ⟨p, hp, t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h1 | rfl
    · refine mem_of_mem_nhds (offTube_mem_nhds ?_)
      rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.1.le.trans ht.1)]
    · rw [one_smul]
      exact mem_offTube_coe.2 (hoff p hp)
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_image (uniqueMDiffOn_offTube T) hmem
    (contMDiffOn_offTube h) (h.injOn_ball.mono (hmem.trans sdiff_subset))
    fun x hx => (bijective_mfderivWithin_offTube h (hmem hx)).1
  have hcyl : S.carrier = {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r' 1,
      x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))} := by
    rw [hSc, hcar]
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, t, ht, rfl⟩, rfl⟩
      exact ⟨p, hp, t, ht, rfl⟩
    · rintro ⟨p, hp, t, ht, rfl⟩
      exact ⟨_, ⟨p, hp, t, ht, rfl⟩, rfl⟩
  -- the map of the sphere
  let γ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → W := fun p => g p
  have hU : IsOpen (T.closedTubeᶜ) := T.isClosed_closedTube.isOpen_compl
  have hcoe : ContMDiff (𝓡 3) (𝓡 4) ∞
      (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (p : EuclideanSpace ℝ (Fin 4))) :=
    contMDiff_coe_sphere
  have hγ : ContMDiffOn (𝓡 3) (𝓡∂ 4) ∞ γ T.closedTubeᶜ :=
    (contMDiffOn_offTube h).comp hcoe.contMDiffOn fun x hx => mem_offTube_coe.2 hx
  have hγd : ∀ x ∉ T.closedTube, HasMFDerivAt (𝓡 3) (𝓡∂ 4) γ x
      ((mfderivWithin (𝓡 4) (𝓡∂ 4) g (offTube T) x).comp
        (mfderiv (𝓡 3) (𝓡 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (p : EuclideanSpace ℝ (Fin 4))) x)) := fun x hx =>
    (((contMDiffOn_offTube h x (mem_offTube_coe.2 hx)).mdifferentiableWithinAt
      (by simp)).hasMFDerivWithinAt.comp x
        ((hcoe x).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt
          fun y hy => mem_offTube_coe.2 hy).hasMFDerivAt (hU.mem_nhds hx)
  obtain ⟨K, hK⟩ := exists_isMappedTo C (f := γ) hU (fun p hp => hoff p hp) hγ
    (fun x _ y _ e => Subtype.ext (h.injOn_ball (sphere_subset_closedBall x.2)
      (sphere_subset_closedBall y.2) e))
    fun x hx => by
      rw [(hγd x hx).mfderiv]
      exact (bijective_mfderivWithin_offTube h (mem_offTube_coe.2 hx)).1.comp
        (injective_mvfderiv_subtypeVal_sphere (n := 3) x)
  have hsph : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      b.sphereMap p = g (r' • (p : EuclideanSpace ℝ (Fin 4))) := fun p =>
    hb p (sphere_subset_closedBall p.2)
  have hinter : S.carrier ∩ b.image = b.sphereMap '' C.carrier := by
    rw [hcyl]
    ext x
    constructor
    · rintro ⟨⟨p, hp, ρ, hρ, rfl⟩, q, hq, e⟩
      rw [hb q hq] at e
      have hρ0 : 0 < ρ := hr.1.trans_le hρ.1
      have e' : r' • q = ρ • (p : EuclideanSpace ℝ (Fin 4)) := h.injOn_ball
        (mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Real.norm_of_nonneg hr.1.le]
          exact mul_le_one₀ hr.2.le (norm_nonneg _) (mem_closedBall_zero_iff.1 hq)))
        (mem_closedBall_zero_iff.2 (by
          rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ0.le]
          exact hρ.2)) e
      have hn := congrArg norm e'
      rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ0.le,
        Real.norm_of_nonneg hr.1.le] at hn
      have : ρ = r' := le_antisymm
        (hn ▸ mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hq)) hρ.1
      exact ⟨p, hp, by rw [hsph, this]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp, r', ⟨le_rfl, hr.2.le⟩, hsph p⟩, p, sphere_subset_closedBall p.2, rfl⟩
  -- vectors at the ball
  have htan : ∀ v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4)),
      v.proj ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 →
      tangentMapWithin (𝓡 4) (𝓡∂ 4) g (offTube T)
        (tangentMap (𝓡 4) (𝓡 4) (D.ball ()).toFun v) = tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v := by
    intro v hv
    have hvb := sphere_subset_closedBall hv
    have hn := offTube_mem_nhds (T := T) (hin ⟨v.proj, hv⟩)
    have hgd : MDifferentiableAt (𝓡 4) (𝓡∂ 4) g ((D.ball ()).toFun v.proj) := by
      rw [hDb _ hvb]
      exact ((contMDiffOn_offTube h).contMDiffAt hn).mdifferentiableAt (by simp)
    have hu : UniqueMDiffWithinAt (𝓡 4) (offTube T) ((D.ball ()).toFun v.proj) := by
      rw [hDb _ hvb]
      exact uniqueMDiffOn_offTube T _ (mem_of_mem_nhds hn)
    have hdD := (D.ball ()).mdifferentiableAt_toFun hvb
    rw [tangentMapWithin_eq_tangentMap (p := tangentMap (𝓡 4) (𝓡 4) (D.ball ()).toFun v) hu hgd,
      ← tangentMap_comp_at v hgd hdD]
    exact (tangentMap_eq_of_eqOn_closedBall (fun p hp => by
      rw [hb p hp, comp_apply, hDb p hp]) hvb (b.mdifferentiableAt_toFun hvb)
      (hgd.comp _ hdD)).symm
  have htans : ∀ v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      tangentMapWithin (𝓡 4) (𝓡∂ 4) g (offTube T)
        (tangentMap (𝓡 3) (𝓡 4) (D.ball ()).sphereMap v) =
        tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap v := fun v => by
    have hd := (hcoe v.proj).mdifferentiableAt (by simp)
    have e1 : tangentMap (𝓡 3) (𝓡∂ 4) b.sphereMap v = tangentMap (𝓡 4) (𝓡∂ 4) b.toFun
        (tangentMap (𝓡 3) (𝓡 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
          (p : EuclideanSpace ℝ (Fin 4))) v) :=
      tangentMap_comp_at v (b.mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2)) hd
    have e2 : tangentMap (𝓡 3) (𝓡 4) (D.ball ()).sphereMap v = tangentMap (𝓡 4) (𝓡 4)
        (D.ball ()).toFun (tangentMap (𝓡 3) (𝓡 4)
          (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
            (p : EuclideanSpace ℝ (Fin 4))) v) :=
      tangentMap_comp_at v
        ((D.ball ()).mdifferentiableAt_toFun (sphere_subset_closedBall v.proj.2)) hd
    rw [e1, e2]
    exact htan _ v.proj.2
  -- vectors at the boundary
  have htanγ : ∀ v : TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      v.proj ∉ T.closedTube → tangentMapWithin (𝓡 4) (𝓡∂ 4) g (offTube T)
        (tangentMap (𝓡 3) (𝓡 4) Ball.standard.sphereMap v) =
        tangentMap (𝓡 3) (𝓡∂ 4) γ v := fun v hv => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show _ = mfderiv (𝓡 3) (𝓡∂ 4) γ v.proj v.2
    rw [(hγd _ hv).mfderiv]
    rfl
  have hproj : ∀ v ∈ C.tangents, v.proj ∉ T.closedTube := fun v hv => hoff _ ⟨v, hv, rfl⟩
  have hprojf : ∀ v ∈ C.framing, v.proj ∉ T.closedTube := fun v hv =>
    hoff _ (C.proj_mem_carrier_of_mem_framing hv)
  have hKc : K.carrier = γ '' C.carrier := OrientedFramedLink.carrier_eq_image hK
  refine ⟨K, S, hK, hcyl, hinter, ⟨?_, fun v hv => ?_, ?_⟩, ?_, fun v hv => ?_, ?_, ?_, ?_⟩
  · refine Subset.antisymm (fun x hx => hinter.subset ⟨hx.1, ?_⟩) fun x hx =>
      ⟨(hinter.symm.subset hx).1, image_subset_range _ _ hx⟩
    obtain ⟨p, rfl⟩ := hx.2
    exact ⟨p, sphere_subset_closedBall p.2, rfl⟩
  · obtain ⟨a, ha, hfr⟩ := (D.crosses' ()).2.1 v hv
    refine ⟨a, ha, hSf ▸ ⟨_, hfr, Prod.ext ?_ (htans v)⟩⟩
    exact htan ⟨(v.proj : EuclideanSpace ℝ (Fin 4)), a⟩ v.proj.2
  · rintro _ ⟨v, hv, rfl⟩
    rw [← htans, hSn]
    exact ⟨_, (D.crosses' ()).2.2 ⟨v, hv, rfl⟩, rfl⟩
  · rw [hcyl, hKc]
    ext x
    constructor
    · rintro ⟨⟨p, hp, ρ, hρ, rfl⟩, hx⟩
      rcases hρ.2.lt_or_eq with h1 | rfl
      · refine absurd (isInteriorPoint_ball h (p := ρ • (p : EuclideanSpace ℝ (Fin 4))) ?_)
          (((𝓡∂ 4).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx)
        rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.1.le.trans hρ.1)]
      · exact ⟨p, hp, by rw [one_smul]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp, 1, ⟨hr.2.le, le_rfl⟩, by rw [one_smul]⟩, mem_boundary_sphere h (hoff p hp)⟩
  · rw [← hK.1] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    obtain ⟨a, ha, hfr⟩ := D.crosses_standard'.2.1 w hw
    refine ⟨mfderivWithin (𝓡 4) (𝓡∂ 4) g (offTube T) w.proj a, ?_,
      hSf ▸ ⟨_, hfr, Prod.ext ?_ (htanγ w (hproj w hw))⟩⟩
    · let A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
        mfderivWithin (𝓡 4) (𝓡∂ 4) g (offTube T) w.proj
      have := mem_interior_posTangentConeAt h (hproj w hw) (w := -a)
        (by rw [inner_neg_left]; linarith)
      exact map_neg A a ▸ this
    · show tangentMapWithin (𝓡 4) (𝓡∂ 4) g (offTube T)
        (⟨(w.proj : EuclideanSpace ℝ (Fin 4)), mfderiv (𝓡 4) (𝓡 4) id
          (w.proj : EuclideanSpace ℝ (Fin 4)) a⟩ :
          TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) = _
      rw [mfderiv_id]
      rfl
  · rw [← hK.2, hSn]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨_, D.crosses_standard'.2.2 ⟨v, hv, rfl⟩, htanγ v (hprojf v hv)⟩,
      BoundaryTangent.mfderiv_mem_of_boundaryless (hU.mem_nhds (hprojf v hv)) hγ
        (fun x hx => mem_boundary_sphere h hx) v.2⟩
  · have e : (⋃ i, (D.ball i).sphereMap '' C.carrier) = (D.ball ()).sphereMap '' C.carrier :=
      Subset.antisymm (iUnion_subset fun _ => Subset.rfl)
        (subset_iUnion (fun i => (D.ball i).sphereMap '' C.carrier) ())
    rw [hSb, D.boundary_eq', image_union, e, image_image, image_image, hKc]
    congr 1
    refine image_congr fun p hp => ?_
    rw [hsph]
    exact congrArg g (hDb p (sphere_subset_closedBall p.2))
  · rintro ρ hρ _ ⟨v, hv, rfl⟩
    rw [tangentMap_ray h ⟨hr.1.trans_le hρ.1, hρ.2⟩ (hprojf v hv), hSn, hnor]
    exact ⟨_, ⟨v, hv, ρ, hρ, rfl⟩, rfl⟩

variable {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The points of the cable lie in the tube. -/
theorem mem_closedTube_of_mem_cable {p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : p ∈ (cable T k).carrier) : p ∈ T.closedTube := by
  obtain ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩ := hp
  refine mem_iUnion.2 ⟨a.1, (a.direction * t, a.point), ⟨mem_univ _, ?_⟩, rfl⟩
  exact mem_closedBall_zero_iff.2 (norm_point_lt_one a).le

omit [T2Space W] in
/-- The cores and their rays are disjoint from the rays over a link off the tube. -/
theorem disjoint_profileCarrier (h : IsHandleMaps o T g η) {C : SphereLink}
    (hC : Disjoint C.carrier T.closedTube) {r : ℝ} (hr : 0 < r) {z : Strand k → ℂ → ℂ}
    (hz : IsCoreProfile k z) :
    Disjoint (profileCarrier g η T r z) {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r 1,
      x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))} := by
  have hoff : ∀ p ∈ C.carrier, p ∉ T.closedTube := fun p hp => disjoint_left.1 hC hp
  have hle : ∀ (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ ρ ∈ Icc r 1,
      ‖ρ • (p : EuclideanSpace ℝ (Fin 4))‖ = ρ := fun p ρ hρ => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hr.le.trans hρ.1)]
  have key : ∀ (p q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), ∀ ρ ∈ Icc r 1, ∀ τ ∈ Icc r 1,
      ρ • (p : EuclideanSpace ℝ (Fin 4)) = τ • (q : EuclideanSpace ℝ (Fin 4)) → p = q := by
    intro p q ρ hρ τ hτ e
    have hn := congrArg norm e
    rw [hle p ρ hρ, hle q τ hτ] at hn
    subst hn
    exact Subtype.ext (smul_right_injective _ (hr.trans_le hρ.1).ne' e)
  rw [disjoint_left]
  rintro x (⟨a, t, ρ, hρ, rfl⟩ | ⟨a, w, hw, rfl⟩) ⟨p, hp, τ, hτ, e⟩
  · have e' := h.injOn_ball (mem_closedBall_zero_iff.2 ((hle _ ρ hρ).le.trans hρ.2))
      (mem_closedBall_zero_iff.2 ((hle p τ hτ).le.trans hτ.2)) e
    refine hoff p hp ?_
    rw [← key _ p ρ hρ τ hτ e']
    exact mem_iUnion.2 ⟨a.1, (t, a.point),
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_point_lt_one a).le⟩, rfl⟩
  · obtain ⟨δ, ⟨-, hδ, -⟩, -, -, hzd⟩ := hz
    have hz1 : ‖z a w‖ ≤ 1 := by
      have h1 := norm_le_norm_add_norm_sub' (z a w) a.point
      linarith [hzd a w hw, hδ a]
    obtain ⟨-, e'⟩ := (h.ball_eq_handle_iff ((hle p τ hτ).le.trans hτ.2)
      ⟨hw, mem_closedBall_zero_iff.2 hz1⟩).1 e.symm
    refine hoff p hp ?_
    have hτ1 := congrArg norm e'
    rw [hle p τ hτ, norm_eq_of_mem_sphere] at hτ1
    rw [hτ1, one_smul] at e'
    rw [Subtype.ext e']
    exact mem_iUnion.2 ⟨a.1, (_, z a w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hz1⟩, rfl⟩

omit [T2Space W] in
/-- A shrunk 0-handle determines its radius. -/
theorem radius_eq (h : IsHandleMaps o T g η) {f : EuclideanSpace ℝ (Fin 4) → W} {r s : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hfr : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, f p = g (r • p))
    (hfs : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, f p = g (s • p)) : r = s := by
  have e0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by simp [PiLp.norm_single]
  have hle : ∀ t ∈ Ioo (0 : ℝ) 1, t • EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈
      closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun t ht => by
    rw [mem_closedBall_zero_iff, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg ht.1.le]
    exact ht.2.le
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0)
    (h.injOn_ball (hle r hr) (hle s hs) ((hfr _ e0).symm.trans (hfs _ e0)))

/-- **The cylinder can be added.**  With a framed link `C` off the tube, a filling by parallel
cores and the cylinder over `C` make a filling relative to the image of `C` in the boundary, with
the cable and `C` as input link. -/
theorem exists_filling_union_cylinder
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hF : IsCoreFilling g η T F) {C : SphereLink} (hC : Disjoint C.carrier T.closedTube)
    {K : OrientedFramedLink (𝓡∂ 4) W}
    (hK : C.IsMappedTo (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g p) K)
    {J : SphereLink} (hJ : J.tangents = (cable T k).tangents ∪ C.tangents)
    (hJ' : J.framing = (cable T k).framing ∪ C.framing) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p)) :
    ∃ G : Filling o K fun _ : Fin 1 => J, G.ball = F.ball ∧
      G.surface.carrier = F.surface.carrier ∪ {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r 1,
        x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))} ∧
      ∀ ρ ∈ Icc r 1, tangentMap (𝓡 3) (𝓡∂ 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        g (ρ • (p : EuclideanSpace ℝ (Fin 4)))) '' C.framing ⊆ G.surface.normal := by
  obtain ⟨h, r', hr', hb', z, hz, hFc⟩ := isCoreFilling_iff_of_empty.1 hF
  obtain rfl := radius_eq h hr' hr hb' hb
  obtain ⟨K', S, hK', hSc, hSb, hScr, hSbd, hSout, hSfr, hSB, hSn⟩ := exists_cylinder h C hC hr hb
  obtain rfl : K' = K := OrientedFramedLink.ext (hK'.1.symm.trans hK.1) (hK'.2.symm.trans hK.2)
  have hJc : J.carrier = (cable T k).carrier ∪ C.carrier := by
    rw [OrientedFramedLink.carrier, hJ, image_union]
    rfl
  have hdis : Disjoint F.surface.carrier S.carrier := by
    rw [hFc, hSc]
    exact disjoint_profileCarrier h hC hr.1 hz
  obtain ⟨U, hUc, hUb, hUf, hUn⟩ := F.surface.exists_union S hdis
  have he : (OrientedFramedLink.empty (𝓡∂ 4) W).carrier = ∅ := by
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]
  have hball : ∀ i, F.ball i = F.ball 0 := fun i => by rw [Subsingleton.elim i 0]
  refine ⟨{
    ball := F.ball
    surface := U
    disjoint' := F.disjoint'
    inter_image' := fun i => ?_
    crosses' := fun i => ⟨?_, fun v hv => ?_, ?_⟩
    inter_boundary' := ?_
    crosses_boundary' := fun v hv => ?_
    framing_boundary' := fun v hv => ⟨hUn ▸ Or.inr (hSfr hv).1, (hSfr hv).2⟩
    boundary_eq' := ?_ }, rfl, by rw [hUc, hSc],
    fun ρ hρ => (hSn ρ hρ).trans (hUn ▸ subset_union_right)⟩
  · rw [hUc, union_inter_distrib_right, F.inter_image' i, hball i, hSb, hJc, image_union]
  · rw [hUc, union_inter_distrib_right, (F.crosses' i).1, hball i, hScr.1, hJc, image_union]
  · rw [hJ] at hv
    rcases hv with hv | hv
    · obtain ⟨a, ha, hf⟩ := (F.crosses' i).2.1 v hv
      exact ⟨a, ha, hUf ▸ Or.inl hf⟩
    · obtain ⟨a, ha, hf⟩ := hScr.2.1 v hv
      exact ⟨a, ha, hUf ▸ Or.inr (hball i ▸ hf)⟩
  · rw [hJ', image_union, hUn]
    exact union_subset_union (F.crosses' i).2.2 (hball i ▸ hScr.2.2)
  · rw [hUc, union_inter_distrib_right, F.inter_boundary', he, empty_union, hSbd]
  · obtain ⟨a, ha, hf⟩ := hSout v hv
    exact ⟨a, ha, hUf ▸ Or.inr hf⟩
  · have e : ∀ A : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        (⋃ i, (F.ball i).sphereMap '' A) = (F.ball 0).sphereMap '' A := fun A =>
      Subset.antisymm (iUnion_subset fun i => (hball i ▸ Subset.rfl))
        (subset_iUnion (fun i => (F.ball i).sphereMap '' A) 0)
    rw [hUb, F.boundary_eq', he, empty_union, hSB, e, e, hJc, image_union, union_left_comm]

omit [T2Space W] in
/-- The rays over a framed link outside the ball of radius `r` form a compact set. -/
theorem isCompact_rays (h : IsHandleMaps o T g η) (C : SphereLink) {r : ℝ} (hr : 0 < r) :
    IsCompact {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r 1,
      x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))} := by
  have hC : IsCompact C.carrier := by
    obtain ⟨n, ⟨e⟩⟩ := C.exists_homeomorph_carrier
    exact isCompact_iff_compactSpace.2 e.compactSpace
  have e : {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r 1, x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))} =
      g '' ((fun q : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        q.1 • (q.2 : EuclideanSpace ℝ (Fin 4))) '' (Icc r 1 ×ˢ C.carrier)) := by
    ext x
    constructor
    · rintro ⟨p, hp, ρ, hρ, rfl⟩
      exact ⟨_, ⟨(ρ, p), ⟨hρ, hp⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨⟨ρ, p⟩, ⟨hρ, hp⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, ρ, hρ, rfl⟩
  rw [e]
  refine ((isCompact_Icc.prod hC).image (by fun_prop)).image_of_continuousOn
    (h.continuousOn_ball.mono ?_)
  rintro _ ⟨⟨ρ, p⟩, ⟨hρ, -⟩, rfl⟩
  rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (hr.le.trans hρ.1)]
  exact hρ.2

omit [T2Space W] in
/-- The cores and their rays form a compact set. -/
theorem isCompact_profileCarrier (h : IsHandleMaps o T g η) {r : ℝ} (hr : 0 < r)
    {z : Strand k → ℂ → ℂ} (hz : IsCoreProfile k z) : IsCompact (profileCarrier g η T r z) := by
  refine IsCompact.union ?_ ?_
  · convert isCompact_rays h (cable T k) hr using 1
    ext x
    constructor
    · rintro ⟨a, t, ρ, hρ, rfl⟩
      refine ⟨T a.1 (t, a.point), ⟨_, ⟨a, a.direction * t, 1, one_pos, rfl⟩, ?_⟩, ρ, hρ, rfl⟩
      show strandCurve T a (a.direction * t) = _
      rcases a.direction_eq with h | h <;> simp [strandCurve, h]
    · rintro ⟨_, ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩, ρ, hρ, rfl⟩
      exact ⟨a, a.direction * t, ρ, hρ, rfl⟩
  · obtain ⟨δ, ⟨-, hδ, -⟩, hzc, -, hzd⟩ := hz
    have e : {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)} =
        ⋃ a : Strand k, (fun w => η a.1 (w, z a w)) '' closedBall (0 : ℂ) 1 := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_image, eq_comm]
    rw [e]
    refine isCompact_iUnion fun a => (isCompact_closedBall 0 1).image_of_continuousOn
      ((h.continuousOn_handle a.1).comp (continuousOn_id.prodMk (hzc a).1) fun w hw => ⟨hw, ?_⟩)
    have h1 := norm_le_norm_add_norm_sub' (z a w) a.point
    exact mem_closedBall_zero_iff.2 (by linarith [hzd a w hw, hδ a])

/-- **The cylinder can be taken away.**  A filling relative to a link in the boundary whose surface
consists of parallel cores and of the cylinder over the link is one by parallel cores after the
cylinder has been removed. -/
theorem exists_filling_of_union_cylinder (h : IsHandleMaps o T g η) {C : SphereLink}
    (hC : Disjoint C.carrier T.closedTube) {K : OrientedFramedLink (𝓡∂ 4) W}
    (hK : C.IsMappedTo (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g p) K)
    {J : SphereLink} (hJ : J.tangents = (cable T k).tangents ∪ C.tangents)
    (hJ' : J.framing = (cable T k).framing ∪ C.framing) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    {z : Strand k → ℂ → ℂ} (hz : IsCoreProfile k z) {G : Filling o K fun _ : Fin 1 => J}
    (hb : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball 0).toFun p = g (r • p))
    (hG : G.surface.carrier = profileCarrier g η T r z ∪ {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r 1,
      x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))}) :
    ∃ F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k,
      F.ball = G.ball ∧ F.surface.carrier = profileCarrier g η T r z := by
  set A := profileCarrier g η T r z with hA
  set B := {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r 1, x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))}
  have hAB : Disjoint A B := disjoint_profileCarrier h hC hr.1 hz
  have hBc : IsClosed B := (isCompact_rays h C hr.1).isClosed
  have hlies : ∀ x ∈ A, G.surface.LiesInAt A x := fun x hx =>
    ⟨Bᶜ, hBc.isOpen_compl.mem_nhds (disjoint_left.1 hAB hx), fun y hy =>
      ((hG ▸ hy.1 : y ∈ A ∪ B)).resolve_right hy.2⟩
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := G.surface.exists_cut
    (isCompact_profileCarrier h hr.1 hz).isClosed fun x hx => Or.inl (hlies x hx.2)
  have hSA : S.carrier = A := by
    rw [hSc, hG]
    exact inter_eq_right.2 subset_union_left
  have hball : ∀ i, G.ball i = G.ball 0 := fun i => by rw [Subsingleton.elim i 0]
  have hsph : ∀ (i : Fin 1) (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (G.ball i).sphereMap p = g (r • (p : EuclideanSpace ℝ (Fin 4))) := fun i p => by
    rw [hball]
    exact hb p (sphere_subset_closedBall p.2)
  have hin : ∀ i, ∀ p ∈ (cable T k).carrier, (G.ball i).sphereMap p ∈ A := by
    rintro i _ ⟨v, ⟨a, t, c, -, rfl⟩, rfl⟩
    exact Or.inl ⟨a, a.direction * t, r, ⟨le_rfl, hr.2.le⟩, hsph i _⟩
  have hout : ∀ i, ∀ p ∈ C.carrier, (G.ball i).sphereMap p ∉ A := fun i p hp hpA =>
    disjoint_left.1 hAB hpA ⟨p, hp, r, ⟨le_rfl, hr.2.le⟩, hsph i p⟩
  have hJc : J.carrier = (cable T k).carrier ∪ C.carrier := by
    rw [OrientedFramedLink.carrier, hJ, image_union]
    rfl
  have hcut : ∀ i, (G.ball i).sphereMap '' J.carrier ∩ A =
      (G.ball i).sphereMap '' (cable T k).carrier := fun i => by
    rw [hJc]
    ext x
    constructor
    · rintro ⟨⟨p, hp | hp, rfl⟩, hx⟩
      exacts [⟨p, hp, rfl⟩, absurd hx (hout i p hp)]
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, Or.inl hp, rfl⟩, hin i p hp⟩
  have hKB : K.carrier ⊆ B := by
    rw [OrientedFramedLink.carrier_eq_image hK]
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨p, hp, 1, ⟨hr.2.le, le_rfl⟩, by rw [one_smul]⟩
  have he : (OrientedFramedLink.empty (𝓡∂ 4) W).carrier = ∅ := by
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]
  have hAG : ∀ X : Set W, S.carrier ∩ X = (G.surface.carrier ∩ X) ∩ A := fun X => by
    rw [hSc, inter_right_comm]
  refine ⟨{
    ball := G.ball
    surface := S
    disjoint' := G.disjoint'
    inter_image' := fun i => by rw [hAG, G.inter_image' i, hcut]
    crosses' := fun i => ⟨by rw [hAG, (G.crosses' i).1, hcut], fun v hv => ?_, ?_⟩
    inter_boundary' := ?_
    crosses_boundary' := fun v hv => hv.elim
    framing_boundary' := empty_subset _
    boundary_eq' := ?_ }, rfl, hSA⟩
  · obtain ⟨a, ha, hf⟩ := (G.crosses' i).2.1 v (hJ ▸ Or.inl hv)
    exact ⟨a, ha, hSf ▸ ⟨hf, hin i _ ⟨v, hv, rfl⟩⟩⟩
  · rintro _ ⟨v, hv, rfl⟩
    rw [hSn]
    refine ⟨(G.crosses' i).2.2 ⟨v, hJ' ▸ Or.inl hv, rfl⟩, ?_⟩
    obtain ⟨a, t, rfl⟩ := hv
    exact Or.inl ⟨a, t, r, ⟨le_rfl, hr.2.le⟩, hsph i _⟩
  · rw [hAG, G.inter_boundary', he]
    exact disjoint_iff_inter_eq_empty.1 (hAB.symm.mono_left hKB)
  · have hn : {x | x ∈ G.surface.carrier ∩ A ∧ ¬ G.surface.LiesInAt A x} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => hx.2 (hlies x hx.1.2)
    rw [hSb, hn, union_empty, G.boundary_eq', union_inter_distrib_right,
      disjoint_iff_inter_eq_empty.1 (hAB.symm.mono_left hKB), iUnion_inter, he]
    exact congrArg _ (iUnion_congr hcut)

/-- The cylinder over the link `C` from the sphere of radius `r` in the 0-handle to the boundary. -/
def linkCylinder (g : EuclideanSpace ℝ (Fin 4) → W) (C : SphereLink) (r : ℝ) : Set W :=
  {x | ∃ p ∈ C.carrier, ∃ ρ ∈ Icc r 1, x = g (ρ • (p : EuclideanSpace ℝ (Fin 4)))}

/-- The framing of the cylinder over `C`: at every radius the image of the framing of `C`. -/
def linkCylinderField (g : EuclideanSpace ℝ (Fin 4) → W) (C : SphereLink) (r : ℝ) :
    Set (TangentBundle (𝓡∂ 4) W) :=
  ⋃ ρ ∈ Icc r 1, tangentMap (𝓡 3) (𝓡∂ 4) (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    g (ρ • (p : EuclideanSpace ℝ (Fin 4)))) '' C.framing

/-- The framed link `K` is the image of the framed link `C` of the 3-sphere, which lies off the
closed tube, and `J` is the cable of `T` together with `C`. -/
structure IsAddedLink (g : EuclideanSpace ℝ (Fin 4) → W) (T : Knot.Tube L)
    (k : (Fin m → ℕ) × (Fin m → ℕ)) (C J : SphereLink) (K : OrientedFramedLink (𝓡∂ 4) W) :
    Prop where
  disjoint : Disjoint C.carrier T.closedTube
  isMappedTo : C.IsMappedTo (fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g p) K
  tangents_eq : J.tangents = (cable T k).tangents ∪ C.tangents
  framing_eq : J.framing = (cable T k).framing ∪ C.framing

/-- **Links in the boundary.**  A framed link `C` off the tube has an image in the boundary of the
handlebody, and a union with the cable. -/
theorem exists_isAddedLink (h : IsHandleMaps o T g η) (k : (Fin m → ℕ) × (Fin m → ℕ))
    {C : SphereLink} (hC : Disjoint C.carrier T.closedTube) :
    ∃ (K : OrientedFramedLink (𝓡∂ 4) W) (J : SphereLink),
      K.carrier ⊆ (𝓡∂ 4).boundary W ∧ IsAddedLink g T k C J K := by
  obtain ⟨b, hb⟩ := exists_ball_smul h (r := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨K, S, hK, -, -, -, hS, -⟩ :=
    exists_cylinder h C hC (r := 1 / 2) ⟨by norm_num, by norm_num⟩ fun p _ => hb p
  obtain ⟨J, hJ, hJ'⟩ := (cable T k).exists_union C
    (hC.symm.mono_left fun p hp => mem_closedTube_of_mem_cable hp)
  exact ⟨K, J, hS ▸ inter_subset_right, hC, hK, hJ, hJ'⟩

omit [T2Space W] in
/-- The union with the cable determines the numbers of copies, the added link and its image. -/
theorem IsAddedLink.unique {k' : (Fin m → ℕ) × (Fin m → ℕ)} {C C' J : SphereLink}
    {K K' : OrientedFramedLink (𝓡∂ 4) W} (h : IsAddedLink g T k C J K)
    (h' : IsAddedLink g T k' C' J K') : k = k' ∧ C = C' ∧ K = K' := by
  have hcut : ∀ {l : (Fin m → ℕ) × (Fin m → ℕ)} {D : SphereLink}
      {M : OrientedFramedLink (𝓡∂ 4) W}, IsAddedLink g T l D J M →
        D.tangents = {v ∈ J.tangents | v.proj ∉ T.closedTube} ∧
        D.framing = {v ∈ J.framing | v.proj ∉ T.closedTube} ∧
        (cable T l).carrier = J.carrier ∩ T.closedTube := by
    intro l D M hD
    have hoff : ∀ p ∈ D.carrier, p ∉ T.closedTube := fun p hp => disjoint_left.1 hD.disjoint hp
    have hcab : ∀ p ∈ (cable T l).carrier, p ∈ T.closedTube := fun p => mem_closedTube_of_mem_cable
    refine ⟨Set.ext fun v => ?_, Set.ext fun v => ?_, Set.ext fun p => ?_⟩
    · rw [mem_ofPred_eq, hD.tangents_eq]
      exact ⟨fun hv => ⟨Or.inr hv, hoff _ ⟨v, hv, rfl⟩⟩, fun hv =>
        hv.1.resolve_left fun hv' => hv.2 (hcab _ ⟨v, hv', rfl⟩)⟩
    · rw [mem_ofPred_eq, hD.framing_eq]
      exact ⟨fun hv => ⟨Or.inr hv, hoff _ (D.proj_mem_carrier_of_mem_framing hv)⟩, fun hv =>
        hv.1.resolve_left fun hv' =>
          hv.2 (hcab _ ((cable T l).proj_mem_carrier_of_mem_framing hv'))⟩
    · rw [OrientedFramedLink.carrier, OrientedFramedLink.carrier, hD.tangents_eq, image_union]
      exact ⟨fun hp => ⟨Or.inl hp, hcab p hp⟩, fun hp => hp.1.resolve_right fun hp' =>
        hoff p hp' hp.2⟩
  obtain ⟨h1, h2, h3⟩ := hcut h
  obtain ⟨h1', h2', h3'⟩ := hcut h'
  obtain rfl : C = C' := OrientedFramedLink.ext (h1.trans h1'.symm) (h2.trans h2'.symm)
  exact ⟨eq_of_carrier_cable_eq (h3.trans h3'.symm), rfl,
    OrientedFramedLink.ext (h.isMappedTo.1.symm.trans h'.isMappedTo.1)
      (h.isMappedTo.2.symm.trans h'.isMappedTo.2)⟩

omit [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  [T2Space W] in
/-- The parallel cores with their rays and the cylinder over `C` are the rays over the whole input
link with the parts of the cores in the handles. -/
theorem profileCarrier_union_linkCylinder {C J : SphereLink}
    (hJ : J.tangents = (cable T k).tangents ∪ C.tangents) (r : ℝ) (z : Strand k → ℂ → ℂ) :
    profileCarrier g η T r z ∪ linkCylinder g C r = linkCylinder g J r ∪
      {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)} := by
  have hJc : J.carrier = (cable T k).carrier ∪ C.carrier := by
    rw [OrientedFramedLink.carrier, hJ, image_union]
    rfl
  rw [profileCarrier, union_right_comm]
  refine congrArg (· ∪ _) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro (⟨a, t, ρ, hρ, rfl⟩ | ⟨p, hp, ρ, hρ, rfl⟩)
    exacts [⟨_, hJc ▸ Or.inl (mem_carrier_cable.2 ⟨a, t, rfl⟩), ρ, hρ, rfl⟩,
      ⟨p, hJc ▸ Or.inr hp, ρ, hρ, rfl⟩]
  · rintro ⟨p, hp, ρ, hρ, rfl⟩
    rcases hJc ▸ hp with hp | hp
    · obtain ⟨a, t, rfl⟩ := mem_carrier_cable.1 hp
      exact Or.inl ⟨a, t, ρ, hρ, rfl⟩
    · exact Or.inr ⟨p, hp, ρ, hρ, rfl⟩

/-- **Fillings by cores relative to a link in the boundary** are parallel cores together with the
cylinder over the link, framed as a product. -/
theorem isCoreFilling_iff_cylinder {J : SphereLink} {K : OrientedFramedLink (𝓡∂ 4) W}
    {G : Filling o K fun _ : Fin 1 => J} :
    IsCoreFilling g η T G ↔ ∃ (k : (Fin m → ℕ) × (Fin m → ℕ)) (C : SphereLink)
      (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k),
      IsAddedLink g T k C J K ∧ IsCoreFilling g η T F ∧ F.ball = G.ball ∧ ∃ r ∈ Ioo (0 : ℝ) 1,
        (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p)) ∧
          G.surface.carrier = F.surface.carrier ∪ linkCylinder g C r ∧
          linkCylinderField g C r ⊆ G.surface.normal := by
  constructor
  · rintro ⟨h, r, hr, hb, k, C, z, ⟨hJ, hJ', hC, hK, hn⟩, hz, hG⟩
    have hG' := hG.trans (profileCarrier_union_linkCylinder hJ r z).symm
    obtain ⟨F, hFb, hF⟩ := exists_filling_of_union_cylinder h hC hK hJ hJ' hr hz hb hG'
    have hb' := hFb ▸ hb
    exact ⟨k, C, F, ⟨hC, hK, hJ, hJ'⟩, isCoreFilling_iff_of_empty.2 ⟨h, r, hr, hb', z, hz, hF⟩, hFb,
      r, hr, hb', hG'.trans (congrArg (· ∪ _) hF.symm), iUnion₂_subset hn⟩
  · rintro ⟨k, C, F, ⟨hC, hK, hJ, hJ'⟩, hF, hFb, r, hr, hb, hG, hn⟩
    obtain ⟨h, s, hs, hb', z, hz, hFc⟩ := isCoreFilling_iff_of_empty.1 hF
    obtain rfl := radius_eq h hs hr hb' hb
    exact ⟨h, s, hs, hFb ▸ hb, k, C, z, ⟨hJ, hJ', hC, hK, iUnion₂_subset_iff.1 hn⟩, hz,
      (hG.trans (congrArg (· ∪ _) hFc)).trans (profileCarrier_union_linkCylinder hJ s z)⟩

/-- **The cylinder over a link in the boundary can be added** to parallel cores. -/
theorem exists_isCoreFilling_of_isAddedLink (h : IsHandleMaps o T g η) {C J : SphereLink}
    {K : OrientedFramedLink (𝓡∂ 4) W} (hK : IsAddedLink g T k C J K) {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ G : Filling o K fun _ : Fin 1 => J, IsCoreFilling g η T G ∧
      ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (G.ball 0).toFun p = g (r • p) := by
  obtain ⟨H, F, hF, hF'⟩ := h.exists_isCoreFilling k hr
  obtain ⟨G, hGb, hG, hn⟩ := exists_filling_union_cylinder hF' hK.1 hK.2 hK.3 hK.4 hr hF.2.1
  exact ⟨G, isCoreFilling_iff_cylinder.2
    ⟨k, C, F, hK, hF', hGb.symm, r, hr, hF.2.1, hG, iUnion₂_subset hn⟩, hGb ▸ hF.2.1⟩

end FurtherNotions

end

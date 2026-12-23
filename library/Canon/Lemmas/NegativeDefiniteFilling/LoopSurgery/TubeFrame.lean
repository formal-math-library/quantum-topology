/-
Vectors of a tube about a loop and of a tube about a sphere, read in Euclidean coordinates.
-/
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.Basic
import Canon.Lemmas.NegativeDefiniteFilling.LoopSurgery.BeltModel
import Canon.Lemmas.Surface.TorusOrientation
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Frames of the two tubes

The circle lies in the plane and the sphere in space, so a point of either tube has coordinates
in `ℝ³ × ℝ²`, and the tubes extend to maps defined where the factor of the core does not vanish.
Their differentials read the vectors at a point of the tube about the loop as pairs `(x, t)` and
those at a point `(u, z)` of the tube about the sphere as pairs orthogonal to `u`.  The exchange
becomes the differential of `(a, θ) ↦ (a / |a|, |a| θ)` in these coordinates.

## Main definitions

* `FloerAnalysis.LoopSurgery.loopRead`, `FloerAnalysis.LoopSurgery.loopLift`.
* `FloerAnalysis.LoopSurgery.beltRead`, `FloerAnalysis.LoopSurgery.beltLift`.

## Main results

* `FloerAnalysis.LoopSurgery.IsLoopExchange.beltRead_mfderiv`: the exchange in these coordinates.
* `FloerAnalysis.LoopSurgery.IsLoopTube.loopLift_orientation`: the standard basis is positive.
-/

open Set Function Filter Metric Module Manifold.CircleSurgery
open scoped Manifold ContDiff Topology RealInnerProductSpace

noncomputable section

namespace FloerAnalysis

/-- The tangent map of a map smooth on an open set is continuous over it. -/
theorem continuousAt_tangentMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] {f : M → M'} {O : Set M}
    (hO : IsOpen O) (hf : ∀ x ∈ O, ContMDiffAt I I' 1 f x) {p : TangentBundle I M}
    (hp : p.1 ∈ O) : ContinuousAt (tangentMap I I' f) p := by
  have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' O : Set (TangentBundle I M)) :=
    hO.preimage (FiberBundle.continuous_proj _ _)
  have hf' : ContMDiffOn I I' 1 f O := fun x hx => (hf x hx).contMDiffWithinAt
  refine ((hf'.continuousOn_tangentMapWithin le_rfl hO.uniqueMDiffOn).continuousAt
    (hopen.mem_nhds hp)).congr ?_
  filter_upwards [hopen.mem_nhds hp] with q hq
  simp only [tangentMapWithin, tangentMap, mfderivWithin_of_isOpen hO hq]

/-- Two vectors with the same coordinates over equal points are equal. -/
theorem tangentBundle_mk_eq {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    {x y : X} (h : x = y) {v : TangentSpace (𝓡∂ 4) x} {w : TangentSpace (𝓡∂ 4) y}
    (hvw : (v : EuclideanSpace ℝ (Fin 4)) = w) :
    (⟨x, v⟩ : TangentBundle (𝓡∂ 4) X) = ⟨y, w⟩ := by
  subst h
  exact congrArg _ hvw

namespace LoopSurgery

/-- The direction of a vector of the plane, on the circle. -/
def planeDir (w : Vec2) : Circle :=
  PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm w)

theorem planeDir_circleVector (θ : Circle) : planeDir (circleVector θ) = θ := by
  rw [planeDir, circleVector, LinearIsometryEquiv.symm_apply_apply]
  simpa using PlanarDomain.dir_mul_coe one_pos θ

theorem contMDiffAt_planeDir {w : Vec2} (hw : w ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Vec2) (𝓡 1) ∞ planeDir w :=
  ContMDiffAt.comp (g := PlanarDomain.dir)
    (f := fun w : Vec2 => Complex.orthonormalBasisOneI.repr.symm w) w
    (PlanarDomain.contMDiffAt_dir fun h => hw
      (Complex.orthonormalBasisOneI.repr.symm.injective (h.trans (map_zero _).symm)))
    Complex.orthonormalBasisOneI.repr.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffAt

/-- A point `exp (i s)` moves at the velocity given by the quarter turn. -/
theorem hasDerivAt_circleVector_exp (s : ℝ) :
    HasDerivAt (fun r => circleVector (Circle.exp r)) (planeTurn (circleVector (Circle.exp s)))
      s := by
  have h : HasDerivAt (fun r : ℝ => Complex.exp (r * Complex.I))
      (Complex.exp (s * Complex.I) * Complex.I) s := by
    simpa using ((hasDerivAt_id s).ofReal_comp.mul_const Complex.I).cexp
  have h2 := Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivAt
    s h
  have hval : planeTurn (circleVector (Circle.exp s)) =
      Complex.orthonormalBasisOneI.repr (Complex.exp (s * Complex.I) * Complex.I) := by
    ext i
    fin_cases i <;> simp [planeTurn_apply, circleVector, Circle.coe_exp,
      Complex.orthonormalBasisOneI_repr_apply]
  rw [hval]
  exact h2.congr_of_eventuallyEq (Eventually.of_forall fun r => by
    simp [circleVector, Circle.coe_exp])

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {X' : Type} [TopologicalSpace X']
  [ChartedSpace (EuclideanHalfSpace 4) X'] [IsManifold (𝓡∂ 4) ∞ X']
  {oX' : Manifold.Orientation (𝓡∂ 4) X'}

/-- The tube about a loop on `ℝ³ × (ℝ² ∖ 0)`. -/
def loopSide (T : LoopModel → X) (q : Vec3 × Vec2) : X := T (q.1, planeDir q.2)

/-- The coordinates in `ℝ³ × ℝ²` of a point of a tube about a loop. -/
def loopCoords (T : LoopModel → X) (y : X) : Vec3 × Vec2 :=
  ((invFun T y).1, circleVector (invFun T y).2)

/-- The pair of a vector at a point of a tube about a loop. -/
def loopRead (T : LoopModel → X) (y : X) : TangentSpace (𝓡∂ 4) y →L[ℝ] TubeVector :=
  (ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ Vec3 Vec2)
    ((innerSL ℝ (planeTurn (loopCoords T y).2)).comp (ContinuousLinearMap.snd ℝ Vec3 Vec2))).comp
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) (loopCoords T) y :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] Vec3 × Vec2)

/-- The vector of a pair at a point of a tube about a loop. -/
def loopLift (T : LoopModel → X) (y : X) : TubeVector →L[ℝ] TangentSpace (𝓡∂ 4) y :=
  (mfderiv 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) (loopSide T) (loopCoords T y) :
    Vec3 × Vec2 →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    ((ContinuousLinearMap.fst ℝ Vec3 ℝ).prod
      ((ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight (planeTurn (loopCoords T y).2)))

/-- The tube about a sphere on `(ℝ³ ∖ 0) × ℝ²`. -/
def beltSide (F : BeltModel → X') (q : Vec3 × Vec2) : X' :=
  F (Schoenflies.sphereRetraction 2 q.1, q.2)

/-- The coordinates in `ℝ³ × ℝ²` of a point of a tube about a sphere. -/
def beltCoords (F : BeltModel → X') (y : X') : Vec3 × Vec2 :=
  have : Nonempty BeltModel := ⟨(⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  (((invFun F y).1 : Vec3), (invFun F y).2)

/-- The pair of a vector at a point of a tube about a sphere. -/
def beltRead (F : BeltModel → X') (y : X') : TangentSpace (𝓡∂ 4) y →L[ℝ] Vec3 × Vec2 :=
  (mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) (beltCoords F) y : EuclideanSpace ℝ (Fin 4) →L[ℝ] Vec3 × Vec2)

/-- The vector of a pair at a point of a tube about a sphere. -/
def beltLift (F : BeltModel → X') (y : X') : Vec3 × Vec2 →L[ℝ] TangentSpace (𝓡∂ 4) y :=
  (mfderiv 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) (beltSide F) (beltCoords F y) :
    Vec3 × Vec2 →L[ℝ] EuclideanSpace ℝ (Fin 4))

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- A local inverse on the image of an injective local diffeomorphism is smooth. -/
theorem contMDiffAt_invFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [Nonempty M] {f : M → X} (hf : IsLocalDiffeomorph I (𝓡∂ 4) ∞ f)
    (hi : Injective f) (p : M) : ContMDiffAt (𝓡∂ 4) I ∞ (invFun f) (f p) := by
  refine ((hf p).localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hf p).localInverse.open_source.mem_nhds (hf p).localInverse_mem_source] with y hy
  exact (congrArg (invFun f) ((hf p).localInverse_right_inv hy)).symm.trans
    (leftInverse_invFun hi _)

variable {T : LoopModel → X} {F : BeltModel → X'}

theorem IsLoopTube.loopCoords_apply (hT : IsLoopTube oX T) (p : LoopModel) :
    loopCoords T (T p) = (p.1, circleVector p.2) := by
  simp [loopCoords, leftInverse_invFun hT.injective p]

theorem IsBeltTube.beltCoords_apply (hF : IsBeltTube oX' F) (q : BeltModel) :
    beltCoords F (F q) = ((q.1 : Vec3), q.2) := by
  have : Nonempty BeltModel := ⟨q⟩
  simp [beltCoords, leftInverse_invFun hF.injective q]

/-- The coordinates invert the extended tube. -/
theorem IsLoopTube.loopSide_loopCoords (hT : IsLoopTube oX T) {y : X} (hy : y ∈ range T) :
    loopSide T (loopCoords T y) = y := by
  obtain ⟨p, rfl⟩ := hy
  rw [hT.loopCoords_apply, loopSide, planeDir_circleVector]

/-- The coordinates invert the extended tube. -/
theorem IsBeltTube.beltSide_beltCoords (hF : IsBeltTube oX' F) {y : X'} (hy : y ∈ range F) :
    beltSide F (beltCoords F y) = y := by
  obtain ⟨q, rfl⟩ := hy
  rw [hF.beltCoords_apply, beltSide, Schoenflies.sphereRetraction_coe]

theorem IsLoopTube.loopCoords_snd_ne (hT : IsLoopTube oX T) {y : X} (hy : y ∈ range T) :
    (loopCoords T y).2 ≠ 0 := by
  obtain ⟨p, rfl⟩ := hy
  rw [hT.loopCoords_apply]
  intro h
  simpa [norm_circleVector] using congrArg norm (show circleVector p.2 = 0 from h)

theorem IsBeltTube.norm_beltCoords_fst (hF : IsBeltTube oX' F) {y : X'} (hy : y ∈ range F) :
    ‖(beltCoords F y).1‖ = 1 := by
  obtain ⟨q, rfl⟩ := hy
  rw [hF.beltCoords_apply]
  exact norm_eq_of_mem_sphere q.1

theorem IsLoopTube.contMDiffAt_loopCoords (hT : IsLoopTube oX T) {y : X} (hy : y ∈ range T) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) ∞ (loopCoords T) y := by
  obtain ⟨p, rfl⟩ := hy
  have h := contMDiffAt_invFun hT.isLocalDiffeomorph hT.injective p
  exact (contMDiffAt_fst.comp _ h).prodMk_space
    ((contMDiff_circleVector.contMDiffAt.comp _ contMDiffAt_snd).comp _ h)

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

theorem IsBeltTube.contMDiffAt_beltCoords (hF : IsBeltTube oX' F) {y : X'} (hy : y ∈ range F) :
    ContMDiffAt (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) ∞ (beltCoords F) y := by
  obtain ⟨q, rfl⟩ := hy
  have : Nonempty BeltModel := ⟨q⟩
  have h := contMDiffAt_invFun hF.isLocalDiffeomorph hF.injective q
  exact ((contMDiff_coe_sphere.contMDiffAt.comp _ contMDiffAt_fst).comp _ h).prodMk_space
    (contMDiffAt_snd.comp _ h)

theorem IsLoopTube.contMDiffAt_loopSide (hT : IsLoopTube oX T) {q : Vec3 × Vec2} (hq : q.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) ∞ (loopSide T) q := by
  refine hT.isLocalDiffeomorph.contMDiff.contMDiffAt.comp q ?_
  exact (contDiff_fst.contMDiff.contMDiffAt).prodMk
    (ContMDiffAt.comp (g := planeDir) (f := Prod.snd) q (contMDiffAt_planeDir hq)
      contDiff_snd.contMDiff.contMDiffAt)

theorem IsBeltTube.contMDiffAt_beltSide (hF : IsBeltTube oX' F) {q : Vec3 × Vec2} (hq : q.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) ∞ (beltSide F) q := by
  refine hF.isLocalDiffeomorph.contMDiff.contMDiffAt.comp q ?_
  exact (ContMDiffAt.comp (g := Schoenflies.sphereRetraction 2) (f := Prod.fst) q
      (Manifold.contMDiffAt_sphereRetraction hq) contDiff_fst.contMDiff.contMDiffAt).prodMk
    contDiff_snd.contMDiff.contMDiffAt

omit [IsManifold (𝓡∂ 4) ∞ X] in
/-- The chain rule for maps which invert each other near a point. -/
theorem mfderiv_side_coords {B : Vec3 × Vec2 → X} {L : X → Vec3 × Vec2} {y : X} {O : Set X}
    (hO : IsOpen O) (hy : y ∈ O) (hB : MDifferentiableAt 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) B (L y))
    (hL : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) L y) (h : ∀ z ∈ O, B (L z) = z)
    (v : TangentSpace (𝓡∂ 4) y) :
    (mfderiv 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) B (L y) (mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) L y v) :
      EuclideanSpace ℝ (Fin 4)) = v := by
  have h1 : mfderiv (𝓡∂ 4) (𝓡∂ 4) (B ∘ L) y v = v := by
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := B ∘ L) (f := id)
      (eventually_of_mem (hO.mem_nhds hy) h), mfderiv_id]
    rfl
  rw [mfderiv_comp y hB hL] at h1
  exact h1

/-- The plane component of a vector along the circle is orthogonal to the point. -/
theorem IsLoopTube.inner_mfderiv_loopCoords (hT : IsLoopTube oX T) {y : X} (hy : y ∈ range T)
    (v : TangentSpace (𝓡∂ 4) y) :
    ⟪(loopCoords T y).2,
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) (loopCoords T) y v : Vec3 × Vec2).2⟫ = 0 := by
  have hg : HasFDerivAt (fun q : Vec3 × Vec2 => ⟪q.2, q.2⟫)
      ((fderivInnerCLM ℝ ((loopCoords T y).2, (loopCoords T y).2)).comp
        ((ContinuousLinearMap.snd ℝ Vec3 Vec2).prod (ContinuousLinearMap.snd ℝ Vec3 Vec2)))
      (loopCoords T y) :=
    hasFDerivAt_snd.inner ℝ hasFDerivAt_snd
  have h := (hg.hasMFDerivAt.comp y
    ((hT.contMDiffAt_loopCoords hy).mdifferentiableAt (by simp)).hasMFDerivAt)
  have hconst : (fun q : Vec3 × Vec2 => ⟪q.2, q.2⟫) ∘ loopCoords T =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
    eventually_of_mem (hT.isOpenEmbedding.isOpen_range.mem_nhds hy) fun z hz => by
      obtain ⟨p, rfl⟩ := hz
      simp [hT.loopCoords_apply, norm_circleVector]
  have h0 := DFunLike.congr_fun
    ((h.mfderiv.symm.trans hconst.mfderiv_eq).trans mfderiv_const) v
  have h1 : ⟪(loopCoords T y).2,
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) (loopCoords T) y v : Vec3 × Vec2).2⟫ +
      ⟪(mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) (loopCoords T) y v : Vec3 × Vec2).2,
        (loopCoords T y).2⟫ = 0 := h0
  rw [real_inner_comm (loopCoords T y).2] at h1
  linarith

/-- A vector is determined by its pair. -/
theorem IsLoopTube.loopLift_loopRead (hT : IsLoopTube oX T) {y : X} (hy : y ∈ range T)
    (v : TangentSpace (𝓡∂ 4) y) : loopLift T y (loopRead T y v) = v := by
  have h := mfderiv_side_coords hT.isOpenEmbedding.isOpen_range hy
    ((hT.contMDiffAt_loopSide (hT.loopCoords_snd_ne hy)).mdifferentiableAt (by simp))
    ((hT.contMDiffAt_loopCoords hy).mdifferentiableAt (by simp))
    (fun z hz => hT.loopSide_loopCoords hz) v
  refine Eq.trans ?_ h
  show mfderiv 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) (loopSide T) (loopCoords T y) (_, _) = _
  congr 1
  set V : Vec3 × Vec2 := mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) (loopCoords T) y v with hV
  refine Prod.ext rfl ?_
  have h0 : ⟪(loopCoords T y).2, V.2⟫ = 0 := hT.inner_mfderiv_loopCoords hy v
  have hn : ‖(loopCoords T y).2‖ = 1 := by
    obtain ⟨p, rfl⟩ := hy
    rw [hT.loopCoords_apply, norm_circleVector]
  show ⟪planeTurn (loopCoords T y).2, V.2⟫ • planeTurn (loopCoords T y).2 = V.2
  conv_rhs => rw [eq_inner_smul_add hn V.2, h0, zero_smul, zero_add]

/-- The space of pairs has dimension four. -/
theorem finrank_tubeVector : finrank ℝ TubeVector = 4 := by
  simp [TubeVector, finrank_prod]

/-- A pair is determined by its vector. -/
theorem IsLoopTube.loopRead_loopLift (hT : IsLoopTube oX T) {y : X} (hy : y ∈ range T)
    (w : TubeVector) : loopRead T y (loopLift T y w) = w := by
  let R : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] TubeVector := (loopRead T y).toLinearMap
  have hsurj : Surjective R :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_tubeVector, finrank_euclideanSpace_fin])).1
      fun v v' h => ((hT.loopLift_loopRead hy v).symm.trans (congrArg (loopLift T y) h)).trans
        (hT.loopLift_loopRead hy v')
  obtain ⟨v, rfl⟩ := hsurj w
  exact congrArg (loopRead T y) (hT.loopLift_loopRead hy v)

/-- A vector is determined by its pair. -/
theorem IsBeltTube.beltLift_beltRead (hF : IsBeltTube oX' F) {y : X'} (hy : y ∈ range F)
    (v : TangentSpace (𝓡∂ 4) y) : beltLift F y (beltRead F y v) = v :=
  mfderiv_side_coords hF.isOpenEmbedding.isOpen_range hy
    ((hF.contMDiffAt_beltSide fun h => by
      simpa [h] using hF.norm_beltCoords_fst hy).mdifferentiableAt (by simp))
    ((hF.contMDiffAt_beltCoords hy).mdifferentiableAt (by simp))
    (fun z hz => hF.beltSide_beltCoords hz) v

/-- The pairs at a point of a tube about a sphere are orthogonal to the point of the sphere. -/
theorem IsBeltTube.inner_beltRead (hF : IsBeltTube oX' F) {y : X'} (hy : y ∈ range F)
    (v : TangentSpace (𝓡∂ 4) y) : ⟪(beltCoords F y).1, (beltRead F y v).1⟫ = 0 := by
  have hg : HasFDerivAt (fun q : Vec3 × Vec2 => ⟪q.1, q.1⟫)
      ((fderivInnerCLM ℝ ((beltCoords F y).1, (beltCoords F y).1)).comp
        ((ContinuousLinearMap.fst ℝ Vec3 Vec2).prod (ContinuousLinearMap.fst ℝ Vec3 Vec2)))
      (beltCoords F y) :=
    hasFDerivAt_fst.inner ℝ hasFDerivAt_fst
  have h := (hg.hasMFDerivAt.comp y
    ((hF.contMDiffAt_beltCoords hy).mdifferentiableAt (by simp)).hasMFDerivAt)
  have hconst : (fun q : Vec3 × Vec2 => ⟪q.1, q.1⟫) ∘ beltCoords F =ᶠ[𝓝 y] fun _ => (1 : ℝ) :=
    eventually_of_mem (hF.isOpenEmbedding.isOpen_range.mem_nhds hy) fun z hz => by
      rw [Function.comp_apply, real_inner_self_eq_norm_sq, hF.norm_beltCoords_fst hz, one_pow]
  have h0 := DFunLike.congr_fun
    ((h.mfderiv.symm.trans hconst.mfderiv_eq).trans mfderiv_const) v
  have h1 : ⟪(beltCoords F y).1, (beltRead F y v).1⟫ +
      ⟪(beltRead F y v).1, (beltCoords F y).1⟫ = 0 :=
    h0
  rw [real_inner_comm (beltCoords F y).1] at h1
  linarith

/-- A pair orthogonal to the point of the sphere is determined by its vector. -/
theorem IsBeltTube.beltRead_beltLift (hF : IsBeltTube oX' F) {y : X'} (hy : y ∈ range F)
    {V : Vec3 × Vec2} (hV : ⟪(beltCoords F y).1, V.1⟫ = 0) :
    beltRead F y (beltLift F y V) = V := by
  set u := (beltCoords F y).1
  let R : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] Vec3 × Vec2 := (beltRead F y).toLinearMap
  let K : Vec3 × Vec2 →ₗ[ℝ] ℝ :=
    ((innerSL ℝ u).comp (ContinuousLinearMap.fst ℝ Vec3 Vec2)).toLinearMap
  have hK : Surjective K := fun r => ⟨(r • u, 0), by
    simp [K, real_inner_smul_right, u, hF.norm_beltCoords_fst hy]⟩
  have hk : finrank ℝ (LinearMap.ker K) = 4 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker K
    rw [LinearMap.range_eq_top.2 hK, finrank_top, finrank_self, finrank_prod,
      finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h1
    omega
  have hRi : Injective R := fun v v' h =>
    ((hF.beltLift_beltRead hy v).symm.trans (congrArg (beltLift F y) h)).trans
      (hF.beltLift_beltRead hy v')
  have hr : LinearMap.range R = LinearMap.ker K :=
    Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨v, rfl⟩; exact hF.inner_beltRead hy v)
      (by rw [LinearMap.finrank_range_of_inj hRi, finrank_euclideanSpace_fin, hk])
  obtain ⟨v, hv⟩ : V ∈ LinearMap.range R := hr.symm ▸ hV
  rw [← hv]
  exact congrArg (beltRead F y) (hF.beltLift_beltRead hy v)

/-- Reading is continuous. -/
theorem IsLoopTube.continuousAt_loopRead (hT : IsLoopTube oX T) {p : TangentBundle (𝓡∂ 4) X}
    (hp : p.1 ∈ range T) :
    ContinuousAt (fun p : TangentBundle (𝓡∂ 4) X => loopRead T p.1 p.2) p := by
  have h := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Vec3 × Vec2)).continuous.continuousAt.comp
    (continuousAt_tangentMap hT.isOpenEmbedding.isOpen_range
      (fun x hx => (hT.contMDiffAt_loopCoords hx).of_le (by simp)) hp)
  have hd : ContinuousAt (fun p : TangentBundle (𝓡∂ 4) X =>
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) (loopCoords T) p.1 p.2 : Vec3 × Vec2)) p :=
    ((continuous_snd (X := Vec3 × Vec2) (Y := Vec3 × Vec2)).continuousAt.comp h :)
  have hc : ContinuousAt (fun p : TangentBundle (𝓡∂ 4) X => (loopCoords T p.1).2) p :=
    continuousAt_snd.comp ((hT.contMDiffAt_loopCoords hp).continuousAt.comp
      (FiberBundle.continuous_proj _ _).continuousAt)
  exact (continuousAt_fst.comp hd).prodMk
    (ContinuousAt.inner (𝕜 := ℝ) (planeTurn.continuous.continuousAt.comp hc)
      (continuousAt_snd.comp hd))

/-- Reading is continuous. -/
theorem IsBeltTube.continuousAt_beltRead (hF : IsBeltTube oX' F) {p : TangentBundle (𝓡∂ 4) X'}
    (hp : p.1 ∈ range F) :
    ContinuousAt (fun p : TangentBundle (𝓡∂ 4) X' => (beltCoords F p.1, beltRead F p.1 p.2)) p :=
  ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Vec3 × Vec2)).continuous.continuousAt.comp
    (continuousAt_tangentMap hF.isOpenEmbedding.isOpen_range
      (fun x hx => (hF.contMDiffAt_beltCoords hx).of_le (by simp)) hp) :)

/-- Lifting is continuous. -/
theorem IsLoopTube.continuousAt_loopLift (hT : IsLoopTube oX T) {Z : Type*} [TopologicalSpace Z]
    {y : Z → X} {w : Z → TubeVector} {z₀ : Z} (hy : ContinuousAt y z₀) (hw : ContinuousAt w z₀)
    (h : y z₀ ∈ range T) :
    ContinuousAt (fun z => (⟨y z, loopLift T (y z) (w z)⟩ : TangentBundle (𝓡∂ 4) X)) z₀ := by
  have hq : ContinuousAt (fun z => loopCoords T (y z)) z₀ :=
    (hT.contMDiffAt_loopCoords h).continuousAt.comp hy
  have hv : ContinuousAt (fun z =>
      (((w z).1, (w z).2 • planeTurn (loopCoords T (y z)).2) : Vec3 × Vec2)) z₀ :=
    (continuousAt_fst.comp hw).prodMk ((continuousAt_snd.comp hw).smul
      (planeTurn.continuous.continuousAt.comp (continuousAt_snd.comp hq)))
  have hm :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Vec3 × Vec2)).symm.continuous.continuousAt).comp
    (hq.prodMk hv)
  have ht := ContinuousAt.comp_of_eq (g := tangentMap 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) (loopSide T))
    (continuousAt_tangentMap (O := {q : Vec3 × Vec2 | q.2 ≠ 0})
      (isOpen_ne_fun continuous_snd continuous_const)
      (fun q hq => (hT.contMDiffAt_loopSide hq).of_le (by simp))
      (p := (⟨loopCoords T (y z₀), ((w z₀).1, (w z₀).2 • planeTurn (loopCoords T (y z₀)).2)⟩ :
        TangentBundle 𝓘(ℝ, Vec3 × Vec2) (Vec3 × Vec2))) (hT.loopCoords_snd_ne h)) hm rfl
  refine ht.congr ?_
  filter_upwards [hy.preimage_mem_nhds (hT.isOpenEmbedding.isOpen_range.mem_nhds h)] with z hz
  exact tangentBundle_mk_eq (hT.loopSide_loopCoords hz) rfl

/-- Lifting is continuous. -/
theorem IsBeltTube.continuousAt_beltLift (hF : IsBeltTube oX' F) {Z : Type*} [TopologicalSpace Z]
    {y : Z → X'} {w : Z → Vec3 × Vec2} {z₀ : Z} (hy : ContinuousAt y z₀) (hw : ContinuousAt w z₀)
    (h : y z₀ ∈ range F) :
    ContinuousAt (fun z => (⟨y z, beltLift F (y z) (w z)⟩ : TangentBundle (𝓡∂ 4) X')) z₀ := by
  have hq : ContinuousAt (fun z => beltCoords F (y z)) z₀ :=
    (hF.contMDiffAt_beltCoords h).continuousAt.comp hy
  have hm :=
    ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Vec3 × Vec2)).symm.continuous.continuousAt).comp
    (hq.prodMk hw)
  have ht := ContinuousAt.comp_of_eq (g := tangentMap 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) (beltSide F))
    (continuousAt_tangentMap (O := {q : Vec3 × Vec2 | q.1 ≠ 0})
      (isOpen_ne_fun continuous_fst continuous_const)
      (fun q hq => (hF.contMDiffAt_beltSide hq).of_le (by simp))
      (p := (⟨beltCoords F (y z₀), w z₀⟩ : TangentBundle 𝓘(ℝ, Vec3 × Vec2) (Vec3 × Vec2)))
      (show (beltCoords F (y z₀)).1 ≠ 0 from fun h0 => by
        simpa [h0] using hF.norm_beltCoords_fst h)) hm rfl
  refine ht.congr ?_
  filter_upwards [hy.preimage_mem_nhds (hF.isOpenEmbedding.isOpen_range.mem_nhds h)] with z hz
  exact tangentBundle_mk_eq (hF.beltSide_beltCoords hz) rfl

/-- The extended exchange `(a, w) ↦ (a / |a|, |a| w)` and its differential. -/
theorem hasFDerivAt_polar {a : Vec3} (ha : a ≠ 0) (w : Vec2) :
    HasFDerivAt (fun q : Vec3 × Vec2 => (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2))
      (ContinuousLinearMap.prod
        (‖a‖⁻¹ • (ContinuousLinearMap.fst ℝ Vec3 Vec2 -
          ((innerSL ℝ (‖a‖⁻¹ • a)).comp (ContinuousLinearMap.fst ℝ Vec3 Vec2)).smulRight
            (‖a‖⁻¹ • a)))
        (((innerSL ℝ (‖a‖⁻¹ • a)).comp (ContinuousLinearMap.fst ℝ Vec3 Vec2)).smulRight w +
          ‖a‖ • ContinuousLinearMap.snd ℝ Vec3 Vec2)) (a, w) := by
  have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have h1 : HasFDerivAt (fun q : Vec3 × Vec2 => ‖q.1‖)
      ((innerSL ℝ (‖a‖⁻¹ • a)).comp (ContinuousLinearMap.fst ℝ Vec3 Vec2)) (a, w) := by
    have h0 : HasFDerivAt (fun x : Vec3 => ‖x‖)
        ((1 / (2 * √(‖a‖ ^ 2))) • 2 • innerSL ℝ a) a :=
      ((hasStrictFDerivAt_norm_sq a).hasFDerivAt.sqrt (pow_ne_zero 2 hn)).congr_of_eventuallyEq
        (Eventually.of_forall fun x => (Real.sqrt_sq (norm_nonneg x)).symm)
    have := HasFDerivAt.comp (g := fun x : Vec3 => ‖x‖) (a, w) h0
      (hasFDerivAt_fst (𝕜 := ℝ) (E := Vec3) (F := Vec2) (p := (a, w)))
    refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [Real.sqrt_sq (norm_nonneg a)]
    field_simp
  have h2 := ((hasDerivAt_inv hn).comp_hasFDerivAt (a, w) h1).smul
    (hasFDerivAt_fst (E := Vec3) (F := Vec2) (p := (a, w)))
  have h3 := h1.smul (hasFDerivAt_snd (E := Vec3) (F := Vec2) (p := (a, w)))
  refine (h2.prodMk h3).congr_fderiv (ContinuousLinearMap.ext fun v => Prod.ext ?_ ?_)
  · simp [smul_smul]
    module
  · simp
    abel

variable {h : X → X'}

/-- **The exchange in the coordinates of the tubes.** -/
theorem IsLoopExchange.beltRead_mfderiv (e : IsLoopExchange oX oX' T F h) {p : LoopModel}
    (hp : p.1 ≠ 0) (v : TangentSpace (𝓡∂ 4) (T p)) :
    beltRead F (h (T p)) (mfderiv (𝓡∂ 4) (𝓡∂ 4) h (T p) v) =
      polarDiff ‖p.1‖ (‖p.1‖⁻¹ • p.1) (circleVector p.2) (loopRead T (T p) v) := by
  have hT := e.loopTube
  have hcore : T p ∉ loopCore T := fun hc => hp (hT.mem_core_iff.1 hc)
  have hhF : h (T p) ∈ range F := ⟨_, (e.map_tube p hp).symm⟩
  have hev : (fun y => beltCoords F (h y)) =ᶠ[𝓝 (T p)]
      (fun q : Vec3 × Vec2 => (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2)) ∘ loopCoords T := by
    have hO : IsOpen (T '' {p | p.1 ≠ 0}) :=
      hT.isOpenEmbedding.isOpenMap _ (isOpen_ne_fun continuous_fst continuous_const)
    filter_upwards [hO.mem_nhds (mem_image_of_mem T hp)] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    rw [e.map_tube q hq, e.beltTube.beltCoords_apply, Function.comp_apply, hT.loopCoords_apply]
    exact Prod.ext (Schoenflies.coe_sphereRetraction hq) rfl
  have hL := ((hT.contMDiffAt_loopCoords (mem_range_self p)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have hd1 := (mfderiv_comp (T p)
    ((e.beltTube.contMDiffAt_beltCoords hhF).mdifferentiableAt (by simp))
    ((e.isLocalDiffeomorphAt _ hcore).mdifferentiableAt (by simp))).symm.trans
    hev.mfderiv_eq
  have hP := hasFDerivAt_polar hp (loopCoords T (T p)).2
  rw [show (p.1, (loopCoords T (T p)).2) = loopCoords T (T p) from
    by rw [hT.loopCoords_apply]] at hP
  have hd2 := (hP.hasMFDerivAt.comp (T p) hL).mfderiv
  refine (DFunLike.congr_fun (hd1.trans hd2) v).trans ?_
  set V : Vec3 × Vec2 := mfderiv (𝓡∂ 4) 𝓘(ℝ, Vec3 × Vec2) (loopCoords T) (T p) v with hV
  have h0 : ⟪circleVector p.2, V.2⟫ = 0 := by
    have := hT.inner_mfderiv_loopCoords (mem_range_self p) v
    rwa [hT.loopCoords_apply] at this
  have hV2 : ⟪planeTurn (circleVector p.2), V.2⟫ • planeTurn (circleVector p.2) = V.2 := by
    conv_rhs => rw [eq_inner_smul_add (norm_circleVector p.2) V.2, h0, zero_smul, zero_add]
  have hread : loopRead T (T p) v = (V.1, ⟪planeTurn (circleVector p.2), V.2⟫) := by
    show (V.1, ⟪planeTurn (loopCoords T (T p)).2, V.2⟫) = _
    rw [hT.loopCoords_apply]
  rw [hread, polarDiff_apply, mul_smul, hV2, hT.loopCoords_apply]
  rfl

/-- **The standard basis is positive.** -/
theorem IsLoopTube.loopLift_orientation (hT : IsLoopTube oX T) (p : LoopModel) :
    ∃ b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) (T p)),
      (∀ i, b i = loopLift T (T p) (tubeBasis i)) ∧
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oX.toFun (T p) := by
  obtain ⟨θ, hθ⟩ : ∃ s, Circle.exp s = p.2 := ⟨Complex.arg p.2, Circle.exp_arg p.2⟩
  let w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ)) :=
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
  let G : Vec3 × ℝ → X := T ∘ Prod.map id Circle.exp
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp θ :=
    (contMDiff_circleExp (m := ∞)).mdifferentiableAt (by simp)
  have hpm : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) ((𝓡 3).prod (𝓡 1))
      (Prod.map id Circle.exp) (p.1, θ) := mdifferentiableAt_id.prodMap hexp
  have hTp : Prod.map id Circle.exp (p.1, θ) = p := Prod.ext rfl hθ
  have hG : ((Manifold.Orientation.euclidean 3).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)).PreservesAt oX G (p.1, θ) :=
    Manifold.Orientation.PreservesAt.comp (g := T) (hT.preserves _)
      (Manifold.Orientation.PreservesAt.prodMap (Manifold.Orientation.preservesAt_id _ _)
        (Surface.preserves_circleExp θ) mdifferentiableAt_id hexp)
      ((hT.isLocalDiffeomorph _).mdifferentiableAt (by simp)) hpm
  obtain ⟨A, hA, hAo⟩ := hG
  have hGp : G (p.1, θ) = T p := congrArg T hTp
  -- the differential is the lift
  have hlift : ∀ u : TubeVector,
      (A u : EuclideanSpace ℝ (Fin 4)) = loopLift T (T p) u := fun u => by
    have hi : HasFDerivAt (fun q : Vec3 × ℝ => (q.1, circleVector (Circle.exp q.2)))
        ((ContinuousLinearMap.fst ℝ Vec3 ℝ).prod
          ((ContinuousLinearMap.snd ℝ Vec3 ℝ).smulRight (planeTurn (circleVector p.2))))
        (p.1, θ) := by
      have := (hasFDerivAt_fst (E := Vec3) (F := ℝ) (p := (p.1, θ))).prodMk
        ((hasDerivAt_circleVector_exp θ).hasFDerivAt.comp (p.1, θ)
          (hasFDerivAt_snd (𝕜 := ℝ) (E := Vec3) (F := ℝ) (p := (p.1, θ))))
      rw [hθ] at this
      refine this.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    have hG' : G = loopSide T ∘ fun q : Vec3 × ℝ => (q.1, circleVector (Circle.exp q.2)) :=
      funext fun q => by simp [G, loopSide, planeDir_circleVector, Prod.map]
    have hc : circleVector p.2 ≠ 0 := fun h0 => by
      simpa [norm_circleVector] using congrArg norm h0
    have hd := ((hT.contMDiffAt_loopSide (q := (p.1, circleVector (Circle.exp θ)))
      (by rw [hθ]; exact hc)).mdifferentiableAt (by simp)).hasMFDerivAt.comp (p.1, θ)
        hi.hasMFDerivAt
    have hA' : (A u : EuclideanSpace ℝ (Fin 4)) =
        mfderiv ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡∂ 4) G (p.1, θ) u :=
      hA u
    rw [hA', ← modelWithCornersSelf_prod, chartedSpaceSelf_prod, hG', hd.mfderiv]
    have hside : ∀ q q' v v' : Vec3 × Vec2, q = q' → v = v' → @Eq (EuclideanSpace ℝ (Fin 4))
        (mfderiv 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) (loopSide T) q v)
        (mfderiv 𝓘(ℝ, Vec3 × Vec2) (𝓡∂ 4) (loopSide T) q' v') := by
      rintro q _ v _ rfl rfl
      rfl
    exact hside (p.1, circleVector (Circle.exp θ)) (loopCoords T (T p))
      (u.1, u.2 • planeTurn (circleVector p.2)) (u.1, u.2 • planeTurn (loopCoords T (T p)).2)
      (by rw [hT.loopCoords_apply, hθ]) (by rw [hT.loopCoords_apply])
  let A' : TubeVector ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) (T p) :=
    (show TubeVector ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) from A)
  refine ⟨tubeBasis.map A', fun i => by
    rw [Basis.map_apply]; exact hlift _, ?_⟩
  have hstd : ((Manifold.Orientation.euclidean 3).prod
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) w)).toFun (p.1, θ) =
      (tubeBasis.reindex (finCongr finrank_tubeVector.symm)).orientation := by
    show _root_.Orientation.prod
      (_root_.Orientation.reindex ℝ Vec3 (finCongr finrank_euclideanSpace_fin.symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) w = _
    rw [← Basis.orientation_reindex, _root_.Orientation.prod_basis_orientation]
    congr 1
    refine Basis.eq_of_apply_eq fun k => ?_
    obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ Vec3 ℝ).surjective k
    rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.reindex_apply, tubeBasis,
      Basis.reindex_apply]
    rcases s with i | i
    · have : (finSumFinEquiv (m := 3) (n := 1)).symm ((finCongr finrank_tubeVector.symm).symm
          (_root_.Orientation.finSumFinrankEquiv ℝ Vec3 ℝ (Sum.inl i))) =
          Sum.inl (Fin.cast finrank_euclideanSpace_fin i) := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [_root_.Orientation.finSumFinrankEquiv]
        rfl
      rw [this]
      simp
    · have : (finSumFinEquiv (m := 3) (n := 1)).symm ((finCongr finrank_tubeVector.symm).symm
          (_root_.Orientation.finSumFinrankEquiv ℝ Vec3 ℝ (Sum.inr i))) =
          Sum.inr (Fin.cast (finrank_self ℝ) i) := by
        rw [Equiv.symm_apply_eq]
        ext
        simp [_root_.Orientation.finSumFinrankEquiv]
        rfl
      rw [this]
      simp
  have ho : (oX.toFun (G (p.1, θ)) :
      _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4)) _) = oX.toFun (T p) := by
    have φ : ∀ z z' : X, z = z' →
        (oX.toFun z : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4)) _) = oX.toFun z' := by
      rintro z _ rfl
      rfl
    exact φ _ _ hGp
  refine Eq.trans ?_ (hAo.trans ho)
  rw [hstd]
  erw [← Basis.orientation_map, ← Basis.orientation_reindex]
  exact congrArg Basis.orientation (Basis.eq_of_apply_eq fun _ => rfl)

end LoopSurgery

end FloerAnalysis

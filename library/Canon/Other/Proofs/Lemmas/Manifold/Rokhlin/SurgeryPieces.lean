import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LocalFields
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeParity
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SurgerySpatialPart
import Canon.Other.Proofs.Lemmas.Manifold.Unknot.Tube

/-!
# The pieces of a surgery and their fields of frames

The complement of the link in space carries the coordinate frame, each new open solid torus a
frame from its coordinates, and the part of the manifold outside the exterior meets it in a
punctured solid torus.

## Main results

* `Canon.Link.IsSurgeryGluing.exteriorFrame`
* `Canon.Link.IsSurgeryGluing.exists_solidFrame`
* `Canon.Link.IsSurgeryGluing.solidTorus_inter_spatial`
-/

noncomputable section

open Module Set Function Bundle Metric
open scoped Manifold ContDiff Topology

namespace Canon

open SpinBall (PosMatrix rowVector)
open Skein.FrameParity (E3)
open UnknotTube (splitEquiv)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {L : Link}
  {τ : Fin L.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

namespace Link.IsSurgeryGluing

variable (g : L.IsSurgeryGluing o τ ψ σ)

include g in
/-- The coordinate vectors carried by the exterior map form a positive frame. -/
theorem isPositiveTangentFrame_exterior {x : E3} (hx : x ∉ L.image) :
    IsPositiveTangentFrame o fun k =>
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨x, EuclideanSpace.single k 1⟩ :=
  ⟨ψ (toSphereThree x), finrank_euclideanSpace_fin, fun _ => rfl, g.exterior_oriented x hx⟩

/-- The coordinate frame of space, carried to the manifold by the exterior map. -/
def exteriorFrame : C(↥L.complement, PositiveFrames o 3) where
  toFun x := ⟨_, g.isPositiveTangentFrame_exterior x.2⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun _ =>
    continuous_tangentMap_comp L.isCompact_image.isClosed.isOpen_compl
      (fun _ hx => (g.isLocalDiffeomorphAt_exterior hx).contMDiffAt) continuous_subtype_val
      continuous_const fun x => x.2) _

/-- A matrix times the coordinate frame is the carried rows. -/
theorem combine_exteriorFrame (A : PosMatrix) (x : ↥L.complement) (k : Fin 3) :
    (PositiveFrames.combine A (g.exteriorFrame x)).1 k =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨x.1, rowVector A.1 k⟩ := by
  have h : ∀ j, (g.exteriorFrame x).1 j =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨x.1, rowVector 1 j⟩ := fun j => by
    show tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨x.1, EuclideanSpace.single j 1⟩ = _
    refine congrArg (fun w : E3 => tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨x.1, w⟩) ?_
    ext l
    fin_cases j <;> fin_cases l <;> simp
  rw [PositiveFrames.combine_apply_tangentMap _ h, Matrix.mul_one]

/-- The rows of the matrix of a frame are the vectors carried to it. -/
theorem rowVector_ratio_exteriorFrame (x : ↥L.complement) (f : PositiveFrames o 3)
    (h : PositiveFrames.foot o 3 (g.exteriorFrame x) = PositiveFrames.foot o 3 f) {v : E3}
    {k : Fin 3} (hv : f.1 k = tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) ⟨x.1, v⟩) :
    rowVector (PositiveFrames.ratio (g.exteriorFrame x) f h).1 k = v := by
  have e := g.combine_exteriorFrame (PositiveFrames.ratio (g.exteriorFrame x) f h) x k
  rw [PositiveFrames.combine_ratio, hv] at e
  exact ((bijective_differential (g.isLocalDiffeomorphAt_exterior x.2) (by simp)).1
    (eq_of_heq (TotalSpace.mk.inj e).2)).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The open solid torus of radius one glued in along a component. -/
def solidTorus (σ : Fin L.numComponents → ℝ × ℂ → M) (i : Fin L.numComponents) : Set M :=
  σ i '' (univ ×ˢ ball 0 1)

include g in
lemma continuous_solid (i : Fin L.numComponents) : Continuous (σ i) :=
  continuous_iff_continuousAt.2 fun p => (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt

include g in
lemma isOpen_solidTorus (i : Fin L.numComponents) : IsOpen (solidTorus σ i) :=
  (IsLocalDiffeomorph.isLocalHomeomorph fun p => g.solid_localDiffeomorph i p).isOpenMap _
    (isOpen_univ.prod isOpen_ball)

include g in
lemma disjoint_solidTorus {i j : Fin L.numComponents} (h : i ≠ j) :
    Disjoint (solidTorus σ i) (solidTorus σ j) :=
  disjoint_left.2 fun _ ⟨_, _, hp⟩ ⟨_, _, hq⟩ => h (g.solid_eq_imp (hp.trans hq.symm)).1

omit [IsManifold (𝓡 3) ∞ M] in
lemma isPreconnected_solidTorus_param :
    IsPreconnected ((univ : Set ℝ) ×ˢ ball (0 : ℂ) 1) :=
  isPreconnected_univ.prod (convex_ball _ _).isPreconnected

include g in
/-- The punctured solid torus is the part of the solid torus coming from space. -/
theorem solidTorus_inter_spatial (i : Fin L.numComponents) :
    range g.spatial ∩ solidTorus σ i = σ i '' (univ ×ˢ (ball 0 1 \ {0})) := by
  ext y
  constructor
  · rintro ⟨⟨x, rfl⟩, ⟨t, z⟩, hz, e⟩
    refine ⟨(t, z), ⟨trivial, hz.2, fun h0 => g.core_notMem i t ?_⟩, e⟩
    rw [mem_singleton_iff] at h0
    subst h0
    rw [e]
    exact ⟨_, (L.complementMap x).2, rfl⟩
  · rintro ⟨⟨t, z⟩, ⟨-, hz, hz0⟩, rfl⟩
    refine ⟨?_, (t, z), ⟨trivial, hz⟩, rfl⟩
    obtain ⟨r, u, hr, rfl⟩ := exists_polar (z := z) hz0
    have hu : ((u : Circle) : ℂ) = unitPoint (Complex.arg u / (2 * Real.pi)) :=
      (unitPoint_arg u).symm
    have hne : (r : ℂ) * unitPoint t ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero _)
    refine ⟨⟨τ i (Complex.arg u / (2 * Real.pi), r * unitPoint t),
      g.tubes.apply_notMem_image _ hne⟩, ?_⟩
    exact (g.gluing i t _ r hr).symm.trans
      (congrArg (fun w : ℂ => σ i (t, (r : ℂ) * w)) hu.symm)

include g in
/-- The vectors of the coordinates of a solid torus, up to a sign of the last, are a field of
frames on it. -/
theorem exists_solidFrame (i : Fin L.numComponents) :
    ∃ (η : ℝ) (e : C(↥(solidTorus σ i), PositiveFrames o 3)), (η = 1 ∨ η = -1) ∧
      (∀ y, PositiveFrames.foot o 3 (e y) = y.1) ∧
      ∀ (p : ℝ × ℂ) (hp : p.2 ∈ ball (0 : ℂ) 1) (k : Fin 3),
        (e ⟨σ i p, mem_image_of_mem _ ⟨trivial, hp⟩⟩).1 k =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
            ⟨p, splitEquiv (rowVector (lastSignMatrix η) k)⟩ := by
  set f : E3 → M := σ i ∘ splitEquiv with hf_def
  set D : Set E3 := splitEquiv ⁻¹' (univ ×ˢ ball 0 1)
  have hsm : ∀ x, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x := fun x =>
    (splitEquiv.toDiffeomorph.isLocalDiffeomorph x).comp (P := M) (K := 𝓡 3)
      (g.solid_localDiffeomorph i (splitEquiv x))
  have hd : ∀ x v, differential (𝓡 3) (𝓡 3) f x v =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (splitEquiv x) (splitEquiv v) := fun x v => by
    have h := differential_comp (I := 𝓡 3) (J := 𝓘(ℝ, ℝ × ℂ)) (K := 𝓡 3) (f := ⇑splitEquiv)
      (g := σ i) (x := x)
      ((g.solid_localDiffeomorph i _).contMDiffAt.mdifferentiableAt (by simp))
      (splitEquiv : E3 →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
    have h' : differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (⇑splitEquiv) x = (splitEquiv : E3 →L[ℝ] ℝ × ℂ) := by
      rw [differential, mfderiv_eq_fderiv]
      exact (splitEquiv : E3 →L[ℝ] ℝ × ℂ).fderiv
    rw [h'] at h
    exact DFunLike.congr_fun h v
  have hfac : ∀ x ∈ D, ∀ y ∈ D, f x = f y →
      differential (𝓡 3) (𝓡 3) f x = differential (𝓡 3) (𝓡 3) f y := fun x _ y _ e => by
    obtain ⟨-, hz, k, hk⟩ := g.solid_eq_imp e
    set v : E3 := splitEquiv.symm ((k : ℝ), 0) with hv
    have hy : y = x + v := splitEquiv.injective (by
      rw [map_add, hv, ContinuousLinearEquiv.apply_symm_apply]
      exact Prod.ext (by simpa using hk) (by simpa using hz))
    have hper : f ∘ (fun z : E3 => z + v) = f := funext fun z => by
      show σ i (splitEquiv (z + v)) = σ i (splitEquiv z)
      rw [map_add, hv, ContinuousLinearEquiv.apply_symm_apply]
      have hp : Function.Periodic (fun t => σ i (t, (splitEquiv z).2)) 1 := fun t =>
        g.solid_periodic i t _
      have := hp.int_mul k (splitEquiv z).1
      simp only [mul_one] at this
      rw [show splitEquiv z + ((k : ℝ), (0 : ℂ)) = ((splitEquiv z).1 + k, (splitEquiv z).2) from
        Prod.ext rfl (add_zero _)]
      exact this
    have h := differential_comp (I := 𝓡 3) (J := 𝓡 3) (K := 𝓡 3) (f := fun z : E3 => z + v)
      (g := f) (x := x) ((hsm _).contMDiffAt.mdifferentiableAt (by simp))
      (differentiableAt_id.add_const v).mdifferentiableAt
    have h' : differential (𝓡 3) (𝓡 3) (fun z : E3 => z + v) x = ContinuousLinearMap.id ℝ E3 := by
      rw [differential, mfderiv_eq_fderiv, fderiv_add_const]
      exact fderiv_id
    rw [hper, h', ContinuousLinearMap.comp_id] at h
    rw [hy]
    exact h
  obtain ⟨η, e, hη, hfoot, he⟩ := exists_field_of_localDiffeomorph (o := o)
    ((isOpen_univ.prod isOpen_ball).preimage splitEquiv.continuous)
    ((splitEquiv.toHomeomorph.isPreconnected_preimage).2 isPreconnected_solidTorus_param)
    (fun x _ => hsm x) hfac
  have himg : solidTorus σ i = f '' D := by
    rw [hf_def, image_comp, image_preimage_eq _ splitEquiv.surjective]
    rfl
  refine ⟨η, e.comp ⟨fun y => ⟨y.1, himg ▸ y.2⟩, by fun_prop⟩, hη, fun y => hfoot _,
    fun p hp k => ?_⟩
  obtain ⟨x, rfl⟩ := splitEquiv.surjective p
  refine (he x ⟨trivial, hp⟩ k).trans ?_
  exact TotalSpace.ext rfl (heq_of_eq (hd x _))

end Link.IsSurgeryGluing

end Canon

end

/-
Trivial arcs at a wall carried by an embedding of surfaces.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.SLnSkein.CapMove
import Canon.Lemmas.Skein.SLnCut.WallRelations
import Canon.Lemmas.Skein.SLnTriangle.WebPush
import Canon.Lemmas.Skein.TangleEndOrder

/-!
# Moves at a wall carried by an embedding

An embedding of surfaces which preserves orientation and walls carries webs, with their heights,
to webs and moves at a wall to moves at a wall.  In particular the image of a trivial arc of the
half-plane is its constant or zero.

## Main results

* `Skein.SLnTriangle.isPushMap_prodMap_halfPlane`: embeddings of the half-plane carry webs.
* `Skein.SLnTriangle.IsPushMap.isWallMove`: they carry moves at a wall.
* `Skein.StatedSLnSkein.mk_pushWeb_capAtWall`: the image of a trivial arc.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

open WebPicture

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S}

namespace SLnTriangle

/-- An orientation-preserving embedding of the half-plane carries webs, with their heights, to
webs. -/
theorem isPushMap_prodMap_halfPlane (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hinj : Injective ψ)
    (ho : halfPlaneOrientation.Preserves o ψ)
    (hbd : ∀ x, ψ x ∈ (𝓡∂ 2).boundary S ↔ x.1 0 = 0) :
    IsPushMap (𝓡∂ 2) (𝓡∂ 2) (Prod.map ψ (id : ℝ → ℝ)) where
  contMDiff := hψ.prodMap contMDiff_id
  injective := hinj.prodMap injective_id
  injective_mfderiv x := by
    rw [mfderiv_prodMap (hψ.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact (injective_mfderiv_of_preserves ho x.1).prodMap injective_id
  boundary_iff x := (hbd x.1).trans (mem_boundary_halfPlane x.1).symm
  vertical x _ r hr := ⟨r, hr, by
    rw [mfderiv_prodMap (hψ.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ x.1)) rfl⟩
  separated x y hx hy _ h := ⟨by
    rw [isPreconnected_boundary_halfPlane.connectedComponentIn hx,
      isPreconnected_boundary_halfPlane.connectedComponentIn hy], h⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  [IsManifold I ∞ T] {o₀ : Manifold.Orientation I T} {χ : T → S}

/-- An orientation-preserving push map carries moves at a wall to moves at a wall. -/
theorem IsPushMap.isWallMove (h : IsPushMap I (𝓡∂ 2) (Prod.map χ (id : ℝ → ℝ)))
    (hχ : ContMDiff I (𝓡∂ 2) ∞ χ) (ho : o₀.Preserves o χ) {ι : Type*}
    {W : ι → FramedWeb I T n}
    {A : ι → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))}
    {V : ι → Set (EuclideanHalfSpace 2 × ℝ)} {U : ι → Fin n → Set (EuclideanHalfSpace 2 × ℝ)}
    (hW : FramedWeb.IsWallMove o₀ W A V U) :
    FramedWeb.IsWallMove o (fun i => h.pushWeb (W i)) A V U := by
  obtain ⟨φ, f, ⟨hφ, hφo, hφi, hφb⟩, hf, hpic, hag, hend⟩ := hW
  have hinj : Injective χ := fun x y e =>
    congrArg Prod.fst (h.injective (Prod.ext e rfl : Prod.map χ id (x, (0 : ℝ)) =
      Prod.map χ id (y, (0 : ℝ))))
  have hbd : ∀ x, χ x ∈ (𝓡∂ 2).boundary S ↔ x ∈ I.boundary T := fun x => h.boundary_iff (x, 0)
  have hB : Prod.map (χ ∘ φ) f '' standardHalfBall =
      Prod.map χ id '' (Prod.map φ f '' standardHalfBall) := by
    rw [image_image]
    rfl
  refine ⟨χ ∘ φ, f, ⟨hχ.comp hφ, fun x => Manifold.Orientation.PreservesAt.comp (ho (φ x))
      (hφo x) (hχ.mdifferentiableAt (by simp)) (hφ.mdifferentiableAt (by simp)),
    fun x hx y hy e => hφi hx hy (hinj e), fun x => (hbd _).trans (hφb x)⟩, hf, fun i => ?_,
    fun i j => hB ▸ h.agreeOutside (hag i j), fun i p hp hpb hcomp q hq q' hq' => ?_⟩
  · exact h.hasPicture ((hφ.mdifferentiable (by simp)).prodMap
        (hf.1.contMDiff.mdifferentiable (by simp))) (fun _ _ => .refl _ _) (hpic i)
  · rw [h.pushWeb_carrier, hB, ← image_sdiff h.injective] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    rcases hq with rfl
    rcases hq' with rfl
    refine hend i z hz ((hbd _).1 hpb) ?_ _ rfl _ rfl
    exact (h.separated (z.1, 0) (φ 0, 0) ((hbd _).1 hpb) ((hφb 0).2 rfl) hcomp rfl).1

end SLnTriangle

namespace StatedSLnSkein

open SLnTriangle

variable {R : Type*} [CommRing R] {v : Rˣ}

/-- **The image of a trivial arc** is the constant of the arc or zero. -/
theorem mk_pushWeb_capAtWall (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    (ho : halfPlaneOrientation.Preserves o ψ)
    (h : IsPushMap (𝓡∂ 2) (𝓡∂ 2) (Prod.map ψ (id : ℝ → ℝ))) {b : Bool} {i j : Fin n}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n} (hf : W.frames = capAtWall b)
    (hv : W.vertices = ∅) (hs : W.states = wallStates ![i, j]) :
    mk o R v (h.pushWeb W) =
      if i = Fin.rev j then (FramedWeb.arcConstant n v i : R) • 1 else 0 := by
  have h' := mk_capAtWall (R := R) (v := v)
    (h.isWallMove hψ ho (isWallMove_capAtWall hf hv hs))
  have h1 : mk o R v (∅ : FramedWeb (𝓡∂ 2) S n) = 1 :=
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, h.pushWeb_empty,
    h1, ← FramedWeb.arcConstant_eq_wallConst] at h'
  rw [h', ite_smul, zero_smul]

end StatedSLnSkein

end Skein

end

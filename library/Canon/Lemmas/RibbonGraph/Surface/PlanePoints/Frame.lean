/-
The affine frames of the plane: one for each point with a tangent vector.
-/
import Canon.Lemmas.RibbonGraph.Surface.LevelMap

/-!
# Affine frames of the plane

A point `a` of the plane and a vector `v` give the affine map that carries the centre of the unit
square to `a` and multiplies vectors, read as complex numbers, by `v`. It carries the first
coordinate direction to `v`, depends smoothly on `(a, v)`, and is affine in it; for `v ≠ 0` it
is an orientation-preserving diffeomorphism of the plane.

## Main definitions

* `RibbonGraphB.planeFrame`: the affine map of a point and a vector.

## Main statements

* `RibbonGraphB.isEmbeddingIsotopy_planeFrame`: a smooth path of points and non-zero vectors
  gives an isotopy of the plane.
-/

open Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

/-- The affine map of the plane that carries the centre of the unit square to `u.1` and is the
multiplication by the complex number `u.2` on vectors. -/
def planeFrame (u : (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  (u.1.1 + ((p.1 - 1 / 2) * u.2.1 - (p.2 - 1 / 2) * u.2.2),
    u.1.2 + ((p.1 - 1 / 2) * u.2.2 + (p.2 - 1 / 2) * u.2.1))

theorem contDiff_uncurry_planeFrame :
    ContDiff ℝ ∞ fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => planeFrame q.1 q.2 := by
  unfold planeFrame
  fun_prop

@[simp]
theorem planeFrame_centre (u : (ℝ × ℝ) × (ℝ × ℝ)) : planeFrame u (1 / 2, 1 / 2) = u.1 := by
  simp [planeFrame]

@[simp]
theorem planeFrame_standard : planeFrame ((1 / 2, 1 / 2), (1, 0)) = id := by
  funext p
  refine Prod.ext ?_ ?_ <;> simp [planeFrame]

/-- The differential of the affine map: the multiplication by the vector. -/
def planeFrameLinear (v : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (v.1 • ContinuousLinearMap.fst ℝ ℝ ℝ - v.2 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (v.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + v.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

@[simp]
theorem planeFrameLinear_apply (v p : ℝ × ℝ) :
    planeFrameLinear v p = (v.1 * p.1 - v.2 * p.2, v.2 * p.1 + v.1 * p.2) :=
  rfl

theorem hasFDerivAt_planeFrame (u : (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) :
    HasFDerivAt (planeFrame u) (planeFrameLinear u.2) p := by
  have h : planeFrame u = fun q =>
      (u.1 - planeFrameLinear u.2 (1 / 2, 1 / 2)) + planeFrameLinear u.2 q := by
    funext q
    refine Prod.ext ?_ ?_ <;>
      simp only [planeFrame, planeFrameLinear_apply, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
        Prod.snd_sub] <;> ring
  rw [h]
  exact (planeFrameLinear u.2).hasFDerivAt.const_add _

theorem contMDiff_planeFrame (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (planeFrame u) :=
  (contDiff_uncurry_planeFrame.comp (contDiff_const.prodMk contDiff_id)).contMDiff

theorem mfderiv_planeFrame (u : (ℝ × ℝ) × (ℝ × ℝ)) (p : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFrame u) p : ℝ × ℝ →L[ℝ] ℝ × ℝ) =
      planeFrameLinear u.2 := by
  rw [mfderiv_eq_fderiv]
  exact (hasFDerivAt_planeFrame u p).fderiv

/-- The first coordinate direction at the centre goes to the point and the vector. -/
theorem tangentMap_planeFrame (u : (ℝ × ℝ) × (ℝ × ℝ)) :
    tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFrame u)
        (⟨(1 / 2, 1 / 2), (1, 0)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) =
      (⟨u.1, u.2⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) := by
  have h : ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFrame u) (1 / 2, 1 / 2) :
      ℝ × ℝ →L[ℝ] ℝ × ℝ)) (1, 0) = u.2 :=
    (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L (1, 0)) (mfderiv_planeFrame u _)).trans
      (by simp)
  show (⟨planeFrame u (1 / 2, 1 / 2), _⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)) = _
  rw [planeFrame_centre]
  exact congrArg (fun w : ℝ × ℝ => (⟨u.1, w⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) h

theorem normSq_pos_of_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 * v.1 + v.2 * v.2 := by
  rcases eq_or_ne v.1 0 with h | h
  · have : v.2 ≠ 0 := fun h' => hv (Prod.ext h h')
    nlinarith [mul_self_pos.2 this]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg v.2]

theorem det_mfderiv_planeFrame_pos {u : (ℝ × ℝ) × (ℝ × ℝ)} (hu : u.2 ≠ 0) (p : ℝ × ℝ) :
    0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (planeFrame u) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det := by
  have key : ∀ L : ℝ × ℝ →L[ℝ] ℝ × ℝ, L = planeFrameLinear u.2 → 0 < L.det := by
    rintro L rfl
    rw [det_plane]
    simpa [sub_neg_eq_add, mul_comm] using normSq_pos_of_ne_zero hu
  exact key _ (mfderiv_planeFrame u p)

theorem injective_planeFrame {u : (ℝ × ℝ) × (ℝ × ℝ)} (hu : u.2 ≠ 0) :
    Function.Injective (planeFrame u) := by
  intro p q h
  simp only [planeFrame, Prod.ext_iff] at h
  have hn := normSq_pos_of_ne_zero hu
  have h1 : (u.2.1 * u.2.1 + u.2.2 * u.2.2) * (p.1 - q.1) = 0 := by
    linear_combination u.2.1 * h.1 + u.2.2 * h.2
  have h2 : (u.2.1 * u.2.1 + u.2.2 * u.2.2) * (p.2 - q.2) = 0 := by
    linear_combination (-u.2.2) * h.1 + u.2.1 * h.2
  exact Prod.ext (sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left hn.ne'))
    (sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hn.ne'))

/-- A smooth path of points and non-zero vectors gives an isotopy of the plane. -/
theorem isEmbeddingIsotopy_planeFrame {u : ℝ → (ℝ × ℝ) × (ℝ × ℝ)} (hu : ContDiff ℝ ∞ u)
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, (u t).2 ≠ 0) :
    IsEmbeddingIsotopy (fun t => planeFrame (u t)) (⊤ : Opens (ℝ × ℝ)) (⊤ : Opens (ℝ × ℝ)) where
  contMDiff :=
    contDiff_uncurry_planeFrame.contMDiff.comp
      ((hu.contMDiff.comp contMDiff_fst).prodMk_space contMDiff_snd)
  mapsTo _ _ _ _ := trivial
  injOn t ht := (injective_planeFrame (hne t ht)).injOn
  det_pos t ht p _ := det_mfderiv_planeFrame_pos (hne t ht) p

end RibbonGraphB

end

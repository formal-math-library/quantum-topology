/-
Smooth presentations of a lens space by the three-sphere.
-/
import Canon.Lemmas.Skein.ProjectiveSpace.Tube
import Canon.Lemmas.Manifold3.ComplexSphere
import Canon.Lemmas.Manifold.SphereIsometry

/-!
# Presentations of a lens space by the three-sphere

Write a point of `ℝ⁴` as `(z, w)` with `z = x₀ + i x₁` and `w = x₂ + i x₃`, and let
`ζ = exp (2πi/p)`.  A map `π` of the unit sphere of `ℝ⁴` to an oriented three-manifold `M`
*presents `M` as the lens space `L(p, q)`* (`Skein.Lens.IsCover p q o π`) when it is smooth,
onto and orientation-preserving, so a local diffeomorphism, and its fibres are the orbits of the
rotation `(z, w) ↦ (ζ z, ζ ^ q w)`.

This file contains the complex coordinates of `ℝ⁴`, the predicate, the two core circles
`π {w = 0}` and `π {z = 0}` and the two solid tori `π {|w| ≤ |z|}` and `π {|z| ≤ |w|}` of a
presentation, and the criterion for a map `p ↦ g p / ‖g p‖` of `ℝ³` into the sphere to preserve
orientation.

## Main definitions and results

* `Skein.Lens.fstC`, `Skein.Lens.sndC`, `Skein.Lens.vec`: the complex coordinates of a vector of
  `ℝ⁴`, and the vector with given complex coordinates.
* `Skein.Lens.IsCover`: presentations of a lens space.
* `Skein.Lens.coreA`, `Skein.Lens.coreB`, `Skein.Lens.solidA`, `Skein.Lens.solidB`, with
  `Skein.Lens.IsCover.mem_coreA_iff` and its companions.
* `Skein.Lens.preservesAt_unitize_comp`: orientation of maps into the sphere.
-/

open Metric Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Lens

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four

/-! ### Complex coordinates -/

/-- The first complex coordinate `x₀ + i x₁` of a vector of `ℝ⁴`. -/
def fstC (v : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ⟨v 0, v 1⟩

/-- The second complex coordinate `x₂ + i x₃` of a vector of `ℝ⁴`. -/
def sndC (v : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  ⟨v 2, v 3⟩

/-- The vector of `ℝ⁴` with the complex coordinates `z` and `w`. -/
def vec (z w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[z.re, z.im, w.re, w.im]

/-- The first complex coordinate of the vector `(z, w)`. -/
@[simp] theorem fstC_vec (z w : ℂ) : fstC (vec z w) = z := by
  apply Complex.ext <;> simp [fstC, vec]

/-- The second complex coordinate of the vector `(z, w)`. -/
@[simp] theorem sndC_vec (z w : ℂ) : sndC (vec z w) = w := by
  apply Complex.ext <;> simp [sndC, vec]

/-- A vector of `ℝ⁴` is the vector of its complex coordinates. -/
theorem vec_fstC_sndC (v : EuclideanSpace ℝ (Fin 4)) : vec (fstC v) (sndC v) = v := by
  ext i
  fin_cases i <;> simp [vec, fstC, sndC]

/-- Two vectors of `ℝ⁴` with the same complex coordinates are equal. -/
theorem ext_coords {v v' : EuclideanSpace ℝ (Fin 4)} (h0 : fstC v = fstC v')
    (h1 : sndC v = sndC v') : v = v' := by
  rw [← vec_fstC_sndC v, ← vec_fstC_sndC v', h0, h1]

/-- The square of the norm of a vector of `ℝ⁴` in complex coordinates. -/
theorem norm_sq_eq (v : EuclideanSpace ℝ (Fin 4)) :
    ‖v‖ ^ 2 = ‖fstC v‖ ^ 2 + ‖sndC v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  simp only [Real.norm_eq_abs, sq_abs, fstC, sndC]
  ring

/-- The square of the norm of the vector `(z, w)`. -/
theorem norm_sq_vec (z w : ℂ) : ‖vec z w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_sq_eq, fstC_vec, sndC_vec]

/-- The first complex coordinate of a real multiple. -/
theorem fstC_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : fstC (c • v) = (c : ℂ) * fstC v := by
  apply Complex.ext <;> simp [fstC]

/-- The second complex coordinate of a real multiple. -/
theorem sndC_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 4)) : sndC (c • v) = (c : ℂ) * sndC v := by
  apply Complex.ext <;> simp [sndC]

/-- The first complex coordinate of the zero vector. -/
@[simp] theorem fstC_zero : fstC 0 = 0 := by
  apply Complex.ext <;> simp [fstC]

/-- The second complex coordinate of the zero vector. -/
@[simp] theorem sndC_zero : sndC 0 = 0 := by
  apply Complex.ext <;> simp [sndC]

/-- A vector with nonzero first complex coordinate is not zero. -/
theorem vec_ne_zero_of_left {z : ℂ} (hz : z ≠ 0) (w : ℂ) : vec z w ≠ 0 := by
  intro h
  apply hz
  have h1 := congrArg fstC h
  rwa [fstC_vec, fstC_zero] at h1

/-- The vector `(z, w)` depends smoothly on parameters on which `z` and `w` depend smoothly. -/
theorem contDiff_vec {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {z w : V → ℂ}
    (hz : ContDiff ℝ ∞ z) (hw : ContDiff ℝ ∞ w) : ContDiff ℝ ∞ fun x => vec (z x) (w x) := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.comp hz
  · exact Complex.imCLM.contDiff.comp hz
  · exact Complex.reCLM.contDiff.comp hw
  · exact Complex.imCLM.contDiff.comp hw

/-! ### Presentations of a lens space -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The map `π` of the unit sphere of `ℝ⁴` presents the oriented three-manifold `M` as the lens
space `L(p, q)`: it is smooth, onto and orientation-preserving, and two points `x`, `y` have
the same image exactly when `y = (ζ ^ k z, ζ ^ (q k) w)` for the complex coordinates `(z, w)` of
`x`, an integer `k` and `ζ = exp (2πi/p)`. -/
structure IsCover (p : ℕ) (q : ℤ) (o : Manifold.Orientation I M)
    (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Prop where
  /-- The presentation is smooth. -/
  contMDiff : ContMDiff (𝓡 3) I ∞ π
  /-- The presentation is onto. -/
  surjective : Surjective π
  /-- The presentation preserves orientation, from the standard orientation of the sphere. -/
  preserves : (Manifold.sphereOrientation 3).Preserves o π
  /-- The fibres of the presentation are the orbits of the rotation. -/
  eq_iff : ∀ x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, π x = π y ↔ ∃ k : ℤ,
    fstC (y : EuclideanSpace ℝ (Fin 4)) =
        ((Circle.exp (2 * Real.pi / p) ^ k : Circle) : ℂ) * fstC (x : EuclideanSpace ℝ (Fin 4)) ∧
      sndC (y : EuclideanSpace ℝ (Fin 4)) =
        ((Circle.exp (2 * Real.pi / p) ^ (q * k) : Circle) : ℂ) *
          sndC (x : EuclideanSpace ℝ (Fin 4))

namespace IsCover

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- Points of the same fibre of a presentation have first complex coordinates of the same
norm. -/
theorem norm_fstC_eq (h : IsCover p q o π) {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hxy : π x = π y) :
    ‖fstC (y : EuclideanSpace ℝ (Fin 4))‖ = ‖fstC (x : EuclideanSpace ℝ (Fin 4))‖ := by
  obtain ⟨k, h0, -⟩ := (h.eq_iff x y).1 hxy
  rw [h0, norm_mul, Circle.norm_coe, one_mul]

/-- Points of the same fibre of a presentation have second complex coordinates of the same
norm. -/
theorem norm_sndC_eq (h : IsCover p q o π) {x y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hxy : π x = π y) :
    ‖sndC (y : EuclideanSpace ℝ (Fin 4))‖ = ‖sndC (x : EuclideanSpace ℝ (Fin 4))‖ := by
  obtain ⟨k, -, h1⟩ := (h.eq_iff x y).1 hxy
  rw [h1, norm_mul, Circle.norm_coe, one_mul]

end IsCover

/-! ### The cores and the solid tori of a presentation -/

/-- The image of the circle `w = 0` of the sphere: the core of the first solid torus. -/
def coreA (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Set M :=
  π '' {x | sndC (x : EuclideanSpace ℝ (Fin 4)) = 0}

/-- The image of the circle `z = 0` of the sphere: the core of the second solid torus. -/
def coreB (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Set M :=
  π '' {x | fstC (x : EuclideanSpace ℝ (Fin 4)) = 0}

/-- The image of the solid torus `|w| ≤ |z|` of the sphere, around the circle `w = 0`. -/
def solidA (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Set M :=
  π '' {x | ‖sndC (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖fstC (x : EuclideanSpace ℝ (Fin 4))‖}

/-- The image of the solid torus `|z| ≤ |w|` of the sphere, around the circle `z = 0`. -/
def solidB (π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) : Set M :=
  π '' {x | ‖fstC (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖sndC (x : EuclideanSpace ℝ (Fin 4))‖}

namespace IsCover

variable {p : ℕ} {q : ℤ} {o : Manifold.Orientation I M}
  {π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}

/-- The image of a point of the sphere lies on the first core exactly when its second complex
coordinate vanishes. -/
theorem mem_coreA_iff (h : IsCover p q o π) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    π x ∈ coreA π ↔ sndC (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h1 := h.norm_sndC_eq hyx
    rw [show sndC (y : EuclideanSpace ℝ (Fin 4)) = 0 from hy, norm_zero] at h1
    exact norm_eq_zero.1 h1
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The image of a point of the sphere lies on the second core exactly when its first complex
coordinate vanishes. -/
theorem mem_coreB_iff (h : IsCover p q o π) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    π x ∈ coreB π ↔ fstC (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    have h1 := h.norm_fstC_eq hyx
    rw [show fstC (y : EuclideanSpace ℝ (Fin 4)) = 0 from hy, norm_zero] at h1
    exact norm_eq_zero.1 h1
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The image of a point of the sphere lies in the first solid torus exactly when
`|w| ≤ |z|`. -/
theorem mem_solidA_iff (h : IsCover p q o π) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    π x ∈ solidA π ↔
      ‖sndC (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖fstC (x : EuclideanSpace ℝ (Fin 4))‖ := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [h.norm_sndC_eq hyx, h.norm_fstC_eq hyx]
    exact hy
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The image of a point of the sphere lies in the second solid torus exactly when
`|z| ≤ |w|`. -/
theorem mem_solidB_iff (h : IsCover p q o π) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    π x ∈ solidB π ↔
      ‖fstC (x : EuclideanSpace ℝ (Fin 4))‖ ≤ ‖sndC (x : EuclideanSpace ℝ (Fin 4))‖ := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rw [h.norm_sndC_eq hyx, h.norm_fstC_eq hyx]
    exact hy
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The two cores of a presentation are disjoint. -/
theorem disjoint_coreA_coreB (h : IsCover p q o π) : Disjoint (coreA π) (coreB π) := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hB
  have h0 := (h.mem_coreB_iff x).1 hB
  have h1 : sndC (x : EuclideanSpace ℝ (Fin 4)) = 0 := hx
  have hn := norm_sq_eq (x : EuclideanSpace ℝ (Fin 4))
  rw [h0, h1, norm_zero, mem_sphere_zero_iff_norm.1 x.2] at hn
  norm_num at hn

end IsCover

/-! ### Orientation of maps into the sphere -/

/-- A smooth map `g` of `ℝ³` into the nonzero vectors of `ℝ⁴` gives the map `p ↦ g p / ‖g p‖`
into the unit sphere, which preserves orientation at the points where the vector `g p` followed
by the three partial derivatives of `g` has positive determinant. -/
theorem preservesAt_unitize_comp {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}
    (hg : ContDiff ℝ ∞ g) (h0 : ∀ p, g p ≠ 0) (p : EuclideanSpace ℝ (Fin 3))
    (hdet : 0 < (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      (Fin.cons (g p) fun j : Fin 3 => fderiv ℝ g p (EuclideanSpace.single j (1 : ℝ)))) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.sphereOrientation 3)
      (fun q => RP3.unitize (g q)) p := by
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ fun q => RP3.unitize (g q) :=
    RP3.contMDiff_unitize_comp hg.contMDiff h0
  have hfd : MDifferentiableAt (𝓡 3) (𝓡 3) (fun q => RP3.unitize (g q)) p :=
    (hf p).mdifferentiableAt (by simp)
  rw [Manifold.preservesAt_euclidean_sphereOrientation_iff 3 hfd]
  have hfun : (fun y => ((RP3.unitize (g y) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4))) = fun y => ‖g y‖⁻¹ • g y :=
    funext fun y => RP3.coe_unitize (h0 y)
  have hgd : DifferentiableAt ℝ g p := hg.differentiable (by simp) p
  have hρ : DifferentiableAt ℝ (fun y => ‖g y‖⁻¹) p :=
    (hgd.norm ℝ (h0 p)).inv (norm_ne_zero_iff.2 (h0 p))
  have hder : ∀ v, fderiv ℝ (fun y => ‖g y‖⁻¹ • g y) p v =
      fderiv ℝ (fun y => ‖g y‖⁻¹) p v • g p + ‖g p‖⁻¹ • fderiv ℝ g p v := by
    intro v
    rw [fderiv_fun_smul hρ hgd]
    simp [add_comm]
  rw [hfun, RP3.coe_unitize (h0 p)]
  simp only [hder]
  rw [RP3.det_cons_smul_add]
  exact mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 (h0 p))) 4) hdet

end Skein.Lens

/-
The covering of the thickened torus by `ℝ³` in the coordinates of a frame of the plane.
-/
import Canon.Skein.Torus
import Canon.Lemmas.Skein.CheckerLattice
import Canon.Lemmas.Skein.SurfaceChart
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Torus.Covering
import Canon.Lemmas.Torus.SlopeParam

/-!
# The covering of the thickened torus in the coordinates of a frame

The thickened torus `(Circle × Circle) × ℝ` is covered by `ℝ³`.  To draw links of the thickened
torus whose components follow curves of given slopes it is convenient to use, upstairs, linear
coordinates in which these curves are coordinate lines.  For a frame `(e₁, e₂)` of the plane,
this file studies the map sending the point `p` of `ℝ³` to the image of
`(2π (p 0 • e₁ + p 1 • e₂), p 2)` under the covering `((x, y), h) ↦ ((exp (i x), exp (i y)), h)`.

## Main definitions and results

* `Skein.frameCover e₁ e₂`, `Skein.frameLattice e₁ e₂`: the covering and its deck lattice.
* `Skein.isLatticeCover_frameCover`: for a frame of non-zero determinant the covering is a smooth
  immersion whose fibres are the cosets of the lattice.
* `Skein.frameLattice_eq_gridLattice`: for an integer frame of determinant `1` the lattice is
  `ℤ² × 0`; `Skein.frameLattice_half_eq_checkerLattice`: for the half sum and half difference of
  such a frame it is the checkerboard lattice.
* `Skein.preserves_frameCover`: for a frame of positive determinant the covering preserves
  orientation.
* `Skein.frameCover_image_line`: the vertical strip over a line whose direction is an integer
  vector `(m, n)` in the frame is mapped onto the product of the curve of slope `(m, n)` with a
  segment of heights; the corollaries treat the coordinate axes and the two diagonals of an
  integer frame.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

/-! ### The frame maps -/

/-- The linear map of `ℝ³` onto `(ℝ × ℝ) × ℝ` attached to a frame `(e₁, e₂)` of the plane: the
point `p` goes to `(2π (p 0 • e₁ + p 1 • e₂), p 2)`. -/
def frameLin (e₁ e₂ : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ :=
  ContinuousLinearMap.prod
    ((2 * Real.pi) •
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight e₁ +
        (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).smulRight e₂))
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)

/-- The value of `Skein.frameLin`. -/
theorem frameLin_apply (e₁ e₂ : ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    frameLin e₁ e₂ p = ((2 * Real.pi) • (p 0 • e₁ + p 1 • e₂), p 2) := by
  simp [frameLin]

/-- The covering of the thickened torus by `ℝ³` in the coordinates of a frame `(e₁, e₂)` of the
plane: the point `p` goes to the image of `(2π (p 0 • e₁ + p 1 • e₂), p 2)` under the standard
covering `((s, t), h) ↦ ((exp (i s), exp (i t)), h)`. -/
def frameCover (e₁ e₂ : ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 3)) : (Circle × Circle) × ℝ :=
  SmoothCover.thickTorus ((2 * Real.pi) • (p 0 • e₁ + p 1 • e₂), p 2)

/-- The covering of the thickened torus in the coordinates of a frame is the standard covering
after the linear map of the frame. -/
theorem frameCover_eq_comp (e₁ e₂ : ℝ × ℝ) :
    frameCover e₁ e₂ = SmoothCover.thickTorus ∘ frameLin e₁ e₂ := by
  funext p
  rw [Function.comp_apply, frameLin_apply]
  rfl

/-- The covering of the thickened torus in the coordinates of a frame, in terms of the
exponential map of the circle. -/
theorem frameCover_apply (e₁ e₂ : ℝ × ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    frameCover e₁ e₂ p =
      ((Circle.exp (2 * Real.pi * (p 0 * e₁.1 + p 1 * e₂.1)),
        Circle.exp (2 * Real.pi * (p 0 * e₁.2 + p 1 * e₂.2))), p 2) := by
  rw [frameCover, SmoothCover.thickTorus_apply]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]

/-- The deck lattice of the covering `Skein.frameCover e₁ e₂`: the vectors `γ` of `ℝ³` with
`γ 2 = 0` for which `γ 0 • e₁ + γ 1 • e₂` has integer coordinates. -/
def frameLattice (e₁ e₂ : ℝ × ℝ) : AddSubgroup (EuclideanSpace ℝ (Fin 3)) where
  carrier := {γ | γ 2 = 0 ∧ ∃ m n : ℤ, γ 0 • e₁ + γ 1 • e₂ = ((m : ℝ), (n : ℝ))}
  zero_mem' := ⟨by simp, 0, 0, by ext <;> simp⟩
  add_mem' := by
    rintro x y ⟨hx, m, n, hmn⟩ ⟨hy, m', n', hmn'⟩
    refine ⟨by simp [hx, hy], m + m', n + n', ?_⟩
    have h0 : (x + y) 0 = x 0 + y 0 := rfl
    have h1 : (x + y) 1 = x 1 + y 1 := rfl
    rw [h0, h1, add_smul, add_smul, add_add_add_comm, hmn, hmn']
    simp
  neg_mem' := by
    rintro x ⟨hx, m, n, hmn⟩
    refine ⟨by simp [hx], -m, -n, ?_⟩
    have h0 : (-x) 0 = -x 0 := rfl
    have h1 : (-x) 1 = -x 1 := rfl
    rw [h0, h1, neg_smul, neg_smul, ← neg_add, hmn]
    simp

/-- Membership in `Skein.frameLattice`. -/
theorem mem_frameLattice {e₁ e₂ : ℝ × ℝ} {γ : EuclideanSpace ℝ (Fin 3)} :
    γ ∈ frameLattice e₁ e₂ ↔ γ 2 = 0 ∧ ∃ m n : ℤ, γ 0 • e₁ + γ 1 • e₂ = ((m : ℝ), (n : ℝ)) :=
  Iff.rfl

/-! ### The coverings are lattice covers -/

/-- The vectors of a frame with non-zero determinant are linearly independent. -/
theorem eq_zero_of_frame_smul_eq_zero {e₁ e₂ : ℝ × ℝ} (h : e₁.1 * e₂.2 - e₁.2 * e₂.1 ≠ 0)
    {x y : ℝ} (hxy : (2 * Real.pi) • (x • e₁ + y • e₂) = 0) : x = 0 ∧ y = 0 := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hv : x • e₁ + y • e₂ = 0 := (smul_eq_zero.1 hxy).resolve_left hpi
  have ha : x * e₁.1 + y * e₂.1 = 0 := by simpa using congrArg Prod.fst hv
  have hb : x * e₁.2 + y * e₂.2 = 0 := by simpa using congrArg Prod.snd hv
  constructor
  · have : x * (e₁.1 * e₂.2 - e₁.2 * e₂.1) = 0 := by linear_combination e₂.2 * ha - e₂.1 * hb
    exact (mul_eq_zero.1 this).resolve_right h
  · have : y * (e₁.1 * e₂.2 - e₁.2 * e₂.1) = 0 := by linear_combination e₁.1 * hb - e₁.2 * ha
    exact (mul_eq_zero.1 this).resolve_right h

/-- Two points of the plane, given by their coordinates in a frame, have the same image on the
torus exactly when the difference of their coordinates gives an integer vector. -/
theorem torus_frame_eq_iff (e₁ e₂ : ℝ × ℝ) (x₀ x₁ y₀ y₁ : ℝ) :
    SmoothCover.torus ((2 * Real.pi) • (x₀ • e₁ + x₁ • e₂)) =
        SmoothCover.torus ((2 * Real.pi) • (y₀ • e₁ + y₁ • e₂)) ↔
      ∃ m n : ℤ, (x₀ - y₀) • e₁ + (x₁ - y₁) • e₂ = ((m : ℝ), (n : ℝ)) := by
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  rw [SmoothCover.torus_eq_iff]
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
    Prod.ext_iff]
  constructor
  · rintro ⟨m, k, hm, hk⟩
    refine ⟨m, k, ?_, ?_⟩
    · apply mul_left_cancel₀ hpi
      linear_combination hm
    · apply mul_left_cancel₀ hpi
      linear_combination hk
  · rintro ⟨m, k, hm, hk⟩
    refine ⟨m, k, ?_, ?_⟩
    · linear_combination (2 * Real.pi) * hm
    · linear_combination (2 * Real.pi) * hk

/-- The linear map of `ℝ³` attached to a frame with non-zero determinant is injective. -/
theorem frameLin_injective {e₁ e₂ : ℝ × ℝ} (h : e₁.1 * e₂.2 - e₁.2 * e₂.1 ≠ 0) :
    Function.Injective (frameLin e₁ e₂) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  rw [frameLin_apply] at hp
  have h2 : p 2 = 0 := congrArg Prod.snd hp
  obtain ⟨h0, h1⟩ := eq_zero_of_frame_smul_eq_zero h (congrArg Prod.fst hp)
  ext k
  fin_cases k <;> simp [h0, h1, h2]

/-- Two points of `ℝ³` have the same image under `Skein.frameCover e₁ e₂` exactly when they
differ by a vector of the lattice `Skein.frameLattice e₁ e₂`. -/
theorem frameCover_eq_iff (e₁ e₂ : ℝ × ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    frameCover e₁ e₂ x = frameCover e₁ e₂ y ↔ x - y ∈ frameLattice e₁ e₂ := by
  have h2 : (x - y) 2 = x 2 - y 2 := rfl
  rw [frameCover, frameCover, SmoothCover.thickTorus, Prod.map_apply, Prod.map_apply,
    Prod.mk.injEq, torus_frame_eq_iff, mem_frameLattice, h2, sub_eq_zero, and_comm]
  rfl

/-- The covering of the thickened torus is smooth when its source carries its structure of
normed space (rather than of product manifold). -/
theorem contMDiff_thickTorus_self :
    ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞ SmoothCover.thickTorus := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]
  exact SmoothCover.contMDiff_thickTorus

/-- The differential of the covering of the thickened torus is bijective at every point, the
source carrying its structure of normed space. -/
theorem mfderiv_thickTorus_self_bijective (y : (ℝ × ℝ) × ℝ) :
    Function.Bijective (mfderiv 𝓘(ℝ, (ℝ × ℝ) × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      SmoothCover.thickTorus y) := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod, modelWithCornersSelf_prod,
    ← chartedSpaceSelf_prod]
  exact SmoothCover.mfderiv_thickTorus_bijective y

/-- **The covering of the thickened torus in the coordinates of a frame.**  For a frame
`(e₁, e₂)` of the plane with non-zero determinant, `Skein.frameCover e₁ e₂` is a smooth
immersion of `ℝ³` into the thickened torus whose fibres are the cosets of the lattice
`Skein.frameLattice e₁ e₂`. -/
theorem isLatticeCover_frameCover {e₁ e₂ : ℝ × ℝ} (h : e₁.1 * e₂.2 - e₁.2 * e₂.1 ≠ 0) :
    IsLatticeCover (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (frameCover e₁ e₂)
      (frameLattice e₁ e₂) := by
  have hsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ∞
      (frameCover e₁ e₂) := by
    rw [frameCover_eq_comp]
    exact contMDiff_thickTorus_self.comp (frameLin e₁ e₂).contDiff.contMDiff
  refine ⟨hsm, fun x => ?_, fun x => BoundarylessManifold.isInteriorPoint,
    fun x y => frameCover_eq_iff e₁ e₂ x y⟩
  rw [frameCover_eq_comp]
  have h1 : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      SmoothCover.thickTorus (frameLin e₁ e₂ x) :=
    contMDiff_thickTorus_self.mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (frameLin e₁ e₂) x :=
    (frameLin e₁ e₂).differentiableAt.mdifferentiableAt
  rw [mfderiv_comp x h1 h2]
  refine (mfderiv_thickTorus_self_bijective _).1.comp ?_
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  exact frameLin_injective h

/-! ### The lattices of an integer frame and of its half frame -/

/-- For an integer frame `(p, q)`, `(r, s)` of determinant `1`, the combination
`x • (p, q) + y • (r, s)` has integer coordinates exactly when `x` and `y` are integers. -/
theorem exists_int_frame_iff {p q r s : ℤ} (h : p * s - q * r = 1) (x y : ℝ) :
    (∃ m n : ℤ, x • ((p : ℝ), (q : ℝ)) + y • ((r : ℝ), (s : ℝ)) = ((m : ℝ), (n : ℝ))) ↔
      (∃ a : ℤ, x = a) ∧ ∃ b : ℤ, y = b := by
  have hR : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨m, n, hm, hn⟩
    refine ⟨⟨m * s - n * r, ?_⟩, ⟨p * n - q * m, ?_⟩⟩
    · push_cast
      linear_combination (-x) * hR + (s : ℝ) * hm - (r : ℝ) * hn
    · push_cast
      linear_combination (-y) * hR + (p : ℝ) * hn - (q : ℝ) * hm
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨a * p + b * r, a * q + b * s, ?_, ?_⟩
    · rw [ha, hb]
      push_cast
      ring
    · rw [ha, hb]
      push_cast
      ring

/-- For the half frame `((p + r) / 2, (q + s) / 2)`, `((r - p) / 2, (s - q) / 2)` of an integer
frame `(p, q)`, `(r, s)` of determinant `1`, the combination of the two vectors with
coefficients `x` and `y` has integer coordinates exactly when `x` and `y` are integers of the
same parity. -/
theorem exists_int_half_frame_iff {p q r s : ℤ} (h : p * s - q * r = 1) (x y : ℝ) :
    (∃ m n : ℤ, x • (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2) +
        y • (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) = ((m : ℝ), (n : ℝ))) ↔
      ∃ a b : ℤ, x = a ∧ y = b ∧ 2 ∣ a - b := by
  have hR : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
  constructor
  · rintro ⟨m, n, hm, hn⟩
    -- the integers `u = (x - y) / 2` and `v = (x + y) / 2`
    have hu : (x - y) / 2 = ((m * s - n * r : ℤ) : ℝ) := by
      push_cast
      linear_combination (-((x - y) / 2)) * hR + (s : ℝ) * hm - (r : ℝ) * hn
    have hv : (x + y) / 2 = ((p * n - q * m : ℤ) : ℝ) := by
      push_cast
      linear_combination (-((x + y) / 2)) * hR + (p : ℝ) * hn - (q : ℝ) * hm
    refine ⟨(m * s - n * r) + (p * n - q * m), (p * n - q * m) - (m * s - n * r), ?_, ?_,
      ⟨m * s - n * r, by ring⟩⟩
    · push_cast at hu hv ⊢
      linear_combination hu + hv
    · push_cast at hu hv ⊢
      linear_combination hv - hu
  · rintro ⟨a, b, ha, hb, ⟨c, hc⟩⟩
    have hc' : (a : ℝ) - b = 2 * c := by exact_mod_cast hc
    refine ⟨p * c + r * (b + c), q * c + s * (b + c), ?_, ?_⟩
    · rw [ha, hb]
      push_cast
      linear_combination ((p : ℝ) + r) / 2 * hc'
    · rw [ha, hb]
      push_cast
      linear_combination ((q : ℝ) + s) / 2 * hc'

/-- For an integer frame of determinant `1` the deck lattice is the lattice `ℤ² × 0`. -/
theorem frameLattice_eq_gridLattice {p q r s : ℤ} (h : p * s - q * r = 1) :
    frameLattice ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) = gridLattice := by
  ext γ
  rw [mem_frameLattice, mem_gridLattice, exists_int_frame_iff h, and_comm, and_assoc]

/-- For the half frame `((p + r) / 2, (q + s) / 2)`, `((r - p) / 2, (s - q) / 2)` of an integer
frame `(p, q)`, `(r, s)` of determinant `1`, the deck lattice is the checkerboard lattice. -/
theorem frameLattice_half_eq_checkerLattice {p q r s : ℤ} (h : p * s - q * r = 1) :
    frameLattice (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2)
      (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2) = checkerLattice := by
  ext γ
  rw [mem_frameLattice, mem_checkerLattice, exists_int_half_frame_iff h]

/-- The covering in the coordinates of an integer frame of determinant `1` is a smooth immersion
whose fibres are the cosets of the lattice `ℤ² × 0`. -/
theorem isLatticeCover_frameCover_int {p q r s : ℤ} (h : p * s - q * r = 1) :
    IsLatticeCover (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ))) gridLattice := by
  have hR : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  rw [← frameLattice_eq_gridLattice h]
  refine isLatticeCover_frameCover ?_
  simp only
  rw [hR]
  exact one_ne_zero

/-- The covering in the coordinates of the half frame of an integer frame of determinant `1` is
a smooth immersion whose fibres are the cosets of the checkerboard lattice. -/
theorem isLatticeCover_frameCover_half {p q r s : ℤ} (h : p * s - q * r = 1) :
    IsLatticeCover (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2)
        (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2)) checkerLattice := by
  have hR : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  rw [← frameLattice_half_eq_checkerLattice h]
  refine isLatticeCover_frameCover ?_
  simp only
  have hdet : ((p : ℝ) + r) / 2 * (((s : ℝ) - q) / 2) - ((q : ℝ) + s) / 2 * (((r : ℝ) - p) / 2) =
      1 / 2 := by
    linear_combination (1 / 2 : ℝ) * hR
  rw [hdet]
  norm_num

/-! ### Orientation -/

/-- **The covering in the coordinates of a positive frame preserves orientation**, from `ℝ³`
with its standard orientation to the thickened torus, oriented as the product of the torus and
the line oriented upwards.  The orientation is written out as this product, so that the file
does not depend on the skein algebra. -/
theorem preserves_frameCover {e₁ e₂ : ℝ × ℝ} (h : 0 < e₁.1 * e₂.2 - e₁.2 * e₂.1) :
    (Manifold.Orientation.euclidean 3).Preserves
      (Surface.torusOrientation.prod Manifold3.realLine) (frameCover e₁ e₂) := by
  have hdet : 0 < ((2 * Real.pi) • e₁).1 * ((2 * Real.pi) • e₂).2 -
      ((2 * Real.pi) • e₁).2 * ((2 * Real.pi) • e₂).1 := by
    have hpos : 0 < (2 * Real.pi) ^ 2 * (e₁.1 * e₂.2 - e₁.2 * e₂.1) := by positivity
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    linarith
  have key := preserves_planeChart_frame (o := Surface.torusOrientation)
    (ψ := SmoothCover.torus) (fun p => SmoothCover.mdifferentiableAt_torus p)
    Surface.preserves_torusCover hdet
  have heq : frameCover e₁ e₂ = fun p : EuclideanSpace ℝ (Fin 3) =>
      (SmoothCover.torus (p 0 • ((2 * Real.pi) • e₁) + p 1 • ((2 * Real.pi) • e₂)), p 2) := by
    funext p
    rw [smul_comm (p 0), smul_comm (p 1), ← smul_add]
    rfl
  rw [heq]
  exact key

/-- The covering in the coordinates of an integer frame of determinant `1` preserves
orientation. -/
theorem preserves_frameCover_int {p q r s : ℤ} (h : p * s - q * r = 1) :
    (Manifold.Orientation.euclidean 3).Preserves
      (Surface.torusOrientation.prod Manifold3.realLine)
      (frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ))) := by
  have hR : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  exact preserves_frameCover (by simp only; linarith)

/-- The covering in the coordinates of the half frame of an integer frame of determinant `1`
preserves orientation. -/
theorem preserves_frameCover_half {p q r s : ℤ} (h : p * s - q * r = 1) :
    (Manifold.Orientation.euclidean 3).Preserves
      (Surface.torusOrientation.prod Manifold3.realLine)
      (frameCover (((p : ℝ) + r) / 2, ((q : ℝ) + s) / 2)
        (((r : ℝ) - p) / 2, ((s : ℝ) - q) / 2)) := by
  have hR : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  exact preserves_frameCover (by simp only; linarith)

/-! ### Images of lines -/

/-- A point of `ℝ³` on the line of direction `(v₀, v₁)` through the origin of the horizontal
plane, where `v₀ • e₁ + v₁ • e₂` is the integer vector `(m, n)`, is sent by the covering to a
point of the curve of slope `(m, n)` at the same height. -/
theorem frameCover_line {e₁ e₂ : ℝ × ℝ} {v₀ v₁ : ℝ} {m n : ℤ}
    (hv : v₀ • e₁ + v₁ • e₂ = ((m : ℝ), (n : ℝ))) (t h : ℝ) :
    frameCover e₁ e₂ !₂[t * v₀, t * v₁, h] = (Torus.slopeParam m n t, h) := by
  have hm : v₀ * e₁.1 + v₁ * e₂.1 = m := by simpa using congrArg Prod.fst hv
  have hn : v₀ * e₁.2 + v₁ * e₂.2 = n := by simpa using congrArg Prod.snd hv
  rw [frameCover_apply, Torus.slopeParam]
  have h0 : (!₂[t * v₀, t * v₁, h] : EuclideanSpace ℝ (Fin 3)) 0 = t * v₀ := rfl
  have h1 : (!₂[t * v₀, t * v₁, h] : EuclideanSpace ℝ (Fin 3)) 1 = t * v₁ := rfl
  have h2 : (!₂[t * v₀, t * v₁, h] : EuclideanSpace ℝ (Fin 3)) 2 = h := rfl
  rw [h0, h1, h2]
  congr 3
  · linear_combination (2 * Real.pi * t) * hm
  · linear_combination (2 * Real.pi * t) * hn

/-- The covering maps the vertical strip over the line of direction `(v₀, v₁)`, between the
heights `a` and `b`, onto the product of the curve of slope `(m, n)` of the torus with the
segment of heights, where `(m, n)` is the integer vector `v₀ • e₁ + v₁ • e₂`. -/
theorem frameCover_image_line {e₁ e₂ : ℝ × ℝ} {v₀ v₁ : ℝ} {m n : ℤ}
    (hv : v₀ • e₁ + v₁ • e₂ = ((m : ℝ), (n : ℝ))) (a b : ℝ) :
    frameCover e₁ e₂ '' {x | (∃ t : ℝ, x 0 = t * v₀ ∧ x 1 = t * v₁) ∧ x 2 ∈ Set.Icc a b} =
      torusCurve m n ×ˢ Set.Icc a b := by
  have hcurve : torusCurve m n = Set.range (Torus.slopeParam m n) :=
    (Torus.range_slopeParam m n).symm
  ext y
  constructor
  · rintro ⟨x, ⟨⟨t, h0, h1⟩, h2⟩, rfl⟩
    have hx : x = !₂[t * v₀, t * v₁, x 2] := by
      ext k
      fin_cases k
      · exact h0
      · exact h1
      · rfl
    rw [hx, frameCover_line hv, hcurve]
    exact ⟨⟨t, rfl⟩, h2⟩
  · rintro ⟨hy1, hy2⟩
    rw [hcurve] at hy1
    obtain ⟨t, ht⟩ := hy1
    refine ⟨!₂[t * v₀, t * v₁, y.2], ⟨⟨t, rfl, rfl⟩, hy2⟩, ?_⟩
    rw [frameCover_line hv, ht]

/-- For the integer frame `(p, q)`, `(r, s)` the covering maps the vertical strip over the first
coordinate axis onto the product of the curve of slope `(p, q)` with the segment of heights. -/
theorem frameCover_image_fst_axis (p q r s : ℤ) (a b : ℝ) :
    frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) '' {x | x 1 = 0 ∧ x 2 ∈ Set.Icc a b} =
      torusCurve p q ×ˢ Set.Icc a b := by
  have hv : (1 : ℝ) • ((p : ℝ), (q : ℝ)) + (0 : ℝ) • ((r : ℝ), (s : ℝ)) = ((p : ℝ), (q : ℝ)) := by
    simp
  rw [← frameCover_image_line hv a b]
  congr 1
  ext x
  simp only [mul_one, mul_zero, Set.mem_ofPred_eq, exists_and_right, exists_eq', true_and]

/-- For the integer frame `(p, q)`, `(r, s)` the covering maps the vertical strip over the second
coordinate axis onto the product of the curve of slope `(r, s)` with the segment of heights. -/
theorem frameCover_image_snd_axis (p q r s : ℤ) (a b : ℝ) :
    frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) '' {x | x 0 = 0 ∧ x 2 ∈ Set.Icc a b} =
      torusCurve r s ×ˢ Set.Icc a b := by
  have hv : (0 : ℝ) • ((p : ℝ), (q : ℝ)) + (1 : ℝ) • ((r : ℝ), (s : ℝ)) = ((r : ℝ), (s : ℝ)) := by
    simp
  rw [← frameCover_image_line hv a b]
  congr 1
  ext x
  simp only [mul_one, mul_zero, Set.mem_ofPred_eq, exists_and_left, exists_eq', and_true]

/-- For the integer frame `(p, q)`, `(r, s)` the covering maps the vertical strip over the
diagonal onto the product of the curve of slope `(p + r, q + s)` with the segment of
heights. -/
theorem frameCover_image_diagonal (p q r s : ℤ) (a b : ℝ) :
    frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) '' {x | x 0 = x 1 ∧ x 2 ∈ Set.Icc a b} =
      torusCurve (p + r) (q + s) ×ˢ Set.Icc a b := by
  have hv : (1 : ℝ) • ((p : ℝ), (q : ℝ)) + (1 : ℝ) • ((r : ℝ), (s : ℝ)) =
      (((p + r : ℤ) : ℝ), ((q + s : ℤ) : ℝ)) := by
    simp
  rw [← frameCover_image_line hv a b]
  congr 1
  ext x
  simp only [mul_one, Set.mem_ofPred_eq, and_congr_left_iff]
  intro _
  constructor
  · intro h
    exact ⟨x 0, rfl, h.symm⟩
  · rintro ⟨t, h0, h1⟩
    rw [h0, h1]

/-- For the integer frame `(p, q)`, `(r, s)` the covering maps the vertical strip over the
anti-diagonal onto the product of the curve of slope `(p - r, q - s)` with the segment of
heights. -/
theorem frameCover_image_antidiagonal (p q r s : ℤ) (a b : ℝ) :
    frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (s : ℝ)) '' {x | x 0 = -x 1 ∧ x 2 ∈ Set.Icc a b} =
      torusCurve (p - r) (q - s) ×ˢ Set.Icc a b := by
  have hv : (1 : ℝ) • ((p : ℝ), (q : ℝ)) + (-1 : ℝ) • ((r : ℝ), (s : ℝ)) =
      (((p - r : ℤ) : ℝ), ((q - s : ℤ) : ℝ)) := by
    simp [sub_eq_add_neg]
  rw [← frameCover_image_line hv a b]
  congr 1
  ext x
  simp only [mul_one, mul_neg, Set.mem_ofPred_eq, and_congr_left_iff]
  intro _
  constructor
  · intro h
    exact ⟨x 0, rfl, by rw [h]; simp⟩
  · rintro ⟨t, h0, h1⟩
    rw [h0, h1]
    simp

end Skein

/-
Curves and pairs in the frames to which an isometry carries them.
-/
import Canon.Lemmas.SeibergWitten.FrameRotation.Bounds
import Canon.Lemmas.SeibergWitten.VortexSurface.WideCurve

/-!
# Isometries between two frames

An isometry carries pairs and holomorphic curves from one frame of a three-manifold to another one.
Spinors are turned with the frames, and by unit quaternions that carry the unit fields of the
spin-c structures to each other. The unit quaternions may contain a phase.

## Main definitions

* `SeibergWitten.VortexSurface.FrameTurn`: the data of an isometry.
* `SeibergWitten.VortexSurface.FrameTurn.Carries`: it carries one Dirac operator to the other one.
* `SeibergWitten.VortexSurface.FrameTurn.curve`: holomorphic curves in the other frame.
* `SeibergWitten.VortexSurface.FrameTurn.IsParallel`: turns that are parallel on normal discs.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Spinors in another frame: the matrix `A` turns the frame, and right multiplication with `q` the
unit field. -/
def turnSpinor (A : Matrix (Fin 3) (Fin 3) ℝ) (q : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => rotQ A p * q
      map_add' := fun p p' => by rw [rotQ_add, add_mul]
      map_smul' := fun c p => by rw [rotQ_smul, smul_mul_assoc, RingHom.id_apply] }

/-- The data of an isometry from a frame of `Y` to another one. -/
structure FrameTurn (Y : Type*) [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
    where
  /-- The isometry. -/
  map : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y
  /-- The first frame in terms of the second one. -/
  matrix : Y → Matrix (Fin 3) (Fin 3) ℝ
  /-- The unit quaternions that turn the unit fields. -/
  unit : Y → ℍ[ℝ]
  /-- The difference of the connections. -/
  base : Y → Fin 3 → ℝ

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}

namespace FrameTurn

variable (T : FrameTurn Y)

/-- The spinors at a point. -/
def turn (y : Y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := turnSpinor (T.matrix y) (T.unit y)

/-- A path of spinors in the first frame. -/
def spinor (σ : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] := T.turn y (σ t (T.map y))

/-- A path of one-forms in the first frame. -/
def form (P : ℝ → Y → ℍ[ℝ]) (t : ℝ) (y : Y) : ℍ[ℝ] :=
  rotQ (T.matrix y) (P t (T.map y)) + imQ (T.base y)

/-- A path of variations of pairs in the first frame. -/
def pair (V : ℝ → Y → SpinorPair) (t : ℝ) (y : Y) : SpinorPair :=
  .toLp 2 (rotQ (T.matrix y) (V t (T.map y)).fst, T.turn y (V t (T.map y)).snd)

/-- The isometry of the product with the line. -/
def point (p : ℝ × Y) : ℝ × Y := (p.1, T.map p.2)

/-- The curve `X` in the first frame. -/
def curve (X : WideCurve Y g) : WideCurve Y g where
  v t y := T.matrix y *ᵥ X.v t (T.map y)
  Ω := T.point ⁻¹' X.Ω
  σ := T.spinor X.σ
  P := T.form X.P
  B := T.spinor X.B
  d := X.d
  foot p := ((X.foot (T.point p)).1, T.map.symm (X.foot (T.point p)).2)
  R t y := turnSpinor (T.matrix (T.map.symm (X.foot (t, T.map y)).2)) 1 ∘L X.R t (T.map y) ∘L
    turnSpinor (T.matrix y)ᵀ 1
  μ t y := X.μ t (T.map y)
  w t y := X.w t (T.map y)
  Z := X.Z
  π p := X.π (T.point p)
  L p := T.turn p.2 ∘L X.L (T.point p)
  L' p := T.turn p.2 ∘L X.L' (T.point p)
  S := X.S
  m := X.m
  c := X.c
  A := X.A
  C := X.C

variable [IsManifold (𝓡 3) ∞ Y]

/-- **The isometry** `T` leads from the frame `e'` with the field `u'` to the frame `e` with the
field `u`, and carries one Dirac operator to the other one. -/
structure Carries (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (u' : (y : Y) → TangentSpace (𝓡 3) y) : Prop where
  contMDiff_matrix (i k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => T.matrix y i k
  contMDiff_unit : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ T.unit
  contMDiff_base : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ T.base
  mul_transpose (y : Y) : T.matrix y * (T.matrix y)ᵀ = 1
  det_eq_one (y : Y) : (T.matrix y).det = 1
  norm_unit (y : Y) : ‖T.unit y‖ = 1
  mfderiv_frame (y : Y) (i : Fin 3) :
    mfderiv (𝓡 3) (𝓡 3) T.map y (e' i y) = ∑ k, T.matrix y i k • e k (T.map y)
  imQ_direction (y : Y) : imQ (direction he' u' y) =
    star (T.unit y) * imQ (T.matrix y *ᵥ direction he u (T.map y)) * T.unit y
  dirac_eq {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ) (y : Y) :
    let φ' (y : Y) : ℍ[ℝ] := T.turn y (φ (T.map y))
    dirac he' u' y (T.base y) (φ' y) (fun i => frameDeriv e' i φ' y) =
      T.turn y (dirac he u (T.map y) 0 (φ (T.map y)) fun i => frameDeriv e i φ (T.map y))

/-- Over `Ω` the turn is parallel along the normal discs of the zeros of the section `σ` of the line
bundle `v σ = σ n`, up to terms of first order in `σ`. -/
def IsParallel (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    (v : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y)) (σ : ℝ → Y → ℍ[ℝ]) : Prop :=
  ∃ C, ∀ t y, (t, T.map y) ∈ Ω → ∀ p q w : ℍ[ℝ], (∀ x ∈ ({p, q, w} : Set ℍ[ℝ]),
    imQ (v t (T.map y)) * x = x * imQ (direction he u (T.map y))) →
      |⟪pathDeriv e' (fun _ => T.turn) t y (rotQ (T.matrix y) (normalVector e σ t (T.map y) w)) p,
        T.turn y q⟫| ≤ C * ‖σ t (T.map y)‖ * (‖w‖ * ‖p‖ * ‖q‖)

end FrameTurn

end SeibergWitten.VortexSurface

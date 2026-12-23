/-
The chain of a decorated triangle and the prism over a path of decorated triangles.
-/
import Canon.Lemmas.Ptolemy.CosetChains
import Canon.Lemmas.Ptolemy.Hexagon.Edges
import Canon.Lemmas.Ptolemy.Hexagon.SmoothCap
import Canon.Lemmas.Ptolemy.Hexagon.SweepPairing

/-!
# The chains of the faces

The six edges of the model with logarithms `l` form a cycle, the hexagon. The squares of the
edges with logarithms `s l` and a fixed smooth chain bounded by the hexagon of `l = 0` form a
chain, the face, bounded by the hexagon of `l`. Along a path of translations and logarithms the
squares and the fixed chain sweep a prism, bounded by the two faces and the squares swept by the
hexagon.

Route: the source takes the flattened triangle as given; here the logarithms are contracted to
zero, which fixes the chain.

## Main definitions

* `Ptolemy.faceHexagon`, `Ptolemy.faceModel`, `Ptolemy.facePrism`.

## Main results

* `Ptolemy.sbdry_faceModel`, `Ptolemy.sbdry_facePrism`: the boundaries.
-/

noncomputable section

open Matrix SingularSubdivision CubeTriangulation Finset
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

variable {n m : ℕ}

lemma translateChain_cubeChain (a : SpecialLinearGroup (Fin n) ℂ)
    (F : C(Fin m → ℝ, SpecialLinearGroup (Fin n) ℂ)) :
    translateChain n a m (cubeChain F) =
      cubeChain ((⟨fun b => a * b, continuous_const_mul a⟩ :
        C(SpecialLinearGroup (Fin n) ℂ, SpecialLinearGroup (Fin n) ℂ)).comp F) := by
  simp only [translateChain, cubeChain, map_sum, map_smul, push_single, ContinuousMap.comp_assoc]

/-! ### Families of edges -/

/-- The edge `e` with smooth logarithms and parameter. -/
def edgeFamily (L : (Fin m → ℝ) → FaceIndex n → ℂ) (hL : ContDiff ℝ ∞ L) (T : (Fin m → ℝ) → ℝ)
    (hT : ContDiff ℝ ∞ T) (e : Edge) : Family n m :=
  Family.ofFun (fun x => edgeMat (L x) e (T x)) (contDiff_edgeMat hL hT e) fun _ => det_edgeMat _ _ _

@[simp] lemma val_edgeFamily (L : (Fin m → ℝ) → FaceIndex n → ℂ) (hL : ContDiff ℝ ∞ L)
    (T : (Fin m → ℝ) → ℝ) (hT : ContDiff ℝ ∞ T) (e : Edge) :
    (edgeFamily L hL T hT e).val = fun x => edgeMat (L x) e (T x) :=
  rfl

@[simp] lemma coe_edgeFamily (L : (Fin m → ℝ) → FaceIndex n → ℂ) (hL : ContDiff ℝ ∞ L)
    (T : (Fin m → ℝ) → ℝ) (hT : ContDiff ℝ ∞ T) (e : Edge) (x : Fin m → ℝ) :
    ((edgeFamily L hL T hT e).toMap x : Matrix (Fin n) (Fin n) ℂ) = edgeMat (L x) e (T x) :=
  rfl

/-- The frame of a corner with smooth logarithms. -/
def frameFamily (L : (Fin m → ℝ) → FaceIndex n → ℂ) (hL : ContDiff ℝ ∞ L) (p : Fin 3 × Fin 3)
    (hp : p.1 ≠ p.2) : Family n m :=
  Family.ofFun (fun x => faceFrame (L x) p.1 p.2) (contDiff_faceFrame_comp hL hp)
    fun _ => det_faceFrame _ _ _

/-- The edge with fixed logarithms, as a segment. -/
def segmentFamily (l : FaceIndex n → ℂ) (e : Edge) : Family n 1 :=
  edgeFamily (fun _ => l) contDiff_const (fun x => x 0) (contDiff_apply ℝ ℝ 0) e

/-- The hexagon of the logarithms `l`. -/
def faceHexagon (l : FaceIndex n → ℂ) : SChain (SpecialLinearGroup (Fin n) ℂ) 1 :=
  ∑ e : Edge, e.sign • cubeChain (segmentFamily l e).toMap

lemma sum_sign_smul_cubeChain_ends (L : (Fin m → ℝ) → FaceIndex n → ℂ) (hL : ContDiff ℝ ∞ L)
    (H T : Edge → C(Fin m → ℝ, SpecialLinearGroup (Fin n) ℂ))
    (hH : ∀ e x, (H e x : Matrix (Fin n) (Fin n) ℂ) = edgeMat (L x) e 1)
    (hT : ∀ e x, (T e x : Matrix (Fin n) (Fin n) ℂ) = edgeMat (L x) e 0) :
    ∑ e : Edge, e.sign • (cubeChain (H e) - cubeChain (T e)) = 0 := by
  classical
  let Φ : Fin 3 × Fin 3 → SChain (SpecialLinearGroup (Fin n) ℂ) m := fun p =>
    if hp : p.1 ≠ p.2 then cubeChain (frameFamily L hL p hp).toMap else 0
  rw [← Edge.sum_sign_smul_sub Φ]
  refine sum_congr rfl fun e _ => ?_
  congr 2 <;>
    simp only [Φ, dif_pos e.head_ne, dif_pos e.tail_ne] <;>
    congr 1 <;> refine ContinuousMap.ext fun x => Subtype.ext ?_
  · rw [hH, edgeMat_one]; rfl
  · rw [hT, edgeMat_zero]; rfl

/-- The hexagon is a cycle. -/
theorem sbdry_faceHexagon (l : FaceIndex n → ℂ) : sbdry _ 0 (faceHexagon l) = 0 := by
  simp only [faceHexagon, map_sum, map_smul, sbdry_cubeChain, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Fin.val_zero, pow_zero, one_smul]
  exact sum_sign_smul_cubeChain_ends (m := 0) (fun _ => l) contDiff_const
    (fun e => (segmentFamily l e).toMap.comp (side 0 1))
    (fun e => (segmentFamily l e).toMap.comp (side 0 0))
    (fun e x => by simp [segmentFamily, side]) fun e x => by simp [segmentFamily, side]

lemma cubeChain_eq_single_simplex (F : Family n 1) :
    cubeChain F.toMap = Finsupp.single F.simplex 1 := by
  rw [cubeChain_one]
  refine congrArg (Finsupp.single · 1) (ContinuousMap.ext fun t => congrArg F.toMap ?_)
  rw [simplexMap_eq_linearPart]
  funext i
  fin_cases i
  simp [linearPart_apply, Family.coordMap, Equiv.Perm.one_def]

theorem exists_cap : ∃ (N : ℕ) (τ : Fin N → Family n 2) (c : Fin N → ℤ),
    sbdry _ 1 (∑ j, c j • triangleChain (τ j).toMap) =
      faceHexagon (0 : FaceIndex n → ℂ) := by
  obtain ⟨N, τ, c, h⟩ := Family.exists_sbdry_simplices_eq
    (fun e : Edge => segmentFamily (0 : FaceIndex n → ℂ) e) Edge.sign (by
      simp only [← cubeChain_eq_single_simplex]
      exact sbdry_faceHexagon 0)
  let φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x => ![x 0 - x 1, x 1]
  have hφ : ContDiff ℝ ∞ φ := contDiff_pi.2 fun i => by
    fin_cases i
    · exact (contDiff_apply ℝ ℝ 0).sub (contDiff_apply ℝ ℝ 1)
    · exact contDiff_apply ℝ ℝ 1
  refine ⟨N, fun j => (τ j).comp ⟨φ, hφ.continuous⟩ hφ, c, ?_⟩
  have e : ∀ j, triangleChain ((τ j).comp ⟨φ, hφ.continuous⟩ hφ).toMap =
      Finsupp.single (τ j).simplex 1 := fun j => by
    refine congrArg (Finsupp.single · 1) (ContinuousMap.ext fun t => congrArg (τ j).toMap ?_)
    show φ (simplexMap 1 t) = Family.coordMap 2 t
    rw [simplexMap_eq_linearPart]
    funext i
    fin_cases i <;>
      simp [φ, linearPart_apply, Family.coordMap, Equiv.Perm.one_def, Fin.sum_univ_two]
  simp only [e, h, faceHexagon, cubeChain_eq_single_simplex]

/-- The number of triangles of the cap. -/
def capSize (n : ℕ) : ℕ := (exists_cap (n := n)).choose

/-- The triangles of the cap. -/
def capTriangle (n : ℕ) : Fin (capSize n) → Family n 2 := (exists_cap (n := n)).choose_spec.choose

/-- Their coefficients. -/
def capCoeff (n : ℕ) : Fin (capSize n) → ℤ :=
  (exists_cap (n := n)).choose_spec.choose_spec.choose

/-- The cap, a fixed chain bounded by the hexagon of `l = 0`. -/
def capChain (n : ℕ) : SChain (SpecialLinearGroup (Fin n) ℂ) 2 :=
  ∑ j, capCoeff n j • triangleChain (capTriangle n j).toMap

theorem sbdry_capChain : sbdry _ 1 (capChain n) = faceHexagon (0 : FaceIndex n → ℂ) :=
  (exists_cap (n := n)).choose_spec.choose_spec.choose_spec

/-! ### The face -/

lemma contDiff_smul_coord (i : Fin (m + 1)) (l : FaceIndex n → ℂ) :
    ContDiff ℝ ∞ fun x : Fin (m + 1) → ℝ => x i • l :=
  (contDiff_apply ℝ ℝ i).smul contDiff_const

/-- The square of an edge with logarithms `s l`. -/
def squareFamily (l : FaceIndex n → ℂ) (e : Edge) : Family n 2 :=
  edgeFamily (fun x => x 0 • l) (contDiff_smul_coord 0 l) (fun x => x 1) (contDiff_apply ℝ ℝ 1) e

/-- The chain of a face with logarithms `l`. -/
def faceModel (l : FaceIndex n → ℂ) : SChain (SpecialLinearGroup (Fin n) ℂ) 2 :=
  ∑ e : Edge, e.sign • cubeChain (squareFamily l e).toMap + capChain n

/-- **The boundary of the face.** -/
theorem sbdry_faceModel (l : FaceIndex n → ℂ) :
    sbdry _ 1 (faceModel l) = faceHexagon l := by
  have e₁ : ∀ e, (squareFamily l e).toMap.comp (side 0 1) = (segmentFamily l e).toMap := fun e =>
    ContinuousMap.ext fun x => Subtype.ext (by simp [squareFamily, segmentFamily, side])
  have e₀ : ∀ e, (squareFamily l e).toMap.comp (side 0 0) =
      (segmentFamily (0 : FaceIndex n → ℂ) e).toMap := fun e =>
    ContinuousMap.ext fun x => Subtype.ext (by simp [squareFamily, segmentFamily, side])
  have hz : ∑ e : Edge, e.sign • (cubeChain ((squareFamily l e).toMap.comp (side 1 1)) -
      cubeChain ((squareFamily l e).toMap.comp (side 1 0))) = 0 :=
    sum_sign_smul_cubeChain_ends (m := 1) (fun x => x 0 • l) (contDiff_smul_coord 0 l) _ _
      (fun e x => by simp [squareFamily, side, Fin.insertNth, Fin.succAboveCases])
      fun e x => by simp [squareFamily, side, Fin.insertNth, Fin.succAboveCases]
  simp only [faceModel, map_add, map_sum, map_smul, sbdry_cubeChain, Fin.sum_univ_succ,
    Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one, Fin.val_zero, Fin.val_one, pow_zero,
    pow_one, one_smul, neg_smul, e₁, e₀, sbdry_capChain]
  simp only [smul_add, smul_sub, smul_neg, sum_add_distrib, sum_sub_distrib,
    sum_neg_distrib] at hz ⊢
  rw [show ∀ a b c d : SChain (SpecialLinearGroup (Fin n) ℂ) 1,
    a - b + -(c - d) + faceHexagon 0 = a - (b - faceHexagon 0) - (c - d) from
      fun a b c d => by abel, hz, faceHexagon, faceHexagon, sub_self, sub_zero, sub_zero]

/-! ### The prism -/

/-- The first coordinate, as a point of the line. -/
def firstCoord (m : ℕ) : C(Fin (m + 1) → ℝ, Fin 1 → ℝ) :=
  ⟨fun x => ![x 0], by fun_prop⟩

lemma contDiff_firstCoord : ContDiff ℝ ∞ (firstCoord m) :=
  contDiff_pi.2 fun i => by
    fin_cases i
    exact contDiff_apply ℝ ℝ 0

/-- The last two coordinates of three. -/
def lastCoords : C(Fin 3 → ℝ, Fin 2 → ℝ) :=
  ⟨fun x => ![x 1, x 2], by fun_prop⟩

lemma contDiff_lastCoords : ContDiff ℝ ∞ lastCoords :=
  contDiff_pi.2 fun i => by
    fin_cases i
    exacts [contDiff_apply ℝ ℝ 1, contDiff_apply ℝ ℝ 2]

variable (g : Family n 1) (L : ℝ → FaceIndex n → ℂ) (hL : ContDiff ℝ ∞ L)

lemma contDiff_prismLog (hL : ContDiff ℝ ∞ L) :
    ContDiff ℝ ∞ fun x : Fin 3 → ℝ => x 1 • L (x 0) :=
  (contDiff_apply ℝ ℝ 1).smul (hL.comp (contDiff_apply ℝ ℝ 0))

/-- The cube swept by the square of an edge. -/
def prismCube (e : Edge) : Family n 3 :=
  (g.comp (firstCoord 2) contDiff_firstCoord).mul
    (edgeFamily (fun x => x 1 • L (x 0)) (contDiff_prismLog L hL) (fun x => x 2)
      (contDiff_apply ℝ ℝ 2) e)

/-- The prism swept by a triangle of the cap. -/
def prismCap (j : Fin (capSize n)) : Family n 3 :=
  (g.comp (firstCoord 2) contDiff_firstCoord).mul
    ((capTriangle n j).comp lastCoords contDiff_lastCoords)

/-- The square swept by an edge. -/
def sideSquare (e : Edge) : Family n 2 :=
  (g.comp (firstCoord 1) contDiff_firstCoord).mul
    (edgeFamily (fun x => L (x 0)) (hL.comp (contDiff_apply ℝ ℝ 0)) (fun x => x 1)
      (contDiff_apply ℝ ℝ 1) e)

/-- The prism over a path of faces. -/
def facePrism : SChain (SpecialLinearGroup (Fin n) ℂ) 3 :=
  ∑ e : Edge, e.sign • cubeChain (prismCube g L hL e).toMap +
    ∑ j, capCoeff n j • halfCubeChain (prismCap g j).toMap

lemma coe_prismCube (e : Edge) (x : Fin 3 → ℝ) :
    ((prismCube g L hL e).toMap x : Matrix (Fin n) (Fin n) ℂ) =
      g.val ![x 0] * edgeMat (x 1 • L (x 0)) e (x 2) :=
  rfl

lemma sum_sign_smul_prismCube_ends :
    ∑ e : Edge, e.sign • (cubeChain ((prismCube g L hL e).toMap.comp (side 2 1)) -
      cubeChain ((prismCube g L hL e).toMap.comp (side 2 0))) = 0 := by
  classical
  have hL₂ : ContDiff ℝ ∞ fun x : Fin 2 → ℝ => x 1 • L (x 0) :=
    (contDiff_apply ℝ ℝ 1).smul (hL.comp (contDiff_apply ℝ ℝ 0))
  let Φ : Fin 3 × Fin 3 → SChain (SpecialLinearGroup (Fin n) ℂ) 2 := fun p =>
    if hp : p.1 ≠ p.2 then cubeChain ((g.comp (firstCoord 1) contDiff_firstCoord).mul
      (frameFamily (fun x => x 1 • L (x 0)) hL₂ p hp)).toMap else 0
  rw [← Edge.sum_sign_smul_sub Φ]
  refine sum_congr rfl fun e _ => ?_
  congr 2 <;>
    simp only [Φ, dif_pos e.head_ne, dif_pos e.tail_ne] <;>
    congr 1 <;> refine ContinuousMap.ext fun x => Subtype.ext ?_ <;>
    rw [ContinuousMap.comp_apply, coe_prismCube] <;>
    simp [side_apply_three, edgeMat_one, edgeMat_zero] <;> rfl

/-- **The boundary of the prism over a path of faces.** -/
theorem sbdry_facePrism :
    sbdry _ 2 (facePrism g L hL) =
      translateChain n (g.toMap ![1]) 2 (faceModel (L 1)) -
        translateChain n (g.toMap ![0]) 2 (faceModel (L 0)) -
          ∑ e : Edge, e.sign • cubeChain (sideSquare g L hL e).toMap := by
  have hend : ∀ (c : ℝ) e, cubeChain ((prismCube g L hL e).toMap.comp (side 0 c)) =
      translateChain n (g.toMap ![c]) 2 (cubeChain (squareFamily (L c) e).toMap) := fun c e => by
    rw [translateChain_cubeChain]
    refine congrArg cubeChain (ContinuousMap.ext fun x => Subtype.ext ?_)
    rw [ContinuousMap.comp_apply, coe_prismCube]
    simp [side_apply_three]
    rfl
  have hone : ∀ e, cubeChain ((prismCube g L hL e).toMap.comp (side 1 1)) =
      cubeChain (sideSquare g L hL e).toMap := fun e => by
    refine congrArg cubeChain (ContinuousMap.ext fun x => Subtype.ext ?_)
    rw [ContinuousMap.comp_apply, coe_prismCube]
    simp [side_apply_three]
    rfl
  have hzero : ∀ e, cubeChain ((prismCube g L hL e).toMap.comp (side 1 0)) =
      sweep g.toMap (cubeChain (segmentFamily (0 : FaceIndex n → ℂ) e).toMap) := fun e => by
    rw [sweep_cubeChain]
    refine congrArg cubeChain (ContinuousMap.ext fun x => Subtype.ext ?_)
    rw [ContinuousMap.comp_apply, coe_prismCube]
    simp [side_apply_three]
    rfl
  have hcap : ∀ j, sbdry _ 2 (halfCubeChain (prismCap g j).toMap) =
      translateChain n (g.toMap ![1]) 2 (triangleChain (capTriangle n j).toMap) -
        translateChain n (g.toMap ![0]) 2 (triangleChain (capTriangle n j).toMap) -
          sweep g.toMap (sbdry _ 1 (triangleChain (capTriangle n j).toMap)) := fun j =>
    sbdry_halfCubeChain_mul g.toMap (capTriangle n j).toMap
  have hcapsum : ∑ j, capCoeff n j • sweep g.toMap (sbdry _ 1 (triangleChain
      (capTriangle n j).toMap)) = ∑ e : Edge, e.sign •
        sweep g.toMap (cubeChain (segmentFamily (0 : FaceIndex n → ℂ) e).toMap) := by
    simp only [← map_smul, ← map_sum]
    exact congrArg _ sbdry_capChain
  have hz := sum_sign_smul_prismCube_ends g L hL
  have hcube : ∀ F : C(Fin 3 → ℝ, SpecialLinearGroup (Fin n) ℂ), sbdry _ 2 (cubeChain F) =
      cubeChain (F.comp (side 0 1)) - cubeChain (F.comp (side 0 0)) -
        (cubeChain (F.comp (side 1 1)) - cubeChain (F.comp (side 1 0))) +
          (cubeChain (F.comp (side 2 1)) - cubeChain (F.comp (side 2 0))) := fun F => by
    refine (sbdry_cubeChain F).trans ((Fin.sum_univ_three _).trans ?_)
    simp [sub_eq_add_neg, add_comm (-cubeChain (F.comp (side 1 1)))]
  simp only [facePrism, faceModel, capChain, map_add, map_sum, map_smul, hcube, hend, hone, hzero,
    hcap]
  simp only [smul_add, smul_sub, sum_add_distrib, sum_sub_distrib, hcapsum] at hz ⊢
  rw [hz]
  abel

end Ptolemy

end

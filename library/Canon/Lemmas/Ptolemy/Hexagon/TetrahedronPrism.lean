/-
The prism over a path of decorated tetrahedra.
-/
import Canon.Lemmas.Ptolemy.Hexagon.Quadruple

/-!
# The prism over a path of decorated tetrahedra

Along a smooth path of representatives of four cosets in general position, with smooth logarithms
of their coordinates, each face sweeps a prism and the triangle in each coset sweeps a half cube.
The long edges sweep squares that cancel between the faces and the short ones squares that cancel
against the sides of the half cubes, so the sum is bounded by the spheres at the two ends.

## Main definitions

* `Ptolemy.cornerFamily`, `Ptolemy.translationFamily`, `Ptolemy.vertexPrism`.
* `Ptolemy.tetrahedronPrism`: the prism.

## Main results

* `Ptolemy.sbdry_tetrahedronPrism`: it is bounded by the spheres at the two ends.
-/

noncomputable section

open Matrix SingularSubdivision CubeTriangulation Finset
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

variable {n : ℕ} {A : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ} {L : ℝ → Index n → ℂ}
  (hA : ∀ i r c, ContDiff ℝ ∞ fun u => (A u i : Matrix (Fin n) (Fin n) ℂ) r c)
  (hlog : ∀ u,
    IsCosetLog (fun i => (A u i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) (L u))

include hA hlog in
/-- Along the path the frames depend smoothly on the parameter. -/
lemma contDiff_coe_cornerFrame {i j : Fin 4} (hij : i ≠ j) :
    ContDiff ℝ ∞ fun u => (cornerFrame (A u) i j : Matrix (Fin n) (Fin n) ℂ) :=
  Family.contDiff_of_entries
    (contDiff_pairFrame (hA i) (hA j) fun u _ _ => pairDet_ne_zero_of_isCosetLog (hlog u) hij)

/-- The frame at `i` towards `j` along the path. -/
def cornerFamily (i j : Fin 4) (hij : i ≠ j) : Family n 1 :=
  Family.ofFun (fun x => cornerFrame (A (x 0)) i j)
    ((contDiff_coe_cornerFrame hA hlog hij).comp (contDiff_apply ℝ ℝ 0))
    fun _ => Matrix.SpecialLinearGroup.det_coe _

/-- The translation of the face opposite `a` along the path. -/
def translationFamily (a : Fin 4) : Family n 1 :=
  cornerFamily hA hlog (a.succAbove 0) (a.succAbove 1)
    (Fin.succAbove_right_injective.ne (by decide))

@[simp] lemma translationFamily_apply (a : Fin 4) (x : Fin 1 → ℝ) :
    (translationFamily hA hlog a).toMap x = faceTranslation (A (x 0)) a :=
  rfl

/-- The triangles in the coset of the vertex `v` along the path. -/
def vertexPrism (v : Fin 4) : Family n 3 :=
  Family.ofFun
    (fun x => triangleMat (cornerFrame (A (x 0)) v (v.succAbove 0) : Matrix (Fin n) (Fin n) ℂ)
      (cornerFrame (A (x 0)) v (v.succAbove 1)) (cornerFrame (A (x 0)) v (v.succAbove 2))
      ![x 1, x 2])
    (contDiff_triangleMat
      ((contDiff_coe_cornerFrame hA hlog (Fin.ne_succAbove v 0)).comp (contDiff_apply ℝ ℝ 0))
      ((contDiff_coe_cornerFrame hA hlog (Fin.ne_succAbove v 1)).comp (contDiff_apply ℝ ℝ 0))
      ((contDiff_coe_cornerFrame hA hlog (Fin.ne_succAbove v 2)).comp (contDiff_apply ℝ ℝ 0))
      contDiff_lastCoords)
    fun _ => det_triangleMat_cornerFrame _ _ _ _ _ _

@[simp] lemma coe_vertexPrism (v : Fin 4) (x : Fin 3 → ℝ) :
    ((vertexPrism hA hlog v).toMap x : Matrix (Fin n) (Fin n) ℂ) =
      triangleMat (cornerFrame (A (x 0)) v (v.succAbove 0) : Matrix (Fin n) (Fin n) ℂ)
        (cornerFrame (A (x 0)) v (v.succAbove 1)) (cornerFrame (A (x 0)) v (v.succAbove 2))
        ![x 1, x 2] :=
  rfl

variable (hLc : ∀ p, ContDiff ℝ ∞ fun u => L u p)

/-- The prisms over the faces and the half cubes over the triangles in the four cosets. -/
def tetrahedronPrism : SChain (SpecialLinearGroup (Fin n) ℂ) 3 :=
  ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) •
      facePrism (translationFamily hA hlog a) (fun u => faceLogs (L u) a)
        (contDiff_faceLogs hLc a) -
    ∑ v : Fin 4, (-1 : ℤ) ^ (v : ℕ) • halfCubeChain (vertexPrism hA hlog v).toMap

/-- **The boundary of the prism over a path of tetrahedra.** -/
theorem sbdry_tetrahedronPrism :
    sbdry _ 2 (tetrahedronPrism hA hlog hLc) = sphere (A 1) (L 1) - sphere (A 0) (L 0) := by
  -- the chain of a square, as a function of its matrices
  have hinj : Function.Injective
      fun (G : C(Fin 2 → ℝ, SpecialLinearGroup (Fin n) ℂ)) x =>
        (G x : Matrix (Fin n) (Fin n) ℂ) :=
    fun G G' h => ContinuousMap.ext fun x => Subtype.ext (congrFun h x)
  obtain ⟨Ψ, hΨ⟩ :
      ∃ Ψ : ((Fin 2 → ℝ) → Matrix (Fin n) (Fin n) ℂ) → SChain (SpecialLinearGroup (Fin n) ℂ) 2,
        ∀ G : C(Fin 2 → ℝ, SpecialLinearGroup (Fin n) ℂ),
          cubeChain G = Ψ fun x => (G x : Matrix (Fin n) (Fin n) ℂ) :=
    ⟨Function.extend _ cubeChain 0, fun G => (hinj.extend_apply cubeChain 0 G).symm⟩
  let long : Fin 4 → Fin 4 → SChain (SpecialLinearGroup (Fin n) ℂ) 2 := fun i j =>
    Ψ fun x => globalLong (A (x 0)) (L (x 0)) i j (x 1)
  let short : Fin 4 → Fin 4 → Fin 4 → SChain (SpecialLinearGroup (Fin n) ℂ) 2 := fun v p q =>
    Ψ fun x => globalShort (A (x 0)) v p q (x 1)
  have hface : ∀ a e, cubeChain (sideSquare (translationFamily hA hlog a)
      (fun u => faceLogs (L u) a) (contDiff_faceLogs hLc a) e).toMap =
        e.inFace long short a := fun a e => by
    refine (hΨ _).trans ?_
    obtain ⟨k, _ | _⟩ := e <;>
      exact congrArg Ψ (funext fun x => faceTranslation_mul_edgeMat (hlog _) a _ (x 1))
  have hend : ∀ v c, ((vertexPrism hA hlog v).toMap.comp (side 0 c)) = vertexTriangle (A c) v :=
    fun v c => ContinuousMap.ext fun y => Subtype.ext (by
      rw [ContinuousMap.comp_apply, coe_vertexPrism, (side_apply_three c y).1]
      show triangleMat _ _ _ ![y 0, y 1] = _
      rw [show (![y 0, y 1] : Fin 2 → ℝ) = y by funext i; fin_cases i <;> rfl]
      rfl)
  have hone : ∀ v, cubeChain ((vertexPrism hA hlog v).toMap.comp (side 1 1)) =
      short v (v.succAbove 1) (v.succAbove 2) := fun v =>
    (hΨ _).trans <| congrArg Ψ <| funext fun y => by
      rw [ContinuousMap.comp_apply, coe_vertexPrism, (side_apply_three 1 y).2.1]
      exact triangleMat_one_left _ _ _ _
  have hdiag : ∀ v, cubeChain ((vertexPrism hA hlog v).toMap.comp prismDiagonal) =
      short v (v.succAbove 0) (v.succAbove 2) := fun v =>
    (hΨ _).trans <| congrArg Ψ <| funext fun y => by
      rw [ContinuousMap.comp_apply, coe_vertexPrism]
      exact triangleMat_diag _ _ _ _
  have hzero : ∀ v, cubeChain ((vertexPrism hA hlog v).toMap.comp (side 2 0)) =
      short v (v.succAbove 0) (v.succAbove 1) := fun v =>
    (hΨ _).trans <| congrArg Ψ <| funext fun y => by
      rw [ContinuousMap.comp_apply, coe_vertexPrism, (side_apply_three 0 y).2.2]
      exact triangleMat_zero_right _ _ _ _
  simp only [tetrahedronPrism, sphere, map_sub, map_sum, map_smul, sbdry_facePrism,
    sbdry_halfCubeChain, translationFamily_apply, hface, hend, hone, hdiag, hzero,
    Matrix.cons_val_fin_one, smul_sub, smul_add, sum_sub_distrib, sum_add_distrib,
    Edge.sum_faces]
  abel

end Ptolemy

end

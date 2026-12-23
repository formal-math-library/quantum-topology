/-
The pairings along the edges of a moving tetrahedron.
-/
import Canon.Lemmas.Ptolemy.Hexagon.CubeValue
import Canon.Lemmas.Ptolemy.Hexagon.FaceSum
import Canon.Lemmas.Ptolemy.Hexagon.Quadruple

/-!
# The pieces of the variation

For a moving decorated tetrahedron: the forms of its four faces sum to the pairings of the
flattenings, the pairings along the edges of the faces reduce to those of the short edges at the
vertices, and the cocycle on a smooth cube is its cubic integral up to the boundary term.

## Main results

* `Ptolemy.sum_faceForms`, `Ptolemy.sum_edgePairing`.
* `Ptolemy.chainBoundaryTerm_sphere`, `Ptolemy.chainCocycle_cubeChain_eq`.
-/

noncomputable section

open Matrix SingularSubdivision CubeTriangulation Finset
open scoped ContDiff Matrix.Norms.L2Operator Real

namespace Ptolemy

variable {n : ℕ}

lemma hasDerivAt_indexLog {L : ℝ → Index n → ℂ} {L' : Index n → ℂ} {u : ℝ}
    (h : ∀ p, HasDerivAt (fun v => L v p) (L' p) u) (t : Fin 4 → ℕ) :
    HasDerivAt (fun v => indexLog (L v) t) (indexLog L' t) u := by
  simp only [indexLog]
  split_ifs
  · exact h _
  · exact hasDerivAt_const u 0

/-- **The forms of the four faces**: the face forms give the pairings of the flattenings and the
side forms cancel. -/
theorem sum_faceForms (ℓ ℓ' : Index n → ℂ) (s : ℂ) :
    ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) •
      (-2 * Jet.faceForm (fun p q r => ![s * indexLog ℓ' (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r]),
          indexLog ℓ (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r])]) n +
        Jet.sideForm (fun p q r => ![s * indexLog ℓ' (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r]),
          indexLog ℓ (Fin.insertNth (α := fun _ => ℕ) a 0 ![p, q, r])]) n) =
      2 * s * ∑ α : SubsimplexIndex n,
        (flatFst ℓ α * flatSnd ℓ' α - flatSnd ℓ α * flatFst ℓ' α) := by
  let l : (Fin 4 → ℕ) → Fin 2 → ℂ := fun t => ![s * indexLog ℓ' t, indexLog ℓ t]
  simp only [smul_add, sum_add_distrib, ← mul_smul_comm, ← mul_sum]
  change -2 * (∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • Jet.faceForm (Jet.faceRestrict l a) n) +
    (∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • Jet.sideForm (Jet.faceRestrict l a) n) = _
  rw [Jet.sum_faceForm_restrict, Jet.sum_sideForm_restrict, add_zero, mul_sum, mul_sum]
  refine sum_congr rfl fun α _ => ?_
  have hp : ∀ (x : Index n → ℂ) (p : Index n), indexLog x p.1 = x p := fun x p => dif_pos p.2
  simp only [Jet.wedge, flatFst, flatSnd, l, Pi.add_apply, Pi.sub_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, hp]
  ring

/-! ### The pairings along the edges -/

variable (A : ℝ → Fin 4 → SpecialLinearGroup (Fin n) ℂ) (L : ℝ → Index n → ℂ)

/-- The pairing of a moving face with an edge of it. -/
def edgePairing (a : Fin 4) (e : Edge) : ℂ :=
  ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Gauge.traceCLM n
    (deriv (fun r => edgeFactor (faceLogs (L u) a) e r) t *
        (edgeFactor (faceLogs (L u) a) e t)⁻¹ *
      (((faceTranslation (A u) a : Matrix (Fin n) (Fin n) ℂ) *
            edgeBase (faceLogs (L u) a) e)⁻¹ *
        deriv (fun r => (faceTranslation (A r) a : Matrix (Fin n) (Fin n) ℂ) *
          edgeBase (faceLogs (L r) a) e) u))

/-- The pairing of a moving long edge. -/
def longPairing (i j : Fin 4) : ℂ :=
  ∫ u in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, Gauge.traceCLM n
    (deriv (fun r => longSeg n (globalSideLog (L u) i j) r) t *
        (longSeg n (globalSideLog (L u) i j) t)⁻¹ *
      ((cornerFrame (A u) i j : Matrix (Fin n) (Fin n) ℂ)⁻¹ *
        deriv (fun r => (cornerFrame (A r) i j : Matrix (Fin n) (Fin n) ℂ)) u))

/-- The pairing of a moving short edge. -/
def shortPairing (v p q : Fin 4) : ℂ :=
  straightPairing (fun u => (cornerFrame (A u) v p : Matrix (Fin n) (Fin n) ℂ))
    fun u => (cornerFrame (A u) v q : Matrix (Fin n) (Fin n) ℂ)

variable {A L}

lemma faceTranslation_mul_edgeBase
    (hℓ : IsCosetLog (fun i => (A 0 i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) (L 0))
    (a : Fin 4) (p q : Fin 3) (hpq : p ≠ q) :
    (faceTranslation (A 0) a : Matrix (Fin n) (Fin n) ℂ) * faceFrame (faceLogs (L 0) a) p q =
      cornerFrame (A 0) (a.succAbove p) (a.succAbove q) :=
  (pairFrame_eq_mul_faceFrame (hasLogMinors_face hℓ a) hpq).symm

variable (hlog : ∀ u, IsCosetLog
  (fun i => (A u i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) (L u))
include hlog

/-- An edge of a face pairs as the edge of the tetrahedron. -/
theorem edgePairing_eq (a : Fin 4) (e : Edge) :
    edgePairing A L a e = e.inFace (longPairing A L) (shortPairing A) a := by
  have key : ∀ p q : Fin 3, p ≠ q → ∀ r,
      (faceTranslation (A r) a : Matrix (Fin n) (Fin n) ℂ) * faceFrame (faceLogs (L r) a) p q =
        cornerFrame (A r) (a.succAbove p) (a.succAbove q) := fun p q hpq r =>
    faceTranslation_mul_edgeBase (A := fun _ => A r) (L := fun _ => L r) (hlog r) a p q hpq
  obtain ⟨k, _ | _⟩ := e
  · have hB : ∀ r, (faceTranslation (A r) a : Matrix (Fin n) (Fin n) ℂ) *
        edgeBase (faceLogs (L r) a) (k, false) =
        cornerFrame (A r) (a.succAbove k) (a.succAbove (k.succAbove (0 : Fin 2))) :=
      key _ _ (Fin.ne_succAbove k (0 : Fin 2))
    have hF : ∀ u r, edgeFactor (faceLogs (L u) a) (k, false) r =
        (cornerFrame (A u) (a.succAbove k) (a.succAbove (k.succAbove (0 : Fin 2))) :
          Matrix (Fin n) (Fin n) ℂ)⁻¹ * globalShort (A u) (a.succAbove k)
            (a.succAbove (k.succAbove (0 : Fin 2))) (a.succAbove (k.succAbove (1 : Fin 2))) r := by
      intro u r
      have h : (faceTranslation (A u) a : Matrix (Fin n) (Fin n) ℂ) *
          (edgeBase (faceLogs (L u) a) (k, false) * edgeFactor (faceLogs (L u) a) (k, false) r) =
            globalShort (A u) (a.succAbove k) (a.succAbove (k.succAbove (0 : Fin 2)))
              (a.succAbove (k.succAbove (1 : Fin 2))) r :=
        faceTranslation_mul_edgeMat (hlog u) a (k, false) r
      rw [← Matrix.mul_assoc, hB] at h
      rw [← h, nonsing_inv_mul_cancel_left _ _ (by
        rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one)]
    simp only [edgePairing, hB, hF]
    rfl
  · have hB : ∀ r, (faceTranslation (A r) a : Matrix (Fin n) (Fin n) ℂ) *
        edgeBase (faceLogs (L r) a) (k, true) =
        cornerFrame (A r) (a.succAbove (k.succAbove (0 : Fin 2)))
          (a.succAbove (k.succAbove (1 : Fin 2))) :=
      key _ _ (Fin.succAbove_right_injective.ne (show (0 : Fin 2) ≠ 1 by decide))
    have hF : ∀ u, edgeFactor (faceLogs (L u) a) (k, true) =
        longSeg n (globalSideLog (L u) (a.succAbove (k.succAbove (0 : Fin 2)))
          (a.succAbove (k.succAbove (1 : Fin 2)))) := fun u => funext fun r => by
      show longSeg n (sideLog _ _ _) r = _
      rw [sideLog_faceLogs]
    simp only [edgePairing, hB, hF]
    rfl

/-- **The pairings of the edges of the four faces** are those of the short edges at the
vertices. -/
theorem sum_edgePairing :
    ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • ∑ e : Edge, e.sign • edgePairing A L a e =
      ∑ v : Fin 4, (-1 : ℤ) ^ (v : ℕ) •
        (shortPairing A v (v.succAbove 1) (v.succAbove 2) -
          shortPairing A v (v.succAbove 0) (v.succAbove 2) +
            shortPairing A v (v.succAbove 0) (v.succAbove 1)) := by
  simp only [edgePairing_eq hlog, Edge.sum_faces]

omit hlog in
/-- The boundary term is left invariant. -/
theorem chainBoundaryTerm_translateChain (g : SpecialLinearGroup (Fin n) ℂ)
    (z : SChain (SpecialLinearGroup (Fin n) ℂ) 2) :
    chainBoundaryTerm n (translateChain n g 2 z) = chainBoundaryTerm n z :=
  (Gauge.exists_chainCocycleBoundary n).choose_spec.1 g z

omit hlog in
/-- On the sphere the boundary term is that of the four faces. -/
theorem chainBoundaryTerm_sphere (B : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (ℓ : Index n → ℂ) :
    chainBoundaryTerm n (sphere B ℓ) =
      ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • chainBoundaryTerm n (faceModel (faceLogs ℓ a)) := by
  have h : ∀ v, chainBoundaryTerm n (triangleChain (vertexTriangle B v)) = 0 := fun v => by
    refine (Gauge.exists_chainCocycleBoundary n).choose_spec.2.1 _
      (cornerFrame B v (v.succAbove 0)) fun t => QuotientGroup.eq.1 (coset_eq_of_sameCoset ?_)
    exact sameCoset_triangleMat (by rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one)
      (sameCoset_cornerFrame _ _ _ _) (sameCoset_cornerFrame _ _ _ _) _
  simp only [sphere, map_sub, map_sum, map_zsmul, chainBoundaryTerm_translateChain, h, smul_zero,
    sum_const_zero, sub_zero]

omit hlog in
/-- The cocycle on the cube of a family. -/
theorem chainCocycle_cubeChain_eq (F : Family n 3) :
    Gauge.chainCocycle n (cubeChain F.toMap) =
      ((-(1 / 2) * Cubic.cubeIntegral (Cubic.density (Gauge.traceCLM n) F.val F.inv
        (Cubic.coordVec 0) (Cubic.coordVec 1) (Cubic.coordVec 2)) : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
      chainBoundaryTerm n (sbdry _ 2 (cubeChain F.toMap)) := by
  refine (Family.chainCocycle_cubeChain (Gauge.exists_chainCocycleBoundary n).choose_spec.2.2
    F).trans ?_
  simp only [Family.cubicDensity, Cubic.cubeIntegral, intervalIntegral.integral_const_mul]
  rfl

omit hlog in
/-- The cocycle on the prism of a family over the triangle. -/
theorem chainCocycle_halfCubeChain_eq (F : Family n 3) :
    Gauge.chainCocycle n (halfCubeChain F.toMap) =
      ((-(1 / 2) * ∫ u in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..s,
          Cubic.density (Gauge.traceCLM n) F.val F.inv (Cubic.coordVec 0) (Cubic.coordVec 1)
            (Cubic.coordVec 2) ![u, s, t] : ℂ) :
        ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ)) +
      chainBoundaryTerm n (sbdry _ 2 (halfCubeChain F.toMap)) := by
  refine (Family.chainCocycle_halfCubeChain (Gauge.exists_chainCocycleBoundary n).choose_spec.2.2
    F).trans ?_
  simp only [Family.cubicDensity, intervalIntegral.integral_const_mul]
  rfl

end Ptolemy

end

/-
The sphere of the four faces of a decorated tetrahedron.
-/
import Canon.Lemmas.Gauge.CheegerChernSimons.ChainCocycleBoundary
import Canon.Lemmas.Gauge.CheegerChernSimons.LowDegreeCycles
import Canon.Lemmas.Ptolemy.Hexagon.Faces
import Canon.Lemmas.Ptolemy.Hexagon.ShortEdges
import Canon.Lemmas.Ptolemy.RegulatorChange

/-!
# The sphere of a decorated tetrahedron

For representatives of four cosets in general position and logarithms of their coordinates the
four faces are the translates of their models; with a triangle in each of the four cosets they
form a two-cycle, the sphere, which bounds. The defect compares the cocycle on a filling with the
boundary terms and phases of the faces and the regulator of the flattenings.

Route: the source reads off the value of the cocycle on a flattened tetrahedron from its
boundary; here the boundary is fixed by contracting the logarithms and the defect is shown to
vanish.

## Main definitions

* `Ptolemy.faceLogs`, `Ptolemy.faceTranslation`, `Ptolemy.sphere`, `Ptolemy.filling`.
* `Ptolemy.facePhase`, `Ptolemy.chainDefect`.

## Main results

* `Ptolemy.faceTranslation_mul_edgeMat`: the edges of the faces are those of the tetrahedron.
* `Ptolemy.sbdry_filling`: the sphere bounds.
* `Ptolemy.chainDefect_congr`: the defect only depends on the cosets.
-/

noncomputable section

open Matrix SingularSubdivision CubeTriangulation Finset
open scoped ContDiff Matrix.Norms.L2Operator Real

namespace Ptolemy

variable {n : ℕ}

/-! ### The logarithms of the faces -/

/-- Logarithms of the coordinates, zero at the vertices. -/
def indexLog (ℓ : Index n → ℂ) (t : Fin 4 → ℕ) : ℂ :=
  if h : ∑ i, t i = n ∧ ∀ i, t i ≠ n then ℓ ⟨t, h⟩ else 0

lemma indexLog_single (ℓ : Index n → ℂ) (i : Fin 4) : indexLog ℓ (Pi.single i n) = 0 :=
  dif_neg fun h => h.2 i (by simp)

/-- The logarithms on the face opposite `a`. -/
def faceLogs (ℓ : Index n → ℂ) (a : Fin 4) (p : FaceIndex n) : ℂ :=
  indexLog ℓ (Fin.insertNth (α := fun _ => ℕ) a 0 p.val)

lemma faceLog_faceLogs (ℓ : Index n → ℂ) (a : Fin 4) {t : Fin 3 → ℕ} (ht : ∑ i, t i = n) :
    faceLog (faceLogs ℓ a) t = indexLog ℓ (Fin.insertNth (α := fun _ => ℕ) a 0 t) := by
  by_cases h : ∀ i, t i ≠ n
  · simp [faceLog, dif_pos (And.intro ht h), faceLogs]
  · rw [faceLog, dif_neg fun h' => h h'.2, indexLog, dif_neg]
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact fun h' => h'.2 (a.succAbove i) (by simpa using hi)

lemma contDiff_indexLog (t : Fin 4 → ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → Index n → ℂ} (hL : ∀ p, ContDiff ℝ ∞ fun x => L x p) :
    ContDiff ℝ ∞ fun x => indexLog (L x) t := by
  simp only [indexLog]
  split_ifs
  · exact hL _
  · exact contDiff_const

lemma contDiff_faceLogs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → Index n → ℂ} (hL : ∀ p, ContDiff ℝ ∞ fun x => L x p) (a : Fin 4) :
    ContDiff ℝ ∞ fun x => faceLogs (L x) a :=
  contDiff_pi.2 fun _ => contDiff_indexLog _ hL

lemma insertNth_single_add_single (a : Fin 4) (p q : Fin 3) (x y : ℕ) :
    (Fin.insertNth (α := fun _ => ℕ) a 0 (Pi.single p x + Pi.single q y) : Fin 4 → ℕ) =
      Pi.single (a.succAbove p) x + Pi.single (a.succAbove q) y := by
  funext k
  rcases Fin.eq_self_or_eq_succAbove a k with rfl | ⟨i, rfl⟩
  · simp [(Fin.succAbove_ne _ _).symm]
  · simp [Pi.single_apply]

/-- The logarithms of the ratios along the edge from `i` to `j` of the tetrahedron. -/
def globalSideLog (ℓ : Index n → ℂ) (i j : Fin 4) (k : Fin n) : ℂ :=
  indexLog ℓ (Pi.single i (n - k - 1) + Pi.single j ((k : ℕ) + 1)) -
    indexLog ℓ (Pi.single i (n - k) + Pi.single j (k : ℕ))

lemma sum_globalSideLog (ℓ : Index n → ℂ) (i j : Fin 4) : ∑ k, globalSideLog ℓ i j k = 0 := by
  let f : ℕ → ℂ := fun k => indexLog ℓ (Pi.single i (n - k) + Pi.single j k)
  have : ∑ k, globalSideLog ℓ i j k = ∑ k ∈ Finset.range n, (f (k + 1) - f k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp only [globalSideLog, f, Nat.sub_sub]
  rw [this, Finset.sum_range_sub]
  simp [f, indexLog_single]

lemma sideLog_faceLogs (ℓ : Index n → ℂ) (a : Fin 4) (p q : Fin 3) :
    sideLog (faceLogs ℓ a) p q = globalSideLog ℓ (a.succAbove p) (a.succAbove q) := by
  funext k
  have hk := k.2
  rw [sideLog, globalSideLog, faceLog_faceLogs _ _ (by simp [Finset.sum_add_distrib]; omega),
    faceLog_faceLogs _ _ (by simp [Finset.sum_add_distrib]), insertNth_single_add_single,
    insertNth_single_add_single]

/-! ### The frames -/

variable {A B : Fin 4 → SpecialLinearGroup (Fin n) ℂ} {ℓ : Index n → ℂ}

/-- The frame at `i` towards `j`. -/
def cornerFrame (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (i j : Fin 4) :
    SpecialLinearGroup (Fin n) ℂ :=
  ⟨pairFrame (A i : Matrix (Fin n) (Fin n) ℂ) (A j), by
    rw [det_pairFrame, Matrix.SpecialLinearGroup.det_coe]⟩

lemma sameCoset_cornerFrame (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (i j k : Fin 4) :
    Jet.SameCoset (cornerFrame A i j : Matrix (Fin n) (Fin n) ℂ) (cornerFrame A i k) :=
  (pairFrame_sameCoset _ _).symm.trans (pairFrame_sameCoset _ _)

/-- The translation of the face opposite `a`. -/
def faceTranslation (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (a : Fin 4) :
    SpecialLinearGroup (Fin n) ℂ :=
  cornerFrame A (a.succAbove 0) (a.succAbove 1)

/-- The three vertices of a face have the minors of its logarithms. -/
theorem hasLogMinors_face
    (hℓ : IsCosetLog (fun i => (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) ℓ)
    (a : Fin 4) :
    HasLogMinors (fun i => (A (a.succAbove i) : Matrix (Fin n) (Fin n) ℂ)) (faceLogs ℓ a) := by
  intro t ht
  set q : Fin 4 → SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n := fun i => (A i : _)
  have hsum : ∑ i, (Fin.insertNth (α := fun _ => ℕ) a 0 t : Fin 4 → ℕ) i = n := by
    simp [Fin.sum_univ_succAbove _ a, ht]
  have hout : ∀ i, Jet.SameCoset (A i : Matrix (Fin n) (Fin n) ℂ) (q i).out := fun i =>
    sameCoset_of_sub_mem_span (Matrix.SpecialLinearGroup.det_coe _) (Matrix.SpecialLinearGroup.det_coe _)
      (coset_eq_iff.1 (QuotientGroup.out_eq' (q i)).symm)
  have hdet : cosetDet q (Fin.insertNth (α := fun _ => ℕ) a 0 t) =
      Complex.exp (indexLog ℓ (Fin.insertNth (α := fun _ => ℕ) a 0 t)) := by
    by_cases h : ∀ i, (Fin.insertNth (α := fun _ => ℕ) a 0 t : Fin 4 → ℕ) i ≠ n
    · rw [indexLog, dif_pos ⟨hsum, h⟩]
      exact (hℓ ⟨_, hsum, h⟩).symm
    · push Not at h
      obtain ⟨i, hi⟩ := h
      rw [eq_single_of_sum_eq hsum hi, cosetDet_single, indexLog_single, Complex.exp_zero]
  rw [faceLog_faceLogs _ _ ht, ← hdet]
  have ht' : t 0 + t 1 + t 2 = n := by rw [← ht, Fin.sum_univ_three]
  show tripleDet (colSeq (A (a.succAbove 0) : Matrix (Fin n) (Fin n) ℂ))
    (colSeq (A (a.succAbove 1) : Matrix (Fin n) (Fin n) ℂ))
    (colSeq (A (a.succAbove 2) : Matrix (Fin n) (Fin n) ℂ)) (t 0) (t 1) (t 2) = _
  refine (blockDet_colSeq_congr (hout (a.succAbove 0)) (hout (a.succAbove 1))
    (hout (a.succAbove 2)) ht').symm.trans ?_
  refine (tripleDet_cosetCols (q := q) (Fin.strictMono_succAbove a (show (0 : Fin 3) < 1 by decide))
    (Fin.strictMono_succAbove a (show (1 : Fin 3) < 2 by decide)) ht').trans ?_
  congr 1
  funext k
  rcases Fin.eq_self_or_eq_succAbove a k with rfl | ⟨i, rfl⟩
  · simp [(Fin.succAbove_ne _ _).symm]
  · fin_cases i <;> simp

lemma exists_face_of_ne {i j : Fin 4} (hij : i ≠ j) :
    ∃ (a : Fin 4) (p q : Fin 3), p ≠ q ∧ a.succAbove p = i ∧ a.succAbove q = j := by
  revert i j
  decide

/-- Two vertices are in general position. -/
lemma pairDet_ne_zero_of_isCosetLog
    (hℓ : IsCosetLog (fun i => (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) ℓ)
    {i j : Fin 4} (hij : i ≠ j) {a b : ℕ} (hab : a + b = n) :
    pairDet (A i : Matrix (Fin n) (Fin n) ℂ) (A j) a b ≠ 0 := by
  obtain ⟨c, p, q, hpq, rfl, rfl⟩ := exists_face_of_ne hij
  exact (hasLogMinors_face hℓ c).pairDet_ne_zero hpq hab

/-- The frames only depend on the cosets. -/
lemma cornerFrame_congr
    (hℓ : IsCosetLog (fun i => (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) ℓ)
    (hB : ∀ i, (B i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = A i)
    {i j : Fin 4} (hij : i ≠ j) : cornerFrame B i j = cornerFrame A i j := by
  have h : ∀ k, Jet.SameCoset (A k : Matrix (Fin n) (Fin n) ℂ) (B k) := fun k =>
    sameCoset_of_sub_mem_span (Matrix.SpecialLinearGroup.det_coe _) (Matrix.SpecialLinearGroup.det_coe _)
      (coset_eq_iff.1 (hB k).symm)
  refine Subtype.ext ?_
  show pairFrame (B i : Matrix (Fin n) (Fin n) ℂ) (B j) = pairFrame (A i) (A j)
  exact pairFrame_congr (fun a b hab => pairDet_ne_zero_of_isCosetLog hℓ hij hab) (h i) (h j)

/-! ### The edges -/

/-- The long edge from `i` to `j` of the tetrahedron. -/
def globalLong (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (ℓ : Index n → ℂ) (i j : Fin 4)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  (cornerFrame A i j : Matrix (Fin n) (Fin n) ℂ) * longSeg n (globalSideLog ℓ i j) t

/-- The short edge at `v` between the frames towards `p` and towards `q`. -/
def globalShort (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (v p q : Fin 4) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  straightSeg (cornerFrame A v p : Matrix (Fin n) (Fin n) ℂ) (cornerFrame A v q) t

lemma det_globalLong (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (ℓ : Index n → ℂ) (i j : Fin 4)
    (t : ℝ) : (globalLong A ℓ i j t).det = 1 := by
  rw [globalLong, det_mul, Matrix.SpecialLinearGroup.det_coe, det_longSeg _ (sum_globalSideLog _ _ _),
    one_mul]

lemma det_globalShort (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (v p q : Fin 4) (t : ℝ) :
    (globalShort A v p q t).det = 1 :=
  (det_straightSeg (by rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one)
    (sameCoset_cornerFrame A v p q) t).trans (Matrix.SpecialLinearGroup.det_coe _)

/-- **The edges of the faces are those of the tetrahedron.** -/
theorem faceTranslation_mul_edgeMat
    (hℓ : IsCosetLog (fun i => (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) ℓ)
    (a : Fin 4) (e : Edge) (t : ℝ) :
    (faceTranslation A a : Matrix (Fin n) (Fin n) ℂ) * edgeMat (faceLogs ℓ a) e t =
      e.inFace (fun i j => globalLong A ℓ i j t) (fun v p q => globalShort A v p q t) a := by
  have key : ∀ p q : Fin 3, p ≠ q →
      (faceTranslation A a : Matrix (Fin n) (Fin n) ℂ) * faceFrame (faceLogs ℓ a) p q =
        cornerFrame A (a.succAbove p) (a.succAbove q) := fun p q h =>
    (pairFrame_eq_mul_faceFrame (hasLogMinors_face hℓ a) h).symm
  obtain ⟨k, _ | _⟩ := e
  · rw [edgeMat_short, mul_straightSeg, key _ _ (Fin.ne_succAbove k _),
      key _ _ (Fin.ne_succAbove k _)]
    rfl
  · show _ * (faceFrame (faceLogs ℓ a) (k.succAbove (0 : Fin 2)) (k.succAbove (1 : Fin 2)) *
      longSeg n _ t) = _
    rw [← Matrix.mul_assoc, key _ _ (Fin.succAbove_right_injective.ne (show (0 : Fin 2) ≠ 1 by
      decide)), sideLog_faceLogs]
    rfl

/-! ### The sphere -/

lemma det_triangleMat_cornerFrame (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (v p q r : Fin 4)
    (x : Fin 2 → ℝ) :
    (triangleMat (cornerFrame A v p : Matrix (Fin n) (Fin n) ℂ) (cornerFrame A v q)
      (cornerFrame A v r) x).det = 1 :=
  (det_triangleMat (by rw [Matrix.SpecialLinearGroup.det_coe]; exact isUnit_one)
    (sameCoset_cornerFrame _ _ _ _) (sameCoset_cornerFrame _ _ _ _) x).trans
      (Matrix.SpecialLinearGroup.det_coe _)

/-- The triangle in the coset of the vertex `v`. -/
def vertexTriangle (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (v : Fin 4) :
    C(Fin 2 → ℝ, SpecialLinearGroup (Fin n) ℂ) :=
  ⟨fun x => ⟨triangleMat (cornerFrame A v (v.succAbove 0) : Matrix (Fin n) (Fin n) ℂ)
      (cornerFrame A v (v.succAbove 1)) (cornerFrame A v (v.succAbove 2)) x,
      det_triangleMat_cornerFrame A v _ _ _ x⟩,
    ((contDiff_triangleMat contDiff_const contDiff_const contDiff_const
      contDiff_id).continuous).subtype_mk _⟩

/-- The faces and the triangles in the four cosets. -/
def sphere (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (ℓ : Index n → ℂ) :
    SChain (SpecialLinearGroup (Fin n) ℂ) 2 :=
  ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • translateChain n (faceTranslation A a) 2
      (faceModel (faceLogs ℓ a)) -
    ∑ v : Fin 4, (-1 : ℤ) ^ (v : ℕ) • triangleChain (vertexTriangle A v)

/-- The short edge as a path. -/
def shortPath (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (v p q : Fin 4) :
    C(Fin 1 → ℝ, SpecialLinearGroup (Fin n) ℂ) :=
  ⟨fun x => ⟨globalShort A v p q (x 0), det_globalShort A v p q (x 0)⟩,
    ((contDiff_straightSeg contDiff_const contDiff_const
      (contDiff_apply ℝ ℝ 0)).continuous).subtype_mk _⟩

/-- The long edge as a path. -/
def longPath (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (ℓ : Index n → ℂ) (i j : Fin 4) :
    C(Fin 1 → ℝ, SpecialLinearGroup (Fin n) ℂ) :=
  ⟨fun x => ⟨globalLong A ℓ i j (x 0), det_globalLong A ℓ i j (x 0)⟩,
    ((contDiff_const.mul (Family.contDiff_of_entries (contDiff_longSeg contDiff_const
      (contDiff_apply ℝ ℝ 0)))).continuous).subtype_mk _⟩

/-- The boundary of the triangle of a vertex. -/
lemma sbdry_vertexTriangle (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (v : Fin 4) :
    sbdry _ 1 (triangleChain (vertexTriangle A v)) =
      cubeChain (shortPath A v (v.succAbove 1) (v.succAbove 2)) -
        cubeChain (shortPath A v (v.succAbove 0) (v.succAbove 2)) +
          cubeChain (shortPath A v (v.succAbove 0) (v.succAbove 1)) := by
  rw [sbdry_triangleChain]
  congr 1
  · congr 1 <;> refine congrArg cubeChain (ContinuousMap.ext fun x => Subtype.ext ?_)
    · show triangleMat _ _ _ (side 0 1 x) = _
      rw [show side 0 1 x = ![1, x 0] by funext i; fin_cases i <;> rfl, triangleMat_one_left]
      rfl
    · show triangleMat _ _ _ ![x 0, x 0] = _
      rw [triangleMat_diag]
      rfl
  · refine congrArg cubeChain (ContinuousMap.ext fun x => Subtype.ext ?_)
    show triangleMat _ _ _ (side 1 0 x) = _
    rw [show side 1 0 x = ![x 0, 0] by funext i; fin_cases i <;> rfl, triangleMat_zero_right]
    rfl

/-- **The sphere is a cycle.** -/
theorem sbdry_sphere
    (hℓ : IsCosetLog (fun i => (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) ℓ) :
    sbdry _ 1 (sphere A ℓ) = 0 := by
  have h : ∀ a e, translateChain n (faceTranslation A a) 1
      (cubeChain (segmentFamily (faceLogs ℓ a) e).toMap) =
        e.inFace (fun i j => cubeChain (longPath A ℓ i j))
          (fun v p q => cubeChain (shortPath A v p q)) a := by
    intro a e
    rw [translateChain_cubeChain]
    obtain ⟨k, _ | _⟩ := e <;>
      refine congrArg cubeChain (ContinuousMap.ext fun x => Subtype.ext ?_) <;>
      exact faceTranslation_mul_edgeMat hℓ a _ (x 0)
  have hface : ∀ a, sbdry _ 1 (translateChain n (faceTranslation A a) 2
      (faceModel (faceLogs ℓ a))) = ∑ e : Edge, e.sign •
        e.inFace (fun i j => cubeChain (longPath A ℓ i j))
          (fun v p q => cubeChain (shortPath A v p q)) a := fun a => by
    rw [sbdry_translateChain, sbdry_faceModel, faceHexagon]
    simp only [map_sum, map_smul, h]
  simp only [sphere, map_sub, map_sum, map_smul, hface, sbdry_vertexTriangle, Edge.sum_faces,
    sub_self]

/-- A chain bounded by a two-chain, when it is a cycle. -/
def boundingChain (z : SChain (SpecialLinearGroup (Fin n) ℂ) 2) :
    SChain (SpecialLinearGroup (Fin n) ℂ) 3 :=
  open scoped Classical in
  if h : sbdry _ 1 z = 0 then
    (Gauge.exists_sbdry_eq_of_sbdry_eq_zero (q := 1) (by norm_num) h).choose
  else 0

/-- A chain bounded by the sphere. -/
def filling (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (ℓ : Index n → ℂ) :
    SChain (SpecialLinearGroup (Fin n) ℂ) 3 :=
  boundingChain (sphere A ℓ)

/-- **The sphere bounds.** -/
theorem sbdry_filling
    (hℓ : IsCosetLog (fun i => (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) ℓ) :
    sbdry _ 2 (filling A ℓ) = sphere A ℓ := by
  rw [filling, boundingChain, dif_pos (sbdry_sphere hℓ)]
  exact (Gauge.exists_sbdry_eq_of_sbdry_eq_zero (q := 1) (by norm_num) (sbdry_sphere hℓ)).choose_spec

/-! ### The defect -/

/-- The boundary term of the cocycle. -/
def chainBoundaryTerm (n : ℕ) : SChain (SpecialLinearGroup (Fin n) ℂ) 2 →+
    ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
  (Gauge.exists_chainCocycleBoundary n).choose

/-- The integrand of the phase of an edge. -/
def edgePhase (l : FaceIndex n → ℂ) (e : Edge) (s t : ℝ) : ℂ :=
  Gauge.traceCLM n (deriv (fun r => edgeFactor (s • l) e r) t * (edgeFactor (s • l) e t)⁻¹ *
    ((edgeBase (s • l) e)⁻¹ * deriv (fun r => edgeBase (r • l) e) s))

/-- The phase of a face: the pairing of frames and edges integrated while the logarithms are
contracted. -/
def facePhase (l : FaceIndex n → ℂ) : ℂ :=
  ∑ e : Edge, e.sign • ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, edgePhase l e s t

/-- The term of a face: boundary term of the cocycle and half the phase. -/
def faceCorrection (l : FaceIndex n → ℂ) : ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
  chainBoundaryTerm n (faceModel l) + ((facePhase l / 2 : ℂ) : ℂ ⧸ _)

/-- The cocycle on the filling, less the terms of the faces and the regulator. -/
def chainDefect (A : Fin 4 → SpecialLinearGroup (Fin n) ℂ) (ℓ : Index n → ℂ) :
    ℂ ⧸ AddSubgroup.zmultiples (4 * π ^ 2 : ℂ) :=
  Gauge.chainCocycle n (filling A ℓ) -
      ∑ a : Fin 4, (-1 : ℤ) ^ (a : ℕ) • faceCorrection (faceLogs ℓ a) -
    logRegulator ℓ

/-- **The defect only depends on the cosets.** -/
theorem chainDefect_congr
    (hℓ : IsCosetLog (fun i => (A i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n)) ℓ)
    (hB : ∀ i, (B i : SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n) = A i) :
    chainDefect B ℓ = chainDefect A ℓ := by
  have hv : ∀ v, vertexTriangle B v = vertexTriangle A v := fun v => by
    refine ContinuousMap.ext fun x => Subtype.ext ?_
    show triangleMat _ _ _ x = triangleMat _ _ _ x
    rw [cornerFrame_congr hℓ hB (Fin.ne_succAbove v 0),
      cornerFrame_congr hℓ hB (Fin.ne_succAbove v 1),
      cornerFrame_congr hℓ hB (Fin.ne_succAbove v 2)]
  have hs : sphere B ℓ = sphere A ℓ := by
    simp only [sphere, hv, faceTranslation,
      fun a : Fin 4 => cornerFrame_congr hℓ hB
        ((Fin.succAbove_right_injective (p := a)).ne (show (0 : Fin 3) ≠ 1 by decide))]
  simp only [chainDefect, filling, hs]

end Ptolemy

end

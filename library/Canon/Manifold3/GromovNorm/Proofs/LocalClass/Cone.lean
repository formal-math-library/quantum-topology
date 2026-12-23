/-
The sign with which a straight tetrahedron covers a point.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceIsometry
import Canon.Lemmas.Matrix.DetPosConnected
import Canon.Lemmas.SingularHomology.SimplexChain
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Cone
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Volume
import Canon.Other.Proofs.Lemmas.LinearAlgebra.SignedCone

/-!
# The sign with which a straight tetrahedron covers a point

Off the faces a point lies on a straight tetrahedron exactly when its hyperboloid point has
positive coordinates in the hyperboloid points of the vertices.  The sign of their determinant
then is the sign of the tetrahedron at the point.  It changes by one sign under an isometry and
by the sign of a permutation of the vertices, and the tetrahedra around a point form the image of
two parameters, three positive weights and an invertible `3 × 3` matrix.

## Main definitions

* `Manifold3.Straighten.vertexDet`, `Manifold3.Straighten.orientSign`,
  `Manifold3.Straighten.AvoidsFaces`: the determinant, the sign, and being off the faces.
* `Manifold3.Straighten.config`: the tetrahedra around the origin.

## Main results

* `Manifold3.Straighten.exists_orientSign_isometry`: isometries.
* `Manifold3.Straighten.exists_config_eq`: every tetrahedron around the origin is in the family.
* `Manifold3.Straighten.exists_orientSign_eq_one`: small positive tetrahedra.
-/

open Set Finset Hyperbolic Hyperbolic.UpperHalfSpace SingularSubdivision Matrix Topology Canon
open Canon.UpperHalfSpace3 (lorentzPoint)

noncomputable section

namespace Manifold3.Straighten

/-- The determinant of the hyperboloid points of four points. -/
def vertexDet (v : Fin 4 → Hyperbolic.UpperHalfSpace) : ℝ :=
  (Matrix.of fun l => toHyperboloid (v l)).det

/-- The sign with which the straight tetrahedron on `v` covers `q`, zero off the tetrahedron. -/
def orientSign (v : Fin 4 → Hyperbolic.UpperHalfSpace) (q : Hyperbolic.UpperHalfSpace) : ℤ :=
  coneSign (fun l => toHyperboloid (v l)) (toHyperboloid q)

/-- The point is on no face of the straight tetrahedron. -/
def AvoidsFaces (v : Fin 4 → Hyperbolic.UpperHalfSpace) (q : Hyperbolic.UpperHalfSpace) : Prop :=
  ∀ (i : Fin 4) (t : Splx 2), straightSimplex v (face 2 i t) ≠ q

variable {v : Fin 4 → Hyperbolic.UpperHalfSpace} {q : Hyperbolic.UpperHalfSpace}

/-- A point with non-negative coordinates in the vertices is on the tetrahedron, with weights
that vanish where the coordinates do. -/
theorem exists_straightSimplex_eq {c : Fin 4 → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : weightedSum v c = toHyperboloid q) :
    ∃ w : Splx 3, (∀ i, c i = 0 → w i = 0) ∧ straightSimplex v w = q := by
  have hS : 0 < ∑ i, c i := by
    refine (Finset.sum_nonneg fun i _ => hc i).lt_of_ne fun h0 => ?_
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i).1 h0.symm
    have hq := toHyperboloid_zero_pos q
    rw [← h] at hq
    simp [weightedSum, hz] at hq
  refine ⟨⟨fun i => c i / ∑ j, c j, fun i => div_nonneg (hc i) hS.le,
    by rw [← Finset.sum_div, div_self hS.ne']⟩, fun i hi => ?_, ?_⟩
  · change c i / _ = 0
    rw [hi, zero_div]
  · have hw : weightedSum v (fun i => c i / ∑ j, c j) = (∑ j, c j)⁻¹ • toHyperboloid q := by
      rw [← h]
      simp [weightedSum, Finset.smul_sum, smul_smul, div_eq_inv_mul]
    rw [straightSimplex_apply, straightPoint]
    change rayPoint (weightedSum v fun i => c i / ∑ j, c j) = q
    rw [hw, rayPoint_smul (inv_pos.2 hS) (toHyperboloid_mem_futureCone q), rayPoint_toHyperboloid]

/-- A point of a straight simplex has non-negative coordinates in the vertices. -/
theorem exists_weightedSum_eq_of_mem_range (hq : q ∈ range (straightSimplex v)) :
    ∃ c : Fin 4 → ℝ, (∀ i, 0 ≤ c i) ∧ weightedSum v c = toHyperboloid q := by
  obtain ⟨w, rfl⟩ := hq
  obtain ⟨r, hr, hr'⟩ : ∃ r : ℝ, 0 ≤ r ∧
      toHyperboloid (straightSimplex v w) = r • weightedSum v w :=
    ⟨_, inv_nonneg.2 (Real.sqrt_nonneg _),
      toHyperboloid_rayPoint (weightedSum_mem_futureCone v w)⟩
  exact ⟨fun i => r * w i, fun i => mul_nonneg hr (stdSimplex.zero_le w i), by
    rw [hr']; simp [weightedSum, Finset.smul_sum, smul_smul]⟩

/-- Off the faces all coordinates are positive. -/
theorem pos_of_weightedSum_eq (hv : AvoidsFaces v q) {c : Fin 4 → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : weightedSum v c = toHyperboloid q) (i : Fin 4) : 0 < c i := by
  refine (hc i).lt_of_ne fun h0 => ?_
  obtain ⟨w, hw, hwq⟩ := exists_straightSimplex_eq hc h
  obtain ⟨t, ht⟩ : w ∈ range (AlgebraicTopology.stdFace (n := 2) i) := by
    rw [AlgebraicTopology.range_stdFace]
    exact hw i h0.symm
  exact hv i t ((congrArg (straightSimplex v) ht).trans hwq)

/-- A tetrahedron with a point off its faces has independent vertices. -/
theorem vertexDet_ne_zero (hv : AvoidsFaces v q) (hq : q ∈ range (straightSimplex v)) :
    vertexDet v ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hcq⟩ := exists_weightedSum_eq_of_mem_range hq
  have hpos := pos_of_weightedSum_eq hv hc hcq
  obtain ⟨μ, hμ, hμ0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hμ0' : ∀ j, ∑ l, μ l * toHyperboloid (v l) j = 0 := fun j => congrFun hμ0 j
  -- a relation with a positive coefficient
  obtain ⟨ν, hν0, k, hk⟩ : ∃ ν : Fin 4 → ℝ,
      (∀ j, ∑ l, ν l * toHyperboloid (v l) j = 0) ∧ ∃ k, 0 < ν k := by
    obtain ⟨k, hk⟩ := Function.ne_iff.1 hμ
    rcases lt_or_gt_of_ne hk with hk | hk
    · exact ⟨-μ, fun j => by simp [hμ0' j], k, by simpa using hk⟩
    · exact ⟨μ, hμ0', k, hk⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ (fun l => ν l / c l) univ_nonempty
  set s := ν i / c i with hs
  have hs0 : 0 < s := (div_pos hk (hpos k)).trans_le (hi k (mem_univ k))
  have hnn : ∀ l, 0 ≤ c l - s⁻¹ * ν l := fun l => by
    have h1 := hi l (mem_univ l)
    rw [div_le_iff₀ (hpos l)] at h1
    rw [sub_nonneg, inv_mul_le_iff₀ hs0]
    exact h1
  refine (pos_of_weightedSum_eq hv hnn ?_ i).ne' ?_
  · rw [← hcq]
    funext j
    simp only [weightedSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hν0 j, mul_zero, sub_zero]
  · have hνi : ν i ≠ 0 := fun h => by simp [hs, h] at hs0
    have hci := (hpos i).ne'
    rw [hs]
    field_simp
    ring

/-- The sign is non-zero exactly where the coordinates are positive. -/
theorem orientSign_ne_zero_iff :
    orientSign v q ≠ 0 ↔
      vertexDet v ≠ 0 ∧ ∃ c : Fin 4 → ℝ, (∀ i, 0 < c i) ∧ weightedSum v c = toHyperboloid q := by
  constructor
  · intro h
    have hv : vertexDet v ≠ 0 := fun h0 => h (coneSign_eq_zero_of_det_eq_zero h0 _)
    obtain ⟨c, hc⟩ := exists_coords (v := fun l => toHyperboloid (v l)) hv (toHyperboloid q)
    refine ⟨hv, c, fun i => ?_, hc⟩
    rw [orientSign, ← hc, coneSign_sum hv] at h
    by_contra hi
    exact h (if_neg fun h' => hi (h' i))
  · rintro ⟨hv, c, hc, hcq⟩
    rw [orientSign, ← hcq, weightedSum, coneSign_sum hv, if_pos hc]
    rcases lt_or_gt_of_ne hv with h | h
    · rw [show SignType.sign (Matrix.of fun l => toHyperboloid (v l)).det = -1 from sign_neg h]
      simp
    · rw [show SignType.sign (Matrix.of fun l => toHyperboloid (v l)).det = 1 from sign_pos h]
      simp

/-- Where the sign is non-zero it is the sign of the determinant. -/
theorem orientSign_eq_sign (h : orientSign v q ≠ 0) :
    orientSign v q = (SignType.sign (vertexDet v) : ℤ) := by
  obtain ⟨hv, c, hc, hcq⟩ := orientSign_ne_zero_iff.1 h
  rw [orientSign, ← hcq, weightedSum, coneSign_sum hv, if_pos hc]
  rfl

/-- A non-zero sign squares to one. -/
theorem orientSign_mul_self (h : orientSign v q ≠ 0) : orientSign v q * orientSign v q = 1 := by
  rw [orientSign_eq_sign h]
  rcases lt_or_gt_of_ne (orientSign_ne_zero_iff.1 h).1 with h' | h'
  · simp [sign_neg h']
  · simp [sign_pos h']

/-- Off the faces a point of the tetrahedron has a sign. -/
theorem orientSign_ne_zero_of_mem (hv : AvoidsFaces v q) (hq : q ∈ range (straightSimplex v)) :
    orientSign v q ≠ 0 := by
  obtain ⟨c, hc, hcq⟩ := exists_weightedSum_eq_of_mem_range hq
  exact orientSign_ne_zero_iff.2
    ⟨vertexDet_ne_zero hv hq, c, pos_of_weightedSum_eq hv hc hcq, hcq⟩

/-- A point with a sign is on the tetrahedron. -/
theorem mem_range_of_orientSign_ne_zero (h : orientSign v q ≠ 0) :
    q ∈ range (straightSimplex v) := by
  obtain ⟨-, c, hc, hcq⟩ := orientSign_ne_zero_iff.1 h
  obtain ⟨w, -, hw⟩ := exists_straightSimplex_eq (fun i => (hc i).le) hcq
  exact ⟨w, hw⟩

/-- A point off the tetrahedron has no sign. -/
theorem orientSign_eq_zero_of_notMem (h : q ∉ range (straightSimplex v)) : orientSign v q = 0 :=
  not_not.1 fun h' => h (mem_range_of_orientSign_ne_zero h')

/-- A point with a sign is off the faces. -/
theorem avoidsFaces_of_orientSign_ne_zero (h : orientSign v q ≠ 0) : AvoidsFaces v q := by
  intro i t ht
  obtain ⟨hv, c, hc, hcq⟩ := orientSign_ne_zero_iff.1 h
  have hX := weightedSum_mem_futureCone v (face 2 i t)
  obtain ⟨r, hr⟩ : ∃ r : ℝ,
      toHyperboloid (straightSimplex v (face 2 i t)) = r • weightedSum v (face 2 i t) :=
    ⟨_, toHyperboloid_rayPoint hX⟩
  rw [ht] at hr
  have hr' : toHyperboloid q = ∑ l, (r * (face 2 i t : Splx 3) l) • toHyperboloid (v l) := by
    rw [hr]
    simp [weightedSum, Finset.smul_sum, smul_smul]
  have h1 := coneMinor_sum (fun l => toHyperboloid (v l)) c i
  have h2 := coneMinor_sum (fun l => toHyperboloid (v l))
    (fun l => r * (face 2 i t : Splx 3) l) i
  rw [show ∑ l, c l • toHyperboloid (v l) = toHyperboloid q from hcq] at h1
  rw [← hr', h1, show (face 2 i t : Splx 3) i = 0 from AlgebraicTopology.stdFace_apply_self i t,
    mul_zero, zero_mul] at h2
  exact mul_ne_zero (hc i).ne' hv h2

/-- A linear map keeps the count up to the sign of its determinant. -/
theorem coneSign_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0)
    (u : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    coneSign (fun k => A *ᵥ u k) (A *ᵥ x) = (SignType.sign A.det : ℤ) * coneSign u x := by
  have hdet : ∀ u : Fin n → Fin n → ℝ,
      (Matrix.of fun k => A *ᵥ u k).det = A.det * (Matrix.of u).det := fun u => by
    rw [mul_comm, ← Matrix.det_transpose A, ← Matrix.det_mul]
    congr 1
    ext p r
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]
  have hminor : ∀ k, coneMinor (fun k => A *ᵥ u k) (A *ᵥ x) k = A.det * coneMinor u x k :=
    fun k => by
      rw [coneMinor, coneMinor,
        show (Matrix.of u).updateRow k x = Matrix.of (Function.update u k x) from rfl, ← hdet]
      congr 1
      ext p r
      rcases eq_or_ne p k with rfl | hp <;> simp [*]
  simp only [coneSign, mul_ite, mul_zero]
  refine if_congr (forall_congr' fun k => ?_) ?_ rfl
  · rw [hdet, hminor, mul_mul_mul_comm]
    exact mul_pos_iff_of_pos_left (mul_self_pos.2 hA)
  · rw [hdet, sign_mul, SignType.coe_mul]

/-- An isometry multiplies the determinants by one number and the signs by its sign. -/
theorem exists_orientSign_isometry
    (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) :
    ∃ d : ℝ, d ≠ 0 ∧ (∀ v : Fin 4 → Hyperbolic.UpperHalfSpace,
      vertexDet (fun l => g (v l)) = d * vertexDet v) ∧
      ∀ (v : Fin 4 → Hyperbolic.UpperHalfSpace) (q : Hyperbolic.UpperHalfSpace),
        orientSign (fun l => g (v l)) (g q) = (SignType.sign d : ℤ) * orientSign v q := by
  obtain ⟨T, hT, hg⟩ := exists_linearMap_toHyperboloid g
  set M := LinearMap.toMatrix' T with hM
  have hMT : ∀ X, M *ᵥ X = T X := LinearMap.toMatrix'_mulVec T
  have hd : M.det ≠ 0 := fun h0 => by
    obtain ⟨X, hX, hX0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    refine hX ?_
    have h : ∀ Y, lorentz X Y = 0 := fun Y => by rw [← hT, ← hMT, hX0]; simp
    funext k
    have hk := h (Pi.single k 1)
    rw [lorentz_apply] at hk
    fin_cases k <;> simpa using hk
  refine ⟨M.det, hd, fun v => ?_, fun v q => ?_⟩
  · rw [vertexDet, vertexDet, mul_comm, ← Matrix.det_transpose M, ← Matrix.det_mul]
    congr 1
    ext p r
    change toHyperboloid (g (v p)) r = _
    rw [← hg, ← hMT]
    simp [Matrix.mulVec, Matrix.mul_apply, dotProduct, mul_comm]
  · rw [orientSign, orientSign, ← coneSign_mulVec hd]
    simp only [hMT, hg]

/-- The signs in the coordinates of Hermitian forms are the signs up to one sign. -/
theorem exists_coneSign_lorentzPoint :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ∀ (v : Fin 4 → Hyperbolic.UpperHalfSpace) (q : Hyperbolic.UpperHalfSpace),
        coneSign (fun l => lorentzPoint (toOther (v l))) (lorentzPoint (toOther q)) =
          s * orientSign v q := by
  set M := LinearMap.toMatrix' formLinear with hM
  have hMT : ∀ X, M *ᵥ X = formLinear X := LinearMap.toMatrix'_mulVec formLinear
  have hd : M.det ≠ 0 := fun h0 => by
    obtain ⟨X, hX, hX0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [hMT] at hX0
    have h0 := congrFun hX0 0
    have h1 := congrFun hX0 1
    have h2 := congrFun hX0 2
    have h3 := congrFun hX0 3
    simp [formLinear] at h0 h1 h2 h3
    refine hX (funext fun k => ?_)
    fin_cases k <;> simp <;> linarith
  refine ⟨(SignType.sign M.det : ℤ), ?_, fun v q => ?_⟩
  · rcases lt_or_gt_of_ne hd with h | h
    · exact Or.inr (by simp [sign_neg h])
    · exact Or.inl (by simp [sign_pos h])
  · rw [orientSign, ← coneSign_mulVec hd]
    simp only [hMT, lorentzPoint_toOther]

/-- A permutation of the vertices multiplies the determinant by its sign. -/
theorem vertexDet_comp_perm (v : Fin 4 → Hyperbolic.UpperHalfSpace) (e : Equiv.Perm (Fin 4)) :
    vertexDet (v ∘ e) = (Equiv.Perm.sign e : ℤ) * vertexDet v := by
  rw [vertexDet, vertexDet, ← Matrix.det_permute e]
  rfl

/-- A permutation of the vertices multiplies the sign by its sign. -/
theorem orientSign_comp_perm (v : Fin 4 → Hyperbolic.UpperHalfSpace)
    (q : Hyperbolic.UpperHalfSpace) (e : Equiv.Perm (Fin 4)) :
    orientSign (v ∘ e) q = (Equiv.Perm.sign e : ℤ) * orientSign v q := by
  have hne : orientSign (v ∘ e) q ≠ 0 ↔ orientSign v q ≠ 0 := by
    simp only [orientSign_ne_zero_iff, vertexDet_comp_perm]
    refine and_congr (by simp) ⟨fun ⟨c, hc, hcq⟩ => ⟨c ∘ e.symm, fun i => hc _, ?_⟩,
      fun ⟨c, hc, hcq⟩ => ⟨c ∘ e, fun i => hc _, ?_⟩⟩
    · rw [← hcq, weightedSum, weightedSum, ← Equiv.sum_comp e]
      simp
    · rw [← hcq, weightedSum, weightedSum, ← Equiv.sum_comp e (fun i => c i • toHyperboloid (v i))]
      simp
  by_cases h : orientSign v q = 0
  · rw [h, mul_zero]
    exact not_not.1 fun h' => hne.1 h' h
  · rw [orientSign_eq_sign h, orientSign_eq_sign (hne.2 h), vertexDet_comp_perm, sign_mul,
      SignType.coe_mul]
    congr 1
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he <;> simp [he]

/-- The origin of hyperbolic space. -/
def origin : Hyperbolic.UpperHalfSpace :=
  Hyperbolic.UpperHalfSpace.mk 0 1 one_pos

/-- The hyperboloid point of the origin. -/
theorem toHyperboloid_origin : toHyperboloid origin = Pi.single 0 1 := by
  funext k
  fin_cases k <;> simp [toHyperboloid, origin]

/-- The point with given last three coordinates in the hyperboloid. -/
def spatialPoint (a : Fin 3 → ℝ) : Hyperbolic.UpperHalfSpace :=
  rayPoint (Fin.cons (√(1 + ∑ i, a i ^ 2)) a)

/-- The Lorentz square of the lift of a vector of `ℝ³` is `-1`. -/
theorem lorentz_cons_sqrt_self (a : Fin 3 → ℝ) :
    lorentz (Fin.cons (√(1 + ∑ i, a i ^ 2)) a : Fin 4 → ℝ) (Fin.cons (√(1 + ∑ i, a i ^ 2)) a) =
      -1 := by
  have hs : √(1 + ∑ i, a i ^ 2) ^ 2 = 1 + ∑ i, a i ^ 2 := Real.sq_sqrt (by positivity)
  rw [lorentz_apply]
  generalize √(1 + ∑ i, a i ^ 2) = r at hs ⊢
  rw [Fin.sum_univ_three] at hs
  change -(r * r) + a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = -1
  nlinarith

/-- The lift of a vector of `ℝ³` is in the future cone. -/
theorem cons_sqrt_mem_futureCone (a : Fin 3 → ℝ) :
    (Fin.cons (√(1 + ∑ i, a i ^ 2)) a : Fin 4 → ℝ) ∈ futureCone :=
  ⟨by rw [lorentz_cons_sqrt_self]; norm_num,
    by rw [Fin.cons_zero]; exact Real.sqrt_pos.2 (by positivity)⟩

/-- The hyperboloid point of a spatial point. -/
theorem toHyperboloid_spatialPoint (a : Fin 3 → ℝ) :
    toHyperboloid (spatialPoint a) = Fin.cons (√(1 + ∑ i, a i ^ 2)) a := by
  rw [spatialPoint, toHyperboloid_rayPoint (cons_sqrt_mem_futureCone a), lorentz_cons_sqrt_self]
  simp

/-- Every point is a spatial point. -/
theorem spatialPoint_tail (p : Hyperbolic.UpperHalfSpace) :
    spatialPoint (Fin.tail (toHyperboloid p)) = p := by
  refine toHyperboloid_injective ?_
  rw [toHyperboloid_spatialPoint]
  conv_rhs => rw [← Fin.cons_self_tail (toHyperboloid p)]
  congr 1
  have h := lorentz_toHyperboloid_self p
  rw [lorentz_apply] at h
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (toHyperboloid_zero_pos p).le]
  simp [Fin.sum_univ_three, Fin.tail]
  nlinarith

/-- The spatial point depends continuously on the vector. -/
theorem continuous_spatialPoint : Continuous spatialPoint :=
  continuousOn_rayPoint.comp_continuous (by fun_prop) cons_sqrt_mem_futureCone

/-- The tetrahedron with three spatial vertices `M i` and a fourth opposite their weighted sum. -/
def config (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) : Fin 4 → Hyperbolic.UpperHalfSpace :=
  Fin.cons (spatialPoint (-∑ i, c i • M i)) fun i => spatialPoint (M i)

/-- The weighted sum of the vertices of a configuration is on the time axis. -/
theorem exists_weightedSum_config (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (hc : ∀ i, 0 ≤ c i) :
    ∃ τ : ℝ, 0 < τ ∧ weightedSum (config c M) (Fin.cons 1 c) = τ • Pi.single 0 1 ∧
      vertexDet (config c M) = τ * M.det := by
  set a : Fin 3 → ℝ := -∑ i, c i • M i with ha
  set X : Fin 4 → Fin 4 → ℝ := fun l => toHyperboloid (config c M l) with hX
  have hX0 : X 0 = Fin.cons (√(1 + ∑ i, a i ^ 2)) a := toHyperboloid_spatialPoint _
  have hXs : ∀ i : Fin 3, X i.succ = Fin.cons (√(1 + ∑ k, M i k ^ 2)) (M i) := fun i => by
    rw [hX]
    simp only [config, Fin.cons_succ, toHyperboloid_spatialPoint]
  set τ : ℝ := √(1 + ∑ i, a i ^ 2) + ∑ i, c i * √(1 + ∑ k, M i k ^ 2) with hτ
  have hτ0 : 0 < τ := by
    have : 0 ≤ ∑ i, c i * √(1 + ∑ k, M i k ^ 2) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (Real.sqrt_nonneg _)
    positivity
  have hsum : ∑ l, (Fin.cons 1 c : Fin 4 → ℝ) l • X l = τ • Pi.single 0 1 := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, one_smul, hX0, hXs]
    funext k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp [hτ]
    · simp [ha]
  refine ⟨τ, hτ0, hsum, ?_⟩
  have h1 : (Matrix.updateRow (Matrix.of X) 0
      (∑ l, (Fin.cons 1 c : Fin 4 → ℝ) l • (Matrix.of X) l)).det = vertexDet (config c M) := by
    rw [Matrix.det_updateRow_sum, Fin.cons_zero, one_smul]
    rfl
  rw [← h1, show ∑ l, (Fin.cons 1 c : Fin 4 → ℝ) l • (Matrix.of X) l = τ • Pi.single 0 1 from hsum,
    Matrix.det_updateRow_smul]
  congr 1
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
  simp only [Matrix.updateRow_self, Pi.single_eq_same, Fin.val_zero, pow_zero, one_mul,
    Fin.succAbove_zero]
  congr 1
  ext i j
  simp [hXs i]

/-- A configuration has the sign of its matrix at the origin. -/
theorem orientSign_config {c : Fin 3 → ℝ} (hc : ∀ i, 0 < c i) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M.det ≠ 0) : orientSign (config c M) origin = (SignType.sign M.det : ℤ) := by
  obtain ⟨τ, hτ, hsum, hdet⟩ := exists_weightedSum_config c M fun i => (hc i).le
  have hne : orientSign (config c M) origin ≠ 0 := by
    refine orientSign_ne_zero_iff.2 ⟨by rw [hdet]; exact mul_ne_zero hτ.ne' hM,
      fun l => τ⁻¹ * (Fin.cons 1 c : Fin 4 → ℝ) l, fun l => mul_pos (inv_pos.2 hτ)
        (Fin.cases (by simp) (fun i => by simpa using hc i) l), ?_⟩
    calc weightedSum (config c M) (fun l => τ⁻¹ * (Fin.cons 1 c : Fin 4 → ℝ) l)
        = τ⁻¹ • weightedSum (config c M) (Fin.cons 1 c) := by
          simp [weightedSum, Finset.smul_sum, smul_smul]
      _ = toHyperboloid origin := by rw [hsum, inv_smul_smul₀ hτ.ne', toHyperboloid_origin]
  rw [orientSign_eq_sign hne, hdet, sign_mul, sign_pos hτ, one_mul]

/-- Every tetrahedron around the origin is a configuration. -/
theorem exists_config_eq (h : orientSign v origin ≠ 0) :
    ∃ (c : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ),
      (∀ i, 0 < c i) ∧ M.det ≠ 0 ∧ config c M = v := by
  obtain ⟨hv, C, hC, hCq⟩ := orientSign_ne_zero_iff.1 h
  let c : Fin 3 → ℝ := fun i => C i.succ / C 0
  let M : Matrix (Fin 3) (Fin 3) ℝ := fun i => Fin.tail (toHyperboloid (v i.succ))
  have hc : ∀ i, 0 < c i := fun i => div_pos (hC _) (hC 0)
  have heq : config c M = v := by
    funext l
    refine Fin.cases ?_ (fun i => ?_) l
    · rw [config, Fin.cons_zero]
      conv_rhs => rw [← spatialPoint_tail (v 0)]
      congr 1
      funext k
      have hk := congrFun hCq k.succ
      rw [toHyperboloid_origin, weightedSum, Fin.sum_univ_succ] at hk
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        Pi.single_eq_of_ne (Fin.succ_ne_zero k)] at hk
      have h0 := (hC 0).ne'
      simp only [Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.tail, c, M,
        div_mul_eq_mul_div, ← Finset.sum_div]
      field_simp
      linarith
    · rw [config, Fin.cons_succ]
      exact spatialPoint_tail _
  obtain ⟨τ, -, -, hdet⟩ := exists_weightedSum_config c M fun i => (hc i).le
  refine ⟨c, M, hc, fun h0 => hv ?_, heq⟩
  rw [← heq, hdet, h0, mul_zero]

/-- **Small positive tetrahedra.**  Every neighbourhood of a point contains a straight
tetrahedron with sign one at the point. -/
theorem exists_orientSign_eq_one (q : Hyperbolic.UpperHalfSpace)
    {U : Set Hyperbolic.UpperHalfSpace} (hU : U ∈ 𝓝 q) :
    ∃ u : Fin 4 → Hyperbolic.UpperHalfSpace,
      range (straightSimplex u) ⊆ U ∧ orientSign u q = 1 := by
  obtain ⟨s, hs, b, hgq⟩ := exists_similarity_apply_eq origin q
  set g := similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b with hg
  obtain ⟨d, hd, -, hsign⟩ := exists_orientSign_isometry g
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  set δ : ℝ := if 0 < d then 1 else -1 with hδ
  set D : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε => Matrix.diagonal ![δ * ε, ε, ε] with hD
  have hcont : ∀ l, Continuous fun ε : ℝ => g (config 1 (D ε) l) := fun l => by
    refine g.continuous.comp ?_
    refine Fin.cases ?_ (fun i => ?_) l
    · simp only [config, Fin.cons_zero]
      exact continuous_spatialPoint.comp (by fun_prop)
    · simp only [config, Fin.cons_succ]
      exact continuous_spatialPoint.comp (by fun_prop)
  have hzero : ∀ l, g (config 1 (D 0) l) = q := fun l => by
    have h0 : spatialPoint 0 = origin := toHyperboloid_injective (by
      rw [toHyperboloid_spatialPoint, toHyperboloid_origin]
      funext k
      refine Fin.cases ?_ (fun j => ?_) k <;> simp)
    rw [← hgq]
    congr 1
    have hD0 : D 0 = 0 := by
      simp only [hD, mul_zero]
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · fin_cases i <;> simp
      · simp [hij]
    refine Fin.cases ?_ (fun i => ?_) l
    · rw [config, Fin.cons_zero, hD0, ← h0]
      congr 1
      rw [show ∑ i, (1 : Fin 3 → ℝ) i • (0 : Matrix (Fin 3) (Fin 3) ℝ) i = 0 from
        Finset.sum_eq_zero fun i _ => smul_zero _, neg_zero]
    · rw [config, Fin.cons_succ, hD0]
      exact h0
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ l, g (config 1 (D ε) l) ∈ Metric.closedBall q r :=
    Filter.eventually_all.2 fun l => (((hcont l).tendsto' 0 q (hzero l)).eventually
      (Metric.closedBall_mem_nhds q hr)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hball, hε⟩ := (hev.and self_mem_nhdsWithin).exists
  refine ⟨fun l => g (config 1 (D ε) l), range_subset_iff.2 fun t =>
    hrU (isStraightConvex_closedBall q r _ hball t), ?_⟩
  have hε' : (0 : ℝ) < ε := hε
  have hdet : (D ε).det = δ * (ε * ε * ε) := by
    rw [hD, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
    ring
  rw [← hgq, hsign, orientSign_config (c := (1 : Fin 3 → ℝ)) (fun _ => one_pos) (by
    rw [hdet]; exact mul_ne_zero (by rw [hδ]; split_ifs <;> norm_num) (by positivity)), hdet,
    sign_mul, sign_pos (by positivity : 0 < ε * ε * ε), mul_one, hδ]
  rcases lt_or_gt_of_ne hd with h | h
  · rw [if_neg h.not_gt, sign_neg h, sign_neg (by norm_num : (-1 : ℝ) < 0)]
    rfl
  · rw [if_pos h, sign_pos h, sign_one]
    rfl

end Manifold3.Straighten

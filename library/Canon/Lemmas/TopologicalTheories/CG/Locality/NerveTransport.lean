/-
The matrices of isometries on the complex of a nerve.
-/
import Canon.Lemmas.TopologicalTheories.CG.Locality.EquivariantPair
import Canon.Lemmas.TopologicalTheories.Rho.Duality.CupMatrix
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Homotopic

/-!
# Isometries on the complex of a nerve

A map of the space acts on the complex of a nerve, which need not be invariant, by straightening,
pushing forward and taking nearest tuples.  For isometries this is a chain map which moves a
position near its image, and a product of two such matrices is that of the composite up to a
homotopy which is local for the composite, except on the top degree of the truncated complex.

## Main definitions

* `FarTopology.CG.translation`: a group element as a continuous map.
* `FarTopology.CG.transport`: the matrix of a map.

## Main results

* `FarTopology.CG.coboundary_mul_transport`, `FarTopology.CG.isShiftLocal_transport`.
* `FarTopology.CG.exists_transport_mul_transport`: composites.
-/

open Matrix Finsupp SingularSubdivision TopologicalFour.LTwo TopologicalFour.Twisted
open FarTopology.Rho.Duality

noncomputable section

namespace FarTopology.CG

variable {X : Type} [MetricSpace X] {ε : ℝ} (N : Nerve X ε) (m : ℕ)

/-- The matrix of a map on the truncated complex of a nerve. -/
def transport (f : C(X, X)) : Matrix (Idx N m) (Idx N m) ℚ :=
  assemble N m (diagFam N fun l => opBlock (N.toTuples l ∘ₗ push f l ∘ₗ N.ofTuples l))

/-- The matrix of a map is a chain map. -/
theorem coboundary_mul_transport (f : C(X, X)) :
    coboundary N m * transport N m f = transport N m f * coboundary N m := by
  rw [coboundary, transport, upFam_mul, diagFam_mul]
  refine assemble_congr fun k l _ _ => ?_
  cases k with
  | zero => rw [upFam_of_ne _ (by omega), Matrix.mul_zero]
  | succ q =>
    by_cases h : q = l
    · subst h
      simp only [upFam_self, diagFam_self]
      rw [← opBlock_comp, ← opBlock_comp]
      refine congrArg opBlock (LinearMap.ext fun c => ?_)
      simp [N.tupleBdry_toTuples, ← push_sbdry, N.sbdry_ofTuples]
    · simp [upFam_of_ne _ (show q + 1 ≠ l + 1 by omega), diagFam_of_ne _ h]

variable {G : Type} [CommGroup G] [MulAction G X] [IsIsometricSMul G X]

/-- A group element as a continuous map. -/
def translation (g : G) : C(X, X) :=
  ⟨(g • ·), (isometry_smul X g).continuous⟩

/-- The value of a translation. -/
theorem translation_apply (g : G) (x : X) : translation g x = g • x := rfl

/-- The composite of two translations. -/
theorem translation_comp (g h : G) :
    (translation g).comp (translation h) = translation (X := X) (g * h) :=
  ContinuousMap.ext fun x => (mul_smul g h x).symm

/-- A position and a translate are as far apart as the translate back and the position. -/
theorem dist_smul_inv (g : G) (x y : X) :
    dist x (g • y) = dist (g⁻¹ • x) y := by
  rw [← dist_smul g⁻¹, inv_smul_smul]

/-- The tuples of a pushed straight simplex sit near the translate. -/
theorem dist_le_of_mem_toTuples_translation (g : G) {l : ℕ} {σ : C(Splx l, X)} {s : ℝ}
    (hσ : ∀ t u, dist (σ t) (σ u) ≤ s) {w : N.Tuple l}
    (hw : w ∈ (N.toTuples l (push (translation g) l (single σ 1))).support) :
    dist (g • simplexPos σ) (N.tuplePos w) ≤ s + ε := by
  rw [push_single] at hw
  exact N.dist_le_of_mem_toTuples (σ := (translation g).comp σ)
    (fun t u => (dist_smul g (σ t) (σ u)).trans_le (hσ t u)) hw

/-- The matrix of a translation moves a position near its translate. -/
theorem isShiftLocal_transport (g : G) :
    IsShiftLocal (idxPos N m) g (3 * ε) (transport N m (translation g⁻¹)) := by
  rintro ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩ h
  simp only [transport, assemble, Matrix.of_apply] at h
  by_cases hkl : k = l
  · subst hkl
    rw [diagFam_self] at h
    have hw := mem_support_of_opBlock h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, N.ofTuples_single] at hw
    have h2 := dist_le_of_mem_toTuples_translation N g⁻¹
      (dist_le_of_isSmall (N.isSmall_realise (le_refl (2 * ε)) v)) hw
    rw [simplexPos, N.realise_vertex v.2] at h2
    show dist (N.tuplePos v) (g • N.tuplePos w) ≤ 3 * ε
    rw [dist_smul_inv]
    exact h2.trans_eq (by ring)
  · simp [diagFam_of_ne _ hkl] at h

/-- The operator of the homotopy between a product and the composite. -/
def transportHomotopy (f f' : C(X, X)) (l : ℕ) :
    (N.Tuple l →₀ ℤ) →ₗ[ℤ] (N.Tuple (l + 1) →₀ ℤ) :=
  N.toTuples (l + 1) ∘ₗ push f' (l + 1) ∘ₗ N.retractionHomotopy l ∘ₗ push f l ∘ₗ N.ofTuples l

omit G in
/-- A product in degree zero. -/
theorem opBlock_transport_zero (f f' : C(X, X)) :
    opBlock (N.toTuples 0 ∘ₗ push f 0 ∘ₗ N.ofTuples 0) *
        opBlock (N.toTuples 0 ∘ₗ push f' 0 ∘ₗ N.ofTuples 0) =
      opBlock (N.toTuples 0 ∘ₗ push (f'.comp f) 0 ∘ₗ N.ofTuples 0) +
        opBlock (transportHomotopy N f f' 0) * opBlock (N.tupleBdry 0) := by
  rw [← opBlock_comp, ← opBlock_comp, ← opBlock_add]
  refine congrArg opBlock (Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_)
  simp [transportHomotopy, N.ofTuples_single, push_single, N.ofTuples_toTuples_zero,
    N.tupleBdry_toTuples, ← push_sbdry, ContinuousMap.comp_assoc]

omit G in
/-- A product in a positive degree. -/
theorem opBlock_transport_succ (f f' : C(X, X)) (j : ℕ) :
    opBlock (N.toTuples (j + 1) ∘ₗ push f (j + 1) ∘ₗ N.ofTuples (j + 1)) *
        opBlock (N.toTuples (j + 1) ∘ₗ push f' (j + 1) ∘ₗ N.ofTuples (j + 1)) =
      opBlock (N.toTuples (j + 1) ∘ₗ push (f'.comp f) (j + 1) ∘ₗ N.ofTuples (j + 1)) +
        (opBlock (transportHomotopy N f f' (j + 1)) * opBlock (N.tupleBdry (j + 1)) +
          opBlock (N.tupleBdry j) * opBlock (transportHomotopy N f f' j)) := by
  rw [← opBlock_comp, ← opBlock_comp, ← opBlock_comp, ← opBlock_add, ← opBlock_add]
  refine congrArg opBlock (Finsupp.lhom_ext' fun w => LinearMap.ext_ring ?_)
  simp [transportHomotopy, N.ofTuples_toTuples, N.tupleBdry_toTuples, ← push_sbdry,
    ← N.sbdry_ofTuples]
  simp [N.ofTuples_single, push_single, ContinuousMap.comp_assoc]

/-- **The matrices of translations compose up to local homotopy**, off the top degree. -/
theorem exists_transport_mul_transport (hε : 0 < ε) (a b : G) :
    ∃ H E, IsShiftLocal (idxPos N m) (a * b) (8 * ε) H ∧
      IsSupportedIn (fun i : Idx N m => (i.1 : ℕ) = m + 1) E ∧
      transport N m (translation a⁻¹) * transport N m (translation b⁻¹) -
          transport N m (translation (a * b)⁻¹) =
        coboundary N m * H + H * coboundary N m + E := by
  classical
  set f := translation (X := X) a⁻¹ with hf
  set f' := translation (X := X) b⁻¹ with hf'
  let KF : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ :=
    fun k l => (upFam N (fun q => (opBlock (transportHomotopy N f f' q))ᵀ) l k)ᵀ
  let EF : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ := diagFam N fun l =>
    if l = m + 1 then opBlock (transportHomotopy N f f' l) * opBlock (N.tupleBdry l) else 0
  refine ⟨assemble N m KF, assemble N m EF, ?_, ?_, ?_⟩
  · rintro ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩ h
    simp only [assemble, Matrix.of_apply, KF, Matrix.transpose_apply] at h
    by_cases hkl : l = k + 1
    · subst hkl
      rw [upFam_self, Matrix.transpose_apply] at h
      have hw := mem_support_of_opBlock h
      simp only [transportHomotopy, LinearMap.comp_apply, N.ofTuples_single, push_single] at hw
      obtain ⟨τ, hτ, hwτ⟩ := Finset.mem_biUnion.1
        (support_apply_subset (N.toTuples (k + 1) ∘ₗ push f' (k + 1)) _ hw)
      have hd : ∀ t u, dist ((f.comp (N.realise v.1)) t) ((f.comp (N.realise v.1)) u) ≤ 2 * ε :=
        fun t u => (dist_smul a⁻¹ _ _).trans_le
          (dist_le_of_isSmall (N.isSmall_realise (le_refl (2 * ε)) v) t u)
      obtain ⟨h1, h2⟩ := N.dist_le_of_mem_retractionHomotopy hε hd hτ
      have h3 := dist_le_of_mem_toTuples_translation N b⁻¹ h1 hwτ
      have e1 : simplexPos (f.comp (N.realise v.1)) = a⁻¹ • N.tuplePos v := by
        show translation (X := X) a⁻¹ (N.realise v.1 (vertices k 0)) = _
        rw [N.realise_vertex v.2]
        rfl
      rw [e1, ← dist_smul b⁻¹, ← mul_smul] at h2
      show dist (N.tuplePos v) ((a * b) • N.tuplePos w) ≤ 8 * ε
      rw [dist_smul_inv, show (a * b)⁻¹ = b⁻¹ * a⁻¹ from _root_.mul_inv_rev a b]
      linarith [dist_triangle ((b⁻¹ * a⁻¹) • N.tuplePos v) (b⁻¹ • simplexPos τ) (N.tuplePos w)]
    · simp [upFam_of_ne _ hkl] at h
  · rintro ⟨⟨k, hk⟩, v⟩ ⟨⟨l, hl⟩, w⟩ h
    simp only [assemble, Matrix.of_apply, EF] at h
    by_cases hkl : k = l
    · subst hkl
      rw [diagFam_self] at h
      by_cases hkm : k = m + 1
      · exact ⟨hkm, hkm⟩
      · simp [hkm] at h
    · simp [diagFam_of_ne _ hkl] at h
  rw [show translation (a * b)⁻¹ = f'.comp f by
      rw [hf, hf', translation_comp, _root_.mul_inv_rev],
    coboundary, transport, transport, transport, diagFam_mul, assemble_sub, upFam_mul, mul_upFam,
    assemble_add, assemble_add]
  refine assemble_congr fun k l hk hl => ?_
  simp only [Pi.add_apply, Pi.sub_apply]
  by_cases hkl : k = l
  swap
  · rw [diagFam_of_ne _ hkl, Matrix.mul_zero, show EF k l = 0 from diagFam_of_ne _ hkl,
      diagFam_of_ne _ hkl, sub_zero, add_zero]
    have e2 : KF k (l + 1) = 0 := by
      simp only [KF]
      rw [upFam_of_ne _ (by omega), Matrix.transpose_zero]
    cases k with
    | zero => simp [e2]
    | succ q =>
      have e1 : KF q l = 0 := by
        simp only [KF]
        rw [upFam_of_ne _ (by omega), Matrix.transpose_zero]
      simp [e1, e2]
  subst hkl
  have eK : ∀ q, KF q (q + 1) = opBlock (transportHomotopy N f f' q) := fun q => by
    simp only [KF]
    rw [upFam_self, Matrix.transpose_transpose]
  simp only [diagFam_self, EF]
  cases k with
  | zero =>
    rw [opBlock_transport_zero, add_sub_cancel_left, if_pos (by omega), eK, if_neg (by omega),
      add_zero]
    exact (zero_add _).symm
  | succ j =>
    rw [opBlock_transport_succ, add_sub_cancel_left]
    dsimp only
    rw [eK]
    by_cases hj : j + 1 = m + 1
    · rw [if_neg (by omega), if_pos hj, add_zero]
      exact add_comm _ _
    · rw [if_pos (by omega), if_neg hj, add_zero, eK]
      abel

end FarTopology.CG

end

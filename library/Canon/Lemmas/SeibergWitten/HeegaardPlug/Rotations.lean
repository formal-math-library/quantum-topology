/-
Rotations of positive frames of a three-manifold.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Turn
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameMetric

/-!
# Rotations of frames

Two positive frames of an oriented three-manifold have the same lengths if and only if they differ
by a field of rotations.  Every rotation is the end of a smooth path of rotations that begins at the
identity, so rotations over small pieces of the manifold extend to the whole of it.

## Main definitions

* `SeibergWitten.HeegaardPlug.IsRotation`: rotations of three-space.
* `SeibergWitten.HeegaardPlug.rotationLift`: the quaternion of a rotation, up to a factor.

## Main results

* `SeibergWitten.HeegaardPlug.IsRotation.exists_path`: paths of rotations.
* `SeibergWitten.HeegaardPlug.exists_isRotation_of_disjoint`: rotations on disjoint pieces.
* `SeibergWitten.HeegaardPlug.IsPositiveFrame.rotate`: turned frames have the same lengths.
* `SeibergWitten.HeegaardPlug.IsPositiveFrame.isRotation_of_basis`: positive frames with the same
  lengths are turned frames.
-/

open Manifold Matrix Module Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The matrix `A` is a rotation of three-space. -/
def IsRotation (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop := A * Aᵀ = 1 ∧ A.det = 1

theorem isRotation_one : IsRotation 1 := by simp [IsRotation]

variable {A B : Matrix (Fin 3) (Fin 3) ℝ}

theorem IsRotation.mul (hA : IsRotation A) (hB : IsRotation B) : IsRotation (A * B) := by
  refine ⟨?_, by rw [det_mul, hA.2, hB.2, one_mul]⟩
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc B, hB.1, Matrix.one_mul, hA.1]

theorem IsRotation.transpose (hA : IsRotation A) : IsRotation Aᵀ :=
  ⟨by rw [transpose_transpose, mul_eq_one_comm.1 hA.1], by rw [det_transpose, hA.2]⟩

/-- Rotations are conjugations by unit quaternions. -/
theorem IsRotation.exists_unit (hA : IsRotation A) : ∃ q : ℍ[ℝ], 0 ≤ q.re ∧ ‖q‖ = 1 ∧
    ∀ k, imVec (q * imQ (Pi.single k 1) * star q) = A k := by
  have h1 (i j : Fin 3) : A i ⬝ᵥ A j = if i = j then 1 else 0 := by
    rw [← Matrix.one_apply, ← hA.1]
    rfl
  obtain ⟨g, -, hg1, hg⟩ := exists_unit_of_orthonormal (f := fun k _ => A k)
    (fun k => contDiff_const) (fun t => by simp [h1]) (fun t => by simp [h1])
    (fun t => by simp [h1]) fun _ => row_eq_cross_of_rotation hA.1 hA.2 2
  rcases le_total 0 (g 0).re with h | h
  · exact ⟨g 0, h, hg1 0, fun k => hg k 0⟩
  · exact ⟨-g 0, by simpa using h, by rw [norm_neg, hg1], fun k => by simpa using hg k 0⟩

/-- A multiple of the unit quaternion of a rotation. -/
def rotationLift (A : Matrix (Fin 3) (Fin 3) ℝ) : ℍ[ℝ] :=
  ⟨1 + A.trace, A 1 2 - A 2 1, A 2 0 - A 0 2, A 0 1 - A 1 0⟩

/-- **The unit quaternion of a rotation** by less than half a turn. -/
theorem IsRotation.exists_smul_rotationLift (hA : IsRotation A) (h : 0 < 1 + A.trace) :
    rotationLift A ≠ 0 ∧ ∀ k, imVec (‖rotationLift A‖⁻¹ • rotationLift A * imQ (Pi.single k 1) *
      star (‖rotationLift A‖⁻¹ • rotationLift A)) = A k := by
  obtain ⟨q, hq0, hq1, hq⟩ := hA.exists_unit
  have h1 : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq1, one_mul]
  have h2 : rotationLift A = (4 * q.re) • q := by
    have e (i j : Fin 3) := congrFun (hq i) j
    have e00 := e 0 0
    have e11 := e 1 1
    have e22 := e 2 2
    have e01 := e 0 1
    have e10 := e 1 0
    have e02 := e 0 2
    have e20 := e 2 0
    have e12 := e 1 2
    have e21 := e 2 1
    simp [imVec, imQ_re, imQ_imI, imQ_imJ, imQ_imK] at e00 e11 e22 e01 e10 e02 e20 e12 e21
    ext <;> simp [rotationLift, Matrix.trace, Fin.sum_univ_three]
    · linear_combination -e00 - e11 - e22 - h1
    · linear_combination e21 - e12
    · linear_combination e02 - e20
    · linear_combination e10 - e01
  have h3 : 1 + A.trace = 4 * q.re ^ 2 := by
    have h3 := congrArg QuaternionAlgebra.re h2
    simp [rotationLift] at h3
    linarith
  have h4 : 0 < q.re := by
    refine lt_of_le_of_ne hq0 fun h4 => ?_
    rw [h3, ← h4] at h
    norm_num at h
  have h5 : ‖rotationLift A‖⁻¹ • rotationLift A = q := by
    rw [h2, norm_smul, hq1, mul_one, Real.norm_of_nonneg (by positivity), inv_smul_smul₀]
    positivity
  refine ⟨?_, by rw [h5]; exact hq⟩
  rw [h2]
  exact smul_ne_zero (by positivity) (norm_ne_zero_iff.1 (by rw [hq1]; exact one_ne_zero))

/-- **A smooth path of rotations** from the identity to a given one. -/
theorem IsRotation.exists_path (hA : IsRotation A) :
    ∃ γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, ContDiff ℝ ∞ fun t => γ t i j) ∧
      (∀ t, IsRotation (γ t)) ∧ γ 0 = 1 ∧ γ 1 = A := by
  obtain ⟨q, hq0, hq1, hq⟩ := hA.exists_unit
  let w (t : ℝ) : ℍ[ℝ] := (1 - t) • 1 + t • q
  have hw (t : ℝ) : w t ≠ 0 := by
    intro h
    have h2 : (1 - t) + t * q.re = 0 := by simpa [w] using congrArg QuaternionAlgebra.re h
    have h3 : t * q.imI = 0 := by simpa [w] using congrArg QuaternionAlgebra.imI h
    have h4 : t * q.imJ = 0 := by simpa [w] using congrArg QuaternionAlgebra.imJ h
    have h5 : t * q.imK = 0 := by simpa [w] using congrArg QuaternionAlgebra.imK h
    have h6 : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
      rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hq1, one_mul]
    have h7 : t ^ 2 = (t * q.re) ^ 2 := by
      linear_combination (-t ^ 2) * h6 + t * q.imI * h3 + t * q.imJ * h4 + t * q.imK * h5
    have h8 : t = 1 / 2 := by
      have h9 : t * q.re = t - 1 := by linarith
      rw [h9] at h7
      linarith
    subst h8
    linarith
  let u (t : ℝ) : ℍ[ℝ] := ‖w t‖⁻¹ • w t
  have hws : ContDiff ℝ ∞ w := by fun_prop
  have hu : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.2 fun t =>
    ((hws.contDiffAt.norm ℝ (hw t)).inv (norm_ne_zero_iff.2 (hw t))).smul hws.contDiffAt
  have hu1 (t : ℝ) : ‖u t‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw t))]
  refine ⟨fun t => of fun k => imVec (u t * imQ (Pi.single k 1) * star (u t)), fun i j => ?_,
    fun t => EmbeddedContact.Flat.mul_transpose_of_norm_eq_one (hu1 t), ?_, ?_⟩
  · exact contDiff_pi.1 (imVecCLM.contDiff.comp ((contDiff_id.mul contDiff_const).mul
      starQuaternionCLM.contDiff |>.comp hu)) j
  · have h2 : u 0 = 1 := by simp [u, w]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h2, imVec, imQ_imI, imQ_imJ, imQ_imK]
  · have h2 : u 1 = q := by simp [u, w, hq1]
    ext i j
    simp only [h2, of_apply, hq]

/-- A function on a chart with compact support is a function on the manifold. -/
theorem IsSmoothChart.exists_contMDiff {E H E' H' A B V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace A]
    [ChartedSpace H A] [TopologicalSpace B] [ChartedSpace H' B] [T2Space B]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {f : OpenPartialHomeomorph A B}
    (hf : IsSmoothChart I I' f) {g : A → V} (hg : ContMDiffOn I 𝓘(ℝ, V) ∞ g f.source) {K : Set A}
    (hK : IsCompact K) (hKs : K ⊆ f.source) (h0 : ∀ p ∈ f.source \ K, g p = 0) :
    ∃ F : B → V, ContMDiff I' 𝓘(ℝ, V) ∞ F ∧ (∀ p ∈ f.source, F (f p) = g p) ∧
      ∀ x ∉ f '' K, F x = 0 := by
  classical
  let F (x : B) : V := if x ∈ f.target then g (f.symm x) else 0
  have hF (p : A) (hp : p ∈ f.source) : F (f p) = g p := by
    simp only [F, if_pos (f.map_source hp), f.left_inv hp]
  have hF0 (x : B) (hx : x ∉ f '' K) : F x = 0 := by
    by_cases hx' : x ∈ f.target
    · exact (if_pos hx').trans (h0 _ ⟨f.map_target hx', fun h => hx ⟨_, h, f.right_inv hx'⟩⟩)
    · exact if_neg hx'
  refine ⟨F, fun x => ?_, hF, hF0⟩
  by_cases hx : x ∈ f.target
  · refine ((hg.comp hf.contMDiffOn_symm fun y hy => f.map_target hy).contMDiffAt
      (f.open_target.mem_nhds hx)).congr_of_eventuallyEq ?_
    filter_upwards [f.open_target.mem_nhds hx] with y hy
    exact if_pos hy
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    have hc := (hK.image_of_continuousOn (f.continuousOn.mono hKs)).isClosed.isOpen_compl
    filter_upwards [hc.mem_nhds fun ⟨p, hp, hpx⟩ => hx (hpx ▸ f.map_source (hKs hp))] with y hy
    exact hF0 y hy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Rotations on disjoint pieces of a manifold. -/
theorem exists_isRotation_of_disjoint {κ : Type*} [Finite κ] {F : κ → M → Fin 3 → Fin 3 → ℝ}
    (hF : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ (F i)) {Z : κ → Set M}
    (hZ : Pairwise fun i j => Disjoint (Z i) (Z j)) (h0 : ∀ i, ∀ x ∉ Z i, F i x = 0)
    (h : ∀ i, ∀ x ∈ Z i, IsRotation (1 + of (F i x))) :
    ∃ R : M → Matrix (Fin 3) (Fin 3) ℝ, (∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => R x i j) ∧
      (∀ x, IsRotation (R x)) ∧ (∀ i, ∀ x ∈ Z i, R x = 1 + of (F i x)) ∧
      ∀ x, (∀ i, x ∉ Z i) → R x = 1 := by
  have := Fintype.ofFinite κ
  let R (x : M) : Matrix (Fin 3) (Fin 3) ℝ := 1 + of (∑ i, F i x)
  have h1 (i : κ) (x : M) (hx : x ∈ Z i) : R x = 1 + of (F i x) := by
    simp only [R]
    rw [Finset.sum_eq_single i]
    · exact fun j _ hj => h0 j x fun hx' => (hZ hj).le_bot ⟨hx', hx⟩
    · exact fun hi => absurd (Finset.mem_univ i) hi
  have h2 (x : M) (hx : ∀ i, x ∉ Z i) : R x = 1 := by
    simp only [R, Finset.sum_eq_zero fun i _ => h0 i x (hx i)]
    exact add_zero 1
  refine ⟨R, fun i j => ?_, fun x => ?_, h1, h2⟩
  · have h3 := contMDiff_pi_space.1 (contMDiff_pi_space.1
      (contMDiff_finsetSum (f := F) fun k (_ : k ∈ Finset.univ) => hF k) i) j
    exact contMDiff_const.add (by simpa using h3)
  · by_cases hx : ∃ i, x ∈ Z i
    · obtain ⟨i, hi⟩ := hx
      exact (h1 i x hi).symm ▸ h i x hi
    · exact (h2 x fun i hi => hx ⟨i, hi⟩).symm ▸ isRotation_one

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- Rotations of a positive frame are positive frames with the same lengths. -/
theorem IsPositiveFrame.rotate (he : IsPositiveFrame o e) {R : M → Matrix (Fin 3) (Fin 3) ℝ}
    (hR : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => R x i j) (h : ∀ x, IsRotation (R x)) :
    IsPositiveFrame o (fun i x => ∑ j, R x i j • e j x) ∧
      ∀ x, HasSameLengths (fun i x => ∑ j, R x i j • e j x) e x := by
  have he' := isLocalFrameOn_sum_smul he.isFrame hR fun x => (h x).2.symm ▸ isUnit_one
  have h1 (x : M) : frameMatrix he.isFrame (fun i x => ∑ j, R x i j • e j x) x = R x :=
    frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => rfl
  have h2 (x : M) : frameMatrix he.isFrame e x = 1 :=
    frameMatrix_eq_of_forall_eq_sum_smul he.isFrame fun i => by simp [Matrix.one_apply]
  refine ⟨⟨he', fun x => ?_⟩, fun x => ?_⟩
  · refine (orientation_eq_of_det_frameMatrix_pos _ he.isFrame he' ?_).trans (he.orientation x)
    rw [h1, (h x).2]
    exact one_pos
  · refine (hasSameLengths_iff he.isFrame ?_ ?_).2 ?_
    · rw [h1, (h x).2]
      exact one_ne_zero
    · rw [h2, det_one]
      exact one_ne_zero
    · rw [h1, h2, mul_eq_one_comm.1 (h x).1, transpose_one, Matrix.one_mul]

/-- The matrix of a positive basis in a positive frame with the same lengths is a rotation. -/
theorem IsPositiveFrame.isRotation_of_basis (he : IsPositiveFrame o e) {x : M}
    {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (hc : 0 < c)
    (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x))
    (hv : (v.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hA : ∀ k, c • v k = ∑ j, A k j • e j x) (hl : ∀ a, (Aᵀ *ᵥ a) ⬝ᵥ (Aᵀ *ᵥ a) = a ⬝ᵥ a) :
    IsRotation A := by
  set b := he.isFrame.toBasisAt (mem_univ x) with hb
  have h1 : 0 < b.det v := by
    have h2 := (Basis.orientation_eq_iff_det_pos _ _).1 ((he.orientation x).trans hv.symm)
    rw [Basis.det_reindex] at h2
    refine h2.trans_eq (congrArg b.det (funext fun k => ?_))
    simp
  have h2 : A = c • (b.toMatrix v)ᵀ := by
    ext k j
    have h3 := congrArg (fun u => b.repr u j) (hA k)
    have h4 := b.repr_sum_self (A k)
    simp only [hb, IsLocalFrameOn.toBasisAt_coe] at h3 h4
    rw [h4] at h3
    rw [Matrix.smul_apply, transpose_apply, Basis.toMatrix_apply]
    simpa using h3.symm
  have h3 : 0 < A.det := by
    rw [h2, det_smul, det_transpose, ← Basis.det_apply]
    positivity
  have h4 : Aᵀ * A = 1 := by
    have h5 := (forall_dotProduct_self_iff h3.ne' (B := 1) (by simp)).1 fun a b hab => by
      rw [← hl a, hab, transpose_one, one_mulVec]
    rwa [transpose_one, Matrix.one_mul] at h5
  refine ⟨mul_eq_one_comm.1 h4, ?_⟩
  have h5 := congrArg det h4
  rw [det_mul, det_transpose, det_one, ← sq] at h5
  exact (pow_eq_one_iff_of_nonneg h3.le two_ne_zero).1 h5

end SeibergWitten.HeegaardPlug

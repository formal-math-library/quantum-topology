/-
The two kinds of paths along the edges of a decorated triangle.
-/
import Canon.Lemmas.Ptolemy.GenericConnected
import Canon.Lemmas.Ptolemy.Hexagon.Family
import Canon.Lemmas.Ptolemy.Hexagon.Model

/-!
# Edge paths

A long edge is followed by a fixed path to the signed antidiagonal times the exponential of a
segment of diagonal matrices; in two directions in which the parameter of the path is constant
its logarithmic derivatives commute. A short edge is followed by the straight segment between
two representatives of a coset, whose transition to either end is unitriangular, so its
logarithmic derivatives are strictly triangular.

## Main definitions

* `Ptolemy.sideLog`, `Ptolemy.longSeg`, `Ptolemy.straightSeg`.

## Main results

* `Ptolemy.contDiff_longSeg`, `Ptolemy.longSeg_one`, `Ptolemy.commute_rightD_longSeg`.
* `Ptolemy.rightD_apply_eq_zero`, `Ptolemy.traceCLM_commutator_eq_zero`.
-/

noncomputable section

open Matrix Finset
open scoped ContDiff Matrix.Norms.L2Operator

namespace Ptolemy

variable {n : ℕ}

/-! ### Long edges -/

/-- A matrix of determinant one is joined to the identity by a smooth path of such matrices. -/
theorem exists_contDiff_path_det_one {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.det = 1) :
    ∃ J : ℝ → Matrix (Fin n) (Fin n) ℂ, (∀ r c, ContDiff ℝ ∞ fun u => J u r c) ∧
      (∀ u, (J u).det = 1) ∧ J 0 = 1 ∧ J 1 = M := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · exact ⟨fun _ => 1, fun _ _ => contDiff_const, fun _ => det_one, rfl, Subsingleton.elim _ _⟩
  have : NeZero n := ⟨hn⟩
  let P : Matrix (Fin n) (Fin n) (Polynomial ℂ) := Matrix.of fun r c =>
    Polynomial.C ((1 : Matrix (Fin n) (Fin n) ℂ) r c) +
      Polynomial.X * Polynomial.C (M r c - (1 : Matrix (Fin n) (Fin n) ℂ) r c)
  let Q : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z => 1 + z • (M - 1)
  have hp : ∀ z, P.det.eval z = (Q z).det := fun z => by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1
    ext r c
    simp [P, Q]
  have hp0 : P.det.eval 0 ≠ 0 := by simp [hp, Q]
  have hp1 : P.det.eval 1 ≠ 0 := by simp [hp, Q, hM]
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset
    (P.det.roots.toFinset.image fun r => r.im / (r.re * (1 - r.re)))
  let z : ℝ → ℂ := fun u => u + (s * (u * (1 - u)) : ℝ) * Complex.I
  have hz : ∀ u, (Q (z u)).det ≠ 0 := fun u hu => by
    rw [← hp] at hu
    have hre : (z u).re = u := by simp [z]
    have him : (z u).im = s * (u * (1 - u)) := by simp [z]
    by_cases hu01 : u * (1 - u) = 0
    · rcases mul_eq_zero.1 hu01 with h | h
      · exact hp0 (by simpa [z, h] using hu)
      · exact hp1 (by simpa [z, show u = 1 by linarith] using hu)
    · refine hs (Finset.mem_image.2 ⟨z u, Multiset.mem_toFinset.2
        ((Polynomial.mem_roots fun h => hp0 (by simp [h])).2 hu), ?_⟩)
      rw [hre, him, mul_div_assoc, div_self hu01, mul_one]
  have hzc : ContDiff ℝ ∞ z :=
    Complex.ofRealCLM.contDiff.add (ContDiff.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.mul (contDiff_const.sub contDiff_id)))) contDiff_const)
  have hQc : ∀ r c, ContDiff ℝ ∞ fun u => Q (z u) r c := fun r c => by
    simpa [Q] using contDiff_const.add (hzc.mul contDiff_const)
  have hend : ∀ u, (Q (z u)).det = 1 → scaleCols (detFactor (Q (z u))) (Q (z u)) = Q (z u) := by
    intro u hu
    ext r c
    simp [scaleCols, detFactor, hu]
  have e0 : Q (z 0) = 1 := by simp [Q, z]
  have e1 : Q (z 1) = M := by simp [Q, z]
  refine ⟨fun u => scaleCols (detFactor (Q (z u))) (Q (z u)), fun r c => ?_,
    fun u => det_scaleCols_detFactor (hz u), ?_, ?_⟩
  · simp only [scaleCols, detFactor, of_apply]
    refine ContDiff.mul ?_ (hQc r c)
    split_ifs
    · exact (contDiff_det hQc).inv hz
    · exact contDiff_const
  · exact (hend 0 (by rw [e0, det_one])).trans e0
  · exact (hend 1 (by rw [e1, hM])).trans e1

/-- The signed antidiagonal has determinant one. -/
lemma det_antiDiag_neg_one_pow : (antiDiag fun k : Fin n => (-1 : ℂ) ^ (k : ℕ)).det = 1 := by
  have e : sideRatio (0 : FaceIndex n → ℂ) 0 1 = fun k : Fin n => (-1 : ℂ) ^ (k : ℕ) := by
    funext k; simp [sideRatio, faceLog]
  have h := det_faceFrame (0 : FaceIndex n → ℂ) 1 0
  rwa [faceFrame_swap _ (by decide : (0 : Fin 3) < 1), faceFrame_zero_one, Matrix.one_mul, e] at h

/-- The fixed path to the signed antidiagonal. -/
def flipPath (n : ℕ) : ℝ → Matrix (Fin n) (Fin n) ℂ :=
  (exists_contDiff_path_det_one (det_antiDiag_neg_one_pow (n := n))).choose

lemma contDiff_flipPath (r c : Fin n) : ContDiff ℝ ∞ fun u => flipPath n u r c :=
  (exists_contDiff_path_det_one det_antiDiag_neg_one_pow).choose_spec.1 r c

lemma det_flipPath (u : ℝ) : (flipPath n u).det = 1 :=
  (exists_contDiff_path_det_one det_antiDiag_neg_one_pow).choose_spec.2.1 u

lemma flipPath_zero : flipPath n 0 = 1 :=
  (exists_contDiff_path_det_one det_antiDiag_neg_one_pow).choose_spec.2.2.1

lemma flipPath_one : flipPath n 1 = antiDiag fun k : Fin n => (-1 : ℂ) ^ (k : ℕ) :=
  (exists_contDiff_path_det_one det_antiDiag_neg_one_pow).choose_spec.2.2.2

/-- The path along a long edge with logarithms `l` of the ratios. -/
def longSeg (n : ℕ) (l : Fin n → ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  flipPath n t * diagonal fun k => Complex.exp (t * l k)

lemma longSeg_zero (l : Fin n → ℂ) : longSeg n l 0 = 1 := by
  simp [longSeg, flipPath_zero]

lemma det_longSeg (l : Fin n → ℂ) (hl : ∑ k, l k = 0) (t : ℝ) : (longSeg n l t).det = 1 := by
  rw [longSeg, det_mul, det_flipPath, det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum, hl]
  simp

lemma contDiff_longSeg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : E → Fin n → ℂ} {T : E → ℝ} (hL : ContDiff ℝ ∞ L) (hT : ContDiff ℝ ∞ T) (r c : Fin n) :
    ContDiff ℝ ∞ fun x => longSeg n (L x) (T x) r c := by
  simp only [longSeg, mul_diagonal]
  exact ((contDiff_flipPath r c).comp hT).mul
    ((Complex.ofRealCLM.contDiff.comp hT).mul (contDiff_pi.1 hL c)).cexp

/-- The logarithms of the ratios on the side from `i` to `j`. -/
def sideLog (l : FaceIndex n → ℂ) (i j : Fin 3) (k : Fin n) : ℂ :=
  faceLog l (Pi.single i (n - k - 1) + Pi.single j ((k : ℕ) + 1)) -
    faceLog l (Pi.single i (n - k) + Pi.single j (k : ℕ))

lemma contDiff_sideLog (i j : Fin 3) :
    ContDiff ℝ ∞ fun l : FaceIndex n → ℂ => sideLog l i j :=
  contDiff_pi.2 fun _ => (contDiff_faceLog _).sub (contDiff_faceLog _)

lemma sum_sideLog (l : FaceIndex n → ℂ) (i j : Fin 3) : ∑ k, sideLog l i j k = 0 := by
  let f : ℕ → ℂ := fun k => faceLog l (Pi.single i (n - k) + Pi.single j k)
  have : ∑ k, sideLog l i j k = ∑ k ∈ Finset.range n, (f (k + 1) - f k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by simp only [sideLog, f, Nat.sub_sub]
  rw [this, Finset.sum_range_sub]
  simp [f, faceLog_single]

/-- The long edge ends at the antidiagonal of the ratios. -/
theorem longSeg_one (l : FaceIndex n → ℂ) (i j : Fin 3) :
    longSeg n (sideLog l i j) 1 = antiDiag (sideRatio l i j) := by
  ext r c
  rw [longSeg, flipPath_one, mul_diagonal, antiDiag, antiDiag, submatrix_apply, submatrix_apply,
    diagonal_apply, diagonal_apply, id_eq]
  split_ifs with h
  · simp [sideLog, sideRatio, h]
  · exact zero_mul _

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma fderiv_entry {F : E → Matrix (Fin n) (Fin n) ℂ} {x : E} (hF : DifferentiableAt ℝ F x)
    (v : E) (a b : Fin n) : fderiv ℝ F x v a b = fderiv ℝ (fun y => F y a b) x v := by
  let e : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)
  have h : fderiv ℝ (e ∘ F) x = e.comp (fderiv ℝ F x) := by
    rw [fderiv_comp x e.differentiableAt hF, e.fderiv]
  simpa [e, Function.comp_def] using (DFunLike.congr_fun h v).symm

/-- Along a long edge, in a direction in which the parameter is constant, the left logarithmic
derivative is diagonal. -/
lemma fderiv_longSeg {L : E → Fin n → ℂ} {T : E → ℝ} (hL : ContDiff ℝ ∞ L)
    (hT : ContDiff ℝ ∞ T) {x u : E} (hu : fderiv ℝ T x u = 0) :
    fderiv ℝ (fun y => longSeg n (L y) (T y)) x u = longSeg n (L x) (T x) *
      diagonal fun k => (T x : ℂ) * fderiv ℝ (fun y => L y k) x u := by
  have hdiff := ((Family.contDiff_of_entries (contDiff_longSeg hL hT)).differentiable
    (by simp)).differentiableAt (x := x)
  ext a b
  rw [fderiv_entry hdiff, mul_diagonal]
  simp only [longSeg, mul_diagonal]
  have hTd : DifferentiableAt ℝ T x := (hT.differentiable (by simp)).differentiableAt
  have hLd : DifferentiableAt ℝ (fun y => L y b) x :=
    ((contDiff_pi.1 hL b).differentiable (by simp)).differentiableAt
  have hJ : DifferentiableAt ℝ (fun s => flipPath n s a b) (T x) :=
    ((contDiff_flipPath a b).differentiable (by simp)).differentiableAt
  have hTc : DifferentiableAt ℝ (fun y => (T y : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x hTd
  have h₁ : fderiv ℝ (fun y => flipPath n (T y) a b) x u = 0 := by
    rw [show (fun y => flipPath n (T y) a b) = (fun s => flipPath n s a b) ∘ T from rfl,
      fderiv_comp x hJ hTd, ContinuousLinearMap.comp_apply, hu, map_zero]
  have h₂ : fderiv ℝ (fun y => (T y : ℂ)) x u = 0 := by
    rw [show (fun y => (T y : ℂ)) = Complex.ofRealCLM ∘ T from rfl,
      fderiv_comp x Complex.ofRealCLM.differentiableAt hTd, ContinuousLinearMap.comp_apply, hu,
      map_zero]
  have hJT : DifferentiableAt ℝ (fun y => flipPath n (T y) a b) x := hJ.comp x hTd
  rw [fderiv_fun_mul hJT (hTc.fun_mul hLd).cexp, ((hTc.fun_mul hLd).hasFDerivAt.cexp).fderiv,
    fderiv_fun_mul hTc hLd]
  simp [h₁, h₂]
  ring

/-- In two directions in which the parameter is constant the logarithmic derivatives of a long
edge commute. -/
theorem commute_rightD_longSeg {L : E → Fin n → ℂ} {T : E → ℝ} (hL : ContDiff ℝ ∞ L)
    (hT : ContDiff ℝ ∞ T) {g' : E → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ y, longSeg n (L y) (T y) * g' y = 1) {x u s : E} (hu : fderiv ℝ T x u = 0)
    (hs : fderiv ℝ T x s = 0) :
    Cubic.rightD (fun y => longSeg n (L y) (T y)) g' u x *
        Cubic.rightD (fun y => longSeg n (L y) (T y)) g' s x -
      Cubic.rightD (fun y => longSeg n (L y) (T y)) g' s x *
        Cubic.rightD (fun y => longSeg n (L y) (T y)) g' u x = 0 := by
  have hinv : g' x * longSeg n (L x) (T x) = 1 := mul_eq_one_comm.1 (hg x)
  simp only [Cubic.rightD, fderiv_longSeg hL hT hu, fderiv_longSeg hL hT hs]
  generalize longSeg n (L x) (T x) = g at hinv ⊢
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (g' x) g, hinv, Matrix.one_mul, ← Matrix.mul_assoc (g' x) g, hinv,
    Matrix.one_mul]
  simp only [← Matrix.mul_assoc, sub_eq_zero]
  simp only [Matrix.mul_assoc g, diagonal_mul_diagonal, mul_comm]

end Derivatives

/-! ### Short edges -/

/-- The straight segment between two matrices. -/
def straightSeg (A B : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((1 : ℂ) - t) • A + (t : ℂ) • B

variable {A B : Matrix (Fin n) (Fin n) ℂ}

lemma straightSeg_zero (A B : Matrix (Fin n) (Fin n) ℂ) : straightSeg A B 0 = A := by
  simp [straightSeg]

lemma straightSeg_one (A B : Matrix (Fin n) (Fin n) ℂ) : straightSeg A B 1 = B := by
  simp [straightSeg]

lemma inv_mul_straightSeg (hA : IsUnit A.det) (B : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    A⁻¹ * straightSeg A B t = 1 + (t : ℂ) • (A⁻¹ * B - 1) := by
  rw [straightSeg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, nonsing_inv_mul _ hA,
    smul_sub, sub_smul, one_smul]
  abel

/-- The transition from an end to the segment is unitriangular. -/
lemma isUnitriangular_inv_mul_straightSeg (hA : IsUnit A.det) (h : Jet.SameCoset A B) (t : ℝ) :
    Jet.IsUnitriangular (A⁻¹ * straightSeg A B t) := by
  obtain ⟨U, hU, rfl⟩ := h
  rw [inv_mul_straightSeg hA, nonsing_inv_mul_cancel_left _ _ hA]
  refine ⟨fun r c hrc => ?_, fun r => ?_⟩
  · have h' : r ≠ c := fun e => lt_irrefl (id c) (e ▸ hrc)
    simp [hU.1 hrc, one_apply_ne h']
  · simp [hU.2 r]

lemma sameCoset_straightSeg (hA : IsUnit A.det) (h : Jet.SameCoset A B) (t : ℝ) :
    Jet.SameCoset A (straightSeg A B t) :=
  ⟨_, isUnitriangular_inv_mul_straightSeg hA h t, by rw [mul_nonsing_inv_cancel_left _ _ hA]⟩

lemma det_straightSeg (hA : IsUnit A.det) (h : Jet.SameCoset A B) (t : ℝ) :
    (straightSeg A B t).det = A.det := by
  obtain ⟨U, hU, e⟩ := sameCoset_straightSeg hA h t
  rw [e, det_mul, hU.det_eq_one, mul_one]

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma contDiff_straightSeg {A B : E → Matrix (Fin n) (Fin n) ℂ} {T : E → ℝ}
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hT : ContDiff ℝ ∞ T) :
    ContDiff ℝ ∞ fun x => straightSeg (A x) (B x) (T x) := by
  have hc : ContDiff ℝ ∞ fun x => (T x : ℂ) := Complex.ofRealCLM.contDiff.comp hT
  exact ((contDiff_const.sub hc).smul hA).add (hc.smul hB)

variable {γ γ' : E → Matrix (Fin n) (Fin n) ℂ}

/-- A family of unitriangular matrices has strictly triangular logarithmic derivatives. -/
theorem rightD_apply_eq_zero (hγ : ∀ y, Jet.IsUnitriangular (γ y)) {x : E}
    (hd : DifferentiableAt ℝ γ x) (h : γ x * γ' x = 1) (v : E) {i j : Fin n} (hij : j ≤ i) :
    Cubic.rightD γ γ' v x i j = 0 := by
  have hγ' : Jet.IsUnitriangular (γ' x) := by
    rw [← Matrix.inv_eq_right_inv h]
    exact (hγ x).inv
  rw [Cubic.rightD, mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k ≤ i
  · have e : (fun y => γ y i k) = fun _ => if k = i then (1 : ℂ) else 0 := funext fun y => by
      split_ifs with h
      · rw [h]; exact (hγ y).2 i
      · exact (hγ y).1 (lt_of_le_of_ne hk h)
    rw [fderiv_entry hd, e]
    simp
  · rw [hγ'.1 (lt_of_le_of_lt hij (not_le.1 hk)), mul_zero]

lemma traceCLM_mul_eq_zero {M N : Matrix (Fin n) (Fin n) ℂ} (hM : ∀ i j, j ≤ i → M i j = 0)
    (hN : ∀ i j, j ≤ i → N i j = 0) : Gauge.traceCLM n (M * N) = 0 := by
  rw [Gauge.traceCLM_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [diag_apply, mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt k i with h | h
  · rw [hM i k h, zero_mul]
  · rw [hN k i h.le, mul_zero]

lemma mul_apply_eq_zero {M N : Matrix (Fin n) (Fin n) ℂ} (hM : ∀ i j, j ≤ i → M i j = 0)
    (hN : ∀ i j, j ≤ i → N i j = 0) (i j : Fin n) (hij : j ≤ i) : (M * N) i j = 0 := by
  rw [mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt k i with h | h
  · rw [hM i k h, zero_mul]
  · rw [hN k j (hij.trans h.le), mul_zero]

/-- The cubic term of a family of unitriangular matrices vanishes. -/
theorem traceCLM_commutator_eq_zero (hγ : ∀ y, Jet.IsUnitriangular (γ y))
    (hp : Cubic.IsInversePair γ γ') (u s t x : E) :
    Gauge.traceCLM n (Cubic.rightD γ γ' t x * (Cubic.rightD γ γ' u x * Cubic.rightD γ γ' s x -
      Cubic.rightD γ γ' s x * Cubic.rightD γ γ' u x)) = 0 := by
  have h : ∀ v i j, j ≤ i → Cubic.rightD γ γ' v x i j = 0 := fun v _ _ hij =>
    rightD_apply_eq_zero hγ (hp.differentiableAt x) (hp.mul_inv x) v hij
  refine traceCLM_mul_eq_zero (h t) fun i j hij => ?_
  rw [Matrix.sub_apply, mul_apply_eq_zero (h u) (h s) i j hij,
    mul_apply_eq_zero (h s) (h u) i j hij,
    sub_zero]

end Derivatives

end Ptolemy

end

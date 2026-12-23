/-
The order of the rows of a Neumann–Zagier datum.
-/
import Canon.KnotResurgence.GaloisFamily
import Canon.KnotResurgence.TriangulationDatum

/-!
# The order of the rows of a Neumann–Zagier datum

The edges of a triangulation can be numbered in any order, which permutes the rows of the matrices
of a Neumann–Zagier datum.  An odd permutation changes the sign of the one-loop invariant and
nothing else: the perturbative series, the critical points and the families of expansions at them
stay the same.

## Main results

* `Supplements.NeumannZagierDatum.oneLoop_permuteRows`
* `Supplements.NeumannZagierDatum.perturbativeSeries_permuteRows`
* `Supplements.NeumannZagierDatum.isGaloisFamily_permuteRows_iff`
-/

noncomputable section

open Complex

open scoped Matrix

namespace Supplements.NeumannZagierDatum

open TuraevViro

variable {ι : Type*}

/-- The rows of the matrices of a triangulation may be listed in any order. -/
theorem hasNeumannZagierRows_submatrix {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}
    {tet : ι ≃ T.Tet} {L : T.CuspLoop} {A B : Matrix ι ι ℤ} {ν : ι → ℤ}
    (h : T.HasNeumannZagierRows tet L A B ν) (e : Equiv.Perm ι) :
    T.HasNeumannZagierRows tet L (A.submatrix e id) (B.submatrix e id) (ν ∘ e) := by
  obtain ⟨f, i₀, h⟩ := h
  refine ⟨e.trans f, e.symm i₀, fun i => ⟨fun hi => (h (e i)).1 fun h' => hi ?_,
    fun hi => (h (e i)).2 ?_⟩⟩
  · rw [← h', Equiv.symm_apply_apply]
  · rw [hi, Equiv.apply_symm_apply]

variable [Fintype ι] [DecidableEq ι] (e : Equiv.Perm ι) (D : NeumannZagierDatum ι)

/-- The datum with **its rows in another order**: the same triangulation, shapes and flattening,
with its edges numbered differently. -/
def permuteRows : NeumannZagierDatum ι where
  A := D.A.submatrix e id
  B := D.B.submatrix e id
  ν := D.ν ∘ e
  z := D.z
  f := D.f
  f'' := D.f''
  attached := by
    obtain ⟨M, hM, T, tet, L, hT, hL, h⟩ := D.attached
    exact ⟨M, hM, T, tet, L, hT, hL, hasNeumannZagierRows_submatrix h e⟩
  z_ne := D.z_ne
  equation i := D.equation (e i)
  flattening := funext fun i => congrFun D.flattening (e i)

/-- **The sign of the one-loop invariant** is that of the order of the rows. -/
theorem oneLoop_permuteRows :
    (permuteRows e D).oneLoop = ((Equiv.Perm.sign e : ℤ) : ℂ) * D.oneLoop := by
  have h : (D.A.submatrix e id).map (Int.cast : ℤ → ℂ) *
        Matrix.diagonal (fun j => 1 - 1 / D.z j) +
      (D.B.submatrix e id).map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => (D.z j)⁻¹) =
      (D.A.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => 1 - 1 / D.z j) +
        D.B.map (Int.cast : ℤ → ℂ) * Matrix.diagonal (fun j => (D.z j)⁻¹)).submatrix e id := by
    ext i j
    simp [Matrix.mul_diagonal]
  simp only [NeumannZagierDatum.oneLoop, permuteRows, h, Matrix.det_permute]
  ring

/-- The quadratic form `B⁻¹ A` does not depend on the order of the rows. -/
theorem quadraticMatrix_permuteRows : (permuteRows e D).quadraticMatrix = D.quadraticMatrix := by
  have h (M : Matrix ι ι ℤ) : (M.submatrix e id).map (Int.cast : ℤ → ℂ) =
      (M.map (Int.cast : ℤ → ℂ)).submatrix e (Equiv.refl ι) := rfl
  simp only [NeumannZagierDatum.quadraticMatrix, permuteRows, h, Matrix.inv_submatrix_equiv,
    Matrix.submatrix_mul_equiv]
  rfl

/-- The vector `B⁻¹ ν` does not depend on the order of the rows. -/
theorem inv_mulVec_permuteRows :
    ((permuteRows e D).B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ (fun i => ((permuteRows e D).ν i : ℂ)) =
      (D.B.map (Int.cast : ℤ → ℂ))⁻¹ *ᵥ fun i => (D.ν i : ℂ) := by
  have h : (permuteRows e D).B.map (Int.cast : ℤ → ℂ) =
      (D.B.map (Int.cast : ℤ → ℂ)).submatrix e (Equiv.refl ι) := rfl
  rw [h, Matrix.inv_submatrix_equiv, Matrix.submatrix_mulVec_equiv]
  refine congrArg₂ _ (congrArg _ (funext fun i => ?_)) rfl
  simp [permuteRows]

/-- **The perturbative series** does not depend on the order of the rows. -/
theorem perturbativeSeries_permuteRows :
    (permuteRows e D).perturbativeSeries = D.perturbativeSeries := by
  have h : (permuteRows e D).exponentSeries = D.exponentSeries := by
    simp only [NeumannZagierDatum.exponentSeries, inv_mulVec_permuteRows,
      quadraticMatrix_permuteRows]
    rfl
  simp only [NeumannZagierDatum.perturbativeSeries, NeumannZagierDatum.propagator, h,
    quadraticMatrix_permuteRows]
  rfl

/-- A second change of the order can undo the first. -/
theorem permuteRows_inv_permuteRows : permuteRows e⁻¹ (permuteRows e D) = D := by
  obtain ⟨A, B, ν, z, f, f'', h₁, h₂, h₃, h₄⟩ := D
  simp only [permuteRows, NeumannZagierDatum.mk.injEq, Matrix.submatrix_submatrix, and_true]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp
  · ext i j
    simp
  · ext i
    simp

/-- The leading exponents do not depend on the order of the rows. -/
theorem isLeadingValue_permuteRows_iff {m : ℤ} {V : ℂ} :
    (permuteRows e D).IsLeadingValue m V ↔ D.IsLeadingValue m V :=
  exists₂_congr fun _ _ => and_congr_right fun _ => and_congr_left fun _ =>
    e.forall_congr fun _ => Iff.rfl

/-- The critical points do not depend on the order of the rows. -/
theorem criticalShapes_permuteRows : (permuteRows e D).criticalShapes = D.criticalShapes := by
  have h : (permuteRows e D).criticalPoints = D.criticalPoints :=
    Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ =>
      e.forall_congr fun _ => Iff.rfl
  rw [NeumannZagierDatum.criticalShapes, h]
  rfl

/-- The sign of an order of the rows, as a complex number, is not zero, and its square is `1`. -/
theorem sign_sq : (((Equiv.Perm.sign e : ℤ) : ℂ)) ^ 2 = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h]

/-- The non-degenerate critical points do not depend on the order of the rows. -/
theorem nondegenerateCriticalPoints_permuteRows :
    (permuteRows e D).nondegenerateCriticalPoints = D.nondegenerateCriticalPoints := by
  have h0 : ((Equiv.Perm.sign e : ℤ) : ℂ) ≠ 0 := fun h => by simpa [h] using sign_sq e
  have h1 (z : ι → ℂ) (h : z ∈ D.criticalShapes) (h' : z ∈ (permuteRows e D).criticalShapes) :
      ((permuteRows e D).atCriticalPoint h').oneLoop =
        ((Equiv.Perm.sign e : ℤ) : ℂ) * (D.atCriticalPoint h).oneLoop :=
    oneLoop_permuteRows e (D.atCriticalPoint h)
  ext z
  refine ⟨fun ⟨h, hz⟩ => ?_, fun ⟨h, hz⟩ => ?_⟩
  · have h' := (criticalShapes_permuteRows e D).le h
    exact ⟨h', fun _ => right_ne_zero_of_mul ((h1 z h' h).symm.trans_ne (hz h))⟩
  · have h' := (criticalShapes_permuteRows e D).ge h
    exact ⟨h', fun _ => (h1 z h h').trans_ne (mul_ne_zero h0 (hz h))⟩

/-- The determinant of `B` changes at most its sign. -/
theorem det_permuteRows_ne_zero_iff : (permuteRows e D).B.det ≠ 0 ↔ D.B.det ≠ 0 := by
  change (D.B.submatrix e id).det ≠ 0 ↔ _
  rw [Matrix.det_permute]
  simp

/-- A family of expansions for one order of the rows is one for every order. -/
theorem isGaloisFamily_permuteRows {D : NeumannZagierDatum ι} {P : Set (ι → ℂ)}
    {F : Resurgence.ExponentialFamily P} (h : D.IsGaloisFamily F) :
    (permuteRows e D).IsGaloisFamily F := by
  obtain ⟨hP, G, ⟨hB, m, n, ω, hω, hG⟩, hF⟩ := h
  have hs := nondegenerateCriticalPoints_permuteRows e D
  refine ⟨hP, ⟨fun p => G.action ⟨p, hs.le p.2⟩, fun p => G.series ⟨p, hs.le p.2⟩⟩,
    ⟨(det_permuteRows_ne_zero_iff e D).2 hB, m, n, ((Equiv.Perm.sign e : ℤ) : ℂ) * ω, ?_,
      fun p => ?_⟩, fun p => ?_⟩
  · rw [mul_pow, hω, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sign_sq, one_pow, one_mul]
  · obtain ⟨hV, c, hc, hf⟩ := hG ⟨p, hs.le p.2⟩
    refine ⟨(isLeadingValue_permuteRows_iff e (D.atCriticalPoint (hs.le p.2).1)).2 hV, c, ?_, ?_⟩
    · rw [← hc]
      refine (congrArg (fun x => c ^ 2 * (2 * x))
        (oneLoop_permuteRows e (D.atCriticalPoint (hs.le p.2).1))).trans ?_
      ring
    · refine hf.trans (congrArg (fun x => c • PowerSeries.rescale (2 * Real.pi * I)
        (PowerSeries.rescale ((n : ℂ) / 24) (PowerSeries.exp ℂ) * x)) ?_)
      exact (perturbativeSeries_permuteRows e (D.atCriticalPoint (hs.le p.2).1)).symm
  · obtain ⟨h, ha, hf⟩ := hF p
    exact ⟨hs.ge h, ha, hf⟩

/-- **The families of expansions** do not depend on the order of the rows. -/
theorem isGaloisFamily_permuteRows_iff {P : Set (ι → ℂ)} {F : Resurgence.ExponentialFamily P} :
    (permuteRows e D).IsGaloisFamily F ↔ D.IsGaloisFamily F :=
  ⟨fun h => permuteRows_inv_permuteRows e D ▸ isGaloisFamily_permuteRows e⁻¹ h,
    isGaloisFamily_permuteRows e⟩

end Supplements.NeumannZagierDatum

end

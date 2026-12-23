import Canon.Lemmas.BandInsulator.ProductPhases
import Canon.Lemmas.BandInsulator.TopologicalIso
import Canon.Lemmas.FurtherTheory.BandInsulator.FieldHamiltonian
import Canon.Lemmas.FurtherTheory.BandInsulator.PhaseLevels
import Canon.Lemmas.FreeFermion.PointInvariant
import Canon.Lemmas.Supplements.BandInsulator.PointSpace
import Canon.Lemmas.Matrix.DetPosConnected

/-!
# The masses of class BDI at a point

Without translations, and with time reversal and particle-hole conjugation of square one, the gapped
Hamiltonians on two copies of `n` levels are the invertible real `n × n` matrices, the masses. The
relative phase of two masses is zero exactly if their determinants have the same sign, while as
systems all masses have one phase, being isomorphic up to homotopy.

## Main definitions

* `Supplements.massHamiltonian`: the Hamiltonian of a mass.

## Main results

* `Supplements.bijective_massHamiltonian`: every gapped Hamiltonian is a mass.
* `Supplements.mk_massPair_eq_zero_iff`: the relative phase of two masses.
* `Supplements.phase_mk_massHamiltonian`: all masses have one phase as systems.
* `Supplements.exists_real_masses`: the same without the construction.
-/

noncomputable section

open Matrix KTheory AltlandZirnbauer FreeFermion LatticeSymmetry
open CartanLabel (ClassOps)

namespace Supplements

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The Hermitian matrix with a real mass in its off-diagonal blocks. -/
def massMatrix (m : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 0 (m.map Complex.ofReal) (mᵀ.map Complex.ofReal) 0

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_massMatrix (m : Matrix n n ℝ) : (massMatrix m).IsHermitian := by
  ext (i | i) (j | j) <;> simp [massMatrix]

omit [Fintype n] [DecidableEq n] in
/-- Conjugation does not change a real matrix. -/
theorem cj_map_ofReal (b : Bool) (m : Matrix n n ℝ) :
    cj b (m.map Complex.ofReal) = m.map Complex.ofReal := by
  cases b
  · rfl
  · ext
    simp [cj]

omit [Fintype n] [DecidableEq n] in
theorem cj_massMatrix (b : Bool) (m : Matrix n n ℝ) : cj b (massMatrix m) = massMatrix m := by
  simp [massMatrix, cj_fromBlocks, cj_map_ofReal]

omit [DecidableEq n] in
theorem map_ofReal_mul (m m' : Matrix n n ℝ) :
    (m * m').map Complex.ofReal = m.map Complex.ofReal * m'.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

theorem det_map_ofReal (m : Matrix n n ℝ) : (m.map Complex.ofReal).det = (m.det : ℂ) :=
  (Complex.ofRealHom.map_det m).symm

omit [DecidableEq n] in
/-- The product of two masses is block diagonal. -/
theorem massMatrix_mul (m m' : Matrix n n ℝ) : massMatrix m * massMatrix m' =
    fromBlocks ((m * m'ᵀ).map Complex.ofReal) 0 0 ((mᵀ * m').map Complex.ofReal) := by
  simp [massMatrix, fromBlocks_multiply, map_ofReal_mul]

/-- A mass is invertible exactly if its matrix is. -/
theorem isUnit_massMatrix {m : Matrix n n ℝ} : IsUnit (massMatrix m) ↔ m.det ≠ 0 := by
  have h : (massMatrix m * massMatrix m).det = ((m.det ^ 4 : ℝ) : ℂ) := by
    rw [massMatrix_mul, det_fromBlocks_zero₁₂, det_map_ofReal, det_map_ofReal, det_mul, det_mul,
      det_transpose]
    push_cast
    ring
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← mul_self_ne_zero, ← det_mul, h]
  norm_cast
  exact pow_ne_zero_iff (by norm_num)

/-- A real matrix on the first copy of the levels. -/
def levelMatrix (x : Matrix n n ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks (x.map Complex.ofReal) 0 0 1

theorem det_levelMatrix (x : Matrix n n ℝ) : (levelMatrix x).det = (x.det : ℂ) := by
  rw [levelMatrix, det_fromBlocks_zero₁₂, det_one, mul_one, det_map_ofReal]

omit [Fintype n] in
theorem cj_levelMatrix (b : Bool) (x : Matrix n n ℝ) : cj b (levelMatrix x) = levelMatrix x := by
  simp [levelMatrix, cj_fromBlocks, cj_map_ofReal]

/-- An orthogonal change of the levels is unitary. -/
theorem levelMatrix_mul_conjTranspose {x : Matrix n n ℝ} (hx : x * xᵀ = 1) :
    levelMatrix x * (levelMatrix x)ᴴ = 1 := by
  have h : (x.map Complex.ofReal)ᴴ = xᵀ.map Complex.ofReal := by
    ext
    simp
  simp [levelMatrix, fromBlocks_multiply, fromBlocks_conjTranspose, h, ← map_ofReal_mul, hx]

/-- An orthogonal change of the levels multiplies the masses. -/
theorem levelMatrix_mul_massMatrix {x : Matrix n n ℝ} (hx : x * xᵀ = 1) (m : Matrix n n ℝ) :
    levelMatrix x * massMatrix m = massMatrix (x * m) * levelMatrix x := by
  simp [levelMatrix, massMatrix, fromBlocks_multiply, ← map_ofReal_mul, Matrix.mul_assoc,
    mul_eq_one_comm.1 hx]

variable (n) in
/-- Time reversal and particle-hole conjugation of square one on two copies of the levels. -/
def massRep : Rep (labelSymm (.real .BDI)) (n ⊕ n) where
  U := Sum.elim (fun _ => 1) fun _ => fromBlocks 1 0 0 (-1)
  unitary i := by
    rcases i with i | i <;> simp [fromBlocks_conjTranspose, fromBlocks_multiply]
  sq_mul i := by
    rcases i with ⟨ε, h⟩ | ⟨ε, h⟩ | h
    · obtain rfl : 1 = ε := Option.some_injective _ h
      simp
    · obtain rfl : 1 = ε := Option.some_injective _ h
      simp [cj_fromBlocks, cj_neg, fromBlocks_multiply]
    · exact CartanLabel.noConfusion h.down
  comm i j := by
    rcases i with i | i <;> rcases j with j | j <;> simp [cj_fromBlocks, cj_neg]

/-- A mass has the symmetry of a Hamiltonian. -/
theorem equivAt_massMatrix (m : Matrix n n ℝ) (i : (labelSymm (.real .BDI)).ι) :
    EquivAt (massRep n) i (massMatrix m) (massMatrix m) := by
  rw [EquivAt, cj_massMatrix]
  rcases i with i | i | i <;> simp [massRep, massMatrix, fromBlocks_multiply, fromBlocks_neg]

/-- **Every Hamiltonian is a mass.** -/
theorem exists_eq_massMatrix {A : Matrix (n ⊕ n) (n ⊕ n) ℂ} (hA : A.IsHermitian)
    (h : ∀ i, EquivAt (massRep n) i A A) : ∃ m, A = massMatrix m := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, A = fromBlocks a b c d :=
    ⟨_, _, _, _, (fromBlocks_toBlocks A).symm⟩
  have h₁ : cj true (fromBlocks a b c d) = fromBlocks a b c d := by
    simpa [EquivAt, massRep] using h (.inl ⟨1, rfl⟩)
  have h₂ : fromBlocks 1 0 0 (-1) * fromBlocks a b c d =
      -(fromBlocks a b c d * fromBlocks 1 0 0 (-1)) :=
    (congrArg (fromBlocks 1 0 0 (-1) * ·) h₁).symm.trans <| (h (.inr (.inl ⟨1, rfl⟩))).trans <|
      (congrArg (· • _) sgn_neg_one).trans (neg_one_smul ℂ _)
  simp only [fromBlocks_multiply, fromBlocks_neg, fromBlocks_inj, Matrix.one_mul, Matrix.zero_mul,
    Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg] at h₂
  have hb (i j) : ((b i j).re : ℂ) = b i j :=
    Complex.conj_eq_iff_re.1 (congrFun₂ h₁ (.inl i) (.inr j))
  refine ⟨b.map Complex.re, fromBlocks_inj.2 ⟨?_, ?_, ?_, ?_⟩⟩
  · ext i j
    exact self_eq_neg.1 (congrFun₂ h₂.1 i j)
  · ext i j
    exact (hb i j).symm
  · ext i j
    refine ((congrFun₂ (isHermitian_fromBlocks_iff.1 hA).2.1 i j).symm.trans ?_)
    exact (congrArg star (hb j i).symm).trans (Complex.conj_ofReal _)
  · ext i j
    exact neg_eq_self.1 ((congrFun₂ h₂.2.2.2 i j).trans (neg_neg _))

/-- Orthogonal masses whose determinants have opposite signs have different parities. -/
theorem flipped_massMatrix {m m' : Matrix n n ℝ} (hm : m * mᵀ = 1) (hm' : m' * m'ᵀ = 1)
    (h : m.det * m'.det < 0) :
    Point.flipped (fromBlocks 1 0 0 (-1)) (massMatrix m') (massMatrix m) = 1 := by
  have hA : Point.Swaps (fromBlocks 1 0 0 (-1)) (massMatrix m') :=
    ⟨by simp [fromBlocks_conjTranspose, fromBlocks_multiply],
      by simp [cj_fromBlocks, cj_neg, fromBlocks_multiply], isHermitian_massMatrix _,
      by simp [massMatrix_mul, hm', mul_eq_one_comm.1 hm'], by
        rw [cj_massMatrix]
        simp [massMatrix, fromBlocks_multiply, fromBlocks_neg]⟩
  have hx : m * m'ᵀ * (m * m'ᵀ)ᵀ = 1 := by
    simp [Matrix.mul_assoc, ← Matrix.mul_assoc m'ᵀ, mul_eq_one_comm.1 hm', hm]
  have hg : (levelMatrix (m * m'ᵀ)).det = ((m.det * m'.det : ℝ) : ℂ) := by
    rw [det_levelMatrix, det_mul, det_transpose]
  have hT : Point.Transport (fromBlocks 1 0 0 (-1)) (massMatrix m') (massMatrix m)
      (levelMatrix (m * m'ᵀ)) := by
    refine ⟨(isUnit_iff_isUnit_det _).2 ?_, ?_, ?_⟩
    · rw [hg]
      exact isUnit_iff_ne_zero.2 (Complex.ofReal_ne_zero.2 h.ne)
    · rw [cj_levelMatrix]
      simp [levelMatrix, fromBlocks_multiply]
    · rw [levelMatrix_mul_massMatrix hx, Matrix.mul_assoc m, mul_eq_one_comm.1 hm', Matrix.mul_one]
  rw [Point.flipped_eq hA hT, hg, Complex.ofReal_re, if_pos h]

/-- Both signs are determinants of orthogonal matrices, as long as there is a level. -/
theorem exists_orthogonal (m : GL n ℝ) : ∃ x : GL n ℝ,
    (x : Matrix n n ℝ) * (x : Matrix n n ℝ)ᵀ = 1 ∧
      0 < (m : Matrix n n ℝ).det * (x : Matrix n n ℝ).det := by
  rcases m.det.ne_zero.lt_or_gt with h | h
  · change (m : Matrix n n ℝ).det < 0 at h
    obtain ⟨i⟩ : Nonempty n := not_isEmpty_iff.1 fun _ => by
      rw [det_isEmpty] at h
      exact zero_lt_one.not_gt h
    have hx : (diagonal (Function.update (1 : n → ℝ) i (-1))).det = -1 := by
      simp [Finset.prod_update_of_mem]
    refine ⟨.mkOfDetNeZero _ (hx.trans_ne (by norm_num)), ?_, ?_⟩
    · show diagonal _ * (diagonal _)ᵀ = 1
      rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext j
      by_cases hj : j = i <;> simp [hj]
    · show 0 < _ * (diagonal _).det
      rw [hx]
      linarith
  · exact ⟨1, by simp, by simpa using h⟩

/-- Masses whose determinants have one sign are joined by invertible ones. -/
theorem exists_path_mass {m m' : Matrix n n ℝ} (h : 0 < m.det * m'.det) :
    ∃ γ : unitInterval → Matrix n n ℝ, Continuous γ ∧ γ 0 = m ∧ γ 1 = m' ∧
      ∀ t, (γ t).det ≠ 0 := by
  have h' : m'.det ≠ 0 := right_ne_zero_of_mul h.ne'
  have hA : m * m'⁻¹ ∈ DetPos n := by
    show 0 < (m * m'⁻¹).det
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', ← div_eq_mul_inv]
    exact div_pos_iff.2 (mul_pos_iff.1 h)
  obtain ⟨γ, hγ⟩ := joinedIn_detPos_one hA
  refine ⟨fun t => γ t * m', γ.continuous.mul continuous_const, ?_, ?_, fun t => ?_⟩
  · simp [Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h')]
  · simp
  · rw [det_mul]
    exact mul_ne_zero (hγ t).ne' h'

end Matrices

section Band

variable {τ : EquivariantTwist} {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
  {M : TwistFrame τ n}

/-- A gapped field on a frame. -/
theorem isGapped_fullBand_iff {A : τ.space → Matrix n n ℂ} :
    M.fullBand.IsGapped A ↔ M.IsOdd A ∧ (∀ x, (A x).IsHermitian) ∧ ∀ x, IsUnit (A x) := by
  have hP (x) : A x + (1 - M.fullBand.P x) = A x := by
    rw [show M.fullBand.P x = 1 from rfl, sub_self, add_zero]
  refine ⟨fun h => ⟨⟨h.odd.continuous, fun e x => ?_⟩, h.herm, fun x => hP x ▸ h.unit x⟩,
    fun h => ⟨⟨h.1.1, fun _ => Matrix.one_mul _, fun _ => Matrix.mul_one _, fun e x => ?_⟩, h.2.1,
      fun x => (hP x).symm ▸ h.2.2 x⟩⟩
  · simpa [TwistFrame.fullBand, TwistFrame.band] using h.odd.equiv e x
  · simpa [TwistFrame.fullBand, TwistFrame.band] using h.1.2 e x

/-- Odd fields on a frame with renamed basis. -/
theorem isOdd_reindex_iff (e : n ≃ k) {A : τ.space → Matrix k k ℂ} :
    (M.reindex e).IsOdd A ↔ M.IsOdd fun x => (A x).submatrix e e := by
  have h₁ (g x) : (M.reindex e).U g x * cj (τ.antiFlag g) (A x) =
      (M.U g x * cj (τ.antiFlag g) ((A x).submatrix e e)).submatrix e.symm e.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    simp [TwistFrame.reindex, cj_submatrix]
  have h₂ (g x) : A (τ.liftAct g x) * (M.reindex e).U g x =
      ((A (τ.liftAct g x)).submatrix e e * M.U g x).submatrix e.symm e.symm := by
    rw [← submatrix_mul_equiv _ _ _ e.symm]
    simp [TwistFrame.reindex]
  refine and_congr ⟨fun h => h.matrix_submatrix e e, fun h => ?_⟩ (forall₂_congr fun g x => ?_)
  · simpa using h.matrix_submatrix e.symm e.symm
  · rw [h₁, h₂]
    refine Iff.trans ?_ (Matrix.reindex e e).injective.eq_iff
    exact Iff.rfl

end Band

section System

variable {σ : LatticeSymmetry 0}

/-- Without translations there is one momentum. -/
theorem momentum_eq (χ χ' : σ.Torus) : χ = χ' := DFunLike.ext _ _ fun t => by
  rw [(subsingleton_translations σ).elim t 1]
  exact (MonoidHom.map_one (χ : _ →* Circle)).trans (MonoidHom.map_one (χ' : _ →* Circle)).symm

variable (S : σ.ClassSplit (.real .BDI)) {n : ℕ}

variable (n) in
/-- The band of two copies of `n` levels. -/
def massBand : BandFrame σ.twist (Fin (Fintype.card (Fin n ⊕ Fin n))) :=
  ((S.frameOf (ClassOps.ofRep (massRep (Fin n)))).reindex (Fintype.equivFin _)).fullBand

/-- A mass as a matrix on the band. -/
def massField (m : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (Fintype.card (Fin n ⊕ Fin n))) (Fin (Fintype.card (Fin n ⊕ Fin n))) ℂ :=
  (massMatrix m).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm

/-- A mass is determined by its matrix. -/
theorem massField_injective : Function.Injective (massField (n := n)) := fun m m' h => by
  ext i j
  have := congrFun₂ h (Fintype.equivFin _ (.inl i)) (Fintype.equivFin _ (.inr j))
  simpa [massField, massMatrix] using this

/-- The gapped fields on the band are the masses. -/
theorem isGapped_massBand_iff {h : σ.twist.space → Matrix (Fin _) (Fin _) ℂ} :
    (massBand S n).IsGapped h ↔
      ∃ m : Matrix (Fin n) (Fin n) ℝ, m.det ≠ 0 ∧ h = fun _ => massField m := by
  have hχ (χ : σ.twist.space) : h χ = h (ClassSplit.origin σ) := congrArg h (momentum_eq _ _)
  rw [massBand, isGapped_fullBand_iff, isOdd_reindex_iff]
  refine (and_congr_left' (S.isOdd_iff (S.isConst_frameOf _))).trans ?_
  rw [S.repAt_frameOf, ClassOps.toRep_ofRep]
  refine ⟨fun ⟨⟨_, h₁⟩, h₂, h₃⟩ => ?_, ?_⟩
  · obtain ⟨m, hm⟩ := exists_eq_massMatrix ((h₂ (ClassSplit.origin σ)).submatrix
      (Fintype.equivFin (Fin n ⊕ Fin n))) fun i => (h₁ i (ClassSplit.origin σ)).trans <|
        congrArg (fun A => _ • (submatrix A _ _ * (massRep (Fin n)).U i)) (hχ _)
    refine ⟨m, isUnit_massMatrix.1 (hm ▸ (isUnit_submatrix_equiv _ _).2 (h₃ _)), funext fun χ => ?_⟩
    rw [hχ χ, massField, ← hm]
    simp
  · rintro ⟨m, hm, rfl⟩
    refine ⟨⟨continuous_const, fun i χ => ?_⟩, fun _ => (isHermitian_massMatrix m).submatrix _,
      fun _ => (isUnit_submatrix_equiv _ _).2 (isUnit_massMatrix.2 hm)⟩
    simpa [massField] using equivAt_massMatrix m i

/-- The Hamiltonian of an invertible mass. -/
def massHamiltonian (m : GL (Fin n) ℝ) : (massBand S n).latticeSystem.Hamiltonian :=
  BandFrame.hamiltonianOf _ ((isGapped_massBand_iff S).2 ⟨m, m.det.ne_zero, rfl⟩)

/-- The field of the Hamiltonian of a mass. -/
theorem field_massHamiltonian (m : GL (Fin n) ℝ) (χ : σ.Torus) :
    (massHamiltonian S m).field χ = massField (m : Matrix (Fin n) (Fin n) ℝ) :=
  BandFrame.field_hamiltonianOf _ _ χ

/-- **The gapped Hamiltonians are the invertible real matrices.** -/
theorem bijective_massHamiltonian : Function.Bijective (massHamiltonian (n := n) S) := by
  refine ⟨fun m m' h => Units.ext (massField_injective ?_), fun K => ?_⟩
  · rw [← field_massHamiltonian S m (ClassSplit.origin σ), h, field_massHamiltonian]
  · have hK := K.isGapped_field
    rw [BandFrame.bandFrame_latticeSystem] at hK
    obtain ⟨m, hm, h⟩ := (isGapped_massBand_iff S).1 hK
    refine ⟨.mkOfDetNeZero m hm, FurtherTheory.BandInsulator.hamiltonian_ext_field fun χ => ?_⟩
    exact (field_massHamiltonian S _ χ).trans (congrFun h χ).symm

/-- A path of Hamiltonians joins masses whose determinants have one sign. -/
theorem exists_path_massHamiltonian {m m' : GL (Fin n) ℝ}
    (h : 0 < (m : Matrix (Fin n) (Fin n) ℝ).det * (m' : Matrix (Fin n) (Fin n) ℝ).det) :
    ∃ a : unitInterval → (massBand S n).latticeSystem.Hamiltonian,
      Continuous (fun t => (a t).op) ∧ a 0 = massHamiltonian S m ∧ a 1 = massHamiltonian S m' := by
  obtain ⟨γ, hγ, h₀, h₁, hd⟩ := exists_path_mass h
  have hc := hγ.comp (continuous_fst (X := unitInterval) (Y := σ.twist.space))
  exact ⟨fun t => massHamiltonian S (.mkOfDetNeZero _ (hd t)),
    BandFrame.continuous_hamiltonianOf_op _ (a := fun t _ => massField (γ t)) _
      ((continuous_const.matrix_fromBlocks (hc.matrix_map Complex.continuous_ofReal)
        (hc.matrix_transpose.matrix_map Complex.continuous_ofReal)
        continuous_const).matrix_submatrix _ _),
    congrArg _ (Units.ext h₀), congrArg _ (Units.ext h₁)⟩

/-- The levels are free over the translations. -/
theorem isFree_massBand : (massBand S n).latticeSystem.IsFree :=
  BandFrame.isFree_latticeSystem _ fun _ => rfl

/-- Two masses. -/
def massPair (m m' : GL (Fin n) ℝ) : InsulatorPair σ :=
  ⟨_, isFree_massBand S, massHamiltonian S m, massHamiltonian S m'⟩

/-- The relative phase of two masses only depends on the signs of their determinants. -/
theorem mk_massPair_congr {m m' l l' : GL (Fin n) ℝ}
    (h : 0 < (m : Matrix (Fin n) (Fin n) ℝ).det * (m' : Matrix (Fin n) (Fin n) ℝ).det)
    (h' : 0 < (l : Matrix (Fin n) (Fin n) ℝ).det * (l' : Matrix (Fin n) (Fin n) ℝ).det) :
    TopologicalPhases.mk (massPair S m l) = TopologicalPhases.mk (massPair S m' l') := by
  obtain ⟨a, ha, h₀, h₁⟩ := exists_path_massHamiltonian S h
  obtain ⟨b, hb, h₂, h₃⟩ := exists_path_massHamiltonian S h'
  exact TopologicalPhases.mk_of_homotopic ⟨_, isFree_massBand S, a, b, ha, hb,
    by rw [h₀, h₂]; rfl, by rw [h₁, h₃]; rfl⟩

/-- Two masses as a pair of Hamiltonians on the Brillouin torus. -/
def massData (m m' : GL (Fin n) ℝ) : Data (labelSymm (.real .BDI)) (momAct _ σ.realTorus.conj)
    (∅ : Set σ.realTorus.carrier) (Fin n ⊕ Fin n) where
  rep := massRep (Fin n)
  H _ := massMatrix (m : Matrix (Fin n) (Fin n) ℝ)
  H₀ _ := massMatrix (m' : Matrix (Fin n) (Fin n) ℝ)
  ham := ⟨continuous_const, fun _ => isHermitian_massMatrix _,
    fun _ => isUnit_massMatrix.2 m.det.ne_zero, fun i _ => equivAt_massMatrix _ i⟩
  ham₀ := ⟨continuous_const, fun _ => isHermitian_massMatrix _,
    fun _ => isUnit_massMatrix.2 m'.det.ne_zero, fun i _ => equivAt_massMatrix _ i⟩
  eqOn _ h := h.elim

/-- Orthogonal masses of opposite determinants have different phases. -/
theorem mk_massPair_ne_zero {m m' : GL (Fin n) ℝ}
    (hm : (m : Matrix (Fin n) (Fin n) ℝ) * (m : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1)
    (hm' : (m' : Matrix (Fin n) (Fin n) ℝ) * (m' : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1)
    (h : (m : Matrix (Fin n) (Fin n) ℝ).det * (m' : Matrix (Fin n) (Fin n) ℝ).det < 0) :
    TopologicalPhases.mk (massPair S m m') ≠ 0 := fun h₀ => by
  have hs {l : Matrix (Fin n) (Fin n) ℝ} (hl : l * lᵀ = 1) : flat (massMatrix l) = massMatrix l :=
    Point.flat_of_mul_self (isHermitian_massMatrix _) (by
      simp [massMatrix_mul, hl, mul_eq_one_comm.1 hl])
  have hf {l : GL (Fin n) ℝ} (hl : (l : Matrix (Fin n) (Fin n) ℝ) *
      (l : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1) (hh) : massHamiltonian S l =
      (massBand S n).hamiltonianOf (h := fun _ => (flat (massMatrix
        (l : Matrix (Fin n) (Fin n) ℝ))).submatrix (Fintype.equivFin _).symm
          (Fintype.equivFin _).symm) hh :=
    FurtherTheory.BandInsulator.hamiltonian_ext_field fun χ => by
      rw [field_massHamiltonian, BandFrame.field_hamiltonianOf, hs hl, massField]
  have e : TopologicalPhases.mk (massPair S m m') =
      TopologicalPhases.ofFramePair (S.signPair (massData m m')) :=
    congrArg₂ (fun H K => TopologicalPhases.mk ⟨_, isFree_massBand S, H, K⟩) (hf hm _) (hf hm' _)
  have h₁ : Phases.cls (massData (σ := σ) m m') = 0 := by
    rw [← S.phaseOf_signPair, ← S.isFrameInvariant_phaseOf.hom_triple,
      ← TopologicalPhases.toKaroubiK_ofFramePair, ← e, h₀, map_zero, map_zero]
  let F : Change (labelSymm (.real .BDI)) (chargeSymm 1) :=
    Change.relabel (fun _ => .inr (.inl ⟨1, rfl⟩)) (fun _ => rfl) (fun _ => rfl) fun _ _ => rfl
  have hF : F.Respects (pointAct _) (pointAct _) :=
    Change.respects_relabel _ _ _ _ (by intro _; rfl) (by intro _ _; rfl)
  have ho : Data.IsMap (pointAct (labelSymm (.real .BDI))) ∅ (momAct _ σ.realTorus.conj) ∅
      (ContinuousMap.const Unit (ClassSplit.origin σ)) := ⟨fun _ _ => momentum_eq _ _, fun _ h => h⟩
  have h₂ := congrArg (Phases.map _ ho) h₁
  rw [Phases.map_cls, map_zero] at h₂
  have h₃ := congrArg (F.push hF) h₂
  rw [Change.push_cls, map_zero] at h₃
  have h₄ := (Phases.lift_cls _ _ _ _ _ _).symm.trans
    ((congrArg Point.chargeParity h₃).trans (map_zero _))
  change Point.flipped (fromBlocks 1 0 0 (-1)) (flat (massMatrix _)) (flat (massMatrix _)) = 0 at h₄
  rw [hs hm, hs hm', flipped_massMatrix hm hm' h] at h₄
  exact one_ne_zero h₄

/-- **The two phases of an invertible real mass**: relative to each other two masses have the
trivial phase exactly if their determinants have the same sign. -/
theorem mk_massPair_eq_zero_iff (m m' : GL (Fin n) ℝ) :
    TopologicalPhases.mk (massPair S m m') = 0 ↔
      0 < (m : Matrix (Fin n) (Fin n) ℝ).det * (m' : Matrix (Fin n) (Fin n) ℝ).det := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra h₀
    obtain ⟨x, hx, hmx⟩ := exists_orthogonal m
    obtain ⟨y, hy, hmy⟩ := exists_orthogonal m'
    have hxy := mul_pos hmx hmy
    rw [mul_mul_mul_comm] at hxy
    exact mk_massPair_ne_zero S hx hy ((neg_iff_neg_of_mul_pos hxy).1 ((not_lt.1 h₀).lt_of_ne
      (mul_ne_zero m.det.ne_zero m'.det.ne_zero))) ((mk_massPair_congr S hmx hmy).symm.trans h)
  · rw [mk_massPair_congr S h (mul_self_pos.2 m'.det.ne_zero)]
    exact TopologicalPhases.mk_of_eq rfl

/-- A real matrix on the first copy of the levels, as a matrix on the band. -/
def levelField (x : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin (Fintype.card (Fin n ⊕ Fin n))) (Fin (Fintype.card (Fin n ⊕ Fin n))) ℂ :=
  (levelMatrix x).submatrix (Fintype.equivFin _).symm (Fintype.equivFin _).symm

/-- A real matrix on the first copy of the levels commutes with the symmetries. -/
theorem intertwines_levelField (x : Matrix (Fin n) (Fin n) ℝ) :
    (massBand S n).Intertwines (massBand S n) fun _ => levelField x := by
  refine TwistFrame.intertwines_fullBand continuous_const fun e χ => ?_
  have h := S.intertwine_of_generators (S.frameOf (ClassOps.ofRep (massRep (Fin n))))
    (S.frameOf (ClassOps.ofRep (massRep (Fin n)))) (fun _ => levelMatrix x) (fun i y => ?_) e χ
  · rw [levelField, cj_submatrix]
    exact (submatrix_mul_equiv _ _ _ _ _).trans ((congrArg (submatrix · _ _) h).trans
      (submatrix_mul_equiv _ _ _ _ _).symm)
  · erw [S.frameOf_classLift]
    rw [show (ClassOps.ofRep (massRep (Fin n))).V (CartanLabel.genSymmetry _ i) =
      (massRep (Fin n)).U i from
        congrFun (congrArg FreeFermion.Rep.U (ClassOps.toRep_ofRep (massRep (Fin n)))) i,
      cj_levelMatrix]
    rcases i with i | i <;> simp [massRep, levelMatrix, fromBlocks_multiply]

/-- An orthogonal change of the levels is an isomorphism of systems. -/
theorem isDirectSum_massHamiltonian {Z : GappedSystem σ} (hZ : Subsingleton Z.system.space)
    (m : GL (Fin n) ℝ) {x : GL (Fin n) ℝ}
    (hx : (x : Matrix (Fin n) (Fin n) ℝ) * (x : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1) :
    GappedSystem.IsDirectSum ⟨_, massHamiltonian S m⟩ ⟨_, massHamiltonian S (x * m)⟩ Z := by
  have h (y : GL (Fin n) ℝ) (χ) : ((massHamiltonian S y).field χ : Matrix (Fin (Fintype.card _))
    (Fin (Fintype.card _)) ℂ) = massField (y : Matrix (Fin n) (Fin n) ℝ) :=
    field_massHamiltonian S y χ
  have hU : levelField (x : Matrix (Fin n) (Fin n) ℝ) *
      (levelField (x : Matrix (Fin n) (Fin n) ℝ))ᴴ = 1 := by
    simp [levelField, levelMatrix_mul_conjTranspose hx]
  refine FurtherTheory.BandInsulator.isDirectSum_of_isometry hZ
    (P := ⟨_, massHamiltonian S m⟩) (Q := ⟨_, massHamiltonian S (x * m)⟩)
    (W := fun _ => levelField (x : Matrix (Fin n) (Fin n) ℝ)) ⟨?_, fun χ => ?_⟩ (fun χ => ?_)
    fun χ => ?_
  · rw [BandFrame.bandFrame_latticeSystem]
    exact intertwines_levelField S _
  · refine (congrArg (levelField _ * ·) (h m χ)).trans (Eq.trans ?_
      (congrArg (· * levelField _) (h (x * m) χ)).symm)
    exact (submatrix_mul_equiv _ _ _ _ _).trans ((congrArg (submatrix · _ _)
      (levelMatrix_mul_massMatrix hx _)).trans (submatrix_mul_equiv _ _ _ _ _).symm)
  · exact (mul_eq_one_comm.1 hU).trans ((massBand S n).latticeSystem_projMatrix χ).symm
  · exact hU.trans ((massBand S n).latticeSystem_projMatrix χ).symm

/-- **All masses have one phase as systems**: an orthogonal change of the levels reverses the sign
of the determinant. -/
theorem phase_mk_massHamiltonian (m m' : GL (Fin n) ℝ) :
    PhaseGroup.mk ⟨_, massHamiltonian S m⟩ = PhaseGroup.mk ⟨_, massHamiltonian S m'⟩ := by
  obtain ⟨x, hx, h⟩ := exists_orthogonal (m * m')
  obtain ⟨a, ha, h₀, h₁⟩ := exists_path_massHamiltonian S (m := x * m) (m' := m') (by
    simpa [mul_comm, mul_left_comm, mul_assoc] using h)
  obtain ⟨Z, hZ⟩ := FurtherTheory.BandInsulator.exists_subsingleton_space σ
  rw [FurtherTheory.BandInsulator.phase_mk_sum (isDirectSum_massHamiltonian S hZ m hx),
    FurtherTheory.BandInsulator.phase_mk_eq_zero_iff.2 hZ, add_zero]
  exact FurtherTheory.BandInsulator.phase_mk_eq_of_homotopic ⟨_, a, ha, by rw [h₀], by rw [h₁]⟩

variable (n) in
/-- The space of the system is that of two copies of the levels. -/
def massSpace : (massBand S n).latticeSystem.space ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n) :=
  (bandEquiv fun _ => rfl).trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fintype.equivFin (Fin n ⊕ Fin n)).symm)

/-- The Hamiltonian of a mass acts by its matrix. -/
theorem massSpace_op (m : GL (Fin n) ℝ) (v : (massBand S n).latticeSystem.space) :
    massSpace S n ((massHamiltonian S m).op v) =
      .toLp 2 (massMatrix (m : Matrix (Fin n) (Fin n) ℝ) *ᵥ (massSpace S n v).ofLp) := by
  have h := bandEquiv_hamiltonianOf (B := massBand S n) (fun _ => rfl)
    ((isGapped_massBand_iff S).2 ⟨m, m.det.ne_zero, rfl⟩) (fun _ => rfl) v
  refine (congrArg (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ _) h).trans (PiLp.ext fun i => ?_)
  refine (congrFun (submatrix_mulVec_equiv (massMatrix (m : Matrix (Fin n) (Fin n) ℝ)) _
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm) (Fintype.equivFin _ i)).trans ?_
  exact congrArg (massMatrix _ *ᵥ _) ((Fintype.equivFin _).symm_apply_apply i)

end System

/-- **The masses of class BDI at a point**: on two copies of `n` levels the gapped Hamiltonians are
the invertible real matrices, the relative phase of two of them is zero exactly if their
determinants have the same sign, and all of them have one phase as systems. -/
theorem exists_real_masses {σ : LatticeSymmetry 0} (h : σ.IsProductWithClass (.real .BDI)) (n : ℕ) :
    ∃ (S : LatticeSystem σ) (hS : S.IsFree) (e : S.space ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n ⊕ Fin n))
      (H : GL (Fin n) ℝ ≃ S.Hamiltonian),
      (∀ m v, e ((H m).op v) = .toLp 2 (fromBlocks 0 ((m : Matrix (Fin n) (Fin n) ℝ).map (↑))
        ((m : Matrix (Fin n) (Fin n) ℝ)ᵀ.map (↑)) 0 *ᵥ (e v).ofLp)) ∧
      (∀ m m', TopologicalPhases.mk ⟨S, hS, H m, H m'⟩ = 0 ↔ 0 < ((m * m').det : ℝ)) ∧
      ∀ m m', PhaseGroup.mk ⟨S, H m⟩ = PhaseGroup.mk ⟨S, H m'⟩ := by
  obtain ⟨S⟩ := nonempty_classSplit h
  exact ⟨_, isFree_massBand S, massSpace S n, .ofBijective _ (bijective_massHamiltonian S),
    massSpace_op S, fun m m' => (mk_massPair_eq_zero_iff S m m').trans (by simp),
    phase_mk_massHamiltonian S⟩

end Supplements

end

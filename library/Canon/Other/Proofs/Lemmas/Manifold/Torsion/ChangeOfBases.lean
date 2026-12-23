import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# The torsion under changes of bases

An isomorphism of based chain complexes multiplies the torsion by the alternating product of its
determinants, and a change of the bases of the homology by that of the transition determinants.
So a change of bases by permutations and signs changes the sign-refined torsion over the reals and
the torsion over any field by the same sign.
-/

noncomputable section

open Module Matrix Finset

namespace Canon.BasedChainComplex

section CommRing

variable {R : Type*} [CommRing R] {C D : BasedChainComplex R}
  (e : ∀ i, C.Chains i ≃ₗ[R] D.Chains i) (he : ∀ i x, D.d i (e (i + 1) x) = e i (C.d i x))

include he in
theorem equiv_mem_cycles_iff {i : ℕ} {z : C.Chains i} : e i z ∈ D.cycles i ↔ z ∈ C.cycles i := by
  cases i with
  | zero => simp [cycles]
  | succ i => simp [cycles, he]

include he in
theorem map_boundaries (i : ℕ) :
    (C.boundaries i).map (e i).toLinearMap = D.boundaries i := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨_, he i x⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨C.d i ((e (i + 1)).symm y), ⟨_, rfl⟩,
      (he i _).symm.trans (congrArg (D.d i) ((e (i + 1)).apply_symm_apply y))⟩

/-- The isomorphism of cycles induced by an isomorphism of complexes. -/
def cyclesEquiv (i : ℕ) : C.cycles i ≃ₗ[R] D.cycles i :=
  (e i).ofSubmodules _ _ (Submodule.ext fun y => by
    rw [Submodule.mem_map_equiv, ← equiv_mem_cycles_iff e he, LinearEquiv.apply_symm_apply])

@[simp]
theorem coe_cyclesEquiv (i : ℕ) (z : C.cycles i) :
    (cyclesEquiv e he i z : D.Chains i) = e i z := rfl

/-- The isomorphism of homology induced by an isomorphism of complexes. -/
def homologyEquiv (i : ℕ) : C.Homology i ≃ₗ[R] D.Homology i :=
  Submodule.Quotient.equiv _ _ (cyclesEquiv e he i) <| Submodule.ext fun y => by
    rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap, ← map_boundaries e he,
      Submodule.mem_map_equiv]
    rfl

@[simp]
theorem homologyEquiv_homologyMk (i : ℕ) (z : C.cycles i) :
    homologyEquiv e he i (C.homologyMk i z) = D.homologyMk i (cyclesEquiv e he i z) := rfl

include e he in
theorem isAcyclic_iff_of_equiv : C.IsAcyclic ↔ D.IsAcyclic :=
  forall_congr' fun i => (homologyEquiv e he i).toEquiv.subsingleton_congr

/-- The isomorphism of chains that permutes the basis vectors and changes their signs. -/
def monomialEquiv {C D : BasedChainComplex R} (π : ∀ i, Fin (C.rank i) ≃ Fin (D.rank i))
    (ε : ∀ i, Fin (C.rank i) → ℤˣ) (i : ℕ) : C.Chains i ≃ₗ[R] D.Chains i :=
  (LinearEquiv.piCongrRight fun k => DistribMulAction.toLinearEquiv R R (ε i k)).trans
    (LinearEquiv.funCongrLeft R R (π i).symm)

variable {π : ∀ i, Fin (C.rank i) ≃ Fin (D.rank i)} {ε : ∀ i, Fin (C.rank i) → ℤˣ}

theorem monomialEquiv_apply (i : ℕ) (x : C.Chains i) (l : Fin (D.rank i)) :
    monomialEquiv π ε i x l = ((ε i ((π i).symm l) : ℤ) : R) * x ((π i).symm l) := by
  show (ε i ((π i).symm l)) • x ((π i).symm l) = _
  rw [Units.smul_def, zsmul_eq_mul]

theorem d_monomialEquiv
    (hd : ∀ i k j, D.differential i (π i k) (π (i + 1) j)
      = ((ε i k * ε (i + 1) j : ℤˣ) : ℤ) • C.differential i k j) (i : ℕ)
    (x : C.Chains (i + 1)) :
    D.d i (monomialEquiv π ε (i + 1) x) = monomialEquiv π ε i (C.d i x) := by
  funext l
  obtain ⟨k, rfl⟩ := (π i).surjective l
  rw [monomialEquiv_apply, Equiv.symm_apply_apply]
  change ∑ m, D.differential i (π i k) m * monomialEquiv π ε (i + 1) x m
    = _ * ∑ j, C.differential i k j * x j
  rw [Finset.mul_sum, ← (π (i + 1)).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [monomialEquiv_apply, Equiv.symm_apply_apply, hd, zsmul_eq_mul]
  rcases Int.units_eq_one_or (ε i k) with h | h <;>
    rcases Int.units_eq_one_or (ε (i + 1) j) with h' | h' <;> simp [h, h']

theorem d_monomialEquiv_baseChange {S : Type*} [CommRing S] (f : R →+* S)
    (hd : ∀ i k j, D.differential i (π i k) (π (i + 1) j)
      = ((ε i k * ε (i + 1) j : ℤˣ) : ℤ) • C.differential i k j) (i : ℕ)
    (x : (C.baseChange f).Chains (i + 1)) :
    (D.baseChange f).d i
        (monomialEquiv (C := C.baseChange f) (D := D.baseChange f) π ε (i + 1) x)
      = monomialEquiv (C := C.baseChange f) (D := D.baseChange f) π ε i
        ((C.baseChange f).d i x) :=
  d_monomialEquiv (C := C.baseChange f) (D := D.baseChange f)
    (fun i k j => (congrArg f (hd i k j)).trans (map_zsmul f _ _)) i x

end CommRing

section Field

variable {F : Type*} [Field F] {C D : BasedChainComplex F}

/-- The torsion is the alternating product up to any degree from the length on. -/
theorem AdaptedLifts.value_eq_prod_range {hb : C.HomologyBasis} (A : C.AdaptedLifts hb) {L : ℕ}
    (hL : C.length ≤ L) :
    A.value = ∏ i ∈ range (L + 1), (A.matrix i).det ^ ((-1 : ℤ) ^ (i + 1)) := by
  refine prod_subset (range_subset_range.2 (by omega)) fun i _ hi => ?_
  have : IsEmpty (Fin (C.rank i)) := by
    rw [C.rank_eq_zero i (by simp at hi; omega)]; infer_instance
  rw [Matrix.det_isEmpty, _root_.one_zpow]

/-- A change of the bases of the homology multiplies the torsion by the alternating product of the
transition determinants. -/
theorem torsion_eq_prod_det_mul (hb hb' : C.HomologyBasis) :
    C.torsion hb' = (∏ i ∈ range (C.length + 1),
      (hb i).det (hb' i) ^ ((-1 : ℤ) ^ (i + 1))) * C.torsion hb := by
  obtain ⟨A⟩ := C.nonempty_adaptedLifts hb
  let M i := (hb i).toMatrix (hb' i)
  let A' : C.AdaptedLifts hb' :=
    { cycle := fun i j => ∑ k, M i k j • A.cycle i k
      homologyMk_cycle := fun i j => by
        simp [M, A.homologyMk_cycle, Basis.sum_toMatrix_smul_self]
      lift := A.lift
      span_lift := A.span_lift }
  rw [← A'.value_eq_torsion, ← A.value_eq_torsion, AdaptedLifts.value, AdaptedLifts.value,
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← mul_zpow, Basis.det_apply]
  congr 1
  let T : Matrix ((Fin (C.boundaryRank i) ⊕ Fin (C.betti i)) ⊕ Fin (C.prevRank i))
      ((Fin (C.boundaryRank i) ⊕ Fin (C.betti i)) ⊕ Fin (C.prevRank i)) F :=
    fromBlocks (fromBlocks 1 0 0 (M i)ᵀ) 0 0 1
  have hT : T * Matrix.of (A.vec i) = Matrix.of (A'.vec i) := by
    ext j l
    rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rcases j with (j | j) | j
    · simp [T, A', AdaptedLifts.vec, Matrix.one_apply]
    · simp [T, A', AdaptedLifts.vec]
    · have : A'.prevLift i j = A.prevLift i j := by rcases i with _ | i <;> rfl
      simp [T, AdaptedLifts.vec, Matrix.one_apply, this]
  have hM : A'.matrix i = T.submatrix (C.blockEquiv i) (C.blockEquiv i) * A.matrix i := by
    calc A'.matrix i = (T * Matrix.of (A.vec i)).submatrix (C.blockEquiv i) id := by
          rw [hT]; rfl
      _ = _ := (Matrix.submatrix_mul_equiv T (Matrix.of (A.vec i)) (C.blockEquiv i)
          (C.blockEquiv i) id).symm
  rw [hM, Matrix.det_mul, Matrix.det_submatrix_equiv_self, det_fromBlocks_zero₁₂,
    det_fromBlocks_zero₁₂, det_one, det_one, det_transpose, mul_one, one_mul]

theorem det_eq_one_of_length_lt (hb : C.HomologyBasis) {i : ℕ} (hi : C.length < i)
    (v : Fin (C.betti i) → C.Homology i) : (hb i).det v = 1 := by
  have h := C.rank_eq i
  rw [C.rank_eq_zero i hi] at h
  have : IsEmpty (Fin (C.betti i)) := by
    rw [show C.betti i = 0 by omega]; infer_instance
  rw [Basis.det_apply, Matrix.det_isEmpty]

/-- The sign of the torsion correction is the same for any summation bound from the length on,
when the total rank is even. -/
theorem neg_one_pow_signExponent {L : ℕ} (hL : C.length ≤ L)
    (hev : Even (∑ i ∈ range (C.length + 1), C.rank i)) :
    (-1 : F) ^ C.signExponent = (-1) ^ ∑ i ∈ range (L + 1),
      (∑ j ∈ range (i + 1), C.rank j) * ∑ j ∈ range (i + 1), C.betti j := by
  have key : ∀ i, C.length ≤ i → Even (∑ j ∈ range (i + 1), C.rank j) := fun i hi => by
    rwa [← sum_subset (range_subset_range.2 (Nat.succ_le_succ hi)) fun j _ hj =>
      C.rank_eq_zero j (by simp at hj; omega)]
  rw [← sum_range_add_sum_Ico (fun i => (∑ j ∈ range (i + 1), C.rank j) *
      ∑ j ∈ range (i + 1), C.betti j) (show C.length + 1 ≤ L + 1 by omega), pow_add]
  rw [Even.neg_one_pow (n := ∑ i ∈ Finset.Ico (C.length + 1) (L + 1), _), mul_one]
  · rfl
  exact Finset.even_sum _ fun i hi => (key i (by simp at hi; omega)).mul_right _

variable (e : ∀ i, C.Chains i ≃ₗ[F] D.Chains i) (he : ∀ i x, D.d i (e (i + 1) x) = e i (C.d i x))

include e in
theorem rank_eq_of_equiv (i : ℕ) : D.rank i = C.rank i := by
  simpa using (e i).finrank_eq.symm

include e he in
theorem betti_eq_of_equiv (i : ℕ) : D.betti i = C.betti i :=
  (homologyEquiv e he i).finrank_eq.symm

include e he in
theorem boundaryRank_eq_of_equiv (i : ℕ) : D.boundaryRank i = C.boundaryRank i := by
  rw [boundaryRank, boundaryRank, ← map_boundaries e he]
  exact LinearEquiv.finrank_map_eq _ _

include e he in
theorem prevRank_eq_of_equiv : ∀ i, D.prevRank i = C.prevRank i
  | 0 => rfl
  | i + 1 => boundaryRank_eq_of_equiv e he i

theorem blockEquiv_cast {i : ℕ} (hr : C.rank i = D.rank i)
    (h₁ : C.boundaryRank i = D.boundaryRank i) (h₂ : C.betti i = D.betti i)
    (h₃ : C.prevRank i = D.prevRank i) (k : Fin (C.rank i)) :
    D.blockEquiv i (Fin.cast hr k) =
      Sum.map (Sum.map (Fin.cast h₁) (Fin.cast h₂)) (Fin.cast h₃) (C.blockEquiv i k) := by
  rw [← Equiv.eq_symm_apply]
  rcases hb : C.blockEquiv i k with (j | j) | j <;>
    obtain rfl := ((C.blockEquiv i).eq_symm_apply).mpr hb <;> apply Fin.ext <;>
    simp [blockEquiv, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, h₁, h₂]

/-- The bases of the homology carried along an isomorphism of complexes. -/
def mapHomologyBasis (hb : C.HomologyBasis) : D.HomologyBasis := fun i =>
  ((hb i).map (homologyEquiv e he i)).reindex (finCongr (betti_eq_of_equiv e he i).symm)

/-- Lifts carried along an isomorphism of complexes. -/
def AdaptedLifts.map {hb : C.HomologyBasis} (A : C.AdaptedLifts hb) :
    D.AdaptedLifts (mapHomologyBasis e he hb) where
  cycle i j := cyclesEquiv e he i (A.cycle i (Fin.cast (betti_eq_of_equiv e he i) j))
  homologyMk_cycle i j := by
    rw [← homologyEquiv_homologyMk, A.homologyMk_cycle]
    simp [mapHomologyBasis]
  lift i j := e (i + 1) (A.lift i (Fin.cast (boundaryRank_eq_of_equiv e he i) j))
  span_lift i := by
    rw [← map_boundaries e he, ← A.span_lift, Submodule.map_span, ← Set.range_comp]
    simp only [he]
    exact congrArg _ ((finCongr (boundaryRank_eq_of_equiv e he i)).surjective.range_comp
      fun j => e i (C.d i (A.lift i j)))

/-- An isomorphism of chains read as an endomorphism, the two bases matched in their orders. -/
def castEndomorphism (i : ℕ) : C.Chains i →ₗ[F] C.Chains i :=
  ((e i).trans (LinearEquiv.funCongrLeft F F (finCongr (rank_eq_of_equiv e i).symm))).toLinearMap

theorem det_map_matrix {hb : C.HomologyBasis} (A : C.AdaptedLifts hb) (i : ℕ) :
    ((A.map e he).matrix i).det = LinearMap.det (castEndomorphism e i) * (A.matrix i).det := by
  have hr := (rank_eq_of_equiv e i).symm
  have h : ((A.map e he).matrix i).submatrix (finCongr hr) (finCongr hr)
      = A.matrix i * (LinearMap.toMatrix' (castEndomorphism e i))ᵀ := by
    ext k l
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, mul_comm (A.matrix i k _)]
    change (A.map e he).vec i (D.blockEquiv i (Fin.cast hr k)) (Fin.cast hr l)
      = (LinearMap.toMatrix' (castEndomorphism e i) *ᵥ A.vec i (C.blockEquiv i k)) l
    rw [LinearMap.toMatrix'_mulVec, blockEquiv_cast hr (boundaryRank_eq_of_equiv e he i).symm
      (betti_eq_of_equiv e he i).symm (prevRank_eq_of_equiv e he i).symm]
    rcases C.blockEquiv i k with (j | j) | j
    · exact congrFun (he i _) _
    · rfl
    · rcases i with _ | i
      · exact j.elim0
      · rfl
  rw [← Matrix.det_submatrix_equiv_self (finCongr hr), h, Matrix.det_mul, Matrix.det_transpose,
    LinearMap.det_toMatrix', mul_comm]

/-- An isomorphism of complexes multiplies the torsion by the alternating product of its
determinants. -/
theorem torsion_mapHomologyBasis (hb : C.HomologyBasis) {L : ℕ} (hL : C.length ≤ L)
    (hL' : D.length ≤ L) :
    D.torsion (mapHomologyBasis e he hb) = (∏ i ∈ range (L + 1),
      LinearMap.det (castEndomorphism e i) ^ ((-1 : ℤ) ^ (i + 1))) * C.torsion hb := by
  obtain ⟨A⟩ := C.nonempty_adaptedLifts hb
  rw [← A.value_eq_torsion, ← (A.map e he).value_eq_torsion, A.value_eq_prod_range hL,
    (A.map e he).value_eq_prod_range hL', ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [det_map_matrix, mul_zpow]

end Field

/-- The sign by which a change of bases by a permutation and signs changes the torsion. -/
def monomialSign {r r' : ℕ → ℕ} (π : ∀ i, Fin (r i) ≃ Fin (r' i)) (ε : ∀ i, Fin (r i) → ℤˣ)
    (L : ℕ) : ℤˣ :=
  ∏ i ∈ range (L + 1),
    Equiv.Perm.sign ((π i).trans (finCongr (Fin.equiv_iff_eq.1 ⟨π i⟩).symm)) * ∏ k, ε i k

section

variable {F : Type*} [Field F] {C D : BasedChainComplex F}
  {π : ∀ i, Fin (C.rank i) ≃ Fin (D.rank i)} {ε : ∀ i, Fin (C.rank i) → ℤˣ}

theorem det_castEndomorphism_monomialEquiv (i : ℕ) :
    LinearMap.det (castEndomorphism (monomialEquiv π ε) i) =
      (((Equiv.Perm.sign ((π i).trans (finCongr (Fin.equiv_iff_eq.1 ⟨π i⟩).symm)) *
        ∏ k, ε i k : ℤˣ) : ℤ) : F) := by
  set σ : Equiv.Perm (Fin (C.rank i)) :=
    (π i).trans (finCongr (Fin.equiv_iff_eq.1 ⟨π i⟩).symm)
  have h : LinearMap.toMatrix' (castEndomorphism (monomialEquiv π ε) i) =
      (Matrix.diagonal fun k => ((ε i k : ℤ) : F)).submatrix σ.symm id := by
    ext m j
    rw [LinearMap.toMatrix'_apply, Matrix.submatrix_apply, id, Matrix.diagonal_apply]
    show monomialEquiv π ε i _ _ = _
    rw [monomialEquiv_apply]
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]
    rfl
  rw [← LinearMap.det_toMatrix', h, Matrix.det_permute, Equiv.Perm.sign_symm, Matrix.det_diagonal]
  push_cast [Units.coe_prod]
  ring

theorem torsion_monomial
    (he : ∀ i x, D.d i (monomialEquiv π ε (i + 1) x) = monomialEquiv π ε i (C.d i x))
    (hb : C.HomologyBasis) {L : ℕ} (hL : C.length ≤ L) (hL' : D.length ≤ L) :
    D.torsion (mapHomologyBasis _ he hb) = ((monomialSign π ε L : ℤ) : F) * C.torsion hb := by
  rw [torsion_mapHomologyBasis _ he hb hL hL', monomialSign, Units.coe_prod, Int.cast_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [det_castEndomorphism_monomialEquiv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign ((π i).trans (finCongr
    (Fin.equiv_iff_eq.1 ⟨π i⟩).symm)) * ∏ k, ε i k) with h | h <;>
    rcases neg_one_pow_eq_or ℤ (i + 1) with h' | h' <;> simp [h, h', inv_neg]

end

variable {R : Type*} [CommRing R] {C D : BasedChainComplex R}
  {π : ∀ i, Fin (C.rank i) ≃ Fin (D.rank i)} {ε : ∀ i, Fin (C.rank i) → ℤˣ}

/-- The torsion over a field times the sign of the sign-refined torsion over the reals does not
change under permutations and changes of sign of the basis vectors, when the bases of the real
homology determine one orientation. -/
theorem sign_mul_torsion_eq_of_monomial
    (hd : ∀ i k j, D.differential i (π i k) (π (i + 1) j)
      = ((ε i k * ε (i + 1) j : ℤˣ) : ℤ) • C.differential i k j)
    {F : Type*} [Field F] (f : R →+* ℝ) (g : R →+* F)
    (hev : Even (∑ i ∈ range (C.length + 1), C.rank i))
    (hb : (C.baseChange f).HomologyBasis) (hb' : (D.baseChange f).HomologyBasis)
    (hpos : 0 < ∏ i ∈ range (C.length + 1), (hb i).det fun j =>
      (homologyEquiv _ (d_monomialEquiv_baseChange f hd) i).symm
        (hb' i (Fin.cast
          (betti_eq_of_equiv _ (d_monomialEquiv_baseChange f hd) i).symm j)))
    (hC : (C.baseChange g).IsAcyclic) (hD : (D.baseChange g).IsAcyclic) :
    ((SignType.sign ((D.baseChange f).signRefinedTorsion hb') : ℤ) : F) * hD.torsion
      = ((SignType.sign ((C.baseChange f).signRefinedTorsion hb) : ℤ) : F) * hC.torsion := by
  have he := d_monomialEquiv_baseChange f hd
  have hg := d_monomialEquiv_baseChange g hd
  set L := max C.length D.length
  have hL : C.length ≤ L := le_max_left _ _
  have hL' : D.length ≤ L := le_max_right _ _
  have hrank : ∀ i, D.rank i = C.rank i := fun i => (Fin.equiv_iff_eq.1 ⟨π i⟩).symm
  have hrk : ∑ i ∈ range (D.length + 1), D.rank i = ∑ i ∈ range (C.length + 1), C.rank i := by
    rw [sum_subset (range_subset_range.2 (Nat.succ_le_succ hL')) fun j _ hj =>
        D.rank_eq_zero j (by simp at hj; omega),
      sum_subset (range_subset_range.2 (Nat.succ_le_succ hL)) fun j _ hj =>
        C.rank_eq_zero j (by simp at hj; omega)]
    exact sum_congr rfl fun i _ => hrank i
  have hsign : (-1 : ℝ) ^ (D.baseChange f).signExponent
      = (-1) ^ (C.baseChange f).signExponent := by
    rw [neg_one_pow_signExponent (C := D.baseChange f) hL' (hrk.symm ▸ hev),
      neg_one_pow_signExponent (C := C.baseChange f) hL hev]
    simp only [betti_eq_of_equiv _ he]
    simp only [baseChange, hrank]
  have hdet : ∀ i, ((mapHomologyBasis _ he hb) i).det (hb' i) = (hb i).det fun j =>
      (homologyEquiv _ he i).symm (hb' i (Fin.cast (betti_eq_of_equiv _ he i).symm j)) :=
      fun i => by
    rw [mapHomologyBasis, Basis.det_reindex, Basis.det_map]
    rfl
  have hone : ∀ i, C.length < i → ((mapHomologyBasis _ he hb) i).det (hb' i) = 1 := fun i hi =>
    (hdet i).trans (det_eq_one_of_length_lt (C := C.baseChange f) hb hi _)
  set δ := fun i => ((mapHomologyBasis _ he hb) i).det (hb' i)
  have hδ : 0 < ∏ i ∈ range (D.length + 1), δ i ^ ((-1 : ℤ) ^ (i + 1)) := by
    have hP : 0 < ∏ i ∈ range (D.length + 1), δ i := by
      rw [prod_subset (range_subset_range.2 (Nat.succ_le_succ hL')) fun i _ hi =>
        det_eq_one_of_length_lt (C := D.baseChange f) _
          (Nat.lt_of_succ_le (Nat.le_of_not_lt fun h => hi (Finset.mem_range.2 h))) _]
      rw [← prod_subset (range_subset_range.2 (Nat.succ_le_succ hL)) fun i _ hi =>
        hone i (Nat.lt_of_succ_le (Nat.le_of_not_lt fun h => hi (Finset.mem_range.2 h)))]
      simpa only [δ, hdet] using hpos
    refine pos_of_mul_pos_left ?_ hP.le
    rw [← prod_mul_distrib]
    refine prod_pos fun i hi => ?_
    have h0 : δ i ≠ 0 := prod_ne_zero_iff.1 hP.ne' i hi
    rcases neg_one_pow_eq_or ℤ (i + 1) with h | h <;> rw [h]
    · rw [zpow_one]; exact mul_self_pos.2 h0
    · simp [h0]
  have hf : (D.baseChange f).torsion (mapHomologyBasis _ he hb)
      = ((monomialSign π ε L : ℤ) : ℝ) * (C.baseChange f).torsion hb :=
    torsion_monomial he hb (C := C.baseChange f) (D := D.baseChange f) hL hL'
  have hTg : hD.torsion = ((monomialSign π ε L : ℤ) : F) * hC.torsion := by
    rw [IsAcyclic.torsion, IsAcyclic.torsion, ← hD.homologyBasis_eq (mapHomologyBasis _ hg _)]
    exact torsion_monomial hg _ (C := C.baseChange g) (D := D.baseChange g) hL hL'
  rw [signRefinedTorsion, signRefinedTorsion, hsign,
    torsion_eq_prod_det_mul (mapHomologyBasis _ he hb) hb', hf, hTg, sign_mul, sign_mul,
    sign_mul, sign_mul]
  erw [sign_pos hδ, one_mul]
  rcases Int.units_eq_one_or (monomialSign π ε L) with h | h <;> simp [h]

theorem isAcyclic_baseChange_iff_of_monomial
    (hd : ∀ i k j, D.differential i (π i k) (π (i + 1) j)
      = ((ε i k * ε (i + 1) j : ℤˣ) : ℤ) • C.differential i k j)
    {S : Type*} [CommRing S] (g : R →+* S) :
    (C.baseChange g).IsAcyclic ↔ (D.baseChange g).IsAcyclic :=
  isAcyclic_iff_of_equiv _ (d_monomialEquiv_baseChange g hd)

end Canon.BasedChainComplex

end

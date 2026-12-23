/-
Ground states of diagonal interactions and their images under automorphisms.
-/
import Canon.Lemmas.Quantum.Lattice.ProductState

/-!
# Diagonal interactions

For an interaction of finitely many diagonal terms near every volume, the all-zero product state is
a ground state with the inequality of a gap as soon as every finite excitation costs a fixed
energy. For one-site terms this state is the only ground state. Ground states are carried along
automorphisms that keep the local elements and map terms to terms.

## Main results

* `Quantum.Lattice.IsVacuum.isGroundState_and_gap`: the criterion for the all-zero state.
* `Quantum.Lattice.IsVacuum.eq_of_isGroundState_onSite`: one-site terms.
* `Quantum.Lattice.IsGroundState.map`: transport.
-/

open Filter Topology
open scoped ComplexOrder

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The operator of a volume that is diagonal with the values `E`. -/
noncomputable def diagonalOp (X : Finset V) (E : (∀ _ : X, Fin n) → ℝ) :
    VolumeOp (fun _ => n) X :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.diagonal fun u => (E u : ℂ))

/-- The matrix of a diagonal operator. -/
theorem opMatrix_diagonalOp (X : Finset V) (E : (∀ _ : X, Fin n) → ℝ) :
    opMatrix (diagonalOp X E) = Matrix.diagonal fun u => (E u : ℂ) :=
  StarAlgEquiv.symm_apply_apply _ _

/-- A diagonal operator with real values is self-adjoint. -/
theorem isSelfAdjoint_diagonalOp (X : Finset V) (E : (∀ _ : X, Fin n) → ℝ) :
    IsSelfAdjoint (diagonalOp X E) := by
  rw [IsSelfAdjoint, diagonalOp, ← map_star, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 2
  funext u
  simp

/-- A diagonal operator commutes with a single entry up to the difference of its two values. -/
theorem commutator_diagonalOp (X : Finset V) (E : (∀ _ : X, Fin n) → ℝ) (u v : ∀ _ : X, Fin n) :
    diagonalOp X E * matrixUnit X u v - matrixUnit X u v * diagonalOp X E =
      ((E u - E v : ℝ) : ℂ) • matrixUnit (d := fun _ => n) X u v := by
  rw [diagonalOp, matrixUnit, ← map_mul, ← map_mul, ← map_sub, ← map_smul]
  congr 1
  ext a b
  simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply,
    Matrix.smul_apply, smul_eq_mul]
  split_ifs with h
  · rw [← h.1, ← h.2]
    push_cast
    ring
  · simp

/-- Inclusion into the same volume changes nothing. -/
theorem includeOp_of_refl {X : Finset V} (h : X ⊆ X) (a : VolumeOp (fun _ => n) X) :
    includeOp h a = a :=
  opMatrix_injective (Matrix.ext fun u v => by
    rw [opMatrix_includeOp, if_pos fun i hi => absurd i.2 hi])

variable {A : Type*} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {Φ : ∀ X : Finset V, VolumeOp (fun _ => n) X}

/-- The Hamiltonian of a volume is the sum of its terms. -/
theorem apply_volumeHamiltonian (hι : IsQuasiLocalAlgebra (fun _ => n) ι) (Λ : Finset V) :
    ι Λ (volumeHamiltonian Φ Λ) = ∑ Z ∈ Λ.powerset, ι Z (Φ Z) := by
  rw [volumeHamiltonian, map_sum, ← Finset.sum_coe_sort Λ.powerset]
  exact Finset.sum_congr rfl fun Z _ => hι.apply_includeOp _ _

/-- With finitely many terms near `X` the commutator settles in the volume containing them. -/
theorem tendsto_commutator (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {X Y : Finset V} (hXY : X ⊆ Y)
    (hY : ∀ Z, Φ Z ≠ 0 → ¬ Disjoint Z X → Z ⊆ Y) (a : VolumeOp (fun _ => n) X) :
    Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
      atTop (𝓝 (ι Y (volumeHamiltonian Φ Y * includeOp hXY a -
        includeOp hXY a * volumeHamiltonian Φ Y))) := by
  refine tendsto_const_nhds.congr' ((eventually_ge_atTop Y).mono fun Λ hΛ => ?_)
  simp only [map_sub, map_mul, hι.apply_includeOp, apply_volumeHamiltonian hι]
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_subset (Finset.powerset_mono.2 hΛ) fun Z _ hZ => ?_
  rw [sub_eq_zero]
  rcases eq_or_ne (Φ Z) 0 with h | h
  · rw [h, map_zero, zero_mul, mul_zero]
  · exact (hι.commute_apply (not_not.1 fun hd => hZ (Finset.mem_powerset.2 (hY Z h hd))) _ _).eq

/-- The diagonal energy of a volume. -/
theorem opMatrix_volumeHamiltonian (E : ∀ Z : Finset V, (∀ _ : Z, Fin n) → ℝ)
    (hΦ : ∀ Z, Φ Z = diagonalOp Z (E Z)) (Y : Finset V) :
    opMatrix (volumeHamiltonian Φ Y) = Matrix.diagonal fun u => ((∑ Z : Y.powerset,
      E Z.1 fun i => u ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩ : ℝ) : ℂ) := by
  ext u v
  rw [volumeHamiltonian]
  simp only [opMatrix, map_sum, Matrix.sum_apply]
  change ∑ Z : Y.powerset, opMatrix (includeOp _ (Φ Z.1)) u v = _
  simp only [opMatrix_includeOp, hΦ, opMatrix_diagonalOp, Matrix.diagonal_apply]
  rcases eq_or_ne u v with rfl | huv
  · simp
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun Z _ => ?_
    split_ifs with h1 h2
    · refine absurd (funext fun i => ?_) huv
      by_cases hi : (i : V) ∈ Z.1
      · exact congrFun h2 ⟨i, hi⟩
      · exact h1 i hi
    all_goals rfl

variable [NeZero n] {ω : A →ₗ[ℂ] ℂ}

/-- The all-zero state is a ground state with the gap inequality when every finite excitation
costs at least `γ`. -/
theorem IsVacuum.isGroundState_and_gap (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hω : IsVacuum ι ω) (E : ∀ Z : Finset V, (∀ _ : Z, Fin n) → ℝ)
    (hΦ : ∀ Z, Φ Z = diagonalOp Z (E Z)) {γ : ℝ} (hγ : 0 < γ) (N : Finset V → Finset V)
    (hN : ∀ X, X ⊆ N X) (hN' : ∀ X Z, Φ Z ≠ 0 → ¬ Disjoint Z X → Z ⊆ N X)
    (hgap : ∀ X (u : ∀ _ : N X, Fin n), (∀ i : N X, (i : V) ∉ X → u i = 0) → u ≠ (fun _ => 0) →
      γ ≤ ∑ Z : (N X).powerset,
        (E Z.1 (fun i => u ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩) - E Z.1 fun _ => 0)) :
    IsGroundState ι Φ ω ∧ ∀ (X : Finset V) (a : VolumeOp (fun _ => n) X) (b : A),
      Tendsto (fun Λ => ι Λ (volumeHamiltonian Φ Λ) * ι X a - ι X a * ι Λ (volumeHamiltonian Φ Λ))
        atTop (𝓝 b) →
      γ * ((ω (star (ι X a) * ι X a)).re - ‖ω (ι X a)‖ ^ 2) ≤ (ω (star (ι X a) * b)).re := by
  have key : ∀ (X : Finset V) (a : VolumeOp (fun _ => n) X),
      ∃ (w : (∀ _ : N X, Fin n) → ℂ) (F : (∀ _ : N X, Fin n) → ℝ),
        ω (ι X a) = w (fun _ => 0) ∧ ω (star (ι X a) * ι X a) = ∑ u, star (w u) * w u ∧
        ω (star (ι X a) * ι (N X) (volumeHamiltonian Φ (N X) * includeOp (hN X) a -
          includeOp (hN X) a * volumeHamiltonian Φ (N X))) =
          ∑ u, star (w u) * w u * ((F u - F fun _ => 0 : ℝ) : ℂ) ∧
        ∀ u, u ≠ (fun _ => 0) → w u ≠ 0 → γ ≤ F u - F fun _ => 0 := fun X a => by
    set c := includeOp (hN X) a with hc
    have hs : opMatrix (star c) = star (opMatrix c) := by
      conv_lhs => rw [show c = Matrix.toEuclideanCLM (𝕜 := ℂ) (opMatrix c) from
        (StarAlgEquiv.apply_symm_apply _ c).symm, ← map_star]
      exact StarAlgEquiv.symm_apply_apply _ _
    refine ⟨fun u => opMatrix c u fun _ => 0,
      fun u => ∑ Z : (N X).powerset, E Z.1 fun i => u ⟨i, Finset.mem_powerset.1 Z.2 i.2⟩,
      ?_, ?_, ?_, fun u hu hw => ?_⟩
    · rw [← hι.apply_includeOp (hN X), hω.apply_local]
    · rw [← hι.apply_includeOp (hN X), ← map_star, ← map_mul, hω.apply_local, ← hc]
      simp only [opMatrix, map_mul, Matrix.mul_apply]
      change ∑ u, opMatrix (star c) _ u * opMatrix c u _ = _
      rw [hs]
      rfl
    · rw [← hι.apply_includeOp (hN X), ← map_star, ← map_mul, hω.apply_local, ← hc]
      simp only [opMatrix, map_mul, map_sub, Matrix.mul_apply, Matrix.sub_apply]
      change ∑ u, opMatrix (star c) _ u * (∑ v, opMatrix (volumeHamiltonian Φ (N X)) u v *
        opMatrix c v _ - ∑ v, opMatrix c u v * opMatrix (volumeHamiltonian Φ (N X)) v _) = _
      rw [hs, opMatrix_volumeHamiltonian E hΦ]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp [Matrix.diagonal_apply, Matrix.star_apply, opMatrix]
      ring
    · rw [← Finset.sum_sub_distrib]
      refine hgap X u (fun i hi => ?_) hu
      by_contra hne
      refine hw ?_
      show opMatrix c u _ = 0
      rw [hc, opMatrix_includeOp, if_neg fun h => hne (h i hi)]
  have hlim := fun (X : Finset V) a => tendsto_commutator (Φ := Φ) hι (hN X) (hN' X) a
  have hpos : ∀ (X : Finset V) (a : VolumeOp (fun _ => n) X), ∃ r t : ℝ, 0 ≤ r ∧
      γ * ((ω (star (ι X a) * ι X a)).re - ‖ω (ι X a)‖ ^ 2) ≤ r ∧
      t = (ω (star (ι X a) * ι X a)).re ∧
      ω (star (ι X a) * ι (N X) (volumeHamiltonian Φ (N X) * includeOp (hN X) a -
          includeOp (hN X) a * volumeHamiltonian Φ (N X))) = r := fun X a => by
    obtain ⟨w, F, h0, h1, h2, h3⟩ := key X a
    refine ⟨∑ u, Complex.normSq (w u) * (F u - F fun _ => 0), _, Finset.sum_nonneg fun u _ => ?_,
      ?_, rfl, ?_⟩
    · rcases eq_or_ne u (fun _ => 0) with rfl | hu
      · simp
      · rcases eq_or_ne (w u) 0 with hw | hw
        · simp [hw]
        · exact mul_nonneg (Complex.normSq_nonneg _) (hγ.le.trans (h3 u hu hw))
    · rw [h0, h1, Complex.re_sum, Complex.sq_norm,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (0 : Fin n))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (fun _ => (0 : Fin n))), sub_self, mul_zero,
        zero_add]
      simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      rw [add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => ?_
      rcases eq_or_ne (w u) 0 with hw | hw
      · simp [hw]
      · rw [mul_comm γ]
        exact mul_le_mul_of_nonneg_left (h3 u (Finset.ne_of_mem_erase hu) hw)
          (Complex.normSq_nonneg _)
    · rw [h2]
      push_cast
      exact Finset.sum_congr rfl fun u _ => by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self]
  refine ⟨⟨hι, hω.isState, fun Z => hΦ Z ▸ isSelfAdjoint_diagonalOp Z _, fun X a =>
    ⟨_, hlim X a, ?_⟩⟩, fun X a b hb => ?_⟩
  · obtain ⟨r, -, hr, -, -, he⟩ := hpos X a
    rw [he]
    exact Complex.zero_le_real.2 hr
  · obtain ⟨r, -, -, hr, -, he⟩ := hpos X a
    rw [tendsto_nhds_unique hb (hlim X a), he, Complex.ofReal_re]
    exact hr

variable (n) in
/-- The one-site term of weight `c`: the weight on the configurations other than zero of a set
that is a single site. -/
noncomputable def siteEnergy (c : Finset V → ℝ) (Z : Finset V) : (∀ _ : Z, Fin n) → ℝ :=
  fun u => if Z.card = 1 ∧ u ≠ (fun _ => 0) then c Z else 0

/-- One-site terms of positive weights have no other ground state. -/
theorem IsVacuum.eq_of_isGroundState_onSite (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    (hω : IsVacuum ι ω) {c : Finset V → ℝ} (hc : ∀ p, 0 < c {p}) {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsGroundState ι (fun Z => diagonalOp Z (siteEnergy n c Z)) φ) : φ = ω := by
  have h1 : ∀ p, φ (ι {p} (vacuumProj n {p})) = 1 := fun p => by
    set z : ∀ _ : ({p} : Finset V), Fin n := fun _ => 0 with hz
    have hzero : ∀ u, u ≠ z → φ (ι {p} (matrixUnit {p} u u)) = 0 := fun u hu => by
      obtain ⟨b, hb, hb0⟩ := hφ.nonneg {p} (matrixUnit {p} z u)
      have hH : volumeHamiltonian (fun Z => diagonalOp Z (siteEnergy n c Z)) {p} =
          diagonalOp {p} (fun a => if a = z then 0 else c {p}) := by
        refine opMatrix_injective ?_
        rw [opMatrix_volumeHamiltonian _ (fun _ => rfl), opMatrix_diagonalOp]
        congr 1
        funext a
        congr 1
        rw [Finset.sum_eq_single (⟨{p}, by simp⟩ : ({p} : Finset V).powerset)
          (fun Z _ hne => ?_) (by simp)]
        · simp [siteEnergy, z]
        · have : Z.1 = ∅ := (Finset.subset_singleton_iff.1
            (Finset.mem_powerset.1 Z.2)).resolve_right fun h => hne (Subtype.ext h)
          simp [siteEnergy, this]
      have hbe : b = ((-(c {p}) : ℝ) : ℂ) • ι {p} (matrixUnit {p} z u) := by
        refine tendsto_nhds_unique hb ?_
        have hlim := tendsto_commutator (Φ := fun Z => diagonalOp Z (siteEnergy n c Z)) hι
          (subset_refl ({p} : Finset V)) (fun Z hZ hd => ?_) (matrixUnit {p} z u)
        · rwa [hH, includeOp_of_refl, commutator_diagonalOp, if_pos rfl, if_neg hu, zero_sub,
            map_smul] at hlim
        · have h1 : Z.card = 1 := by
            by_contra h
            refine hZ (opMatrix_injective ?_)
            rw [opMatrix_diagonalOp]
            ext a b
            simp [siteEnergy, h, opMatrix]
          obtain ⟨q, rfl⟩ := Finset.card_eq_one.1 h1
          simpa using hd
      have hp : 0 ≤ φ (ι {p} (matrixUnit {p} u u)) := by
        have := hφ.isState.apply_star_mul_self_nonneg (ι {p} (matrixUnit {p} z u))
        rwa [← map_star, ← map_mul, star_matrixUnit, matrixUnit_mul, if_pos rfl] at this
      rw [hbe, mul_smul_comm, map_smul, ← map_star, ← map_mul, star_matrixUnit, matrixUnit_mul,
        if_pos rfl, smul_eq_mul] at hb0
      obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ φ (ι {p} (matrixUnit {p} u u)) = r :=
        ⟨_, (Complex.nonneg_iff.1 hp).1, (Complex.ext rfl (by simp [(Complex.nonneg_iff.1 hp).2]))⟩
      rw [hr, ← Complex.ofReal_mul, Complex.zero_le_real] at hb0
      rw [hr, show r = 0 by nlinarith [hc p], Complex.ofReal_zero]
    have hP : vacuumProj n ({p} : Finset V) = matrixUnit {p} z z :=
      opMatrix_injective (by rw [opMatrix_vacuumProj, opMatrix_matrixUnit])
    have := congrArg (φ ∘ ι {p}) (sum_matrixUnit_self (d := fun _ => n) ({p} : Finset V))
    simp only [Function.comp_apply, map_sum, map_one, hφ.isState.apply_one] at this
    rwa [Finset.sum_eq_single z (fun u _ hu => hzero u hu) (by simp), ← hP] at this
  refine IsVacuum.ext hι hω ⟨hφ.isState, fun X => ?_⟩
  induction X using Finset.induction_on with
  | empty =>
    rw [show vacuumProj n (∅ : Finset V) = 1 from (congrArg productOp
      (funext fun x => absurd x.2 (Finset.notMem_empty _))).trans productOp_one, map_one,
      hφ.isState.apply_one]
  | @insert p X hp ih =>
    have hs : vacuumProj n (insert p X) = includeOp (by simp) (vacuumProj n {p}) *
        includeOp (Finset.subset_insert p X) (vacuumProj n X) :=
      productOp_eq_mul (d := fun _ : V => n) (by simp) (Finset.subset_insert p X)
        (Finset.disjoint_singleton_left.2 hp) (Finset.insert_eq p X).symm _
    rw [hs, map_mul, hι.apply_includeOp, hι.apply_includeOp,
      (hφ.isState.apply_compress ((isStarProjection_vacuumProj _).map _) (h1 p) _).1, ih]

section Transport

variable {d : V → ℕ} {κ : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
  {P Q : ∀ X : Finset V, VolumeOp d X}

/-- An automorphism that maps terms to terms and keeps the local elements maps a ground state to
one. -/
theorem IsGroundState.map {φ : A →ₗ[ℂ] ℂ} (h : IsGroundState κ P φ) (e : A ≃⋆ₐ[ℂ] A)
    (hQ : ∀ X, IsSelfAdjoint (Q X)) (he : ∀ Z, e (κ Z (P Z)) = κ Z (Q Z))
    (hloc : ∀ X a, ∃ Y b, e.symm (κ X a) = κ Y b) :
    IsGroundState κ Q (φ.comp e.symm.toAlgEquiv.toLinearMap) := by
  refine ⟨h.isQuasiLocalAlgebra, ⟨fun a => ?_, ?_⟩, hQ, fun X a => ?_⟩
  · change 0 ≤ φ (e.symm (star a * a))
    rw [map_mul, map_star]
    exact h.isState.apply_star_mul_self_nonneg _
  · change φ (e.symm 1) = 1
    rw [map_one, h.isState.apply_one]
  · obtain ⟨Y, a', ha⟩ := hloc X a
    obtain ⟨b, hb, hb0⟩ := h.nonneg Y a'
    refine ⟨e b, ((StarAlgEquiv.isometry e).continuous.tendsto b |>.comp hb).congr fun Λ => ?_, ?_⟩
    · have hH : e (κ Λ (volumeHamiltonian P Λ)) = κ Λ (volumeHamiltonian Q Λ) := by
        simp only [volumeHamiltonian, map_sum, h.isQuasiLocalAlgebra.apply_includeOp, he]
      rw [Function.comp_apply, map_sub, map_mul, map_mul, hH, ← ha, StarAlgEquiv.apply_symm_apply]
    · change 0 ≤ φ (e.symm (star (κ X a) * e b))
      rwa [map_mul, map_star, ha, StarAlgEquiv.symm_apply_apply]

end Transport

section Scalar

variable {d : V → ℕ} {κ : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
  {P : ∀ X : Finset V, VolumeOp d X}

/-- Scalar terms leave every commutator with the Hamiltonian as it is. -/
theorem commutator_add_scalar (hκ : IsQuasiLocalAlgebra d κ) (c : Finset V → ℂ) (Λ : Finset V)
    (a : A) :
    κ Λ (volumeHamiltonian (fun Z => P Z + c Z • 1) Λ) * a -
        a * κ Λ (volumeHamiltonian (fun Z => P Z + c Z • 1) Λ) =
      κ Λ (volumeHamiltonian P Λ) * a - a * κ Λ (volumeHamiltonian P Λ) := by
  simp [volumeHamiltonian, hκ.apply_includeOp, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_add_distrib]

/-- So they change neither ground states nor gaps. -/
theorem IsGroundState.add_scalar {φ : A →ₗ[ℂ] ℂ} (h : IsGroundState κ P φ) (c : Finset V → ℝ) :
    IsGroundState κ (fun Z => P Z + (c Z : ℂ) • 1) φ :=
  ⟨h.isQuasiLocalAlgebra, h.isState,
    fun Z => by
      have h1 : star ((c Z : ℂ) • (1 : VolumeOp d Z)) = (c Z : ℂ) • 1 := by
        rw [← map_one (Matrix.toEuclideanCLM (𝕜 := ℂ)), ← map_smul, ← map_star]
        simp
      show star (P Z + (c Z : ℂ) • 1) = P Z + (c Z : ℂ) • 1
      rw [ContinuousLinearMap.star_eq_adjoint, map_add, ← ContinuousLinearMap.star_eq_adjoint,
        ← ContinuousLinearMap.star_eq_adjoint, h1, show star (P Z) = P Z from h.isSelfAdjoint Z],
    fun X a => by simpa [commutator_add_scalar h.isQuasiLocalAlgebra] using h.nonneg X a⟩

end Scalar

end Quantum.Lattice

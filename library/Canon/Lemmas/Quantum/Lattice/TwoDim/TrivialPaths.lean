/-
Gapped paths between trivial interactions on the square lattice.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Lemmas.Quantum.Lattice.DiagonalGap
import Canon.Lemmas.Quantum.Lattice.DiagonalGround
import Canon.Lemmas.Quantum.Lattice.TwoDim.GappedPath
import Canon.Lemmas.Quantum.Lattice.TwoDim.TailNorm
import Canon.Lemmas.Quantum.Lattice.TwoDim.TrivialPhase
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Gapped paths between trivial interactions

A trivial interaction is on-site with one Hermitian matrix at every site whose least eigenvalue is
simple.  Two of them are joined by a gapped path: the eigenvalues move linearly and the eigenbasis
along a one-parameter group of unitaries, and the ground state is the product state carried by
the on-site automorphism, which is differentiable on almost local elements because the derivative
on a volume grows at most linearly with its size.

## Main results

* `Matrix.exists_expPropagator_eq`: a unitary of a finite-dimensional space is an exponential.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_deriv_onSite`: the product state along a curve of
  on-site unitaries.
* `Quantum.Lattice.IsQuasiLocalAlgebra.exists_isGappedPath_onSite`: trivial interactions are
  joined by gapped paths.
-/

open Filter Topology Set LatticeDynamics
open scoped ENNReal ComplexOrder


/-- A unitary operator of a finite-dimensional space is the value at time one of the propagator of
a self-adjoint operator. -/
theorem Matrix.exists_expPropagator_eq {n : ℕ} (u : unitary
    (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) :
    ∃ K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n),
        IsSelfAdjoint K ∧ expPropagator K 1 = u := by
  have hfin :
      (spectrum ℂ (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))).Finite := by
    have := Matrix.finite_spectrum ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm
        (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    rwa [← AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm
        (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))]
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ Set.Ico (0 : ℝ) 1,
      Complex.exp (Complex.I * θ) ∉ spectrum ℂ (u :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
    by_contra! h
    refine (Set.Ico_infinite (zero_lt_one (α := ℝ))) (Set.Finite.of_finite_image
      (hfin.subset (image_subset_iff.2 h)) fun a ha b hb hab => ?_)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hab
    have hk' : a = b + k * (2 * Real.pi) := by
      have := congrArg Complex.im hk
      simp at this
      linarith
    have : (k : ℝ) = 0 := by
      have h1 : |(k : ℝ)| * (2 * Real.pi) < 1 := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul,
          show (k : ℝ) * (2 * Real.pi) = a - b by linarith,
          abs_lt]
        constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      by_contra hne
      have h2 : (1 : ℝ) ≤ |(k : ℝ)| := by
        exact_mod_cast Int.one_le_abs (by exact_mod_cast hne : k ≠ 0)
      nlinarith [Real.two_le_pi]
    rw [hk', this, zero_mul, add_zero]
  set c : ℂ := Complex.exp (Complex.I * θ) with hc
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  have hcc : c * starRingEnd ℂ c = 1 := by
    rw [hc, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  have hvmem : (-c⁻¹) • (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∈ unitary
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
    refine Unitary.smul_mem_of_mem ?_ u.2
    have h1 : c⁻¹ = starRingEnd ℂ c := inv_eq_of_mul_eq_one_right hcc
    rw [h1, Unitary.mem_iff]
    simp only [star_neg, Complex.star_def, Complex.conj_conj, neg_mul_neg]
    exact ⟨hcc, by rwa [mul_comm]⟩
  set v : unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := ⟨_, hvmem⟩
  have hv : ‖((v : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) - 1)‖ < 2 := by
    rw [Unitary.norm_sub_one_lt_two_iff v.2]
    intro h
    refine hθ ?_
    have hu : (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = Units.mk0 (-c)
        (neg_ne_zero.2 hc0) • (v : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
      simp [v, Units.smul_def, smul_smul, hc0]
    rw [hu]
    have := spectrum.smul_mem_smul_iff (a := (v :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) (s := (-1 : ℂ))
      (r := Units.mk0 (-c) (neg_ne_zero.2 hc0))
    have h' := this.2 h
    simp only [Units.smul_def, Units.val_mk0, smul_eq_mul, neg_mul_neg, mul_one] at h' ⊢
    exact h'
  set L : selfAdjoint (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
      Unitary.argSelfAdjoint v
  refine ⟨-((L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) +
      ((θ + Real.pi : ℝ) : ℂ) • 1), ?_, ?_⟩
  · exact (L.2.add (IsSelfAdjoint.smul (by simp [isSelfAdjoint_iff])
      (IsSelfAdjoint.one _))).neg
  · let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
        .restrictScalars ℚ ℂ _
    have hv' : NormedSpace.exp (Complex.I • (L :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) = v := by
      rw [← selfAdjoint.expUnitary_coe, expUnitary_argSelfAdjoint hv]
    rw [expPropagator, Complex.ofReal_one, mul_one, smul_neg, neg_neg, smul_add,
      NormedSpace.exp_add_of_commute ((Commute.one_right _).smul_left _
        |>.smul_right _ |>.smul_right _),
      hv', smul_smul, ← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
      ← Complex.exp_eq_exp_ℂ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    change Complex.exp _ • ((-c⁻¹) • (u : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
        = u
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, ← hc, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I, smul_smul]
    simp [hc0]

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {V : Type*} [DecidableEq V] {n : ℕ}

/-- The operators of one site as those of its volume, a star homomorphism. -/
noncomputable def siteHom (x : V) : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    →⋆ₐ[ℂ] VolumeOp (fun _ : V => n) {x} where
  toFun b := singleSiteOp x ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm b)
  map_one' := by rw [map_one, singleSiteOp_one]
  map_mul' a b := by rw [map_mul, singleSiteOp_mul]
  map_zero' := by
    rw [map_zero, ← zero_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ), singleSiteOp_smul]
    exact zero_smul ℂ (singleSiteOp (V := V) x (1 : Matrix (Fin n) (Fin n) ℂ))
  map_add' a b := by
    have h := singleSiteOp_sum x Finset.univ
      ![(Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm a,
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm b]
    simpa [Fin.sum_univ_two] using h
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, singleSiteOp_smul, singleSiteOp_one,
      Algebra.algebraMap_eq_smul_one]
  map_star' b := by
    rw [star_singleSiteOp]
    exact congrArg (singleSiteOp x)
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm.map_star' b)

/-- The on-site interaction with one matrix at every site. -/
noncomputable def onSiteTerm (b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (Z : Finset V) : VolumeOp (fun _ : V => n) Z :=
  if Z.card = 1 then productOp fun _ => (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm b
  else 0

/-- The term of a site. -/
theorem onSiteTerm_singleton (b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (x : V) : onSiteTerm b {x} = siteHom x b := by
  rw [onSiteTerm, if_pos (Finset.card_singleton x)]
  rfl

/-- A term is a contraction of the matrix that vanishes unless the volume is a site. -/
theorem exists_clm_onSiteTerm (Z : Finset V) :
    ∃ L : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ] VolumeOp
        (fun _ : V => n) Z,
      (∀ b, onSiteTerm b Z = L b) ∧ (∀ b, ‖L b‖ ≤ ‖b‖) ∧ (Z.card ≠ 1 → L = 0) := by
  by_cases h : Z.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    have hle : ∀ b, ‖siteHom (V := V) (n := n) x b‖ ≤ ‖b‖ := fun b =>
      NonUnitalStarAlgHom.norm_apply_le (siteHom (V := V) (n := n) x) b
    exact ⟨((siteHom x).toAlgHom.toLinearMap.mkContinuous 1
      fun b => by simpa using hle b).restrictScalars ℝ, fun b => onSiteTerm_singleton b x, hle,
      fun h' => absurd h h'⟩
  · exact ⟨0, fun b => by simp [onSiteTerm, h], fun b => by simp, fun _ => rfl⟩

variable [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- A diagonal on-site interaction with simple least entry at `0` has the vacuum as its only
ground state. -/
theorem eq_vacuum_of_isGroundState (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {ω φ : A →ₗ[ℂ] ℂ}
    (hω : IsVacuum ι ω) (e : Fin n → ℝ) (he : ∀ k, k ≠ 0 → e 0 < e k)
    (hφ : IsGroundState ι (onSiteTerm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
      (Matrix.diagonal fun k => (e k : ℂ)))) φ) : φ = ω := by
  classical
  obtain ⟨δ, hδ, hδe⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ k, k ≠ 0 → δ ≤ e k - e 0 := by
    rcases (Finset.univ.filter fun k : Fin n => k ≠ 0).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun k hk => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
        (h ▸ Finset.notMem_empty k)⟩
    · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image _ (fun k => e k - e 0) h
      exact ⟨_, sub_pos.2 (he m (Finset.mem_filter.1 hm).2), fun k hk =>
        hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)⟩
  have h0 : ∀ X : Finset V, 2 ≤ X.card → onSiteTerm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
      (Matrix.diagonal fun k => (e k : ℂ))) X = 0 := fun X hX => by
    rw [onSiteTerm, if_neg (by omega)]
  have hterm : ∀ x : V, onSiteTerm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
      (Matrix.diagonal fun k => (e k : ℂ))) {x} =
      singleSiteOp x (Matrix.diagonal fun k => (e k : ℂ)) := fun x => by
    rw [onSiteTerm_singleton]
    exact congrArg (singleSiteOp x) (StarAlgEquiv.symm_apply_apply _ _)
  have hsite : ∀ x, φ (ι {x} (vacuumProj n {x})) = 1 := fun x => by
    rw [show vacuumProj n ({x} : Finset V) = singleSiteOp x (Matrix.single 0 0 1) from rfl]
    refine hφ.apply_site_eq_one h0 (E := e 0) hδ (Finset.univ.filter fun k : Fin n => k ≠ 0)
      (fun k => singleSiteOp x (Matrix.single 0 k 1)) (fun k _ => ?_) ?_ ?_ ?_
    · rw [hterm, singleSiteOp_mul, ← singleSiteOp_smul]
      refine congrArg (singleSiteOp x) ?_
      ext i j
      simp [Matrix.diagonal_mul, Matrix.single_apply]
      aesop
    · simp only [star_singleSiteOp, singleSiteOp_mul, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same, mul_one]
      rw [← singleSiteOp_sum, ← singleSiteOp_one x, ← singleSiteOp_sub]
      refine congrArg (singleSiteOp x) ?_
      ext i j
      rw [Matrix.sum_apply, Matrix.sub_apply, Matrix.one_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0
        · subst hi; simp [Finset.filter_ne', Matrix.single_apply]
        · simp [hi, Matrix.single_apply, Ne.symm hi, Finset.filter_ne']
      · simp only [if_neg hij, Matrix.single_apply]
        rw [Finset.sum_eq_zero fun k _ => if_neg fun h => hij (h.1.symm.trans h.2),
          if_neg fun h => hij (h.1.symm.trans h.2), sub_zero]
    · rw [hterm, singleSiteOp_mul, ← singleSiteOp_smul]
      refine congrArg (singleSiteOp x) ?_
      ext i j
      simp [Matrix.mul_diagonal, Matrix.single_apply]
      aesop
    · refine ⟨singleSiteOp x (Matrix.diagonal fun k => ((Real.sqrt
        (if k = 0 then 0 else e k - e 0 - δ) : ℝ) : ℂ)), ?_⟩
      rw [star_singleSiteOp, singleSiteOp_mul, hterm, ← singleSiteOp_one x,
        ← singleSiteOp_smul, ← singleSiteOp_sub, ← singleSiteOp_sub, ← singleSiteOp_smul,
        ← singleSiteOp_sub]
      refine congrArg (singleSiteOp x) ?_
      rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j
      by_cases hij : i = j
      · subst hij
        by_cases hi : i = 0
        · subst hi; simp
        · simp [hi, Ne.symm hi, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (show 0 ≤ e i - e 0 - δ by linarith [hδe i hi])]
      · simp [hij, Matrix.single_apply]
        aesop
  refine IsVacuum.ext hι hω ⟨hφ.isState, fun X => ?_⟩
  induction X using Finset.induction_on with
  | empty =>
    rw [show vacuumProj n (∅ : Finset V) = 1 from (congrArg productOp
      (funext fun x => absurd x.2 (Finset.notMem_empty _))).trans productOp_one, map_one,
      hφ.isState.apply_one]
  | @insert p X hp ih =>
    rw [show vacuumProj n (insert p X) = includeOp (by simp) (vacuumProj n {p}) *
        includeOp (Finset.subset_insert p X) (vacuumProj n X) from
      productOp_eq_mul (d := fun _ : V => n) (by simp) (Finset.subset_insert p X)
        (Finset.disjoint_singleton_left.2 hp) (Finset.insert_eq p X).symm _,
      map_mul, hι.apply_includeOp, hι.apply_includeOp,
      (hφ.isState.apply_compress ((isStarProjection_vacuumProj _).map _) (hsite p) _).1, ih]

/-- A diagonal on-site interaction with least entry at `0` by a margin `γ` has the vacuum as a
ground state of gap `γ`. -/
theorem isGappedGroundState_vacuum (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : IsVacuum ι ω) (e : Fin n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (he : ∀ k, k ≠ 0 → γ ≤ e k - e 0) :
    IsGappedGroundState ι (onSiteTerm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
      (Matrix.diagonal fun k => (e k : ℂ)))) ω γ := by
  classical
  set E : ∀ Z : Finset V, (∀ _ : Z, Fin n) → ℝ :=
    fun Z u => if Z.card = 1 then ∏ x, e (u x) else 0 with hE
  have hΦ : ∀ Z, onSiteTerm (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
      (Matrix.diagonal fun k => (e k : ℂ))) Z = diagonalOp Z (E Z) := fun Z => by
    refine opMatrix_injective ?_
    rw [opMatrix_diagonalOp]
    ext a b
    by_cases h : Z.card = 1
    · rw [onSiteTerm, if_pos h, opMatrix_productOp]
      simp only [StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply, hE, if_pos h]
      rw [Fintype.prod_ite_zero, Complex.ofReal_prod]
      exact if_congr funext_iff.symm rfl rfl
    · rw [onSiteTerm, if_neg h]
      simp [hE, h, opMatrix]
  suffices h : _ ∧ _ from ⟨h.1, hγ, fun φ hφ => eq_vacuum_of_isGroundState hι hω e
    (fun k hk => by linarith [he k hk]) hφ, h.2⟩
  refine hω.isGroundState_and_gap hι E hΦ hγ id (fun _ => subset_rfl) (fun X Z hZ hd => ?_)
    fun X u _ hu => ?_
  · have h1 : Z.card = 1 := by
      by_contra h
      exact hZ (by rw [onSiteTerm, if_neg h])
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h1
    simpa using hd
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
    have hmem : ({(i : V)} : Finset V) ∈ (id X).powerset := by simp
    refine le_trans ?_ (Finset.single_le_sum (fun Z _ => ?_) (Finset.mem_univ ⟨_, hmem⟩))
    · simp only [hE, Finset.card_singleton, if_true, Fintype.prod_unique]
      exact he _ hi
    · simp only [hE]
      split_ifs with h
      · obtain ⟨Z, hZ⟩ := Z
        obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 h
        simp only [Fintype.prod_subsingleton _
          (⟨p, Finset.mem_singleton_self p⟩ : ({p} : Finset V))]
        rcases eq_or_ne (u ⟨p, Finset.mem_powerset.1 hZ (Finset.mem_singleton_self p)⟩) 0
          with h0 | h0
        · exact le_of_eq (by rw [h0, sub_self])
        · exact hγ.le.trans (he _ h0)
      · simp

omit [NeZero n] in
/-- Products of one curve of unitaries over a volume move at a speed proportional to its size. -/
theorem exists_hasDerivAt_productOp (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {U U' : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    {c : ℝ} (hU : ∀ s, HasDerivAt U (U' s) s) (hUu : ∀ s, U s ∈ unitary
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (hU' : ∀ s, ‖U' s‖ ≤ c) (X : Finset V) :
    ∃ P' : ℝ → A, ∀ s,
      HasDerivAt (fun r => ι X (productOp fun _ : X =>
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U r))) (P' s) s ∧
      ι X (productOp fun _ : X =>
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U s)) ∈ unitary A ∧
      ‖P' s‖ ≤ X.card * c := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    have h1 : ∀ r, ι ∅ (productOp fun _ : (∅ : Finset V) =>
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U r)) = 1 := fun r => by
      rw [show (productOp fun _ : (∅ : Finset V) =>
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U r)) =
        (1 : VolumeOp (fun _ : V => n) ∅) from (congrArg productOp
          (funext fun x => absurd x.2 (Finset.notMem_empty _))).trans productOp_one, map_one]
    refine ⟨fun _ => 0, fun s => ?_⟩
    simp only [h1]
    exact ⟨hasDerivAt_const s _, one_mem _, by simp⟩
  | @insert p X hp ih =>
    obtain ⟨P', hP⟩ := ih
    set f : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →⋆ₐ[ℂ] A := (ι {p}).comp
        (siteHom p)
    have hf : ∀ b, ‖f b‖ ≤ ‖b‖ := fun b => NonUnitalStarAlgHom.norm_apply_le f b
    set F : (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) →L[ℝ] A :=
      (f.toAlgHom.toLinearMap.mkContinuous 1 fun b => by simpa using hf b).restrictScalars ℝ
    have hins : ∀ r, ι (insert p X) (productOp fun _ : (insert p X : Finset V) =>
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U r)) =
        f (U r) * ι X (productOp fun _ : X =>
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U r)) := fun r => by
      rw [productOp_eq_mul (d := fun _ : V => n) (by simp) (Finset.subset_insert p X)
        (Finset.disjoint_singleton_left.2 hp) (Finset.insert_eq p X).symm, map_mul,
        hι.apply_includeOp, hι.apply_includeOp]
      rfl
    refine ⟨fun s => f (U' s) * ι X (productOp fun _ : X =>
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U s)) + f (U s) * P' s, fun s => ?_⟩
    obtain ⟨hd, hu, hle⟩ := hP s
    simp only [hins]
    refine ⟨((F.hasFDerivAt.comp_hasDerivAt s (hU s)).mul hd),
      mul_mem (Unitary.map_mem f (hUu s)) hu, ?_⟩
    rw [Finset.card_insert_of_notMem hp, Nat.cast_succ, add_mul, one_mul]
    calc ‖f (U' s) * _ + f (U s) * P' s‖ ≤ ‖f (U' s)‖ * 1 + 1 * ‖P' s‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
            ((norm_mul_le _ _).trans ?_))
          · exact mul_le_mul_of_nonneg_left (norm_le_one_of_mem_unitary hu) (norm_nonneg _)
          · exact mul_le_mul_of_nonneg_right
              (norm_le_one_of_mem_unitary (Unitary.map_mem f (hUu s))) (norm_nonneg _)
      _ ≤ X.card * c + c := by linarith [(hf _).trans (hU' s)]

end Quantum.Lattice.IsQuasiLocalAlgebra

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

/-- The square of side `2 N + 1` around the origin. -/
private noncomputable def originSquare (N : ℕ) : Finset (Fin 2 → ℤ) :=
  Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N

private theorem card_originSquare (N : ℕ) : (originSquare N).card = (2 * N + 1) ^ 2 := by
  simp only [originSquare, Fintype.card_piFinset, Int.card_Icc, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

private theorem originSquare_mono {M N : ℕ} (h : M ≤ N) : originSquare M ⊆ originSquare N :=
  Fintype.piFinset_subset _ _ fun _ => Finset.Icc_subset_Icc (by omega) (by omega)

/-- An element of finite norm `‖·‖_ζ` is a series of operators of growing squares, whose norms
decay like `ζ`. -/
theorem exists_tail_series (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {η : ℝ} (hη : 0 < η) {a : A}
    (ha : hι.tailNorm (fun t => Real.exp (-t ^ η)) a < ⊤) :
    ∃ c : ∀ k : ℕ, VolumeOp (fun _ => n)
        (Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1 : ℕ)),
      Tendsto (fun N => ∑ k ∈ Finset.range N, ι _ (c k)) atTop (𝓝 a) ∧ ∀ k,
        ‖ι _ (c k)‖ ≤ 2 * (hι.tailNorm (fun t => Real.exp (-t ^ η)) a).toReal *
          Real.exp (-(k : ℝ) ^ η) := by
  set ζ : ℕ → ℝ := fun k => Real.exp (-(k : ℝ) ^ η) with hζ
  set R := (hι.tailNorm (fun t => Real.exp (-t ^ η)) a).toReal with hR
  choose b hb using fun N : ℕ => (hι.existsUnique_isTraceExpectation (originSquare N) a).exists
  choose β hβ using fun N => (hb N).1
  have hζ0 : ∀ k, 0 < ζ k := fun k => Real.exp_pos _
  have hζ1 : ∀ k, ζ k ≤ ζ 0 := fun k => by
    simp only [hζ, Nat.cast_zero, Real.zero_rpow hη.ne', neg_zero, Real.exp_zero]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.rpow_nonneg (Nat.cast_nonneg k) η))
  have hζa : ∀ k, ζ (k + 1) ≤ ζ k := fun k => Real.exp_le_exp.2 (neg_le_neg
    (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) hη.le))
  have hterm : ∀ N, 1 ≤ N → ‖a‖ ≤ R ∧ ‖a - b N‖ / ζ N ≤ R - ‖a‖ := fun N hN => by
    have hle : ENNReal.ofReal ‖a‖ + ENNReal.ofReal (‖a - b N‖ / ζ N) ≤
        hι.tailNorm (fun t => Real.exp (-t ^ η)) a :=
      add_le_add le_rfl ((le_iSup_of_le hN (le_iSup_of_le
        (f := fun _ : hι.IsTraceExpectation (originSquare N) a (b N) =>
          ENNReal.ofReal (‖a - b N‖ / ζ N)) (hb N) le_rfl)).trans
        (le_iSup₂ (f := fun N b => ⨆ (_ : 1 ≤ N),
          ⨆ (_ : hι.IsTraceExpectation (originSquare N) a b),
          ENNReal.ofReal (‖a - b‖ / ζ N)) N (b N)))
    have h2 := ENNReal.toReal_mono ha.ne hle
    have h3 : 0 ≤ ‖a - b N‖ / ζ N := div_nonneg (norm_nonneg _) (hζ0 N).le
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal h3, ← hR] at h2
    constructor <;> linarith
  have hdiff : ∀ N, 1 ≤ N → ‖a - b N‖ ≤ R * ζ N := fun N hN => by
    have := (hterm N hN).2
    rw [div_le_iff₀ (hζ0 N)] at this
    nlinarith [norm_nonneg a, hζ0 N]
  let c : ∀ k : ℕ, VolumeOp (fun _ => n) (originSquare (k + 1)) := fun k =>
    if k = 0 then β (k + 1)
    else β (k + 1) - includeOp (originSquare_mono (Nat.le_succ k)) (β k)
  have hc : ∀ k, ι _ (c k) = if k = 0 then b (k + 1) else b (k + 1) - b k := fun k => by
    simp only [c]
    split_ifs
    · exact hβ _
    · rw [map_sub, hι.apply_includeOp, hβ, hβ]
  have hsum : ∀ N, ∑ k ∈ Finset.range (N + 1), ι _ (c k) = b (N + 1) := fun N => by
    induction N with
    | zero => rw [Finset.sum_range_one, hc, if_pos rfl]
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, hc, if_neg (Nat.succ_ne_zero N)]
      abel
  refine ⟨c, ?_, fun k => ?_⟩
  · refine (tendsto_add_atTop_iff_nat 1).1 ?_
    show Tendsto (fun N => ∑ k ∈ Finset.range (N + 1), ι _ (c k)) atTop (𝓝 a)
    simp only [hsum]
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun N : ℕ => R * ζ (N + 1))
      (fun N => by rw [norm_sub_rev]; exact hdiff _ (Nat.le_add_left 1 N)) ?_)
    rw [show (0 : ℝ) = R * 0 by ring]
    exact (((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop))).comp
        (tendsto_add_atTop_nat 1)).const_mul R
  · change ‖ι (originSquare (k + 1)) (c k)‖ ≤ 2 * R * ζ k
    rw [hc]
    split_ifs with hk
    · subst hk
      have h1 := hterm 1 le_rfl
      have h2 := hdiff 1 le_rfl
      have h3 : ‖b (0 + 1)‖ ≤ ‖a‖ + ‖a - b 1‖ := by
        calc ‖b (0 + 1)‖ = ‖a - (a - b 1)‖ := by rw [sub_sub_cancel]
          _ ≤ _ := norm_sub_le _ _
      have h4 : ζ 0 = 1 := by simp [hζ, Real.zero_rpow hη.ne']
      nlinarith [hζ1 1, norm_nonneg a, hζ0 1]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk
      have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
      calc ‖b (k + 1) - b k‖ = ‖(a - b k) - (a - b (k + 1))‖ := by rw [sub_sub_sub_cancel_left]
        _ ≤ R * ζ k + R * ζ (k + 1) :=
            (norm_sub_le _ _).trans (add_le_add (hdiff k hk1) (hdiff _ (Nat.le_add_left 1 k)))
        _ ≤ 2 * R * ζ k := by nlinarith [hζa k]

/-- Polynomials times `exp (-√k)` are summable. -/
theorem summable_sq_mul_exp_neg_sqrt :
    Summable fun k : ℕ => ((2 * k + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-(k : ℝ) ^ (1 / 2 : ℝ)) := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k : ℕ =>
    25 * (Nat.factorial 10 : ℝ) * (1 / (k : ℝ) ^ 3)) ((Real.summable_one_div_nat_pow.2
      (by norm_num)).mul_left _) ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set r := (k : ℝ) ^ (1 / 2 : ℝ) with hr
  have hr2 : r ^ 2 = k := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg k)]
    norm_num
  have h10 : r ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp r :=
    Real.pow_div_factorial_le_exp r (Real.rpow_nonneg (Nat.cast_nonneg k) _) 10
  have h5 : r ^ 10 = (k : ℝ) ^ 5 := by rw [← hr2]; ring
  rw [h5, div_le_iff₀ (by positivity)] at h10
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos r)]
  push_cast
  calc ((2 : ℝ) * k + 3) ^ 2 ≤ 25 * (k : ℝ) ^ 2 := by nlinarith
    _ = 25 * (1 / (k : ℝ) ^ 3) * (k : ℝ) ^ 5 := by field_simp
    _ ≤ 25 * (1 / (k : ℝ) ^ 3) * (Real.exp r * (Nat.factorial 10 : ℝ)) := by gcongr
    _ = _ := by ring

/-- **The product state along a curve of on-site unitaries.** The vacuum carried by the on-site
automorphisms of a curve of unitaries of bounded speed is differentiable on almost local
elements, with derivative bounded by their norm `‖·‖_ζ`. -/
theorem exists_deriv_onSite (hι : IsQuasiLocalAlgebra (fun _ => n) ι) {ω : A →ₗ[ℂ] ℂ}
    (hω : CStarAlgebra.IsState ω) {U U' : ℝ →
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)} {c : ℝ}
    (hU : ∀ s, HasDerivAt U (U' s) s) (hUu : ∀ s, U s ∈ unitary
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    (hU' : ∀ s, ‖U' s‖ ≤ c) {φ : ℝ → A →ₗ[ℂ] ℂ} (hφs : ∀ s, CStarAlgebra.IsState (φ s))
    (hφ : ∀ s (X : Finset (Fin 2 → ℤ)) (x : VolumeOp (fun _ => n) X), φ s (ι X x) =
      ω (star (ι X (productOp fun _ : X =>
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U s))) * ι X x *
        ι X (productOp fun _ : X =>
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U s)))) :
    ∃ C : ℝ, ∀ a, hι.tailNorm (fun t => Real.exp (-t ^ (1 / 2 : ℝ))) a < ⊤ → ∀ s,
      ∃ D : ℂ, HasDerivAt (fun r => φ r a) D s ∧
        ‖D‖ ≤ C * (hι.tailNorm (fun t => Real.exp (-t ^ (1 / 2 : ℝ))) a).toReal := by
  set u : ℕ → ℝ := fun k => ((2 * k + 3 : ℕ) : ℝ) ^ 2 * Real.exp (-(k : ℝ) ^ (1 / 2 : ℝ)) with hu
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hU' 0)
  refine ⟨4 * c * ∑' k, u k, fun a ha s => ?_⟩
  obtain ⟨γ, hγ, hγn⟩ := hι.exists_tail_series (by norm_num) ha
  set R := (hι.tailNorm (fun t => Real.exp (-t ^ (1 / 2 : ℝ))) a).toReal
  choose P' hP using fun k : ℕ =>
    hι.exists_hasDerivAt_productOp hU hUu hU' (originSquare (k + 1))
  set P : ℕ → ℝ → A := fun k r => ι (originSquare (k + 1))
    (productOp fun _ : originSquare (k + 1) =>
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U r))
  set x : ℕ → A := fun k => ι (originSquare (k + 1)) (γ k) with hx
  set ωL : A →L[ℝ] ℂ :=
    (ω.mkContinuous 1 fun b => by simpa using hω.norm_apply_le b).restrictScalars ℝ
  set g' : ℕ → ℝ → ℂ := fun k r =>
    ωL (star (P' k r) * x k * P k r + star (P k r) * x k * P' k r)
  have hgd : ∀ k r, HasDerivAt (fun r => φ r (x k)) (g' k r) r := fun k r => by
    have heq : (fun r => φ r (x k)) = fun r => ωL (star (P k r) * x k * P k r) :=
      funext fun r => hφ r _ (γ k)
    rw [heq]
    have hd := (((hP k r).1.star).mul_const (x k)).mul (hP k r).1
    exact ωL.hasFDerivAt.comp_hasDerivAt r hd
  have hbound : ∀ k r, ‖g' k r‖ ≤ 4 * c * R * u k := fun k r => by
    have hP1 : ‖P k r‖ ≤ 1 := norm_le_one_of_mem_unitary (hP k r).2.1
    have hP'1 : ‖P' k r‖ ≤ ((2 * k + 3 : ℕ) : ℝ) ^ 2 * c := by
      refine (hP k r).2.2.trans (le_of_eq ?_)
      rw [card_originSquare, Nat.cast_pow, show 2 * (k + 1) + 1 = 2 * k + 3 by ring]
    calc ‖g' k r‖ ≤ ‖star (P' k r) * x k * P k r + star (P k r) * x k * P' k r‖ :=
      hω.norm_apply_le _
      _ ≤ ‖P' k r‖ * ‖x k‖ * 1 + 1 * ‖x k‖ * ‖P' k r‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · refine (norm_mul_le _ _).trans (mul_le_mul ?_ hP1 (norm_nonneg _) (by positivity))
            exact (norm_mul_le _ _).trans_eq (by rw [norm_star])
          · refine (norm_mul_le _ _).trans (mul_le_mul ?_ le_rfl (norm_nonneg _) (by positivity))
            refine (norm_mul_le _ _).trans ?_
            rw [norm_star]
            exact mul_le_mul_of_nonneg_right hP1 (norm_nonneg _)
      _ = 2 * ‖P' k r‖ * ‖x k‖ := by ring
      _ ≤ 2 * (((2 * k + 3 : ℕ) : ℝ) ^ 2 * c) *
          (2 * R * Real.exp (-(k : ℝ) ^ (1 / 2 : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hP'1 zero_le_two) (hγn k) (norm_nonneg _)
            (by positivity)
      _ = _ := by simp only [hu]; ring
  have hxs : Summable fun k => ‖x k‖ := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
      (summable_sq_mul_exp_neg_sqrt.mul_left (2 * R))
    refine (hγn k).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg zero_le_two ENNReal.toReal_nonneg))
    exact le_mul_of_one_le_left (Real.exp_pos _).le
      (one_le_pow₀ (by exact_mod_cast Nat.le_add_left 1 (2 * k + 2)))
  have hsum : ∀ r, HasSum (fun k => φ r (x k)) (φ r a) := fun r =>
    (hxs.of_norm.hasSum_iff_tendsto_nat.2 hγ).map (φ r)
      (IsVacuum.continuous_of_isState (hφs r))
  have hus : Summable fun k => 4 * c * R * u k := summable_sq_mul_exp_neg_sqrt.mul_left _
  refine ⟨∑' k, g' k s, ?_, ?_⟩
  · rw [show (fun r => φ r a) = fun r => ∑' k, φ r (x k) from funext fun r => (hsum r).tsum_eq.symm]
    exact hasDerivAt_tsum hus hgd hbound (y₀ := s) (hsum s).summable s
  · refine (tsum_of_norm_bounded hus.hasSum fun k => hbound k s).trans (le_of_eq ?_)
    rw [tsum_mul_left]
    ring

end Quantum.Lattice.IsQuasiLocalAlgebra

namespace Quantum.Lattice.IsQuasiLocalAlgebra

variable {n : ℕ} [NeZero n] {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}

omit [NeZero n] in
/-- The terms of a self-adjoint matrix are self-adjoint. -/
theorem isSelfAdjoint_onSiteTerm {b : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hb : IsSelfAdjoint b) (Z : Finset (Fin 2 → ℤ)) :
    IsSelfAdjoint (onSiteTerm b Z) := by
  by_cases h : Z.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
    rw [onSiteTerm_singleton]
    exact hb.map (siteHom x)
  · rw [onSiteTerm, if_neg h]
    exact IsSelfAdjoint.zero (VolumeOp (fun _ => n) Z)

omit [NeZero n] in
/-- A diagonal operator with real entries is self-adjoint. -/
theorem isSelfAdjoint_diagonal (f : Fin n → ℝ) : IsSelfAdjoint
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Matrix.diagonal fun k => (f k : ℂ))) := by
  refine IsSelfAdjoint.map ?_ (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n))
  exact Matrix.isHermitian_diagonal_iff.2 fun k => Complex.conj_ofReal _

omit [NeZero n] in
/-- A continuously differentiable curve of self-adjoint matrices gives a path of on-site
interactions, gapped as soon as its ground states are. -/
theorem isGappedPath_of_curve (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {T T' : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hTd : ∀ s, HasDerivAt T (T' s) s) (hT'c : Continuous T') (hTsa : ∀ s, IsSelfAdjoint (T s))
    (hgs : ∃ (ω : ℝ → A →ₗ[ℂ] ℂ) (γ : ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, IsGappedGroundState ι (onSiteTerm (T s)) (ω s) γ ∧
        ∀ φ, IsGroundState ι (onSiteTerm (T s)) φ → φ = ω s) ∧
      ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ a, hι.tailNorm (fun t => Real.exp (-t ^ η)) a < ⊤ →
        ∀ s ∈ Icc (0 : ℝ) 1, ∃ D : ℂ, HasDerivWithinAt (fun r => ω r a) D (Icc 0 1) s ∧
          ‖D‖ ≤ C * (hι.tailNorm (fun t => Real.exp (-t ^ η)) a).toReal) :
    hι.IsGappedPath fun s => onSiteTerm (T s) := by
  classical
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun s => (hTd s).continuousAt
  choose L hL hL1 hL0 using fun Z : Finset (Fin 2 → ℤ) =>
    exists_clm_onSiteTerm (V := Fin 2 → ℤ) (n := n) Z
  have hΨd : ∀ Z s, HasDerivAt (fun r => onSiteTerm (T r) Z) (L Z (T' s)) s := fun Z s => by
    simp only [hL Z]
    exact (L Z).hasFDerivAt.comp_hasDerivAt s (hTd s)
  have hder : ∀ Z, ∀ s ∈ Icc (0 : ℝ) 1,
      derivWithin (fun r => onSiteTerm (T r) Z) (Icc 0 1) s = L Z (T' s) := fun Z s hs =>
    (hΨd Z s).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one s hs)
  refine ⟨fun s _ Z => isSelfAdjoint_onSiteTerm (hTsa s) Z, ⟨1, fun s _ Z h => ?_⟩,
    fun Z => ?_, ?_, ?_, hgs⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := h
    rw [onSiteTerm, if_neg]
    intro hZ
    obtain ⟨z, rfl⟩ := Finset.card_eq_one.1 hZ
    rw [Finset.mem_singleton] at hx hy
    subst hx hy
    norm_num at hxy
  · refine ContDiff.contDiffOn (contDiff_one_iff_deriv.2 ⟨fun s => (hΨd Z s).differentiableAt, ?_⟩)
    rw [funext fun s => (hΨd Z s).deriv]
    exact (L Z).continuous.comp hT'c
  · obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hTc.continuousOn (s := Icc 0 1))
    obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hT'c.continuousOn (s := Icc 0 1))
    refine ⟨C₁ + max C₂ 0, fun s hs Z => add_le_add ?_ ?_⟩
    · rw [hL Z]
      exact (hL1 Z _).trans (hC₁ s hs)
    · rw [hder Z s hs]
      by_cases h : Z.card = 1
      · rw [h, Nat.cast_one, one_mul]
        exact ((hL1 Z _).trans (hC₂ s hs)).trans (le_max_left _ _)
      · simp [hL0 Z h]
  · intro δ hδ
    obtain ⟨ε, hε, hunif⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous (hT'c.continuousOn (s := Icc 0 1))) δ hδ
    refine ⟨ε, hε, fun Z s hs t ht hst hlt => ?_⟩
    rw [hder Z t ht, hL Z, hL Z, ← map_sub, ← map_smul, ← map_sub]
    refine (hL1 Z _).trans ?_
    have hbd : ∀ r ∈ uIcc t s, ‖T' r - T' t‖ ≤ δ := fun r hr => by
      rw [← dist_eq_norm]
      refine (hunif r (Set.uIcc_subset_Icc ht hs hr) t ht ?_).le
      rw [Real.dist_eq]
      exact (Set.abs_sub_left_of_mem_uIcc hr).trans_lt hlt
    have h := (convex_uIcc t s).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun r => T r - r • T' t) (f' := fun r => T' r - T' t)
      (fun r _ => ((hTd r).sub (by simpa using
        (hasDerivAt_id r).smul_const (T' t))).hasDerivWithinAt)
      hbd left_mem_uIcc right_mem_uIcc
    have hst' : s - t ≠ 0 := sub_ne_zero.2 hst
    rw [show (s - t)⁻¹ • (T s - T t) - T' t =
        (s - t)⁻¹ • ((T s - s • T' t) - (T t - t • T' t)) by
      rw [show (T s - s • T' t) - (T t - t • T' t) = (T s - T t) - (s - t) • T' t by module,
        smul_sub (s - t)⁻¹ (T s - T t), inv_smul_smul₀ hst'],
      norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hst')]
    exact h.trans_eq (mul_comm _ _)

/-- The vacuum carried along a curve of unitaries gives the unique gapped ground states of a
curve of on-site interactions, differentiable on almost local elements. -/
theorem exists_groundStates_onSite (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {U U' : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hU : ∀ s, HasDerivAt U (U' s) s) (hUu : ∀ s, U s ∈ unitary
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
    {c : ℝ} (hU' : ∀ s, ‖U' s‖ ≤ c) (e e' : Fin n → ℝ) (he : ∀ k, k ≠ 0 → e 0 < e k)
    (he' : ∀ k, k ≠ 0 → e' 0 < e' k)
    {D T : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hD : ∀ s, D s = Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
      (Matrix.diagonal fun k => (((1 - s) * e k + s * e' k : ℝ) : ℂ)))
    (hT : ∀ s, T s = U s * D s * star (U s)) :
    ∃ (ω : ℝ → A →ₗ[ℂ] ℂ) (γ : ℝ),
      (∀ s ∈ Icc (0 : ℝ) 1, IsGappedGroundState ι (onSiteTerm (T s)) (ω s) γ ∧
        ∀ φ, IsGroundState ι (onSiteTerm (T s)) φ → φ = ω s) ∧
      ∃ η ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, ∀ a, hι.tailNorm (fun t => Real.exp (-t ^ η)) a < ⊤ →
        ∀ s ∈ Icc (0 : ℝ) 1, ∃ D : ℂ, HasDerivWithinAt (fun r => ω r a) D (Icc 0 1) s ∧
          ‖D‖ ≤ C * (hι.tailNorm (fun t => Real.exp (-t ^ η)) a).toReal := by
  classical
  have hDsa : ∀ s, IsSelfAdjoint (D s) := fun s => hD s ▸ isSelfAdjoint_diagonal _
  have hTsa : ∀ s, IsSelfAdjoint (T s) := fun s => hT s ▸ (hDsa s).conjugate (U s)
  obtain ⟨ω, hω⟩ := exists_isVacuum hι
  obtain ⟨γ, hγ, hγe⟩ : ∃ γ : ℝ, 0 < γ ∧ ∀ k, k ≠ 0 → γ ≤ e k - e 0 ∧ γ ≤ e' k - e' 0 := by
    rcases (Finset.univ.filter fun k : Fin n => k ≠ 0).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun k hk => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩)
        (h ▸ Finset.notMem_empty k)⟩
    · obtain ⟨m, hm, hmin⟩ :=
        Finset.exists_min_image _ (fun k => min (e k - e 0) (e' k - e' 0)) h
      exact ⟨_, lt_min (sub_pos.2 (he m (Finset.mem_filter.1 hm).2))
        (sub_pos.2 (he' m (Finset.mem_filter.1 hm).2)), fun k hk =>
        le_min_iff.1 (hmin k (Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩))⟩
  have hUm : ∀ s, (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U s) ∈
      Matrix.unitaryGroup (Fin n) ℂ := fun s => by
    set g := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm
    have hg : g (star (U s)) = star (g (U s)) := g.map_star' _
    rw [Matrix.mem_unitaryGroup_iff, ← hg, ← map_mul, Unitary.mul_star_self_of_mem (hUu s),
      map_one]
  choose α hα using fun s => hι.exists_siteAut fun _ : Fin 2 → ℤ => ⟨_, hUm s⟩
  have hterm : ∀ s Z, α s (ι Z (onSiteTerm (D s) Z)) = ι Z (onSiteTerm (T s) Z) := fun s Z => by
    by_cases h : Z.card = 1
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h
      rw [hα, onSiteTerm_singleton, onSiteTerm_singleton, hT s, map_mul (siteHom x),
        map_mul (siteHom x), map_star (siteHom x)]
      rfl
    · simp only [onSiteTerm, if_neg h, map_zero]
  have hsymm : ∀ s X a, (α s).symm (ι X a) = ι X (star (productOp fun _ : X =>
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U s)) * a * productOp fun _ : X =>
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)).symm (U s)) := fun s X a => by
    refine EquivLike.injective (α s) ?_
    rw [StarAlgEquiv.apply_symm_apply, hα]
    simp only [star_productOp, ← mul_assoc, productOp_mul,
      Matrix.mem_unitaryGroup_iff.1 (hUm s), productOp_one, one_mul]
    simp only [mul_assoc, productOp_mul, Matrix.mem_unitaryGroup_iff.1 (hUm s), productOp_one,
      mul_one]
  have hforth : ∀ s X a, ∃ Y b, α s (ι X a) = ι Y b := fun s X a => ⟨X, _, hα s X a⟩
  have hgap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ k, k ≠ 0 →
      γ ≤ ((1 - s) * e k + s * e' k) - ((1 - s) * e 0 + s * e' 0) := fun s hs k hk => by
    nlinarith [(hγe k hk).1, (hγe k hk).2, hs.1, hs.2]
  set φ : ℝ → A →ₗ[ℂ] ℂ := fun s => ω.comp (α s).symm.toAlgEquiv.toLinearMap with hφ
  have hφs : ∀ s, CStarAlgebra.IsState (φ s) := fun s => ⟨fun a => by
    show 0 ≤ ω ((α s).symm (star a * a))
    rw [map_mul, map_star]
    exact hω.isState.apply_star_mul_self_nonneg _, by
    show ω ((α s).symm 1) = 1
    rw [map_one, hω.isState.apply_one]⟩
  obtain ⟨C, hC⟩ := hι.exists_deriv_onSite hω.isState hU hUu hU' hφs fun s X x => by
    show ω ((α s).symm (ι X x)) = _
    rw [hsymm, map_mul (ι X), map_mul (ι X), map_star (ι X)]
  have huniq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ψ, IsGroundState ι (onSiteTerm (T s)) ψ → ψ = φ s :=
    fun s hs ψ hψ => by
    have hback := hψ.map (α s).symm (Q := onSiteTerm (D s))
      (fun Z => isSelfAdjoint_onSiteTerm (hDsa s) Z)
      (fun Z => by rw [← hterm s Z, StarAlgEquiv.symm_apply_apply])
      (by simpa using hforth s)
    rw [hD s] at hback
    have h0 := eq_vacuum_of_isGroundState hι hω _
      (fun k hk => by linarith [hgap s hs k hk, hγ]) hback
    refine LinearMap.ext fun a => ?_
    rw [hφ, ← h0]
    show ψ a = ψ ((α s).symm.symm ((α s).symm a))
    rw [StarAlgEquiv.symm_symm, StarAlgEquiv.apply_symm_apply]
  refine ⟨φ, γ, fun s hs => ⟨?_, huniq s hs⟩, 1 / 2, by norm_num, C, fun a ha s _ => ?_⟩
  · exact (hD s ▸ isGappedGroundState_vacuum hι hω _ hγ (hgap s hs) :
      IsGappedGroundState ι (onSiteTerm (D s)) ω γ).map (α s)
      (fun Z => isSelfAdjoint_onSiteTerm (hTsa s) Z) (hterm s)
      (fun X a => ⟨X, _, hsymm s X a⟩) (huniq s hs)
  · obtain ⟨E, hE, hle⟩ := hC a ha s
    exact ⟨E, hE.hasDerivWithinAt, hle⟩

/-- **A curve of on-site interactions is a gapped path.** The eigenvalues are kept above the least
one, which stays at the first basis vector, and the basis moves along a curve of unitaries with
continuous speed. -/
theorem isGappedPath_onSiteTerm (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {U U' : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)}
    (hU : ∀ s, HasDerivAt U (U' s) s) (hUu : ∀ s, U s ∈ unitary
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) (hU'c : Continuous U')
    {c : ℝ} (hU' : ∀ s, ‖U' s‖ ≤ c) (e e' : Fin n → ℝ) (he : ∀ k, k ≠ 0 → e 0 < e k)
    (he' : ∀ k, k ≠ 0 → e' 0 < e' k) :
    hι.IsGappedPath fun s => onSiteTerm (U s * Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
      (Matrix.diagonal fun k => (((1 - s) * e k + s * e' k : ℝ) : ℂ)) * star (U s)) := by
  classical
  set Δ : (Fin n → ℝ) → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := fun f =>
    Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n) (Matrix.diagonal fun k => (f k : ℂ)) with hΔ
  set D : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := fun s => Δ fun k =>
      (1 - s) * e k + s * e' k with hD
  set T : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := fun s => U s * D s * star
      (U s) with hT
  show hι.IsGappedPath fun s => onSiteTerm (T s)
  have : ContinuousStar (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := ⟨(starₗᵢ ℂ
      (E := (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))).continuous⟩
  have hDaff : D = fun s => Δ e + s • (Δ e' - Δ e) := by
    funext s
    have hM : Matrix.diagonal (fun k => (((1 - s) * e k + s * e' k : ℝ) : ℂ)) =
        Matrix.diagonal (fun k => (e k : ℂ)) + (s : ℂ) •
          (Matrix.diagonal (fun k => (e' k : ℂ)) - Matrix.diagonal (fun k => (e k : ℂ))) := by
      ext i j
      by_cases h : i = j
      · subst h
        simp
        ring
      · simp [h]
    simp only [hD, hΔ]
    rw [hM, map_add, map_smul, map_sub]
    exact congrArg (_ + ·) (ContinuousLinearMap.ext fun v => Complex.coe_smul s _)
  have hDd : ∀ s, HasDerivAt D (Δ e' - Δ e) s := fun s => by
    rw [hDaff]
    simpa using ((hasDerivAt_id s).smul_const (Δ e' - Δ e)).const_add (Δ e)
  set T' : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := fun s =>
    (U' s * D s + U s * (Δ e' - Δ e)) * star (U s) + U s * D s * star (U' s) with hT'
  have hTd : ∀ s, HasDerivAt T (T' s) s := fun s => ((hU s).mul (hDd s)).mul (hU s).star
  have hUc : Continuous U := continuous_iff_continuousAt.2 fun s => (hU s).continuousAt
  have hDc : Continuous D := continuous_iff_continuousAt.2 fun s => (hDd s).continuousAt
  have hT'c : Continuous T' := (((hU'c.mul hDc).add (hUc.mul continuous_const)).mul hUc.star).add
    ((hUc.mul hDc).mul hU'c.star)
  exact hι.isGappedPath_of_curve hTd hT'c (fun s => (isSelfAdjoint_diagonal _).conjugate (U s))
    (hι.exists_groundStates_onSite hU hUu hU' e e' he he' (D := D) (fun _ => rfl) fun _ => rfl)

/-- **Trivial interactions are joined by gapped paths.** Two Hermitian matrices with simple least
eigenvalues give on-site interactions at the ends of one gapped path. -/
theorem exists_isGappedPath_onSite (hι : IsQuasiLocalAlgebra (fun _ => n) ι)
    {h h' : Matrix (Fin n) (Fin n) ℂ} {e e' : ℝ} (hh : h.IsHermitian) (hh' : h'.IsHermitian)
    (he : IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' h) (μ : ℂ)} e)
    (he' : IsLeast {μ : ℝ | Module.End.HasEigenvalue (Matrix.toLin' h') (μ : ℂ)} e')
    (h1 : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' h) (e : ℂ)) = 1)
    (h1' : Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' h') (e' : ℂ)) = 1) :
    ∃ Ψ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X, hι.IsGappedPath Ψ ∧
      (∀ x, Ψ 0 {x} = productOp fun _ => h) ∧ (∀ x, Ψ 1 {x} = productOp fun _ => h') ∧
      ∀ s (X : Finset (Fin 2 → ℤ)), X.card ≠ 1 → Ψ s X = 0 := by
  obtain ⟨i, hi⟩ := hh.exists_forall_eigenvalues_lt he h1
  obtain ⟨i', hi'⟩ := hh'.exists_forall_eigenvalues_lt he' h1'
  obtain ⟨w, f, hf, rfl⟩ := hh.exists_diagonal_lowest_zero hi
  obtain ⟨w', f', hf', rfl⟩ := hh'.exists_diagonal_lowest_zero hi'
  set Φ := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Fin n)
  have hwm : ∀ v : Matrix.unitaryGroup (Fin n) ℂ, Φ v ∈ unitary
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    fun v => Unitary.map_mem Φ v.2
  obtain ⟨K, hK, hK1⟩ := Matrix.exists_expPropagator_eq
    (⟨_, mul_mem (Unitary.star_mem (hwm w)) (hwm w')⟩ : unitary
        (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
  set U : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      fun s => Φ w * expPropagator K s with hUdef
  set U' : ℝ → EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      fun s => Φ w * generatorField (fun _ => K) s (expPropagator K s) with hU'def
  have hU : ∀ s, HasDerivAt U (U' s) s := fun s =>
    (hasDerivAt_expPropagator K s).const_mul (Φ w)
  have hUu : ∀ s, U s ∈ unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
      fun s =>
    mul_mem (hwm w) (expPropagator_mem_unitary hK s)
  have hU'c : Continuous U' := continuous_const.mul
    ((continuous_const.mul (continuous_iff_continuousAt.2 fun s =>
      (hasDerivAt_expPropagator K s).continuousAt)).const_smul Complex.I).neg
  have hU'b : ∀ s, ‖U' s‖ ≤ ‖K‖ := fun s => by
    simp only [hU'def, generatorField]
    refine (norm_mul_le _ _).trans ?_
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    calc ‖Φ w‖ * ‖K * expPropagator K s‖ ≤ 1 * (‖K‖ * 1) := by
          refine mul_le_mul (norm_le_one_of_mem_unitary (hwm w)) ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (norm_le_one_of_mem_unitary
              (expPropagator_mem_unitary hK s)) (norm_nonneg K))) (norm_nonneg _) zero_le_one
      _ = ‖K‖ := by ring
  have hend : ∀ (v : Matrix.unitaryGroup (Fin n) ℂ) (g : Fin n → ℝ) (x : Fin 2 → ℤ),
      onSiteTerm (Φ v * Φ (Matrix.diagonal fun k => (g k : ℂ)) * star (Φ v)) {x} =
        productOp fun _ => (v : Matrix (Fin n) (Fin n) ℂ) *
          Matrix.diagonal (fun k => (g k : ℂ)) * star (v : Matrix (Fin n) (Fin n) ℂ) := by
    intro v g x
    rw [← map_star, ← map_mul, ← map_mul, onSiteTerm, if_pos (Finset.card_singleton x)]
    simp [Φ]
  refine ⟨_, hι.isGappedPath_onSiteTerm hU hUu hU'c hU'b f f' hf hf', fun x => ?_, fun x => ?_,
    fun s X hX => ?_⟩
  · rw [← hend w f x]
    simp [hUdef, Φ]
  · rw [← hend w' f' x]
    have h1U : U 1 = Φ w' := by
      simp only [hUdef, hK1]
      rw [← mul_assoc, Unitary.mul_star_self_of_mem (hwm w), one_mul]
    simp [h1U, Φ]
  · rw [onSiteTerm, if_neg hX]

end Quantum.Lattice.IsQuasiLocalAlgebra

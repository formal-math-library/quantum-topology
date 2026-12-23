/-
Gapped paths on the square lattice as admissible families, and short-range entangled states.
-/
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.PathTransport
import Canon.Lemmas.SharedLemmas.Switch.PlanarIndex.PlanarClass
import Canon.Lemmas.Quantum.Lattice.TwoDim.GroundStateSymmetry
import Canon.Lemmas.Quantum.Lattice.TwoDim.TailNorm
import Canon.Lemmas.Quantum.Lattice.TwoDim.TrivialPhase

/-!
# Gapped paths on the square lattice

A gapped path is an admissible family with gapped ground states that are smooth on almost local
elements, so its spectral flow transports the states by cuttable automorphisms.  Hence the ground
state of a short-range entangled interaction is a prepared state, invariant under the symmetries of
the interaction.

## Main results

* `SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra.IsGappedPath.exists_transport`.
* `SharedLemmas.Quantum.Lattice.IsQuasiLocalAlgebra.IsShortRangeEntangled.exists_preparedState`.
-/

open SharedLemmas Quantum.Lattice
open Set Filter Topology LatticeDynamics

universe u

namespace SharedLemmas.Quantum.Lattice

/-- The maximum distance is at most the Euclidean one. -/
theorem dist_le_sqrt_sq_add_sq (x y : Fin 2 → ℤ) :
    dist x y ≤ Real.sqrt (((x 0 - y 0 : ℤ) : ℝ) ^ 2 + ((x 1 - y 1 : ℤ) : ℝ) ^ 2) := by
  refine (dist_pi_le_iff (Real.sqrt_nonneg _)).2 fun i => Real.le_sqrt_of_sq_le ?_
  rw [Int.dist_eq, sq_abs, ← Int.cast_sub]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
    nlinarith [sq_nonneg ((x 0 - y 0 : ℤ) : ℝ), sq_nonneg ((x 1 - y 1 : ℤ) : ℝ)]

/-- The cube of radius `N` around the origin is the square `[-N, N]²`. -/
theorem supGeometry_ball_zero_eq (N : ℕ) : (supGeometry (Fin 2)).ball 0 N =
    Fintype.piFinset fun _ : Fin 2 => Finset.Icc (-(N : ℤ)) N := by
  ext x
  rw [(supGeometry (Fin 2)).mem_ball]
  simp only [supGeometry, Finset.sup_le_iff, Fintype.mem_piFinset, Finset.mem_Icc,
    Finset.mem_univ, forall_const, Pi.zero_apply, zero_sub, Int.natAbs_neg]
  exact forall_congr' fun i => by omega

namespace IsQuasiLocalAlgebra

variable {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι}
  {Φ : ℝ → ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}

/-- A gapped path is an admissible family. -/
theorem IsGappedPath.exists_admissible (hΦ : hι.IsGappedPath Φ) :
    ∃ R C : ℝ, IsAdmissibleFamily dist R C Φ := by
  obtain ⟨R, hR⟩ := hΦ.range
  obtain ⟨C, hC⟩ := hΦ.bounded
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hΦ.contDiffOn ∅).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  refine ⟨R, max C C₀, hΦ.isSelfAdjoint,
    fun s hs X ⟨x, hx, y, hy, h⟩ =>
      hR s hs X ⟨x, hx, y, hy, h.le.trans (dist_le_sqrt_sq_add_sq x y)⟩,
    hΦ.contDiffOn, fun s hs X => ?_, fun s hs X => ?_⟩
  · exact ((le_add_of_nonneg_right (by positivity)).trans (hC s hs X)).trans (le_max_left _ _)
  · rcases X.eq_empty_or_nonempty with rfl | hX
    · exact (hC₀ s hs).trans (le_max_right _ _)
    · refine le_trans ?_ ((hC s hs X).trans (le_max_left _ _))
      have h1 : (1 : ℝ) ≤ X.card := Nat.one_le_cast.2 hX.card_pos
      exact (le_mul_of_one_le_left (norm_nonneg _) h1).trans
        (le_add_of_nonneg_left (norm_nonneg _))

variable [NeZero n]

/-- **The ground states at the ends of a gapped path differ by an automorphism cuttable
compatibly with the symmetries of the path.** -/
theorem IsGappedPath.exists_transport (hΦ : hι.IsGappedPath Φ) :
    ∃ ω : ℝ → A →ₗ[ℂ] ℂ, (∀ s ∈ Icc (0 : ℝ) 1, IsGroundState ι (Φ s) (ω s) ∧
      ∀ φ, IsGroundState ι (Φ s) φ → φ = ω s) ∧
    ∃ τ : A ≃⋆ₐ[ℂ] A, ω 1 = (ω 0).comp τ.toAlgEquiv.toLinearMap ∧
      ∀ B : Set (A ≃⋆ₐ[ℂ] A), (∀ f ∈ B, ∀ X a, f (ι X a) ∈ localRange ι X) →
        (∀ f ∈ B, ∀ s ∈ Icc (0 : ℝ) 1, ∀ X, f (ι X (Φ s X)) = ι X (Φ s X)) →
        IsCuttableWith hι B τ := by
  obtain ⟨R, C, hA⟩ := hΦ.exists_admissible
  obtain ⟨ω, γ, hω, η, hη, Cω, hreg⟩ := hΦ.groundState
  refine ⟨ω, fun s hs => ⟨(hω s hs).1.isGroundState, (hω s hs).2⟩,
    hA.exists_cuttableWith_transport hι (fun s hs => (hω s hs).1) 0 hη
      (Cω := 2 * max Cω 0) fun a K h s hs => ?_⟩
  have hK : 0 ≤ K := by
    obtain ⟨b, -, hb⟩ := h 1 le_rfl
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hb) (Real.exp_pos _)
  obtain ⟨hlt, hle⟩ := hι.tailNorm_lt_top_of_approx (f := fun t => Real.exp (-t ^ η)) (a := a) hK
    fun N hN => by
      obtain ⟨b, hb, hb'⟩ := h N hN
      rw [supGeometry_ball_zero_eq] at hb
      exact ⟨b, hb, hb'⟩
  obtain ⟨D, hD, hDle⟩ := hreg a hlt s hs
  refine ⟨D, hD, hDle.trans ((mul_le_mul (le_max_left Cω 0) hle ENNReal.toReal_nonneg
    (le_max_right _ _)).trans ?_)⟩
  nlinarith [le_max_right Cω 0, norm_nonneg a]

/-- **The ground state of a short-range entangled interaction is a prepared state.** -/
theorem IsShortRangeEntangled.exists_preparedState
    {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X} (hΦ : hι.IsShortRangeEntangled Φ) :
    ∃ ω, IsGroundState ι Φ ω ∧ IsPreparedState hι ω ∧ ∀ φ, IsGroundState ι Φ φ → φ = ω := by
  obtain ⟨h, e₀, Ψ, hh, he₀, hrank, hΨ, h1, hterm, h0⟩ := hΦ
  obtain ⟨i, hi⟩ := hh.exists_forall_eigenvalues_lt he₀ hrank
  obtain ⟨ω, hω, τ, hτ, hcut⟩ := hΨ.exists_transport
  rw [← show Ψ 1 = Φ from funext h1]
  obtain ⟨w, e, he, rfl⟩ := hh.exists_diagonal_lowest_zero hi
  obtain ⟨hpure, hprod⟩ := (hω 0 (left_mem_Icc.2 zero_le_one)).1.isPureState_and_product
    (fun X hX => h0 X (by omega)) w e he hterm
  have hr : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  exact ⟨ω 1, (hω 1 hr).1, ⟨ω 0, τ, hpure, hprod,
    (hcut ∅ (fun _ h => h.elim) fun _ h => h.elim).isCuttable, hτ⟩, (hω 1 hr).2⟩

/-- The ground state of a symmetric short-range entangled interaction is symmetric. -/
theorem IsShortRangeEntangled.apply_eq {Φ : ∀ X : Finset (Fin 2 → ℤ), VolumeOp (fun _ => n) X}
    (hΦ : hι.IsShortRangeEntangled Φ) {ω : A →ₗ[ℂ] ℂ} (hω : IsGroundState ι Φ ω)
    (f : A ≃⋆ₐ[ℂ] A) (hloc : ∀ X a, ∃ a', f (ι X a) = ι X a')
    (hfix : ∀ X, f (ι X (Φ X)) = ι X (Φ X)) (a : A) : ω (f a) = ω a := by
  obtain ⟨ω₁, -, -, huniq⟩ := hΦ.exists_preparedState
  have h := (huniq _ (hω.comp_symmetry f hloc hfix)).trans (huniq _ hω).symm
  exact LinearMap.congr_fun h a

end IsQuasiLocalAlgebra

end SharedLemmas.Quantum.Lattice

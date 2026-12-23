/-
The l-centre of the quantum group of a reductive group at a point of a Borel subgroup.
-/
import Canon.Lemmas.StatementNotions.GenusOne.BracketVectors
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalCell
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFractions
import Canon.Lemmas.StatementNotions.GenusOne.FlagBundle
import Canon.Lemmas.StatementNotions.GenusOne.PowerMonomials
import Canon.Lemmas.StatementNotions.GenusOne.TriangularRigidity

/-!
# The `l`-centre at a point of a Borel subgroup

The functions on a reductive group `G` have values in the `l`-centre of the quantum group of `G` at
a root of unity of order `l`.  At a point of the `l`-centre that lies over a point of the Borel
subgroup, the powers of the positive root vectors vanish.

## Main results

* `StatementNotions.GenusOne.borelPt_coeff`: the coefficients at a point of the Borel subgroup.
* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.apply_borelPt`: the `l`-centre.
-/

open ChainFactorization HopfAlgebra QuantumGroup QuantumGroup.ReductiveDatum.envelopingAlgebra
open FurtherNotions.QuantumGroup.ReductiveDatum ShortProofs.GoodLocus
open Multiplicative (ofAdd)
open Uq

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q}
  {hq : G.IsFrobeniusOrder q} {w : List I}
  {j : ClassicalFunctions G →ₐ[ℂ] latticeSpecialization ℂ G.weightDatum q}
  {φ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **Points of the Borel subgroup** do not lower the weights, and they keep the part of each weight
up to the values of the torus. -/
theorem borelPt_coeff [Finite G.cartan.roots] [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))] (hφ : IsWeightTorus G φ)
    (F : RootDecomposition φ (rootDatum G)) {A : Type} [CommRing A] [Algebra ℂ A]
    (τ : Multiplicative Λ →* A) (b : G.cartan.roots → A) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] {x : Λ} {ν : I →₀ ℕ} {v : V.V}
    (hv : v ∈ weightSpace G ℂ V.ρ (x + Finsupp.linearCombination ℕ G.root ν))
    {ψ : Module.Dual ℂ V.V} (hψ : ∀ y ≠ x, ∀ u ∈ weightSpace G ℂ V.ρ y, ψ u = 0) :
    ((F.cellDatum (base G)).borelPt τ b).toAlgHom (ClassicalFunctions.coeff V v ψ) =
      ψ v • τ (ofAdd x) := by
  classical
  obtain ⟨r, -, hr⟩ := exists_pos_mem_closure_coroot G
  have hM := isGroupRep_of_classicalRep G V
  obtain ⟨n, e, w, he, he'⟩ := exists_weightBasis hM
  have hχ (i j) : φ (coeffAt hM (e.coord i) (e j)) =
      if i = j then AddMonoidAlgebra.single (w i) 1 else 0 := by
    obtain rfl | h := eq_or_ne i j
    · simp [hφ _ hM _ _ _ (he i)]
    · simp [hφ _ hM _ _ _ (he j), h]
  obtain ⟨N, U, σ, -, hσ, hc, hw, -⟩ := exists_weightRep_of_comatrix (isComatrix_coeffAt hM e) hχ
  have hp := isFlagged_borelPt (D := F.cellDatum (base G)) (b := base G)
    (fun i hi => (mem_lpos_cellDatum F (base G)).1 hi) hr U τ b
  have h0 : 0 ≤ (rootDatum G).toLinearMap (Finsupp.linearCombination ℕ G.root ν) r := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [map_nsmul, LinearMap.smul_apply, ← CommutingPairs.root_simpleEquiv]
    exact nsmul_nonneg (hr _ (RootPairing.Base.isPos_of_mem_support
      (CommutingPairs.simpleEquiv G i).2)).le _
  have h1 (i l) : (e.repr v l * ψ (e i)) • ((F.cellDatum (base G)).borelPt τ b).toAlgHom
      (coeffAt hM (e.coord i) (e l)) =
        (e.repr v l * ψ (e i)) • if l = i then τ (ofAdd x) else 0 := by
    by_cases h : e.repr v l * ψ (e i) = 0
    · rw [h, zero_smul, zero_smul]
    obtain ⟨h, h'⟩ := mul_ne_zero_iff.1 h
    have hl : w l = x + Finsupp.linearCombination ℕ G.root ν :=
      by_contra fun h0 => h (he' l _ (Ne.symm h0) v hv)
    have hi : w i = x := by_contra fun h0 => h' (hψ _ h0 _ (he i))
    refine congrArg _ ?_
    rw [← hc]
    split_ifs with hil
    · rw [hil, ← hi, ← hw]
      exact hp.2 _
    · refine hp.1 (σ i) (σ l) (hσ.ne (Ne.symm hil)) ?_
      change (rootDatum G).toLinearMap (U.χ (σ i)) r ≤ (rootDatum G).toLinearMap (U.χ (σ l)) r
      rw [hw, hw, hi, hl, map_add, LinearMap.add_apply]
      exact le_add_of_nonneg_right h0
  refine (congrArg _ (coeffAt_eq_sum hM e ψ v)).trans ?_
  simp_rw [map_sum, map_smul, h1, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    ← Finset.sum_smul]
  conv_rhs => rw [← e.sum_repr v, map_sum]
  simp

/-- **The `l`-centre at a point of a Borel subgroup**: the powers of the positive root vectors
vanish, and the torus elements have the values of the characters. -/
theorem HalfRMatrix.IsClassicalMap.apply_borelPt [Finite G.cartan.roots]
    [Algebra.FiniteType ℂ (ClassicalFunctions G)]
    [ConnectedSpace (PrimeSpectrum (ClassicalFunctions G))] (hφ : IsWeightTorus G φ)
    (F : RootDecomposition φ (rootDatum G)) (hj : P.IsClassicalMap hq j)
    (hj' : Function.Injective j) (hP : P.IsRMatrix) (hw : G.cartan.IsLongestWord w)
    (hg : Uq.IsGoodValue G.cartan q)
    -- the `l`-centre
    {Z : Type*} [CommRing Z] [Algebra Z (latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (orderOf q • p)))
    -- a point that lies over a point of the Borel subgroup
    {A : Type} [CommRing A] [Algebra ℂ A] {τ : Multiplicative Λ →* A} {b : G.cartan.roots → A}
    {π : Z →+* A} (hπ : ∀ z a, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z = j a →
      π z = ((F.cellDatum (base G)).borelPt τ b).toAlgHom a) :
    (∀ z r, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
      latticeSpecialization.ofRootLattice _
        (deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q → π z = 0) ∧
      ∀ z x, algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        latticeSpecialization.K ℂ _ q (2 • orderOf q • x) → π z = τ (ofAdd (-x)) := by
  -- the torus elements are units
  have hK (y : Λ) : ∃ k, IsUnit (π k) ∧ algebraMap Z (latticeSpecialization ℂ G.weightDatum q) k =
      latticeSpecialization.K ℂ _ q (orderOf q • y) := by
    obtain ⟨k, hk⟩ := (hZ' _).2 (K_mem_span_monomial hw G.weightDatum hg y)
    obtain ⟨k', hk'⟩ := (hZ' _).2 (K_mem_span_monomial hw G.weightDatum hg (-y))
    refine ⟨k, (IsUnit.of_mul_eq_one k' (hZ ?_)).map π, hk⟩
    rw [map_mul, hk, hk', latticeSpecialization.K_mul_K, ← smul_add, add_neg_cancel, smul_zero,
      latticeSpecialization.K_zero, map_one]
  have hdom {x : Λ} (hx : ∀ i, 0 ≤ G.coroot i x) (z)
      (hz : algebraMap Z (latticeSpecialization ℂ G.weightDatum q) z =
        latticeSpecialization.K ℂ _ q (2 • orderOf q • x)) : π z = τ (ofAdd (-x)) := by
    obtain ⟨V, _, v, ψ, hv, hF, hE, hψ, hψv, -⟩ := exists_lowest_classical hw hx
    refine (hπ z _ (hz.trans (apply_coeff_eq_K hj hP hv hF hE hψv).symm)).trans
      ((borelPt_coeff hφ F τ b V (ν := 0) (by simpa using hv) hψ).trans ?_)
    rw [hψv, one_smul]
  refine ⟨fun z r hz => ?_, fun z x hz => ?_⟩
  · obtain ⟨x, hx, f, hf, hfJ⟩ := hj.exists_eq_K_mul_raisePower hφ hj' hP hw
      (n := Pi.single r 1) (by simp)
    have h0 : loweringIdeal G ≤ RingHom.ker ((F.cellDatum (base G)).borelPt τ b).toAlgHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨V, _, x, ν, hν, v, hv, ψ, hψ, rfl⟩
      refine (borelPt_coeff hφ F τ b V hv hψ).trans ?_
      rw [hψ _ hν v hv, zero_smul]
    have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
      IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
    obtain ⟨k, hk, hk'⟩ := hK (2 • x)
    obtain ⟨k₁, hk₁, hk₁'⟩ :=
      hK (-rootSum G.weightDatum (G.cartan.wordWeight w (Pi.single r 1)))
    have h1 := hπ (k * (z * k₁)) f (by
      rw [map_mul, map_mul, hk', hk₁', hz, hf, raisePower, specE_nsmul G.isFiniteType hq.one_lt
        hq.odd hq.coprime hζ hg hw, smul_comm 2, map_nsmul, map_nsmul, smul_neg, ← Pi.single_smul,
        specMonomial_single_pos, map_pow, nsmul_one, Nat.cast_id])
    rw [RingHom.mem_ker.1 (h0 hfJ), map_mul, map_mul, hk.mul_right_eq_zero,
      hk₁.mul_left_eq_zero] at h1
    exact h1
  · obtain ⟨y, hy, hy'⟩ := exists_dominant_add (G := G) x
    obtain ⟨k, hk, hk'⟩ := hK (2 • y)
    rw [smul_comm] at hk'
    have h1 := hdom hy' (k * z) (by
      rw [map_mul, hk', hz, latticeSpecialization.K_mul_K, smul_add, smul_add])
    rw [map_mul, neg_add, ofAdd_add, map_mul, ← hdom hy k hk'] at h1
    exact hk.mul_left_cancel h1

end StatementNotions.GenusOne

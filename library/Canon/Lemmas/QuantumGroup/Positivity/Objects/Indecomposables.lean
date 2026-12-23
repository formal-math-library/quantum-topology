/-
Indecomposable pieces of the words of every weight and the numbers attached to them.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.BasicFamily
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Laws

/-!
# Indecomposable pieces

A choice, in every weight, of a basic family of pieces by which every word is decomposed, with
multiplicities symmetric under `q ↦ q⁻¹`, attaches to every piece a vector of multiplicities in
`ℕ[q, q⁻¹]` that does not depend on choices.

* `QuantumGroup.PositivityRoute.Indecomposables`: the choice.
* `QuantumGroup.PositivityRoute.Indecomposables.pieceClass`: the multiplicities of a piece.
* `QuantumGroup.PositivityRoute.Indecomposables.pairing`: the graded dimensions of homomorphisms.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] {C : CartanDatum I}

/-- A basic family of pieces in every weight, decomposing every word symmetrically. -/
structure Indecomposables (L : OperatorLaws C) where
  /-- The indices of the pieces of a weight. -/
  Index : (I → ℕ) → Type
  /-- The pieces. -/
  piece : ∀ ν, Index ν → Piece (L.wordHoms ν)
  /-- The pieces of a weight form a basic family. -/
  basic : ∀ ν, IsBasicFamily fun i => (piece ν i).toSummand
  /-- The decomposition of a word. -/
  decomp : ∀ ν (w : Word ν),
    Decomposition (fun i => (piece ν i).toSummand) (L.wordPiece w).toSummand
  /-- The terms of a word are symmetric in the shift. -/
  symm : ∀ ν (w : Word ν) (i : Index ν) (m : ℤ),
    Nat.card {k // (decomp ν w).index k = i ∧ (decomp ν w).shift k = m} =
      Nat.card {k // (decomp ν w).index k = i ∧ (decomp ν w).shift k = -m}

/-- The Laurent monomials lie in `ℕ[q, q⁻¹]`. -/
theorem X_zpow_mem_natLaurent (m : ℤ) : (RatFunc.X : RatFunc ℚ) ^ m ∈ natLaurent := by
  have h1 : (RatFunc.X : RatFunc ℚ) ∈ natLaurent := Subsemiring.subset_closure (by simp)
  have h2 : (RatFunc.X : RatFunc ℚ)⁻¹ ∈ natLaurent := Subsemiring.subset_closure (by simp)
  rcases m with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_mem h1 n
  · rw [zpow_negSucc, ← inv_pow]
    exact pow_mem h2 (n + 1)

/-- The coefficient of `q ^ N` in a monomial times a power series. -/
theorem coeff_X_zpow_smul_ofPowerSeries (m N : ℤ) (g : PowerSeries ℚ) :
    ((RatFunc.X : RatFunc ℚ) ^ m • HahnSeries.ofPowerSeries ℤ ℚ g).coeff N =
      if N - m < 0 then 0 else PowerSeries.coeff (N - m).natAbs g := by
  have hX : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1 :=
    RatFunc.coe_X
  rw [Algebra.smul_def, map_zpow₀, hX, ← RatFunc.single_zpow]
  have h := HahnSeries.coeff_single_mul_add (r := (1 : ℚ))
    (x := HahnSeries.ofPowerSeries ℤ ℚ g) (a := N - m) (b := m)
  rw [sub_add_cancel, one_mul] at h
  rw [h]
  exact PowerSeries.coeff_coe g (N - m)

/-- A Laurent polynomial with natural coefficients that are not all zero is not zero. -/
theorem sum_X_zpow_ne_zero {κ : Type*} (s : Finset κ) (hs : s.Nonempty) (f : κ → ℤ) :
    ∑ k ∈ s, (RatFunc.X : RatFunc ℚ) ^ f k ≠ 0 := by
  classical
  obtain ⟨k₀, hk₀⟩ := hs
  intro h
  have hX : algebraMap (RatFunc ℚ) (LaurentSeries ℚ) RatFunc.X = HahnSeries.single 1 1 :=
    RatFunc.coe_X
  have h2 := congrArg (fun x => (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) x).coeff (f k₀)) h
  simp only [map_sum, map_zpow₀, hX, ← RatFunc.single_zpow, HahnSeries.coeff_sum, map_zero,
    HahnSeries.coeff_zero, HahnSeries.coeff_single] at h2
  refine ne_of_gt (Finset.sum_pos' (fun k _ => ?_) ⟨k₀, hk₀, by rw [if_pos rfl]; exact one_pos⟩) h2
  split_ifs <;> norm_num

/-- A piece with another shift. -/
abbrev Piece.shifted {O A : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A} (P : Piece H)
    (c : ℤ) : Piece H :=
  { P with shift := P.shift + c }

/-- A decomposition of a piece, moved to the piece with another shift. -/
abbrev Decomposition.shifted {O A J : Type} [Ring A] [Algebra ℝ A] {H : GradedHoms O A}
    {Q : J → Piece H} {P : Piece H} (d : Decomposition (fun j => (Q j).toSummand) P.toSummand)
    (c : ℤ) : Decomposition (fun j => (Q j).toSummand) (P.shifted c).toSummand where
  Index := d.Index
  index := d.index
  shift k := d.shift k + c
  incl := d.incl
  proj := d.proj
  incl_mem k := by
    obtain ⟨h1, h2, h3⟩ := Piece.mem_corner_iff.mp (d.incl_mem k)
    exact Piece.mem_corner_iff.mpr ⟨H.mem_of_eq h1 (by ring), h2, h3⟩
  proj_mem k := by
    obtain ⟨h1, h2, h3⟩ := Piece.mem_corner_iff.mp (d.proj_mem k)
    exact Piece.mem_corner_iff.mpr ⟨H.mem_of_eq h1 (by ring), h2, h3⟩
  proj_mul_incl_self := d.proj_mul_incl_self
  proj_mul_incl := d.proj_mul_incl
  sum_incl_mul_proj := d.sum_incl_mul_proj

namespace Indecomposables

variable {L : OperatorLaws C} (X : Indecomposables L)

/-- The set of all pieces. -/
abbrev Summands : Type := Σ ν, X.Index ν

/-- The pieces of a weight, as summands. -/
noncomputable abbrev family (ν : I → ℕ) : X.Index ν → Summand (L.wordHoms ν) :=
  fun i => (X.piece ν i).toSummand

/-- Every piece is decomposed by the indecomposable ones. -/
theorem nonempty_decomposition {ν : I → ℕ} (Q : Piece (L.wordHoms ν)) :
    Nonempty (Decomposition (X.family ν) Q.toSummand) := by
  have he : Piece.toMatrix Q.idem ∈ ((L.wordPiece Q.obj).shifted Q.shift).toSummand.corner
      ((L.wordPiece Q.obj).shifted Q.shift).toSummand 0 :=
    Piece.toMatrix_mem_corner_iff.mpr
      ⟨GradedHoms.mem_of_eq _ Q.idem_mem (by ring), one_mul _, mul_one _⟩
  obtain ⟨d⟩ := (X.basic ν).nonempty_decomposition_cut ((X.decomp ν Q.obj).shifted Q.shift) he
    (by rw [Piece.toMatrix_mul, Q.idem_mul_idem])
  exact ⟨{
    Index := d.Index
    index := d.index
    shift := d.shift
    incl := d.incl
    proj := d.proj
    incl_mem := fun k => by
      obtain ⟨h1, h2, h3⟩ := d.incl_mem k
      exact ⟨fun i j => GradedHoms.mem_of_eq _ (h1 i j) (by simp), h2, h3⟩
    proj_mem := fun k => by
      obtain ⟨h1, h2, h3⟩ := d.proj_mem k
      exact ⟨fun i j => GradedHoms.mem_of_eq _ (h1 i j) (by simp), h2, h3⟩
    proj_mul_incl_self := d.proj_mul_incl_self
    proj_mul_incl := d.proj_mul_incl
    sum_incl_mul_proj := d.sum_incl_mul_proj }⟩

/-- The multiplicities of the indecomposable pieces in a piece. -/
noncomputable def pieceClass {ν : I → ℕ} (Q : Piece (L.wordHoms ν)) :
    X.Summands →₀ RatFunc ℚ :=
  (X.nonempty_decomposition Q).some.multiplicity.mapDomain (Sigma.mk ν)

/-- The multiplicities of a piece can be read from any decomposition. -/
theorem pieceClass_eq {ν : I → ℕ} {Q : Piece (L.wordHoms ν)}
    (d : Decomposition (X.family ν) Q.toSummand) :
    X.pieceClass Q = d.multiplicity.mapDomain (Sigma.mk ν) := by
  rw [pieceClass, (X.basic ν).multiplicity_eq d (X.nonempty_decomposition Q).some]

/-- The multiplicities as a sum over the terms of a decomposition. -/
theorem pieceClass_eq_sum {ν : I → ℕ} {Q : Piece (L.wordHoms ν)}
    (d : Decomposition (X.family ν) Q.toSummand) :
    X.pieceClass Q = ∑ k, Finsupp.single (⟨ν, d.index k⟩ : X.Summands)
      ((RatFunc.X : RatFunc ℚ) ^ d.shift k) := by
  simp [X.pieceClass_eq d, Decomposition.multiplicity, Finsupp.mapDomain_finsetSum]

/-- The multiplicities of a piece lie in `ℕ[q, q⁻¹]`. -/
theorem pieceClass_mem {ν : I → ℕ} (Q : Piece (L.wordHoms ν)) (a : X.Summands) :
    X.pieceClass Q a ∈ natLaurent := by
  classical
  rw [X.pieceClass_eq_sum (X.nonempty_decomposition Q).some, Finsupp.finsetSum_apply]
  refine sum_mem fun k _ => ?_
  rw [Finsupp.single_apply]
  split_ifs
  exacts [X_zpow_mem_natLaurent _, zero_mem _]

/-- A decomposition by pieces gives the multiplicities as a combination of theirs. -/
theorem pieceClass_eq_sum_smul {ν : I → ℕ} {Q : Piece (L.wordHoms ν)} {J : Type}
    {R : J → Piece (L.wordHoms ν)} (d : Decomposition (fun j => (R j).toSummand) Q.toSummand) :
    X.pieceClass Q =
      ∑ k, (RatFunc.X : RatFunc ℚ) ^ d.shift k • X.pieceClass (R (d.index k)) := by
  rw [X.pieceClass_eq (d.bind fun k => (X.nonempty_decomposition (R (d.index k))).some),
    Decomposition.multiplicity_bind, Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun k _ => Finsupp.mapDomain_smul _ _

/-- The graded dimensions of the homomorphisms between two indecomposable pieces of a weight. -/
noncomputable def pairingOn (ν : I → ℕ) (i j : X.Index ν) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (Module.finrank ℝ ((X.family ν i).corner (X.family ν j) (n : ℤ)) : ℚ)

open Classical in
/-- The graded dimensions of the homomorphisms between indecomposable pieces. -/
noncomputable def pairing (a b : X.Summands) : PowerSeries ℚ :=
  if h : a.1 = b.1 then X.pairingOn b.1 (h ▸ a.2) b.2 else 0

/-- The pairing within a weight. -/
theorem pairing_mk (ν : I → ℕ) (i j : X.Index ν) :
    X.pairing ⟨ν, i⟩ ⟨ν, j⟩ = X.pairingOn ν i j := by
  simp [pairing]

/-- Pieces of different weights do not pair. -/
theorem pairing_eq_zero {a b : X.Summands} (h : a.1 ≠ b.1) : X.pairing a b = 0 := dif_neg h

/-- The constant term of the pairing. -/
theorem constantCoeff_pairingOn (ν : I → ℕ) (i j : X.Index ν) :
    PowerSeries.constantCoeff (X.pairingOn ν i j) =
      Module.finrank ℝ ((X.family ν i).corner (X.family ν j) 0) := by
  rw [pairingOn, PowerSeries.constantCoeff_mk]
  rfl

/-- The monomial times the pairing counts the homomorphisms of every degree. -/
theorem coeff_pairingOn (ν : I → ℕ) (i j : X.Index ν) (m N : ℤ) :
    ((RatFunc.X : RatFunc ℚ) ^ m • HahnSeries.ofPowerSeries ℤ ℚ (X.pairingOn ν i j)).coeff N =
      Module.finrank ℝ ((X.family ν i).corner (X.family ν j) (N - m)) := by
  rw [coeff_X_zpow_smul_ofPowerSeries]
  split_ifs with h
  · have h0 : (X.family ν i).corner (X.family ν j) (N - m) = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun f hf => (X.basic ν).eq_zero_of_neg i j _ h f hf
    rw [h0, finrank_bot, Nat.cast_zero]
  · rw [pairingOn, PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp h)]

end Indecomposables

end PositivityRoute

end QuantumGroup

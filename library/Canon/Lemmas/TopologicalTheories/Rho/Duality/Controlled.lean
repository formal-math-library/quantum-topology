/-
Controlled Poincaré duality on the nerves of a closed manifold.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Duality.Comparison
import Canon.Lemmas.TopologicalTheories.Rho.Duality.DualMatrix
import Canon.Lemmas.TopologicalFour.LTwoSignature.ControlledForm

/-!
# Controlled Poincaré duality

On the fine nerves of a closed manifold with a locally generating cycle `z` the cup product on
`z` has a local inverse up to local homotopy: a chain map `χ` from the dual, with `P χ` homotopic
to the transposed round trip outside the top degree.  In dimension four the symmetrisations form
a hermitian pair.

## Main definitions

* `FarTopology.Rho.Duality.IsControlledDuality`: the data in dimension four.

## Main results

* `FarTopology.Rho.Duality.exists_dualityMatrix`: the inverse, in every dimension.
* `FarTopology.Rho.Duality.exists_controlledDuality`: the hermitian pair in dimension four.
-/

open Matrix Finsupp SingularSubdivision AlgebraicTopology
open TopologicalFour.LTwo TopologicalFour.Twisted

noncomputable section

open scoped Classical

namespace FarTopology.Rho.Duality

variable {X : Type} [MetricSpace X] {ε : ℝ} {N : Nerve X ε} {d : ℕ}

/-- The cup product pairs complementary degrees. -/
theorem isSupported_cupMatrix {m : ℕ} {z : singularChain X m} (i j : Idx N m)
    (h : cupMatrix N z i j ≠ 0) : (i.1 : ℕ) + j.1 = m := by
  by_contra hne
  exact h (congrFun (congrFun (if_neg hne : cupFam N z i.1 j.1 = 0) i.2) j.2)

/-- Matrices pairing complementary degrees avoid the top degree. -/
theorem isSupportedIn_of_degree {m : ℕ} {A : Matrix (Idx N m) (Idx N m) ℚ}
    (h : ∀ i j, A i j ≠ 0 → (i.1 : ℕ) + j.1 = m) : IsSupportedIn (fun i => ¬IsTop i) A :=
  fun i j hij => by
    have := h i j hij
    constructor <;> simp only [IsTop] <;> omega

/-- The column sums in degree zero of a product of assembled matrices of complementary degrees. -/
theorem sum_assemble_mul_zero {m : ℕ} {F G : ∀ k l, Matrix (N.Tuple k) (N.Tuple l) ℚ}
    (hF : ∀ q, q ≠ m → F 0 q = 0) (w : N.Tuple 0) :
    ∑ v, (assemble N m F * assemble N m G) ⟨0, v⟩ ⟨0, w⟩ = ∑ v, (F 0 m * G m 0) v w := by
  rw [assemble_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  show (∑ q : Fin (m + 2), F 0 q * G q 0) v w = _
  rw [sum_eq_single_degree (fun q => F 0 q * G q 0) m fun q hq => by rw [hF q hq, Matrix.zero_mul],
    if_pos (by omega)]

variable {z : singularChain X (d + 1)} {η : ℝ} {u : ∀ l k, N.Tuple l → singularCochain X ℚ k}
  (hu : IsDualFamily N z η (d + 1) u)

include hu in
/-- The column sums of the product with the dual matrix. -/
theorem sum_cupMatrix_mul_dualMatrix (hz : singularChainBoundary X (d + 1) z = 0)
    (w : N.Tuple 0) :
    ∑ v, (cupMatrix N z * dualMatrix N (d + 1) u) ⟨0, v⟩ ⟨0, w⟩ = 1 := by
  rw [cupMatrix, dualMatrix, sum_assemble_mul_zero (fun q hq => if_neg (by omega)), cupFam,
    if_pos (by omega)]
  simp only [Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [show dualFam N u (d + 1) 0 = readBlock (u 0 (d + 1)) (N.ofTuples (d + 1)) from rfl,
    sum_cupBlock_mul_readBlock_left hu hz w]
  norm_num [cupSign]

include hu in
/-- The column sums of the product of the transpose with the dual matrix. -/
theorem sum_cupMatrix_transpose_mul_dualMatrix (hz : singularChainBoundary X (d + 1) z = 0)
    (hsign : cupSign (d + 1) = -1) (w : N.Tuple 0) :
    ∑ v, ((cupMatrix N z)ᵀ * dualMatrix N (d + 1) u) ⟨0, v⟩ ⟨0, w⟩ = 1 := by
  rw [cupMatrix, assemble_transpose, dualMatrix,
    sum_assemble_mul_zero (fun q hq => by rw [cupFam, if_neg (by omega), Matrix.transpose_zero]),
    cupFam, if_pos (by omega), hsign]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    ← Finset.mul_sum]
  rw [show dualFam N u (d + 1) 0 = readBlock (u 0 (d + 1)) (N.ofTuples (d + 1)) from rfl,
    sum_cupBlock_mul_readBlock_right hu hz w]
  norm_num

variable [CompactSpace X]

/-- Products of complementary degree which see only the round trip are homotopic to it. -/
theorem exists_homotopy_mul {n : ℕ}
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ Φ.source)
    (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ δ →
      ∀ Q χ : Matrix (Idx N m) (Idx N m) ℚ,
      IsLocal (idxPos N m) (idxPos N m) δ Q → IsLocal (idxPos N m) (idxPos N m) δ χ →
      (∀ i j, Q i j ≠ 0 → (i.1 : ℕ) + j.1 = m) → (∀ i j, χ i j ≠ 0 → (i.1 : ℕ) + j.1 = m) →
      (coboundary N m)ᵀ * Q = Q * coboundary N m →
      coboundary N m * χ = χ * (coboundary N m)ᵀ →
      IsHomotopicWithin (idxPos N m) δ (coboundary N m)ᵀ (coboundary N m)
        ((roundTrip N m)ᵀ * Q) Q →
      (∀ w : N.Tuple 0, ∑ v, (Q * χ) ⟨0, v⟩ ⟨0, w⟩ = 1) →
      ∃ H E, IsLocal (idxPos N m) (idxPos N m) r H ∧ IsSupportedIn IsTop E ∧
        Q * χ - (roundTrip N m)ᵀ = (coboundary N m)ᵀ * H + H * (coboundary N m)ᵀ + E := by
  obtain ⟨δ₁, hδ₁, hcmp⟩ := exists_comparison hX m hr
  refine ⟨min (δ₁ / 2) (r / 2), lt_min (half_pos hδ₁) (half_pos hr),
    fun ε N hε hεδ Q χ hQ hχ hQdeg hχdeg hQd hχd hQt hsum => ?_⟩
  have hδ' : min (δ₁ / 2) (r / 2) ≤ δ₁ / 2 := min_le_left _ _
  have hQχ : (coboundary N m)ᵀ * (Q * χ) = Q * χ * (coboundary N m)ᵀ := by
    rw [← mul_assoc, hQd, mul_assoc, hχd, mul_assoc]
  obtain ⟨H, E, hH, hE, e⟩ := hcmp ε N hε (by linarith) (Q * χ - 1)
    (((hQ.mul hχ).mono (by linarith)).sub ((isLocal_one _).mono hδ₁.le))
    (fun i j hij => by
      by_contra hne
      refine hij ?_
      rw [Matrix.sub_apply, Matrix.one_apply_ne fun h => hne (congrArg Sigma.fst h), sub_zero,
        Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_contra h
      have h1 := hQdeg i k (left_ne_zero_of_mul h)
      have h2 := hχdeg k j (right_ne_zero_of_mul h)
      exact hne (Fin.ext (by omega)))
    (by rw [mul_sub, sub_mul, hQχ, Matrix.mul_one, Matrix.one_mul])
    (fun w => by
      have h1 : ∑ v : N.Tuple 0, (1 : Matrix (Idx N m) (Idx N m) ℚ) ⟨0, v⟩ ⟨0, w⟩ = 1 := by
        rw [Finset.sum_eq_single w, Matrix.one_apply_eq]
        · exact fun v _ hv => Matrix.one_apply_ne fun h => hv (eq_of_heq (Sigma.mk.inj_iff.1 h).2)
        · exact fun h => absurd (Finset.mem_univ w) h
      simp only [Matrix.sub_apply, Finset.sum_sub_distrib, hsum w]
      exact sub_eq_zero.2 h1.symm)
  obtain ⟨K, hK, eK⟩ := hQt
  refine ⟨H - K * χ, E, hH.sub ((hK.mul hχ).mono (by linarith [min_le_right (δ₁ / 2) (r / 2)])),
    hE, ?_⟩
  rw [mul_sub, Matrix.mul_one, ← mul_assoc] at e
  have e' : (roundTrip N m)ᵀ * Q * χ =
      Q * χ + ((coboundary N m)ᵀ * K * χ + K * χ * (coboundary N m)ᵀ) := by
    rw [sub_eq_iff_eq_add'.1 eK, add_mul, add_mul, mul_assoc K (coboundary N m), hχd,
      ← mul_assoc K]
  rw [e'] at e
  rw [mul_sub, sub_mul, ← mul_assoc]
  linear_combination (norm := abel) e

/-- **Controlled Poincaré duality.**  On the nerves of small scale the cup product on a locally
generating cycle has a local inverse up to local homotopy outside the top degree. -/
theorem exists_dualityMatrix
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))), x ∈ Φ.source)
    (hz : IsLocallyGenerating z) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ δ →
      ∃ χ, IsLocal (idxPos N (d + 1)) (idxPos N (d + 1)) r χ ∧
        (∀ i j, χ i j ≠ 0 → (i.1 : ℕ) + j.1 = d + 1) ∧
        coboundary N (d + 1) * χ = χ * (coboundary N (d + 1))ᵀ ∧
        IsHomotopicWithin (idxPos N (d + 1)) r (coboundary N (d + 1)) (coboundary N (d + 1))ᵀ
          (roundTrip N (d + 1) * χ) χ ∧
        (∃ H E, IsLocal (idxPos N (d + 1)) (idxPos N (d + 1)) r H ∧ IsSupportedIn IsTop E ∧
          cupMatrix N z * χ - (roundTrip N (d + 1))ᵀ =
            (coboundary N (d + 1))ᵀ * H + H * (coboundary N (d + 1))ᵀ + E) ∧
        (cupSign (d + 1) = -1 → ∃ H E, IsLocal (idxPos N (d + 1)) (idxPos N (d + 1)) r H ∧
          IsSupportedIn IsTop E ∧ (cupMatrix N z)ᵀ * χ - (roundTrip N (d + 1))ᵀ =
            (coboundary N (d + 1))ᵀ * H + H * (coboundary N (d + 1))ᵀ + E) := by
  obtain ⟨δ₁, hδ₁, hmul⟩ := exists_homotopy_mul hX (d + 1) hr
  set s := min δ₁ r with hs
  have hs₀ : 0 < s := lt_min hδ₁ hr
  obtain ⟨δ₂, hδ₂, hdual⟩ := exists_dualFamily hX hz (half_pos hs₀)
  refine ⟨min δ₂ (s / 20), lt_min hδ₂ (by linarith), fun ε N hε hεδ => ?_⟩
  have hεs : ε ≤ s / 20 := hεδ.trans (min_le_right _ _)
  have hsδ : s ≤ δ₁ := min_le_left _ _
  have hsr : s ≤ r := min_le_right _ _
  obtain ⟨u, hu, htop⟩ := hdual ε N hε (hεδ.trans (min_le_left _ _))
  have hχl := isLocal_dualMatrix hu
  have hχd := coboundary_mul_dualMatrix hu htop
  have hPl := isLocal_cupMatrix N z
  have hPd := coboundary_transpose_mul_cupMatrix N hz.1
  obtain ⟨K, hK, eK⟩ := exists_roundTrip_mul_dualMatrix hu hε
  obtain ⟨L, hL, eL⟩ := exists_roundTrip_transpose_mul_cupMatrix N hε hz.1
  obtain ⟨L', hL', eL'⟩ := exists_cupMatrix_mul_roundTrip N hε hz.1
  refine ⟨dualMatrix N (d + 1) u, hχl.mono (by linarith), isSupported_dualMatrix hu, hχd,
    ⟨K, hK.mono (by linarith), eK⟩, ?_, fun hsign => ?_⟩
  · exact hmul ε N hε (by linarith) _ _ (hPl.mono (by linarith)) (hχl.mono (by linarith))
      isSupported_cupMatrix (isSupported_dualMatrix hu) hPd hχd ⟨L, hL.mono (by linarith), eL⟩
      (sum_cupMatrix_mul_dualMatrix hu hz.1)
  · refine hmul ε N hε (by linarith) _ _ ((isLocal_transpose hPl).mono (by linarith))
      (hχl.mono (by linarith)) (fun i j h => (add_comm _ _).trans (isSupported_cupMatrix j i h))
      (isSupported_dualMatrix hu) ?_ hχd ?_
      (sum_cupMatrix_transpose_mul_dualMatrix hu hz.1 hsign)
    · rw [← Matrix.transpose_mul, ← hPd, Matrix.transpose_mul, Matrix.transpose_transpose]
    · have h := IsHomotopicWithin.transpose ⟨L', hL'.mono (show 9 * ε ≤ δ₁ by linarith), eL'⟩
      rwa [Matrix.transpose_transpose, Matrix.transpose_mul] at h

/-- A local symmetric inverse, up to homotopy, of the symmetrised cup product on a cycle of
degree four. -/
structure IsControlledDuality (N : Nerve X ε) (z : singularChain X 4) (r : ℝ)
    (ψ : Matrix (Idx N 4) (Idx N 4) ℚ) : Prop where
  /-- The symmetrised product is local. -/
  isLocal_form : IsLocal (idxPos N 4) (idxPos N 4) r (symmetrise (cupMatrix N z))
  /-- The inverse is local. -/
  isLocal_inverse : IsLocal (idxPos N 4) (idxPos N 4) r ψ
  /-- The two are symmetric chain maps. -/
  pair : HermitianPair (coboundary N 4) (symmetrise (cupMatrix N z)) ψ
  /-- The inverse is one up to homotopy. -/
  homotopy : IsHomotopicWithin (idxPos N 4) r (coboundary N 4)ᵀ (coboundary N 4)
    (symmetrise (cupMatrix N z) * ψ * symmetrise (cupMatrix N z)) (symmetrise (cupMatrix N z))
  /-- Symmetrising changes the product by a homotopy. -/
  form : IsHomotopicWithin (idxPos N 4) r (coboundary N 4)ᵀ (coboundary N 4)
    (symmetrise (cupMatrix N z)) (cupMatrix N z)

/-- **Controlled duality in dimension four.** -/
theorem exists_controlledDuality
    (hX : ∀ x : X, ∃ Φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 4)), x ∈ Φ.source)
    {z : singularChain X 4} (hz : IsLocallyGenerating z) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ (ε : ℝ) (N : Nerve X ε), 0 < ε → ε ≤ δ →
      ∃ ψ, IsControlledDuality N z r ψ := by
  obtain ⟨δ, hδ, hχ⟩ := exists_dualityMatrix (d := 3) hX hz (show 0 < r / 20 by linarith)
  refine ⟨min δ (r / 400), lt_min hδ (by linarith), fun ε N hε hεδ => ?_⟩
  have hεr : ε ≤ r / 400 := hεδ.trans (min_le_right _ _)
  obtain ⟨χ, hχl, hχdeg, hχd, htχ, h₁, h₂⟩ := hχ ε N hε (hεδ.trans (min_le_left _ _))
  obtain ⟨L, hL, eL⟩ := exists_roundTrip_transpose_mul_cupMatrix N hε hz.1
  have hPl : IsLocal (idxPos N 4) (idxPos N 4) (r / 20) (cupMatrix N z) :=
    (isLocal_cupMatrix N z).mono (by linarith)
  obtain ⟨hpair, hhom, hform⟩ := exists_symmetrised (S := fun i => ¬IsTop i) (T := IsTop)
    (fun _ h => h) (show 0 ≤ r / 20 by linarith) (coboundary_mul_coboundary N 4)
    (coboundary_transpose_mul_cupMatrix N hz.1) hχd hPl hχl
    (isSupportedIn_of_degree isSupported_cupMatrix) (isSupportedIn_of_degree hχdeg)
    ⟨L, hL.mono (by linarith), eL⟩ htχ h₁ (h₂ cupSign_two_four.2)
  -- the inverse is replaced by `ψ φ ψ`, which makes the relation symmetric
  set φ := symmetrise (cupMatrix N z) with hφ
  set ψ := symmetrise χ with hψ
  have hφd : (coboundary N 4)ᵀ * φ = φ * coboundary N 4 := hpair.chain_φ
  have hψd : coboundary N 4 * ψ = ψ * (coboundary N 4)ᵀ := hpair.chain_ψ
  have hφl := isLocal_symmetrise hPl
  have hψl := isLocal_symmetrise hχl
  have hc : φ * ψ * (coboundary N 4)ᵀ = (coboundary N 4)ᵀ * (φ * ψ) := by
    rw [mul_assoc, ← hψd, ← mul_assoc, ← hφd, mul_assoc]
  have h4 : IsHomotopicWithin (idxPos N 4) (4 * (r / 20) + 10 * (r / 20)) (coboundary N 4)ᵀ
      (coboundary N 4) (φ * (ψ * φ * ψ) * φ) φ := by
    have h := (hhom.mul_left (hφl.mul hψl) hc).mono
      (show r / 20 + r / 20 + 10 * (r / 20) ≤ 4 * (r / 20) + 10 * (r / 20) by linarith)
    simp only [mul_assoc] at h hhom ⊢
    exact h.trans (hhom.mono (by linarith))
  refine ⟨ψ * φ * ψ, hφl.mono (by linarith), ((hψl.mul hφl).mul hψl).mono (by linarith),
    ⟨hpair.mul_dd, hpair.star_φ, ?_, hpair.chain_φ, ?_⟩, h4.mono (by linarith),
    hform.mono (by linarith)⟩
  · rw [star_mul, star_mul, hpair.star_ψ, hpair.star_φ, mul_assoc]
  · show coboundary N 4 * (ψ * φ * ψ) = ψ * φ * ψ * star (coboundary N 4)
    rw [← mul_assoc, ← mul_assoc, hψd, mul_assoc ψ, hφd, mul_assoc (ψ * φ) ψ, ← hpair.chain_ψ]
    simp only [mul_assoc]

end FarTopology.Rho.Duality

end

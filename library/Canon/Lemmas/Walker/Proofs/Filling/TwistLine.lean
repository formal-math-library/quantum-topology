/-
The invariants of a line of regluings by the powers of a twist.
-/
import Canon.Lemmas.FiniteTypeFoundations.Regluing.AlexanderModule
import Canon.Lemmas.FiniteTypeFoundations.Regluing.DehnTwistBand
import Canon.Lemmas.Walker.Assembly.Induction
import Canon.Lemmas.Walker.Assembly.Realised
import Canon.Lemmas.Walker.Assembly.WithSlopes
import Canon.Lemmas.Walker.CorrectionSum.Characters
import Canon.Lemmas.Walker.Proofs.Filling.Line
import Canon.Lemmas.Walker.Proofs.Filling.Reglue
import Canon.Lemmas.Walker.Proofs.Marking.Words

/-!
# The line of twists

Let the second handlebody of a Heegaard splitting have the slope `c` on the handle `j`, and let `b`
be a band of the surface such that `k` turns along it change this slope to `c + k ⟨c, x⟩ x`, where
`⟨c, x⟩ = ± 1`.  The manifolds glued by the powers of the twist have the slopes `c + k x` for all
`k`.  Neighbouring ones are surgeries on one knot, so the second difference of their invariants,
weighted with the orders of the first homology groups, is known.

A slope and its negative belong to the same handlebody, with one generator inverted.

## Main definition

* `ComparisonTheorems.Walker.signEquiv ε`: some generators of a free group inverted.

## Main results

* `ComparisonTheorems.Walker.exists_isRegluingData_bandTwist`: the manifolds glued by the powers of a
  twist.
* `ComparisonTheorems.Walker.exists_line_of_band`: their invariants.
-/

open Set Function Topology Manifold3 Casson
open Casson.IsCassonOrientation FiniteTypeFoundations.Regluing
open Casson.IsWalkerInvariant (bracket)
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- The automorphism of a free group that inverts the generators `i` with `ε i = -1`. -/
def signEquiv (ε : Fin g → ℤˣ) : FreeGroup (Fin g) ≃* FreeGroup (Fin g) :=
  have h : (FreeGroup.lift fun i => FreeGroup.of i ^ (ε i : ℤ)).comp
      (FreeGroup.lift fun i => FreeGroup.of i ^ (ε i : ℤ)) = MonoidHom.id (FreeGroup (Fin g)) :=
    FreeGroup.ext_hom _ _ fun i => by simp [← zpow_mul, ← Units.val_mul]
  (FreeGroup.lift fun i => FreeGroup.of i ^ (ε i : ℤ)).toMulEquiv _ h h

/-- Slopes and their negatives have the same words, up to the automorphism. -/
theorem signEquiv_slopeWord (ε : Fin g → ℤˣ) (s : Fin g → ℤ × ℤ) (k : Fin (2 * g)) :
    signEquiv ε (slopeWord (fun i => (ε i : ℤ) • s i) k) = slopeWord s k := by
  have h : ∀ i, signEquiv ε (FreeGroup.of i) = FreeGroup.of i ^ (ε i : ℤ) := fun i =>
    FreeGroup.lift_apply_of
  have h1 : ∀ (i) (n : ℤ), (ε i : ℤ) * (ε i * n) = n := fun i n => by
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairPlace g).surjective k
  simp only [slopeWord, Equiv.symm_apply_apply, map_zpow, h, ← zpow_mul]
  fin_cases b <;> simp [h1]

/-- The determinant is linear in the slope of one handle. -/
theorem slopeDet_update_add (u : Fin (2 * g) → FreeGroup (Fin g)) (s : Fin g → ℤ × ℤ) (j : Fin g)
    (k : ℤ) (a b : ℤ × ℤ) : slopeDet u (update s j (a + k • b)) =
      slopeDet u (update s j a) + k * slopeDet u (update s j b) := by
  have h := det_slopeMatrix_update (α := classMatrix (evenTerms u)) (β := classMatrix (oddTerms u))
    (s := s) j 1 k a b
  rwa [one_smul, one_mul] at h

/-- A closed manifold with words of positive determinant is a rational homology sphere. -/
theorem HasWords.isRationalHomologySphere {N : BordismB.ClosedOrientedManifold 3}
    {H₁ H₂ : Set N.carrier} {W : WordPair g} (h : HasWords N.orientation H₁ H₂ W.u W.v)
    (hs : IsHeegaardSplitting g H₁ H₂) (hdet : 0 < W.det) :
    IsRationalHomologySphere (𝓡 3) N.carrier := by
  rw [h.det_eq hs] at hdet
  exact ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
    hs.connectedSpace, Nat.finite_of_card_ne_zero (by exact_mod_cast hdet.ne')⟩

variable {M : BordismB.ClosedOrientedManifold 3} {H₁ H₂ : Set M.carrier}
  {b : Circle × Icc (0 : ℝ) 1 → ↥(H₁ ∩ H₂)} (hs : IsHeegaardSplitting g H₁ H₂) (hb : IsEmbedding b)

include hb in
/-- Twists along a band compose by adding the turns. -/
theorem bandTwist_comp (m n : ℤ) : bandTwist b m ∘ bandTwist b n = bandTwist b (m + n) :=
  funext fun x => bandTwist_bandTwist hb.injective m n x

include hs hb in
/-- A manifold is glued by no turn along a band. -/
theorem isRegluingData_bandTwist_zero :
    IsRegluingData M.orientation H₁ H₂ (bandTwist b 0) M.orientation id id := by
  rw [show bandTwist b 0 = id from funext fun x => bandTwist_zero hb.injective x]
  exact isRegluingData_id (isTwoSidedSplitting hs)

/-- **The manifolds glued by the powers of a twist** exist. -/
theorem exists_isRegluingData_bandTwist
    (D : TwistModel M.orientation H₁ H₂ (bandTwistHomeomorph hs hb 1)) (n : ℤ) :
    ∃ (N : BordismB.ClosedOrientedManifold 3) (j₁ j₂ : M.carrier → N.carrier),
      IsRegluingData M.orientation H₁ H₂ (bandTwist b n) N.orientation j₁ j₂ := by
  induction n using Int.induction_on with
  | zero => exact ⟨M, id, id, isRegluingData_bandTwist_zero hs hb⟩
  | succ n ih =>
    obtain ⟨N, j₁, j₂, h⟩ := ih
    obtain ⟨A, i₁, i₂, hA, -⟩ :=
      exists_isRegluingData_comp (f := bandTwistHomeomorph hs hb n) hs D h
    exact ⟨A, i₁, i₂, bandTwist_comp hb _ _ ▸ hA⟩
  | pred n ih =>
    obtain ⟨N, j₁, j₂, h⟩ := ih
    obtain ⟨A, i₁, i₂, hA, -⟩ := exists_isRegluingData_comp (f := bandTwistHomeomorph hs hb (-n))
      (τ := (bandTwistHomeomorph hs hb 1).symm) hs
      (D.symm (isTwoSidedSplitting hs) (bandTwistHomeomorph hs hb 1).apply_symm_apply) h
    exact ⟨A, i₁, i₂, bandTwist_comp hb _ _ ▸ hA⟩

variable {U : WordPair g} {s : Fin g → ℤ × ℤ} {j : Fin g} {c x : ℤ × ℤ} {η : ℤˣ}
  (hT : ∀ k : ℤ, HasTwistedWords M.orientation H₁ H₂ (bandTwist b k) U.u
    (slopeWord (update s j (c + (k * η) • x))))
  {k : ℤ} {N : BordismB.ClosedOrientedManifold 3} {j₁ j₂ : M.carrier → N.carrier}
  (r : IsRegluingData M.orientation H₁ H₂ (bandTwist b (η * k)) N.orientation j₁ j₂)

include hs hb hT r

/-- The words of the manifolds on the line. -/
theorem hasWords_of_band {σ : ℤˣ} {t : ℤ × ℤ} (hσ : (σ : ℤ) • t = c + k • x)
    (ht : ∀ i, IsCoprime (update s j t i).1 (update s j t i).2)
    (hdet : 0 < (U.withSlopes (update s j t) ht).det) :
    IsHeegaardSplitting g (j₁ '' H₁) (j₂ '' H₂) ∧ HasWords N.orientation (j₁ '' H₁) (j₂ '' H₂)
      (U.withSlopes (update s j t) ht).u (U.withSlopes (update s j t) ht).v := by
  refine ⟨isHeegaardSplitting_image r hs (bandTwistHomeomorph hs hb _).isHomeomorph,
    HasTwistedWords.hasWords (W := U.withSlopes (update s j t) ht) (hT (η * k))
      (signEquiv (update 1 j σ)) (fun m => ?_) r hdet⟩
  have hη : (η : ℤ) * η = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [show (η : ℤ) * k * η = k by linear_combination k * hη, ← hσ]
  refine Eq.trans ?_ (signEquiv_slopeWord (update 1 j σ) (update s j t) m)
  congr 2
  funext i
  rcases eq_or_ne i j with rfl | hi
  · simp
  · simp [hi]

/-- The orders of the first homology groups on the line. -/
theorem natAbs_slopeDet_of_band (hη : bracket c x = η) (hc : ∀ i ≠ j, IsCoprime (s i).1 (s i).2)
    (h0 : slopeDet U.u (update s j (c + k • x)) ≠ 0) :
    ∃ _ : IsRationalHomologySphere (𝓡 3) N.carrier,
      (slopeDet U.u (update s j (c + k • x))).natAbs = firstHomologyOrder N.carrier := by
  obtain ⟨ε, hε⟩ := U.exists_det_withSlopes
  obtain ⟨σ, hσ⟩ : ∃ σ : ℤˣ, 0 < ε * (σ * slopeDet U.u (update s j (c + k • x))) := by
    rcases lt_or_gt_of_ne (mul_ne_zero ε.ne_zero h0) with h | h
    · exact ⟨-1, by push_cast; linarith⟩
    · exact ⟨1, by push_cast; linarith⟩
  have hσσ : (σ : ℤ) * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hηη : (η : ℤ) * η = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have ht : ∀ i, IsCoprime (update s j ((σ : ℤ) • (c + k • x)) i).1
      (update s j ((σ : ℤ) • (c + k • x)) i).2 := fun i => by
    rcases eq_or_ne i j with rfl | hi
    · rw [update_self]
      refine ⟨η * σ * x.2, -(η * σ * x.1), ?_⟩
      have h : c.1 * x.2 - c.2 * x.1 = η := hη
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      linear_combination η * (x.2 * c.1 - x.1 * c.2) * hσσ + η * h + hηη
    · simpa [hi] using hc i hi
  have hdet : (U.withSlopes _ ht).det = ε * (σ * slopeDet U.u (update s j (c + k • x))) := by
    have h := det_slopeMatrix_update (α := classMatrix (evenTerms U.u))
      (β := classMatrix (oddTerms U.u)) (s := s) j σ 0 (c + k • x) 0
    rw [zero_smul, add_zero, zero_mul, add_zero] at h
    rw [hε]
    exact congrArg _ h
  obtain ⟨hS, hW⟩ := hasWords_of_band hs hb hT r (by rw [smul_smul, hσσ, one_smul]) ht (hdet ▸ hσ)
  refine ⟨hW.isRationalHomologySphere hS (hdet ▸ hσ), ?_⟩
  have h := congrArg Int.natAbs (hdet.symm.trans (hW.det_eq hS))
  rwa [Int.natAbs_mul, Int.natAbs_mul, Int.units_natAbs, Int.units_natAbs, one_mul, one_mul,
    Int.natAbs_natCast] at h

omit r

/-- **The line of twists.**  The invariants `L k` of the manifolds with the slopes `c + k x` on the
handle `j`, for a band whose twist is a surgery with coefficient `1`. -/
theorem exists_line_of_band {lam : ∀ M : BordismB.ClosedOrientedManifold 3,
      IsRationalHomologySphere (𝓡 3) M.carrier → ℚ} (h : IsWalkerInvariant lam)
    (hM : IsRationalHomologySphere (𝓡 3) M.carrier)
    (D : TwistModel M.orientation H₁ H₂ (bandTwistHomeomorph hs hb 1)) (hD : D.q = 1)
    (hη : bracket c x = η) (hc : ∀ i ≠ j, IsCoprime (s i).1 (s i).2) :
    ∃ L : ℤ → ℚ, L 0 = lam M hM ∧
      (∀ (k : ℤ) (σ : ℤˣ) (t : ℤ × ℤ), (σ : ℤ) • t = c + k • x →
        ∀ ht : ∀ i, IsCoprime (update s j t i).1 (update s j t i).2,
          0 < (U.withSlopes (update s j t) ht).det →
            (U.withSlopes (update s j t) ht).IsRealised lam (L k)) ∧
      ∀ k p q : ℤ, p = slopeDet U.u (update s j (c + k • x)) → q = slopeDet U.u (update s j x) →
        p ≠ 0 → q ≠ 0 → p + q ≠ 0 → p - q ≠ 0 →
          (p + q) * L (k + 1) + (p - q) * L (k - 1) - 2 * p * L k =
            η * (p.sign * (|p + q| - |p - q|) / 4 - q / 3) := by
  -- the values
  have hN : ∀ n : ℤ, ∃ w : ℚ, (n = 0 → w = lam M hM) ∧
      ∃ (N : BordismB.ClosedOrientedManifold 3) (j₁ j₂ : M.carrier → N.carrier),
        IsRegluingData M.orientation H₁ H₂ (bandTwist b n) N.orientation j₁ j₂ ∧
          ∀ hN : IsRationalHomologySphere (𝓡 3) N.carrier, lam N hN = w := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact ⟨_, fun _ => rfl, M, id, id, isRegluingData_bandTwist_zero hs hb, fun _ => rfl⟩
    obtain ⟨N, j₁, j₂, r⟩ := exists_isRegluingData_bandTwist hs hb D n
    by_cases hN : IsRationalHomologySphere (𝓡 3) N.carrier
    · exact ⟨lam N hN, fun h => absurd h hn, N, j₁, j₂, r, fun _ => rfl⟩
    · exact ⟨0, fun h => absurd h hn, N, j₁, j₂, r, fun h => absurd h hN⟩
  choose w hw N j₁ j₂ r hN using hN
  refine ⟨fun k => w (η * k), hw _ (mul_zero _), fun k σ t hσ ht hdet => ?_,
    fun k p q hp hq p0 q0 h1 h2 => ?_⟩
  · obtain ⟨hS, hW⟩ := hasWords_of_band hs hb hT (r _) hσ ht hdet
    exact ⟨_, hW.isRationalHomologySphere hS hdet, _, _, hS, hW, hN _ _⟩
  have hηη : (η : ℤ) * η = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have e₁ : (η : ℤ) * k + 1 = η * (k + η) := by linear_combination -hηη
  have e₂ : (η : ℤ) * k + -1 = η * (k - η) := by linear_combination hηη
  have s₁ : slopeDet U.u (update s j (c + (k + η : ℤ) • x)) = p + η * q := by
    rw [hp, hq, slopeDet_update_add, slopeDet_update_add]
    ring
  have s₂ : slopeDet U.u (update s j (c + (k - η : ℤ) • x)) = p - η * q := by
    rw [hp, hq, slopeDet_update_add, slopeDet_update_add]
    ring
  have h0 : p + η * q ≠ 0 ∧ p - η * q ≠ 0 := by
    rcases Int.units_eq_one_or η with rfl | rfl
    · simpa using ⟨h1, h2⟩
    · simpa [← sub_eq_add_neg] using ⟨h2, h1⟩
  obtain ⟨gN, oN⟩ := natAbs_slopeDet_of_band hs hb hT (r (η * k)) hη hc (hp ▸ p0)
  obtain ⟨gA, oA⟩ := natAbs_slopeDet_of_band hs hb hT (r (η * (k + η))) hη hc (s₁ ▸ h0.1)
  obtain ⟨gB, oB⟩ := natAbs_slopeDet_of_band hs hb hT (r (η * (k - η))) hη hc (s₂ ▸ h0.2)
  have key := walker_regluing h hs D (f := bandTwistHomeomorph hs hb (η * k)) (r (η * k))
    (A := N (η * (k + η))) (B := N (η * (k - η)))
    (((bandTwist_comp hb (η * k) 1).trans (congrArg _ e₁)).symm ▸ r _)
    (((bandTwist_comp hb (η * k) (-1)).trans (congrArg _ e₂)).symm ▸ r _) gN gA gB
    (mul_ne_zero η.ne_zero q0) (hp ▸ oN) (s₁ ▸ oA) (s₂ ▸ oB)
  rw [hN, hN, hN, hD] at key
  push_cast at key ⊢
  rcases Int.units_eq_one_or η with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul] at key ⊢
    linear_combination key
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      ← sub_eq_add_neg, sub_neg_eq_add] at key ⊢
    linear_combination key

end ComparisonTheorems.Walker

end

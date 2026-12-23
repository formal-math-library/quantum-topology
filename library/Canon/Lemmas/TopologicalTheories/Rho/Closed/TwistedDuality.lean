/-
The signature of a twisted controlled duality does not depend on the twisting cocycle.
-/
import Canon.Lemmas.TopologicalTheories.Rho.Closed.DoubledSignature
import Canon.Lemmas.TopologicalTheories.Rho.CubeLocality
import Canon.Lemmas.TopologicalTheories.Rho.Duality.RatTwist
import Mathlib.Data.Rat.Star

/-!
# Twisted controlled dualities

A rational differential with a hermitian pairing that has a local hermitian pseudo-inverse up to
local homotopy twists to such data over a group algebra.  Their doubling has a chain form with a
local pseudo-inverse, whose dilation is an invertible local matrix.  Twisting keeps the signature
of the dilation, which is four times that of the chain form of the twisted pairing.

## Main results

* `FarTopology.Rho.exists_radius_l2Signature_chainForm`: every local cocycle gives the same
  signature as the trivial one.
-/

open Matrix TopologicalFour TopologicalFour.LTwo TopologicalFour.InfiniteRank

noncomputable section

namespace FarTopology.Rho

attribute [local instance] groupStarRing

variable {X : Type} [PseudoMetricSpace X] {Γ : Type} [Group Γ] {c : X → X → Γ} {ρ : ℝ}
  {I J K : Type} {p : J → X}

omit [PseudoMetricSpace X] in
/-- Twisting respects differences. -/
theorem twist_sub {q : I → X} (A B : Matrix I J ℂ) :
    twist c q p (A - B) = twist c q p A - twist c q p B :=
  Matrix.ext fun i j => by simp [twist]

omit [PseudoMetricSpace X] [Group Γ] in
/-- The twist of a block matrix is the matrix of the twisted blocks. -/
theorem twist_fromBlocks {q : I → X} (A : Matrix J J ℂ) (B : Matrix J I ℂ) (C : Matrix I J ℂ)
    (D : Matrix I I ℂ) : twist c (Sum.elim p q) (Sum.elim p q) (fromBlocks A B C D) =
      fromBlocks (twist c p p A) (twist c p q B) (twist c q p C) (twist c q q D) :=
  Matrix.ext fun i j => by rcases i with i | i <;> rcases j with j | j <;> rfl

/-- Twisting commutes with the adjoint on local matrices. -/
theorem twist_conjTranspose (hc : IsLocalCocycle ρ c) (hρ : 0 ≤ ρ) {A : Matrix J J ℂ} {r : ℝ}
    (hA : IsLocal p p r A) (hr : r ≤ ρ) : twist c p p Aᴴ = (twist c p p A)ᴴ := by
  refine Matrix.ext fun i j => ?_
  rw [conjTranspose_apply]
  simp only [twist, of_apply, star_single, conjTranspose_apply]
  rcases eq_or_ne (A j i) 0 with h | h
  · simp [h]
  · rw [localCocycle_swap hc hρ ((hA j i h).trans hr), starRingEnd_apply]

/-- The twist of the identity. -/
theorem ratTwist_one [DecidableEq J] (hc : IsLocalCocycle ρ c) (hρ : 0 ≤ ρ) :
    ratTwist c p (1 : Matrix J J ℚ) = 1 := by
  rw [ratTwist, Matrix.map_one _ (map_zero _) (map_one _), twist_one hc hρ]

/-- The twist of a transpose is the adjoint. -/
theorem ratTwist_conjTranspose (hc : IsLocalCocycle ρ c) (hρ : 0 ≤ ρ) {A : Matrix J J ℚ} {r : ℝ}
    (hA : IsLocal p p r A) (hr : r ≤ ρ) : ratTwist c p Aᴴ = (ratTwist c p A)ᴴ := by
  rw [ratTwist, ratTwist, ← twist_conjTranspose hc hρ (isLocal_map_algebraMap hA) hr]
  exact congrArg _ (Matrix.ext fun i j => by simp)

omit [PseudoMetricSpace X] [Group Γ] in
/-- The twist of a rational block matrix. -/
theorem ratTwist_fromBlocks {q : I → X} (A : Matrix J J ℚ) (B : Matrix J I ℚ) (C : Matrix I J ℚ)
    (D : Matrix I I ℚ) : ratTwist c (Sum.elim p q) (fromBlocks A B C D) =
      fromBlocks (twist c p p (A.map (algebraMap ℚ ℂ))) (twist c p q (B.map (algebraMap ℚ ℂ)))
        (twist c q p (C.map (algebraMap ℚ ℂ))) (twist c q q (D.map (algebraMap ℚ ℂ))) := by
  rw [ratTwist, fromBlocks_map, twist_fromBlocks]

variable [Fintype J] [DecidableEq J] {d φ ψ H : Matrix J J ℚ} {r : ℝ}

/-- The twist of a local hermitian pair is a hermitian pair. -/
theorem hermitianPair_ratTwist (hc : IsLocalCocycle ρ c) (h : HermitianPair d φ ψ) (hr : 0 ≤ r)
    (hρ : r + r ≤ ρ) (hd : IsLocal p p r d) (hφ : IsLocal p p r φ) (hψ : IsLocal p p r ψ) :
    HermitianPair (ratTwist c p d) (ratTwist c p φ) (ratTwist c p ψ) := by
  have hρ0 : 0 ≤ ρ := (add_nonneg hr hr).trans hρ
  have hr' : r ≤ ρ := (le_add_of_nonneg_left hr).trans hρ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← ratTwist_mul hc hd hd hr hr hρ, h.mul_dd, ratTwist_zero]
  · rw [star_eq_conjTranspose, ← ratTwist_conjTranspose hc hρ0 hφ hr']
    exact congrArg _ h.star_φ
  · rw [star_eq_conjTranspose, ← ratTwist_conjTranspose hc hρ0 hψ hr']
    exact congrArg _ h.star_ψ
  · rw [star_eq_conjTranspose, ← ratTwist_conjTranspose hc hρ0 hd hr',
      ← ratTwist_mul hc hd.conjTranspose hφ hr hr hρ, ← ratTwist_mul hc hφ hd hr hr hρ]
    exact congrArg _ h.chain_φ
  · rw [star_eq_conjTranspose, ← ratTwist_conjTranspose hc hρ0 hd hr',
      ← ratTwist_mul hc hd hψ hr hr hρ, ← ratTwist_mul hc hψ hd.conjTranspose hr hr hρ]
    exact congrArg _ h.chain_ψ

omit [DecidableEq J] in
/-- The twist of a local homotopy is a homotopy. -/
theorem ratTwist_homotopy (hc : IsLocalCocycle ρ c) {A B L R : Matrix J J ℚ}
    (h : A - B = L * H + H * R) (hr : 0 ≤ r) (hρ : r + r ≤ ρ) (hH : IsLocal p p r H)
    (hL : IsLocal p p r L) (hR : IsLocal p p r R) :
    ratTwist c p A - ratTwist c p B =
      ratTwist c p L * ratTwist c p H + ratTwist c p H * ratTwist c p R := by
  rw [← ratTwist_sub, h, ratTwist_add, ratTwist_mul hc hL hH hr hr hρ,
    ratTwist_mul hc hH hR hr hr hρ]

/-- The twist of a doubled pairing. -/
theorem ratTwist_doubledPairing (hc : IsLocalCocycle ρ c) (hρ0 : 0 ≤ ρ) {s : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hρ : r + s ≤ ρ) (hφ : IsLocal p p r φ) (hψ : IsLocal p p s ψ) :
    ratTwist c (Sum.elim p p) (doubledPairing φ ψ) =
      doubledPairing (ratTwist c p φ) (ratTwist c p ψ) := by
  rw [doubledPairing, doubledPairing, ratTwist_fromBlocks]
  refine (fromBlocks_inj).2 ⟨rfl, ?_, ?_, rfl⟩
  · rw [← ratTwist_mul hc hφ hψ hr hs hρ, ← ratTwist_one hc hρ0, ← ratTwist_sub]
    rfl
  · rw [← ratTwist_mul hc hψ hφ hs hr (by linarith), ← ratTwist_one hc hρ0, ← ratTwist_sub]
    rfl

omit [Fintype J] [DecidableEq J] in
/-- The twist of a chain form. -/
theorem ratTwist_chainForm (hc : IsLocalCocycle ρ c) (hρ0 : 0 ≤ ρ) (hr : r ≤ ρ)
    (hd : IsLocal p p r d) :
    ratTwist c (Sum.elim p p) (chainForm φ d) = chainForm (ratTwist c p φ) (ratTwist c p d) := by
  rw [chainForm, chainForm, ratTwist_fromBlocks]
  exact (fromBlocks_inj).2 ⟨rfl, ratTwist_conjTranspose hc hρ0 hd hr, rfl, ratTwist_zero⟩

omit [Fintype J] [DecidableEq J] in
/-- The twist of a doubled differential. -/
theorem ratTwist_doubledDifferential (hc : IsLocalCocycle ρ c) (hρ0 : 0 ≤ ρ) (hr : r ≤ ρ)
    (hd : IsLocal p p r d) : ratTwist c (Sum.elim p p) (doubledDifferential d) =
      doubledDifferential (ratTwist c p d) := by
  rw [doubledDifferential, doubledDifferential, ratTwist_fromBlocks]
  exact (fromBlocks_inj).2
    ⟨rfl, ratTwist_zero, ratTwist_zero, ratTwist_conjTranspose hc hρ0 hd hr⟩

/-- The twisted dilation of a rational hermitian local pseudo-inverse pair has twice the
signature of the twisted matrix. -/
theorem l2Signature_twist_dilation [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (hΓ : HasFolnerSets Γ)
    (hc : IsLocalCocycle ρ c) (hρ0 : 0 ≤ ρ) {A B : Matrix J J ℚ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    (h1 : A * B * A = A) (h2 : B * A * B = B) (hr : 0 ≤ r) {s : ℝ} (hs : 0 ≤ s)
    (hρ : 2 * r + 2 * s ≤ ρ) (hAl : IsLocal p p r A) (hBl : IsLocal p p s B) :
    l2Signature (twist c (Sum.elim p p) (Sum.elim p p)
      (fromBlocks (A.map (algebraMap ℚ ℂ))
        (1 - A.map (algebraMap ℚ ℂ) * B.map (algebraMap ℚ ℂ))
        (1 - B.map (algebraMap ℚ ℂ) * A.map (algebraMap ℚ ℂ)) (B.map (algebraMap ℚ ℂ)))) =
      2 * l2Signature (ratTwist c p A) := by
  have hAB := ratTwist_mul hc hAl hBl hr hs (by linarith)
  have hBA := ratTwist_mul hc hBl hAl hs hr (by linarith)
  have e1 : ratTwist c p A * ratTwist c p B * ratTwist c p A = ratTwist c p A := by
    rw [← hAB, ← ratTwist_mul hc (hAl.mul hBl) hAl (by linarith) hr (by linarith), h1]
  have e2 : ratTwist c p B * ratTwist c p A * ratTwist c p B = ratTwist c p B := by
    rw [← hBA, ← ratTwist_mul hc (hBl.mul hAl) hBl (by linarith) hs (by linarith), h2]
  have hAh : (ratTwist c p A).IsHermitian := by
    rw [IsHermitian, ← ratTwist_conjTranspose hc hρ0 hAl (by linarith), hA]
  have hBh : (ratTwist c p B).IsHermitian := by
    rw [IsHermitian, ← ratTwist_conjTranspose hc hρ0 hBl (by linarith), hB]
  rw [← l2Signature_dilation hΓ hAh hBh e1 e2, twist_fromBlocks, twist_sub, twist_sub,
    twist_one hc hρ0, ← hAB, ← hBA, ← Matrix.map_mul, ← Matrix.map_mul]
  rfl

/-- The twisted chain form of the doubling of a pair with both homotopies has twice the signature
of the twisted chain form of the pair. -/
theorem l2Signature_ratTwist_doubled [NoZeroDivisors (MonoidAlgebra ℂ Γ)] (hΓ : HasFolnerSets Γ)
    (hc : IsLocalCocycle ρ c) {G : Matrix J J ℚ} (h : HermitianPair d φ ψ)
    (hH : φ * ψ * φ - φ = dᴴ * H + H * d) (hG : ψ * φ * ψ - ψ = d * G + G * dᴴ) (hr : 0 ≤ r)
    (hρ : 3 * r ≤ ρ) (hdl : IsLocal p p r d) (hφl : IsLocal p p r φ) (hψl : IsLocal p p r ψ)
    (hHl : IsLocal p p r H) (hGl : IsLocal p p r G) :
    l2Signature (ratTwist c (Sum.elim (Sum.elim p p) (Sum.elim p p))
        (chainForm (doubledPairing φ ψ) (doubledDifferential d))) =
      2 * l2Signature (chainForm (ratTwist c p φ) (ratTwist c p d)) := by
  have hρ0 : 0 ≤ ρ := le_trans (by linarith) hρ
  have hDl : IsLocal (Sum.elim p p) (Sum.elim p p) r (doubledDifferential d) :=
    isLocal_fromBlocks hdl (isLocal_zero _) (isLocal_zero _) hdl.conjTranspose
  rw [ratTwist_chainForm hc hρ0 (r := r) (by linarith) hDl,
    ratTwist_doubledDifferential hc hρ0 (by linarith) hdl,
    ratTwist_doubledPairing hc hρ0 hr hr (by linarith) hφl hψl]
  have hp := hermitianPair_ratTwist hc h hr (by linarith) hdl hφl hψl
  have e1 := ratTwist_homotopy hc hH hr (by linarith) hHl hdl.conjTranspose hdl
  have e2 := ratTwist_homotopy hc hG hr (by linarith) hGl hdl hdl.conjTranspose
  rw [ratTwist_conjTranspose hc hρ0 hdl (by linarith),
    ratTwist_mul hc (hφl.mul hψl) hφl (by linarith) hr (by linarith),
    ratTwist_mul hc hφl hψl hr hr (by linarith)] at e1
  rw [ratTwist_conjTranspose hc hρ0 hdl (by linarith),
    ratTwist_mul hc (hψl.mul hφl) hψl (by linarith) hr (by linarith),
    ratTwist_mul hc hψl hφl hr hr (by linarith)] at e2
  have htwo := hasPairingSignature_kerPairing_doubled hΓ hp e1 e2
    (hasPairingSignature_kerPairing_chainForm hΓ hp.star_φ)
  have hΦh : (doubledPairing (ratTwist c p φ) (ratTwist c p ψ)).IsHermitian :=
    (hermitianPair_doubled hp).star_φ
  refine HasPairingSignature.unique
    (B := kerPairing (doubledPairing (ratTwist c p φ) (ratTwist c p ψ))
      (doubledDifferential (ratTwist c p d))) hΓ ?_ ?_ htwo
  · exact fun x y => (hermitianPairing_formPairing hΦh).symm x.1 y.1
  · exact hasPairingSignature_kerPairing_chainForm hΓ hΦh

/-- The improved pseudo-inverse has a chain form of the doubling with a local pseudo-inverse. -/
theorem exists_doubled_pseudoInverse (h : HermitianPair d φ ψ)
    (hhom : φ * ψ * φ - φ = dᴴ * H + H * d) (hr : 0 ≤ r) (hd : IsLocal p p r d)
    (hφ : IsLocal p p r φ) (hψ : IsLocal p p r ψ) (hH : IsLocal p p r H) :
    ∃ (ψ' H' G : Matrix J J ℚ) (B : Matrix ((J ⊕ J) ⊕ (J ⊕ J)) ((J ⊕ J) ⊕ (J ⊕ J)) ℚ),
      HermitianPair d φ ψ' ∧ φ * ψ' * φ - φ = dᴴ * H' + H' * d ∧
      ψ' * φ * ψ' - ψ' = d * G + G * dᴴ ∧
      IsLocal p p (5 * r) ψ' ∧ IsLocal p p (5 * r) H' ∧ IsLocal p p (5 * r) G ∧
      (chainForm (doubledPairing φ ψ') (doubledDifferential d))ᴴ =
        chainForm (doubledPairing φ ψ') (doubledDifferential d) ∧
      Bᴴ = B ∧
      chainForm (doubledPairing φ ψ') (doubledDifferential d) * B *
          chainForm (doubledPairing φ ψ') (doubledDifferential d) =
        chainForm (doubledPairing φ ψ') (doubledDifferential d) ∧
      B * chainForm (doubledPairing φ ψ') (doubledDifferential d) * B = B ∧
      IsLocal (Sum.elim (Sum.elim p p) (Sum.elim p p)) (Sum.elim (Sum.elim p p) (Sum.elim p p))
        (6 * r) (chainForm (doubledPairing φ ψ') (doubledDifferential d)) ∧
      IsLocal (Sum.elim (Sum.elim p p) (Sum.elim p p)) (Sum.elim (Sum.elim p p) (Sum.elim p p))
        (42 * r) B := by
  obtain ⟨hp, hH', hG⟩ := h.improve hhom
  set ψ' := ψ * φ * ψ
  set H' := H * ψ * φ + H
  set G := ψ * H' * ψ
  have hψ' : IsLocal p p (3 * r) ψ' := ((hψ.mul hφ).mul hψ).mono (by linarith)
  have hH'l : IsLocal p p (3 * r) H' :=
    (((hH.mul hψ).mul hφ).mono (by linarith)).add (hH.mono (by linarith))
  have hGl : IsLocal p p (5 * r) G := ((hψ.mul hH'l).mul hψ).mono (by linarith)
  have hone := (isLocal_one (R := ℚ) p).mono (show (0 : ℝ) ≤ 6 * r by linarith)
  have hK := hone.sub ((hφ.mul hψ').mono (show r + 3 * r ≤ 6 * r by linarith))
  have hK' := hone.sub ((hψ'.mul hφ).mono (show 3 * r + r ≤ 6 * r by linarith))
  obtain ⟨B, hBs, hABA, hBAB, hBl, hAl⟩ := exists_controlledForm
    (hermitianEquiv_doubled hp hH' hG) (show (0 : ℝ) ≤ 6 * r by linarith) (p := Sum.elim p p)
    (isLocal_fromBlocks (hd.mono (by linarith)) (isLocal_zero _) (isLocal_zero _)
      (hd.conjTranspose.mono (by linarith)))
    (isLocal_fromBlocks (hφ.mono (by linarith)) hK hK' (hψ'.mono (by linarith)))
    (isLocal_fromBlocks (hψ'.mono (by linarith)) hK' hK (hφ.mono (by linarith)))
    (isLocal_fromBlocks ((hGl.mul hφ).mono (by linarith) |>.neg)
      ((hGl.add hGl).mono (by linarith)) ((hH'l.add hH'l).mono (by linarith))
      ((hφ.mul hGl).mono (by linarith) |>.neg))
  have hΦs : (doubledPairing φ ψ')ᴴ = doubledPairing φ ψ' := (hermitianPair_doubled hp).star_φ
  exact ⟨ψ', H', G, B, hp, hH', hG, hψ'.mono (by linarith), hH'l.mono (by linarith), hGl,
    by simp only [chainForm, fromBlocks_conjTranspose, hΦs, conjTranspose_conjTranspose,
      conjTranspose_zero],
    hBs, hABA, hBAB, hAl, hBl.mono (by linarith)⟩

/-- **Independence of the cocycle.**  Over a compact space and for a radius `ρ` there is a radius
`r₀` such that the twisted chain form of a controlled duality, local for `r₀`, has for every local
cocycle the signature it has for the trivial one. -/
theorem exists_radius_l2Signature_chainForm (X : Type) [PseudoMetricSpace X] [CompactSpace X]
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r₀ > 0, ∀ (J : Type) [Fintype J] [DecidableEq J] (p : J → X) (d φ ψ H : Matrix J J ℚ),
      IsLocal p p r₀ d → IsLocal p p r₀ φ → IsLocal p p r₀ ψ → IsLocal p p r₀ H →
      HermitianPair d φ ψ → φ * ψ * φ - φ = dᴴ * H + H * d →
      ∀ (Γ : Type) [Group Γ] [NoZeroDivisors (MonoidAlgebra ℂ Γ)], HasFolnerSets Γ →
      ∀ c : X → X → Γ, IsLocalCocycle ρ c →
        l2Signature (chainForm (ratTwist c p φ) (ratTwist c p d)) =
          l2Signature (chainForm (ratTwist (fun _ _ => (1 : Γ)) p φ)
            (ratTwist (fun _ _ => (1 : Γ)) p d)) := by
  obtain ⟨r₁, hr₁, hloc⟩ := exists_radius_l2Signature_twist X hρ
  set r := min r₁ ρ / 100 with hrdef
  have hr : 0 < r := div_pos (lt_min hr₁ hρ) (by norm_num)
  have hr1 : 100 * r ≤ r₁ := by rw [hrdef]; linarith [min_le_left r₁ ρ]
  have hrρ : 100 * r ≤ ρ := by rw [hrdef]; linarith [min_le_right r₁ ρ]
  refine ⟨r, hr, fun J _ _ p d φ ψ H hd hφ hψ hH h hhom Γ _ _ hΓ c hc => ?_⟩
  obtain ⟨ψ', H', G, B, hp, hH', hG, hψ', hH'l, hGl, hAs, hBs, hABA, hBAB, hAl, hBl⟩ :=
    exists_doubled_pseudoInverse h hhom hr.le hd hφ hψ hH
  set A := chainForm (doubledPairing φ ψ') (doubledDifferential d) with hA
  set q := Sum.elim (Sum.elim p p) (Sum.elim p p)
  set M := fromBlocks (A.map (algebraMap ℚ ℂ))
    (1 - A.map (algebraMap ℚ ℂ) * B.map (algebraMap ℚ ℂ))
    (1 - B.map (algebraMap ℚ ℂ) * A.map (algebraMap ℚ ℂ)) (B.map (algebraMap ℚ ℂ)) with hMdef
  have hmap : ∀ C : Matrix ((J ⊕ J) ⊕ (J ⊕ J)) ((J ⊕ J) ⊕ (J ⊕ J)) ℚ, Cᴴ = C →
      star (C.map (algebraMap ℚ ℂ)) = C.map (algebraMap ℚ ℂ) := fun C hC => by
    rw [star_eq_conjTranspose]
    conv_rhs => rw [← hC]
    exact Matrix.ext fun i j => by simp
  have hM := exists_isLocalPair_dilation (p := q) (r := 42 * r) (hmap A hAs) (hmap B hBs)
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, hABA])
    (by rw [← Matrix.map_mul, ← Matrix.map_mul, hBAB]) (by linarith)
    ((isLocal_map_algebraMap hAl).mono (by linarith)) (isLocal_map_algebraMap hBl)
  have key : ∀ c' : X → X → Γ, IsLocalCocycle ρ c' →
      l2Signature (twist c' (Sum.elim q q) (Sum.elim q q) M) =
        4 * l2Signature (chainForm (ratTwist c' p φ) (ratTwist c' p d)) := fun c' hc' => by
    rw [hMdef, l2Signature_twist_dilation hΓ hc' hρ.le hAs hBs hABA hBAB
        (show 0 ≤ 6 * r by linarith) (show 0 ≤ 42 * r by linarith) (by linarith) hAl hBl, hA,
      l2Signature_ratTwist_doubled hΓ hc' hp hH' hG (show 0 ≤ 5 * r by linarith) (by linarith)
        (hd.mono (by linarith)) (hφ.mono (by linarith)) hψ' hH'l hGl]
    ring
  have h1c : IsLocalCocycle ρ fun _ _ : X => (1 : Γ) := fun _ _ _ _ _ _ => one_mul _
  have hsame : M.map (MonoidAlgebra.singleOneRingHom (R := ℂ) (M := Γ)) =
      twist (fun _ _ : X => (1 : Γ)) (Sum.elim q q) (Sum.elim q q) M :=
    Matrix.ext fun i j => by simp [twist]
  have hres := hloc _ (Sum.elim q q) M _ _ hM (by linarith) (by linarith) Γ c hc
  rw [hsame, key c hc, key _ h1c] at hres
  linarith

end FarTopology.Rho

end

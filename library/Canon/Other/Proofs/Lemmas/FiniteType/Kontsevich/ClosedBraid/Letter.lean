import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.LeftCrossing
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.LetterClusters
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.LetterPair
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Section

/-!
# The transport of a letter between cup solutions

Let a family act on the strands of nested cups. At a nested real configuration take the solution
of the chain of collapses of the cups. The exchange of the right points of two neighbouring
positions carries it to the solution of the renamed family times the value of the letter: the two
associators move the pair to the front of the chain, where the half turn is an exponential, and
two associators move it back.

## Main results

* `Canon.Kontsevich.ClosedBraid.exists_levelMove`: the pair of a level moved to the front.
* `Canon.Kontsevich.ClosedBraid.letter_apply`: the transport of a letter.
-/

noncomputable section

open Set Function

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree
open IsInfinitesimalBraidFamily (merge merge_mem merge_isInfinitesimalBraidFamily)

/-- The chain of nested cups begins with that of its inner cups. -/
theorem exists_cupTreeChain_eq_append (i m : ℕ) :
    ∃ l, cupTreeChain (i + (m + 1)) = (cupTreeChain (m + 1)).map (· + i) ++ l := by
  induction i with
  | zero => exact ⟨[], by simp⟩
  | succ i ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨l.map (· + 1) ++ [1, 0], ?_⟩
    rw [show i + 1 + (m + 1) = i + m + 2 by omega, cupTreeChain,
      show i + m + 1 = i + (m + 1) by omega, hl]
    simp [List.map_append, List.map_map, comp_def, add_assoc]

variable {n N k : ℕ}

/-- Renaming twice by the reversal of the right points does nothing. -/
theorem rightPerm_revPerm_revPerm (a : Fin (n + n)) :
    rightPerm (Fin.revPerm : Equiv.Perm (Fin n)) (rightPerm Fin.revPerm a) = a := by
  induction a using Fin.addCases with
  | left q =>
    rw [show Fin.castAdd n q = leftStrand q from rfl, rightPerm_leftStrand, rightPerm_leftStrand]
  | right q =>
    rw [show Fin.natAdd n q = rightStrand q from rfl, rightPerm_rightStrand, rightPerm_rightStrand]
    simp

/-- Renaming by an exchange of two positions exchanges their right strands. -/
theorem rightPerm_swap (p q : Fin n) :
    rightPerm (Equiv.swap p q) = Equiv.swap (rightStrand p) (rightStrand q) := by
  ext a
  induction a using Fin.addCases with
  | left c =>
    rw [show Fin.castAdd n c = leftStrand c from rfl, rightPerm_leftStrand,
      Equiv.swap_apply_of_ne_of_ne] <;>
    · simp only [ne_eq, leftStrand, rightStrand, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
      have := c.isLt
      omega
  | right c =>
    rw [show Fin.natAdd n c = rightStrand c from rfl, rightPerm_rightStrand]
    exact congrArg Fin.val ((show Injective (rightStrand (n := n)) from fun _ _ h =>
      Fin.natAdd_injective _ _ h).swap_apply p q c).symm

/-- Reversing the clusters after exchanging the two right points of a level. -/
theorem swap_levelMap_swap {i : ℕ} {a b : Fin (n + n)} (ha : (a : ℕ) + i + 2 = n + n)
    (hb : (b : ℕ) + i + 1 = n + n) (hn : i + 2 ≤ n) (l mid r' r : Fin 4) (c : Fin (n + n)) :
    Equiv.swap 0 2 (levelMap n i l mid r' r (Equiv.swap a b c : ℕ)) =
      levelMap n i (Equiv.swap 0 2 l) (Equiv.swap 0 2 mid) (Equiv.swap 0 2 r) (Equiv.swap 0 2 r')
        c := by
  rcases eq_or_ne c a with rfl | hca
  · rw [Equiv.swap_apply_left, levelMap_right_outer hb (by omega), levelMap_right_inner ha]
  rcases eq_or_ne c b with rfl | hcb
  · rw [Equiv.swap_apply_right, levelMap_right_inner ha, levelMap_right_outer hb (by omega)]
  rw [Equiv.swap_apply_of_ne_of_ne hca hcb]
  have h₁ : (c : ℕ) ≠ a := fun h => hca (Fin.ext h)
  have h₂ : (c : ℕ) ≠ b := fun h => hcb (Fin.ext h)
  by_cases hl : (c : ℕ) = i + 1
  · rw [levelMap_left hl, levelMap_left hl]
  by_cases hm : i + 2 ≤ (c : ℕ) ∧ (c : ℕ) + i + 2 < n + n
  · rw [levelMap_mid hm.1 hm.2, levelMap_mid hm.1 hm.2]
  rw [levelMap_bare (by omega) hn, levelMap_bare (by omega) hn]
  decide

/-- The clusters after the cups inside are collapsed. -/
theorem tripleAt_collapsed {i m : ℕ} {p : ℕ} :
    tripleAt (i + 2) (if p < i + 2 then p else if p < i + 2 + (m + 1 + (m + 1)) then i + 2
      else p + 1 - (m + 1 + (m + 1))) = levelMap (i + 2 + (m + 1)) i 3 0 1 2 p := by
  unfold levelMap tripleAt
  split_ifs <;> first | rfl | omega

/-- The clusters after the inner right point has joined them. -/
theorem tripleAt_collapsed_succ {i m : ℕ} {p q : ℕ}
    (hq : q = if p < i + 2 then p else if p < i + 2 + (m + 1 + (m + 1)) then i + 2
      else p + 1 - (m + 1 + (m + 1))) :
    tripleAt (i + 1) (if q ≤ i + 2 then q else q - 1) =
      levelMap (i + 2 + (m + 1)) i 0 1 1 2 p := by
  unfold levelMap tripleAt
  by_cases h : p < i + 2
  · rw [if_pos h] at hq
    split_ifs <;> first | rfl | omega
  rw [if_neg h] at hq
  by_cases h' : p < i + 2 + (m + 1 + (m + 1))
  · rw [if_pos h'] at hq
    split_ifs <;> first | rfl | omega
  rw [if_neg h'] at hq
  split_ifs <;> first | rfl | omega

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The associator of three clusters of a renamed family. -/
theorem clusterPhi_comp_perm (f : Fin N → Fin 4) (ρ : Equiv.Perm (Fin N))
    (S : Fin N → Fin N → 𝔸) :
    clusterPhi f (fun a b => S (ρ a) (ρ b)) = clusterPhi (fun a => f (ρ.symm a)) S :=
  (clusterPhi_comp_embedding ρ.toEmbedding (fun a => by simp)
    (fun x hx => absurd (ρ.apply_symm_apply x) (hx _)) S).symm

variable [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸}

/-- Reading three clusters backwards inverts their associator. -/
theorem clusterPhi_mul_reverse (hN : IsNilpotentSpace I k) {S : Fin N → Fin N → 𝔸}
    (hS : IsInfinitesimalBraidFamily S) (hI : ∀ a b, S a b ∈ I) (f : Fin N → Fin 4) :
    clusterPhi f S * clusterPhi (fun a => Equiv.swap 0 2 (f a)) S = 1 := by
  have e : ∀ u v, u ≠ v → merge (fun a => Equiv.swap 0 2 (f a)) S u v =
      merge f S (Equiv.swap 0 2 u) (Equiv.swap 0 2 v) := fun u v huv => by
    rw [IsInfinitesimalBraidFamily.merge_of_ne _ _ huv,
      IsInfinitesimalBraidFamily.merge_of_ne _ _ ((Equiv.swap 0 2).injective.ne huv)]
    have : ∀ w, Finset.univ.filter (fun a => Equiv.swap 0 2 (f a) = w) =
        Finset.univ.filter (fun a => f a = Equiv.swap 0 2 w) := fun w => by
      ext a; simp [Equiv.swap_apply_eq_iff]
    rw [this, this]
  have hm := merge_isInfinitesimalBraidFamily hS f
  rw [clusterPhi, clusterPhi, e 0 1 (by decide), e 1 2 (by decide)]
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (0 : Fin 4) 2 1 = 1 by decide]
  rw [hm.symm 2 1, hm.symm 1 0]
  exact phi_swap_mul_phi hN (merge_mem hI f _ _) (merge_mem hI f _ _)

/-- The chain of the cups with the pair of the positions `i`, `i + 1` moved to the front. -/
theorem exists_levelMove (hN : IsNilpotentSpace I k) {i m : ℕ} (hn : n = i + 2 + m) :
    ∃ l, ∀ (T : Fin (n + n) → Fin (n + n) → 𝔸) (G : (Fin (n + n) → ℝ) → 𝔸),
      IsInfinitesimalBraidFamily T → (∀ a b, T a b ∈ I) →
      IsCollapseChain T G (cupTreeChain n) →
      ∃ Y, IsCollapseChain T Y ((i + 2 + (m + m)) :: l) ∧ ∀ x ∈ orderedConfigs (n + n),
        G x = Y x * (clusterPhi (fun a => levelMap n i 3 0 1 2 a) T *
          clusterPhi (fun a => levelMap n i 0 1 1 2 a) T) := by
  subst hn
  rcases m with _ | m
  · obtain ⟨l, hl⟩ := exists_cupTreeChain_eq_append i 1
    have hC : cupTreeChain (i + 2 + 0) = [] ++ (i + 1) :: (i + 1) :: (i :: l) := by
      rw [show i + 2 + 0 = i + (1 + 1) by omega, hl]
      simp [cupTreeChain, add_comm i]
    refine ⟨(i + 1) :: i :: l, fun T G hT hI hG => ?_⟩
    rw [hC] at hG
    obtain ⟨Y, hY, he⟩ := hG.regroup hN hT hI
    refine ⟨Y, hY, fun x hx => ?_⟩
    have h₀ : merge (fun a : Fin (i + 2 + 0 + (i + 2 + 0)) =>
        levelMap (i + 2 + 0) i 3 0 1 2 a) T 0 1 = 0 := by
      rw [IsInfinitesimalBraidFamily.merge_of_ne _ _ (by decide)]
      refine Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.1 ha).2 ?_
      rw [levelMap]
      split_ifs <;> first | decide | omega
    rw [show clusterPhi (fun a : Fin (i + 2 + 0 + (i + 2 + 0)) => levelMap (i + 2 + 0) i 3 0 1 2 a)
        T = 1 by rw [clusterPhi, h₀, phi_zero_left hN (merge_mem hI _ _ _)], one_mul, clusterPhi]
    have hf : (fun a : Fin (i + 2 + 0 + (i + 2 + 0)) => levelMap (i + 2 + 0) i 0 1 1 2 a) =
        fun a : Fin (i + 2 + 0 + (i + 2 + 0)) => tripleAt (i + 1) (chainPos [] a) :=
      funext fun a => by
      rw [chainPos]
      simp only [levelMap, tripleAt]
      split_ifs <;> first | rfl | omega
    rw [hf]
    exact he x hx
  obtain ⟨l, hl⟩ := exists_cupTreeChain_eq_append i (m + 2)
  set P := cupTreeChain (m + 1)
  have hC : cupTreeChain (i + 2 + (m + 1)) =
      (P.map (· + (i + 2)) ++ [i + 2]) ++ (i + 1) :: (i + 1) :: (i :: l) := by
    rw [show i + 2 + (m + 1) = i + (m + 2 + 1) by omega, hl, cupTreeChain, cupTreeChain]
    simp [P, List.map_map, comp_def, add_comm i, add_assoc]
  have hP : IsFullChain (m + 1 + (m + 1)) P := isFullChain_cupTreeChain (m + 1)
  refine ⟨P.map (· + (i + 2)) ++ (i + 2) :: (i + 1) :: i :: l, fun T G hT hI hG => ?_⟩
  rw [hC] at hG
  obtain ⟨Y₁, hY₁, he₁⟩ := hG.regroup hN hT hI
  simp only [List.append_assoc, List.singleton_append] at hY₁
  obtain ⟨Y₂, hY₂, he₂⟩ := hY₁.regroup hN hT hI
  refine ⟨Y₂, hY₂.pullFront hN hP (by omega) hT hI, fun x hx => ?_⟩
  rw [he₁ x hx, he₂ x hx, mul_assoc, clusterPhi, clusterPhi]
  have hf₁ : (fun a : Fin (i + 2 + (m + 1) + (i + 2 + (m + 1))) =>
      tripleAt (i + 1) (chainPos (P.map (· + (i + 2)) ++ [i + 2]) a)) =
      fun a : Fin _ => levelMap (i + 2 + (m + 1)) i 0 1 1 2 a := funext fun a => by
    rw [chainPos_append]
    exact tripleAt_collapsed_succ (chainPos_map_add _ hP (by omega) _)
  have hf₂ : (fun a : Fin (i + 2 + (m + 1) + (i + 2 + (m + 1))) =>
      tripleAt (i + 2) (chainPos (P.map (· + (i + 2))) a)) =
      fun a : Fin _ => levelMap (i + 2 + (m + 1)) i 3 0 1 2 a := funext fun a => by
    rw [chainPos_map_add _ hP (by omega)]
    exact tripleAt_collapsed
  rw [hf₁, hf₂]

variable {T : Fin (n + n) → Fin (n + n) → 𝔸}

/-- The exchange of a letter carries the solution of the cups to that of the renamed family times
the value of the letter. -/
theorem letter_apply (hN : IsNilpotentSpace I k) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ a b, T a b ∈ I) (σ : Equiv.Perm (Fin n)) (l : Fin (n - 1) × Bool)
    {H H' : (Fin (n + n) → ℝ) → 𝔸}
    (hH : IsCollapseChain (permFamily (σ * Fin.revPerm) T) H (cupTreeChain n))
    (hH' : IsCollapseChain (permFamily (σ * letterPerm l * Fin.revPerm) T) H' (cupTreeChain n))
    {y : Fin (n + n) → ℝ} (hy : y ∈ cupChamber n) {W : 𝔸}
    (hW : IsPathTransport (permFamily σ T) Finset.univ (exchangePath y
      (rightStrand (BraidGroup.left l.1)) (rightStrand (BraidGroup.right l.1)) l.2) 0 1 W) :
    W * cupSolution H y = cupSolution H' y * letterOperator (permFamily σ T) l.1 l.2 := by
  rw [← permFamily_mul] at hH hH'
  obtain ⟨i, ccw⟩ := l
  have hi := i.isLt
  obtain ⟨m, hm⟩ : ∃ m, n = (i : ℕ) + 2 + m := ⟨n - ((i : ℕ) + 2), by omega⟩
  obtain ⟨rest, hrest⟩ := exists_levelMove (𝔸 := 𝔸) hN hm
  set r : Equiv.Perm (Fin (n + n)) := rightPerm Fin.revPerm with hr
  set a := r (rightStrand (BraidGroup.right i)) with ha_def
  set b := r (rightStrand (BraidGroup.left i)) with hb_def
  have ha : (a : ℕ) = i + 2 + (m + m) := by
    rw [ha_def, hr, val_rightPerm_revPerm_rightStrand]
    simp [BraidGroup.right]
    omega
  have hab : (b : ℕ) = a + 1 := by
    rw [ha, hb_def, hr, val_rightPerm_revPerm_rightStrand]
    simp [BraidGroup.left]
    omega
  have hra : r a = rightStrand (BraidGroup.right i) := rightPerm_revPerm_revPerm _
  have hrb : r b = rightStrand (BraidGroup.left i) := rightPerm_revPerm_revPerm _
  set S := permFamily σ T
  have hS : IsInfinitesimalBraidFamily S := isInfinitesimalBraidFamily_permFamily hT σ
  have hSI : ∀ c d, S c d ∈ I := fun _ _ => hI _ _
  set ρ : Equiv.Perm (Fin (n + n)) := r * Equiv.swap a b
  have hρ : permFamily Fin.revPerm (permFamily (σ * letterPerm (i, ccw)) T) =
      fun c d => S (ρ c) (ρ d) := by
    funext c d
    show permFamily (σ * letterPerm (i, ccw)) T (r c) (r d) = _
    have key : ∀ c, rightPerm (σ * letterPerm (i, ccw)) (r c) = rightPerm σ (ρ c) := fun c => by
      rw [rightPerm_mul, Equiv.Perm.mul_apply, letterPerm, rightPerm_swap, ← hra, ← hrb,
        r.injective.swap_apply, Equiv.swap_comm]
      rfl
    simp only [S, permFamily, key]
  have hS₁ := isInfinitesimalBraidFamily_comp_perm hS r
  have hS₂ := isInfinitesimalBraidFamily_comp_perm hS ρ
  obtain ⟨Y, hY, heY⟩ := hrest _ _ hS₁ (fun _ _ => hSI _ _) hH
  obtain ⟨Y₂, hY₂, heY₂⟩ := hrest _ _ hS₂ (fun _ _ => hSI _ _)
    (hρ ▸ hH')
  have hx : y ∘ r ∈ orderedConfigs (n + n) := hy
  have hW' := hW.relabel r
  rw [show (fun c => exchangePath y (rightStrand (BraidGroup.left i))
      (rightStrand (BraidGroup.right i)) ccw (r c)) = exchangePath (y ∘ r) b a ccw from
    funext fun c => by rw [← hra, ← hrb, exchangePath_comp]] at hW'
  rw [← ha] at hY hY₂
  have hturn := exchange_apply_chain hN hS₁ (fun _ _ => hSI _ _) hab hY
    (by simpa only [ρ, Equiv.Perm.mul_apply] using hY₂) hx ccw hW'
  rw [hra, hrb] at hturn
  rw [cupSolution, cupSolution, heY _ hx, heY₂ _ hx, ← mul_assoc, hturn]
  simp only [mul_assoc]
  congr 1
  set pos : Fin (n + n) → ℕ := fun c => (r c : ℕ)
  have h₁ : ∀ f : ℕ → Fin 4, clusterPhi (fun c : Fin (n + n) => f c) (fun c d => S (r c) (r d)) =
      clusterPhi (fun c => f (pos c)) S := fun f => by
    have hsymm : ∀ c, r.symm c = r c := fun c => by
      rw [Equiv.symm_apply_eq]; exact (rightPerm_revPerm_revPerm c).symm
    rw [clusterPhi_comp_perm]
    simp only [hsymm, pos]
  have hn' : (i : ℕ) + 2 ≤ n := by omega
  have ha' : (a : ℕ) + i + 2 = n + n := by omega
  have hb' : (b : ℕ) + i + 1 = n + n := by omega
  have h₂ : ∀ lf mid r' ro, clusterPhi (fun c : Fin (n + n) => levelMap n i lf mid r' ro c)
        (fun c d => S (ρ c) (ρ d)) * clusterPhi (fun c : Fin (n + n) => levelMap n i
        (Equiv.swap 0 2 lf) (Equiv.swap 0 2 mid) (Equiv.swap 0 2 ro) (Equiv.swap 0 2 r')
          (pos c)) S =
      1 := fun lf mid r' ro => by
    rw [clusterPhi_comp_perm]
    have hsymm : ∀ c, ρ.symm c = Equiv.swap a b (r c) := fun c => by
      rw [Equiv.symm_apply_eq]
      simp [ρ, hr, rightPerm_revPerm_revPerm]
    have e : (fun c : Fin (n + n) => levelMap n i (Equiv.swap 0 2 lf) (Equiv.swap 0 2 mid)
        (Equiv.swap 0 2 ro) (Equiv.swap 0 2 r') (pos c)) =
        fun c => Equiv.swap 0 2 (levelMap n i lf mid r' ro (ρ.symm c : ℕ)) := funext fun c => by
      rw [hsymm, swap_levelMap_swap ha' hb' hn']
    rw [e]
    exact clusterPhi_mul_reverse hN hS hSI _
  have e₁ := h₂ 0 1 1 2
  have e₂ := h₂ 3 0 1 2
  simp only [Equiv.swap_apply_left, Equiv.swap_apply_right,
    show Equiv.swap (0 : Fin 4) 2 1 = 1 by decide,
    show Equiv.swap (0 : Fin 4) 2 3 = 3 by decide] at e₁ e₂
  rw [letterOperator_eq, h₁ (levelMap n i 3 0 1 2), h₁ (levelMap n i 0 1 1 2)]
  simp only [← hr, mul_assoc]
  have hcancel : ∀ {u v : 𝔸}, u * v = 1 → ∀ X, u * (v * X) = X := fun h X => by
    rw [← mul_assoc, h, one_mul]
  rw [hcancel e₁, hcancel e₂]

end Canon.Kontsevich.ClosedBraid

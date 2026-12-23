import Canon.Other.Proofs.Lemmas.Manifold.Surgery.AlgebraicallySplit
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Exists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.HandleSlideLinking
import Canon.Other.Proofs.Manifold.IntegralForm
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Characteristic sublinks

A set of components of a framed link is characteristic when each component links it as often as
its framing, modulo two. Every framed link has one, as a symmetric matrix does, it is empty
exactly when
all framings are even, and handle slides bring it down to at most one component.
-/

noncomputable section

open Finset Matrix

namespace Canon

section Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The set `C` is characteristic for `A`: modulo two each row sums over `C` to its diagonal
entry. -/
def IsCharacteristicSet (A : Matrix n n ℤ) (C : Finset n) : Prop :=
  ∀ i, ∑ j ∈ C, (A i j : ZMod 2) = A i i

omit [DecidableEq n] in
/-- A vector killed by a symmetric matrix over the field with two elements is orthogonal to its
diagonal. -/
private theorem dotProduct_diag_eq_zero {B : Matrix n n (ZMod 2)}
    (hB : B.IsSymm) {x : n → ZMod 2} (hx : B *ᵥ x = 0) : x ⬝ᵥ B.diag = 0 := by
  classical
  have hoff : ∀ i, ∑ p ∈ (Finset.univ : Finset n).offDiag,
      (fun q : n × n => if q.1 = i then x q.1 * B q.1 q.2 * x q.2 else 0) p =
        ∑ j ∈ Finset.univ.erase i, x i * B i j * x j := fun i => by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij' (fun p _ => p.2) (fun j _ => (i, j)) ?_ ?_ ?_ ?_ ?_ <;>
      intro a ha <;> simp_all [Finset.mem_offDiag, eq_comm]
  have hzero : ∑ p ∈ (Finset.univ : Finset n).offDiag, x p.1 * B p.1 p.2 * x p.2 = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p hp _ => ?_)
      (fun p hp => ?_) fun p _ => p.swap_swap
    · rw [Prod.fst_swap, Prod.snd_swap, hB.apply p.1 p.2,
        show x p.2 * B p.1 p.2 * x p.1 = x p.1 * B p.1 p.2 * x p.2 by ring]
      exact CharTwo.add_self_eq_zero _
    · intro h
      exact (Finset.mem_offDiag.1 hp).2.2 (congrArg Prod.fst h).symm
    · simpa [Finset.mem_offDiag, eq_comm] using hp
  have hall : ∑ i, ∑ j, x i * B i j * x j = 0 := by
    have : x ⬝ᵥ (B *ᵥ x) = 0 := by simp [hx]
    simpa [dotProduct, mulVec, Finset.mul_sum, mul_assoc] using this
  have hsq : ∀ a : ZMod 2, a * a = a := by decide
  calc x ⬝ᵥ B.diag = ∑ i, x i * B i i * x i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.diag_apply, mul_comm (x i) (B i i), mul_assoc, hsq, mul_comm]
    _ = ∑ i, ∑ j, x i * B i j * x j := by
        have hsplit : ∀ i, ∑ j, x i * B i j * x j =
            x i * B i i * x i + ∑ j ∈ Finset.univ.erase i, x i * B i j * x j := fun i =>
          (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
        rw [Finset.sum_congr rfl fun i _ => hsplit i, Finset.sum_add_distrib,
          ← Finset.sum_congr rfl fun i _ => hoff i, Finset.sum_comm]
        simp [hzero]
    _ = 0 := hall

/-- Every symmetric matrix has a characteristic set. -/
theorem exists_isCharacteristicSet {A : Matrix n n ℤ} (hA : A.IsSymm) : ∃ C,
    IsCharacteristicSet A C := by
  set B : Matrix n n (ZMod 2) := A.map (Int.castRingHom (ZMod 2)) with hB
  have hsymm : B.IsSymm := hA.map _
  suffices B.diag ∈ LinearMap.range B.mulVecLin by
    obtain ⟨x, hx⟩ := this
    have hone : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    refine ⟨Finset.univ.filter fun j => x j = 1, fun i => ?_⟩
    have hi := congrFun hx i
    simp only [Matrix.mulVecLin_apply, mulVec, dotProduct, Matrix.diag_apply, hB, Matrix.map_apply,
      Int.coe_castRingHom] at hi
    rw [Finset.sum_filter, ← hi]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : x j = 1
    · simp [h]
    · rw [if_neg h, show x j = 0 from by_contra fun h0 => h (hone _ h0), mul_zero]
  by_contra hd
  obtain ⟨f, hfd, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hd inferInstance
  set x : n → ZMod 2 := fun i => f (Pi.single i 1) with hxdef
  have hfx : ∀ v, f v = x ⬝ᵥ v := fun v => by
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp [map_sum, map_smul, dotProduct, hxdef, mul_comm]
  have hker : B *ᵥ x = 0 := by
    funext i
    have h0 : f (B *ᵥ Pi.single i 1) ∈ (LinearMap.range B.mulVecLin).map f :=
      Submodule.mem_map_of_mem ⟨_, rfl⟩
    rw [hf, Submodule.mem_bot, hfx, mulVec_single_one] at h0
    simpa [dotProduct, mulVec, hsymm.apply, mul_comm] using h0
  exact hfd ((hfx _).trans (dotProduct_diag_eq_zero hsymm hker))

omit [Fintype n] [DecidableEq n] in
/-- The empty set is characteristic exactly when the diagonal is even. -/
lemma isCharacteristicSet_empty_iff (A : Matrix n n ℤ) :
    IsCharacteristicSet A ∅ ↔ ∀ i, Even (A i i) := by
  simp only [IsCharacteristicSet, Finset.sum_empty, eq_comm (a := (0 : ZMod 2)),
    ZMod.intCast_zmod_eq_zero_iff_dvd, even_iff_two_dvd]
  rfl

end Matrix

namespace SpatialFramedLink

variable {L L' : SpatialFramedLink}

/-- A slide of one component of a characteristic set over another takes the other out of it. -/
theorem IsBandedAlong.isCharacteristicSet {e : Fin L.numComponents ≃ Fin L'.numComponents}
    {i j : Fin L.numComponents} {ε : ℝ}
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : L.IsBandedAlong L' e i j ε φ) {C : Finset (Fin L.numComponents)}
    (hC : IsCharacteristicSet L.linkingMatrix C) (hi : i ∈ C) (hj : j ∈ C) :
    IsCharacteristicSet L'.linkingMatrix ((C.erase j).map e.toEmbedding) := by
  classical
  obtain ⟨a, b, h₁, h₂, h₃⟩ := exists_linkingMatrix_of_isBandedAlong h
  have hij : i ≠ j := h.1
  have hu : ∀ u : ℤˣ, ((u : ℤ) : ZMod 2) = 1 := fun u => by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  have htwo : ((2 : ℤ) : ZMod 2) = 0 := rfl
  let A := fun k l => (L.linkingMatrix k l : ZMod 2)
  let A' := fun k l => (L'.linkingMatrix (e k) (e l) : ZMod 2)
  have s : ∀ k l, A k l = A l k := fun k l => by
    exact congrArg (fun z : ℤ => (z : ZMod 2)) (L.isSymm_linkingMatrix.apply l k)
  have e₁ : ∀ k l, k ≠ i → l ≠ i → A' k l = A k l := fun k l hk hl => by
    simp only [A, A', h₁ k l hk hl]
  have e₂ : ∀ k, k ≠ i → A' k i = A k i + A k j := fun k hk => by
    simp only [A, A', h₂ k hk, Int.cast_add, Int.cast_mul, hu, one_mul]
  have e₂' : ∀ k, k ≠ i → A' i k = A k i + A k j := fun k hk => by
    rw [← e₂ k hk]
    simp only [A', L'.isSymm_linkingMatrix.apply]
  have e₃ : A' i i = A i i + A j j := by
    simp only [A, A', h₃, Int.cast_add, Int.cast_mul, htwo, zero_mul, add_zero]
  have hij' : i ∈ C.erase j := mem_erase.2 ⟨hij, hi⟩
  intro k'
  obtain ⟨k, rfl⟩ := e.surjective k'
  rw [Finset.sum_map]
  show ∑ l ∈ C.erase j, A' k l = A' k k
  have row : ∀ m, (∑ l ∈ (C.erase j).erase i, A m l) + A m i + A m j = A m m := fun m => by
    rw [Finset.sum_erase_add _ _ hij', Finset.sum_erase_add _ _ hj]
    exact hC m
  rw [← Finset.sum_erase_add _ _ hij']
  by_cases hk : k = i
  · subst hk
    rw [Finset.sum_congr rfl fun l hl => (e₂' l (Finset.ne_of_mem_erase hl)).trans
      (congrArg₂ (· + ·) (s l k) (s l j)), Finset.sum_add_distrib]
    have r₁ := row k
    have r₂ := row j
    linear_combination r₁ + r₂ - s j k - A k j * CharTwo.two_eq_zero (R := ZMod 2)
  · rw [Finset.sum_congr rfl fun l hl => e₁ k l hk (Finset.ne_of_mem_erase hl), e₂ k hk,
      e₁ k k hk hk, ← add_assoc]
    exact row k

/-- If a transitive relation contains unoriented isotopy and band slides, it relates every framed
link with a characteristic set to one with a characteristic set of at most one component. -/
theorem exists_related_isCharacteristicSet_card_le_one
    {R : SpatialFramedLink → SpatialFramedLink → Prop}
    (htrans : ∀ {A B C}, R A B → R B C → R A C)
    (hiso : ∀ {A B : SpatialFramedLink}, A.IsIsotopicUnoriented B → R A B)
    (hslide : ∀ {A B : SpatialFramedLink}, A.IsBandSlide B → R A B) :
    ∀ (L : SpatialFramedLink) (C : Finset (Fin L.numComponents)),
      IsCharacteristicSet L.linkingMatrix C →
      ∃ (L' : SpatialFramedLink) (C' : Finset (Fin L'.numComponents)),
        R L L' ∧ IsCharacteristicSet L'.linkingMatrix C' ∧ C'.card ≤ 1 := by
  intro L C hC
  induction hn : C.card using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    subst hn
    by_cases hcard : C.card ≤ 1
    · exact ⟨L, C, hiso (isIsotopicUnoriented_refl L), hC, hcard⟩
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (not_le.1 hcard)
    obtain ⟨L₂, B, e, f, ε, φ, hL, hB⟩ := L.exists_isIsotopicVia_isBandedAlong hij
    have hC₂ : IsCharacteristicSet L₂.linkingMatrix (C.map e.toEmbedding) := fun k' => by
      obtain ⟨k, rfl⟩ := e.surjective k'
      rw [Finset.sum_map, hL.linkingMatrix_eq]
      simp only [Equiv.coe_toEmbedding, hL.linkingMatrix_eq]
      exact hC k
    obtain ⟨L', C', hR, hC', hle⟩ := ih _ (by
      rw [Finset.card_map]
      exact (Finset.card_erase_lt_of_mem (Finset.mem_map_of_mem e.toEmbedding hj)).trans_eq
        (Finset.card_map _)) B _
      (hB.isCharacteristicSet hC₂ (Finset.mem_map_of_mem _ hi) (Finset.mem_map_of_mem _ hj)) rfl
    exact ⟨L', C', htrans (htrans (hiso (IsIsotopic.isIsotopicUnoriented ⟨e, hL⟩))
      (hslide ⟨f, _, _, ε, φ, hB⟩)) hR, hC', hle⟩

end SpatialFramedLink

end Canon

end

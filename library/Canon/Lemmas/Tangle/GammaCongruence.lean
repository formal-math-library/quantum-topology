/-
Stacking respects γ_n-equivalence of string links.
-/
import Canon.Tangle.GammaEquivalence
import Canon.Lemmas.Tangle.ShortCircuitStack
import Canon.Lemmas.Tangle.StrandTwistsCommute

/-!
# Stacking respects γ_n-equivalence of string links

A stable pure braid in a term of the lower central series of `P_∞` comes from that term of one
of the groups `P_{(2k+1)m}`. As the closure of `b₁` stacked on that of `b₂` is the closure of
`b₁` times a shifted copy of `b₂`, and the shift is a homomorphism, changing either factor by
an element of a term changes the product by one. Turns of the framings slide along string links,
so the relation `IsGammaEquivalent` is respected by stacking a string link above or below.
-/

open CategoryTheory
open scoped commutatorElement

namespace Braid.StablePureBraidGroup

variable {m : ℕ}

/-- A homomorphism maps each term of the lower central series into that of its target. -/
theorem map_mem_lowerCentralSeries {G K : Type*} [Group G] [Group K] {e : ℕ} (f : G →* K)
    {g : G} (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries e) :
    f g ∈ (⊤ : Subgroup K).lowerCentralSeries e := by
  induction e generalizing g with
  | zero => exact Subgroup.mem_top _
  | succ e ih =>
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hg
    induction hg using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨p, hp, q, -, rfl⟩ := hg
      rw [map_commutatorElement]
      exact Subgroup.commutator_mem_commutator (ih hp) (Subgroup.mem_top _)
    | one => rw [map_one]; exact one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv x _ hx => rw [map_inv]; exact inv_mem hx

/-- An element of a term of the lower central series of `P_∞` comes from an element of that term
of one of the pure braid groups. -/
theorem exists_mem_lowerCentralSeries_of_eq {d : ℕ} :
    ∀ z : StablePureBraidGroup m, z ∈ (⊤ : Subgroup (StablePureBraidGroup m)).lowerCentralSeries d →
      ∃ (k : ℕ) (b : ↥(PureBraidGroup ((2 * k + 1) * m))),
        b ∈ (⊤ : Subgroup ↥(PureBraidGroup ((2 * k + 1) * m))).lowerCentralSeries d ∧
          of m k b = z := by
  induction d with
  | zero =>
    intro z _
    obtain ⟨k, b, rfl⟩ := exists_of_eq z
    exact ⟨k, b, Subgroup.mem_top b, rfl⟩
  | succ d ih =>
    intro z hz
    rw [Subgroup.mem_lowerCentralSeries_succ_iff] at hz
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨p, hp, q, -, rfl⟩ := hz
      obtain ⟨k, b, hb, rfl⟩ := ih p hp
      obtain ⟨l, c, rfl⟩ := exists_of_eq q
      refine ⟨max k l, ⁅PureBraidGroup.stabilizationLE m (le_max_left k l) b,
        PureBraidGroup.stabilizationLE m (le_max_right k l) c⁆, ?_, ?_⟩
      · exact Subgroup.commutator_mem_commutator
          (map_mem_lowerCentralSeries _ hb) (Subgroup.mem_top _)
      · rw [map_commutatorElement, of_stabilizationLE, of_stabilizationLE]
    | one => exact ⟨0, 1, one_mem _, map_one _⟩
    | mul x y _ _ hx hy =>
      obtain ⟨k, b, hb, rfl⟩ := hx
      obtain ⟨l, c, hc, rfl⟩ := hy
      exact ⟨max k l, PureBraidGroup.stabilizationLE m (le_max_left k l) b *
        PureBraidGroup.stabilizationLE m (le_max_right k l) c,
        mul_mem (map_mem_lowerCentralSeries _ hb) (map_mem_lowerCentralSeries _ hc),
        by rw [map_mul, of_stabilizationLE, of_stabilizationLE]⟩
    | inv x _ hx =>
      obtain ⟨k, b, hb, rfl⟩ := hx
      exact ⟨k, b⁻¹, inv_mem hb, map_inv _ _⟩

end Braid.StablePureBraidGroup

namespace TangleB

namespace FT

open Braid.StablePureBraidGroup

variable {m n : ℕ}

/-- Framed γ_n-equivalent closures stay so when the closure of `z` is stacked on both. -/
theorem IsGammaEquivalent.Framed.comp_closure
    {L L' : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (h : IsGammaEquivalent.Framed m n L L') (z : Braid.StablePureBraidGroup m) :
    IsGammaEquivalent.Framed m n (L ≫ framedStableShortCircuitClosure m z)
      (L' ≫ framedStableShortCircuitClosure m z) := by
  obtain ⟨x, x', rfl, rfl, hx⟩ := h
  obtain ⟨k₁, c, rfl⟩ := exists_of_eq z
  obtain ⟨k, w, hw, hwx⟩ := exists_mem_lowerCentralSeries_of_eq _ hx
  obtain ⟨l, b', rfl⟩ := exists_of_eq x'
  obtain ⟨φ, hφ⟩ := exists_monoidHom_framedShortCircuitClosure_comp m k₁ (max k l)
  let W := Braid.PureBraidGroup.stabilizationLE m (le_max_left k l) w
  let B := Braid.PureBraidGroup.stabilizationLE m (le_max_right k l) b'
  let T := Braid.PureBraidGroup.stabilizationLE m (Nat.le_add_right (k₁ + 1) (max k l))
    (Braid.PureBraidGroup.stabilization m k₁ c)
  have hB : Braid.StablePureBraidGroup.of m (max k l) B = Braid.StablePureBraidGroup.of m l b' := of_stabilizationLE m _ b'
  have hWB : Braid.StablePureBraidGroup.of m (max k l) (W * B) = x := by
    rw [map_mul, hB, of_stabilizationLE, hwx, inv_mul_cancel_right]
  refine ⟨Braid.StablePureBraidGroup.of m _ (T * φ (W * B)), Braid.StablePureBraidGroup.of m _ (T * φ B), ?_, ?_, ?_⟩
  · rw [← hWB]
    exact hφ c (W * B)
  · rw [← hB]
    exact hφ c B
  · rw [← map_inv, ← map_mul]
    refine map_mem_lowerCentralSeries _ ?_
    have he : T * φ (W * B) * (T * φ B)⁻¹ = T * φ W * T⁻¹ := by
      rw [map_mul, mul_inv_rev]
      group
    rw [he]
    exact (inferInstance : Subgroup.Normal _).conj_mem _
      (map_mem_lowerCentralSeries φ
        (map_mem_lowerCentralSeries _ hw)) T

/-- Framed γ_n-equivalent closures stay so when both are stacked on the closure of `z`. -/
theorem IsGammaEquivalent.Framed.closure_comp
    {L L' : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (h : IsGammaEquivalent.Framed m n L L') (z : Braid.StablePureBraidGroup m) :
    IsGammaEquivalent.Framed m n (framedStableShortCircuitClosure m z ≫ L)
      (framedStableShortCircuitClosure m z ≫ L') := by
  obtain ⟨x, x', rfl, rfl, hx⟩ := h
  obtain ⟨k₂, c, rfl⟩ := exists_of_eq z
  obtain ⟨k₁, a, a', rfl, rfl⟩ := exists_of_eq_of_eq x x'
  obtain ⟨φ, hφ⟩ := exists_monoidHom_framedShortCircuitClosure_comp m k₁ k₂
  let T := fun b => Braid.PureBraidGroup.stabilizationLE m (Nat.le_add_right (k₁ + 1) k₂)
    (Braid.PureBraidGroup.stabilization m k₁ b)
  refine ⟨Braid.StablePureBraidGroup.of m _ (T a * φ c), Braid.StablePureBraidGroup.of m _ (T a' * φ c), hφ a c, hφ a' c, ?_⟩
  have hT : ∀ b, Braid.StablePureBraidGroup.of m _ (T b) = Braid.StablePureBraidGroup.of m k₁ b := fun b =>
    (of_stabilizationLE m _ _).trans (of_stabilization m k₁ b)
  rw [map_mul, map_mul, hT, hT, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  exact hx

/-- A string link stacked on γ_n-equivalent ones gives γ_n-equivalent ones. -/
theorem IsGammaEquivalent.comp_closure
    {L L' : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (h : IsGammaEquivalent m n L L') (z : Braid.StablePureBraidGroup m) :
    IsGammaEquivalent m n (L ≫ framedStableShortCircuitClosure m z)
      (L' ≫ framedStableShortCircuitClosure m z) := by
  obtain ⟨a, a', h⟩ := h
  refine ⟨a, a', ?_⟩
  rw [Category.assoc, Category.assoc, ← strandTwists_comp_framedStableShortCircuitClosure,
    ← strandTwists_comp_framedStableShortCircuitClosure, ← Category.assoc, ← Category.assoc]
  exact h.comp_closure z

/-- γ_n-equivalent string links stacked on one string link give γ_n-equivalent ones. -/
theorem IsGammaEquivalent.closure_comp
    {L L' : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (h : IsGammaEquivalent m n L L') (z : Braid.StablePureBraidGroup m) :
    IsGammaEquivalent m n (framedStableShortCircuitClosure m z ≫ L)
      (framedStableShortCircuitClosure m z ≫ L') := by
  obtain ⟨a, a', h⟩ := h
  refine ⟨a, a', ?_⟩
  rw [Category.assoc, Category.assoc]
  exact h.closure_comp z

/-- Stacking respects the equivalence relation generated by γ_n-equivalence. -/
theorem eqvGen_isGammaEquivalent_comp
    {K K' L L' : of (List.replicate m true) ⟶ of (List.replicate m true)}
    (hK : K ∈ Set.range (framedStableShortCircuitClosure m))
    (hL' : L' ∈ Set.range (framedStableShortCircuitClosure m))
    (hKK : Relation.EqvGen (IsGammaEquivalent m n) K K')
    (hLL : Relation.EqvGen (IsGammaEquivalent m n) L L') :
    Relation.EqvGen (IsGammaEquivalent m n) (K ≫ L) (K' ≫ L') := by
  obtain ⟨z, rfl⟩ := hK
  obtain ⟨w, rfl⟩ := hL'
  have hl : ∀ {A B}, Relation.EqvGen (IsGammaEquivalent m n) A B →
      Relation.EqvGen (IsGammaEquivalent m n) (framedStableShortCircuitClosure m z ≫ A)
        (framedStableShortCircuitClosure m z ≫ B) := fun h => by
    induction h with
    | rel a b hab => exact .rel _ _ (hab.closure_comp z)
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have hr : ∀ {A B}, Relation.EqvGen (IsGammaEquivalent m n) A B →
      Relation.EqvGen (IsGammaEquivalent m n) (A ≫ framedStableShortCircuitClosure m w)
        (B ≫ framedStableShortCircuitClosure m w) := fun h => by
    induction h with
    | rel a b hab => exact .rel _ _ (hab.comp_closure w)
    | refl a => exact .refl _
    | symm a b _ ih => exact .symm _ _ ih
    | trans a b c _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  exact .trans _ _ _ (hl hLL) (hr hKK)

end FT

end TangleB

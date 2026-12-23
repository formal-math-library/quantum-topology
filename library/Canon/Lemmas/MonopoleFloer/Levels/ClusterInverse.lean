/-
Homotopy equivalences that respect clusters of generators in one direction.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ClusterEquiv
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Abel

/-!
# Inverses of maps of clusters

Let a chain map of finite complexes respect the clusters of generators.  If it has an inverse up to
homotopy, and the inverse and the homotopies do not raise the action, then it has an inverse that
respects the clusters, too.  The proof contracts the cone of the map: the part of a contraction that
keeps the labels is a contraction up to terms of lower action, and these are removed step by step.

## Main results

* `MonopoleFloer.IsClusterMap.exists_contraction`: contractions.
* `MonopoleFloer.IsClusterMap.exists_isClusterEquiv`: **inverses**.
-/

open Finsupp

noncomputable section

namespace MonopoleFloer

variable {R Λ G G' : Type*} [CommRing R] {A : Λ → ℝ} {a : ℝ} {lab : G → Λ} {deg : G → ℤ}
  {lab' : G' → Λ} {deg' : G' → ℤ} {δ s : Module.End R (G →₀ R)} {δ' : Module.End R (G' →₀ R)}
  {e : ℤ}

/-- Sums of filtered maps. -/
theorem IsFilteredMap.add {F F' : (G →₀ R) →ₗ[R] (G' →₀ R)} (hF : IsFilteredMap A a lab lab' F)
    (hF' : IsFilteredMap A a lab lab' F') : IsFilteredMap A a lab lab' (F + F') :=
  fun g hg g' h => by
    obtain h0 | h0 := eq_or_ne (F (single g 1) g') 0
    · exact hF' g hg g' fun h1 => h (by rw [LinearMap.add_apply, add_apply, h0, h1, add_zero])
    · exact hF g hg g' h0

/-- Differences of maps of clusters. -/
theorem IsClusterMap.sub {F F' : (G →₀ R) →ₗ[R] (G' →₀ R)}
    (hF : IsClusterMap A a lab deg lab' deg' e F) (hF' : IsClusterMap A a lab deg lab' deg' e F') :
    IsClusterMap A a lab deg lab' deg' e (F - F') := fun g hg g' h => by
  rcases eq_or_ne (F (single g 1) g') 0 with h0 | h0
  · exact hF' g hg g' fun h1 => h (by rw [LinearMap.sub_apply, sub_apply, h0, h1, sub_zero])
  · exact hF g hg g' h0

/-- The identity respects clusters. -/
theorem isClusterMap_id : IsClusterMap A a lab deg lab deg 0 (.id : Module.End R (G →₀ R)) :=
  fun g _ g' h => by
    obtain rfl : g' = g := by_contra fun h1 => h (single_eq_of_ne h1)
    exact .inl ⟨rfl, (add_zero _).symm⟩

/-- The error of the homotopy `s` as a contraction. -/
private def error (δ s : Module.End R (G →₀ R)) : Module.End R (G →₀ R) :=
  .id - (δ ∘ₗ s + s ∘ₗ δ)

/-- The value of the error. -/
private theorem error_apply (x : G →₀ R) : error δ s x = x - (δ (s x) + s (δ x)) := rfl

/-- A better homotopy: its error is the square of the old one. -/
private theorem error_add (hδδ : ∀ g, A (lab g) ≤ a → δ (δ (single g 1)) = 0)
    (hs : IsFilteredMap A a lab lab s) {g : G} (hg : A (lab g) ≤ a) :
    error δ (s + s ∘ₗ error δ s) (single g 1) = error δ s (error δ s (single g 1)) := by
  have h1 : δ (δ (s (single g 1))) = 0 := hs.congr (X := δ ∘ₗ δ) (Y := 0) hδδ hg
  have h2 : error δ s (δ (single g 1)) = δ (error δ s (single g 1)) := by
    rw [error_apply, error_apply, hδδ g hg, map_zero, add_zero, map_sub, map_add, h1, zero_add]
  rw [error_apply (s := s) (error δ s _), error_apply, LinearMap.add_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, h2, map_add, error_apply (single g 1)]
  simp only [map_sub, map_add]
  abel

open Classical in
/-- The part of a contraction that keeps the labels and raises the inner degrees by one is a
contraction up to terms of lower action. -/
private theorem exists_error_lt (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    {h : Module.End R (G →₀ R)} (hh : IsFilteredMap A a lab lab h)
    (h1 : ∀ g, A (lab g) ≤ a → δ (h (single g 1)) + h (δ (single g 1)) = single g 1) :
    ∃ s, IsClusterMap A a lab deg lab deg 1 s ∧
      ∀ g, A (lab g) ≤ a → ∀ g', error δ s (single g 1) g' ≠ 0 → A (lab g') < A (lab g) := by
  set s : Module.End R (G →₀ R) := linearCombination R fun g =>
    (h (single g 1)).filter fun g' => lab g' = lab g ∧ deg g' = deg g + 1 with hs
  have h2 (g g') : s (single g 1) g' =
      if lab g' = lab g ∧ deg g' = deg g + 1 then h (single g 1) g' else 0 := by
    rw [hs, linearCombination_single, one_smul, filter_apply]
  have h3 : IsClusterMap A a lab deg lab deg 1 s := fun g hg g' h3 => .inl <| by
    rw [h2] at h3
    exact (ite_ne_right_iff.1 h3).1
  refine ⟨s, h3, fun g hg g' h4 => ?_⟩
  have h5 : IsClusterMap A a lab deg lab deg 0 (error δ s) :=
    isClusterMap_id.sub (.add (h3.comp hδ) (hδ.comp h3))
  refine (h5 g hg g' h4).elim (fun h6 => (h4 ?_).elim) fun h6 => h6.1
  have h7 := hh.sub h3.isFilteredMap
  have h8 : error δ s (single g 1) = δ ((h - s) (single g 1)) + (h - s) (δ (single g 1)) := by
    rw [error_apply]
    nth_rw 1 [← h1 g hg]
    rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub]
    abel
  rw [h8, add_apply, apply_eq_zero_of_forall (F := δ) fun g₁ h9 => by_contra fun h10 => h9 ?_,
    apply_eq_zero_of_forall fun g₁ h9 => by_contra fun h10 => ?_, add_zero]
  · obtain ⟨h11, h12⟩ | ⟨h11, -⟩ := hδ g hg g₁ h9
    · rw [LinearMap.sub_apply, sub_apply, h2, if_pos ⟨by rw [h6.1, h11], by omega⟩, sub_self] at h10
      exact h10 rfl
    · exact ((h7 g₁ (h11.le.trans hg) g' h10).trans_lt h11).ne (congrArg A h6.1)
  · obtain ⟨h11, h12⟩ | ⟨h11, -⟩ := hδ g₁ ((h7 g hg g₁ h9).trans hg) g' h10
    · rw [LinearMap.sub_apply, sub_apply, h2, if_pos ⟨by rw [← h11, h6.1], by omega⟩, sub_self]
    · exact ((h11.trans_le (h7 g hg g₁ h9)).ne (congrArg A h6.1)).elim

/-- A finite complex with a contraction that does not raise the action has one that respects the
clusters. -/
theorem IsClusterMap.exists_contraction [Finite G] (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδδ : ∀ g, A (lab g) ≤ a → δ (δ (single g 1)) = 0) {h : Module.End R (G →₀ R)}
    (hh : IsFilteredMap A a lab lab h)
    (h1 : ∀ g, A (lab g) ≤ a → δ (h (single g 1)) + h (δ (single g 1)) = single g 1) :
    ∃ s, IsClusterMap A a lab deg lab deg 1 s ∧
      ∀ g, A (lab g) ≤ a → δ (s (single g 1)) + s (δ (single g 1)) = single g 1 := by
  set r : G → ℕ := fun g => {g' | A (lab g') < A (lab g)}.ncard
  have h2 (n : ℕ) : ∃ s, IsClusterMap A a lab deg lab deg 1 s ∧
      (∀ g, A (lab g) ≤ a → ∀ g', error δ s (single g 1) g' ≠ 0 → A (lab g') < A (lab g)) ∧
      ∀ g, A (lab g) ≤ a → r g < n → error δ s (single g 1) = 0 := by
    induction n with
    | zero =>
      obtain ⟨s, hs, h2⟩ := exists_error_lt hδ hh h1
      exact ⟨s, hs, h2, fun g _ h3 => (Nat.not_lt_zero _ h3).elim⟩
    | succ n ih =>
      obtain ⟨s, hs, h2, h3⟩ := ih
      have h4 {g} (hg : A (lab g) ≤ a) := error_add hδδ hs.isFilteredMap hg
      have h5 : IsClusterMap A a lab deg lab deg 0 (error δ s) :=
        isClusterMap_id.sub (.add (hs.comp hδ) (hδ.comp hs))
      refine ⟨s + s ∘ₗ error δ s, hs.add (by simpa using h5.comp hs), fun g hg g' h6 => ?_,
        fun g hg h6 => ?_⟩
      · rw [h4 hg] at h6
        by_contra h7
        refine h6 (apply_eq_zero_of_forall fun g₁ h8 => by_contra fun h9 => h7 ?_)
        exact (h2 g₁ ((h2 g hg g₁ h8).le.trans hg) g' h9).trans (h2 g hg g₁ h8)
      · rw [h4 hg]
        refine Finsupp.ext fun g' => apply_eq_zero_of_forall fun g₁ h8 => ?_
        have h9 := h2 g hg g₁ h8
        rw [h3 g₁ (h9.le.trans hg), coe_zero, Pi.zero_apply]
        refine (Set.ncard_lt_ncard ?_).trans_le (Nat.lt_succ_iff.1 h6)
        exact ⟨fun g₂ h10 => lt_trans h10 h9, fun h10 => lt_irrefl (A (lab g₁)) (h10 h9)⟩
  obtain ⟨s, hs, -, h3⟩ := h2 (Nat.card G + 1)
  refine ⟨s, hs, fun g hg => (sub_eq_zero.1 (h3 g hg ?_)).symm⟩
  exact Nat.lt_succ_iff.2 (Set.ncard_le_card _)

/-- Chains of a sum of generators are pairs. -/
private theorem exists_pairs : ∃ E : (G ⊕ G' →₀ R) ≃ₗ[R] (G →₀ R) × (G' →₀ R),
    (∀ g, single (.inl g) 1 = E.symm (single g 1, 0)) ∧
    (∀ g, single (.inr g) 1 = E.symm (0, single g 1)) ∧
    (∀ z g, E.symm z (.inl g) = z.1 g) ∧ ∀ z g, E.symm z (.inr g) = z.2 g := by
  refine ⟨sumFinsuppLEquivProdFinsupp R, fun g => ?_, fun g => ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  all_goals
    rw [LinearEquiv.eq_symm_apply]
    ext g' <;> classical simp [single_apply]

/-- **A chain map that respects the clusters is an equivalence of clusters** if it is a homotopy
equivalence by maps that do not raise the action. -/
theorem IsClusterMap.exists_isClusterEquiv [Finite G] [Finite G']
    (hδ : IsClusterMap A a lab deg lab deg (-1) δ)
    (hδδ : ∀ g, A (lab g) ≤ a → δ (δ (single g 1)) = 0)
    (hδ' : IsClusterMap A a lab' deg' lab' deg' (-1) δ')
    (hδδ' : ∀ g, A (lab' g) ≤ a → δ' (δ' (single g 1)) = 0)
    {F : (G →₀ R) →ₗ[R] (G' →₀ R)} (hF : IsClusterMap A a lab deg lab' deg' 0 F)
    (hFδ : ∀ g, A (lab g) ≤ a → F (δ (single g 1)) = δ' (F (single g 1)))
    {F' : (G' →₀ R) →ₗ[R] (G →₀ R)} (hF' : IsFilteredMap A a lab' lab F')
    (hFδ' : ∀ g, A (lab' g) ≤ a → F' (δ' (single g 1)) = δ (F' (single g 1)))
    {H : Module.End R (G →₀ R)} (hH : IsFilteredMap A a lab lab H)
    (hH1 : ∀ g, A (lab g) ≤ a →
      F' (F (single g 1)) - single g 1 = δ (H (single g 1)) + H (δ (single g 1)))
    {H' : Module.End R (G' →₀ R)} (hH' : IsFilteredMap A a lab' lab' H')
    (hH1' : ∀ g, A (lab' g) ≤ a →
      F (F' (single g 1)) - single g 1 = δ' (H' (single g 1)) + H' (δ' (single g 1))) :
    ∃ F'', IsClusterEquiv A a lab deg lab' deg' δ δ' F F'' := by
  obtain ⟨E, e1, e2, e3, e4⟩ := exists_pairs (R := R) (G := G) (G' := G')
  set D : Module.End R ((G →₀ R) × (G' →₀ R)) := (-δ ∘ₗ .fst R _ _).prod (F.coprod δ') with hD
  set K : Module.End R ((G →₀ R) × (G' →₀ R)) := (H.coprod F').prod (-H' ∘ₗ .snd R _ _) with hK
  have hE (X : Module.End R ((G →₀ R) × (G' →₀ R))) (z) :
      E.symm.conj X (E.symm z) = E.symm (X z) := by
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
  have hDE : IsClusterMap A a (Sum.elim lab lab') (Sum.elim (deg · + 1) deg') (Sum.elim lab lab')
      (Sum.elim (deg · + 1) deg') (-1) (E.symm.conj D) := by
    rintro (g | g) hg (g' | g') h
    · have h1 := hδ g hg g' fun h1 => h (by simp [hD, e1, hE, e3, h1])
      exact h1.imp (.imp_right fun h1 => by simp [h1]) (.imp_right fun h1 => by simp; omega)
    · have h1 := hF g hg g' fun h1 => h (by simp [hD, e1, hE, e4, h1])
      simpa using h1
    · exact (h (by simp [hD, e2, hE, e3])).elim
    · exact hδ' g hg g' fun h1 => h (by simp [hD, e2, hE, e4, h1])
  have hKE : IsFilteredMap A a (Sum.elim lab lab') (Sum.elim lab lab') (E.symm.conj K) := by
    rintro (g | g) hg (g' | g') h
    · exact hH g hg g' fun h1 => h (by simp [hK, e1, hE, e3, h1])
    · exact (h (by simp [hK, e1, hE, e4])).elim
    · exact hF' g hg g' fun h1 => h (by simp [hK, e2, hE, e3, h1])
    · exact hH' g hg g' fun h1 => h (by simp [hK, e2, hE, e4, h1])
  have hDD : ∀ g, A (Sum.elim lab lab' g) ≤ a →
      E.symm.conj D (E.symm.conj D (single g 1)) = 0 := by
    rintro (g | g) hg
    · simp [hD, e1, hE, hδδ g hg, hFδ g hg]
    · simp [hD, e2, hE, hδδ' g hg]
  have hN (z) : error (E.symm.conj D) (E.symm.conj K) (E.symm z) =
      E.symm (z - (D (K z) + K (D z))) := by
    simp only [error_apply, hE, map_sub, map_add]
  set N := error (E.symm.conj D) (E.symm.conj K)
  have h1 (g) (hg : A (lab' g) ≤ a) : N (single (.inr g) 1) = 0 := by
    rw [e2, hN, map_eq_zero_iff E.symm E.symm.injective]
    have h2 := hH1' g hg
    simp [hD, hK, hFδ' g hg, sub_eq_iff_eq_add.1 h2]
    abel
  have h2 (g) (hg : A (lab g) ≤ a) (g') : N (single (.inl g) 1) (.inl g') = 0 := by
    rw [e1, hN, e3]
    have h2 := hH1 g hg
    simp [hD, hK, sub_eq_iff_eq_add.1 h2]
    abel
  have h3 : IsFilteredMap A a (Sum.elim lab lab') (Sum.elim lab lab') N :=
    isClusterMap_id (deg := 0).isFilteredMap.sub
      ((hKE.comp hDE.isFilteredMap).add (hDE.isFilteredMap.comp hKE))
  obtain ⟨s, hs, h4⟩ := hDE.exists_contraction hDD (hKE.add (h3.comp hKE)) fun g hg => by
    refine (sub_eq_zero.1 ((error_add hDD hKE hg).trans (Finsupp.ext fun g' => ?_))).symm
    refine apply_eq_zero_of_forall fun g₁ h4 => ?_
    obtain g | g := g <;> obtain g₁ | g₁ := g₁
    · exact (h4 (h2 g hg g₁)).elim
    · rw [h1 g₁ ((h3 _ hg _ h4).trans hg), coe_zero, Pi.zero_apply]
    all_goals exact (h4 (by rw [h1 g hg, coe_zero, Pi.zero_apply])).elim
  obtain ⟨S, rfl⟩ := E.symm.conj.surjective s
  have h6 (g) (hg : A (lab g) ≤ a) :
      D (S (single g 1, 0)) + S (D (single g 1, 0)) = (single g 1, 0) := by
    have h7 := h4 (.inl g) hg
    rwa [e1, hE, hE, hE, hE, ← map_add, E.symm.injective.eq_iff] at h7
  have h7 (g) (hg : A (lab' g) ≤ a) :
      D (S (0, single g 1)) + S (D (0, single g 1)) = (0, single g 1) := by
    have h7 := h4 (.inr g) hg
    rwa [e2, hE, hE, hE, hE, ← map_add, E.symm.injective.eq_iff] at h7
  refine ⟨.fst R _ _ ∘ₗ S ∘ₗ .inr R _ _, hF, fun g hg g' h8 => ?_, hFδ, fun g hg => ?_,
    ⟨.fst R _ _ ∘ₗ S ∘ₗ .inl R _ _, fun g hg g' h8 => ?_, fun g hg => ?_⟩,
    ⟨-.snd R _ _ ∘ₗ S ∘ₗ .inr R _ _, fun g hg g' h8 => ?_, fun g hg => ?_⟩⟩
  · have h9 := hs (.inr g) hg (.inl g') (by rwa [e2, hE, e3])
    simpa [add_comm] using h9
  · have h9 := congrArg Prod.fst (h7 g hg)
    exact (neg_add_eq_zero.1 (by simpa [hD] using h9)).symm
  · have h9 := hs (.inl g) hg (.inl g') (by rwa [e1, hE, e3])
    simpa using h9
  · refine sub_eq_zero.1 (.trans ?_ (sub_eq_zero.2 (congrArg Prod.fst (h6 g hg))))
    have h9 : S (-δ (single g 1), F (single g 1)) =
        S (0, F (single g 1)) - S (δ (single g 1), 0) := by simp [← map_sub]
    simp [hD, h9]
    abel
  · have h9 := hs (.inr g) hg (.inr g') (by simpa [e2, hE, e4] using h8)
    simpa using h9
  · refine sub_eq_zero.1 (.trans ?_ (sub_eq_zero.2 (congrArg Prod.snd (h7 g hg))))
    simp [hD]
    abel

end MonopoleFloer

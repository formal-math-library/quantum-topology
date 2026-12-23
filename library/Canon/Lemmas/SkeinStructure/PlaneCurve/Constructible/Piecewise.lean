/-
Bijections with inverses regular on pieces.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Regular
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Rational

/-!
# Bijections regular on pieces

A regular bijection of a constructible set onto a set covered by finitely many constructible
pieces, on each of which its inverse agrees with a regular map, preserves the Euler
characteristic.  So an inverse found by rational solutions of linear systems on pieces suffices.

## Main results

* `SkeinStructure.Constructible.chi_eq_of_piecewise_bijOn`.
-/

open Set

namespace SkeinStructure.Constructible

variable {σ τ ι : Type} [Fintype σ] [Fintype τ]

/-- **Piecewise regular bijections.** A regular bijection whose inverse is regular on each of
finitely many constructible pieces of the target preserves the Euler characteristic. -/
theorem chi_eq_of_piecewise_bijOn {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)} (hX : IsConstructible X)
    {f : (σ → ℝ) → τ → ℝ} (hf : IsRegularOn f X) (he : BijOn f X Y) (J : Finset ι)
    {T : ι → Set (τ → ℝ)} (hT : ∀ i ∈ J, IsConstructible (T i)) (hY : Y = ⋃ i ∈ J, T i)
    (g : ι → (τ → ℝ) → σ → ℝ) (hg : ∀ i ∈ J, IsRegularOn (g i) (T i))
    (hgf : ∀ i ∈ J, ∀ x ∈ X, f x ∈ T i → g i (f x) = x) : chi X = chi Y := by
  classical
  induction J using Finset.induction_on generalizing X Y T with
  | empty =>
    have hY0 : Y = ∅ := by simpa using hY
    rw [hY0] at he ⊢
    rw [show X = ∅ from eq_empty_of_forall_notMem fun x hx => he.mapsTo hx, chi_empty, chi_empty]
  | insert a J ha ih =>
    have hA : T a ⊆ Y := hY ▸ subset_biUnion_of_mem (u := T) (Finset.mem_insert_self a J)
    have hTa := hT a (Finset.mem_insert_self a J)
    have hYc : IsConstructible Y := hY ▸ IsConstructible.iUnion_finset _ hT
    set X' := X ∩ f ⁻¹' T a
    have hX' : IsConstructible X' := hf.isConstructible_preimage hX hTa
    have h1 : chi X' = chi (T a) := by
      refine chi_eq_of_bijOn hX' hTa f (g a) (hf.mono inter_subset_left)
        (hg a (Finset.mem_insert_self a J))
        ⟨fun x hx => hgf a (Finset.mem_insert_self a J) x hx.1 hx.2, fun y hy => ?_⟩
        (fun x hx => hx.2) fun y hy => ?_ <;>
        obtain ⟨x, hx, rfl⟩ := he.surjOn (hA hy) <;>
        rw [hgf a (Finset.mem_insert_self a J) x hx hy]
      exact ⟨hx, hy⟩
    have h2 : chi (X \ X') = chi (Y \ T a) := by
      refine ih (hX.diff hX') (hf.mono sdiff_subset) ⟨fun x hx => ⟨he.mapsTo hx.1,
        fun h => hx.2 ⟨hx.1, h⟩⟩, he.injOn.mono sdiff_subset, fun y hy => ?_⟩
        (T := fun i => T i \ T a)
        (fun i hi => (hT i (Finset.mem_insert_of_mem hi)).diff hTa) ?_
        (fun i hi => (hg i (Finset.mem_insert_of_mem hi)).mono sdiff_subset)
        fun i hi x hx h => hgf i (Finset.mem_insert_of_mem hi) x hx.1 h.1
      · obtain ⟨x, hx, rfl⟩ := he.surjOn hy.1
        exact ⟨x, ⟨hx, fun h => hy.2 h.2⟩, rfl⟩
      · ext y
        simp only [hY, mem_sdiff, mem_iUnion, Finset.mem_insert, exists_prop]
        refine ⟨?_, ?_⟩
        · rintro ⟨⟨i, rfl | hi, hy⟩, hna⟩
          exacts [absurd hy hna, ⟨i, hi, hy, hna⟩]
        · rintro ⟨i, hi, hy, hna⟩
          exact ⟨⟨i, Or.inr hi, hy⟩, hna⟩
    have hsplit : ∀ {υ : Type} [Fintype υ] {S A : Set (υ → ℝ)}, IsConstructible S →
        IsConstructible A → A ⊆ S → chi S = chi A + chi (S \ A) := by
      intro υ _ S A hS hA' hAS
      have h := chi_union_add_inter hA' (hS.diff hA')
      rwa [union_sdiff_cancel hAS, inter_sdiff_self, chi_empty, add_zero] at h
    rw [hsplit hX hX' inter_subset_left, hsplit hYc hTa hA, h1, h2]

end SkeinStructure.Constructible

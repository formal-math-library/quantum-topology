/-
The weights of braids are invariant.
-/
import Canon.Lemmas.Lie.Cabling.Series
import Canon.Lemmas.Lie.Cabling.Units
import Canon.Lemmas.StrandChord.LieWeight.Braid
import Canon.Lemmas.StrandChord.LieWeight.TwistedBraidRep

/-!
# Invariance of the weights of braids

If the weight of an associator and the tensor of the family are invariant, so is the weight of
the image of every braid.
-/

open scoped TensorProduct
open UniversalEnvelopingAlgebra Braid SemidirectProduct

namespace StrandChord

universe u v

variable {k : Type u} [CommRing k] [Algebra ℚ k] {g : Type v} [LieRing g] [LieAlgebra k g] {d : ℕ}
  {b : Fin d → g} (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))
  {Φ : CompletedChordAlgebra k (Fin 3)}

/-- The weight of the image of a braid is invariant. -/
theorem coeff_lieWeightSeries_left_braidRep_mem_invariantsOn (h : IsAssociator k Φ)
    (hΦ : ∀ m, PowerSeries.coeff m (CompletedChordAlgebra.lieWeightSeries k hx Φ) ∈
      invariants k g 3)
    (ht : ∀ z : g, ⁅z, ∑ a, b a ⊗ₜ[k] b a⁆ = 0) {n : ℕ} (β : BraidGroup n) (m : ℕ) :
    PowerSeries.coeff m (CompletedChordAlgebra.lieWeightSeries k hx (braidRep h n β).left.val) ∈
      invariantsOn k g (Fin n) := by
  set P : (CompletedChordAlgebra k (Fin n))ˣ → Prop := fun X => ∀ m, PowerSeries.coeff m
    (CompletedChordAlgebra.lieWeightSeries k hx X.val) ∈ invariantsOn k g (Fin n) with hP
  have hpull : ∀ (f : Fin n → Option (Fin n)) X, P X → P (pullU k f X) := by
    intro f X hX m
    rw [← val_lieWeightU, lieWeightU_pullU, val_seriesPullU, val_lieWeightU]
    exact coeff_map_pull_mem_invariantsOn k g f hX m
  have hmul : ∀ X Y, P X → P Y → P (X * Y) := fun X Y hX hY m => by
    rw [← val_lieWeightU, map_mul, Units.val_mul, val_lieWeightU, val_lieWeightU]
    exact coeff_mul_mem_invariantsOn k g hX hY m
  have hinv : ∀ X, P X → P X⁻¹ := fun X hX m => by
    rw [← val_lieWeightU, map_inv]
    exact coeff_inv_mem_invariantsOn k g hX m
  have hone : P 1 := fun m => by
    rw [Units.val_one, map_one, PowerSeries.coeff_one]
    split_ifs
    exacts [one_mem _, zero_mem _]
  let S : Subgroup
      ((CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)] Equiv.Perm (Fin n)) :=
    { carrier := {p | P p.left}
      mul_mem' := fun {p q} hp hq => hmul _ _ hp (hpull _ _ hq)
      one_mem' := hone
      inv_mem' := fun {p} hp => hpull _ _ (hinv _ hp) }
  have hgen : ∀ i,
      BraidRep.gen h.unit (CompletedChordAlgebra.rMatrix k (0 : Fin 2) 1) n i ∈ S := by
    have hA : ∀ {κ : Type} [DecidableEq κ] [Fintype κ] (f : Fin n → Option κ)
        (X : (CompletedChordAlgebra k κ)ˣ), (∀ m, PowerSeries.coeff m
          (CompletedChordAlgebra.lieWeightSeries k hx X.val) ∈ invariantsOn k g κ) →
        (inl (pullU k f X) : (CompletedChordAlgebra k (Fin n))ˣ ⋊[permAut k (Fin n)]
          Equiv.Perm (Fin n)) ∈ S := by
      intro κ _ _ f X hX m
      rw [SemidirectProduct.left_inl, ← val_lieWeightU, lieWeightU_pullU, val_seriesPullU,
        val_lieWeightU]
      exact coeff_map_pull_mem_invariantsOn k g f hX m
    intro i
    unfold BraidRep.gen
    have h3 := hA (BraidRep.cab n i.val) h.unit fun m => by
      rw [invariantsOn_fin, IsAssociator.val_unit]
      exact hΦ m
    have h2 := hA (BraidRep.pair n i.val) (CompletedChordAlgebra.rMatrix k (0 : Fin 2) 1)
      fun m => by
        rw [invariantsOn_fin, CompletedChordAlgebra.lieWeightSeries_rMatrix]
        exact coeff_expHalf_mem_invariants k g ht m
    have h1 : (inr (BraidGroup.adjSwap n i) : (CompletedChordAlgebra k (Fin n))ˣ
        ⋊[permAut k (Fin n)] Equiv.Perm (Fin n)) ∈ S := hone
    exact S.mul_mem (S.mul_mem (S.inv_mem h3) (S.mul_mem h2 h1)) h3
  have hβ : β ∈ S.comap (braidRep h n) := by
    refine (?_ : (⊤ : Subgroup (BraidGroup n)) ≤ S.comap (braidRep h n)) (Subgroup.mem_top β)
    rw [← BraidGroup.closure_range_σ, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, braidRep, braidRepOfPair_σ]
    exact hgen i
  exact hβ m

end StrandChord

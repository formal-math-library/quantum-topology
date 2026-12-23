/-
The kappa classes do not vanish in the range of stability.
-/
import Canon.Lemmas.StableMappingClass.Holed.Proofs.OneHole
import Canon.Lemmas.StableMappingClass.Kappa.ClosedInjective
import Canon.Lemmas.StableMappingClass.Kappa.CoverRelation
import Canon.Lemmas.StableMappingClass.Kappa.Stabilisation
import Canon.Lemmas.StableMappingClass.Kappa.StableFamily

/-!
# Non-vanishing of the kappa classes

Were `κₙ` zero in genus `g`, it would be zero in the genus of the triple cover as well, by
stability, and on both closed groups, as closing the disc is injective; the relation of the cover
then makes the `n`th power of the class of the twist vanish, which kills `κₙ₋₁`, or, for `n = 1`,
contradicts the value of the class on the fibre.

## Main results

* `StableMappingClass.Kappa.exists_nonvanishing_kappaFamily`.
-/

open CategoryTheory groupCohomology
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass.Kappa

/-- The class of the extension by the twist exists. -/
theorem exists_twistClass {g : ℕ} (hg : 2 ≤ g) :
    ∃ ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2,
      IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ :=
  exists_isExtensionClass (pointedAct g).rangeRestrict_surjective wordTwist_mem_center
    (not_isOfFinOrder_wordTwist hg) (ker_pointedAct (twistKernel hg))

/-- **The kappa classes** form a family on the stabilisers of the words, additive under boundary
sums and stable, which does not vanish in degree `2 n` when `6 n + 3 ≤ g`. -/
theorem exists_nonvanishing_kappaFamily :
    ∃ κ : ∀ a (j : ℕ), groupCohomology (Rep.trivial ℚ (wordStabilizer a) ℚ) (2 * (j + 1)),
      (∀ a, 2 ≤ a → ∀ j (ψ : groupCohomology (Rep.trivial ℚ (pointedGroup a) ℚ) 2)
          (K : groupCohomology (Rep.trivial ℚ (Closing.closedGroup a) ℚ) (2 * (j + 1))),
        IsExtensionClass (pointedAct a).rangeRestrict (wordTwist a) ψ →
          IsKappaIntegral (pointedProj a) ψ a (j + 1) K →
          κ a j = groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup a) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
            ((pointedProj a).comp (pointedAct a).rangeRestrict) (𝟙 _) (2 * (j + 1)) K) ∧
      (∀ a b, 2 ≤ a → 2 ≤ b → ∀ j,
        groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ) (blockSum a b) (𝟙 _)
            (2 * (j + 1)) (κ (a + b) j) =
          groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer a) ℚ)
              (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ)
              (MonoidHom.fst (wordStabilizer a) (wordStabilizer b)) (𝟙 _) (2 * (j + 1)) (κ a j) +
            groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer b) ℚ)
              (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ)
              (MonoidHom.snd (wordStabilizer a) (wordStabilizer b)) (𝟙 _) (2 * (j + 1)) (κ b j)) ∧
      (∀ a b, 2 ≤ a → 2 ≤ b → ∀ j,
        groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
            ((blockSum a b).comp (MonoidHom.inl _ _)) (𝟙 _) (2 * (j + 1)) (κ (a + b) j) =
          κ a j) ∧
      ∀ a j, 6 * (j + 1) + 3 ≤ a → κ a j ≠ 0 := by
  obtain ⟨κ, hspec, hadd, hstab⟩ := exists_kappaFamily fun h hh => twistKernel hh
  refine ⟨κ, hspec, hadd, hstab, ?_⟩
  -- a class vanishing in genus `m + 1` makes the power of the twist class vanish there
  have key : ∀ m j, 6 * (j + 1) + 3 ≤ m + 1 →
      ∀ ψ, IsExtensionClass (pointedAct (m + 1)).rangeRestrict (wordTwist (m + 1)) ψ →
        κ (m + 1) j = 0 → cupPow ψ j = 0 := fun m j hm ψ hψ h0 => by
    have hT : ∀ h, m + 1 ≤ h → Closing.TwistKernel h := fun h hh => twistKernel (by omega)
    have hG : m + 3 ≤ coverGenus m := by simp only [coverGenus]; omega
    obtain ⟨ψ', hψ'⟩ := exists_twistClass (g := coverGenus m) (by omega)
    obtain ⟨K, hK⟩ :=
      (existsUnique_closedKappa (by omega) (hT _ le_rfl) hψ (j + 1)).exists
    obtain ⟨K', hK'⟩ :=
      (existsUnique_closedKappa (by omega) (hT _ (by omega)) hψ' (j + 1)).exists
    have h0' : κ (coverGenus m) j = 0 := by
      rw [show coverGenus m = m + 1 + (2 * m + 1) by simp only [coverGenus]; omega]
      refine map_blockSum_inl_injective (b := 2 * m + 1) (by omega) ?_
      rw [map_zero, hstab _ _ (by omega) (by omega), h0]
    refine cupPow_eq_zero_of_closedKappa m (by omega) hT hψ hψ' j hK hK' ?_ ?_
    · refine map_pointedProj_injective (m := 2 * (j + 1)) (by omega) hT ?_
      rw [map_zero, ← hspec _ (by omega) j ψ K hψ hK, h0]
    · refine map_pointedProj_injective (m := 2 * (j + 1)) (by omega)
        (fun h hh => hT h (by omega)) ?_
      rw [map_zero, ← hspec _ (by omega) j ψ' K' hψ' hK', h0']
  intro a j
  induction j with
  | zero =>
    intro ha h0
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    obtain ⟨ψ, hψ⟩ := exists_twistClass (g := m + 1) (by omega)
    exact extensionClass_ne_zero (by omega) (twistKernel (by omega)) hψ (key m 0 ha ψ hψ h0)
  | succ j ih =>
    intro ha h0
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    obtain ⟨ψ, hψ⟩ := exists_twistClass (g := m + 1) (by omega)
    obtain ⟨K, hK⟩ := (existsUnique_closedKappa (by omega) (twistKernel (by omega)) hψ
        (j + 1)).exists
    refine ih (by omega) ((hspec _ (by omega) j ψ K hψ hK).trans ?_)
    exact map_closedKappa_eq_zero_of_cupPow (by omega) (twistKernel (by omega)) hψ hK
      (key m (j + 1) ha ψ hψ h0)

end StableMappingClass.Kappa

/-
The kappa classes as a stable additive family on the stabilisers of the words.
-/
import Canon.Lemmas.StableMappingClass.Kappa.Additivity
import Canon.Lemmas.StableMappingClass.Kappa.BundleTransport
import Canon.Lemmas.StableMappingClass.GroupHomology.TransferCohomology

/-!
# The family of kappa classes of the stabilisers

Pulled back to the stabilisers of the words the kappa classes of the closed groups are additive
under boundary sums, so they are stable under adding handles.  A vanishing power of the class of
the extension by the twist kills the class of one degree less.

## Main results

* `StableMappingClass.Kappa.exists_kappaFamily`: the family.
* `StableMappingClass.Kappa.map_closedKappa_eq_zero_of_cupPow`: the step down in degree.
-/

open CategoryTheory groupCohomology
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass

/-- The constant homomorphism kills the classes of positive even degree. -/
theorem map_one_eq_zero {G H : Type} [Group G] [Group H] {j : ℕ}
    (x : groupCohomology (Rep.trivial ℚ H ℚ) (2 * (j + 1))) :
    groupCohomology.map (A := Rep.trivial ℚ H ℚ) (B := Rep.trivial ℚ G ℚ) (1 : G →* H) (𝟙 _)
      (2 * (j + 1)) x = 0 := by
  induction x using groupCohomology_induction_on with
  | h z =>
  obtain ⟨z', hz', hz'x⟩ := map_π (1 : G →* H) z
  refine hz'.trans (Eq.trans ?_ (map_zero (π (Rep.trivial ℚ G ℚ) (2 * (j + 1))).hom))
  set c : ℚ := iCocycles (Rep.trivial ℚ H ℚ) (2 * (j + 1)) z fun _ => 1
  refine π_eq_of_sub_eq_d (n := 2 * j + 1) (w := z') (w' := 0) (fun _ => c) (funext fun x => ?_)
  rw [map_zero, sub_zero, inhomogeneousCochains.d_hom_apply]
  refine (hz'x x).trans ?_
  simp only [smul_eq_mul, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range fun i => (-1 : ℚ) ^ (i + 1)]
  simp_rw [pow_succ, ← Finset.sum_mul, neg_one_geom_sum]
  simp [show Even (2 * j + 1 + 1) from ⟨j + 1, by ring⟩, c, Function.comp_def]

namespace Kappa

variable {g : ℕ}

/-- The integral of the zero class is zero. -/
theorem eq_zero_of_isFibreIntegral_zero {G E : Type} [Group G] [Group E] {p : E →* G}
    {T : ∀ n, (Fin n → G) → FibreChain ℚ G E (n + 2)} {n : ℕ}
    {b : groupCohomology (Rep.trivial ℚ G ℚ) n} (h : IsTransferIntegral p T 0 b) : b = 0 :=
  IsTransferIntegral.unique h ⟨h.1, 0, 0, map_zero _, map_zero _, fun g => by
    rw [map_zero, map_zero, chainEval_zero]; rfl⟩

/-- **A vanishing power kills the class of one degree less.** -/
theorem map_closedKappa_eq_zero_of_cupPow (hg : 2 ≤ g) (hT : Closing.TwistKernel g)
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) {n : ℕ}
    {K : groupCohomology (Rep.trivial ℚ (Closing.closedGroup g) ℚ) (2 * n)}
    (hK : IsKappaIntegral (pointedProj g) ψ g n K) (h : cupPow ψ n = 0) :
    groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup g) ℚ)
      (B := Rep.trivial ℚ (wordStabilizer g) ℚ)
      ((pointedProj g).comp (pointedAct g).rangeRestrict) (𝟙 _) (2 * n) K = 0 := by
  obtain ⟨B, hB⟩ := exists_splitChains (MonoidHom.id (wordStabilizer g))
  obtain ⟨κ, hκ⟩ := (exists_splitKappa (MonoidHom.id (wordStabilizer g)) hT hψ hB).1 n
  have e := eq_map_closedKappa hg hT hK (closedAction (MonoidHom.id (wordStabilizer g))) hκ
  obtain ⟨T, -, hint⟩ := hκ
  rw [show cupPow (bundleEuler hT ψ (closedAction (MonoidHom.id (wordStabilizer g)))) n = 0 from
    (map_cupPow _ ψ n).symm.trans ((congrArg _ h).trans (map_zero _))] at hint
  exact e.symm.trans (eq_zero_of_isFibreIntegral_zero hint)

/-- The class of the extension by the twist is not zero. -/
theorem extensionClass_ne_zero (hg : 2 ≤ g) (hT : Closing.TwistKernel g)
    {ψ : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2}
    (hψ : IsExtensionClass (pointedAct g).rangeRestrict (wordTwist g) ψ) : ψ ≠ 0 := by
  rintro rfl
  obtain ⟨B, hB⟩ := exists_splitChains (MonoidHom.id (wordStabilizer g))
  obtain ⟨κ, T, hv, -⟩ := (exists_splitKappa (MonoidHom.id (wordStabilizer g)) hT hψ hB).1 0
  rw [show bundleEuler hT (0 : groupCohomology (Rep.trivial ℚ (pointedGroup g) ℚ) 2)
    (closedAction (MonoidHom.id (wordStabilizer g))) = 0 from map_zero _] at hv
  have h := hv.unique ⟨hv.1, 0, map_zero _, by rw [map_zero, chainEval_zero]⟩
  have : (2 : ℚ) ≤ g := by exact_mod_cast hg
  linarith

/-- **The family of the kappa classes of the stabilisers**, the variable `j` standing for degree
`2 (j + 1)`. -/
theorem exists_kappaFamily (hT : ∀ h, 2 ≤ h → Closing.TwistKernel h) :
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
      ∀ a b, 2 ≤ a → 2 ≤ b → ∀ j,
        groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
            ((blockSum a b).comp (MonoidHom.inl _ _)) (𝟙 _) (2 * (j + 1)) (κ (a + b) j) =
          κ a j := by
  classical
  have hex : ∀ a, 2 ≤ a → ∃ ψ : groupCohomology (Rep.trivial ℚ (pointedGroup a) ℚ) 2,
      IsExtensionClass (pointedAct a).rangeRestrict (wordTwist a) ψ := fun a ha =>
    exists_isExtensionClass (pointedAct a).rangeRestrict_surjective wordTwist_mem_center
      (not_isOfFinOrder_wordTwist ha) (ker_pointedAct (hT a ha))
  choose ψ hψ using hex
  choose K hK using fun a ha (j : ℕ) =>
    (existsUnique_closedKappa ha (hT a ha) (hψ a ha) (j + 1)).exists
  let κ : ∀ a (j : ℕ), groupCohomology (Rep.trivial ℚ (wordStabilizer a) ℚ) (2 * (j + 1)) :=
    fun a j => if ha : 2 ≤ a then groupCohomology.map (A := Rep.trivial ℚ (Closing.closedGroup a) ℚ)
      (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
      ((pointedProj a).comp (pointedAct a).rangeRestrict) (𝟙 _) (2 * (j + 1)) (K a ha j) else 0
  have hκ : ∀ a (ha : 2 ≤ a) j, κ a j = groupCohomology.map
      (A := Rep.trivial ℚ (Closing.closedGroup a) ℚ) (B := Rep.trivial ℚ (wordStabilizer a) ℚ)
      ((pointedProj a).comp (pointedAct a).rangeRestrict) (𝟙 _) (2 * (j + 1)) (K a ha j) :=
    fun a ha j => dif_pos ha
  have hadd : ∀ a b, 2 ≤ a → 2 ≤ b → ∀ j,
      groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer (a + b)) ℚ)
          (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ) (blockSum a b) (𝟙 _)
          (2 * (j + 1)) (κ (a + b) j) =
        groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer a) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ)
            (MonoidHom.fst (wordStabilizer a) (wordStabilizer b)) (𝟙 _) (2 * (j + 1)) (κ a j) +
          groupCohomology.map (A := Rep.trivial ℚ (wordStabilizer b) ℚ)
            (B := Rep.trivial ℚ (wordStabilizer a × wordStabilizer b) ℚ)
            (MonoidHom.snd (wordStabilizer a) (wordStabilizer b)) (𝟙 _) (2 * (j + 1)) (κ b j) :=
    fun a b ha hb j => by
    rw [hκ (a + b) (by omega), hκ a ha, hκ b hb]
    exact map_blockSum_closedKappa ha hb (hT a ha) (hT b hb) (hT _ (by omega)) (hψ a ha) (hψ b hb)
      (hψ _ (by omega)) j (hK a ha j) (hK b hb j) (hK _ (by omega) j)
  refine ⟨κ, fun a ha j ψ' K' hψ' hK' => ?_, fun a b ha hb j => ?_, fun a b ha hb j => ?_⟩
  · rw [hκ a ha]
    obtain rfl := hψ'.unique (hψ a ha)
    rw [(existsUnique_closedKappa ha (hT a ha) hψ' (j + 1)).unique hK' (hK a ha j)]
  · exact hadd a b ha hb j
  · refine (map_map_apply (MonoidHom.inl (wordStabilizer a) (wordStabilizer b)) (blockSum a b)
      (κ (a + b) j)).symm.trans ?_
    rw [hadd a b ha hb j, map_add, map_map_apply, map_map_apply, MonoidHom.snd_comp_inl,
      map_one_eq_zero, add_zero, MonoidHom.fst_comp_inl]
    exact ConcreteCategory.congr_hom
      (groupCohomology.map_id (B := Rep.trivial ℚ (wordStabilizer a) ℚ) (2 * (j + 1))) _

end Kappa

end StableMappingClass

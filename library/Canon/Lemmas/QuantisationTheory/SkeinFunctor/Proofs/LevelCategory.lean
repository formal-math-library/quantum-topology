/-
Blanchet's category of SU(N) at level K as the category of the skein modular functor.
-/
import Canon.Homfly.GraphBasis.Proofs.Category.Modular
import Canon.Homfly.SUNSkein.Proofs
import Canon.Lemmas.QuantisationTheory.SkeinFunctor.LevelColours
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.ModularRelations
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.TensorCat.TensorWord

/-!
# The category of the colours of the skein modular functor

At the parameters of level `K` the completion of `H^{N,K}` is modular and the colours of the
labels are its simple objects.  So the invariants of a word of one colour and of two are counted
by the unit and by duality, and the columns of the S-matrix tell the labels apart.

## Main results

* `QuantisationTheory.SkeinFunctor.isModular_levelTwist`: modularity.
* `QuantisationTheory.SkeinFunctor.exists_simpleClassEquiv_levelColour`: the simple objects.
* `QuantisationTheory.SkeinFunctor.finrank_unit_levelColour`,
  `QuantisationTheory.SkeinFunctor.finrank_unit_levelColour_pair`: the invariants of short words.
* `QuantisationTheory.SkeinFunctor.exists_loopRatio_ne`: the S-matrix separates the labels.
-/

open CategoryTheory MonoidalCategory FarTopology.ConformalBlocks Homfly
open ModularFunctor (LabelSet)
open TensorCat (tensorWord)
open scoped Matrix

noncomputable section

namespace QuantisationTheory.SkeinFunctor

variable {N K : ℕ}

/-- The completed category at the parameters of level `K`. -/
abbrev LevelCategory (N K : ℕ) :=
  TensorCat.additiveCompletion (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))

/-- The twist of the completed category at level `K`. -/
abbrev levelTwist (N K : ℕ) : 𝟭 (LevelCategory N K) ≅ 𝟭 (LevelCategory N K) :=
  TensorCat.additiveTwist (SUNSkeinCategory.twist (levelFraming N K) (levelParameter N K))

/-- The parameters of level `K` in the form asked for by the theorems on `H^{N,K}`. -/
theorem levelFraming_spec (hN : 2 ≤ N) (K : ℕ) :
    IsPrimitiveRoot (levelFraming N K : ℂ) (2 * N * (N + K)) ∧
      levelParameter N K = (levelFraming N K ^ N)⁻¹ :=
  ⟨IsPrimitiveRoot.coe_units_iff.2 (isPrimitiveRoot_levelFraming hN K).1,
    (inv_eq_iff_eq_inv.2 (isPrimitiveRoot_levelFraming hN K).2).symm⟩

/-- **The completed category at level `K` is modular.** -/
theorem isModular_levelTwist (hN : 2 ≤ N) (hK : 1 ≤ K) :
    TensorCat.IsModular ℂ (levelTwist N K) :=
  (SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein hN hK _ _
    (levelFraming_spec hN K).1 (levelFraming_spec hN K).2).1

/-- **The colours list the simple objects.** -/
theorem exists_simpleClassEquiv_levelColour (hN : 2 ≤ N) (hK : 1 ≤ K) :
    ∃ e : LevelLabel hN K ≃ TensorCat.SimpleClass (LevelCategory N K),
      ∀ a, Nonempty ((e a).out ≅ levelColour a) := by
  obtain ⟨-, e, he⟩ := SkeinStructure.GraphBasis.isModular_additiveCompletion_sunSkein (k := ℂ)
    hN hK _ _ (levelFraming_spec hN K).1 (levelFraming_spec hN K).2
  exact ⟨(Equiv.ofBijective _ LevelLabel.bijective_toAdmissible).trans e,
    fun a => he ⟨a.diagram, a.diagram_admissible⟩⟩

/-- The colour of the trivial label is the unit. -/
theorem nonempty_levelColour_one_iso_unit {hN : 2 ≤ N} (hK : 1 ≤ K) :
    Nonempty (levelColour (LabelSet.one : LevelLabel hN K) ≅ 𝟙_ (LevelCategory N K)) := by
  obtain ⟨hx, hxs⟩ := isPrimitiveRoot_levelFraming hN K
  have hs : IsPrimitiveRoot (levelParameter N K) (2 * (N + K)) := by
    rw [← inv_inv (levelParameter N K), ← hxs]
    exact (hx.pow (Nat.mul_pos (by omega) (by omega)) (by ring)).inv
  obtain ⟨-, -, -, -, -, ⟨i⟩, -, -⟩ := sunSkeinCategory_modular_proved N K hN hK _ _ hs hxs hx
  rw [← LevelLabel.diagram_one_eq_bot (hN := hN) (K := K)] at i
  exact ⟨(TensorCat.additiveCompletion.embedding
    (SUNSkeinCategory ℂ N (levelFraming N K) (levelParameter N K))).mapIso i⟩

open Classical in
/-- **The morphisms between two colours** are a line for one label and zero for two. -/
theorem finrank_hom_levelColour {hN : 2 ≤ N} (hK : 1 ≤ K) (a b : LevelLabel hN K) :
    Module.finrank ℂ (levelColour a ⟶ levelColour b) = if a = b then 1 else 0 := by
  have := (isModular_levelTwist hN hK).1.1
  obtain ⟨e, he⟩ := exists_simpleClassEquiv_levelColour hN hK
  rw [← (Linear.homCongr ℂ (he a).some (he b).some).finrank_eq,
    TensorCat.SimpleClass.finrank_hom_out ℂ (fun X _ f =>
      let ⟨c, hc⟩ := TensorCat.exists_smul_id_eq
        (TensorCat.IsLocallyFinite.bijective_algebraMap_end ℂ X) f
      ⟨c, hc.symm⟩)]
  exact if_congr e.injective.eq_iff rfl rfl

open Classical in
/-- The invariants of a word of one colour. -/
theorem finrank_unit_levelColour {hN : 2 ≤ N} (hK : 1 ≤ K) (a : LevelLabel hN K) :
    Module.finrank ℂ (𝟙_ (LevelCategory N K) ⟶ tensorWord [levelColour a]) =
      if a = LabelSet.one then 1 else 0 := by
  obtain ⟨u⟩ := nonempty_levelColour_one_iso_unit (hN := hN) hK
  exact (Linear.homCongr ℂ u.symm (ρ_ (levelColour a))).finrank_eq.trans
    ((finrank_hom_levelColour hK _ a).trans (if_congr eq_comm rfl rfl))

open Classical in
/-- The invariants of a word of two colours. -/
theorem finrank_unit_levelColour_pair {hN : 2 ≤ N} (hK : 1 ≤ K) (a b : LevelLabel hN K) :
    Module.finrank ℂ (𝟙_ (LevelCategory N K) ⟶ tensorWord [levelColour a, levelColour b]) =
      if a = LabelSet.dual b then 1 else 0 := by
  have := (isModular_levelTwist hN hK).1.1
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := LevelCategory N K)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := LevelCategory N K)
  obtain ⟨d⟩ := nonempty_levelColour_iso_dual (hN := hN) hK (LabelSet.dual a)
  rw [LabelSet.dual_dual] at d
  let E : ((levelColour a)ᘁ ⊗ 𝟙_ (LevelCategory N K) ⟶ levelColour b) ≃ₗ[ℂ]
      (𝟙_ (LevelCategory N K) ⟶ levelColour a ⊗ levelColour b) :=
    { tensorLeftHomEquiv (𝟙_ (LevelCategory N K)) (levelColour a) ((levelColour a)ᘁ)
        (levelColour b) with
      map_add' := fun f g => by
        simp [tensorLeftHomEquiv, MonoidalPreadditive.whiskerLeft_add, Preadditive.comp_add]
      map_smul' := fun c f => by
        simp [tensorLeftHomEquiv, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] }
  refine (Linear.homCongr ℂ (Iso.refl _)
    (whiskerLeftIso (levelColour a) (ρ_ (levelColour b)))).finrank_eq.trans ?_
  rw [← E.finrank_eq,
    (Linear.homCongr ℂ (ρ_ _ ≪≫ d.symm) (Iso.refl (levelColour b))).finrank_eq,
    finrank_hom_levelColour hK]
  exact if_congr ⟨fun h => by rw [← h, LabelSet.dual_dual],
    fun h => by rw [h, LabelSet.dual_dual]⟩ rfl rfl

/-- **The S-matrix separates the labels**: two labels with the same ratios `s(·, b) / d(·)` for
all labels `b` are equal. -/
theorem exists_loopRatio_ne {hN : 2 ≤ N} (hK : 1 ≤ K) {a a' : LevelLabel hN K} (h : a ≠ a') :
    ∃ b : LevelLabel hN K,
      TensorCat.endScalar ℂ
          (TensorCat.sPairing (levelTwist N K) (levelColour a) (levelColour b)) /
        TensorCat.ribbonScalarDim ℂ (levelTwist N K) (levelColour a) ≠
      TensorCat.endScalar ℂ
          (TensorCat.sPairing (levelTwist N K) (levelColour a') (levelColour b)) /
        TensorCat.ribbonScalarDim ℂ (levelTwist N K) (levelColour a') := by
  by_contra! hall
  have hmod := isModular_levelTwist hN hK
  have := hmod.1.1
  let _ := @Fintype.ofFinite _ hmod.2.1
  obtain ⟨e, he⟩ := exists_simpleClassEquiv_levelColour hN hK
  have hcol : ∀ c b, TensorCat.sMatrix ℂ (levelTwist N K) (e b) (e c) =
      TensorCat.endScalar ℂ
        (TensorCat.sPairing (levelTwist N K) (levelColour c) (levelColour b)) := fun c b => by
    rw [TensorCat.sMatrix_symm]
    exact congrArg (TensorCat.endScalar ℂ) (TensorCat.sPairing_congr _ (he c).some (he b).some)
  classical
  set M := TensorCat.sMatrix ℂ (levelTwist N K)
  set d := fun c : LevelLabel hN K => TensorCat.ribbonScalarDim ℂ (levelTwist N K) (levelColour c)
  have hd : ∀ c, d c ≠ 0 := fun c => by
    have : Simple (levelColour c) := Simple.of_iso (he c).some.symm
    exact TensorCat.ribbonScalarDim_ne_zero ℂ (levelTwist N K) (levelColour c)
  have hprop : M *ᵥ (Pi.single (e a) (d a)⁻¹ - Pi.single (e a') (d a')⁻¹) = 0 := funext fun i => by
    obtain ⟨b, rfl⟩ := e.surjective i
    rw [Matrix.mulVec_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
    simp only [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, M, hcol]
    exact hall b
  have h0 := congrFun (Matrix.eq_zero_of_mulVec_eq_zero (hmod.isUnit_det_sMatrix ℂ).ne_zero hprop)
    (e a)
  simp [e.injective.eq_iff, h, hd] at h0

end QuantisationTheory.SkeinFunctor

end

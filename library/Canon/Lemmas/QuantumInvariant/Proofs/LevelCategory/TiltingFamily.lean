/-
Coloured closed braids in the quotient of the tilting modules at a level.
-/
import Canon.Bridge.Proofs.Export.Invariant.LevelColour
import Canon.Bridge.Proofs.Export.Invariant.SplitSetting
import Canon.Lemmas.Braid.StrandReverse
import Canon.Lemmas.Links3.Proofs.Braid.LineLabels
import Canon.Lemmas.ReshetikhinTuraev.ColouredTraceIso
import Canon.Lemmas.ReshetikhinTuraev.TrivialStrand

/-!
# Coloured closed braids in the quotient of the tilting modules at a level

The Weyl modules of the weights of a level are the simple objects of the quotient of the tilting
modules by negligible morphisms.  The invariant of a closed braid coloured by them is the value, at
the root of the level, of the state sum over rational functions.

## Main results

* `Published3.LevelCategory.isSplittingFamily_weylClass`: the simple objects.
* `Published3.LevelCategory.endScalar_colouredTrace_weylClass`: the coloured closed braids.
-/

noncomputable section

open CategoryTheory MonoidalCategory QuantumGroup QuantumInvariant WRT.Lie
open Canon (NegligibleQuotient RibbonCategory)
open Canon.LusztigSpecialisation
open Canon.BraidLine (top)
open Canon.CableFormula (natLetters)
open ReshetikhinTuraev (Component)

namespace Published3.LevelCategory

/-- The components of the strands at the two ends of a word, read from its other end, agree. -/
theorem top_ofFn_mk {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    top (List.ofFn (Component.mk w)) (natLetters w.reverse) = List.ofFn (Component.mk w) := by
  refine (Links.LineLabels.top_ofFn (Component.mk w) w.reverse).trans ?_
  have h : Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w.reverse)) =
      Braid.strandPerm w := by
    rw [← inv_inv (Braid.BraidGroup.toPerm n _), ← Braid.strandPerm_eq_toPerm_inv,
      Braid.strandPerm_reverse, inv_inv]
  rw [h]
  exact congrArg List.ofFn (funext fun a => Component.mk_strandPerm w a)

section Weights

variable {I : Type} {D : Canon.CartanDatum I} {ζ : ℂˣ} {Λ : AddSubgroup (I → ℤ)}

/-- The weights of an indecomposable tilting module lie in one coset of the root lattice. -/
theorem mem_iff_of_weightSpace_ne_bot (hΛ : ∀ i, D.weightLattice.root i ∈ Λ)
    {X : Canon.FinDimModule ℂ (Canon.LusztigSpecialisation D ζ)} {n : I → ℕ}
    (hX : IsHighestWeightTilting D ζ X n) {μ : I → ℤ} (hμ : weightSpace D ζ X μ ≠ ⊥) :
    μ ∈ Λ ↔ (fun i => (n i : ℤ)) ∈ Λ := by
  obtain ⟨x, -, hx⟩ := hX.2.2.2.2 μ hμ
  have h : D.weightLattice.rootHom x ∈ Λ := by
    rw [Canon.RootDatum.rootHom, Finsupp.linearCombination_apply]
    exact sum_mem fun i _ => zsmul_mem (hΛ i) _
  rw [hx]
  exact (Λ.add_mem_cancel_right h).symm

/-- A nonzero homomorphism from an indecomposable tilting module to a module with weights in a
lattice that contains the roots has its highest weight in the lattice. -/
theorem mem_of_hom_ne_zero (hΛ : ∀ i, D.weightLattice.root i ∈ Λ)
    {X Y : (tiltingModules D ζ).FullSubcategory} {n : I → ℕ}
    (hX : IsHighestWeightTilting D ζ X.obj n) (hY : weightsIn D ζ (Λ : Set (I → ℤ)) Y)
    {f : X ⟶ Y} (hf : f ≠ 0) : (fun i => (n i : ℤ)) ∈ Λ := by
  by_contra hn
  refine hf (ObjectProperty.hom_ext _ (Canon.FinDimModule.hom_ext (FGModuleCat.hom_ext ?_)))
  refine ext_weight X.property.1 fun μ v hv => ?_
  by_contra hne
  have hμ : weightSpace D ζ X.obj μ ≠ ⊥ := (Submodule.ne_bot_iff _).2
    ⟨v, hv, fun h0 => hne (by rw [h0, map_zero, map_zero])⟩
  exact hn ((mem_iff_of_weightSpace_ne_bot hΛ hX hμ).1 (hY μ ((Submodule.ne_bot_iff _).2
    ⟨_, hom_mem_weightSpace f.hom hv, hne⟩)))

end Weights

section Model

attribute [local instance] Canon.DualClosed.rightRigidCategory
attribute [local instance 2000] Canon.RibbonCategory.pivotalCategory

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}

variable (C k) in
/-- The parameter `exp (π i / ℓ)` of the quantum group at the level `k`. -/
abbrev parameter : ℂˣ :=
  C.toOther.levelRoot (C.toOther.shiftedLevel k) ^ C.toOther.weightDenominator

omit [DecidableEq I] in
/-- The shifted level is not zero. -/
theorem shiftedLevel_ne_zero (hC : C.IsSimple) (k : ℕ) : C.toOther.shiftedLevel k ≠ 0 :=
  (Nat.mul_pos (C.isFiniteType_toOther hC.1).lacingNumber_mem.1 (Nat.succ_pos _)).ne'

/-- The Weyl module of a weight of the level, as a tilting module. -/
def weylTilting (hC : C.IsSimple) (a : {a // a ∈ C.toOther.alcoveWeights k}) :
    (tiltingModules C.toOther (parameter C k)).FullSubcategory :=
  have hD := C.isNormalisedSimple_toOther hC
  ⟨weylModuleObject C.toOther _ hD.1.1 a.1, isTypeOne_weylModule C.toOther _ a.1,
    (isSimpleModule_weylModule_levelRoot hD (shiftedLevel_ne_zero hC k)
      ((hD.mem_alcoveWeights_iff k a.1).1 a.2)).2.1⟩

omit [DecidableEq I] in
/-- It is indecomposable, with this weight as its highest weight. -/
theorem isHighestWeightTilting_weylTilting (hC : C.IsSimple)
    (a : {a // a ∈ C.toOther.alcoveWeights k}) :
    IsHighestWeightTilting C.toOther (parameter C k) (weylTilting hC a).obj a.1 :=
  have hD := C.isNormalisedSimple_toOther hC
  (isSimpleModule_weylModule_levelRoot hD (shiftedLevel_ne_zero hC k)
    ((hD.mem_alcoveWeights_iff k a.1).1 a.2)).2

variable [(tiltingModules C.toOther (parameter C k)).IsMonoidal]
  [Canon.IsClosedUnderRightDuals (tiltingModules C.toOther (parameter C k))]
  [BraidedCategory (tiltingModules C.toOther (parameter C k)).FullSubcategory]
  [RibbonCategory (tiltingModules C.toOther (parameter C k)).FullSubcategory]

/-- The class of the Weyl module of a weight of the level. -/
abbrev weylClass (hC : C.IsSimple) (a : {a // a ∈ C.toOther.alcoveWeights k}) :
    NegligibleQuotient (tiltingModules C.toOther (parameter C k)).FullSubcategory :=
  (NegligibleQuotient.functor _).obj (weylTilting hC a)

variable (hC : C.IsSimple)
  (hβ : ∀ w : List I, C.toOther.IsLongestWord w →
    ∀ X Y : (tiltingModules C.toOther (parameter C k)).FullSubcategory,
      IsRMatrixCommutor C.toOther (parameter C k) (C.toOther.levelRoot (C.toOther.shiftedLevel k))
        w X.obj Y.obj (β_ X Y).hom.hom.hom.hom.hom)
  (hθ : ∀ w : List I, C.toOther.IsLongestWord w →
    ∀ X : (tiltingModules C.toOther (parameter C k)).FullSubcategory,
      IsInverseRibbonAction C.toOther (parameter C k)
        (C.toOther.levelRoot (C.toOther.shiftedLevel k)) w X.obj
        (RibbonCategory.twist X).hom.hom.hom.hom.hom)

omit [DecidableEq I] in
/-- The class of the Weyl module of weight zero is the unit object. -/
theorem nonempty_weylClass_iso_unit (a : {a // a ∈ C.toOther.alcoveWeights k}) (ha : a.1 = 0) :
    Nonempty (weylClass hC a ≅ 𝟙_ _) := by
  obtain ⟨a, ha'⟩ := a
  subst ha
  have hk : ℂ ≃ₗ[ℂ] (𝟙_ (Canon.FinDimModule ℂ
    (Canon.LusztigSpecialisation C.toOther (parameter C k)))) := LinearEquiv.refl ℂ ℂ
  exact ⟨((NegligibleQuotient.functor _).mapIso
    (isoOfLinearEquiv (equivWeylZero hk unit_smul))).symm⟩

include hβ hθ

omit [DecidableEq I] in
/-- The classes of the Weyl modules of the weights of the level split the quotient. -/
theorem isSplittingFamily_weylClass : Canon.IsSplittingFamily ℂ (weylClass (k := k) hC) := by
  have hD := C.isNormalisedSimple_toOther hC
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  exact (isSplittingFamily_levelRoot (ℓ := C.toOther.shiftedLevel k) hD (Dvd.intro _ rfl)
    (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) hword (hβ word hword) (hθ word hword)
    (fun a => weylTilting hC ⟨a.1, (hD.mem_alcoveWeights_iff k a.1).2 a.2⟩)
    fun _ => isHighestWeightTilting_weylTilting hC _).of_equiv_iso
      (Equiv.subtypeEquivRight (hD.mem_alcoveWeights_iff k)) fun _ => Iso.refl _

include hC in
omit [DecidableEq I] in
/-- The quotient has finite direct sums. -/
theorem hasFiniteBiproducts_quotient : Limits.HasFiniteBiproducts
    (NegligibleQuotient (tiltingModules C.toOther (parameter C k)).FullSubcategory) := by
  have hD := C.isNormalisedSimple_toOther hC
  obtain ⟨word, hword⟩ := hD.1.1.exists_isLongestWord
  obtain ⟨_, _, _, -⟩ := exists_isModularCategory_levelQuotient (D := C.toOther) hD
    (κ := k + C.toOther.dualCoxeterNumber) (Nat.le_add_left _ _)
    (s := C.toOther.levelRoot (C.toOther.shiftedLevel k)) rfl rfl hword (hβ word hword)
    (hθ word hword)
  exact Limits.HasFiniteBiproducts.of_hasFiniteProducts

/-- **The invariant of a closed braid coloured by Weyl modules** of the level is the state sum of
this colouring, evaluated at the root of the level. -/
theorem endScalar_colouredTrace_weylClass
    {N : ℕ} {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)} {col : Fin N → I → ℤ} {w₀ : List I}
    (hmod : IsLevelValue.IsModule C k ρ col w₀) [Limits.HasBiproduct (weylClass (k := k) hC)]
    {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (G : Component w → {a // a ∈ C.toOther.alcoveWeights k}) :
    TensorCat.endScalar ℂ (ReshetikhinTuraev.braidClosureValue.colouredTrace
        (TensorCat.otherTwist _) (weylClass hC) w G) =
      RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
        (IsLinkValue.braidValue C ratParam ρ col (braiding C ratParam ρ ρ w₀) w fun c μ =>
          if (-C.weightWord w₀ fun i => ((G c).1 i : ℤ)) = μ then 1 else 0) := by
  classical
  have hD := C.isNormalisedSimple_toOther hC
  have hfin := hD.1.1
  obtain ⟨hρ, hw₀, hlev⟩ := hmod
  -- the state sum is a coloured number at the parameter of the level
  have hx := (isColouredInvariant_eval_braidValue hρ hw₀ hC.2.2 w (C.toOther.shiftedLevelRoot k)
    (fun c => (G c).1) fun c =>
      hlev ((Export.neg_weightWord_mem_levelWeights_iff hC hw₀ k _).2 (G c).2)).2
  have hr : C.toOther.rMatrixRoot (C.toOther.shiftedLevelRoot k) =
      C.toOther.levelRoot (C.toOther.shiftedLevel k) :=
    hfin.rMatrixRoot_kirbyLevelRoot _
  have hζ : C.toOther.quantumParameter (C.toOther.shiftedLevelRoot k) = parameter C k := by
    rw [← hfin.rMatrixRoot_pow, hr]
  rw [← Export.param_eq_shiftedLevelRoot hC, hr, hζ] at hx
  -- the quotient is a semisimple spherical category
  obtain ⟨word, hword⟩ := hfin.exists_isLongestWord
  obtain ⟨_, _, _, _, _, R, hmod, _⟩ :=
    exists_isModularCategory_levelQuotient (D := C.toOther) hD
      (κ := k + C.toOther.dualCoxeterNumber) (Nat.le_add_left _ _)
      (s := C.toOther.levelRoot (C.toOther.shiftedLevel k)) rfl rfl hword (hβ word hword)
      (hθ word hword)
  let Q := NegligibleQuotient (tiltingModules C.toOther (parameter C k)).FullSubcategory
  let : Abelian Q := {}
  let : RigidCategory Q := { R with }
  have hsph : Canon.IsAdditiveSpherical ℂ
      (tiltingModules C.toOther (parameter C k)).FullSubcategory := by
    rw [show (RibbonCategory.pivotalCategory :
        Canon.PivotalCategory (tiltingModules C.toOther (parameter C k)).FullSubcategory) = _ from
      pivotalCategory_eq_of_isInverseRibbonAction hfin hword rfl (hβ word hword) (hθ word hword)]
    exact tiltingModules_isAdditiveSpherical (k := ℂ) (ζ := parameter C k) hfin
  have : Canon.HasScalarEnd_o ℂ
      (𝟙_ (tiltingModules C.toOther (parameter C k)).FullSubcategory) := ⟨hsph.unit_bijective⟩
  have : Canon.IsFiniteSemisimpleSpherical ℂ Q :=
    NegligibleQuotient.isFiniteSemisimpleSpherical_of_isSplittingFamily
      (isSplittingFamily_weylClass hC hβ hθ)
  -- the coloured number is the trace of the word on the line of the colours, here and in `Q`
  have htop := top_ofFn_mk w
  have hline := (hx.eq_endScalar_catTrace (X := fun c => weylTilting hC (G c)) hfin
    (hβ word hword) (hθ word hword) htop).trans
      (Canon.BraidLine.endScalar_catTrace_act_map (k := ℂ)
        (NegligibleQuotient.isRibbonFunctor_functor
          (T := (tiltingModules C.toOther (parameter C k)).FullSubcategory)) _ htop).symm
  rw [hline]
  obtain _ | n := n
  · obtain rfl : w = [] := List.eq_nil_iff_forall_not_mem.2 fun x => x.1.elim0
    rw [ReshetikhinTuraev.endScalar_eq_other]
    refine congrArg (fun f =>
      Canon.endScalar ℂ (TensorCat.ribbonTrace (TensorCat.otherTwist Q) f)) ?_
    have h1 : Braid.BraidGroup.mk 0 (FreeGroup.mk []) = 1 := map_one _
    rw [h1, map_one]
    rfl
  · have := hasFiniteBiproducts_quotient hC hβ hθ
    rw [ReshetikhinTuraev.colouredTrace_congr_of_iso _ _ (fun c => weylClass hC (G c)) w G id
        fun _ => Iso.refl _,
      Export.endScalar_colouredTrace_eq_lineTrace (fun c => weylClass hC (G c)) w id
        (ReshetikhinTuraev.Component.mk w) (fun _ => rfl) htop,
      Canon.BraidLine.lineTrace_eq htop, Canon.BraidLine.closedTrace,
      Canon.StateSum.traceScalar_apply]

/-- The dimension of the class of a Weyl module is its quantum dimension, evaluated at the root of
the level. -/
theorem ribbonScalarDim_weylClass {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ C.index) (RootDatum.rootLattice C) →ₐ[RatFunc ℂ]
      Matrix (Fin N) (Fin N) (RatFunc ℂ)} {col : Fin N → I → ℤ} {w₀ : List I}
    (hmod : IsLevelValue.IsModule C k ρ col w₀) (a : {a // a ∈ C.toOther.alcoveWeights k}) :
    TensorCat.ribbonScalarDim ℂ (TensorCat.otherTwist _) (weylClass hC a) =
      RatFunc.eval (RingHom.id ℂ) (IsLevelValue.param C k)
        (IsStrongKirbyLevel.quantumDim C ratParam ρ col
          (-C.weightWord w₀ fun i => (a.1 i : ℤ))) := by
  have := hasFiniteBiproducts_quotient hC hβ hθ
  have h := endScalar_colouredTrace_weylClass hC hβ hθ hmod ([] : List (Fin (1 - 1) × Bool))
    fun _ => a
  rw [ReshetikhinTuraev.colouredTrace_trivialStrand _ _ (TensorCat.isRibbon_otherTwist _).1] at h
  rw [quantumDim_eq_braidValue_nil C ratParam ρ (braiding C ratParam ρ ρ w₀)]
  exact h

end Model

end Published3.LevelCategory

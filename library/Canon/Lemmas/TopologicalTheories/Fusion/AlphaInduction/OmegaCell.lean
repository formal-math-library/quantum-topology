/-
The associativity cells of alpha induction as a monoidal homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.JoinModification
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaNatural
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.BraidingSquare
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.Law
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.Natural
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Pairing
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.TidyAssociator

/-!
# The associativity cells of alpha induction

Joining three commutes with the comparisons and is natural in the point, so it is a module
modification: the associativity cell of alpha induction.

* `FarTopology.Fusion.joinAssocModIso`: the modification.
* `FarTopology.Fusion.assocCellAt`: the cell.
* `FarTopology.Fusion.reads_assocCellAt`: it reads as joining three.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

open ModuleTwoCategory (regular)

section Plain

/-- Merged legs, and a cell mapped with a unit in front. -/
theorem core_mapJoinLegs {C D : Type*} [Bicategory C] [Bicategory D] (G : C ⥤ᵖ D)
    {a b c d e : C} {p : a ⟶ b} {q : b ⟶ c} {r : c ⟶ d} {u : a ⟶ e} {v : e ⟶ d}
    (j : p ≫ q ≫ r ≅ u ≫ v) :
    (((G.mapComp p (q ≫ r)).hom ≫ 𝟙 (G.map p) ▷ G.map (q ≫ r) ≫
        G.map p ◁ (G.mapComp q r).hom) ≫
        ((G.mapComp₃ p q r).symm ≪≫ G.map₂Iso j ≪≫ G.mapComp u v).hom) ≫
      (G.mapComp (𝟙 a) (u ≫ v) ≪≫ readComp (G.mapId a) (G.mapComp u v) ≪≫ λ_ _).inv =
      G.map₂ (j ≪≫ (λ_ (u ≫ v)).symm).hom := by
  rw [Iso.comp_inv_eq]
  simp only [readComp, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom, PrelaxFunctor.map₂_comp, Pseudofunctor.mapComp₃,
    Iso.trans_inv, whiskerLeftIso_inv, id_whiskerRight, Category.id_comp, Category.assoc]
  have h : G.map₂ (λ_ (u ≫ v)).inv ≫ (G.mapComp (𝟙 a) (u ≫ v)).hom ≫
      (G.mapId a).hom ▷ G.map (u ≫ v) = (λ_ (G.map (u ≫ v))).inv := by
    rw [← cancel_epi (G.map₂ (λ_ (u ≫ v)).hom), ← PrelaxFunctor.map₂_comp_assoc,
      Iso.hom_inv_id, G.map₂_left_unitor]
    simp
  rw [reassoc_of% h, leftUnitor_naturality, Iso.inv_hom_id_assoc]
  simp

/-- Identities on the legs of two pasted squares drop out. -/
theorem core_idLegs {D : Type*} [Bicategory D] {a b c : D} {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c}
    (n : f ≫ g ⟶ h) : (𝟙 (f ≫ g) ≫ 𝟙 f ▷ g ≫ f ◁ 𝟙 g) ≫ n = n := by
  simp

/-- A cell with units, read along equal ends, is the cell without. -/
theorem core_reads_tidy {C D : Type*} [Bicategory C] [Bicategory D] (G : C ⥤ᵖ D)
    {o₁ o₂ : C} {b c d : D} {r r₀ : o₁ ⟶ o₂} {N p p₀ : G.obj o₁ ⟶ b} {q q₀ : b ⟶ c}
    {f : c ⟶ d} {R : G.obj o₁ ⟶ G.obj o₂} {s s₀ : G.obj o₂ ⟶ d} (ρ₁ : N ≅ p) (ρ₂ : R ≅ G.map r)
    (ep : p = p₀) (eq : q = q₀) (er : r = r₀) (es : s = s₀)
    (Γ : p ≫ q ≫ f ≅ 𝟙 (G.obj o₁) ≫ G.map r ≫ s) (κ : p₀ ≫ q₀ ≫ f ≅ G.map r₀ ≫ s₀)
    (hΓ : Γ.hom ≍ (κ ≪≫ (λ_ (G.map r₀ ≫ s₀)).symm).hom) :
    Reads (whiskerRightIso ρ₁ _ ≪≫ Γ ≪≫
        (readComp (Iso.refl (𝟙 (G.obj o₁))) (readComp ρ₂ (Iso.refl s))).symm).hom
      (readComp (ρ₁ ≪≫ eqToIso ep) (readComp (eqToIso eq) (Iso.refl f)))
      (readComp (Iso.refl (𝟙 (G.obj o₁)))
          (readComp (ρ₂ ≪≫ G.map₂Iso (eqToIso er)) (eqToIso es)) ≪≫ λ_ _)
      κ.hom := by
  subst ep eq er es
  have h : ρ₂ ≪≫ G.map₂Iso (eqToIso rfl : r ≅ r) = ρ₂ :=
    Iso.ext ((congrArg (ρ₂.hom ≫ ·) (G.map₂_id r)).trans (Category.comp_id _))
  rw [h]
  simp [Reads, readComp, eq_of_heq hΓ]

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  (A : ModuleTwoCategory MC M)

/-- Merged legs, and a cell acted on with a unit in front. -/
theorem core_actJoinLegs (c : C) {o₁ o₂ o₃ o₄ o₅ : M} {p : o₁ ⟶ o₂} {q : o₂ ⟶ o₃}
    {r : o₃ ⟶ o₄} {u : o₁ ⟶ o₅} {v : o₅ ⟶ o₄} (j : p ≫ q ≫ r ≅ u ≫ v) :
    (((A.mergeRight c p (q ≫ r)).inv ≫ 𝟙 (A.actHom (𝟙 c) p) ▷ A.actHom (𝟙 c) (q ≫ r) ≫
        A.actHom (𝟙 c) p ◁ (A.mergeRight c q r).inv) ≫
        (((A.actBy c).mapComp₃ p q r).symm ≪≫ (A.actBy c).map₂Iso j ≪≫
          (A.actBy c).mapComp u v).hom) ≫
      ((A.mergeRight c (𝟙 o₁) (u ≫ v)).symm ≪≫
        readComp (A.actIdIso c o₁) (A.mergeRight c u v).symm ≪≫ λ_ _).inv =
      A.act.map₂ (f := 𝟙 c ×ₘ (p ≫ q ≫ r)) (g := 𝟙 c ×ₘ (𝟙 o₁ ≫ u ≫ v))
        (𝟙 (𝟙 c) ×ₘ (j ≪≫ (λ_ (u ≫ v)).symm).hom) := by
  have e : A.actIdIso c o₁ = (A.actBy c).mapId o₁ := Iso.ext (actBy_mapId A c o₁).symm
  rw [← ModuleTwoCategory.actBy_mapComp, ← ModuleTwoCategory.actBy_mapComp,
    ← ModuleTwoCategory.actBy_mapComp, ← ModuleTwoCategory.actBy_mapComp, e]
  exact core_mapJoinLegs (A.actBy c) j

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  {x y z : B}
  (P : algPairing (μ := μ) (η := η) H x y)
  (Q : algPairing (μ := μ) (η := η) H (MB.tensorObj x y) z)
  (R : algPairing (μ := μ) (η := η) H y z)
  (S : algPairing (μ := μ) (η := η) H x (MB.tensorObj y z))
  (hP : P.trans = pairTrans (algModule MB μ η) x y)
  (hQ : Q.trans = pairTrans (algModule MB μ η) (MB.tensorObj x y) z)
  (hR : R.trans = pairTrans (algModule MB μ η) y z)
  (hS : S.trans = pairTrans (algModule MB μ η) x (MB.tensorObj y z))
  (cP : ∀ c m, (P.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c x y m).hom)
  (cQ : ∀ c m, (Q.comparison c m).hom ≍
    (pairComparison (algModule MB μ η) H c (MB.tensorObj x y) z m).hom)
  (cR : ∀ c m, (R.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c y z m).hom)
  (cS : ∀ c m, (S.comparison c m).hom ≍
    (pairComparison (algModule MB μ η) H c x (MB.tensorObj y z) m).hom)

/-- The base equation of joining three. -/
abbrev JoinBaseLaw {β : Braiding MB.toTensorAssociator} (H : Hexagonators β) (x y z : B) :
    Prop :=
  ∀ c : B, LegsComm (baseSource H c x y z) (baseTarget H c x y z) (baseActJoin c x y z)
    (joinCell (regular MB) x y z c).hom

/-- Joining three with a unit in front. -/
abbrev joinAssocComponent (x y z : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :=
  joinCell (algModule MB μ η) x y z m ≪≫ (λ_ _).symm

set_option maxHeartbeats 400000 in
-- The squares are compared with the plain ones up to unfolding the module transformations.
/-- **Joining three as a module modification.** -/
def joinAssocModIso (hbase : JoinBaseLaw H x y z) :
    preTransformation (algActFunctor H z) P ≫ (Q ≫ algActHom H (MB.assocApp x y z)) ≅
      (assocTransformationInv (algActFunctor H z) (algActFunctor H y) (algActFunctor H x) :
          (algActFunctor H z).comp ((algActFunctor H y).comp (algActFunctor H x)) ⟶ _) ≫
        (postTransformation R (algActFunctor H x) ≫ S) := by
  obtain ⟨t₁, κ₁, n₁, a₁, u₁⟩ := P
  obtain ⟨t₂, κ₂, n₂, a₂, u₂⟩ := Q
  obtain ⟨t₃, κ₃, n₃, a₃, u₃⟩ := R
  obtain ⟨t₄, κ₄, n₄, a₄, u₄⟩ := S
  change t₁ = pairTrans (algModule MB μ η) x y at hP
  change t₂ = pairTrans (algModule MB μ η) (MB.tensorObj x y) z at hQ
  change t₃ = pairTrans (algModule MB μ η) y z at hR
  change t₄ = pairTrans (algModule MB μ η) x (MB.tensorObj y z) at hS
  subst hP hQ hR hS
  replace cP : ∀ c m, κ₁ c m = pairComparison (algModule MB μ η) H c x y m :=
    fun c m => Iso.ext (eq_of_heq (cP c m))
  replace cQ : ∀ c m, κ₂ c m = pairComparison (algModule MB μ η) H c (MB.tensorObj x y) z m :=
    fun c m => Iso.ext (eq_of_heq (cQ c m))
  replace cR : ∀ c m, κ₃ c m = pairComparison (algModule MB μ η) H c y z m :=
    fun c m => Iso.ext (eq_of_heq (cR c m))
  replace cS : ∀ c m, κ₄ c m = pairComparison (algModule MB μ η) H c x (MB.tensorObj y z) m :=
    fun c m => Iso.ext (eq_of_heq (cS c m))
  refine ModuleTwoFunctor.isoMk
    (Pseudofunctor.StrongTrans.isoMk (fun m => joinAssocComponent x y z m) fun {m m'} g => ?_)
    (isModuleModification_of_legsComm _ fun c m => ?_)
  · simp only [comp_trans, naturality_comp_eq_pasteNat]
    exact (squareComm_joinCell_id (algModule MB μ η) x y z g).comp
      (SquareComm.leftUnitor_inv _)
  · let A := algModule MB μ η
    let αx := algActFunctor (μ := μ) (η := η) H x
    let αy := algActFunctor (μ := μ) (η := η) H y
    let αz := algActFunctor (μ := μ) (η := η) H z
    let P' : algPairing (μ := μ) (η := η) H x y := ⟨pairTrans A x y, κ₁, n₁, a₁, u₁⟩
    let Q' : algPairing (μ := μ) (η := η) H (MB.tensorObj x y) z :=
      ⟨pairTrans A (MB.tensorObj x y) z, κ₂, n₂, a₂, u₂⟩
    let R' : algPairing (μ := μ) (η := η) H y z := ⟨pairTrans A y z, κ₃, n₃, a₃, u₃⟩
    let S' : algPairing (μ := μ) (η := η) H x (MB.tensorObj y z) :=
      ⟨pairTrans A x (MB.tensorObj y z), κ₄, n₄, a₄, u₄⟩
    let a' := algActHom (μ := μ) (η := η) H (MB.assocApp x y z)
    have e₁ : comparisonSquare (preTransformation αz P') c m =
        pasteNat (pairComparison A H c x y (A.actObj z m)).symm
          (assocInvIdNat A x y (moduleActApp A β z c m)).symm :=
      (preSquare_eq αz P' c m).trans
        (congrArg₂ pasteNat (congrArg Iso.symm (cP c _)) rfl)
    have hs := legsComm_of_eq_squares
      ((legsComm_compSquare (preTransformation αz P') (Q' ≫ a') c m).comp
        ((LegsComm.refl (comparisonSquare (preTransformation αz P') c m)).sqVPaste
          (legsComm_compSquare Q' a' c m))) rfl
      (congrArg₂ sqVPaste e₁ (congrArg₂ sqVPaste (congrArg Iso.symm (cQ c m))
        (congrArg Iso.symm (algActHom_comparison H (MB.assocApp x y z) c m))))
    have e₃ : comparisonSquare (postTransformation R' αx) c m =
        pasteNat (moduleActNat A β x (𝟙 c) (actInvApp A y z m))
          ((A.actBy x).mapSquare (pairComparison A H c y z m).symm) :=
      (postSquare_eq R' αx c m).trans (congrArg₂ pasteNat
        ((algActFunctor_χNat H x _ _).trans (by rfl))
        (congrArg (fun t => (A.actBy x).mapSquare (Iso.symm t)) (cR c m)))
    have e₄ : conjSquare (sqVPaste (comparisonSquare (postTransformation R' αx) c m)
          (comparisonSquare S' c m)) (assocχIso αz αy αx c m) (Iso.refl _) =
        joinTargetSquare A H c x y z m := by
      rw [e₃, show comparisonSquare S' c m = _ from congrArg Iso.symm (cS c m)]
      rfl
    have ht := legsComm_of_eq_squares
      (((legsComm_compSquare (assocTransformationInv αz αy αx :
            αz.comp (αy.comp αx) ⟶ _) (postTransformation R' αx ≫ S') c m).comp
          ((legsComm_assocInvSquare αz αy αx c m).sqVPaste
            (legsComm_compSquare (postTransformation R' αx) S' c m))).comp
        (legsComm_endSquare_sqVPaste _ (assocχIso αz αy αx c m))) rfl e₄
    let E := (A.mergeRight c (𝟙 (A.actObj x (A.actObj y (A.actObj z m))))
        ((A.actBy x).map (actInvApp A y z m) ≫ actInvApp A x (MB.tensorObj y z) m)).symm ≪≫
      readComp (A.actIdIso c _)
        (A.mergeRight c ((A.actBy x).map (actInvApp A y z m))
          (actInvApp A x (MB.tensorObj y z) m)).symm ≪≫ λ_ _
    refine LegsComm.of_eq ((hs.comp (legsComm_joinCellLaw A H c x y z m (hbase c))).comp
      (LegsComm.inv E (λ_ _) (LegsComm.of_eq ht ?_ ?_))) ?_ ?_
    · exact Category.assoc _ _ _
    · exact core_idLegs _
    · exact core_actJoinLegs A c (joinCell A x y z m)
    · exact congrArg (· ≫ _) (core_idLegs _)

/-- The component of the modification is joining three. -/
theorem joinAssocModIso_app (hbase : JoinBaseLaw H x y z)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (joinAssocModIso H P Q R S hP hQ hR hS cP cQ cR cS hbase).hom.1.as.app m ≍
      (joinAssocComponent x y z m : _ ≅ _).hom := by
  obtain ⟨t₁, κ₁, n₁, a₁, u₁⟩ := P
  obtain ⟨t₂, κ₂, n₂, a₂, u₂⟩ := Q
  obtain ⟨t₃, κ₃, n₃, a₃, u₃⟩ := R
  obtain ⟨t₄, κ₄, n₄, a₄, u₄⟩ := S
  change t₁ = pairTrans (algModule MB μ η) x y at hP
  change t₂ = pairTrans (algModule MB μ η) (MB.tensorObj x y) z at hQ
  change t₃ = pairTrans (algModule MB μ η) y z at hR
  change t₄ = pairTrans (algModule MB μ η) x (MB.tensorObj y z) at hS
  subst hP hQ hR hS
  rfl

variable {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k}
  {χ : ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
    MB.tensor.comp (alphaPseudo H k hlin)}

/-- **The associativity cell of alpha induction.** -/
def assocCellAt (hψ : ∀ x y, IsPairing H k hlin x y (χ.app (x, y)))
    (hbase : JoinBaseLaw H x y z) :
    TensorComparison.AssocCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ x y z :=
  InducedBicategory.isoMk
    (assocTidyIso (χ.app (x, y)).hom (χ.app (y, z)).hom
      (χ.app (x, MB.tensorObj y z)).hom
      (joinAssocModIso H (χ.app (x, y)).hom (χ.app (MB.tensorObj x y, z)).hom
        (χ.app (y, z)).hom (χ.app (x, MB.tensorObj y z)).hom
        (hψ x y).trans_eq (hψ _ z).trans_eq (hψ y z).trans_eq (hψ x _).trans_eq
        (hψ x y).comparison_eq (hψ _ z).comparison_eq (hψ y z).comparison_eq
        (hψ x _).comparison_eq hbase))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The associativity cell reads as joining three.** -/
theorem reads_assocCellAt (hχ : JoinSquares H k hlin χ)
    (hψ : ∀ x y, IsPairing H k hlin x y (χ.app (x, y))) (hbase : JoinBaseLaw H x y z)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    Reads (cellApp k (algModule MB μ η) (assocCellAt H hψ hbase).hom m)
      (hχ.readSource x y z m) (hχ.readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom := by
  let A := algModule MB μ η
  let αx := algActFunctor (μ := μ) (η := η) H x
  let Γ := joinAssocModIso H (χ.app (x, y)).hom (χ.app (MB.tensorObj x y, z)).hom
    (χ.app (y, z)).hom (χ.app (x, MB.tensorObj y z)).hom
    (hψ x y).trans_eq (hψ _ z).trans_eq (hψ y z).trans_eq (hψ x _).trans_eq
    (hψ x y).comparison_eq (hψ _ z).comparison_eq (hψ y z).comparison_eq
    (hψ x _).comparison_eq hbase
  have e := componentIso_assocTidyIso (χ.app (x, y)).hom (χ.app (y, z)).hom
    (χ.app (x, MB.tensorObj y z)).hom Γ m
  refine (congrArg (fun σ => Reads σ _ _ _) (congrArg Iso.hom e)).mpr ?_
  exact core_reads_tidy αx.toPseudofunctor _ (ρ_ (αx.map ((χ.app (y, z)).hom.trans.app m)))
    (congrArg (fun t => t.app (A.actObj z m)) (hχ.trans_eq x y))
    (congrArg (fun t => t.app m) (hχ.trans_eq (MB.tensorObj x y) z))
    (congrArg (fun t => t.app m) (hχ.trans_eq y z))
    (congrArg (fun t => t.app m) (hχ.trans_eq x (MB.tensorObj y z)))
    (componentIso Γ m) (joinCell A x y z m)
    (joinAssocModIso_app H _ _ _ _ _ _ _ _ _ _ _ _ hbase m)

end FarTopology.Fusion

end

/-
The comparison of the half-braidings of alpha induction with the braiding.
-/
import Canon.HigherFusion.FusionTwo.EndTensor
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaClosed
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.BreenLaw
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.CancelModification
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.Pairing

/-!
# Commuting and then cancelling, as a module modification

When the braiding satisfies the Breen equation and its shuffle equation, passing alpha induction
at `x` by `b` and then pairing is pairing followed by alpha induction at the braiding, by an
invertible module modification with the cancelled commutations as components.

* `FarTopology.Fusion.exists_braidCancelHom`: the module modification.
* `FarTopology.Fusion.braidCancelCell`, `FarTopology.Fusion.cellApp_braidCancelCell`: the same
  among the linear module endofunctors, the comparison of the half-braiding with the braiding.
-/

universe w₀ w v u

open CategoryTheory Bicategory HigherFusion HigherFusion.Reduction
open HigherFusion.LinearModuleEnd (cellApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

/-- The law of a module modification between composites from a law of their comparisons. -/
theorem core_moduleLaw {Q : Type*} [Bicategory Q] {p p₁ p₁' p₂ q r r' o : Q} {S : p ⟶ q}
    {t : q ⟶ r} {v : r ⟶ o} {t' : q ⟶ r'} {v' : r' ⟶ o} {t₀ : p ⟶ p₁} {v₀ : p₁ ⟶ p₂}
    {t₀' : p ⟶ p₁'} {v₀' : p₁' ⟶ p₂} {X : p₁ ⟶ r} {X' : p₁' ⟶ r'} {Z : p₂ ⟶ o}
    {w w' : p ⟶ p₂} (U₁ : S ≫ t ≅ t₀ ≫ X) (V₁ : X ≫ v ≅ v₀ ≫ Z)
    (U₂ : S ≫ t' ≅ t₀' ≫ X') (V₂ : X' ≫ v' ≅ v₀' ≫ Z) (g : t₀ ≫ v₀ ≅ w)
    (g' : t₀' ≫ v₀' ≅ w') {Γ : t ≫ v ⟶ t' ≫ v'} {Γ₀ : t₀ ≫ v₀ ⟶ t₀' ≫ v₀'} {G : w ⟶ w'}
    (hG : g.hom ≫ G = Γ₀ ≫ g'.hom)
    (h : S ◁ Γ ≫ (α_ _ _ _).inv ≫ U₂.hom ▷ v' ≫ (α_ _ _ _).hom ≫ t₀' ◁ V₂.hom =
      (α_ _ _ _).inv ≫ U₁.hom ▷ v ≫ (α_ _ _ _).hom ≫ t₀ ◁ V₁.hom ≫ (α_ _ _ _).inv ≫
        Γ₀ ▷ Z ≫ (α_ _ _ _).hom) :
    S ◁ Γ ≫ (pasteNat U₂ V₂).hom ≫ g'.hom ▷ Z =
      ((pasteNat U₁ V₁).hom ≫ g.hom ▷ Z) ≫ G ▷ Z := by
  rw [Category.assoc, ← comp_whiskerRight, hG, comp_whiskerRight]
  have h' := congrArg (fun f => f ≫ (α_ _ _ _).inv ≫ g'.hom ▷ Z) h
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h'
  simpa only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] using h'

/-- A merge followed by a cell is the merged cell followed by a merge. -/
theorem core_mergeSquare {Q : Type*} [Category Q] {p q p' q' : Q} (g : p ≅ q) (g' : p' ≅ q')
    (f : p ≅ p') : g.inv ≫ f.hom = (g.symm ≪≫ f ≪≫ g').hom ≫ g'.inv := by simp

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)

variable (hB : H.BreenPolytope) (hsh : H.ShuffleThreeOne MB.pentagonator)

/-- Passing through alpha induction is passing through the action. -/
theorem passComparison_algActFunctor (x b c : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    passComparison (algActFunctor H x) β b c m =
      α_ _ _ _ ≪≫ alphaPassSquare (algModule MB μ η) β x b c m
        ((algActFunctor H x).ω b c m) ((algActFunctor H x).ω c b m) ≪≫ α_ _ _ _ :=
  rfl

/-- The comparison of alpha induction at a 1-morphism is that of the commutation. -/
theorem algActComparison_eq {x x' : B} (f : x ⟶ x') (c : B)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    algActComparison H f c m = Twist.comparisonCell (algModule MB μ η) β f c m := by
  simp only [algActComparison, Twist.comparisonCell, Twist.twistNat, Twist.trans_naturality,
    pasteNat]
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, whiskerLeftIso_hom,
    ActionData.actHomIso, ActionData.actIdIso, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    ActionData.actNat, TransMonad.isoMk]
  rfl

include hB hsh in
/-- The law of the cancelled commutation on augmented objects. -/
theorem algModule_breenLaw (c b x : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (moduleActApp (algModule MB μ η) β b c ((algModule MB μ η).actObj x m) ≫
        (algModule MB μ η).actHom (𝟙 b) (moduleActApp (algModule MB μ η) β x c m)) ◁
          (braidCancel (algModule MB μ η) β b x ((algModule MB μ η).actObj c m)).hom ≫
      (α_ _ _ _).inv ≫
      (pairComparison (algModule MB μ η) H c b x m).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      (algModule MB μ η).actHom (𝟙 c) (actInvApp (algModule MB μ η) b x m) ◁
        (Twist.comparisonCell (algModule MB μ η) β (β.bApp b x) c m).hom =
    (α_ _ _ _).inv ≫
      (passComparison (algActFunctor H x) β b c m).hom ▷ _ ≫ (α_ _ _ _).hom ≫
      (algModule MB μ η).actHom (𝟙 c) (moduleActApp (algModule MB μ η) β x b m) ◁
        (pairComparison (algModule MB μ η) H c x b m).hom ≫
      (α_ _ _ _).inv ≫
      (actCommuteJoin (algModule MB μ η) β c b x m).hom ▷ _ ≫ (α_ _ _ _).hom := by
  rw [passComparison_algActFunctor]
  exact braidCancel_moduleLaw (algModule MB μ η) H hB c b x m _
    (Iso.ext (algActFunctor_ω_eq H hsh x b c m)) _ (Iso.ext (algActFunctor_ω_eq H hsh x c b m))

variable (b x : B)

include hB hsh in
/-- **Commuting and then cancelling is a module modification.** -/
theorem exists_braidCancelHom
    {T : (algActFunctor (μ := μ) (η := η) H x).comp (algActFunctor H b) ⟶
      (algActFunctor H b).comp (algActFunctor H x)}
    {χ₁ : (algActFunctor (μ := μ) (η := η) H b).comp (algActFunctor H x) ⟶
      algActFunctor H (MB.tensorObj x b)}
    {χ₂ : (algActFunctor (μ := μ) (η := η) H x).comp (algActFunctor H b) ⟶
      algActFunctor H (MB.tensorObj b x)}
    (hT : T.trans = passTrans (algActFunctor H x) b)
    (h₁ : χ₁.trans = pairTrans (algModule MB μ η) x b)
    (h₂ : χ₂.trans = pairTrans (algModule MB μ η) b x)
    (cT : ∀ c m, (T.comparison c m).hom ≍ (passComparison (algActFunctor H x) β b c m).hom)
    (c₁ : ∀ c m,
      (χ₁.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c x b m).hom)
    (c₂ : ∀ c m,
      (χ₂.comparison c m).hom ≍ (pairComparison (algModule MB μ η) H c b x m).hom) :
    ∃ u : T ≫ χ₁ ≅ χ₂ ≫ algActHom H (β.bApp b x),
      ∀ m, u.hom.1.as.app m ≍ (braidCancel (algModule MB μ η) β b x m).hom := by
  obtain ⟨t, ct, _, _, _⟩ := T
  obtain ⟨t₁, d₁, _, _, _⟩ := χ₁
  obtain ⟨t₂, d₂, _, _, _⟩ := χ₂
  obtain rfl : t = passTrans (algActFunctor H x) b := hT
  obtain rfl : t₁ = pairTrans (algModule MB μ η) x b := h₁
  obtain rfl : t₂ = pairTrans (algModule MB μ η) b x := h₂
  obtain rfl : ct = fun c m => passComparison (algActFunctor H x) β b c m :=
    funext fun c => funext fun m => Iso.ext (eq_of_heq (cT c m))
  obtain rfl : d₁ = fun c m => pairComparison (algModule MB μ η) H c x b m :=
    funext fun c => funext fun m => Iso.ext (eq_of_heq (c₁ c m))
  obtain rfl : d₂ = fun c m => pairComparison (algModule MB μ η) H c b x m :=
    funext fun c => funext fun m => Iso.ext (eq_of_heq (c₂ c m))
  refine ⟨ModuleTwoFunctor.isoMk ?e ?law, ?comp⟩
  case e => exact braidCancelIso H b x
  case comp => exact fun m => HEq.rfl
  intro c m
  rw [ModuleTwoFunctor.comp_comparison_hom, ModuleTwoFunctor.comp_comparison_hom]
  refine core_moduleLaw _ _ _ _ _ _ (Γ₀ := (actCommuteJoin (algModule MB μ η) β c b x m).hom) ?_
    ?breen
  case breen =>
    rw [show (algActHom H (β.bApp b x)).comparison c m = _ from
      algActComparison_eq H (β.bApp b x) c m]
    exact algModule_breenLaw H hB hsh c b x m
  let A := algModule MB μ η
  let p := moduleActApp A β x b m
  let q := actInvApp A x b m
  let r := actInvApp A b x m
  let s := A.actHom (β.bApp b x) (𝟙 m)
  change (A.mergeRight c p q).hom ≫ (A.actBy c).map₂ (braidCancel A β b x m).hom =
    (((A.actBy c).mapComp p q).symm ≪≫ (A.actBy c).map₂Iso (braidCancel A β b x m) ≪≫
      (A.actBy c).mapComp r s).hom ≫ (A.mergeRight c r s).hom
  rw [← A.actBy_mapComp c p q, ← A.actBy_mapComp c r s]
  exact core_mergeSquare ((A.actBy c).mapComp p q) ((A.actBy c).mapComp r s)
    ((A.actBy c).map₂Iso (braidCancel A β b x m))

variable {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj b)}
  (hh : IsPassing H k hlin b h)
  {χ₁ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
      ((alphaPseudo H k hlin).obj x) ((alphaPseudo H k hlin).obj b) ⟶
    (alphaPseudo H k hlin).obj (MB.tensorObj x b)}
  {χ₂ : (OppEnd.monoidal k (algModule MB μ η)).tensorObj
      ((alphaPseudo H k hlin).obj b) ((alphaPseudo H k hlin).obj x) ⟶
    (alphaPseudo H k hlin).obj (MB.tensorObj b x)}
  (h₁ : IsPairing H k hlin x b χ₁) (h₂ : IsPairing H k hlin b x χ₂)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
include hB hsh hh h₁ h₂ in
/-- The half-braiding at alpha induction is compared with the braiding. -/
theorem exists_braidCancelCell :
    ∃ u : h ((alphaPseudo H k hlin).obj x) ≫ χ₁ ≅
        χ₂ ≫ (alphaPseudo H k hlin).map (β.bApp b x),
      ∀ m, cellApp k (algModule MB μ η) u.hom m ≍
        (braidCancel (algModule MB μ η) β b x m).hom := by
  obtain ⟨u, hu⟩ := exists_braidCancelHom H hB hsh b x
    (T := (h ((alphaPseudo H k hlin).obj x)).hom) (χ₁ := χ₁.hom) (χ₂ := χ₂.hom) (hh.trans_eq _)
    h₁.trans_eq h₂.trans_eq (hh.comparison_eq _) h₁.comparison_eq h₂.comparison_eq
  exact ⟨InducedBicategory.isoMk u, hu⟩

/-- **The comparison of the half-braiding of `b` at alpha induction at `x` with the braiding.** -/
def braidCancelCell :
    h ((alphaPseudo H k hlin).obj x) ≫ χ₁ ≅ χ₂ ≫ (alphaPseudo H k hlin).map (β.bApp b x) :=
  (exists_braidCancelCell H hB hsh b x hh h₁ h₂).choose

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- Its component is the cancelled commutation. -/
theorem cellApp_braidCancelCell (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellApp k (algModule MB μ η) (braidCancelCell H hB hsh b x hh h₁ h₂).hom m ≍
      (braidCancel (algModule MB μ η) β b x m).hom :=
  (exists_braidCancelCell H hB hsh b x hh h₁ h₂).choose_spec m

end FarTopology.Fusion

end

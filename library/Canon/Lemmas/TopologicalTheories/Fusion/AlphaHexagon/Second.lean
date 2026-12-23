/-
The second hexagon law of a central homomorphism for alpha induction.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.First
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.JoinCancel
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaHexagon.SecondRegular
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaClosed
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.HexagonCell
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.OmegaStar
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.NaturalLaw

/-!
# The second hexagon law of alpha induction

For passings, comparisons of the half-braidings that commute two actions and join them, and the
cells over the joins given by lift cells, the second hexagonators are respected.

* `FarTopology.Fusion.respectsSecondHexagon_alphaPseudo`: the law.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

section Plain

variable {C : Type*} [Bicategory C] {MC : MonoidalBicategory C} {M : Type*} [Bicategory M]
  (A : ModuleTwoCategory MC M)

/-- The conjugate pentagonator between bracketings to the right. -/
abbrev conjCell (a b d : C) (y : M) :
    A.actHom (𝟙 a) (actInvApp A b d y) ≫ actInvApp A a (MC.tensorObj b d) y ≫
        A.actHom (MC.assocInvApp a b d) (𝟙 y) ≅
      actInvApp A a b (A.actObj d y) ≫ actInvApp A (MC.tensorObj a b) d y :=
  Iso.refl _ ≪⊗≫ actConj A a b d y ≪⊗≫ Iso.refl _

/-- The mate of the joining cell is the conjugate pentagonator. -/
theorem cancelInv_joinCell (a b d : C) (y : M) :
    OppEnd.cancelInv (joinCell A a b d y) (actCancelMap A a b d y) =
      (conjCell A a b d y).hom := by
  have h := joinCell_cancel A a b d y
  dsimp only at h
  simp only [conjCell, OppEnd.cancelInv, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
  refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) h).trans ?_) <;> bicategory

variable {β : Braiding MC.toTensorAssociator} (H : Hexagonators β)

/-- The two pastings of the second hexagon law agree at an object, with the mates of the joining
cells between bracketings to the right. -/
theorem conjCell_hexagon (a b d : C) (y : M)
    (ω : moduleActApp A β d (MC.tensorObj a b) y ≫ A.actHom (𝟙 d) (A.assocApp a b y) ≅
      A.assocApp a b (A.actObj d y) ≫
        A.actHom (𝟙 a) (moduleActApp A β d b y) ≫ moduleActApp A β d a (A.actObj b y))
    (hω : whiskerRightIso ω
        (actInvApp A d a (A.actObj b y) ≫ actInvApp A (MC.tensorObj d a) b y) =
      omegaPost A H d a b y) :
    let F₁ := A.actHom (𝟙 a) (actInvApp A b d y)
    let F₂ := actInvApp A a (MC.tensorObj b d) y
    let F₃ := A.actHom (MC.tensorHom (𝟙 a) (β.bApp b d)) (𝟙 y)
    let F₄ := A.actHom (MC.assocInvApp a d b) (𝟙 y)
    let F₅ := A.actHom (MC.tensorHom (β.bApp a d) (𝟙 b)) (𝟙 y)
    let Gb := A.actHom (β.bApp (MC.tensorObj a b) d) (𝟙 y)
    let Gc := A.actHom (MC.assocInvApp d a b) (𝟙 y)
    let Nh₂ := A.actHom (𝟙 a) (moduleActApp A β d b y)
    let N := moduleActApp A β d a (A.actObj b y)
    let T₄ := actInvApp A d a (A.actObj b y)
    let T₅ := actInvApp A (MC.tensorObj d a) b y
    𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫ F₁ ◁ F₂ ◁ (actHexS A H a b d y).inv ⊗≫
        (conjCell A a b d y).hom ▷ (Gb ≫ Gc) ⊗≫
        actInvApp A a b (A.actObj d y) ◁
          ((commuteJoin A β (MC.tensorObj a b) d y).inv ▷ Gc) ⊗≫
        (mateSquare (actByUnit A d a b y).symm (actCounit A a b (A.actObj d y)) ω.symm).hom ▷
          (actInvApp A d (MC.tensorObj a b) y ≫ Gc) ⊗≫
        (Nh₂ ≫ N) ◁ (conjCell A d a b y).hom ⊗≫ 𝟙 (Nh₂ ≫ N ≫ T₄ ≫ T₅) =
      𝟙 (F₁ ≫ F₂ ≫ F₃ ≫ F₄ ≫ F₅) ⊗≫
        (F₁ ◁ (actInvMidNat A a (β.bApp b d) y).inv) ▷ (F₄ ≫ F₅) ⊗≫
        (actCommuteJoin A β a b d y).inv ▷
          (actInvApp A a (MC.tensorObj d b) y ≫ F₄ ≫ F₅) ⊗≫
        Nh₂ ◁ ((conjCell A a d b y).hom ▷ F₅) ⊗≫
        (Nh₂ ≫ actInvApp A a d (A.actObj b y)) ◁ (actInvIdNat A (β.bApp a d) b y).inv ⊗≫
        (Nh₂ ◁ (commuteJoin A β a d (A.actObj b y)).inv) ▷ T₅ ⊗≫
        𝟙 (Nh₂ ≫ N ≫ T₄ ≫ T₅) := by
  intro F₁ F₂ F₃ F₄ F₅ Gb Gc Nh₂ N T₄ T₅
  have key := mateSquare_hexagon A H a b d y ω hω
  simp only [conjCell, bicategoricalIsoComp, Iso.trans_hom, Iso.refl_hom]
  dsimp only [F₁, F₂, F₃, F₄, F₅, Gb, Gc, Nh₂, N, T₄, T₅]
  refine Eq.trans ?_ ((congrArg (fun z => 𝟙 _ ⊗≫ z ⊗≫ 𝟙 _) key).trans ?_) <;> bicategory

end Plain

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a₀ : e ⟶ e}
  {μ : a₀ ≫ a₀ ⟶ a₀} {η : 𝟙 e ⟶ a₀}
  {Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
    MB.tensorUnit MB.twoUnitors}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k}

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- An image of a hexagonator at a point, inverted. -/
theorem reads_actHexS_inv (a b d : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let α := alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin
    Reads (cellApp k A ((α.mapComp₃ _ _ _).symm ≪≫
        α.map₂Iso (Br.hexagonators.hexS a b d).symm ≪≫ α.mapComp₃ _ _ _).hom m)
      (readComp (Iso.refl (A.actHom (MB.tensorHom (𝟙 a) (Br.braiding.bApp b d)) (𝟙 m)))
        (readComp (Iso.refl (A.actHom (MB.assocInvApp a d b) (𝟙 m)))
          (Iso.refl (A.actHom (MB.tensorHom (Br.braiding.bApp a d) (𝟙 b)) (𝟙 m)))))
      (readComp (Iso.refl (A.actHom (MB.assocInvApp a b d) (𝟙 m)))
        (readComp (Iso.refl (A.actHom (Br.braiding.bApp (MB.tensorObj a b) d) (𝟙 m)))
          (Iso.refl (A.actHom (MB.assocInvApp d a b) (𝟙 m)))))
      (actHexS A Br.hexagonators a b d m).inv := by
  intro A α
  refine core_readsRefl₃ ?_
  rw [cellApp_alphaPseudo_mapIso3, mapIso3_symm]
  rfl

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The mate of an associativity cell reads as the conjugate pentagonator.** -/
theorem reads_ωStar_alphaPseudo
    {χ : ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).prod
        (alphaPseudo Br.hexagonators k hlin)).comp
      (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
      MB.tensor.comp (alphaPseudo Br.hexagonators k hlin)}
    (hχ : JoinSquares Br.hexagonators k hlin χ)
    {ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator)
      (S' := OppEnd.tensorAssociator k (algModule MB μ η)) χ x y z}
    (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
      (hχ.readSource x y z m) (hχ.readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom)
    (a b d : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    let α := alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin
    Reads (cellApp k A (TensorComparison.ωStar χ ω a b d).hom m)
      (readComp (OppEnd.readLeft k A (α.obj a) (χ.app (b, d)) m ≪≫
          (α.obj a).1.map₂Iso (hχ.appIso b d m))
        (readComp (hχ.appIso a (MB.tensorObj b d) m)
          (Iso.refl (A.actHom (MB.assocInvApp a b d) (𝟙 m)))))
      (readComp (OppEnd.readAssocInv k A (α.obj a) (α.obj b) (α.obj d) m)
        (readComp (OppEnd.readRight k A (χ.app (a, b)) (α.obj d) m ≪≫
            hχ.appIso a b (A.actObj d m))
          (hχ.appIso (MB.tensorObj a b) d m)))
      ((conjCell A a b d m).hom ≫ (λ_ _).inv) := by
  intro A α
  rw [← cancelInv_joinCell]
  refine OppEnd.reads_ωStar k A χ ω a b d m _ _ _ _ _
    (Iso.refl (A.actHom (MB.assocApp a b d) (𝟙 m))) (joinCell A a b d m)
    (actCancelMap A a b d m) (core_readsUnitor (hω a b d m)) (core_readsSame ?_)
  exact (Category.assoc _ _ _).symm

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
set_option maxHeartbeats 1000000 in
-- The cells of both pastings are unified with their readings.
/-- **Alpha induction respects the second hexagonators.** -/
theorem respectsSecondHexagon_alphaPseudo
    {χ : Bicategory.Equivalence
      (((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).prod
          (alphaPseudo Br.hexagonators k hlin)).comp
        (OppEnd.monoidal k (algModule MB μ η)).tensor)
      (MB.tensor.comp (alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin))}
    {ι : Bicategory.Equivalence (OppEnd.monoidal k (algModule MB μ η)).tensorUnit.unit
      ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj MB.tensorUnit.unit)}
    {ω : ∀ x y z, TensorComparison.AssocCell χ.hom x y z}
    {ωn : TensorComparison.AssocCellNatural χ.hom ω}
    {γ : ∀ x, TensorComparison.LeftUnitCell χ.hom ι.hom x}
    {γn : TensorComparison.LeftUnitCellNatural χ.hom ι.hom γ}
    {δ : ∀ x, TensorComparison.RightUnitCell χ.hom ι.hom x}
    {δn : TensorComparison.RightUnitCellNatural χ.hom ι.hom δ}
    {ht₁ : TensorComparison.HTA1 χ.hom ω MB.pentagonator
      (OppEnd.monoidal k (algModule MB μ η)).pentagonator}
    {ht₂ : TensorComparison.HTA2 χ.hom ι.hom ω γ δ MB.twoUnitors
      (OppEnd.monoidal k (algModule MB μ η)).twoUnitors}
    (hsh : Br.hexagonators.ShuffleThreeOne MB.pentagonator)
    (hχ : JoinSquares Br.hexagonators k hlin χ.hom)
    (hpair : ∀ x y, IsPairing Br.hexagonators k hlin x y (χ.hom.app (x, y)))
    (hω : ∀ x y z m, Reads (cellApp k (algModule MB μ η) (ω x y z).hom m)
      (hχ.readSource x y z m) (hχ.readTarget x y z m)
      (joinCell (algModule MB μ η) x y z m).hom)
    (h : ∀ b, TwoHalfBraiding (OppEnd.monoidal k (algModule MB μ η))
      ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj b))
    (hh : ∀ x, IsPassing Br.hexagonators k hlin x (h x).app)
    (u : ∀ b b', (h b).app ((alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin).obj b') ≫
      χ.hom.app (b', b) ≅ χ.hom.app (b, b') ≫
        (alphaPseudo Br.hexagonators k hlin).map (Br.braiding.bApp b b'))
    (hu : ∀ x y m, cellApp k (algModule MB μ η) (u x y).hom m ≍
      (commuteJoin (algModule MB μ η) Br.braiding x y m).hom) :
    RespectsSecondHexagon Br
      { toPseudofunctor := alphaPseudo Br.hexagonators k hlin, χ := χ, ι := ι, ω := ω,
        ω_naturality := ωn, γ := γ, γ_naturality := γn, δ := δ, δ_naturality := δn,
        hta1 := ht₁, hta2 := ht₂ }
      h u (fun x y => pairCell (hh x) (hh y) (hh _) (hpair x y)) := by
  intro a b d
  refine InducedBicategory.hom₂_ext (modification_ext fun m => ?_)
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) Br.hexagonators k hlin
  have hU : ∀ x y n, Reads (cellApp k A (u x y).hom n)
      (readComp ((hh x).appIso _ n) (hχ.appIso y x n))
      (readComp (hχ.appIso x y n) (Iso.refl _)) (commuteJoin A Br.braiding x y n).hom :=
    fun x y n => core_reads_heqComp _ _ _ (hu x y n)
  let ω₀ := (algActFunctor (μ := μ) (η := η) Br.hexagonators d).ω a b m
  have hω₀ := Iso.ext (α := whiskerRightIso ω₀ (actInvApp A d a (A.actObj b m) ≫
      actInvApp A (MB.tensorObj d a) b m))
    (β := omegaPost A Br.hexagonators d a b m)
    (algActFunctor_ω_eq Br.hexagonators hsh d a b m)
  unfold centralHexagonC centralHexagonD
  exact OppEnd.secondHexagon_of_readings k A m (χ.hom.app (a, b)) (χ.hom.app (b, d))
    (χ.hom.app (d, b)) (χ.hom.app (a, d)) (χ.hom.app (d, a))
    (χ.hom.app (MB.tensorObj a b, d)) (χ.hom.app (a, MB.tensorObj b d))
    (χ.hom.app (a, MB.tensorObj d b)) (χ.hom.app (MB.tensorObj a d, b))
    (χ.hom.app (MB.tensorObj d a, b)) (χ.hom.app (d, MB.tensorObj a b))
    _ _ ((h b).app _) ((h a).app _) ((h (MB.tensorObj a b)).app _)
    (tensorFamily (h a).app (h b).app (α.obj d))
    _ (TensorComparison.ωStar χ.hom ω a b d) (u (MB.tensorObj a b) d)
    (pairCell (hh a) (hh b) (hh _) (hpair a b) (α.obj d))
    (TensorComparison.ωStar χ.hom ω d a b) _ (u b d) (TensorComparison.ωStar χ.hom ω a d b) _
    (u a d) (hexagonCell (h a).app (h b).app (α.obj d))
    (hχ.appIso a b (A.actObj d m)) (hχ.appIso a b m) (hχ.appIso b d m) (hχ.appIso d b m)
    (hχ.appIso a d (A.actObj b m)) (hχ.appIso d a (A.actObj b m))
    (hχ.appIso _ d m) (hχ.appIso a _ m) (hχ.appIso a _ m) (hχ.appIso _ b m) (hχ.appIso _ b m)
    (hχ.appIso d _ m)
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (Iso.refl _)
    ((hh b).appIso _ m) ((hh a).appIso _ (A.actObj b m)) ((hh _).appIso _ m)
    (OppEnd.readTensorFamily k A (h a).app (h b).app (α.obj d) m ≪≫
      readComp ((α.obj a).1.map₂Iso ((hh b).appIso (α.obj d) m))
        ((hh a).appIso (α.obj d) (A.actObj b m)))
    (actHexS A Br.hexagonators a b d m).symm (conjCell A a b d m)
    (commuteJoin A Br.braiding (MB.tensorObj a b) d m) (liftCell (α.obj d).1 a b m).symm
    (conjCell A d a b m) (actInvMidNat A a (Br.braiding.bApp b d) m)
    (commuteJoin A Br.braiding b d m) (conjCell A a d b m)
    (actInvIdNat A (Br.braiding.bApp a d) b m) (commuteJoin A Br.braiding a d (A.actObj b m))
    (reads_actHexS_inv a b d m) (reads_ωStar_alphaPseudo hχ hω a b d m) (hU _ d m)
    (reads_pairCell (hh a) (hh b) (hh _) (hpair a b) (α.obj d) m)
    (reads_ωStar_alphaPseudo hχ hω d a b m)
    (hχ.reads_idLeft a (Br.braiding.bApp b d) m) (hU b d m)
    (reads_ωStar_alphaPseudo hχ hω a d b m)
    (hχ.reads_idRight (Br.braiding.bApp a d) b m) (hU a d _)
    (OppEnd.reads_hexagonCell (h a).app (h b).app (α.obj d) m _ _)
    (conjCell_hexagon A Br.hexagonators a b d m ω₀ hω₀)

end FarTopology.Fusion

end

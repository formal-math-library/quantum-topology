/-
A tensor comparison of alpha induction from pairings.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.JoinFunctor
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.JoinModification
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaInduction.OmegaNatural

/-!
# The tensor comparison of alpha induction from pairings

Pairings of alpha induction at every pair of objects are the components of a transformation
whose naturality cells join successive 1-morphisms.

* `FarTopology.Fusion.pairingComparison`: the transformation.
* `FarTopology.Fusion.joinSquares_pairingComparison`: its squares join successive 1-morphisms.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp cellIso)

/-- Commuting 2-cells between legs are transported along equal ends. -/
theorem legsComm_of_heq_squares {D : Type*} [Bicategory D] {a a' b b' : D} {x x₀ : a ⟶ b}
    {x' x₀' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v}
    {m : u₂ ≫ x' ≅ x ≫ v₂} {n₀ : u ≫ x₀' ≅ x₀ ≫ v} {m₀ : u₂ ≫ x₀' ≅ x₀ ≫ v₂} {s : u ⟶ u₂}
    {t : v ⟶ v₂} (hx : x = x₀) (hx' : x' = x₀') (hn : n.hom ≍ n₀.hom) (hm : m.hom ≍ m₀.hom)
    (h : LegsComm n₀ m₀ s t) : LegsComm n m s t := by
  subst hx hx'
  rw [show n = n₀ from Iso.ext (eq_of_heq hn), show m = m₀ from Iso.ext (eq_of_heq hm)]
  exact h

/-- Pastings along ends of squares with heterogeneously equal cells. -/
theorem sqVPaste_heq {D : Type*} [Bicategory D] {a a' b b' c c' : D} {x x₀ : a ⟶ a'}
    {y y₀ : b ⟶ b'} {z z₀ : c ⟶ c'} {u : a ⟶ b} {v : b ⟶ c} {u' : a' ⟶ b'} {v' : b' ⟶ c'}
    {n : u ≫ y ≅ x ≫ u'} {n₀ : u ≫ y₀ ≅ x₀ ≫ u'} {m : v ≫ z ≅ y ≫ v'} {m₀ : v ≫ z₀ ≅ y₀ ≫ v'}
    (hx : x = x₀) (hy : y = y₀) (hz : z = z₀) (hn : n.hom ≍ n₀.hom) (hm : m.hom ≍ m₀.hom) :
    (Bicategory.sqVPaste n m).hom ≍ (Bicategory.sqVPaste n₀ m₀).hom := by
  subst hx hy hz
  rw [show n = n₀ from Iso.ext (eq_of_heq hn), show m = m₀ from Iso.ext (eq_of_heq hm)]

/-- The symmetric identity squares of equal 1-morphisms. -/
theorem idNat_symm_heq {D : Type*} [Bicategory D] {a b : D} {x x₀ : a ⟶ b} (h : x = x₀) :
    (idNat x).symm.hom ≍ (idNat x₀).symm.hom := by
  subst h
  rfl

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {d : e ⟶ e}
  {μ : d ≫ d ⟶ d} {η : 𝟙 e ⟶ d} {β : Braiding MB.toTensorAssociator} (H : Hexagonators β)
  (k : Type w₀) [Field k] [∀ p q : B, Preadditive (p ⟶ q)] [∀ p q : B, Linear k (p ⟶ q)]
  [LocallyLinear k B] [(algModule MB μ η).IsLinear k] (hlin : MB.IsLinear k)
  (ψ : ∀ x y : B, (OppEnd.monoidal k (algModule MB μ η)).tensorObj
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)
      ((alphaPseudo (μ := μ) (η := η) H k hlin).obj y) ⟶
    (alphaPseudo (μ := μ) (η := η) H k hlin).obj (MB.tensorObj x y))
  (hψ : ∀ x y : B, IsPairing H k hlin x y (ψ x y))

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The unit constraint of the source, read at an object. -/
theorem cellApp_source_mapId (x y : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellApp k (algModule MB μ η)
        (((((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
          (OppEnd.tensorAssociator k (algModule MB μ η)).tensor).mapId (x, y)).hom) m =
      (((algModule MB μ η).actBy x).map₂ ((algModule MB μ η).actIdIso y m).hom ▷
            (algModule MB μ η).actHom (𝟙 x) (𝟙 ((algModule MB μ η).actObj y m)) ≫
          (algModule MB μ η).actHom (𝟙 x) (𝟙 ((algModule MB μ η).actObj y m)) ◁
            ((algModule MB μ η).actIdIso x ((algModule MB μ η).actObj y m)).hom) ≫
        (ρ_ _).hom ≫ ((algModule MB μ η).actIdIso x ((algModule MB μ η).actObj y m)).hom := by
  rw [← curryPseudo_mapId_app (μ := μ) (η := η) y m,
    ← curryPseudo_mapId_app (μ := μ) (η := η) x ((algModule MB μ η).actObj y m)]
  refine congrArg₂ (· ≫ ·) rfl ?_
  refine (hcompId_hom_app ((algModule MB μ η).actBy y) ((algModule MB μ η).actBy x) m).trans ?_
  refine congrArg (_ ≫ ·) ?_
  exact (actBy_mapId _ _ _).trans (curryPseudo_mapId_app x _).symm

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The unit constraint of the target, read at an object. -/
theorem cellApp_target_mapId (x y : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellApp k (algModule MB μ η)
        (((MB.tensor.comp (alphaPseudo (μ := μ) (η := η) H k hlin)).mapId (x, y)).hom) m =
      ((algModule MB μ η).actHomIso (MB.tensorIdIso x y) (Iso.refl (𝟙 m))).hom ≫
        ((algModule MB μ η).actIdIso (MB.tensorObj x y) m).hom :=
  congrArg (_ ≫ ·) (curryPseudo_mapId_app (MB.tensorObj x y) m)

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The composition constraint of the source, read at an object. -/
theorem cellApp_source_mapComp {p q r : B × B} (f : p ⟶ q) (g : q ⟶ r)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    let A := algModule MB μ η
    cellApp k A
        (((((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
          (OppEnd.tensorAssociator k A).tensor).mapComp f g).hom) m =
      ((A.actBy p.1).map₂ (Twist.actTransComp A f.2 g.2 m).hom ▷ _ ≫
          A.actHom (𝟙 p.1) (A.actHom f.2 (𝟙 m) ≫ A.actHom g.2 (𝟙 m)) ◁
            (Twist.actTransComp A f.1 g.1 (A.actObj r.2 m)).hom) ≫
        ((A.actBy p.1).mapComp (A.actHom f.2 (𝟙 m)) (A.actHom g.2 (𝟙 m))).hom ▷ _ ≫
          (α_ _ _ _).hom ≫ A.actHom (𝟙 p.1) (A.actHom f.2 (𝟙 m)) ◁ ((α_ _ _ _).inv ≫
            ((actTrans A f.1).naturality (A.actHom g.2 (𝟙 m))).hom ▷ _ ≫ (α_ _ _ _).hom) ≫
          (α_ _ _ _).inv := by
  intro A
  refine congrArg₂ (· ≫ ·) rfl ?_
  exact hcompComp_hom_app (actTrans A f.2) (actTrans A g.2) (actTrans A f.1) (actTrans A g.1) m

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The composition constraint of the target, read at an object. -/
theorem cellApp_target_mapComp {p q r : B × B} (f : p ⟶ q) (g : q ⟶ r)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    cellApp k (algModule MB μ η)
        (((MB.tensor.comp (alphaPseudo (μ := μ) (η := η) H k hlin)).mapComp f g).hom) m =
      (algModule MB μ η).act.map₂
          (f := MB.tensorHom (f.1 ≫ g.1) (f.2 ≫ g.2) ×ₘ 𝟙 m)
          (g := (MB.tensorHom f.1 f.2 ≫ MB.tensorHom g.1 g.2) ×ₘ 𝟙 m)
          ((MB.tensor.mapComp f g).hom ×ₘ 𝟙 (𝟙 m)) ≫
        (Twist.actTransComp (algModule MB μ η) (MB.tensorHom f.1 f.2) (MB.tensorHom g.1 g.2)
          m).hom :=
  rfl

include hψ in
omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The unit law at an object. -/
theorem joinNatCell_id_app (x y : B) (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    LegsComm (cellIso k (algModule MB μ η) (joinNatCell (𝟙 x) (𝟙 y) (hψ x y) (hψ x y)) m)
      (idNat ((ψ x y).hom.trans.app m)).symm
      (cellApp k (algModule MB μ η)
        (((((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
          (OppEnd.tensorAssociator k (algModule MB μ η)).tensor).mapId (x, y)).hom) m)
      (cellApp k (algModule MB μ η)
        (((MB.tensor.comp (alphaPseudo (μ := μ) (η := η) H k hlin)).mapId (x, y)).hom) m) := by
  rw [cellApp_source_mapId, cellApp_target_mapId]
  exact legsComm_of_heq_squares (congrArg (fun t => t.app m) (hψ x y).trans_eq)
    (congrArg (fun t => t.app m) (hψ x y).trans_eq)
    (cellApp_joinNatCell (𝟙 x) (𝟙 y) (hψ _ _) (hψ _ _) m)
    (idNat_symm_heq (congrArg (fun t => t.app m) (hψ x y).trans_eq))
    (legsComm_joinNat_id (algModule MB μ η) m x y)

include hψ in
omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The composition law at an object. -/
theorem joinNatCell_comp_app {p q r : B × B} (f : p ⟶ q) (g : q ⟶ r)
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    LegsComm
      (cellIso k (algModule MB μ η)
        (joinNatCell (f.1 ≫ g.1) (f.2 ≫ g.2) (hψ p.1 p.2) (hψ r.1 r.2)) m)
      (Bicategory.sqVPaste
        (cellIso k (algModule MB μ η) (joinNatCell f.1 f.2 (hψ p.1 p.2) (hψ q.1 q.2)) m)
        (cellIso k (algModule MB μ η) (joinNatCell g.1 g.2 (hψ q.1 q.2) (hψ r.1 r.2)) m))
      (cellApp k (algModule MB μ η)
        (((((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
          (OppEnd.tensorAssociator k (algModule MB μ η)).tensor).mapComp f g).hom) m)
      (cellApp k (algModule MB μ η)
        (((MB.tensor.comp (alphaPseudo (μ := μ) (η := η) H k hlin)).mapComp f g).hom) m) := by
  rw [cellApp_source_mapComp, cellApp_target_mapComp]
  exact legsComm_of_heq_squares (congrArg (fun t => t.app m) (hψ p.1 p.2).trans_eq)
    (congrArg (fun t => t.app m) (hψ r.1 r.2).trans_eq)
    (cellApp_joinNatCell (f.1 ≫ g.1) (f.2 ≫ g.2) (hψ _ _) (hψ _ _) m)
    (sqVPaste_heq (congrArg (fun t => t.app m) (hψ p.1 p.2).trans_eq)
      (congrArg (fun t => t.app m) (hψ q.1 q.2).trans_eq)
      (congrArg (fun t => t.app m) (hψ r.1 r.2).trans_eq)
      (cellApp_joinNatCell f.1 f.2 (hψ _ _) (hψ _ _) m)
      (cellApp_joinNatCell g.1 g.2 (hψ _ _) (hψ _ _) m))
    (legsComm_joinNat_comp (algModule MB μ η) m f.1 g.1 f.2 g.2)

include hψ in
omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The unit law. -/
theorem joinNatCell_id (x y : B) :
    (joinNatCell (𝟙 x) (𝟙 y) (hψ x y) (hψ x y)).hom ≫
        ψ x y ◁ ((MB.tensor.comp (alphaPseudo (μ := μ) (η := η) H k hlin)).mapId (x, y)).hom =
      ((((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
          (OppEnd.tensorAssociator k (algModule MB μ η)).tensor).mapId (x, y)).hom ▷ ψ x y ≫
        (λ_ (ψ x y)).hom ≫ (ρ_ (ψ x y)).inv := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  change cellApp k (algModule MB μ η) _ m = cellApp k (algModule MB μ η) _ m
  exact (joinNatCell_id_app H k hlin ψ hψ x y m).symm

include hψ in
omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The composition law. -/
theorem joinNatCell_comp {p q r : B × B} (f : p ⟶ q) (g : q ⟶ r) :
    (joinNatCell (f.1 ≫ g.1) (f.2 ≫ g.2) (hψ p.1 p.2) (hψ r.1 r.2)).hom ≫
        ψ p.1 p.2 ◁
          ((MB.tensor.comp (alphaPseudo (μ := μ) (η := η) H k hlin)).mapComp f g).hom =
      ((((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
          (OppEnd.tensorAssociator k (algModule MB μ η)).tensor).mapComp f g).hom ▷ ψ r.1 r.2 ≫
        (α_ _ _ _).hom ≫ _ ◁ (joinNatCell g.1 g.2 (hψ q.1 q.2) (hψ r.1 r.2)).hom ≫
          (α_ _ _ _).inv ≫ (joinNatCell f.1 f.2 (hψ p.1 p.2) (hψ q.1 q.2)).hom ▷ _ ≫
            (α_ _ _ _).hom := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  change cellApp k (algModule MB μ η) _ m = cellApp k (algModule MB μ η) _ m
  exact (joinNatCell_comp_app H k hlin ψ hψ f g m).symm

include hψ in
omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The naturality law. -/
theorem joinNatCell_map₂ {p q : B × B} {f g : p ⟶ q} (θ : f ⟶ g) :
    (((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
        (OppEnd.tensorAssociator k (algModule MB μ η)).tensor).map₂ θ ▷ ψ q.1 q.2 ≫
        (joinNatCell g.1 g.2 (hψ p.1 p.2) (hψ q.1 q.2)).hom =
      (joinNatCell f.1 f.2 (hψ p.1 p.2) (hψ q.1 q.2)).hom ≫
        ψ p.1 p.2 ◁ (MB.tensor.comp (alphaPseudo (μ := μ) (η := η) H k hlin)).map₂ θ := by
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  exact legsComm_of_heq_squares
    (n := cellIso k (algModule MB μ η) (joinNatCell f.1 f.2 (hψ _ _) (hψ _ _)) m)
    (m := cellIso k (algModule MB μ η) (joinNatCell g.1 g.2 (hψ _ _) (hψ _ _)) m)
    (congrArg (fun t => t.app m) (hψ p.1 p.2).trans_eq)
    (congrArg (fun t => t.app m) (hψ q.1 q.2).trans_eq)
    (cellApp_joinNatCell f.1 f.2 (hψ _ _) (hψ _ _) m)
    (cellApp_joinNatCell g.1 g.2 (hψ _ _) (hψ _ _) m)
    (legsComm_joinNat_map₂ (algModule MB μ η) m θ.1 θ.2)

/-- **The tensor comparison made of pairings.** -/
def pairingComparison :
    ((alphaPseudo (μ := μ) (η := η) H k hlin).prod (alphaPseudo H k hlin)).comp
        (OppEnd.tensorAssociator k (algModule MB μ η)).tensor ⟶
      MB.tensor.comp (alphaPseudo H k hlin) where
  app p := ψ p.1 p.2
  naturality f := joinNatCell f.1 f.2 (hψ _ _) (hψ _ _)
  naturality_naturality θ := joinNatCell_map₂ H k hlin ψ hψ θ
  naturality_id p := joinNatCell_id H k hlin ψ hψ p.1 p.2
  naturality_comp f g := joinNatCell_comp H k hlin ψ hψ f g

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **Its squares join successive 1-morphisms.** -/
theorem joinSquares_pairingComparison :
    JoinSquares H k hlin (pairingComparison H k hlin ψ hψ) where
  trans_eq x y := (hψ x y).trans_eq
  nat_eq f g m := cellApp_joinNatCell f g (hψ _ _) (hψ _ _) m

end FarTopology.Fusion

end

/-
The cells of alpha induction are natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.AlphaCell
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Interchange
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PassTransformation

/-!
# The cells of alpha induction are natural

Squares of a passing pass a module transformation when they read, at every object, as its inverse
comparison.

* `FarTopology.Fusion.HasPassingSquares`: this condition.
* `FarTopology.Fusion.alphaCell_natural`: the cells are natural along such squares.
-/

universe w₀ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion HigherFusion.Reduction HigherFusion.ModuleTwoFunctor
open HigherFusion.LinearModuleEnd (cellApp)

/-- A composite of whiskered 2-cells around a middle one is a reading of that one. -/
theorem core_reads_sandwich {D : Type*} [Bicategory D] {a b c d : D} {r r₀ : a ⟶ b}
    {l l₀ : c ⟶ d} {p t : a ⟶ c} {p' t' : b ⟶ d} (e : t = p) (e' : t' = p') (ei : r₀ ≅ r)
    (ej : l₀ ≅ l) {P : r ≫ p' ⟶ p ≫ l} {Z : l ⟶ l₀} (hZ : Z ≫ ej.hom = 𝟙 l)
    {γ : r₀ ≫ t' ⟶ t ≫ l₀} (h : γ ≍ ei.hom ▷ p' ≫ P ≫ p ◁ Z) :
    Reads γ (readComp ei (eqToIso e')) (readComp (eqToIso e) ej) P := by
  subst e e'
  rw [eq_of_heq h]
  simp [Reads, readComp, ← Bicategory.whiskerLeft_comp, hZ]

/-- A 2-morphism from a composite of two reads along identities as one equal to it. -/
theorem core_readsSame {D : Type*} [Bicategory D] {a b c : D} {f : a ⟶ b} {g : b ⟶ c}
    {t : a ⟶ c} {K K₀ : f ≫ g ⟶ t} (e : K = K₀) :
    Reads K (readComp (Iso.refl f) (Iso.refl g)) (Iso.refl t) K₀ := by
  subst e
  simp [Reads, readComp]

/-- A 2-morphism equal to another up to equalities of three of its legs reads as it along the
equalities. -/
theorem core_reads_heqComp {D : Type*} [Bicategory D] {a b c d : D} {f f₀ : a ⟶ b} {g g₀ : b ⟶ c}
    {s s₀ : a ⟶ d} {G : d ⟶ c} (e : f = f₀) (e' : g = g₀) (e'' : s = s₀) {K : f ≫ g ⟶ s ≫ G}
    {K₀ : f₀ ≫ g₀ ⟶ s₀ ≫ G} (h : K ≍ K₀) :
    Reads K (readComp (eqToIso e) (eqToIso e')) (readComp (eqToIso e'') (Iso.refl G)) K₀ := by
  subst e e' e''
  rw [eq_of_heq h]
  simp [Reads, readComp]

variable {B : Type u} [Bicategory.{w, v} B] {MB : MonoidalBicategory B} {e : B} {a : e ⟶ e}
  {μ : a ≫ a ⟶ a} {η : 𝟙 e ⟶ a} {β : Braiding MB.toTensorAssociator} {H : Hexagonators β}
  {k : Type w₀} [Field k] [∀ p q : B, Preadditive (p ⟶ q)]
  [∀ p q : B, Linear k (p ⟶ q)] [LocallyLinear k B] [(algModule MB μ η).IsLinear k]
  {hlin : MB.IsLinear k} {x x' : B}
  {h : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x)}
  {h' : BraidFamily (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator
    ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x')}

/-- The component of a passing as a comparison of `χ`. -/
def IsPassing.appIso (hh : IsPassing H k hlin x h) (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    (h X).hom.trans.app m ≅ X.1.χApp x m :=
  eqToIso (congrArg (fun t => t.app m) (hh.trans_eq X))

/-- The squares of a passing pass a module transformation by its inverse comparison. -/
def HasPassingSquares (hh : IsPassing H k hlin x h)
    (n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h) : Prop :=
  ∀ {X X' : LinearModuleEnd k (algModule MB μ η)} (θ : X ⟶ X')
    (m : (endMonad MB.toTensorAssociator μ η).Alg),
    Reads (cellApp k (algModule MB μ η) (n θ).hom m)
      (readComp
        (OppEnd.readLeft k (algModule MB μ η) ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) θ m)
        (hh.appIso X' m))
      (readComp (hh.appIso X m)
        (OppEnd.readRight k (algModule MB μ η) θ
          ((alphaPseudo (μ := μ) (η := η) H k hlin).obj x) m))
      (θ.hom.comparison x m).inv

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- The cell reads as passing `f`. -/
theorem reads_alphaCell (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin x' h')
    (f : x ⟶ x') (X : LinearModuleEnd k (algModule MB μ η))
    (m : (endMonad MB.toTensorAssociator μ η).Alg) :
    Reads (cellApp k (algModule MB μ η) (alphaCell hh hh' f X).hom m)
      (readComp
        (OppEnd.readRight k (algModule MB μ η) ((alphaPseudo (μ := μ) (η := η) H k hlin).map f) X m)
        (hh'.appIso X m))
      (readComp (hh.appIso X m)
        (OppEnd.readLeft k (algModule MB μ η) X
          ((alphaPseudo (μ := μ) (η := η) H k hlin).map f) m))
      (passNat X.1 f m).hom := by
  refine core_reads_sandwich _ _ _ _ ?_ (alphaCell_app hh hh' f X m)
  rw [Bicategory.whiskerLeft_id, Category.comp_id]
  exact Iso.inv_hom_id _

omit [LocallyLinear k B] [(algModule MB μ η).IsLinear k] in
/-- **The cells are natural.** -/
theorem alphaCell_natural (hh : IsPassing H k hlin x h) (hh' : IsPassing H k hlin x' h')
    {n : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h}
    {n' : FamilySquares (OppEnd.monoidal k (algModule MB μ η)).toTensorAssociator h'}
    (hn : HasPassingSquares hh n) (hn' : HasPassingSquares hh' n') (f : x ⟶ x') :
    CellNatural n n' (alphaCell hh hh' f) := by
  intro X X' θ
  refine InducedBicategory.hom₂_ext (Subtype.ext (Pseudofunctor.StrongTrans.homCategory.ext
    fun m => ?_))
  let A := algModule MB μ η
  let α := alphaPseudo (μ := μ) (η := η) H k hlin
  have i₁ := OppEnd.reads_tensorInterchange k A θ (α.map f) m
  have i₂ : Reads _ _ _ _ := Reads.inv (η := HigherFusion.LinearModuleEnd.cellIso k A
      ((OppEnd.tensorAssociator k A).tensorInterchange (α.map f) θ) m)
    (η' := ((α.map f).hom.trans.naturality (θ.hom.trans.app m)).symm)
    (OppEnd.reads_tensorInterchange k A (α.map f) θ m)
  have l₁ : Reads _ _ _ _ := Reads.associator_inv.comp
    (((hn θ m).whiskerRight (ep := OppEnd.readLeft k A X' (α.map f) m)).comp
      (Reads.associator.comp ((i₁.whiskerLeft (ep := hh.appIso X m)).comp Reads.associator_inv)))
  have l₂ : Reads _ _ _ _ := ((reads_alphaCell hh hh' f X' m).whiskerLeft
    (ep := OppEnd.readLeft k A (α.obj x) θ m)).comp l₁
  have r₁ : Reads _ _ _ _ := Reads.associator_inv.comp
    ((i₂.whiskerRight (ep := hh'.appIso X' m)).comp
      (Reads.associator.comp ((Reads.whiskerLeft
        (ep := OppEnd.readRight k A (α.map f) X m) (hn' θ m)).comp Reads.associator_inv)))
  have r₂ : Reads _ _ _ _ := r₁.comp ((reads_alphaCell hh hh' f X m).whiskerRight
    (ep := OppEnd.readRight k A θ (α.obj x') m))
  exact Reads.eq l₂ r₂ (passNat_transformation θ.hom f m)

end FarTopology.Fusion

end

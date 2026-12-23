/-
Diagrams of categories on the chains of an interval that are determined by the steps.
-/
import Canon.Bridge.Proofs.PrTensor.LineAlgebras.Pairs
import Canon.Lemmas.ComparisonTheorems.TCPresentation.DiagramTransport
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Fibre.ValueCocone
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.CollagePoints.Chains
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.ChainSystem
import Canon.PrTensor.Presentation.Proofs.Model.CollageProductCell

/-!
# Diagrams of categories on chains that are determined by the steps
-/

noncomputable section

open CategoryTheory Simplicial SSet Canon
open ComparisonTheorems.TCPresentation (CatDiagram chainShape chainVertex chainEdge chainTriangle)

namespace BraidedDualizability.TensModel

universe a u

/-- A construction for the chains of two elements is one for all monotone maps from two elements. -/
def chain₁Rec {P : Type} [Preorder P] {motive : (Fin 2 →o P) → Sort*}
    (H : ∀ {i j : P} (h : i ≤ j), motive (chain₁ h)) (x : Fin 2 →o P) : motive x :=
  chain₁_eta x (x.monotone le₀₁') ▸ H (x.monotone le₀₁')

/-- A construction for the chains of three elements is one for all monotone maps from three
elements. -/
def chain₂Rec {P : Type} [Preorder P] {motive : (Fin 3 →o P) → Sort*}
    (H : ∀ {i j l : P} (h : i ≤ j) (h' : j ≤ l), motive (chain₂ h h')) (x : Fin 3 →o P) :
    motive x :=
  chain₂_eta x (x.monotone le₀₁) (x.monotone le₁₂) ▸ H (x.monotone le₀₁) (x.monotone le₁₂)

/-- A construction for the chains of one element is one for all monotone maps from one element. -/
def chain₀Rec {P : Type} [Preorder P] {motive : (Fin 1 →o P) → Sort*} (H : ∀ i, motive (chain₀ i))
    (x : Fin 1 →o P) : motive x :=
  chain₀_eta x ▸ H (x 0)

variable {k : Type u} [Field k] {N r : ℕ}

variable (k) in
/-- Codes for the categories of a diagram on chains at the chains of two elements. -/
structure LineCodes (A : CatDiagram.{a, u, u + 1} (chainShape.{a} N)) where
  /-- The code at a chain of two elements. -/
  code {i j : Fin (N + 1)} (h : i ≤ j) : PrCode k
  /-- The functor to the category of the code. -/
  toCode {i j : Fin (N + 1)} (h : i ≤ j) : A.obj (chainVertex (chain₁ h)) ⥤ (code h).Obj

namespace LineCodes

variable {A : CatDiagram.{a, u, u + 1} (chainShape.{a} N)} (S : LineCodes k A)

/-- The functor to the category of the code at a monotone map from two elements. -/
def cell (x : Fin 2 →o Fin (N + 1)) :
    A.obj (chainVertex x) ⥤ (S.code (x.monotone le₀₁')).Obj :=
  chain₁Rec (motive := fun x => A.obj (chainVertex x) ⥤ (S.code (x.monotone le₀₁')).Obj) S.toCode x

/-- The cell of an object over a chain between two positions. -/
def step (x : Fin (r + 1) →o Fin (N + 1)) {i j : Fin (r + 1)} (h : i ≤ j) :
    A.obj (chainVertex x) ⥤ (S.code (x.monotone h)).Obj :=
  A.map (chainEdge x (chain₁ h)) ⋙ S.cell (x.comp (chain₁ h))

/-- The cells of an object over the steps of a chain. -/
def steps (x : Fin (r + 1) →o Fin (N + 1)) : A.obj (chainVertex x) ⥤
    ∀ s : Fin r, (S.code (x.monotone (Fin.castSucc_lt_succ (i := s)).le)).Obj :=
  Functor.pi' fun _ => S.step x Fin.castSucc_lt_succ.le

/-- The categories of the diagram are the products of those at the steps. -/
class IsSegal : Prop where
  /-- Objects over a chain are families of objects over its steps. -/
  isEquivalence_steps {r : ℕ} (x : Fin (r + 1) →o Fin (N + 1)) : (S.steps x).IsEquivalence

variable [S.IsSegal]

instance (x : Fin (r + 1) →o Fin (N + 1)) : (S.steps x).IsEquivalence :=
  IsSegal.isEquivalence_steps x

/-- The composition of cells. -/
def mul {i j l : Fin (N + 1)} (h : i ≤ j) (h' : j ≤ l) :
    (S.code h).Obj × (S.code h').Obj ⥤ (S.code (h.trans h')).Obj :=
  familyOfPair (C := fun s : Fin 2 =>
      (S.code ((chain₂ h h').monotone (Fin.castSucc_lt_succ (i := s)).le)).Obj) ⋙
    (S.steps (chain₂ h h')).inv ⋙ S.step (chain₂ h h') le₀₂

/-- The unit cells. -/
def unit (i : Fin (N + 1)) : (S.code (le_refl i)).Obj :=
  (S.step (chain₀ i) (le_refl 0)).obj ((S.steps (chain₀ i)).inv.obj fun s => s.elim0)

/-- The composite of the cells over two successive steps is the cell over both. -/
def mulIso {i j l : Fin (N + 1)} (h : i ≤ j) (h' : j ≤ l) :
    (S.step (chain₂ h h') le₀₁).prod' (S.step (chain₂ h h') le₁₂) ⋙ S.mul h h' ≅
      S.step (chain₂ h h') le₀₂ :=
  Functor.isoWhiskerLeft (S.steps (chain₂ h h')) (Functor.isoWhiskerRight familyPairIso
      ((S.steps (chain₂ h h')).inv ⋙ S.step (chain₂ h h') le₀₂)) ≪≫
    Functor.isoWhiskerRight (S.steps (chain₂ h h')).asEquivalence.unitIso.symm
      (S.step (chain₂ h h') le₀₂)

/-- The composite of the cells over the steps of a chain of three elements is the cell over the
chain. -/
def compIso (x : Fin 3 →o Fin (N + 1)) :
    (S.step x le₀₁).prod' (S.step x le₁₂) ⋙ S.mul (x.monotone le₀₁) (x.monotone le₁₂) ≅
      S.step x le₀₂ :=
  chain₂Rec (motive := fun x => (S.step x le₀₁).prod' (S.step x le₁₂) ⋙
    S.mul (x.monotone le₀₁) (x.monotone le₁₂) ≅ S.step x le₀₂) S.mulIso x

/-- The cell over a constant chain is the unit. -/
def unitIso (x : Fin 1 →o Fin (N + 1)) (V : A.obj (chainVertex x)) :
    S.unit (x 0) ≅ (S.step x (le_refl 0)).obj V :=
  chain₀Rec (motive := fun x => ∀ V : A.obj (chainVertex x),
    S.unit (x 0) ≅ (S.step x (le_refl 0)).obj V) (fun i V =>
      (S.step (chain₀ i) (le_refl 0)).mapIso ((S.steps (chain₀ i)).inv.mapIso (Pi.isoMk fun s =>
        s.elim0) ≪≫ (S.steps (chain₀ i)).asEquivalence.unitIso.symm.app V)) x V

/-- The comparison of the cell over a constant chain with the unit is natural. -/
theorem unitIso_naturality (x : Fin 1 →o Fin (N + 1)) {V V' : A.obj (chainVertex x)} (f : V ⟶ V') :
    (S.unitIso x V).hom ≫ (S.step x (le_refl 0)).map f = (S.unitIso x V').hom := by
  refine chain₀Rec (motive := fun x => ∀ {V V' : A.obj (chainVertex x)} (f : V ⟶ V'),
    (S.unitIso x V).hom ≫ (S.step x (le_refl 0)).map f = (S.unitIso x V').hom)
      (fun i V V' f => ?_) x f
  have e := (S.steps (chain₀ i)).asEquivalence.unitIso.inv.naturality f
  refine ((S.step (chain₀ i) (le_refl 0)).map_comp _ _).symm.trans
    (congrArg (S.step (chain₀ i) (le_refl 0)).map ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)))
  exact ((S.steps (chain₀ i)).inv.map_comp _ _).symm.trans
    (congrArg (S.steps (chain₀ i)).inv.map (funext fun s => s.elim0))

/-- The composition of cells is cocontinuous and linear in each variable. -/
class IsCocontinuous : Prop where
  /-- It is cocontinuous and linear in the second variable. -/
  left {i j l : Fin (N + 1)} (h : i ≤ j) (h' : j ≤ l) (X : (S.code h).Obj) :
    IsCocontinuousLinear k ((Functor.curry.obj (S.mul h h')).obj X)
  /-- It is cocontinuous and linear in the first variable. -/
  right {i j l : Fin (N + 1)} (h : i ≤ j) (h' : j ≤ l) (Y : (S.code h').Obj) :
    IsCocontinuousLinear k ((Functor.curry.obj (S.mul h h')).flip.obj Y)

variable [S.IsCocontinuous]

/-- The compositions and the units of cells. -/
@[simps]
def preCollage : PreCollage k (Fin (N + 1)) where
  hom _ _ h := S.code h
  comp h h' := Functor.curry.obj (S.mul h h')
  cocontinuous_left := IsCocontinuous.left
  cocontinuous_right := IsCocontinuous.right
  unit := S.unit

/-- Restriction along a composite is associative. -/
theorem comp_assoc (hA : A.IsCoherent) {w x y z : (chainShape.{a} N) _⦋0⦌} {wx : Edge w x}
    {xy : Edge x y} {yz : Edge y z} {wy : Edge w y} {xz : Edge x z} {wz : Edge w z}
    (t₀ : Edge.CompStruct xy yz xz) (t₁ : Edge.CompStruct wy yz wz)
    (t₂ : Edge.CompStruct wx xz wz) (t₃ : Edge.CompStruct wx xy wy) (V : A.obj w) :
    (A.map yz).map ((A.comp t₃).hom.app V) ≫ (A.comp t₁).hom.app V =
      (A.comp t₀).hom.app ((A.map wx).obj V) ≫ (A.comp t₂).hom.app V := by
  obtain ⟨s, e₀, e₁, e₂, e₃⟩ := ComparisonTheorems.TCPresentation.areFaces_nerve t₀ t₁ t₂ t₃
  exact hA.comp_assoc _ _ _ _ s e₀ e₁ e₂ e₃ V

/-- A coherent diagram of categories on chains, as a system of categories that are determined by the
steps. -/
def system (hA : A.IsCoherent) : ChainSystem.{u + 1} S.preCollage where
  obj x := A.obj (chainVertex x)
  category x := A.category _
  map x t := A.map (chainEdge x t)
  mapComp x t t' := A.comp (chainTriangle x t t')
  mapComp_assoc x t t' t'' V := comp_assoc hA _ _ _ _ V
  cell := S.cell
  compIso x V := (S.compIso x).app V
  compIso_naturality x {V V'} f := by
    have e := (S.compIso x).hom.naturality f
    refine Eq.trans (congrArg (· ≫ _) ?_) e
    exact bimap_curry _ _ _
  unitIso := S.unitIso
  unitIso_naturality x _ _ f := S.unitIso_naturality x f
  exists_obj x c := ⟨(S.steps x).objPreimage c,
    fun s => ⟨Pi.isoApp ((S.steps x).objObjPreimageIso c).symm s⟩⟩
  exists_hom x _ _ f := by
    obtain ⟨φ, hφ⟩ := (S.steps x).map_surjective f
    exact ⟨φ, congrFun hφ⟩
  hom_ext x _ _ _ _ h := (S.steps x).map_injective (funext h)

end LineCodes

end BraidedDualizability.TensModel

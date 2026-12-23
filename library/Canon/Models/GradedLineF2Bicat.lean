import Canon.CategoryTheory.Bicategory.Linear.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.Defs
import Mathlib.Algebra.Field.ZMod

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Canon.Models.GradedLineF2Bicat

/-- The ground field `𝔽₂`. -/
abbrev K : Type := ZMod 2

/-- Objects of the graded-line model, degrees in `ℤ`. -/
@[ext] structure LinePt : Type where
  /-- The degree. -/
  deg : ℤ

/-- 1-cells of the graded-line model, only between equal degrees. -/
structure LineArr (a b : LinePt) : Type where
  /-- The equality of source and target. -/
  eq : a = b

/-- The 2-cells between two 1-cells are the scalars `K`, composed by multiplication. -/
scoped instance instCategoryLineArr (a b : LinePt) : Category.{0} (LineArr a b) where
  Hom _ _ := K
  id _ := (1 : K)
  comp x y := (x * y : K)
  id_comp x := one_mul (x : K)
  comp_id x := mul_one (x : K)
  assoc x y z := mul_assoc (x : K) y z

/-- The invertible 2-cell `1` between two 1-cells. -/
def lIso {a b : LinePt} (f g : LineArr a b) : f ≅ g :=
  ⟨(1 : K), (1 : K), mul_one (1 : K), mul_one (1 : K)⟩

/-- A 2-cell read as its scalar. -/
abbrev v {a b : LinePt} {f g : LineArr a b} (x : f ⟶ g) : K := x

/-- `x = 1 · (x · 1)` in `K`. -/
theorem one_mul_mul_one (x : K) : x = 1 * (x * 1) := by rw [one_mul, mul_one]

/-- The graded-line bicategory (whiskering is the identity on scalars). -/
scoped instance instBicategoryLinePt : Bicategory.{0, 0} LinePt where
  Hom := LineArr
  id _ := ⟨rfl⟩
  comp f g := ⟨f.eq.trans g.eq⟩
  whiskerLeft _ _ _ η := η
  whiskerRight η _ := η
  associator _ _ _ := lIso _ _
  leftUnitor _ := lIso _ _
  rightUnitor _ := lIso _ _
  whiskerLeft_id := by intros; rfl
  whiskerLeft_comp := by intros; rfl
  id_whiskerLeft := by intros; exact one_mul_mul_one _
  comp_whiskerLeft := by intros; exact one_mul_mul_one _
  id_whiskerRight := by intros; rfl
  comp_whiskerRight := by intros; rfl
  whiskerRight_id := by intros; exact one_mul_mul_one _
  whiskerRight_comp := by intros; exact one_mul_mul_one _
  whisker_assoc := by intros; exact one_mul_mul_one _
  whisker_exchange := by
    intro _ _ _ _ _ _ _ η θ
    exact mul_comm (show K from θ) (show K from η)
  pentagon := by intros; rfl
  triangle := by intros; rfl

/-- The tensor of the graded-line model: degrees add, 2-cells multiply. -/
def lTensor : LinePt × LinePt ⥤ᵖ LinePt where
  obj x := ⟨x.1.deg + x.2.deg⟩
  map f := ⟨by rw [f.1.eq, f.2.eq]⟩
  map₂ θ := v θ.1 * v θ.2
  map₂_id := by intros; rfl
  map₂_comp := by
    intro _ _ _ _ _ η θ
    exact mul_mul_mul_comm (v η.1) (v θ.1) (v η.2) (v θ.2)
  mapId _ := lIso _ _
  mapComp _ _ := lIso _ _
  map₂_whisker_left := by
    intro _ _ _ _ _ _ η
    exact one_mul_mul_one (v η.1 * v η.2)
  map₂_whisker_right := by
    intro _ _ _ _ _ η _
    exact one_mul_mul_one (v η.1 * v η.2)
  map₂_associator := by intros; rfl
  map₂_left_unitor := by intros; rfl
  map₂_right_unitor := by intros; rfl

section Trans

variable {X : Type*} [Bicategory X] {F G : X ⥤ᵖ LinePt}

/-- A strong transformation into the graded-line model, for pseudofunctors agreeing on objects,
on 2-cells and on their structure 2-cells; all components are identities. -/
def lTrans (hc : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), v (F.map₂ η) = v (G.map₂ η))
    (hid : ∀ a : X, v (F.mapId a).hom = v (G.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      v (F.mapComp f g).hom = v (G.mapComp f g).hom) : F ⟶ G where
  app a := ⟨hc a⟩
  naturality _ := lIso _ _
  naturality_naturality η := by
    change v (F.map₂ η) * 1 = 1 * v (G.map₂ η)
    rw [h₂]
    ring
  naturality_id a := by
    change (1 : K) * v (G.mapId a).hom = v (F.mapId a).hom * (1 * 1)
    rw [hid]
    ring
  naturality_comp f g := by
    change (1 : K) * v (G.mapComp f g).hom =
      v (F.mapComp f g).hom * (1 * (1 * (1 * (1 * 1))))
    rw [hcomp]
    ring

/-- An equivalence of pseudofunctors into the graded-line model, for pseudofunctors agreeing on
objects, on 2-cells and on their structure 2-cells. -/
def lEquiv (F G : X ⥤ᵖ LinePt) (hc : ∀ a, F.obj a = G.obj a)
    (h₂ : ∀ {a b : X} {f g : a ⟶ b} (η : f ⟶ g), v (F.map₂ η) = v (G.map₂ η))
    (hid : ∀ a : X, v (F.mapId a).hom = v (G.mapId a).hom)
    (hcomp : ∀ {a b c : X} (f : a ⟶ b) (g : b ⟶ c),
      v (F.mapComp f g).hom = v (G.mapComp f g).hom) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := lTrans hc h₂ hid hcomp)
    (g := lTrans (fun a => (hc a).symm) (fun η => (h₂ η).symm) (fun a => (hid a).symm)
      fun f g => (hcomp f g).symm)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => lIso _ _) fun _ => rfl)
    (Pseudofunctor.StrongTrans.isoMk (fun _ => lIso _ _) fun _ => rfl)

end Trans

/-- Tensor and associator of the graded-line model. -/
def lS : TensorAssociator LinePt :=
  ⟨lTensor, lEquiv _ _ (fun _ => LinePt.ext (add_assoc _ _ _))
    (fun η => mul_assoc (v η.1.1) (v η.1.2) (v η.2)) (fun _ => rfl) fun _ _ => rfl⟩

/-- The graded-line model over `𝔽₂` as a monoidal bicategory: tensor `+` on degrees and product
on 2-cells, unit `0`, all structure 2-cells `1`. -/
def lM : MonoidalBicategory LinePt where
  toTensorAssociator := lS
  pentagonator := ⟨fun _ _ _ _ => lIso _ _, fun _ _ _ _ => rfl⟩
  associahedron _ _ _ _ _ := rfl
  tensorUnit := ⟨⟨0⟩,
    lEquiv _ _ (fun _ => LinePt.ext (zero_add _)) (fun η => one_mul (v η))
      (fun _ => rfl) fun _ _ => rfl,
    lEquiv _ _ (fun _ => LinePt.ext (add_zero _)) (fun η => mul_one (v η))
      (fun _ => rfl) fun _ _ => rfl⟩
  twoUnitors := ⟨fun _ _ => lIso _ _, fun _ _ => rfl, fun _ _ => lIso _ _,
    fun _ _ => rfl, fun _ _ => lIso _ _, fun _ _ => rfl⟩
  unitPrism₂ _ _ _ := rfl
  unitPrism₃ _ _ _ := rfl

/-- The 2-cell spaces of the graded-line model are the abelian group `K`. -/
scoped instance instPreadditiveLineArr (a b : LinePt) : Preadditive (a ⟶ b) where
  homGroup _ _ := inferInstanceAs (AddCommGroup K)
  add_comp := by
    intro _ _ _ f f' g
    exact add_mul (v f) (v f') (v g)
  comp_add := by
    intro _ _ _ f g g'
    exact mul_add (v f) (v g) (v g')

/-- The 2-cell spaces of the graded-line model are the 1-dimensional `K`-space `K`. -/
scoped instance instLinearLineArr (a b : LinePt) : Linear K (a ⟶ b) where
  homModule _ _ := inferInstanceAs (Module K K)
  smul_comp := by
    intro _ _ _ r f g
    exact smul_mul_assoc r (v f) (v g)
  comp_smul := by
    intro _ _ _ f r g
    exact mul_smul_comm r (v f) (v g)

/-- The graded-line model is a linear 2-category over `𝔽₂`: its 2-cell spaces are `𝔽₂` and
whiskering is the identity on scalars. -/
theorem locallyLinear_lM : LocallyLinear K LinePt :=
  { homFinite := fun _ _ => ⟨fun _ _ => inferInstanceAs (FiniteDimensional K K)⟩
    whiskerLeft_add := by intros; rfl
    whiskerLeft_smul := by intros; rfl
    add_whiskerRight := by intros; rfl
    smul_whiskerRight := by intros; rfl }

/-- For every degree `A`, the 2-functor `A ⊗ -` of the graded-line model is linear: it acts on
2-cells by `μ ↦ 1 · μ`. -/
theorem tensorLeft_lM (A : LinePt) :
    ((Prod.sectR A LinePt).toPseudofunctor.comp lM.tensor).LocallyLinear K :=
  ⟨by
      intro _ _ _ _ η θ
      exact mul_add (1 : K) (v η) (v θ),
    by
      intro _ _ _ _ r η
      exact mul_smul_comm r (1 : K) (v η)⟩

/-- For every degree `A`, the 2-functor `- ⊗ A` of the graded-line model is linear: it acts on
2-cells by `λ ↦ λ · 1`. -/
theorem tensorRight_lM (A : LinePt) :
    ((Prod.sectL LinePt A).toPseudofunctor.comp lM.tensor).LocallyLinear K :=
  ⟨by
      intro _ _ _ _ η θ
      exact add_mul (v η) (v θ) 1,
    by
      intro _ _ _ _ r η
      exact smul_mul_assoc r (v η) 1⟩

end Canon.Models.GradedLineF2Bicat

import Canon.DerivedGeometry.Prestack
import Canon.InfinityCat.FibrewisePower.Maps
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Fibres of products of prestacks

The points of a product of prestacks over an animated algebra are the families of points of the
factors over it.

## Main results

* `SatakeTheory.isIso_fibreFamily`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat DerivedGeometry

noncomputable section

namespace SatakeTheory

/-- The discrete simplicial set of labels. -/
abbrev labelSpace (J : Type u) : SSet.{u + 1} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} J)

variable {J : Type u} {T Y S : SSet.{u + 1}}

/-- A family of maps, as one map. -/
def labelledMap (f : J → (T ⟶ Y)) : labelSpace J ⊗ T ⟶ Y where
  app d := ↾fun x => (f x.1.down).app d x.2
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun x =>
    NatTrans.naturality_apply (f x.1.down) θ x.2

/-- A family of maps over one map lies over it. -/
theorem labelledMap_comp {f : J → (T ⟶ Y)} {g : Y ⟶ S} {h : T ⟶ S} (e : ∀ i, f i ≫ g = h) :
    labelledMap f ≫ g = snd _ _ ≫ h :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (e x.1.down) d) x.2

/-- The member of a family with a label. -/
def atLabel (T : SSet.{u + 1}) (j : J) : T ⟶ labelSpace J ⊗ T :=
  lift (SSet.const (show (labelSpace J) _⦋0⦌ from ⟨j⟩)) (𝟙 T)

/-- Taking a member commutes with maps of the parameters. -/
theorem atLabel_whiskerLeft {T' : SSet.{u + 1}} (f : T ⟶ T') (j : J) :
    atLabel T j ≫ (labelSpace J ◁ f) = f ≫ atLabel T' j :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- The members of the map given by a family. -/
theorem atLabel_labelledMap (f : J → (T ⟶ Y)) (j : J) : atLabel T j ≫ labelledMap f = f j :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Families with the same members are equal. -/
theorem labelled_ext {a b : labelSpace J ⊗ T ⟶ Y} (h : ∀ j, atLabel T j ≫ a = atLabel T j ≫ b) :
    a = b :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (h x.1.down) d) x.2

/-- Maps to a space of families are equal if their members are. -/
theorem mapOver_labelSpace_ext {p : labelSpace J ⟶ S} {q : Y ⟶ S} {f g : T ⟶ mapOver p q}
    (h : ∀ j, f ≫ atLabel _ j ≫ mapOver.ev p q = g ≫ atLabel _ j ≫ mapOver.ev p q) : f = g :=
  mapOver.hom_ext _ _ (labelled_ext fun j => by
    simpa only [← atLabel_whiskerLeft, ← Category.assoc] using h j)

variable {k : Type u} [CommRing k] {W B : Prestack k}

/-- The family of the images of a point over an algebra. -/
def fibreFamily (p : J → (B ⟶ W)) (A : (animatedAlgebras k) _⦋0⦌) :
    pullback B.proj (SSet.const (X := Δ[0]) A) ⟶
      mapOver (SSet.const A : labelSpace J ⟶ animatedAlgebras k) W.proj :=
  mapOver.curry _ _ (labelledMap fun j => pullback.fst _ _ ≫ Prestack.Hom.points (p j))
    ((labelledMap_comp (h := SSet.const A) fun j => by
      rw [Category.assoc, Prestack.Hom.points_proj, pullback.condition, SSet.comp_const]).trans
      (by rw [SSet.comp_const, SSet.comp_const]))

/-- The member of the family of a point. -/
theorem fibreFamily_ev (p : J → (B ⟶ W)) (A : (animatedAlgebras k) _⦋0⦌) (j : J) :
    fibreFamily p A ≫ atLabel _ j ≫ mapOver.ev _ W.proj =
      pullback.fst _ _ ≫ Prestack.Hom.points (p j) := by
  rw [← Category.assoc, ← atLabel_whiskerLeft, Category.assoc, fibreFamily,
    mapOver.whiskerLeft_curry_ev, atLabel_labelledMap]

/-- The power of a prestack by a set of labels. -/
def labelPower (J : Type u) (W : Prestack k) : Prestack k :=
  ⟨fibrewisePower (labelSpace J) W.obj, fibrewisePower.leftFibrations_hom W.property _⟩

/-- The member of a point of the power. -/
def labelPower.eval (W : Prestack k) (j : J) : labelPower J W ⟶ W :=
  ObjectProperty.homMk (Over.homMk (atLabel _ j ≫ fibrewisePower.ev (labelSpace J) W.obj)
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibrewisePower.ev_hom _ W.obj)).trans
      ((lift_snd_assoc _ _ _).trans (Category.id_comp _)))))

/-- The members of the map to the power of a family. -/
theorem labelPower.lift_eval {T : Over (animatedAlgebras k)} (Φ : labelSpace J ⊗ T.left ⟶ W.points)
    (h : Φ ≫ W.obj.hom = snd _ _ ≫ T.hom) (j : J) :
    (fibrewisePower.lift Φ h).left ≫ Prestack.Hom.points (eval W j) = atLabel _ j ≫ Φ := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (atLabel_whiskerLeft _ j).symm).trans
    ((Category.assoc _ _ _).trans ?_))
  exact congrArg (atLabel _ j ≫ ·) (fibrewisePower.lift_ev Φ h)

/-- Maps to the power are equal if their members are. -/
theorem labelPower.hom_ext {f g : T ⟶ (labelPower J W).points}
    (h : f ≫ (labelPower J W).proj = g ≫ (labelPower J W).proj)
    (h' : ∀ j, f ≫ Prestack.Hom.points (eval W j) = g ≫ Prestack.Hom.points (eval W j)) :
    f = g := by
  refine congrArg CommaMorphism.left (fibrewisePower.hom_ext (K := labelSpace J) (X := W.obj)
    (f := (Over.homMk f rfl : Over.mk (f ≫ (labelPower J W).proj) ⟶ (labelPower J W).obj))
    (g := Over.homMk g h.symm) (labelled_ext fun j => ?_))
  exact h' j

/-- **The points of a product over an algebra are the families of points of the factors.** -/
theorem isIso_fibreFamily {p : J → (B ⟶ W)} (hB : IsLimit (Fan.mk B p))
    (A : (animatedAlgebras k) _⦋0⦌) : IsIso (fibreFamily p A) := by
  let v : labelPower J W ⟶ B := hB.lift (Fan.mk _ (labelPower.eval W))
  have hv (j : J) : v ≫ p j = labelPower.eval W j := hB.fac _ ⟨j⟩
  have hp : labelledMap (fun j => Prestack.Hom.points (p j)) ≫ W.obj.hom = snd _ _ ≫ B.obj.hom :=
    labelledMap_comp fun j => Prestack.Hom.points_proj (p j)
  let u : B ⟶ labelPower J W := ObjectProperty.homMk (fibrewisePower.lift _ hp)
  have hu (j : J) : u ≫ labelPower.eval W j = p j :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext
      ((labelPower.lift_eval _ hp j).trans (atLabel_labelledMap _ j)))
  have huv : u ≫ v = 𝟙 B := hB.hom_ext fun ⟨j⟩ => by
    exact (Category.assoc _ _ _).trans ((congrArg (u ≫ ·) (hv j)).trans
      ((hu j).trans (Category.id_comp _).symm))
  let M := mapOver (SSet.const A : labelSpace J ⟶ animatedAlgebras k) W.proj
  let ε : Over.mk (SSet.const A : M ⟶ animatedAlgebras k) ⟶ (labelPower J W).obj :=
    fibrewisePower.lift (mapOver.ev _ W.proj) (by
      rw [mapOver.ev_comp, SSet.comp_const]
      exact (SSet.comp_const _ _).symm)
  have hε (j : J) : ε.left ≫ Prestack.Hom.points (labelPower.eval W j) =
      atLabel M j ≫ mapOver.ev _ W.proj := labelPower.lift_eval _ _ j
  refine ⟨pullback.lift (ε.left ≫ Prestack.Hom.points v) (SSet.stdSimplex.isTerminalObj₀.from _) ?_,
    pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _),
    mapOver_labelSpace_ext fun j => ?_⟩
  · rw [Category.assoc, Prestack.Hom.points_proj, SSet.comp_const]
    exact Over.w ε
  · rw [Category.assoc, pullback.lift_fst, Category.id_comp, ← Category.assoc,
      show fibreFamily p A ≫ ε.left = pullback.fst _ _ ≫ Prestack.Hom.points u from
        labelPower.hom_ext ?_ fun j => ?_, Category.assoc]
    · exact (congrArg (_ ≫ Prestack.Hom.points ·) huv).trans (Category.comp_id _)
    · rw [Category.assoc, Category.assoc, Prestack.Hom.points_proj, pullback.condition,
        SSet.comp_const]
      exact (congrArg (fibreFamily p A ≫ ·) (Over.w ε)).trans (SSet.comp_const _ _)
    · rw [Category.assoc, Category.assoc, hε, fibreFamily_ev]
      exact (congrArg (_ ≫ Prestack.Hom.points ·) (hu j)).symm
  · rw [Category.assoc, fibreFamily_ev, pullback.lift_fst_assoc, Category.id_comp]
    exact (Category.assoc _ _ _).trans
      ((congrArg (ε.left ≫ Prestack.Hom.points ·) (hv j)).trans (hε j))

end SatakeTheory

end

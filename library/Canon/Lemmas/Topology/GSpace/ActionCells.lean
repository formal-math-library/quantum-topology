import Canon.Lemmas.CategoryTheory.CellComplexClass
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Category.TopCat.Adjunctions
import Mathlib.Topology.Category.TopCat.Sphere
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Spaces with an action of a topological group: cells, lifts and fixed points

Auxiliary facts on full subcategories of `Action TopCat G`: maps out of empty objects, the
action of an element of a commutative group as an endomorphism, and the two ways in which a
relative cell complex inherits a property of its cells (a trivial action, by the extension
lemma; a free action, by lifting against `G` with the indiscrete topology).
-/

universe t u

open CategoryTheory HomotopicalAlgebra MorphismProperty

namespace TopCat

/-- The boundary of the disk of dimension `0` is empty. -/
instance isEmpty_diskBoundary_zero : IsEmpty (diskBoundary.{u} 0) := ⟨by
  rintro ⟨⟨p, hp⟩⟩
  simp [EuclideanSpace.norm_eq] at hp⟩

/-- The disk of dimension `0` has a point. -/
instance nonempty_disk_zero : Nonempty (disk.{u} 0) :=
  ⟨⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩⟩

/-- The disk of dimension `0` has at most one point. -/
instance subsingleton_disk_zero : Subsingleton (disk.{u} 0) := ⟨by
  rintro ⟨⟨a, _⟩⟩ ⟨⟨b, _⟩⟩
  obtain rfl : a = b := PiLp.ext fun i => i.elim0
  rfl⟩

/-- The boundary of a disk of positive dimension is not empty. -/
instance nonempty_diskBoundary_succ (n : ℕ) : Nonempty (diskBoundary.{u} (n + 1)) :=
  ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩⟩

end TopCat

/-- The homeomorphism from `G × X` to the disjoint union of copies of `X` indexed by `G`, for a
discrete space `G`. -/
def Homeomorph.prodSigmaOfDiscrete (G X : Type*) [TopologicalSpace G] [DiscreteTopology G]
    [TopologicalSpace X] : G × X ≃ₜ (Σ _ : G, X) where
  toFun p := ⟨p.1, p.2⟩
  invFun s := (s.1, s.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_prod_of_discrete_left.2 fun g =>
    continuous_sigmaMk (σ := fun _ : G => X) (i := g)
  continuous_invFun := continuous_sigma fun _ => continuous_const.prodMk continuous_id

namespace Action

variable (G : Type u) [Group G]

/-- A space with empty underlying space, on which `G` acts, is an initial object. -/
def isInitialOfIsEmpty {G : Type u} [Group G] (E : Action TopCat.{u} G) [IsEmpty E.V] :
    Limits.IsInitial E :=
  Limits.IsInitial.ofUniqueHom
    (fun Z => Action.Hom.mk (M := E) (N := Z)
      (TopCat.ofHom ⟨fun y => isEmptyElim y, continuous_of_const fun y => isEmptyElim y⟩)
      (fun _ => TopCat.ext fun y => isEmptyElim y))
    (fun _ _ => Action.hom_ext _ _ (TopCat.ext fun y => isEmptyElim y))

/-- The group `G`, with its topology, on which `G` acts by left multiplication. -/
def topLeftRegular [TopologicalSpace G] [ContinuousMul G] : Action TopCat.{u} G where
  V := TopCat.of G
  ρ :=
    { toFun g := TopCat.ofHom ⟨fun h => g * h, by fun_prop⟩
      map_one' := TopCat.ext fun h => one_mul h
      map_mul' g g' := TopCat.ext fun h => mul_assoc g g' h }

/-- The group `G`, with the indiscrete topology, on which `G` acts by left multiplication. -/
def indiscreteLeftRegular : Action TopCat.{u} G where
  V := TopCat.trivial.obj G
  ρ :=
    { toFun g := TopCat.ofHom (X := TopCat.trivial.obj G) (Y := TopCat.trivial.obj G)
        ⟨fun h : G => g * h, continuous_top⟩
      map_one' := TopCat.ext fun h : G => one_mul h
      map_mul' g g' := TopCat.ext fun h : G => mul_assoc g g' h }

/-- The group `G`, with the discrete topology, on which `G` acts by left multiplication. -/
def discreteLeftRegular : Action TopCat.{u} G where
  V := TopCat.discrete.obj G
  ρ :=
    { toFun g := TopCat.ofHom (X := TopCat.discrete.obj G) (Y := TopCat.discrete.obj G)
        ⟨fun h : G => g * h, continuous_bot⟩
      map_one' := TopCat.ext fun h : G => one_mul h
      map_mul' g g' := TopCat.ext fun h : G => mul_assoc g g' h }

/-- The space of `discreteLeftRegular G` is discrete. -/
instance discreteTopology_discreteLeftRegular : DiscreteTopology (discreteLeftRegular G).V :=
  ⟨rfl⟩

variable {G} {P : ObjectProperty (Action TopCat.{u} G)}

/-- The map from an object with empty space to any object. -/
def homOfIsEmpty (E X : P.FullSubcategory) [IsEmpty E.obj.V] : E ⟶ X :=
  ObjectProperty.homMk
    ⟨TopCat.ofHom ⟨fun e => isEmptyElim e, continuous_of_const fun e => isEmptyElim e⟩,
      fun _ => TopCat.ext fun e => isEmptyElim e⟩

/-- Two maps out of an object with empty space are equal. -/
theorem hom_ext_of_isEmpty {E X : P.FullSubcategory} [IsEmpty E.obj.V] (f f' : E ⟶ X) :
    f = f' :=
  ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun e => isEmptyElim e))

/-- Two objects with empty spaces are isomorphic. -/
def isoOfIsEmpty (E E' : P.FullSubcategory) [IsEmpty E.obj.V] [IsEmpty E'.obj.V] : E ≅ E' where
  hom := homOfIsEmpty E E'
  inv := homOfIsEmpty E' E
  hom_inv_id := hom_ext_of_isEmpty _ _
  inv_hom_id := hom_ext_of_isEmpty _ _

/-- The value of a map at a translate of a point is the translate of its value. -/
theorem hom_apply_smul {X Y : P.FullSubcategory} (f : X ⟶ Y) (g : G) (x : X.obj.V) :
    f.hom.hom ((X.obj.ρ g).hom x) = (Y.obj.ρ g).hom (f.hom.hom x) :=
  ConcreteCategory.congr_hom (f.hom.comm g) x

variable (P) in
/-- The map from `G` with the indiscrete topology to the point. -/
def indiscreteToPoint (hZ : P (indiscreteLeftRegular G))
    (hT : P (Action.trivial G (TopCat.of PUnit.{u + 1}))) :
    (⟨indiscreteLeftRegular G, hZ⟩ : P.FullSubcategory) ⟶ ⟨Action.trivial G (TopCat.of PUnit), hT⟩ :=
  ObjectProperty.homMk ⟨TopCat.ofHom (X := TopCat.trivial.obj G) (Y := TopCat.of PUnit)
    ⟨fun _ => PUnit.unit, continuous_const⟩, fun _ => rfl⟩

/-- The map from any object to the point. -/
def toTrivialPoint (X : P.FullSubcategory) (hT : P (Action.trivial G (TopCat.of PUnit.{u + 1}))) :
    X ⟶ ⟨Action.trivial G (TopCat.of PUnit), hT⟩ :=
  ObjectProperty.homMk ⟨TopCat.ofHom ⟨fun _ => PUnit.unit, continuous_const⟩, fun _ => rfl⟩

/-- If the map from an object with empty space to `X` lifts against the map from `G` with the
indiscrete topology to the point, then no element of `G` other than `1` fixes a point of `X`. -/
theorem eq_one_of_smul_eq_of_hasLiftingProperty (hZ : P (indiscreteLeftRegular G))
    (hT : P (Action.trivial G (TopCat.of PUnit.{u + 1}))) {E X : P.FullSubcategory}
    [IsEmpty E.obj.V] (f : E ⟶ X) [HasLiftingProperty f (indiscreteToPoint P hZ hT)] (g : G)
    (x : X.obj.V) (hx : (X.obj.ρ g).hom x = x) : g = 1 := by
  have sq : CommSq (homOfIsEmpty E ⟨indiscreteLeftRegular G, hZ⟩) f (indiscreteToPoint P hZ hT)
      (toTrivialPoint X hT) := ⟨hom_ext_of_isEmpty _ _⟩
  have h := hom_apply_smul sq.lift g x
  rw [hx] at h
  exact mul_eq_right.1 h.symm

/-- If the map from an object with empty space to `X` lifts against itself, the space of `X` is
empty. -/
theorem isEmpty_of_hasLiftingProperty_self {E X : P.FullSubcategory} [IsEmpty E.obj.V]
    (f : E ⟶ X) [HasLiftingProperty f f] : IsEmpty X.obj.V :=
  have sq : CommSq (𝟙 E) f f (𝟙 X) := ⟨by simp⟩
  Function.isEmpty sq.lift.hom.hom

/-- A map whose source has a point lifts against every map whose source has none. -/
theorem hasLiftingProperty_of_nonempty_of_isEmpty {A B E X : P.FullSubcategory}
    [Nonempty A.obj.V] [IsEmpty E.obj.V] (c : A ⟶ B) (p : E ⟶ X) : HasLiftingProperty c p :=
  ⟨fun {u} _ _ => (‹Nonempty A.obj.V›.elim fun a => isEmptyElim (u.hom.hom a))⟩

end Action

namespace Action

variable {G : Type u} [CommGroup G] {P : ObjectProperty (Action TopCat.{u} G)}

/-- The action of an element of a commutative group, as a map from an object to itself. -/
def smulHom (X : P.FullSubcategory) (g : G) : X ⟶ X :=
  ObjectProperty.homMk ⟨X.obj.ρ g, fun g' => by
    simpa [End.mul_def] using congrArg X.obj.ρ (mul_comm g g')⟩

/-- Over a commutative group, if the group acts trivially on the targets of all cells, it acts
trivially on every object built from an empty one by attaching cells. -/
theorem smul_eq_self_of_cells {α : Type t} {A B : α → P.FullSubcategory} (c : ∀ a, A a ⟶ B a)
    (hB : ∀ a g (b : (B a).obj.V), ((B a).obj.ρ g).hom b = b) {E X : P.FullSubcategory}
    [IsEmpty E.obj.V] (f : E ⟶ X)
    (hf : (coproducts.{u} (ofHoms c)).pushouts.transfiniteCompositions.{u} f) (g : G)
    (x : X.obj.V) : (X.obj.ρ g).hom x = x := by
  obtain ⟨J, _, _, _, _, ⟨k⟩⟩ := (exists_relativeCellComplex_iff c f).2 hf
  have h : smulHom X g = 𝟙 X := k.hom_ext (hom_ext_of_isEmpty _ _) fun γ =>
    ObjectProperty.hom_ext _ (Action.hom_ext _ _ (TopCat.ext fun b => by
      change (X.obj.ρ g).hom (γ.ι.hom.hom b) = γ.ι.hom.hom b
      rw [← hom_apply_smul, hB]))
  exact congrArg (fun φ : X ⟶ X => φ.hom.hom x) h

end Action

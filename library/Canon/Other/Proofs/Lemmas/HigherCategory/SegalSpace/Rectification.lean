import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.MappingSpace.Invariance
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.CellAdjointsBasic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.LabelledNerve

/-!
# Rectification of homotopy discrete multi-simplicial spaces

A multi-simplicial space with homotopy discrete levels is levelwise weakly equivalent to the
discrete one of its components. A map from it to an injectively fibrant one is thus, up to paths,
one from the components, where equations between simplices hold exactly.

## Main declarations

* `Canon.MultiSimplicialSpace.toComponents`: the map to the discrete space of components.
* `Canon.MultiSimplicialSpace.exists_map_components`: maps out of it factor through the components
  up to paths.
* `Canon.MultiSimplicialSpace.HasAdjointsAt.of_rectification`: a cell whose component has adjoints
  among the components has them in every injectively fibrant space it maps to.
* `Canon.MultiSimplicialSpace.liftHom`: a map into a space of morphisms from one of discrete levels
  is given by its ends on vertices.
-/

open CategoryTheory Opposite Simplicial

namespace Canon.MultiSimplicialSpace

variable {n : ℕ}

/-- The map from a multi-simplicial space to the discrete one of its components. -/
def toComponents (W : MultiSimplicialSpace.{0} n) :
    W ⟶ discreteMultiSpace (W ⋙ SSet.π₀Functor) where
  app A := toDiscrete id
  naturality A B f := discreteSSet_hom_ext fun x ↦ by
    refine (toDiscrete_app_zero id _).trans ?_
    refine (SSet.mapπ₀_mk (W.map f) x).symm.trans ?_
    exact congrArg (SSet.mapπ₀ (W.map f)) (toDiscrete_app_zero id x).symm

/-- A vertex goes to its component. -/
theorem toComponents_app_apply (W : MultiSimplicialSpace.{0} n) (A : (MultiSimplex n)ᵒᵖ)
    (w : (W.obj A) _⦋0⦌) : ((toComponents W).app A).app _ w = SSet.π₀.mk w :=
  toDiscrete_app_zero id w

/-- A space with homotopy discrete levels is levelwise weakly equivalent to its components. -/
theorem isLevelwiseWeakEquivalence_toComponents {W : MultiSimplicialSpace.{0} n}
    (hW : ∀ A, IsHomotopyDiscrete (W.obj A)) : IsLevelwiseWeakEquivalence (toComponents W) :=
  fun A ↦ (hW A).toDiscrete_id

/-- A map from a space with homotopy discrete levels to an injectively fibrant one is, up to paths,
one from the components. -/
theorem exists_map_components {W R : MultiSimplicialSpace.{0} n}
    (hW : ∀ A, IsHomotopyDiscrete (W.obj A)) (hR : IsInjectivelyFibrant R) (Φ : W ⟶ R) :
    ∃ g : discreteMultiSpace (W ⋙ SSet.π₀Functor) ⟶ R, ∀ (A : (MultiSimplex n)ᵒᵖ)
      (w : (W.obj A) _⦋0⦌),
      SSet.π₀.mk ((g.app A).app _ (SSet.π₀.mk w)) = SSet.π₀.mk ((Φ.app A).app _ w) := by
  obtain ⟨c, hc⟩ := (mapSpace.isWeakEquivalence_precomp_of_levelwise
    (isLevelwiseWeakEquivalence_toComponents hW) hR).bijective_mapπ₀.2
      (SSet.π₀.mk (mapSpace.ofHom Φ))
  obtain ⟨v, rfl⟩ := c.mk_surjective
  obtain ⟨g, rfl⟩ := mapSpace.ofHom_surjective v
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at hc
  refine ⟨g, fun A w ↦ ?_⟩
  have h := congrArg (SSet.mapπ₀ (evalVertex w _)) (mapSpace.isHomotopic_app_of_π₀_eq hR hc A)
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, evalVertex_ihomVertex, evalVertex_ihomVertex] at h
  rw [← toComponents_app_apply W A w]
  exact h

/-- A map into the morphisms from `x` to `y` of a space with discrete levels: one into the first
slice which sends the vertices to simplices with ends `x` and `y`. -/
def liftHom {S : (MultiSimplex (n + 1))ᵒᵖ ⥤ Type} {Z : MultiSimplicialSpace.{0} n}
    {x y : (discreteMultiSpace S).Object}
    (φ : Z ⟶ (discreteMultiSpace S).slice.obj (op ⦋1⦌))
    (hs : ∀ (k : MultiSimplex n) (z : (Z.obj (op k)) _⦋0⦌),
      ((discreteMultiSpace S).sourceMap.app (op k)).app _ ((φ.app (op k)).app _ z) =
        objectSimplex x k)
    (ht : ∀ (k : MultiSimplex n) (z : (Z.obj (op k)) _⦋0⦌),
      ((discreteMultiSpace S).targetMap.app (op k)).app _ ((φ.app (op k)).app _ z) =
        objectSimplex y k) :
    Z ⟶ Hom x y where
  app k := SSet.Subcomplex.lift (φ.app k) (fun l ↦ by
    rintro _ ⟨z, rfl⟩
    have key : ∀ (o : (discreteMultiSpace S).Object)
        (F : (discreteMultiSpace S).slice.obj (op ⦋1⦌) ⟶
          (discreteMultiSpace S).slice.obj (op ⦋0⦌)),
        (∀ z, (F.app k).app _ ((φ.app k).app _ z) = objectSimplex o k.unop) →
        (F.app k).app l ((φ.app k).app l z) ∈
          (SSet.Subcomplex.ofSimplex (objectSimplex o k.unop)).obj l := fun o F h ↦ by
      refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
        ⟨SimplexCategory.const _ _ 0, ?_⟩
      refine (h (firstVertex z)).symm.trans ?_
      exact NatTrans.naturality_apply (φ.app k ≫ F.app k)
        (SimplexCategory.const ⦋0⦌ l.unop 0).op z
    exact ⟨key x _ (hs k.unop), key y _ (ht k.unop)⟩)
  naturality k k' g := by
    ext m σ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (φ.naturality g) m) σ

/-- A cell whose component has the property among the components has it in every injectively
fibrant space the cell maps to. -/
theorem HoldsAt.of_rectification
    {P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
      (Hom x y).Object → Prop}
    (hP : IsPairStable P) {k : ℕ} {W R : MultiSimplicialSpace.{0} n}
    (hW : ∀ A, IsHomotopyDiscrete (W.obj A)) (hR : IsInjectivelyFibrant R) (Φ : W ⟶ R)
    {w : (W.obj (op (MultiSimplex.cell k n))) _⦋0⦌}
    (h : HoldsAt P k (discreteMultiSpace (W ⋙ SSet.π₀Functor)) (SSet.π₀.mk w)) :
    HoldsAt P k R ((Φ.app _).app _ w) := by
  obtain ⟨g, hg⟩ := exists_map_components hW hR Φ
  exact (h.map hP g).congr (hg _ w)

/-- A cell whose component has a right adjoint among the components has one in every injectively
fibrant space the cell maps to. -/
theorem HasRightAdjointAt.of_rectification {k : ℕ} {W R : MultiSimplicialSpace.{0} n}
    (hW : ∀ A, IsHomotopyDiscrete (W.obj A)) (hR : IsInjectivelyFibrant R) (Φ : W ⟶ R)
    {w : (W.obj (op (MultiSimplex.cell k n))) _⦋0⦌}
    (h : HasRightAdjointAt k (discreteMultiSpace (W ⋙ SSet.π₀Functor)) (SSet.π₀.mk w)) :
    HasRightAdjointAt k R ((Φ.app _).app _ w) :=
  HoldsAt.of_rectification isPairStable_right hW hR Φ h

/-- A cell whose component has a left adjoint among the components has one in every injectively
fibrant space the cell maps to. -/
theorem HasLeftAdjointAt.of_rectification {k : ℕ} {W R : MultiSimplicialSpace.{0} n}
    (hW : ∀ A, IsHomotopyDiscrete (W.obj A)) (hR : IsInjectivelyFibrant R) (Φ : W ⟶ R)
    {w : (W.obj (op (MultiSimplex.cell k n))) _⦋0⦌}
    (h : HasLeftAdjointAt k (discreteMultiSpace (W ⋙ SSet.π₀Functor)) (SSet.π₀.mk w)) :
    HasLeftAdjointAt k R ((Φ.app _).app _ w) :=
  HoldsAt.of_rectification isPairStable_left hW hR Φ h

/-- A cell whose component has both adjoints among the components has both in every injectively
fibrant space the cell maps to. -/
theorem HasAdjointsAt.of_rectification {k : ℕ} {W R : MultiSimplicialSpace.{0} n}
    (hW : ∀ A, IsHomotopyDiscrete (W.obj A)) (hR : IsInjectivelyFibrant R) (Φ : W ⟶ R)
    {w : (W.obj (op (MultiSimplex.cell k n))) _⦋0⦌}
    (h : HasAdjointsAt k (discreteMultiSpace (W ⋙ SSet.π₀Functor)) (SSet.π₀.mk w)) :
    HasAdjointsAt k R ((Φ.app _).app _ w) :=
  ⟨HasRightAdjointAt.of_rectification hW hR Φ h.1,
    HasLeftAdjointAt.of_rectification hW hR Φ h.2⟩

end Canon.MultiSimplicialSpace

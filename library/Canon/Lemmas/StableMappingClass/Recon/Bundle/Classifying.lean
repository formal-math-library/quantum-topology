/-
The classifying map of the bundle of a simplicial group acting on a space.
-/
import Canon.Lemmas.StableMappingClass.Recon.Bundle.PathCover
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The classifying map of the bundle

When the space is path connected, the semidirect product of the simplicial group with the
fundamental group acts freely on the pairs of a simplex of `E` and a lifted simplex, with the
total space as quotient.  So when `E`, the kernel of the class map and the path cover are
trivially fibrant, the total space has a trivial fibration to the bar construction of the
semidirect product, under which the section of the base point is `inr`.

## Main definitions

* `StableMappingClass.Recon.PointAction.bundleGroup`: the semidirect product.
* `StableMappingClass.Recon.PointAction.lifted`: the free action.

## Main results

* `StableMappingClass.Recon.PointAction.nonempty_homotopy_baseSection`: the section is `inr`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableMappingClass.Classifying

noncomputable section

namespace StableMappingClass.Recon

/-- A product of trivially fibrant simplicial sets is trivially fibrant. -/
theorem trivialFibrations_toUnit_tensor {X Z : SSet.{0}}
    (hX : SSet.trivialFibrations (toUnit X)) (hZ : SSet.trivialFibrations (toUnit Z)) :
    SSet.trivialFibrations (toUnit (X ⊗ Z : SSet.{0})) := by
  rw [SSet.trivialFibrations_toUnit_iff_boundary]
  intro n s
  obtain ⟨a, ha⟩ := (SSet.trivialFibrations_toUnit_iff_boundary X).1 hX n (s ≫ fst X Z)
  obtain ⟨b, hb⟩ := (SSet.trivialFibrations_toUnit_iff_boundary Z).1 hZ n (s ≫ snd X Z)
  refine ⟨lift a b, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
  · rw [Category.assoc, lift_fst, ha]
  · rw [Category.assoc, lift_snd, hb]

namespace PointAction

variable {E Q : SSet.{0}} {G : Type} [Group G] {A : SimplicialAction E Q G}
  {Y : Type} [TopologicalSpace Y] {y₀ : Y} (P : PointAction A y₀)

/-- The group of the bundle. -/
abbrev bundleGroup : Type :=
  SemidirectProduct (FundamentalGroup Y y₀) G P.hom

/-- The group acting in one degree. -/
abbrev liftedSym (d : SimplexCategoryᵒᵖ) : Type :=
  SemidirectProduct (FundamentalGroup Y y₀) (A.sym.obj d) (P.hom.comp (A.component d))

/-- An operator on the acting groups. -/
def liftedSymMap {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') : P.liftedSym d →* P.liftedSym d' :=
  SemidirectProduct.map (MonoidHom.id _) (A.sym.map θ).hom fun a => MonoidHom.ext fun γ => by
    show P.hom (A.component d a) γ = P.hom (A.component d' (A.sym.map θ a)) γ
    rw [A.component_map]

/-- The action of the semidirect product on pairs, one degree at a time. -/
def liftedAct (d : SimplexCategoryᵒᵖ) (u : P.liftedSym d)
    (z : E.obj d × LiftedSimplex y₀ d) : E.obj d × LiftedSimplex y₀ d :=
  (A.act d u.right z.1, PathCover.deck u.left (P.moveLift d u.right z.2))

/-- The projection of pairs to the total space. -/
def liftedProj : E ⊗ PathCover y₀ ⟶ P.total where
  app d := ↾fun z : E.obj d × LiftedSimplex y₀ d => P.orbit z.1 z.2.point
  naturality _ _ _ := rfl

variable [PathConnectedSpace Y]

/-- **The free action with the total space as quotient.** -/
def lifted : SimplicialAction (E ⊗ PathCover y₀) P.total P.bundleGroup where
  sym :=
    { obj d := GrpCat.of (P.liftedSym d)
      map θ := GrpCat.ofHom (P.liftedSymMap θ)
      map_id d := GrpCat.hom_ext (MonoidHom.ext fun u => SemidirectProduct.ext rfl
        (ConcreteCategory.congr_hom (A.sym.map_id d) u.right))
      map_comp θ θ' := GrpCat.hom_ext (MonoidHom.ext fun u => SemidirectProduct.ext rfl
        (ConcreteCategory.congr_hom (A.sym.map_comp θ θ') u.right)) }
  proj := P.liftedProj
  act := P.liftedAct
  act_one d z := Prod.ext (A.act_one d _) (by
    show PathCover.deck 1 (P.moveLift d 1 z.2) = z.2
    exact (congrArg (PathCover.deck 1) (P.moveLift_one _)).trans (PathCover.deck_one _))
  act_mul d u v z := Prod.ext (A.act_mul d _ _ _) (by
    show PathCover.deck (u.left * P.hom (A.component d u.right) v.left)
        (P.moveLift d (u.right * v.right) z.2) =
      PathCover.deck u.left (P.moveLift d u.right (PathCover.deck v.left
        (P.moveLift d v.right z.2)))
    exact ((PathCover.deck_mul _ _ _).trans (congrArg (fun L => PathCover.deck u.left
      (PathCover.deck _ L)) (P.moveLift_mul _ _ _))).trans
        (congrArg (PathCover.deck u.left) (P.moveLift_deck _ _ _)).symm)
  act_map {d d'} θ u z := Prod.ext (A.act_map θ _ _) (by
    show (PathCover.deck u.left (P.moveLift d u.right z.2)).comp θ =
      PathCover.deck u.left (P.moveLift d' (A.sym.map θ u.right) (z.2.comp θ))
    exact (PathCover.comp_deck _ _ _).trans
      (congrArg (PathCover.deck u.left) (P.comp_moveLift _ _ _)))
  free d u z h := by
    have hr : u.right = 1 := A.free d _ _ (congrArg Prod.fst h)
    refine SemidirectProduct.ext (PathCover.eq_one_of_deck_eq (L := z.2) ?_) hr
    have h2 : PathCover.deck u.left (P.moveLift d u.right z.2) = z.2 := congrArg Prod.snd h
    rw [hr] at h2
    exact (congrArg (PathCover.deck u.left) (P.moveLift_one _).symm).trans h2
  surjective d q := by
    induction q using Quotient.inductionOn with
    | h z =>
      obtain ⟨L, hL⟩ := PathCover.exists_lift (y₀ := y₀) z.2
      exact ⟨(z.1, L), congrArg (P.orbit z.1) hL⟩
  orbit d z w := by
    refine P.orbit_eq_iff.trans ⟨fun ⟨a, h₁, h₂⟩ => ?_, fun ⟨u, h⟩ => ⟨u.right,
      congrArg Prod.fst h, congrArg LiftedSimplex.point (congrArg Prod.snd h :
        PathCover.deck u.left (P.moveLift d u.right z.2) = w.2)⟩⟩
    obtain ⟨γ, hγ⟩ := PathCover.exists_deck_eq (L := P.moveLift d a z.2) (L' := w.2) h₂
    exact ⟨⟨γ, a⟩, Prod.ext h₁ hγ⟩
  component d := SemidirectProduct.map (MonoidHom.id _) (A.component d) fun _ => rfl
  component_map θ u := SemidirectProduct.ext rfl (A.component_map θ u.right)
  component_surjective u := by
    obtain ⟨a, ha⟩ := A.component_surjective u.right
    exact ⟨⟨u.left, a⟩, SemidirectProduct.ext rfl ha⟩

/-- The kernel of the class map of the lifted action is that of the action. -/
def kernelIso : P.lifted.kernel ≅ A.kernel :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun u => ⟨u.1.right, congrArg SemidirectProduct.right u.2⟩
      invFun := fun a => ⟨⟨1, a.1⟩, SemidirectProduct.ext rfl a.2⟩
      left_inv := fun u => Subtype.ext (SemidirectProduct.ext
        (congrArg SemidirectProduct.left u.2).symm rfl)
      right_inv := fun _ => rfl }) fun _ => rfl

/-- **A classifying map of the bundle is a trivial fibration.** -/
theorem trivialFibrations_of_isClassifying (hE : SSet.trivialFibrations (toUnit E))
    (hA : SSet.trivialFibrations (toUnit A.kernel))
    (hY : SSet.trivialFibrations (toUnit (PathCover y₀))) {f : P.total ⟶ barSSet P.bundleGroup}
    (hf : P.lifted.freeQuotient.IsClassifying f) : SSet.trivialFibrations f := by
  refine P.lifted.freeQuotient.trivialFibrations_of_isClassifying
    (P.lifted.trivialFibrations_toUnit_kernelOrbits (trivialFibrations_toUnit_tensor hE hY) ?_) hf
  rw [SSet.trivialFibrations_toUnit_iff_boundary] at hA ⊢
  intro n s
  obtain ⟨b, hb⟩ := hA n (s ≫ P.kernelIso.hom)
  exact ⟨b ≫ P.kernelIso.inv, by rw [← Category.assoc, hb, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]⟩

/-- The constant lifted simplex at the base point. -/
def baseLift (d : SimplexCategoryᵒᵖ) : LiftedSimplex y₀ d where
  toFun _ := ⟨y₀, Path.Homotopic.Quotient.refl y₀⟩
  continuous_point := continuous_const
  compat s t := by
    show Path.Homotopic.Quotient.refl y₀ =
      (Path.Homotopic.Quotient.refl y₀).trans ((segClass s t).map (.const _ y₀))
    refine Eq.trans ?_ (Path.Homotopic.Quotient.refl_trans _).symm
    generalize segClass s t = p
    induction p using Path.Homotopic.Quotient.ind
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext rfl)

omit [PathConnectedSpace Y] in
/-- The base lift is fixed by the moving elements. -/
theorem moveLift_baseLift {d : SimplexCategoryᵒᵖ} (a : A.sym.obj d) :
    P.moveLift d a (baseLift d) = baseLift d :=
  LiftedSimplex.ext (funext fun s => by
    refine (sigma_cast_map_eq (f := P.moveAt d a s) (f' := P.moveAt d a s) (P.move_base d a s)
      (P.move_base d a s) (fun _ => rfl) (Path.Homotopic.Quotient.refl y₀)).trans ?_
    refine Sigma.ext (P.move_base d a s) ((Path.Homotopic.Quotient.cast_heq
      (γ := (Path.Homotopic.Quotient.refl y₀).map (P.moveAt d a s))
      (P.move_base d a s).symm rfl).trans ?_)
    show HEq (Path.Homotopic.Quotient.refl (P.moveAt d a s y₀)) (Path.Homotopic.Quotient.refl y₀)
    rw [show P.moveAt d a s y₀ = y₀ from P.move_base d a s])

/-- The section of the base point is the section of the groups. -/
theorem nonempty_homotopy_baseSection {f : P.total ⟶ barSSet P.bundleGroup}
    (hf : P.lifted.freeQuotient.IsClassifying f) {fQ : Q ⟶ barSSet G}
    (hfQ : A.freeQuotient.IsClassifying fQ) :
    Nonempty (SSet.Homotopy (fQ ≫ barMap (SemidirectProduct.inr : G →* P.bundleGroup))
      (P.baseSection ≫ f)) := by
  let u : E ⟶ E ⊗ PathCover y₀ :=
    { app := fun d => ↾fun x => (x, baseLift d)
      naturality := fun _ _ _ => rfl }
  refine A.nonempty_homotopy_natural P.lifted SemidirectProduct.inr
    (fun _ a => (SemidirectProduct.inr a : P.liftedSym _))
    (fun _ a => SemidirectProduct.ext rfl rfl)
    u P.baseSection ?_ (fun d a x => Prod.ext rfl ?_) hfQ hf
  · ext d x
    exact P.orbit_base_eq (A.surjective d _).choose_spec
  · show baseLift d = PathCover.deck 1 (P.moveLift d a (baseLift d))
    rw [P.moveLift_baseLift, PathCover.deck_one]

end PointAction

end StableMappingClass.Recon

/-
Simplicial groups acting on a space fibre by fibre, and the quotient of the product bundle.
-/
import Canon.Lemmas.StableMappingClass.Classifying.SimplicialAction
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# The bundle of a simplicial group acting on a space

Let a simplicial group act freely on `E` with quotient `Q`, and let each of its elements move the
points of a space `Y` continuously over the simplex, fixing a base point, so that the induced
automorphism of the fundamental group depends only on the class of the element.  The orbits of
pairs of a simplex of `E` and a singular simplex of `Y` form a simplicial set over `Q` with
fibre `Y`, with the base point as a section.

## Main definitions

* `StableMappingClass.Recon.PointAction A y₀`: the action on the space.
* `StableMappingClass.Recon.PointAction.total`, `proj`, `quot`: the bundle.
* `StableMappingClass.Recon.PointAction.baseSection`: the section of the base point.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableMappingClass.Classifying

noncomputable section

namespace StableMappingClass.Recon

/-- The topological simplex of an object of the simplex category. -/
abbrev Simp (d : SimplexCategoryᵒᵖ) : Type :=
  stdSimplex ℝ (Fin (d.unop.len + 1))

/-- The map of topological simplices of an operator. -/
def simpMap {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') : C(Simp d', Simp d) :=
  ⟨stdSimplex.map θ.unop, stdSimplex.continuous_map _⟩

/-- The identity operator gives the identity. -/
theorem simpMap_id (d : SimplexCategoryᵒᵖ) : simpMap (𝟙 d) = ContinuousMap.id (Simp d) :=
  ContinuousMap.ext fun s => stdSimplex.map_id_apply s

/-- A composite operator gives the composite. -/
theorem simpMap_comp {d d' d'' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (θ' : d' ⟶ d'') :
    simpMap (θ ≫ θ') = (simpMap θ).comp (simpMap θ') :=
  ContinuousMap.ext fun s => (stdSimplex.map_comp_apply θ'.unop.toOrderHom θ.unop.toOrderHom s).symm

variable {E Q : SSet.{0}} {G : Type} [Group G]

/-- An action on a space, over the simplices, of the simplicial group of a free action: the base
point is fixed and the class of an element gives its automorphism of the fundamental group. -/
structure PointAction (A : SimplicialAction E Q G) {Y : Type} [TopologicalSpace Y] (y₀ : Y) where
  /-- The motion of the points by an element. -/
  move : ∀ d, A.sym.obj d → C(Simp d × Y, Y)
  move_one : ∀ d s y, move d 1 (s, y) = y
  move_mul : ∀ d (a b : A.sym.obj d) s y, move d (a * b) (s, y) = move d a (s, move d b (s, y))
  move_map : ∀ {d d'} (θ : d ⟶ d') a s y,
    move d' (A.sym.map θ a) (s, y) = move d a (simpMap θ s, y)
  move_base : ∀ d a s, move d a (s, y₀) = y₀
  /-- The automorphisms of the fundamental group. -/
  hom : G →* MulAut (FundamentalGroup Y y₀)
  hom_component : ∀ d a s γ, hom (A.component d a) γ =
    FundamentalGroup.mapOfEq ((move d a).comp ((ContinuousMap.const Y s).prodMk (.id Y)))
      (move_base d a s) γ

namespace PointAction

variable {A : SimplicialAction E Q G} {Y : Type} [TopologicalSpace Y] {y₀ : Y}
  (P : PointAction A y₀)

/-- A singular simplex moved by an element. -/
def moveSimplex (d : SimplexCategoryᵒᵖ) (a : A.sym.obj d) (σ : C(Simp d, Y)) : C(Simp d, Y) :=
  (P.move d a).comp ((ContinuousMap.id _).prodMk σ)

theorem moveSimplex_apply (d : SimplexCategoryᵒᵖ) (a : A.sym.obj d) (σ : C(Simp d, Y))
    (s : Simp d) : P.moveSimplex d a σ s = P.move d a (s, σ s) :=
  rfl

/-- The diagonal orbits. -/
def setoid (d : SimplexCategoryᵒᵖ) : Setoid (E.obj d × C(Simp d, Y)) where
  r z w := ∃ a, A.act d a z.1 = w.1 ∧ P.moveSimplex d a z.2 = w.2
  iseqv :=
    { refl := fun z => ⟨1, A.act_one d _, ContinuousMap.ext fun s => P.move_one d s _⟩
      symm := fun {z w} ⟨a, h₁, h₂⟩ => ⟨a⁻¹, by
        rw [← h₁, ← A.act_mul, inv_mul_cancel, A.act_one], ContinuousMap.ext fun s => by
        rw [← h₂, moveSimplex_apply, moveSimplex_apply, ← P.move_mul, inv_mul_cancel, P.move_one]⟩
      trans := fun {z w u} ⟨a, h₁, h₂⟩ ⟨b, h₃, h₄⟩ => ⟨b * a, by rw [A.act_mul, h₁, h₃],
        ContinuousMap.ext fun s => by
          rw [← h₄, ← h₂, moveSimplex_apply, moveSimplex_apply, moveSimplex_apply,
            P.move_mul]⟩ }

/-- Moving a simplex commutes with the operators. -/
theorem moveSimplex_comp {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (a : A.sym.obj d)
    (σ : C(Simp d, Y)) :
    (P.moveSimplex d a σ).comp (simpMap θ) =
      P.moveSimplex d' (A.sym.map θ a) (σ.comp (simpMap θ)) :=
  ContinuousMap.ext fun s => (P.move_map θ a s _).symm

/-- The total space of the bundle. -/
def total : SSet.{0} where
  obj d := Quotient (P.setoid d)
  map {d d'} θ := ↾(Quotient.map (fun z => (E.map θ z.1, z.2.comp (simpMap θ)))
    fun z w ⟨a, h₁, h₂⟩ => ⟨A.sym.map θ a, by rw [← A.act_map, h₁],
      by rw [← P.moveSimplex_comp, h₂]⟩)
  map_id d := by
    ext z
    induction z using Quotient.inductionOn with
    | h z =>
      refine congrArg (Quotient.mk _) (Prod.ext (ConcreteCategory.congr_hom (E.map_id d) z.1) ?_)
      rw [simpMap_id]
      rfl
  map_comp θ θ' := by
    ext z
    induction z using Quotient.inductionOn with
    | h z =>
      refine congrArg (Quotient.mk _)
        (Prod.ext (ConcreteCategory.congr_hom (E.map_comp θ θ') z.1) ?_)
      rw [simpMap_comp]
      rfl

/-- The orbit of a pair. -/
def orbit {d : SimplexCategoryᵒᵖ} (x : E.obj d) (σ : C(Simp d, Y)) : P.total.obj d :=
  Quotient.mk (P.setoid d) (x, σ)

/-- Pairs with the same orbit. -/
theorem orbit_eq_iff {d : SimplexCategoryᵒᵖ} {x x' : E.obj d} {σ σ' : C(Simp d, Y)} :
    P.orbit x σ = P.orbit x' σ' ↔ ∃ a, A.act d a x = x' ∧ P.moveSimplex d a σ = σ' :=
  Quotient.eq

/-- The orbit map. -/
def quot : E ⊗ TopCat.toSSet.obj (TopCat.of Y) ⟶ P.total where
  app d := ↾fun z => P.orbit z.1 ((TopCat.of Y).toSSetObjEquiv d z.2)
  naturality _ _ _ := rfl

/-- The projection to the base. -/
def proj : P.total ⟶ Q where
  app d := ↾(Quotient.lift (fun z : E.obj d × C(Simp d, Y) => A.proj.app d z.1)
    fun z w ⟨a, h, _⟩ => (A.orbit d z.1 w.1).2 ⟨a, h⟩)
  naturality d d' θ := by
    ext z
    induction z using Quotient.inductionOn with
    | h z => exact NatTrans.naturality_apply A.proj θ z.1

/-- The orbit of the constant simplex at the base point depends only on the point of the base. -/
theorem orbit_base_eq {d : SimplexCategoryᵒᵖ} {x x' : E.obj d}
    (h : A.proj.app d x = A.proj.app d x') :
    P.orbit x (.const _ y₀) = P.orbit x' (.const _ y₀) := by
  obtain ⟨a, ha⟩ := (A.orbit d x x').1 h
  exact P.orbit_eq_iff.2 ⟨a, ha, ContinuousMap.ext fun s => P.move_base d a s⟩

/-- The section of the base point. -/
def baseSection : Q ⟶ P.total where
  app d := ↾fun q => P.orbit (A.surjective d q).choose (.const _ y₀)
  naturality d d' θ := by
    ext q
    refine P.orbit_base_eq ?_
    refine (A.surjective d' _).choose_spec.trans ?_
    rw [NatTrans.naturality_apply A.proj θ, (A.surjective d q).choose_spec]
    rfl

/-- A map out of the total space from a family on pairs that is invariant under the action. -/
def desc {Z : SSet.{0}} (f : ∀ d, E.obj d → C(Simp d, Y) → Z.obj d)
    (hf : ∀ {d d'} (θ : d ⟶ d') x σ, Z.map θ (f d x σ) = f d' (E.map θ x) (σ.comp (simpMap θ)))
    (hinv : ∀ d a x σ, f d (A.act d a x) (P.moveSimplex d a σ) = f d x σ) : P.total ⟶ Z where
  app d := ↾(Quotient.lift (fun z => f d z.1 z.2) fun z w ⟨a, h₁, h₂⟩ => by
    rw [← h₁, ← h₂, hinv])
  naturality d d' θ := by
    ext z
    induction z using Quotient.inductionOn with
    | h z => exact (hf θ z.1 z.2).symm

end PointAction

end StableMappingClass.Recon

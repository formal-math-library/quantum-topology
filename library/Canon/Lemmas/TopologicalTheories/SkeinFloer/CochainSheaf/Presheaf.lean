/-
The sheaf of singular cochains of a topological space.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Duality.SmallCochains
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# The sheaf of singular cochains

The cochains of the open sets of a space form a presheaf; its sheafification is the sheaf of
singular cochains.  A section of the sheaf is locally the image of a cochain, and two cochains
with the same image agree on small enough open sets.

## Main definitions

* `FarTopology.CochainSheaf.cochainPresheaf`, `FarTopology.CochainSheaf.cochainSheaf`.
* `FarTopology.CochainSheaf.toSection`: the section given by a cochain.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology Simplicial

noncomputable section

namespace FarTopology.CochainSheaf

variable (k : Type u) [CommRing k] {X : TopCat.{u}}

/-- The inclusion of a smaller open set. -/
abbrev incl {U W : Opens X} (h : W ≤ U) : C(W, U) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

variable (X) in
/-- The presheaf of singular cochains of degree `n`. -/
def cochainPresheaf (n : ℕ) : TopCat.Presheaf (ModuleCat.{u} k) X where
  obj U := ModuleCat.of k (singularCochain U.unop k n)
  map i := ModuleCat.ofHom (singularCochainMap k k n (incl i.unop.le))
  map_id _ := ModuleCat.hom_ext (singularCochainMap_id k k n)
  map_comp i j :=
    ModuleCat.hom_ext (singularCochainMap_comp k k n (incl i.unop.le) (incl j.unop.le))

variable (X) in
/-- The sheaf of singular cochains of degree `n`. -/
def cochainSheaf (n : ℕ) : TopCat.Sheaf (ModuleCat.{u} k) X :=
  (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k)).obj (cochainPresheaf k X n)

/-- Restriction of cochains to a smaller open set. -/
def cochainRes {n : ℕ} {U W : Opens X} (h : W ≤ U) :
    singularCochain U k n →ₗ[k] singularCochain W k n :=
  singularCochainMap k k n (incl h)

/-- Sections of the cochain sheaf. -/
abbrev Section (n : ℕ) (U : Opens X) : ModuleCat.{u} k :=
  (cochainSheaf k X n).obj.obj (op U)

/-- Restriction of sections of the cochain sheaf. -/
def sectionRes {n : ℕ} {U W : Opens X} (h : W ≤ U) : Section k n U →ₗ[k] Section k n W :=
  ((cochainSheaf k X n).obj.map (homOfLE h).op).hom

/-- The section given by a cochain. -/
def toSection {n : ℕ} (U : Opens X) : singularCochain U k n →ₗ[k] Section k n U :=
  ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cochainPresheaf k X n)).app
    (op U)).hom

variable {k} {n : ℕ} {U V W : Opens X}

/-- The section of a restricted cochain is the restricted section. -/
theorem toSection_cochainRes (h : W ≤ U) (φ : singularCochain U k n) :
    toSection k W (cochainRes k h φ) = sectionRes k h (toSection k U φ) :=
  ConcreteCategory.congr_hom
    ((CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cochainPresheaf k X n)).naturality
      (homOfLE h).op) φ

/-- Restricting sections twice. -/
theorem sectionRes_sectionRes (h : W ≤ V) (h' : V ≤ U) (s : Section k n U) :
    sectionRes k h (sectionRes k h' s) = sectionRes k (h.trans h') s :=
  (ConcreteCategory.congr_hom
    ((cochainSheaf k X n).obj.map_comp (homOfLE h').op (homOfLE h).op) s).symm

/-- Two sections that agree near every point are equal. -/
theorem eq_of_locally_eq {s t : Section k n U}
    (h : ∀ x ∈ U, ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧ sectionRes k hW s = sectionRes k hW t) :
    s = t := by
  choose W hW hxW he using fun x : U => h x x.2
  exact TopCat.Sheaf.eq_of_locally_eq' (cochainSheaf k X n) W U (fun x => homOfLE (hW x))
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s t he

/-- A section is locally given by cochains. -/
theorem exists_cochain_locally (s : Section k n U) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (h : W ≤ U), x ∈ W ∧
      ∃ φ : singularCochain W k n, toSection k W φ = sectionRes k h s := by
  obtain ⟨W, i, hi, hxW⟩ := (Presheaf.imageSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cochainPresheaf k X n)) s) x hx
  exact ⟨W, i.le, hxW, hi⟩

/-- Cochains with the same section agree near every point. -/
theorem exists_cochainRes_eq {φ ψ : singularCochain U k n}
    (h : toSection k U φ = toSection k U ψ) {x : X} (hx : x ∈ U) :
    ∃ (W : Opens X) (hW : W ≤ U), x ∈ W ∧ cochainRes k hW φ = cochainRes k hW ψ := by
  obtain ⟨W, i, hi, hxW⟩ := (Presheaf.equalizerSieve_mem (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) (cochainPresheaf k X n))
      (X := op U) φ ψ h) x hx
  exact ⟨W, i.le, hxW, hi⟩

/-- The image of a simplex of a smaller open set. -/
theorem cochainRes_apply (h : W ≤ U) (φ : singularCochain U k n)
    (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌) :
    cochainRes k h φ σ = φ (singularSimplexMap n (incl h) σ) :=
  rfl

/-- The simplex of a smaller open set with the given points. -/
def liftSimplex (W : Opens X) (σ : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌)
    (hσ : ∀ t, (SingularSimplex.toMap σ t : X) ∈ W) :
    (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌ :=
  SingularSimplex.ofMap ⟨fun t => ⟨SingularSimplex.toMap σ t, hσ t⟩,
    (continuous_subtype_val.comp (SingularSimplex.toMap σ).continuous).subtype_mk _⟩

/-- Lifting the image of a simplex gives it back. -/
theorem liftSimplex_singularSimplexMap (h : W ≤ U)
    (σ : (TopCat.toSSet.obj (TopCat.of W)) _⦋n⦌) (hσ : ∀ t,
      (SingularSimplex.toMap (singularSimplexMap n (incl h) σ) t : X) ∈ V) (h' : W ≤ V) :
    liftSimplex V (singularSimplexMap n (incl h) σ) hσ = singularSimplexMap n (incl h') σ :=
  (SingularSimplex.ofMap_toMap _).symm.trans
    (congrArg SingularSimplex.ofMap (by
      ext t
      simp only [liftSimplex, SingularSimplex.toMap_ofMap]
      rfl)) |>.trans (SingularSimplex.ofMap_toMap _)

/-- The image of the lift of a simplex is the simplex. -/
theorem singularSimplexMap_liftSimplex (h : W ≤ U) (σ : (TopCat.toSSet.obj (TopCat.of U)) _⦋n⦌)
    (hσ : ∀ t, (SingularSimplex.toMap σ t : X) ∈ W) :
    singularSimplexMap n (incl h) (liftSimplex W σ hσ) = σ :=
  (SingularSimplex.ofMap_toMap _).symm.trans
    (congrArg SingularSimplex.ofMap (by
      ext t
      rw [toMap_singularSimplexMap, liftSimplex, SingularSimplex.toMap_ofMap]
      rfl)) |>.trans (SingularSimplex.ofMap_toMap _)

/-- A cochain restricts to zero exactly when it vanishes on the simplices in the smaller open
set. -/
theorem cochainRes_eq_zero_iff (h : W ≤ U) (φ : singularCochain U k n) :
    cochainRes k h φ = 0 ↔ IsVanishingOn φ ((↑) ⁻¹' (W : Set X)) := by
  constructor
  · intro h0 σ hσ
    have := congrFun h0 (liftSimplex W σ hσ)
    rwa [cochainRes_apply, singularSimplexMap_liftSimplex] at this
  · intro h0
    funext σ
    refine h0 _ fun t => ?_
    rw [toMap_singularSimplexMap]
    exact (SingularSimplex.toMap σ t).2

end FarTopology.CochainSheaf

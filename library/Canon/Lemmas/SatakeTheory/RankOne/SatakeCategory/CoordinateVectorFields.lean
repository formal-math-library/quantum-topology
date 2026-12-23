import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.OperatorLocalization

/-!
# Vector fields in coordinates

On an open subset of an affine open `U` with coordinates `xₗ` every vector field `v` is
`∑ v(xₗ) ∂ₗ`, as differential operators. So near each point its germ is a combination of the
lifts of the coordinate derivations, and on germs of functions it is the same combination of the
derivations of the stalk.

## Main results

* `DerivedGeometry.isVectorField_restrictOperators_op`: coordinate derivations are vector fields.
* `DerivedGeometry.vectorField_eq_sum`: the expansion of a vector field in coordinates.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ} (c : CoordinateSystem k Γ(X.left, U) (Fin n))

/-- The value of a coordinate derivation on a basic open subset. -/
theorem op_apply_basicOpen (g : Γ(X.left, U)) (l : Fin n) (s : Γ(X.left, X.left.basicOpen g)) :
    ((differentialFrameOn X hU c).op l).1 ⟨X.left.basicOpen g, X.left.basicOpen_le g⟩ s =
      (basicOpenCoordinates X hU g c).deriv l s :=
  (congrArg (fun P : differentialOperatorsOn X (X.left.basicOpen g) => P.1 ⟨_, le_rfl⟩ s)
      (restrictOperators_op X hU g c l)).trans
    (differentialFrameOn_op_apply X (hU.basicOpen g) (basicOpenCoordinates X hU g c) l s)

/-- The coordinate derivations are vector fields on every open subset. -/
theorem isVectorField_restrictOperators_op {V : X.left.Opens} (hV : V ≤ U) (l : Fin n) :
    IsVectorField (restrictOperators X hV ((differentialFrameOn X hU c).op l)) := by
  intro W a b
  refine sections_ext_nhds X fun x hx => ?_
  obtain ⟨g, hgW, hxg⟩ := hU.exists_basicOpen_le ⟨x, hx⟩ (hV (W.2 hx))
  refine ⟨_, hgW, hxg, ?_⟩
  have key : ∀ s : Γ(X.left, W.1), restrictSections X hgW
      ((restrictOperators X hV ((differentialFrameOn X hU c).op l)).1 W s) =
        (basicOpenCoordinates X hU g c).deriv l (restrictSections X hgW s) := fun s =>
    (((differentialFrameOn X hU c).op l).2.1 ⟨W.1, W.2.trans hV⟩
      ⟨_, X.left.basicOpen_le g⟩ hgW s).trans (op_apply_basicOpen hU c g l _)
  rw [key, map_add, map_mul (restrictSections X hgW), map_mul (restrictSections X hgW),
    map_mul (restrictSections X hgW), key, key, Derivation.leibniz, smul_eq_mul,
    smul_eq_mul]

/-- A vector field is the sum of its values on the coordinates times the coordinate
derivations. -/
theorem vectorField_eq_sum {V : X.left.Opens} (hV : V ≤ U) {v : differentialOperatorsOn X V}
    (hv : IsVectorField v) :
    v = ∑ l, mulOn X V (v.1 ⟨V, le_rfl⟩ (restrictSections X hV (c.coord l))) *
      restrictOperators X hV ((differentialFrameOn X hU c).op l) := by
  classical
  have hcov : ∀ x : V, ∃ g : Γ(X.left, U), X.left.basicOpen g ≤ V ∧ x.1 ∈ X.left.basicOpen g :=
    fun x => hU.exists_basicOpen_le ⟨x.1, x.2⟩ (hV x.2)
  choose g hgV hxg using hcov
  refine ClassicalLanglands.operators_ext_of_cover (T := fun x => X.left.basicOpen (g x)) hgV
    (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxg ⟨x, hx⟩⟩) fun x => ?_
  set T := X.left.basicOpen (g x)
  set e := basicOpenCoordinates X hU (g x) c
  let d : Derivation k Γ(X.left, T) Γ(X.left, T) :=
    Derivation.mk' (v.1 ⟨T, hgV x⟩) (hv ⟨T, hgV x⟩)
  refine evalOperators_injective X (hU.basicOpen (g x)) (Subtype.ext (LinearMap.ext fun s => ?_))
  have hd : d s = ∑ l, d (e.coord l) • e.deriv l s := by
    refine (DFunLike.congr_fun (e.derivation_eq_sum d) s).trans ?_
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  refine hd.trans (Eq.symm ?_)
  rw [map_sum, map_sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  show restrictSections X (hgV x) (v.1 ⟨V, le_rfl⟩ (restrictSections X hV (c.coord l))) *
    ((differentialFrameOn X hU c).op l).1 ⟨T, X.left.basicOpen_le (g x)⟩ s =
      v.1 ⟨T, hgV x⟩ (restrictSections X (X.left.basicOpen_le (g x)) (c.coord l)) * e.deriv l s
  rw [op_apply_basicOpen, v.2.1 ⟨V, le_rfl⟩ ⟨T, hgV x⟩ (hgV x)]
  refine congrArg (fun a => v.1 ⟨T, hgV x⟩ a * e.deriv l s) ?_
  exact restrictSections_restrictSections X hV (hgV x) (c.coord l)

end SatakeTheory.RankOne.DerivedGeometry

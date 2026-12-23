/-
Vector fields in coordinates and their germs.
-/
import Canon.DerivedGeometry.DModulePullback
import Canon.Lemmas.ClassicalLanglands.DModule.OperatorLocalization
import Canon.Lemmas.ClassicalLanglands.SixOperations.StalkFrame

/-!
# Vector fields in coordinates

On an open subset of an affine open `U` with coordinates `xₗ` every vector field `v` is
`∑ v(xₗ) ∂ₗ`, as differential operators. So near each point its germ is a combination of the
lifts of the coordinate derivations, and on germs of functions it is the same combination of the
derivations of the stalk.

## Main results

* `DerivedGeometry.isVectorField_restrictOperators_op`: coordinate derivations are vector fields.
* `DerivedGeometry.vectorField_eq_sum`: the expansion of a vector field in coordinates.
* `DerivedGeometry.exists_germ_vectorField`: its germs.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace DerivedGeometry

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

variable {x : X.left} (hx : x ∈ U)

/-- The germ of the value of a coordinate derivation. -/
theorem germ_op_apply {V : X.left.Opens} (hV : V ≤ U) (hxV : x ∈ V) (l : Fin n)
    (s : Γ(X.left, V)) :
    X.left.presheaf.germ V x hxV (((differentialFrameOn X hU c).op l).1 ⟨V, hV⟩ s) =
      stalkDer X hU c hx l (X.left.presheaf.germ V x hxV s) := by
  obtain ⟨g, hgV, hxg⟩ := hU.exists_basicOpen_le ⟨x, hxV⟩ hx
  have hres : ∀ (W : X.left.Opens) (h : X.left.basicOpen g ≤ W) (a : Γ(X.left, W)),
      X.left.presheaf.germ (X.left.basicOpen g) x hxg (restrictSections X h a) =
        X.left.presheaf.germ W x (h hxg) a :=
    fun W h a => TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE h) x hxg a
  suffices H : ∀ t : Γ(X.left, X.left.basicOpen g),
      X.left.presheaf.germ (X.left.basicOpen g) x hxg ((basicOpenCoordinates X hU g c).deriv l t) =
        stalkDer X hU c hx l (X.left.presheaf.germ (X.left.basicOpen g) x hxg t) by
    rw [← hres V hgV, ← hres V hgV, ((differentialFrameOn X hU c).op l).2.1 ⟨V, hV⟩
      ⟨_, X.left.basicOpen_le g⟩ hgV, op_apply_basicOpen, H]
  intro t
  let := restrictionAlgebra X (X.left.basicOpen_le g)
  have : IsLocalization (Submonoid.powers g) Γ(X.left, X.left.basicOpen g) :=
    hU.isLocalization_basicOpen g
  obtain ⟨⟨a, b, m, rfl⟩, hab⟩ := IsLocalization.surj (Submonoid.powers g) t
  let G := (X.left.presheaf.germ (X.left.basicOpen g) x hxg).hom
  have key : ∀ a : Γ(X.left, U), G ((basicOpenCoordinates X hU g c).deriv l
      (restrictSections X (X.left.basicOpen_le g) a)) =
        stalkDer X hU c hx l (G (restrictSections X (X.left.basicOpen_le g) a)) := fun a => by
    rw [deriv_basicOpenCoordinates, hres, hres, stalkDer_germ]
  have hu : IsUnit (G (restrictSections X (X.left.basicOpen_le g) (g ^ m))) :=
    (IsLocalization.map_units Γ(X.left, X.left.basicOpen g)
      (⟨g ^ m, m, rfl⟩ : Submonoid.powers g)).map G
  have hab' : t * restrictSections X (X.left.basicOpen_le g) (g ^ m) =
      restrictSections X (X.left.basicOpen_le g) a := hab
  have h := key a
  rw [← hab', Derivation.leibniz, map_mul G, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, map_add, map_mul G, map_mul G, key, add_right_inj] at h
  exact hu.mul_left_cancel h

/-- Near a point the germ of a vector field is a combination of the lifts of the coordinate
derivations, and it acts on germs as that combination of derivations. -/
theorem exists_germ_vectorField {V : X.left.Opens} (hxV : x ∈ V)
    {v : differentialOperatorsOn X V} (hv : IsVectorField v) :
    ∃ b : Fin n → X.left.presheaf.stalk x,
      operatorGerm X x hxV v = ∑ l, stalkCoeff X x (b l) * stalkOp X hU c hx l ∧
      ∀ s : Γ(X.left, V), X.left.presheaf.germ V x hxV (v.1 ⟨V, le_rfl⟩ s) =
        ∑ l, b l * stalkDer X hU c hx l (X.left.presheaf.germ V x hxV s) := by
  set W := V ⊓ U
  have hxW : x ∈ W := ⟨hxV, hx⟩
  set w := restrictOperators X (inf_le_left : W ≤ V) v
  have hw : IsVectorField w := fun T => hv ⟨T.1, T.2.trans inf_le_left⟩
  have h := vectorField_eq_sum hU c (inf_le_right : W ≤ U) hw
  refine ⟨fun l => X.left.presheaf.germ W x hxW
    (w.1 ⟨W, le_rfl⟩ (restrictSections X inf_le_right (c.coord l))), ?_, fun s => ?_⟩
  · rw [← operatorGerm_restrict X x hxV (inf_le_left : W ≤ V) hxW]
    refine (congrArg (operatorGerm X x hxW) h).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ← stalkCoeff_germ, operatorGerm_restrict X x hx]
  · have hres : ∀ a : Γ(X.left, V), X.left.presheaf.germ W x hxW
        (restrictSections X (inf_le_left : W ≤ V) a) = X.left.presheaf.germ V x hxV a :=
      fun a => TopCat.Presheaf.germ_res_apply X.left.presheaf (homOfLE inf_le_left) x hxW a
    rw [← hres, ← hres, v.2.1 ⟨V, le_rfl⟩ ⟨W, inf_le_left⟩ inf_le_left]
    refine (congrArg (fun P : differentialOperatorsOn X W => X.left.presheaf.germ W x hxW
      (P.1 ⟨W, le_rfl⟩ (restrictSections X inf_le_left s))) h).trans ?_
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    change X.left.presheaf.germ W x hxW (restrictSections X le_rfl _ *
      ((differentialFrameOn X hU c).op l).1 ⟨W, inf_le_right⟩ (restrictSections X inf_le_left s)) = _
    rw [restrictSections_self, map_mul, germ_op_apply hU c hx]

end DerivedGeometry

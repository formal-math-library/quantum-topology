import Canon.ClassicalLanglands.DModule.TopForm
import Canon.Lemmas.ClassicalLanglands.DifferentialOperators.SmoothCoordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Localization
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.VectorField.Instances

/-!
# Vector fields in coordinates

On an affine open with coordinates the coordinate derivations form a basis of the vector fields of
every smaller open.

## Main results

* `ClassicalLanglands.exists_coordinateChart`: charts with coordinates inside every open.
* `ClassicalLanglands.vectorFields_ext`: vector fields are determined by their values on the
  coordinates.
* `ClassicalLanglands.coordinateFieldBasis`: the basis of the coordinate derivations.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

variable {n : ℕ} {W : X.left.Opens} (hW : IsAffineOpen W)
  (c : CoordinateSystem k Γ(X.left, W) (Fin n))

/-- The coordinate derivations of an affine open satisfy the Leibniz rule on every smaller open. -/
lemma frameOp_mem_vectorFields (i : Fin n) :
    (differentialFrameOn X hW c).op i ∈ vectorFields X W := by
  intro V a b
  refine sections_ext_nhds X fun x hx => ?_
  obtain ⟨g, hgV, hxg⟩ := hW.exists_basicOpen_le ⟨x, hx⟩ (V.2 hx)
  refine ⟨_, hgV, hxg, ?_⟩
  have hop : ∀ s, restrictSections X hgV (((differentialFrameOn X hW c).op i).1 V s) =
      (basicOpenCoordinates X hW g c).deriv i (restrictSections X hgV s) := fun s => by
    rw [((differentialFrameOn X hW c).op i).2.1 V ⟨_, X.left.basicOpen_le g⟩ hgV,
      ← differentialFrameOn_op_apply X (hW.basicOpen g) (basicOpenCoordinates X hW g c),
      ← restrictOperators_op]
    rfl
  simp only [hop, map_add, map_mul, Derivation.leibniz, smul_eq_mul]

/-- The coordinate derivations as vector fields on an open inside the chart. -/
def coordinateField {V : X.left.Opens} (hV : V ≤ W) (i : Fin n) : vectorFields X V :=
  restrictVectorField hV ⟨(differentialFrameOn X hW c).op i, frameOp_mem_vectorFields hW c i⟩

lemma coe_coordinateField (i : Fin n) :
    (coordinateField hW c le_rfl i : differentialOperatorsOn X W) =
      (differentialFrameOn X hW c).op i := rfl

lemma restrictVectorField_coordinateField {V V' : X.left.Opens} (hV : V ≤ W) (h : V' ≤ V)
    (i : Fin n) :
    restrictVectorField h (coordinateField hW c hV i) = coordinateField hW c (h.trans hV) i := by
  rw [coordinateField, restrictVectorField_trans]
  rfl

/-- The coordinates on an open inside the chart. -/
abbrev coordinateOn {V : X.left.Opens} (hV : V ≤ W) (i : Fin n) : Γ(X.left, V) :=
  restrictSections X hV (c.coord i)

lemma vectorFieldApply_coordinateField {V : X.left.Opens} (hV : V ≤ W) (i : Fin n)
    (a : Γ(X.left, W)) :
    vectorFieldApply (coordinateField hW c hV i) (restrictSections X hV a) =
      restrictSections X hV (c.deriv i a) := by
  rw [← differentialFrameOn_op_apply X hW c i a]
  exact (((differentialFrameOn X hW c).op i).2.1 ⟨W, le_rfl⟩ ⟨V, hV⟩ hV a).symm

lemma vectorFieldApply_coordinateField_coordinateOn {V : X.left.Opens} (hV : V ≤ W)
    (i j : Fin n) :
    vectorFieldApply (coordinateField hW c hV i) (coordinateOn c hV j) =
      if i = j then 1 else 0 := by
  rw [vectorFieldApply_coordinateField hW c hV, CoordinateSystem.deriv_coord]
  split_ifs with h <;> simp

omit [CharZero k] in
lemma restrictVectorField_add {U U' : X.left.Opens} (h : U' ≤ U) (θ θ' : vectorFields X U) :
    restrictVectorField h (θ + θ') = restrictVectorField h θ + restrictVectorField h θ' :=
  rfl

omit [CharZero k] in
lemma restrictVectorField_smul {U U' : X.left.Opens} (h : U' ≤ U) (a : Γ(X.left, U))
    (θ : vectorFields X U) :
    restrictVectorField h (a • θ) = restrictSections X h a • restrictVectorField h θ :=
  Subtype.ext (Subtype.ext (funext fun V => congrArg (Algebra.lsmul k k Γ(X.left, V.1) · * _)
    (restrictSections_restrictSections X h V.2 a).symm))

omit [CharZero k] in
lemma vectorFieldApply_algebraMap {U : X.left.Opens} (θ : vectorFields X U) (r : k) :
    vectorFieldApply θ (algebraMap k Γ(X.left, U) r) = 0 := by
  have h1 := vectorFieldApply_mul θ 1 1
  simp only [mul_one, one_mul] at h1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.1 h1, smul_zero]

omit [CharZero k] in
lemma vectorFieldApply_add {V : X.left.Opens} (θ θ' : vectorFields X V) :
    vectorFieldApply (θ + θ') = vectorFieldApply θ + vectorFieldApply θ' := rfl

omit [CharZero k] in
lemma vectorFieldApply_smul {V : X.left.Opens} (a : Γ(X.left, V)) (θ : vectorFields X V)
    (s : Γ(X.left, V)) : vectorFieldApply (a • θ) s = a * vectorFieldApply θ s := by
  change restrictSections X le_rfl a * _ = _
  rw [restrictSections_self]
  rfl

omit [CharZero k] in
lemma vectorFieldApply_sum {V : X.left.Opens} {ι : Type*} (t : Finset ι)
    (θ : ι → vectorFields X V) (s : Γ(X.left, V)) :
    vectorFieldApply (∑ i ∈ t, θ i) s = ∑ i ∈ t, vectorFieldApply (θ i) s := by
  classical
  induction t using Finset.induction_on with
  | empty => rfl
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, vectorFieldApply_add, LinearMap.add_apply, ih]

include hW in
omit [CharZero k] in
/-- Vector fields on an open inside a chart are determined by their values on the coordinates. -/
theorem vectorFields_ext {V : X.left.Opens} (hV : V ≤ W) {θ θ' : vectorFields X V}
    (h : ∀ j, vectorFieldApply θ (coordinateOn c hV j) =
      vectorFieldApply θ' (coordinateOn c hV j)) : θ = θ' := by
  refine Subtype.ext (Subtype.ext (funext fun V' => LinearMap.ext fun s =>
    sections_ext_nhds X fun x hx => ?_))
  obtain ⟨g, hgV, hxg⟩ := hW.exists_basicOpen_le ⟨x, hx⟩ (hV (V'.2 hx))
  refine ⟨_, hgV, hxg, ?_⟩
  rw [θ.1.2.1 V' ⟨_, hgV.trans V'.2⟩ hgV, θ'.1.2.1 V' ⟨_, hgV.trans V'.2⟩ hgV]
  let der (η : vectorFields X V) :
      Derivation k Γ(X.left, X.left.basicOpen g) Γ(X.left, X.left.basicOpen g) :=
    Derivation.mk' (η.1.1 ⟨_, hgV.trans V'.2⟩) fun a b => η.2 ⟨_, hgV.trans V'.2⟩ a b
  refine Derivation.congr_fun (show der θ = der θ' from
    (basicOpenCoordinates X hW g c).derivation_ext fun j => ?_) _
  have e := fun η : vectorFields X V =>
    η.1.2.1 ⟨V, le_rfl⟩ ⟨_, hgV.trans V'.2⟩ (hgV.trans V'.2) (coordinateOn c hV j)
  have hx' : (basicOpenCoordinates X hW g c).coord j =
      restrictSections X (hgV.trans V'.2) (coordinateOn c hV j) :=
    (restrictSections_restrictSections X hV (hgV.trans V'.2) (c.coord j)).symm
  change θ.1.1 _ _ = θ'.1.1 _ _
  rw [hx', ← e θ, ← e θ']
  exact congrArg _ (h j)

/-- A vector field is the combination of the coordinate derivations with its values on the
coordinates. -/
theorem eq_sum_coordinateField {V : X.left.Opens} (hV : V ≤ W) (θ : vectorFields X V) :
    θ = ∑ i, vectorFieldApply θ (coordinateOn c hV i) • coordinateField hW c hV i := by
  refine vectorFields_ext hW c hV fun j => ?_
  simp only [vectorFieldApply_sum, vectorFieldApply_smul,
    vectorFieldApply_coordinateField_coordinateOn, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)]

/-- The coordinate derivations form a basis of the vector fields. -/
def coordinateFieldBasis {V : X.left.Opens} (hV : V ≤ W) :
    Module.Basis (Fin n) Γ(X.left, V) (vectorFields X V) :=
  Module.Basis.mk (v := coordinateField hW c hV)
    (Fintype.linearIndependent_iff.2 fun a ha j => by
      have := congrArg (fun θ => vectorFieldApply θ (coordinateOn c hV j)) ha
      simp only [vectorFieldApply_sum, vectorFieldApply_smul,
        vectorFieldApply_coordinateField_coordinateOn, mul_ite, mul_one, mul_zero] at this
      rw [Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ j)] at this
      exact this)
    fun θ _ => by
      rw [eq_sum_coordinateField hW c hV θ]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

lemma coe_coordinateFieldBasis {V : X.left.Opens} (hV : V ≤ W) :
    ⇑(coordinateFieldBasis hW c hV) = coordinateField hW c hV :=
  Module.Basis.coe_mk _ _

/-- The coordinate derivations commute. -/
theorem vectorFieldBracket_coordinateField {V : X.left.Opens} (hV : V ≤ W) (i j : Fin n) :
    vectorFieldBracket (coordinateField hW c hV i) (coordinateField hW c hV j) = 0 :=
  Subtype.ext (by
    change restrictOperators X hV ((differentialFrameOn X hW c).op i) *
        restrictOperators X hV ((differentialFrameOn X hW c).op j) -
      restrictOperators X hV ((differentialFrameOn X hW c).op j) *
        restrictOperators X hV ((differentialFrameOn X hW c).op i) = _
    rw [← map_mul, ← map_mul, ((differentialFrameOn X hW c).op_commute i j).eq]
    exact sub_self (restrictOperators X hV
      ((differentialFrameOn X hW c).op j * (differentialFrameOn X hW c).op i)))

omit [CharZero k] in
/-- The points of a smooth scheme have a single dimension. -/
theorem dimensionLocus_unique [Smooth X.hom] {m m' : ℕ} {x : X.left}
    (h : x ∈ dimensionLocus X m) (h' : x ∈ dimensionLocus X m') : m = m' := by
  obtain ⟨n₀, V, hV, hxV, hs⟩ := exists_standardSmooth_nhd (X := X) x
  rw [eq_of_mem_dimensionLocus hV hs hxV h, eq_of_mem_dimensionLocus hV hs hxV h']

omit [CharZero k] in
/-- Standard smooth affine opens have coordinates. -/
theorem nonempty_coordinateSystem {m : ℕ} (A : Type*) [CommRing A] [Algebra k A] [Nontrivial A]
    [h : Algebra.IsStandardSmoothOfRelativeDimension m k A] :
    Nonempty (CoordinateSystem k A (Fin m)) := by
  have hr := Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := k) (S := A)
    m
  obtain ⟨ι, σ, _, _, P, -⟩ := h
  have := Fintype.ofFinite ((Set.range P.map)ᶜ : Set ι)
  have hc : Fintype.card ((Set.range P.map)ᶜ : Set ι) = m := by
    rw [rank_eq_card_basis P.basisKaehler] at hr
    exact_mod_cast hr
  let e : ((Set.range P.map)ᶜ : Set ι) ≃ Fin m := (Fintype.equivFin _).trans (finCongr hc)
  exact ⟨⟨fun i => P.val (e.symm i), P.basisKaehler.reindex e, fun i => by
    rw [Module.Basis.reindex_apply, Algebra.SubmersivePresentation.basisKaehler_apply]⟩⟩

omit [CharZero k] in
/-- Inside every open each point of a smooth scheme has an affine chart with coordinates, lying in
the part of the dimension of the chart. -/
theorem exists_coordinateChart [Smooth X.hom] {U : X.left.Opens} {x : X.left} (hx : x ∈ U) :
    ∃ (m : ℕ) (V : X.left.Opens), V ≤ U ⊓ dimensionLocus X m ∧ x ∈ V ∧ IsAffineOpen V ∧
      Nonempty (CoordinateSystem k Γ(X.left, V) (Fin m)) := by
  obtain ⟨m, V, hV, hxV, hs⟩ := exists_standardSmooth_nhd (X := X) x
  obtain ⟨g, hgU, hxg⟩ := hV.exists_basicOpen_le (V := U ⊓ V) ⟨x, hx, hxV⟩ hxV
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  obtain ⟨c⟩ := nonempty_coordinateSystem (k := k) (m := m) (h := hs) Γ(X.left, V)
  exact ⟨m, _, le_inf (hgU.trans inf_le_left)
    ((X.left.basicOpen_le g).trans (le_dimensionLocus hV hs)), hxg, hV.basicOpen g,
    ⟨basicOpenCoordinates X hV g c⟩⟩

end SatakeTheory.RankOne.ClassicalLanglands

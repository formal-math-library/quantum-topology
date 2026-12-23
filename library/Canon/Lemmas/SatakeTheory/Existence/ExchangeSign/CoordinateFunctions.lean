import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.CoordinateUnits
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.LabelUnits

/-!
# A coordinate less its values at the labels

Points of a curve with labels, in an affine open with a coordinate that separates them, give for
each label the function "coordinate less its value at the point" on the discs of all nodes.  It is
invertible where the label is punctured or far away, so chains of trivial bundles can be glued at
these functions, and parts have the restricted functions.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `SatakeTheory.IsSeparatedBy`: functions that separate points.
* `SatakeTheory.coordinateFunctions`: the functions of the labels.

## Main results

* `SatakeTheory.map_coordinateFunctions`: the functions along a part.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands InfinityCat LanglandsStatement
  FactorisationOperation
open LanglandsStatement.PuncturedDiscData (functionsFunctor)

namespace SatakeTheory

section Separated

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {R : CommAlgCat.{u} k}
  {q q' : testScheme R ⟶ X} {V : X.left.Opens}

/-- A point in an affine open is the map of its values. -/
theorem specMap_curveValue (hVa : IsAffineOpen V) (hq : ⊤ ≤ q.left ⁻¹ᵁ V) :
    Spec.map (CommRingCat.ofHom (curveValue q hq)) ≫ hVa.fromSpec = q.left := by
  let f : Spec (CommRingCat.of R) ⟶ X.left := q.left
  have h := hVa.SpecMap_appLE_fromSpec f (isAffineOpen_top (Spec (CommRingCat.of R))) hq
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at h
  refine (congrArg (· ≫ hVa.fromSpec) (Spec.map_comp (f.appLE V ⊤ hq)
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom)).trans ?_
  rw [Category.assoc, h, ← Spec.map_comp_assoc, Iso.inv_hom_id, Spec.map_id]
  exact Category.id_comp _

/-- Points with the same values modulo a prime meet. -/
theorem not_liesOffGraphs_of_sub_mem (hVa : IsAffineOpen V) (hq : ⊤ ≤ q.left ⁻¹ᵁ V)
    (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V) (m : Ideal R) [m.IsPrime]
    (h : ∀ a, curveValue q hq a - curveValue q' hq' a ∈ m) :
    ¬ LiesOffGraphs (fun _ : PUnit.{1} => q.left) (𝟙 _) q'.left := by
  intro hoff
  let t : Spec (CommRingCat.of R) := ⟨m, inferInstance⟩
  refine hoff t PUnit.unit ?_
  rw [Category.id_comp]
  have h₁ := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (CommRingCat.of R) t
  have h₂ : CommRingCat.ofHom (curveValue q hq) ≫
      CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField) =
      CommRingCat.ofHom (curveValue q' hq') ≫
        CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField) := by
    refine CommRingCat.hom_ext (RingHom.ext fun a => ?_)
    refine sub_eq_zero.1 ((map_sub (algebraMap R t.asIdeal.ResidueField) _ _).symm.trans ?_)
    exact Ideal.algebraMap_residueField_eq_zero.2 (h a)
  have h₃ : Spec.map (CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField)) ≫ q.left =
      Spec.map (CommRingCat.ofHom (algebraMap R t.asIdeal.ResidueField)) ≫ q'.left := by
    rw [← specMap_curveValue hVa hq, ← specMap_curveValue hVa hq']
    refine (Spec.map_comp_assoc _ _ _).symm.trans ?_
    rw [h₂]
    exact Spec.map_comp_assoc _ _ _
  refine (congrArg (· ≫ q'.left) h₁).symm.trans (Eq.trans ?_ (congrArg (· ≫ q.left) h₁))
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  exact congrArg (_ ≫ ·) h₃.symm

end Separated

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {ρ ρ' : FactorisationOperation.{w}} {R R' : CommAlgCat.{u} k}
  {x : Label ρ → (testScheme R ⟶ X)} {hx : IsClusterDisjoint X (colour ρ) x}
  {x' : Label ρ' → (testScheme R' ⟶ X)} {hx' : IsClusterDisjoint X (colour ρ') x'}
  {V : X.left.Opens}

/-- A function on a curve separates the points with labels when those at which it has the same value
modulo a prime have the same values of all functions modulo this prime. -/
def IsSeparatedBy (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V) (t : Γ(X.left, V)) : Prop :=
  ∀ i j (m : Ideal R) [m.IsPrime], curveValue (x i) (hV i) t - curveValue (x j) (hV j) t ∈ m →
    ∀ a, curveValue (x i) (hV i) a - curveValue (x j) (hV j) a ∈ m

/-- The points of the disc of a node lie in an open that contains all points with labels. -/
theorem le_preimage_of_mem_disc (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V) (n : ChainNode ρ) :
    ∀ q ∈ (n.disc x).points, ⊤ ≤ q.left ⁻¹ᵁ V := fun q hq => by
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact hV i

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- Functions less their values restrict to smaller discs. -/
theorem map_curveValue_sub {D D' : PuncturedDiscData X} (f : D ⟶ D')
    (hV : ∀ q ∈ D.points, ⊤ ≤ q.left ⁻¹ᵁ V) (hV' : ∀ q ∈ D'.points, ⊤ ≤ q.left ⁻¹ᵁ V)
    {q : testScheme D.algebra ⟶ X} {q' : testScheme D'.algebra ⟶ X} (e : testHom f.map ≫ q = q')
    (hq : ⊤ ≤ q.left ⁻¹ᵁ V) (hq' : ⊤ ≤ q'.left ⁻¹ᵁ V) (t : Γ(X.left, V)) :
    (functionsFunctor.map f).hom (curveValue (discCurvePoint D) (le_preimage_discCurvePoint hV) t -
      D.baseHom (curveValue q hq t)) =
      curveValue (discCurvePoint D') (le_preimage_discCurvePoint hV') t -
        D'.baseHom (curveValue q' hq' t) := by
  rw [map_sub, PuncturedDiscData.functionsFunctor_baseHom, map_curveValue e hq hq',
    map_curveValue (testHom_discCurvePoint f) _ (le_preimage_discCurvePoint hV')]

variable (hx) in
/-- **A coordinate less its values at the points with labels**, as functions on the discs of all
nodes. -/
def coordinateFunctions (hVa : IsAffineOpen V) (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V) {t : Γ(X.left, V)}
    (ht : IsCoordinate X.hom t) (hsep : IsSeparatedBy hV t) : LabelFunctions hx where
  fn j n := curveValue (discCurvePoint (n.disc x))
      (le_preimage_discCurvePoint (le_preimage_of_mem_disc hV n)) t -
    (n.disc x).baseHom (curveValue (x j) (hV j) t)
  map_fn j n n' h := map_curveValue_sub (ChainNode.discHom hx h) (le_preimage_of_mem_disc hV n)
    (le_preimage_of_mem_disc hV n')
    ((congrArg (· ≫ x j) (PuncturedDiscData.testHom_id R)).trans (Category.id_comp _)) (hV j)
    (hV j) t
  isUnit_fn j n h := by
    refine isUnit_curveValue_sub (n.disc x) hVa (le_preimage_of_mem_disc hV n) ht (hV j)
      fun p hp m _ hm => ?_
    obtain ⟨i, hi, rfl⟩ := (ChainNode.mem_pointsAt _).1 hp
    have ha := hsep i j m hm
    refine ⟨(ChainNode.mem_pointsAt _).2 ⟨j, h ⟨i, hi, ?_⟩, rfl⟩, ha⟩
    by_contra hc
    exact not_liesOffGraphs_of_sub_mem hVa (hV i) (hV j) m ha
      (hx i j fun h => hc ((colour ρ).cluster.symm h))

/-- **The functions of a part** are the restrictions of those of the whole. -/
theorem map_coordinateFunctions (hVa : IsAffineOpen V) (hV : ∀ j, ⊤ ≤ (x j).left ⁻¹ᵁ V)
    (hV' : ∀ j, ⊤ ≤ (x' j).left ⁻¹ᵁ V) {t : Γ(X.left, V)} (ht : IsCoordinate X.hom t)
    (hsep : IsSeparatedBy hV t) (hsep' : IsSeparatedBy hV' t) {f : ρ ⟶ ρ'} {φ : R ⟶ R'}
    {hp : ∀ i, x' i = testHom φ ≫ x (labelMap f i)} (j : Label ρ') (n : ChainNode ρ') :
    (functionsFunctor.map (nodeLift f φ hp n)).hom
      ((coordinateFunctions hx hVa hV ht hsep).fn (labelMap f j) (n.lift f)) =
      (coordinateFunctions hx' hVa hV' ht hsep').fn j n :=
  map_curveValue_sub (nodeLift f φ hp n) (le_preimage_of_mem_disc hV (n.lift f))
    (le_preimage_of_mem_disc hV' n) (hp j).symm (hV (labelMap f j)) (hV' j) t

end SatakeTheory

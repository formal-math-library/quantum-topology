import Canon.Lemmas.MainEquivalence.InducedRoots.InducedForm
import Canon.Lemmas.SatakeTheory.Existence.Spinor.ChartChange
import Canon.Lemmas.SatakeTheory.Existence.Spinor.FormRoots

/-!
# Automorphisms of the Lie algebra on adjoint sections

An automorphism of the adjoint representation acts on the adjoint sections of a torsor on a
punctured disc, linearly over the functions and compatibly with restriction.  If it takes one
invariant form on the Lie algebra to another, it takes the quadratic forms on the sections of a
chain off its point to each other.

## Main definitions

* `SatakeTheory.IsFormIso φ F F'`: the automorphism `φ` is self-adjoint and takes `F` to `F'`.
* `SatakeTheory.sectionTwist`: the automorphism of the sections.
* `SatakeTheory.outerTwist`: that of the sections of a chain off its points.

## Main results

* `SatakeTheory.exists_isFormIso`: there is one between any two forms.
* `SatakeTheory.IsFormIso.chartForm_outerTwist`: the quadratic forms of two invariant forms.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral QuadraticMap MainEquivalence
open LanglandsTheory.Hecke (topNode)
open LanglandsStatement.FactorisationOperation (colour)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.OneLabel (wholeDisc)
open scoped TensorProduct

namespace SatakeTheory

/-- A self-adjoint map is self-adjoint for the extended form. -/
theorem baseChange_lTensor_comm {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    {B : LinearMap.BilinForm k V} {f : V →ₗ[k] V} (h : ∀ v w, B (f v) w = B v (f w)) {A : Type*}
    [CommRing A] [Algebra k A] (x y : A ⊗[k] V) :
    B.baseChange A (f.lTensor A x) y = B.baseChange A x (f.lTensor A y) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' hx hx' =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hx, hx']
  | tmul a v =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add y y' hy hy' => rw [map_add, map_add, map_add, hy, hy']
    | tmul c w =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.BilinForm.baseChange_tmul,
        LinearMap.BilinForm.baseChange_tmul, h]

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} (φ : adjointComodule k H ≅ adjointComodule k H)
  {F F' : AdjointForm k H}

variable (F F') in
/-- A self-adjoint automorphism of the Lie algebra that takes one invariant form to another. -/
structure IsFormIso : Prop where
  form_apply (x y) :
    F'.form (FDComod.Hom.toLinearMap φ.hom x) (FDComod.Hom.toLinearMap φ.hom y) = F.form x y
  form_comm (x y) : F.form (FDComod.Hom.toLinearMap φ.hom x) y =
    F.form x (FDComod.Hom.toLinearMap φ.hom y)

variable (F F') in
/-- **Over an algebraically closed field of characteristic zero there is one.** -/
theorem exists_isFormIso [IsAlgClosed k] [CharZero k] : ∃ φ, IsFormIso φ F F' := by
  obtain ⟨φ, h, h'⟩ := F'.exists_iso F
  exact ⟨φ, h, fun x y => by rw [← h, ← h, h']⟩

section Proper

variable [IsProper X.hom] {D D' : PuncturedDiscData X}
  {P : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D))}
  {P' : SchemeTorsor (hopfGroup k H) (testScheme (functionsFunctor.obj D'))}

/-- The action of an automorphism of the Lie algebra on adjoint sections. -/
def sectionTwist : DiscSections D P ≃ₗ[functionsFunctor.obj D] DiscSections D P where
  toFun s := BundleSections.map φ.hom (BundleSections.ofAdjoint s)
  invFun s := BundleSections.map φ.inv (BundleSections.ofAdjoint s)
  map_add' := map_add (BundleSections.map φ.hom)
  map_smul' := map_smul (BundleSections.map φ.hom)
  left_inv _ := (BundleSections.map_map φ.hom φ.inv _).trans
    (φ.hom_inv_id ▸ BundleSections.map_id _)
  right_inv _ := (BundleSections.map_map φ.inv φ.hom _).trans
    (φ.inv_hom_id ▸ BundleSections.map_id _)

theorem val_sectionTwist (s : DiscSections D P) :
    (sectionTwist φ s).val = (FDComod.Hom.toLinearMap φ.hom).lTensor _ s.val :=
  rfl

/-- It commutes with restriction. -/
theorem pullback_sectionTwist {f : D ⟶ D'}
    (e : SchemeTorsor.MapOver (testHom (functionsFunctor.map f)) P' P) (s : DiscSections D P) :
    DiscSections.pullback f e (sectionTwist φ s) = sectionTwist φ (DiscSections.pullback f e s) :=
  BundleSections.pullback_map φ.hom e (BundleSections.ofAdjoint s)

section Form

variable {φ}

/-- On the torsor the invariant form is that of the values. -/
theorem discToTotal_discForm_val (F : AdjointForm k H) (s t : DiscSections D P) :
    discToTotal P (discForm P F.basis F.invariant s t) = F.form.baseChange _ s.val t.val :=
  (discToTotal_discForm P F.basis F.invariant s t).trans (toBilin'_coords F.basis F.matrix _ _)

variable (h : IsFormIso φ F F')
include h

/-- The automorphism takes the forms of sections to each other. -/
theorem IsFormIso.discForm_sectionTwist (s t : DiscSections D P) :
    discForm P F'.basis F'.invariant (sectionTwist φ s) (sectionTwist φ t) =
      discForm P F.basis F.invariant s t := by
  refine discToTotal_injective P ?_
  rw [discToTotal_discForm_val, discToTotal_discForm_val, val_sectionTwist, val_sectionTwist]
  exact baseChange_lTensor h.form_apply _ _

/-- It is self-adjoint on sections. -/
theorem IsFormIso.discForm_comm (s t : DiscSections D P) :
    discForm P F.basis F.invariant (sectionTwist φ s) t =
      discForm P F.basis F.invariant s (sectionTwist φ t) := by
  refine discToTotal_injective P ?_
  rw [discToTotal_discForm_val, discToTotal_discForm_val, val_sectionTwist, val_sectionTwist]
  exact baseChange_lTensor_comm h.form_comm _ _

end Form

variable {A B : ChainPoint.{u, w} X (hopfGroup k H)} {hA : (colour A.operation).isHecke = true}
  {hB : (colour B.operation).isHecke = true}

variable (hA) in
/-- The action on the sections of a chain off its points. -/
def outerTwist : OuterSections A hA ≃ₗ[A.algebra] OuterSections A hA :=
  { (sectionTwist φ).toAddEquiv with
    map_smul' := fun r s => (sectionTwist φ).map_smul (((topNode hA).disc A.points).baseHom r) s }

theorem outerTwist_nodeRestrict {n : ChainNode A.operation} (h : n ≤ topNode hA)
    (s : NodeSections A n) :
    outerTwist φ hA (nodeRestrict h s) = nodeRestrict h (sectionTwist φ s) :=
  (pullback_sectionTwist φ (A.restrict h) s).symm

theorem nodePush_outerTwist (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation) (s : OuterSections A hA) :
    nodePush f h (outerTwist φ hA s) = outerTwist φ hB (nodePush f h s) :=
  pullback_sectionTwist φ (LanglandsTheory.LoopFamilies.imageOver f h) s

/-- The automorphism keeps the sections of each bundle on a larger disc. -/
theorem map_outerTwist_range {n : ChainNode A.operation} (h : n ≤ topNode hA) :
    (LinearMap.range (nodeRestrict h)).map (outerTwist φ hA).toLinearMap =
      LinearMap.range (nodeRestrict h) := by
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨sectionTwist φ s, (outerTwist_nodeRestrict φ h s).symm⟩
  · obtain ⟨s, rfl⟩ := hx
    exact ⟨_, ⟨(sectionTwist φ).symm s, rfl⟩, (outerTwist_nodeRestrict φ h _).trans
      (congrArg _ ((sectionTwist φ).apply_symm_apply s))⟩

end Proper

variable [IsSmoothProjectiveCurve X.hom] {𝒜 : HalfFormAtlas X}
  {A B : ChainPoint.{u, w} X (hopfGroup k H)} {hA : (colour A.operation).isHecke = true}
  {hB : (colour B.operation).isHecke = true} {i j : 𝒜.Chart}

theorem outerScale_outerTwist (s : OuterSections A hA) :
    outerScale i j (outerTwist φ hA s) = outerTwist φ hA (outerScale i j s) :=
  ((sectionTwist φ).map_smul (outerChange 𝒜 A hA i j) s).symm

theorem chartPush_outerTwist (f : ChainPoint.Hom A B)
    (h : topNode hA ≤ (topNode hB).lift f.operation) (s : OuterSections A hA) :
    chartPush f h i j (outerTwist φ hA s) = outerTwist φ hB (chartPush f h i j s) := by
  rw [← outerScale_nodePush, nodePush_outerTwist, outerScale_outerTwist, outerScale_nodePush]

variable [CharZero k] {φ}

/-- **The automorphism takes the quadratic forms to each other.** -/
theorem IsFormIso.chartForm_outerTwist (h : IsFormIso φ F F') (s : OuterSections A hA) :
    chartForm 𝒜 F' A hA i (outerTwist φ hA s) = chartForm 𝒜 F A hA i s := by
  refine (isUnit_two (wholeDisc A)).mul_left_cancel ((two_mul_residueForm (D := wholeDisc A) 𝒜 i
    (A.torsor (topNode hA)) F'.basis F'.invariant _).trans (Eq.trans ?_ (two_mul_residueForm
      (D := wholeDisc A) 𝒜 i (A.torsor (topNode hA)) F.basis F.invariant s).symm))
  exact congrArg _ (h.discForm_sectionTwist s s)

/-- It is self-adjoint for the quadratic form. -/
theorem IsFormIso.polar_outerTwist (h : IsFormIso φ F F') (s t : OuterSections A hA) :
    polar (chartForm 𝒜 F A hA i) (outerTwist φ hA s) t =
      polar (chartForm 𝒜 F A hA i) s (outerTwist φ hA t) := by
  refine (polar_outerForm 𝒜 A hA i F.basis F.invariant F.isSymm _ _).trans (Eq.trans ?_
    (polar_outerForm 𝒜 A hA i F.basis F.invariant F.isSymm _ _).symm)
  exact congrArg _ (h.discForm_comm s t)

end SatakeTheory

import Canon.Lemmas.RingTheory.FusionUniversalGrading
import Canon.Lemmas.TensorCat.GradingSimple
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.WeaklyIntegralGrading

/-!
# The universal grading and the adjoint part of a fusion category

Let `C` be a fusion category over an algebraically closed field `k`.

* `TensorCat.adjointClasses k C`: the classes of simple objects generated under fusion by the
  constituents of the products `X ⊗ X*`, and `TensorCat.adjointPart k C`: the objects all of whose
  simple constituents have such a class, a fusion subcategory;
* `TensorCat.adjointPart_le_iff`: it is the least fusion subcategory that contains every
  `X ⊗ X*`;
* `TensorCat.fusionClosure_eq_adjointPart`: it is the fusion closure of every class of objects
  between that of the `X ⊗ X*` and itself;
* `TensorCat.Grading.exists_simpleClassDegree`: a grading is given by the degrees of the simple
  objects;
* `TensorCat.adjointPart_le_component_one`: the adjoint part has degree `1` in every grading;
* `TensorCat.exists_universalGrading`: the universal grading, whose component of degree `1` is
  the adjoint part.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w w' v u

namespace TensorCat

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The classes of simple objects generated under the fusion rule by the constituents of the
products of a class with its dual. -/
def adjointClasses : Set (SimpleClass C) :=
  {a | FusionClosure.IsAdjointLabel (fun x y z => fusionCoeff k x.out y.out z.out)
    (SimpleClass.dual k) a}

/-- The objects all of whose simple constituents have their class in
`TensorCat.adjointClasses k C`. -/
def adjointPart : ObjectProperty C :=
  ofSimpleClasses (adjointClasses k C)

variable [IsAlgClosed k] {C}

/-- The fusion rules of a fusion category over an algebraically closed field form a fusion
system. -/
theorem SimpleClass.isFusionSystem [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)] :
    FusionClosure.IsFusionSystem
      (fun a b c : SimpleClass C => fusionCoeff k a.out b.out c.out) (SimpleClass.unit k C)
      (SimpleClass.dual k) :=
  SimpleClass.isFusionSystem_of_split k (IsLocallyFinite.exists_eq_smul_id_of_simple k)

omit [IsAlgClosed k] in
/-- A class of simple objects has a non-zero morphism to an object exactly when its
multiplicity in the object is not zero. -/
theorem exists_hom_ne_zero_iff (a : SimpleClass C) (Z : C) :
    (∃ f : a.out ⟶ Z, f ≠ 0) ↔ finrank k (a.out ⟶ Z) ≠ 0 := by
  have := IsLocallyFinite.finite_hom (k := k) a.out Z
  rw [← Nat.pos_iff_ne_zero]
  exact Module.finrank_pos_iff_exists_ne_zero.symm

/-- The class of the unit object is an adjoint class. -/
theorem unit_mem_adjointClasses : SimpleClass.unit k C ∈ adjointClasses k C := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  exact (SimpleClass.isFusionSystem k (C := C)).isAdjointLabel_one

/-- The adjoint part is a fusion subcategory. -/
theorem isThickMonoidal_adjointPart : IsThickMonoidal (adjointPart k C) :=
  isThickMonoidal_ofSimpleClasses k _ (unit_mem_adjointClasses k)
    fun _ _ _ hi hj hl => .mul hi hj hl

omit [IsAlgClosed k] in
/-- The product of a simple object with a right dual of it lies in the adjoint part. -/
theorem adjointPart_tensor_of_exactPairing (X Y : C) [Simple X] [ExactPairing X Y] :
    adjointPart k C (X ⊗ Y) := by
  have := IsMultitensor.simple_of_exactPairing k X Y
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k (SimpleClass.mk X)
  have q' : ExactPairing (SimpleClass.mk X).out Y := exactPairingCongrLeft e
  intro a ha
  refine FusionClosure.IsAdjointLabel.base (i := SimpleClass.mk X) ?_
  rw [fusionCoeff, (Linear.homCongr k (Iso.refl a.out) (e ⊗ᵢ rightDualIso q q')).finrank_eq]
  exact (exists_hom_ne_zero_iff k a _).1 ha

/-- A fusion subcategory contains the adjoint part exactly when it contains the product of
every chosen representative of a class of simple objects with that of the dual class. -/
theorem adjointPart_le_iff (P : ObjectProperty C) [IsThickMonoidal P] :
    adjointPart k C ≤ P ↔ ∀ a : SimpleClass C, P (a.out ⊗ (SimpleClass.dual k a).out) := by
  constructor
  · intro h a
    obtain ⟨q⟩ := SimpleClass.nonempty_exactPairing_out_dual k a
    exact h _ (adjointPart_tensor_of_exactPairing k _ _)
  · intro h Z hZ
    have hsplit := IsLocallyFinite.exists_eq_smul_id_of_simple k (C := C)
    have hlab : ∀ l ∈ adjointClasses k C, P l.out := fun l hl =>
      FusionClosure.IsAdjointLabel.induction_le (D := fun l : SimpleClass C => P l.out)
        (fun i l hl => prop_out_of_finrank_ne_zero k P hsplit (h i) l hl)
        (fun a b l ha hb hl =>
          prop_out_of_finrank_ne_zero k P hsplit (P.prop_tensor ha hb) l hl) hl
    exact IsThickMonoidal.prop_of_forall_out k P fun a ha =>
      hlab a (hZ a ((exists_hom_ne_zero_iff k a Z).2 ha))

/-- The fusion closure of a class of objects that lies in the adjoint part and generates every
product of a simple object with its dual is the adjoint part. -/
theorem fusionClosure_eq_adjointPart (S : ObjectProperty C) (h1 : S ≤ adjointPart k C)
    (h2 : ∀ a : SimpleClass C, fusionClosure k S (a.out ⊗ (SimpleClass.dual k a).out)) :
    fusionClosure k S = adjointPart k C := by
  have := isThickMonoidal_adjointPart k (C := C)
  refine le_antisymm (fun Z hZ => hZ _ (IsThickMonoidal.isFusionSubcategory k _) h1)
    fun Z hZ P hP hS => ?_
  have := IsFusionSubcategory.isThickMonoidal k P
  exact (adjointPart_le_iff k P).2 (fun a => h2 a P hP hS) Z hZ

omit [IsAlgClosed k] in
include k in
/-- A grading of a fusion category is given by the degrees of the simple objects: it is
multiplicative on the fusion rule, a component consists of the objects all of whose simple
constituents have that degree, and the grading is faithful exactly when every degree occurs. -/
theorem Grading.exists_simpleClassDegree {G : Type w'} [Group G] (γ : Grading G C) :
    ∃ d : SimpleClass C → G,
      (∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y) ∧
      (∀ g, γ.component g = ofSimpleClasses {a | d a = g}) ∧
      (γ.IsFaithful ↔ Function.Surjective d) := by
  have := IsLocallyFinite.hasKernels k C
  choose d hd using fun a : SimpleClass C => γ.exists_component_of_simple a.out
  have hcomp : ∀ g, γ.component g = ofSimpleClasses {a | d a = g} := by
    intro g
    ext Z
    constructor
    · rintro hZ a ⟨f, hf⟩
      exact γ.eq_of_hom_ne_zero (hd a) hZ hf
    · intro hZ
      obtain ⟨D⟩ := nonempty_decomposition_out k Z
      obtain ⟨b, hpt, ⟨hb⟩⟩ := D.exists_bicone
      rw [← hpt]
      refine γ.biproduct_mem g b hb fun j => ?_
      have h := hZ (D.idx j) ⟨D.ι j, fun h0 => by
        apply SimpleClass.id_out_ne_zero (D.idx j)
        rw [← D.ι_π j, h0, zero_comp]⟩
      exact h ▸ hd (D.idx j)
  refine ⟨d, fun x y z h => ?_, hcomp, fun hγ g => ?_, fun hd' g => ?_⟩
  · obtain ⟨f, hf⟩ := (exists_hom_ne_zero_iff k z _).2 h
    exact γ.eq_of_hom_ne_zero (hd z) (γ.tensor_mem (hd x) (hd y)) hf
  · obtain ⟨Z, hZ, hZ0⟩ := hγ g
    obtain ⟨a, ha⟩ := exists_finrank_out_ne_zero k hZ0
    rw [hcomp] at hZ
    exact ⟨a, hZ a ((exists_hom_ne_zero_iff k a Z).2 ha)⟩
  · obtain ⟨a, rfl⟩ := hd' g
    exact ⟨a.out, hd a, Simple.not_isZero _⟩

/-- The adjoint part lies in the component of degree `1` of every grading. -/
theorem adjointPart_le_component_one {G : Type w'} [Group G] (γ : Grading G C) :
    adjointPart k C ≤ γ.component 1 := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨d, hd, hcomp, -⟩ := γ.exists_simpleClassDegree k
  rw [hcomp]
  exact fun Z hZ a ha =>
    FusionClosure.IsAdjointLabel.map_eq_one (SimpleClass.isFusionSystem k) hd (hZ a ha)

/-- **The universal grading of a fusion category.** There are a group `U` and a surjective map
`deg` from the classes of simple objects to `U` that is multiplicative on the fusion rule, whose
fibre over `1` is the set of adjoint classes, and through which every such map to a group
factors by a unique homomorphism. -/
theorem exists_universalDegree :
    ∃ (U : Type u) (_ : Group U) (deg : SimpleClass C → U), Function.Surjective deg ∧
      (∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → deg z = deg x * deg y) ∧
      (∀ a, deg a = 1 ↔ a ∈ adjointClasses k C) ∧
      ∀ (G : Type w') [Group G] (d : SimpleClass C → G),
        (∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 → d z = d x * d y) →
        ∃! π : U →* G, ∀ a, π (deg a) = d a := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian k C
  let := Fintype.ofFinite (SimpleClass C)
  exact FusionClosure.exists_universalGrading (SimpleClass.isFusionSystem k)

/-- **The universal grading as a decomposition.** There is a faithful grading of a fusion
category whose component of degree `1` is the adjoint part, such that for every faithful
grading there is a unique homomorphism of the grading groups that sends the degree of every
simple object to its degree; this homomorphism is surjective. -/
theorem exists_universalGrading :
    ∃ (U : Type u) (_ : Group U) (γ : Grading U C), γ.IsFaithful ∧
      γ.component 1 = adjointPart k C ∧
      ∀ (G : Type w') [Group G] (δ : Grading G C), δ.IsFaithful →
        (∃! π : U →* G, ∀ (u : U) (X : C), Simple X → γ.component u X →
          δ.component (π u) X) ∧
        ∀ π : U →* G, (∀ (u : U) (X : C), Simple X → γ.component u X →
          δ.component (π u) X) → Function.Surjective π := by
  obtain ⟨U, hU, deg, hsurj, hmul, hone, huniv⟩ := exists_universalDegree.{w, w'} k (C := C)
  refine ⟨U, hU, Grading.ofSimpleClassDegree k deg hmul, fun u => ?_, ?_, fun G _ δ hδ => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj u
    exact ⟨a.out, (ofSimpleClasses_out_iff k _ a).2 rfl, Simple.not_isZero _⟩
  · change ofSimpleClasses {a | deg a = 1} = ofSimpleClasses (adjointClasses k C)
    simp only [hone, Set.ofPred_mem_eq]
  · obtain ⟨d, hd, hcomp, hfaith⟩ := δ.exists_simpleClassDegree k
    obtain ⟨π, hπ, huniq⟩ := huniv G d hd
    have hiff : ∀ π' : U →* G, (∀ (u : U) (X : C), Simple X →
        (Grading.ofSimpleClassDegree k deg hmul).component u X → δ.component (π' u) X) ↔
        ∀ a, π' (deg a) = d a := by
      refine fun π' => ⟨fun h a => ?_, fun h u X hX hu => ?_⟩
      · have h1 := h (deg a) a.out inferInstance ((ofSimpleClasses_out_iff k _ a).2 rfl)
        rw [hcomp] at h1
        exact ((ofSimpleClasses_out_iff k _ a).1 h1).symm
      · rw [hcomp]
        intro a ha
        have h1 : deg a = u := hu a ha
        exact (h1 ▸ h a).symm
    refine ⟨⟨π, (hiff π).2 hπ, fun π' h => huniq π' ((hiff π').1 h)⟩, fun π' h g => ?_⟩
    obtain ⟨a, ha⟩ := hfaith.1 hδ g
    exact ⟨deg a, ((hiff π').1 h a).trans ha⟩

end TensorCat

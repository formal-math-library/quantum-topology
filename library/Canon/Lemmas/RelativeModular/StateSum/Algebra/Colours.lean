/-
Coloured edge ends of generic degree.
-/
import Canon.Lemmas.ModifiedTrace.Pairwise.RelativeSpherical
import Canon.Lemmas.ModifiedTrace.Pairwise.SixJDrawing
import Canon.Lemmas.TensorCat.Ambidexterity.DualBases

/-!
# Generic coloured ends

A colour of the state sum of modified 6j-symbols is an end of an edge: a generic simple object
with a direction, whose object is the colour or its dual. Reversing the edge is a strict
involution on these ends, the objects of an end and of its reversal are two-sided duals.

## Main definitions

* `RelativeModular.GenericEnd`: the ends, with `GenericEnd.obj`, `GenericEnd.flip`,
  `GenericEnd.deg`.
* `RelativeModular.IsCompleteSystem`: a finite set of ends of one degree that meets every class of
  simple objects of that degree once.
* `FurtherTheory.IsTrivalentAmbidextrous.value_eq_mul_endScalar`: the value of an endomorphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory StringDiagram

universe w₁ w v u

namespace RelativeModular

open PivotalCategoryB TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {G : Type w₁}

/-- The ends of edges coloured by generic simple objects. -/
abbrev GenericEnd (𝒞 : G → ObjectProperty C) (X : Set G) : Type u :=
  {e : C × Bool // IsGenericSimple k 𝒞 X e.1}

variable {k} {𝒞 : G → ObjectProperty C} {X : Set G}

/-- The end with the edge reversed. -/
def GenericEnd.flip (x : GenericEnd k 𝒞 X) : GenericEnd k 𝒞 X :=
  ⟨(x.1.1, !x.1.2), x.2⟩

/-- Reversing twice changes nothing. -/
theorem GenericEnd.flip_flip : Function.Involutive (GenericEnd.flip (k := k) (𝒞 := 𝒞) (X := X)) :=
  fun ⟨⟨_, b⟩, _⟩ => Subtype.ext (Prod.ext rfl (Bool.not_not b))

variable [MonoidalCategory C] [RightRigidCategory C]

/-- The object of an end: its colour where the edge leaves and the dual where it enters. -/
abbrev GenericEnd.obj (x : GenericEnd k 𝒞 X) : C :=
  signedEnd id x.1

variable [PivotalCategoryB C]

attribute [local instance] leftDualPairing

/-- The objects of an end and of its reversal as duals. -/
@[instance_reducible]
def GenericEnd.pairing (x : GenericEnd k 𝒞 X) : ExactPairing x.obj x.flip.obj :=
  endPairing (e := x.1) (e' := x.flip.1) rfl

/-- The reversed end as the first of the two duals. -/
@[instance_reducible]
def GenericEnd.pairing' (x : GenericEnd k 𝒞 X) : ExactPairing x.flip.obj x.obj :=
  endPairing (e := x.flip.1) (e' := x.1) (congrArg Subtype.val (GenericEnd.flip_flip x).symm)

attribute [local instance] GenericEnd.pairing GenericEnd.pairing'

/-- The duality of an end is compatible with the pivotal structure. -/
theorem GenericEnd.pairing_compatible (x : GenericEnd k 𝒞 X) :
    Pivotal.MatesAgree x.obj x.flip.obj x.obj (x.objᘁ : C) (𝟙 x.obj) :=
  endPairing_compatible (e := x.1) (e' := x.flip.1) rfl
    (congrArg Subtype.val (GenericEnd.flip_flip x).symm)

/-- The object of the reversed end is the dual of the object. -/
def GenericEnd.flipObjIso (x : GenericEnd k 𝒞 X) : x.flip.obj ≅ (x.objᘁ : C) :=
  rightDualIso x.pairing HasRightDual.exact

variable [MonoidalPreadditive C] [MonoidalLinear k C] [AddCommGroup G] {d : C → k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The value of an endomorphism is the dimension times its scalar. -/
theorem _root_.FurtherTheory.IsTrivalentAmbidextrous.value_eq_mul_endScalar
    [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] {A : ObjectProperty C}
    (h : FurtherTheory.IsTrivalentAmbidextrous k A d) {V : C} (hV : A V) (f : V ⟶ V) :
    h.value hV f = d V * endScalar k f := by
  obtain ⟨a, rfl⟩ := h.exists_smul_id hV f
  rw [h.value_smul_id, (h.isSimple V hV).endScalar_eq rfl]

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Objects with a non-zero morphism between them have the same degree. -/
theorem IsGrading.eq_of_ne_zero (h : IsGrading 𝒞) {V W : C} {g g' : G} (hg : 𝒞 g V)
    (hg' : 𝒞 g' W) (f : V ⟶ W) (hf : f ≠ 0) : g = g' :=
  by_contra fun hne => hf (h.eq_zero_of_ne hg hg' hne f)

omit [PivotalCategoryB C] [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A simple object has one degree only. -/
theorem IsGrading.eq_of_isSimple (h : IsGrading 𝒞) {V : C} {g g' : G}
    (hs : ModifiedTrace.IsSimple k V) (hg : 𝒞 g V) (hg' : 𝒞 g' V) : g = g' :=
  h.eq_of_ne_zero hg hg' (𝟙 V) hs.id_ne_zero

variable (hC : IsAmbidextrousSpherical k 𝒞 X d)
include hC

/-- The object of an end is generic simple. -/
theorem GenericEnd.isGenericSimple_obj (x : GenericEnd k 𝒞 X) :
    IsGenericSimple k 𝒞 X x.obj := by
  obtain ⟨⟨V, _ | _⟩, hV⟩ := x
  · exact hC.isGenericSimple_rightDual hV
  · exact hV

/-- The dimension of the object of an end is that of its colour. -/
theorem GenericEnd.dim_obj (x : GenericEnd k 𝒞 X) : d x.obj = d x.1.1 := by
  obtain ⟨⟨V, _ | _⟩, hV⟩ := x
  · exact hC.dim_rightDual V hV
  · rfl

omit hC in
open Classical in
/-- The degree of the object of an end. -/
noncomputable def GenericEnd.deg (x : GenericEnd k 𝒞 X) : G :=
  (bif x.1.2 then 1 else -1 : ℤ) • x.2.2.choose

/-- The object of an end has the degree of the end. -/
theorem GenericEnd.mem_deg (x : GenericEnd k 𝒞 X) : 𝒞 x.deg x.obj := by
  obtain ⟨⟨V, _ | _⟩, hV⟩ := x
  · rw [show GenericEnd.deg (k := k) ⟨(V, false), hV⟩ = -hV.2.choose by simp [GenericEnd.deg]]
    exact hC.grading.rightDual_mem hV.2.choose_spec.2
  · rw [show GenericEnd.deg (k := k) ⟨(V, true), hV⟩ = hV.2.choose by simp [GenericEnd.deg]]
    exact hV.2.choose_spec.2

/-- An isomorphism transposed to the duals. -/
def rightDualMapIso {V W : C} (f : V ≅ W) : (Wᘁ : C) ≅ (Vᘁ : C) where
  hom := f.homᘁ
  inv := f.invᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, f.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, f.hom_inv_id, rightAdjointMate_id]

/-- The degree of an end is generic. -/
theorem GenericEnd.deg_notMem (x : GenericEnd k 𝒞 X) : x.deg ∉ X := by
  obtain ⟨⟨V, _ | _⟩, hV⟩ := x
  · simpa [GenericEnd.deg] using hC.small.neg_notMem hV.2.choose_spec.1
  · simpa [GenericEnd.deg] using hV.2.choose_spec.1

omit hC in
/-- The reversed end has the opposite degree. -/
theorem GenericEnd.deg_flip (x : GenericEnd k 𝒞 X) : x.flip.deg = -x.deg := by
  obtain ⟨⟨V, _ | _⟩, hV⟩ := x <;> simp [GenericEnd.deg, GenericEnd.flip]

omit hC in
/-- A finite set of ends of degree `g` that meets every class of simple objects of that degree
exactly once. -/
def IsCompleteSystem (k : Type w) [Field k] [Linear k C] (𝒞 : G → ObjectProperty C) (X : Set G)
    (g : G) (S : Finset (GenericEnd k 𝒞 X)) : Prop :=
  (∀ x ∈ S, x.deg = g) ∧ (∀ x ∈ S, ∀ y ∈ S, (x.obj ≅ y.obj) → x = y) ∧
    ∀ V : C, 𝒞 g V → ModifiedTrace.IsSimple k V → ∃ x ∈ S, Nonempty (V ≅ x.obj)

/-- Two different ends of a complete system have no non-zero morphism between their objects. -/
theorem IsCompleteSystem.eq_zero_of_ne {g : G} {S : Finset (GenericEnd k 𝒞 X)}
    (hS : IsCompleteSystem k 𝒞 X g S) {x y : GenericEnd k 𝒞 X} (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) (f : x.obj ⟶ y.obj) : f = 0 := by
  by_contra hf
  have := hC.isIso_of_ne_zero (x.isGenericSimple_obj hC) (y.isGenericSimple_obj hC) f hf
  exact hne (hS.2.1 x hx y hy (asIso f))

/-- Every generic degree has a complete system. -/
theorem IsAmbidextrousSpherical.exists_isCompleteSystem {g : G} (hg : g ∉ X) :
    ∃ S, IsCompleteSystem k 𝒞 X g S := by
  classical
  obtain ⟨n, T, hT, hcov⟩ := hC.generic_finite g hg
  let e : Fin n → GenericEnd k 𝒞 X := fun i => ⟨(T i, true), (hT i).2, g, hg, (hT i).1⟩
  refine ⟨(Finset.univ.filter fun i => ∀ j < i, IsEmpty (T j ≅ T i)).image e, fun x hx => ?_,
    fun x hx y hy f => ?_, fun V hV hs => ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hC.grading.eq_of_isSimple (k := k) (hT i).2 ((e i).mem_deg hC) (hT i).1
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨j, hj, rfl⟩ := hy
    obtain h | rfl | h := lt_trichotomy i j
    · exact ((hj i h).false f).elim
    · rfl
    · exact ((hi j h).false f.symm).elim
  · obtain ⟨i, ⟨f⟩⟩ := hcov V hV hs
    obtain ⟨j, hj, hmin⟩ := exists_minimal_of_wellFoundedLT
      (fun j => Nonempty (T j ≅ T i)) ⟨i, ⟨Iso.refl _⟩⟩
    refine ⟨e j, Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      fun l hl => ⟨fun a => ?_⟩⟩, rfl⟩, ⟨f ≪≫ hj.some.symm⟩⟩
    exact hl.not_ge (hmin ⟨a ≪≫ hj.some⟩ hl.le)

/-- The reversed ends of a complete system form one for the opposite degree. -/
theorem IsCompleteSystem.flip {g : G} {S : Finset (GenericEnd k 𝒞 X)}
    (hS : IsCompleteSystem k 𝒞 X g S) :
    IsCompleteSystem k 𝒞 X (-g) (S.map ⟨GenericEnd.flip, GenericEnd.flip_flip.injective⟩) := by
  refine ⟨fun x hx => ?_, fun x hx y hy f => ?_, fun V hV hs => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    simp [GenericEnd.deg_flip, hS.1 a ha]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
    refine congrArg _ (hS.2.1 a ha b hb ?_)
    have u : (a.objᘁ : C) ≅ (b.objᘁ : C) := a.flipObjIso.symm ≪≫ f ≪≫ b.flipObjIso
    exact pivotalIso a.obj ≪≫ rightDualMapIso u.symm ≪≫ (pivotalIso b.obj).symm
  · obtain ⟨a, ha, ⟨f⟩⟩ := hS.2.2 (Vᘁ : C) (by simpa using hC.grading.rightDual_mem hV)
      (isSimple_rightDual_of_isSimple hs)
    exact ⟨a.flip, Finset.mem_map.2 ⟨a, ha, rfl⟩,
      ⟨pivotalIso V ≪≫ rightDualMapIso f.symm ≪≫ a.flipObjIso.symm⟩⟩

end RelativeModular

/-
The graded lines inside the twisted category of graded vector spaces.
-/
import Canon.CategoryTheory.Monoidal.TensorCategory.GrCategory
import Canon.Lemmas.CraneYetter.VecGTrivial

/-!
# Graded lines

The library has two monoidal categories of a group `G` with a 3-cocycle `ω`:
`CategoryTheory.TwistedMonoidGradedCategory`, with one object `δ_g` for each element of `G` and
a commutative group of endomorphisms, and the linear category `TensorCat.VecG` of graded vector
spaces. For a cocycle with values in the units of a ring `k`, the first one consists of the
one-dimensional objects of the second and their isomorphisms, with the same tensor product,
associator and unit constraints.

## Main results

* `SharedLemmasB.GradedLines.toVecG k ω`: the monoidal functor that takes `δ_g` to the line of
  degree `g`.
* `SharedLemmasB.GradedLines.existsUnique_map_eq`: each isomorphism between lines comes from
  exactly one morphism.
* `SharedLemmasB.GradedLines.simple_iff`: over a field the lines are the simple objects.
-/

universe u v

open CategoryTheory MonoidalCategory TensorCat

namespace SharedLemmasB.GradedLines

variable (k : Type u) [CommRing k] {G : Type v} [Group G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The cocycle as a function on triples. -/
abbrev onTriples : G × G × G → kˣ := fun p => ω.1 p.1 p.2.1 p.2.2

/-- It is a cocycle on triples. -/
theorem isMulCocycle₃OnProd_onTriples :
    groupCohomology.IsMulCocycle₃OnProd (onTriples k ω) :=
  groupCohomology.mem_mulCocycles₃.1 ω.2

/-- The category with one object `δ_g` for each `g` and the units of `k` as endomorphisms. -/
def Lines : Type v := MonoidalCategory.GrCategory (1 : G →* MulAut kˣ) (onTriples k ω)

instance : Category.{u} (Lines k ω) :=
  inferInstanceAs (Category (MonoidalCategory.GrCategory (1 : G →* MulAut kˣ) (onTriples k ω)))

/-- Its monoidal structure with associator `ω`. -/
instance : MonoidalCategory (Lines k ω) :=
  TwistedMonoidGradedCategory (onTriples k ω) (isMulCocycle₃OnProd_onTriples k ω)

variable {k ω}

/-- The element of the group that an object is. -/
def degree (X : Lines k ω) : G := DeltaCategory.as (A := kˣ) X

/-- The unit that a morphism is. -/
def scalar {X Y : Lines k ω} (f : X ⟶ Y) : kˣ := DeltaCategory.scalar (A := kˣ) f

/-- Morphisms join objects of the same degree. -/
theorem degree_eq {X Y : Lines k ω} (f : X ⟶ Y) : degree X = degree Y :=
  DeltaCategory.as_eq_of_hom (A := kˣ) f

variable (k ω)

/-- The functor from the lines to the graded vector spaces: `δ_g` goes to the line of degree `g`
and a unit to its multiple of the identity. -/
def toVecG : Lines k ω ⥤ VecG k ω where
  obj X := VecG.single k ω (degree X)
  map f := VecG.mono (Equiv.refl PUnit) (fun _ => (degree_eq f).symm) fun _ => (scalar f : k)
  map_id X := (VecG.id_eq_mono (VecG.single k ω (degree X))).symm
  map_comp f g := (VecG.mono_congr (fun _ => rfl) fun _ => Units.val_mul _ _).trans
    (VecG.mono_comp_mono (X := VecG.single k ω _) (Y := VecG.single k ω _)
      (Z := VecG.single k ω _) (Equiv.refl PUnit) (fun _ => (degree_eq f).symm)
      (fun _ => (scalar f : k)) (Equiv.refl PUnit) (fun _ => (degree_eq g).symm)
      fun _ => (scalar g : k)).symm

/-- The image of an object is a line. -/
@[instance_reducible]
def uniqueObj (X : Lines k ω) : Unique ((toVecG k ω).obj X).ι :=
  inferInstanceAs (Unique PUnit)

/-- The unit object is a line. -/
@[instance_reducible]
def uniqueUnit : Unique (𝟙_ (VecG k ω)).ι :=
  inferInstanceAs (Unique PUnit)

attribute [local instance] uniqueObj uniqueUnit VecG.uniqueLineTensor

variable {k ω} in
/-- The scalar of a monomial morphism between lines. -/
theorem lineScalar_mono {X Y : VecG k ω} [Unique X.ι] [Unique Y.ι] (e : X.ι ≃ Y.ι)
    (he : VecG.Obj.DegPreserving X Y e) (s : X.ι → k) :
    VecG.lineScalar (VecG.mono e he s) = s default :=
  (VecG.mat_mono_apply e he s default default).trans (if_pos (Subsingleton.elim _ _))

/-- The scalar of the image of a morphism is the unit that it is. -/
theorem lineScalar_toVecG_map {X Y : Lines k ω} (f : X ⟶ Y) :
    VecG.lineScalar ((toVecG k ω).map f) = scalar f :=
  lineScalar_mono (X := (toVecG k ω).obj X) (Y := (toVecG k ω).obj Y) _
    (fun _ => (degree_eq f).symm) _

/-- The product of two lines is the line of the product of their degrees. -/
def muIso (X Y : Lines k ω) :
    (toVecG k ω).obj X ⊗ (toVecG k ω).obj Y ≅ (toVecG k ω).obj (X ⊗ Y) :=
  VecG.monoIso (Equiv.punitProd PUnit) (fun _ => rfl) fun _ => 1

/-- It takes the product of the basis vectors to the basis vector. -/
theorem lineScalar_muIso_hom (X Y : Lines k ω) : VecG.lineScalar (muIso k ω X Y).hom = 1 :=
  (lineScalar_mono (X := (toVecG k ω).obj X ⊗ (toVecG k ω).obj Y)
    (Y := (toVecG k ω).obj (X ⊗ Y)) _ (fun _ => rfl) _).trans Units.val_one

variable {k ω} in
/-- The scalar of the associator of three lines is the value of the cocycle. -/
theorem lineScalar_associator (X Y Z : VecG k ω) [Unique X.ι] [Unique Y.ι] [Unique Z.ι] :
    VecG.lineScalar (α_ X Y Z).hom = ω.1 (X.deg default) (Y.deg default) (Z.deg default) :=
  lineScalar_mono (X := (X ⊗ Y) ⊗ Z) (Y := X ⊗ Y ⊗ Z) _ (VecG.degPreserving_prodAssoc X Y Z) _

variable {k ω} in
/-- The scalar of the left unit constraint of a line. -/
theorem lineScalar_leftUnitor (X : VecG k ω) [Unique X.ι] :
    VecG.lineScalar (λ_ X).hom = ((ω.1 1 1 (X.deg default))⁻¹ : kˣ) :=
  lineScalar_mono (X := 𝟙_ (VecG k ω) ⊗ X) _ (VecG.degPreserving_punitProd X) _

variable {k ω} in
/-- The scalar of the right unit constraint of a line. -/
theorem lineScalar_rightUnitor (X : VecG k ω) [Unique X.ι] :
    VecG.lineScalar (ρ_ X).hom = ω.1 (X.deg default) 1 1 :=
  lineScalar_mono (X := X ⊗ 𝟙_ (VecG k ω)) _ (VecG.degPreserving_prodPUnit X) _

/-- The functor is monoidal: the associators and the unit constraints agree. -/
def coreMonoidal : (toVecG k ω).CoreMonoidal where
  εIso := Iso.refl _
  μIso := muIso k ω
  μIso_hom_natural_left f Y := by
    refine VecG.hom_ext_lineScalar ?_
    rw [VecG.lineScalar_comp, VecG.lineScalar_comp, VecG.lineScalar_whiskerRight,
      lineScalar_muIso_hom, lineScalar_muIso_hom, lineScalar_toVecG_map, lineScalar_toVecG_map,
      mul_one, one_mul]
    rfl
  μIso_hom_natural_right X f := by
    refine VecG.hom_ext_lineScalar ?_
    rw [VecG.lineScalar_comp, VecG.lineScalar_comp, VecG.lineScalar_whiskerLeft,
      lineScalar_muIso_hom, lineScalar_muIso_hom, lineScalar_toVecG_map, lineScalar_toVecG_map,
      mul_one, one_mul]
    rfl
  associativity X Y Z := by
    refine VecG.hom_ext_lineScalar ?_
    simp only [VecG.lineScalar_comp, VecG.lineScalar_whiskerLeft, VecG.lineScalar_whiskerRight,
      lineScalar_muIso_hom, lineScalar_toVecG_map, mul_one, one_mul]
    exact (lineScalar_associator ((toVecG k ω).obj X) ((toVecG k ω).obj Y)
      ((toVecG k ω).obj Z)).symm
  left_unitality X := by
    refine VecG.hom_ext_lineScalar ?_
    simp only [VecG.lineScalar_comp, VecG.lineScalar_whiskerRight, lineScalar_muIso_hom,
      lineScalar_toVecG_map, lineScalar_leftUnitor, one_mul]
    exact ((congrArg (· * _) (VecG.lineScalar_id (𝟙_ (VecG k ω)))).trans (one_mul _)).symm
  right_unitality X := by
    refine VecG.hom_ext_lineScalar ?_
    simp only [VecG.lineScalar_comp, VecG.lineScalar_whiskerLeft, lineScalar_muIso_hom,
      lineScalar_toVecG_map, lineScalar_rightUnitor, one_mul]
    exact ((congrArg (· * _) (VecG.lineScalar_id (𝟙_ (VecG k ω)))).trans (one_mul _)).symm

/-- The functor from the lines to the graded vector spaces is monoidal. -/
instance : (toVecG k ω).Monoidal := (coreMonoidal k ω).toMonoidal

/-- Each isomorphism between the images of two objects comes from exactly one morphism. -/
theorem existsUnique_map_eq [Nontrivial k] {X Y : Lines k ω}
    (e : (toVecG k ω).obj X ≅ (toVecG k ω).obj Y) : ∃! f : X ⟶ Y, (toVecG k ω).map f = e.hom := by
  have h1 : VecG.lineScalar e.hom * VecG.lineScalar e.inv = 1 := by
    rw [← VecG.lineScalar_comp, e.hom_inv_id, VecG.lineScalar_id]
  have h2 : VecG.lineScalar e.inv * VecG.lineScalar e.hom = 1 := by rw [mul_comm, h1]
  have hd : degree X = degree Y := by
    by_contra h
    refine one_ne_zero (h1.symm.trans (mul_eq_zero_of_left ?_ _))
    exact VecG.mat_eq_zero e.hom h
  refine ⟨DeltaCategory.homMk (A := kˣ) hd ⟨_, _, h1, h2⟩, VecG.hom_ext_lineScalar
    (lineScalar_toVecG_map k ω _), fun f hf => DeltaCategory.hom_ext (A := kˣ) (Units.ext ?_)⟩
  exact (lineScalar_toVecG_map k ω f).symm.trans (congrArg _ hf)

/-- Over a field the images are the simple objects, up to isomorphism. -/
theorem simple_iff {k : Type u} [Field k] {ω : groupCohomology.mulCocycles₃ G kˣ} (S : VecG k ω) :
    Simple S ↔ ∃ X : Lines k ω, Nonempty (S ≅ (toVecG k ω).obj X) := by
  refine ⟨fun hS => ?_, fun ⟨X, ⟨e⟩⟩ => ?_⟩
  · obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple S
    exact ⟨DeltaCategory.of (G := G) (A := kˣ) (S.deg i), ⟨(asIso (VecG.incl S i)).symm⟩⟩
  · exact Simple.of_iso (Y := VecG.single k ω (degree X)) e

end SharedLemmasB.GradedLines

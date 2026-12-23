import Canon.Lemmas.TensorCat.NilpotentSubcategory
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.CyclicallyNilpotentEquivalence
import Canon.Lemmas.TensorCat.SemisimpleDirectSum

/-!
# Images of cyclically nilpotent fusion categories

Let `C` be a cyclically nilpotent fusion category, `E` a fusion category and `Φ : C ⥤ E` an
additive functor, not required to be monoidal, that sends the unit object to the unit object
and such that `Φ X ⊗ Φ Y` is a retract of `Φ (X ⊗ Y)` for all `X` and `Y`. Then the retracts
of the values of `Φ` form a fusion subcategory of `E` that is cyclically nilpotent.

* `TensorCat.retractImage Φ Q`: the retracts of the values of `Φ` on the objects of a class.
* `TensorCat.Grading.exists_grading_retractImage`: the inductive step. For a faithful grading
  of `C` by a cyclic group, the image is graded by a quotient of the group, with trivial
  component the image of the trivial component.
* `TensorCat.IsCyclicallyNilpotent.fullSubcategory_retractImage`: the theorem.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe x w v u v' u'

section RetractImage

variable {C : Type u} [Category.{v} C] {E : Type u'} [Category.{v'} E]

/-- The objects of `E` that are retracts of a value of the functor `Φ` at an object of the
class `Q`. -/
def retractImage (Φ : C ⥤ E) (Q : ObjectProperty C) : ObjectProperty E :=
  fun Y => ∃ X, Q X ∧ Nonempty (Retract Y (Φ.obj X))

/-- A retract of an object of the retract image lies in the retract image. -/
theorem retractImage_of_retract (Φ : C ⥤ E) (Q : ObjectProperty C) {Y Y' : E}
    (r : Retract Y' Y) (h : retractImage Φ Q Y) : retractImage Φ Q Y' := by
  obtain ⟨X, hX, ⟨s⟩⟩ := h
  exact ⟨X, hX, ⟨r.trans s⟩⟩

/-- The retract image is monotone in the class of objects. -/
theorem retractImage_mono (Φ : C ⥤ E) {Q Q' : ObjectProperty C} (h : Q ≤ Q') :
    retractImage Φ Q ≤ retractImage Φ Q' :=
  fun _ ⟨X, hX, r⟩ => ⟨X, h X hX, r⟩

end RetractImage

section Monoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {E : Type u'} [Category.{v'} E] [MonoidalCategory E]

/-- The tensor product of two retracts is a retract of the tensor product. -/
def retractTensor {X X' Y Y' : E} (r : Retract X Y) (r' : Retract X' Y') :
    Retract (X ⊗ X') (Y ⊗ Y') where
  i := r.i ⊗ₘ r'.i
  r := r.r ⊗ₘ r'.r
  retract := by rw [tensorHom_comp_tensorHom, r.retract, r'.retract, id_tensorHom_id]

/-- If the tensor product of two values of `Φ` is a retract of the value at the tensor
product, the classes `retractImage Φ Q` multiply as the classes `Q` do. -/
theorem retractImage_tensor (Φ : C ⥤ E)
    (h2 : ∀ X Y : C, Nonempty (Retract (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y))))
    {Q₁ Q₂ Q₃ : ObjectProperty C} (hQ : ∀ X X', Q₁ X → Q₂ X' → Q₃ (X ⊗ X')) {Y Y' : E}
    (hY : retractImage Φ Q₁ Y) (hY' : retractImage Φ Q₂ Y') :
    retractImage Φ Q₃ (Y ⊗ Y') := by
  obtain ⟨X, hX, ⟨r⟩⟩ := hY
  obtain ⟨X', hX', ⟨r'⟩⟩ := hY'
  obtain ⟨s⟩ := h2 X X'
  exact ⟨X ⊗ X', hQ X X' hX hX', ⟨(retractTensor r r').trans s⟩⟩

end Monoidal

section Additive

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {E : Type u'} [Category.{v'} E] [Preadditive E]

/-- For an additive functor `Φ` and a class `Q` closed under finite direct sums, the class
`retractImage Φ Q` is closed under finite direct sums. -/
theorem retractImage_bicone [HasFiniteBiproducts C] (Φ : C ⥤ E) [Φ.Additive]
    (Q : ObjectProperty C)
    (hQ : ∀ {n : ℕ} {X : Fin n → C} (c : Bicone X), c.IsBilimit → (∀ i, Q (X i)) → Q c.pt)
    {n : ℕ} {Y : Fin n → E} (b : Bicone Y) (hb : b.IsBilimit)
    (hY : ∀ i, retractImage Φ Q (Y i)) : retractImage Φ Q b.pt := by
  choose X hX r using hY
  have r' : ∀ i, Retract (Y i) (Φ.obj (X i)) := fun i => (r i).some
  refine ⟨⨁ X, hQ (biproduct.bicone X) (biproduct.isBilimit X) hX, ⟨?_⟩⟩
  refine ⟨∑ i, b.π i ≫ (r' i).i ≫ Φ.map (biproduct.ι X i),
    ∑ i, Φ.map (biproduct.π X i) ≫ (r' i).r ≫ b.ι i, ?_⟩
  rw [Preadditive.sum_comp]
  have key : ∀ i, (b.π i ≫ (r' i).i ≫ Φ.map (biproduct.ι X i)) ≫
      ∑ j, Φ.map (biproduct.π X j) ≫ (r' j).r ≫ b.ι j = b.π i ≫ b.ι i := by
    intro i
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · simp only [Category.assoc]
      rw [← Φ.map_comp_assoc, biproduct.ι_π_self, Φ.map_id, Category.id_comp,
        (r' i).retract_assoc]
    · intro j _ hji
      simp only [Category.assoc]
      rw [← Φ.map_comp_assoc, biproduct.ι_π_ne X (Ne.symm hji), Φ.map_zero, zero_comp,
        comp_zero, comp_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [Finset.sum_congr rfl fun i _ => key i]
  exact IsBilimit.total hb

/-- The binary form of `retractImage_bicone`. -/
theorem retractImage_binaryBicone [HasBinaryBiproducts C] (Φ : C ⥤ E) [Φ.Additive]
    (Q : ObjectProperty C)
    (hQ : ∀ {X X' : C} (c : BinaryBicone X X'), c.IsBilimit → Q X → Q X' → Q c.pt)
    {Y Y' : E} (b : BinaryBicone Y Y') (hb : b.IsBilimit)
    (hY : retractImage Φ Q Y) (hY' : retractImage Φ Q Y') : retractImage Φ Q b.pt := by
  obtain ⟨X, hX, ⟨r⟩⟩ := hY
  obtain ⟨X', hX', ⟨r'⟩⟩ := hY'
  refine ⟨X ⊞ X', hQ (BinaryBiproduct.bicone X X') (BinaryBiproduct.isBilimit X X') hX hX', ⟨?_⟩⟩
  refine ⟨b.fst ≫ r.i ≫ Φ.map biprod.inl + b.snd ≫ r'.i ≫ Φ.map biprod.inr,
    Φ.map biprod.fst ≫ r.r ≫ b.inl + Φ.map biprod.snd ≫ r'.r ≫ b.inr, ?_⟩
  simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
  rw [← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc]
  simp only [biprod.inl_fst, biprod.inl_snd, biprod.inr_fst, biprod.inr_snd, Φ.map_id,
    Φ.map_zero, Category.id_comp, zero_comp, comp_zero, add_zero, zero_add]
  rw [r.retract_assoc, r'.retract_assoc]
  exact IsBilimit.binary_total hb

end Additive

section Simple

variable {E : Type u'} [Category.{v'} E] [Preadditive E] [HasKernels E]

/-- A simple retract of an object whose identity is a finite sum of endomorphisms, the `j`-th
factoring through `V j`, is a retract of one of the objects `V j`: one of the composites is a
non-zero endomorphism of the simple object, hence invertible. -/
theorem exists_retract_of_sum_eq_id {S W : E} [Simple S] (r : Retract S W) {J : Type*}
    [Fintype J] {V : J → E} (p : ∀ j, W ⟶ V j) (q : ∀ j, V j ⟶ W)
    (h : ∑ j, p j ≫ q j = 𝟙 W) : ∃ j, Nonempty (Retract S (V j)) := by
  by_contra hcon
  have h0 : ∀ j, r.i ≫ p j ≫ q j ≫ r.r = 0 := by
    intro j
    by_contra hne
    have := (isIso_iff_nonzero (r.i ≫ p j ≫ q j ≫ r.r)).2 hne
    exact hcon ⟨j, ⟨⟨r.i ≫ p j, q j ≫ r.r ≫ inv (r.i ≫ p j ≫ q j ≫ r.r), by
      simpa only [Category.assoc] using IsIso.hom_inv_id (r.i ≫ p j ≫ q j ≫ r.r)⟩⟩⟩
  apply id_nonzero S
  calc 𝟙 S = r.i ≫ (∑ j, p j ≫ q j) ≫ r.r := by rw [h]; simp
    _ = ∑ j, r.i ≫ p j ≫ q j ≫ r.r := by
        simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
    _ = 0 := Finset.sum_eq_zero fun j _ => h0 j

/-- A non-zero morphism between direct sums of finitely many simple objects: some simple
object is a retract of both the source and the target. -/
theorem exists_simple_retract_of_ne_zero {Y Y' : E}
    (hY : ∃ (n : ℕ) (S : Fin n → E) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y ≅ b.pt))
    (hY' : ∃ (n : ℕ) (S : Fin n → E) (b : Bicone S),
      (∀ i, Simple (S i)) ∧ Nonempty b.IsBilimit ∧ Nonempty (Y' ≅ b.pt))
    (f : Y ⟶ Y') (hf : f ≠ 0) :
    ∃ T : E, Simple T ∧ Nonempty (Retract T Y) ∧ Nonempty (Retract T Y') := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hY
  obtain ⟨n', S', b', hS', ⟨hb'⟩, ⟨e'⟩⟩ := hY'
  obtain ⟨j, l, hjl⟩ : ∃ j l, b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l ≠ 0 := by
    by_contra hcon
    have h0 : ∀ j l, b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l = 0 := fun j l =>
      by_contra fun h => hcon ⟨j, l, h⟩
    apply hf
    calc f = (e.hom ≫ (∑ j, b.π j ≫ b.ι j) ≫ e.inv) ≫ f ≫
          (e'.hom ≫ (∑ l, b'.π l ≫ b'.ι l) ≫ e'.inv) := by
          rw [IsBilimit.total hb, IsBilimit.total hb']; simp
      _ = ∑ j, ∑ l, e.hom ≫ b.π j ≫ (b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l) ≫ b'.ι l ≫ e'.inv := by
          simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
          rw [Finset.sum_comm]
      _ = 0 := by
          simp only [h0, zero_comp, comp_zero, Finset.sum_const_zero]
  have := hS j
  have := hS' l
  have hiso : IsIso (b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l) := isIso_of_hom_simple hjl
  refine ⟨S j, hS j, ⟨⟨b.ι j ≫ e.inv, e.hom ≫ b.π j, by simp⟩⟩,
    ⟨⟨(b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l) ≫ b'.ι l ≫ e'.inv,
      e'.hom ≫ b'.π l ≫ inv (b.ι j ≫ e.inv ≫ f ≫ e'.hom ≫ b'.π l), ?_⟩⟩⟩
  have key : ∀ (ψ : S j ⟶ S' l) [IsIso ψ],
      (ψ ≫ b'.ι l ≫ e'.inv) ≫ e'.hom ≫ b'.π l ≫ inv ψ = 𝟙 _ := by
    intro ψ _
    have h1 : b'.ι l ≫ b'.π l = 𝟙 _ := bicone_ι_π_self b' l
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h1, IsIso.hom_inv_id]
  exact key _

end Simple

section Group

/-- In a finite group a submonoid is closed under inverses: the inverse of an element is a
power of it. -/
theorem inv_mem_of_mem_submonoid_of_finite {G : Type*} [Group G] [Finite G] (M : Submonoid G)
    {a : G} (ha : a ∈ M) : a⁻¹ ∈ M := by
  have hinv : a⁻¹ = a ^ (orderOf a - 1) :=
    inv_eq_of_mul_eq_one_right (by
      rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one])
  rw [hinv]
  exact M.pow_mem ha _

end Group

section Fusion

variable (k : Type w) [Field k] {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [IsFusion k E]

include k in
/-- In a fusion category the unit object is a retract of the tensor product of a non-zero
object and a dual of it: the coevaluation is a non-zero morphism from a simple object to a
semisimple object. -/
theorem nonempty_retract_unit_tensor {T T' : E} [ExactPairing T T'] (hT : ¬ IsZero T) :
    Nonempty (Retract (𝟙_ E) (T ⊗ T')) := by
  have : HasKernels E := IsLocallyFinite.hasKernels k E
  have : Simple (𝟙_ E) := IsFusion.simple_unit k E
  have : MonoidalPreadditive E := IsMultitensor.monoidalPreadditiveB k
  have hne : η_ T T' ≠ 0 := by
    intro h0
    apply hT
    rw [IsZero.iff_id_eq_zero]
    have hz := ExactPairing.evaluation_coevaluation T T'
    rw [h0, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
    calc 𝟙 T = (λ_ T).inv ≫ ((λ_ T).hom ≫ (ρ_ T).inv) ≫ (ρ_ T).hom := by simp
      _ = 0 := by rw [← hz, zero_comp, comp_zero]
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_retraction (exists_bicone_simple k (T ⊗ T')) hne
  exact ⟨⟨η_ T T', r, hr⟩⟩

end Fusion

section Thick

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [HasBinaryBiproducts C]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [MonoidalCategory E]

/-- The retracts of the values of an additive functor `Φ`, for which the unit object is a
retract of the value at the unit object and `Φ X ⊗ Φ Y` is a retract of `Φ (X ⊗ Y)`, form a
thick monoidal class. -/
theorem isThickMonoidal_retractImage (Φ : C ⥤ E) [Φ.Additive]
    (h1 : Nonempty (Retract (𝟙_ E) (Φ.obj (𝟙_ C))))
    (h2 : ∀ X Y : C, Nonempty (Retract (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y)))) :
    IsThickMonoidal (retractImage Φ ⊤) where
  prop_unit := ⟨𝟙_ C, trivial, h1⟩
  prop_tensor _ _ hX hY := retractImage_tensor Φ h2 (fun _ _ _ _ => trivial) hX hY
  of_retract r h := retractImage_of_retract Φ ⊤ r h
  prop_biprod b hb hX hY :=
    retractImage_binaryBicone Φ ⊤ (fun _ _ _ _ => trivial) b hb hX hY

end Thick

section Step

variable (k : Type w) [Field k] [IsAlgClosed k]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [IsFusion k E]
  {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {G : Type x} [Group G]
  (γ : Grading G C) (Φ : C ⥤ E) [Φ.Additive]

omit [IsAlgClosed k] in
include k in
/-- A simple retract of `Φ X` is a retract of `Φ X'` for a homogeneous direct summand `X'` of
`X`. -/
theorem Grading.exists_homogeneous_retract {S : E} [Simple S] {X : C}
    (r : Retract S (Φ.obj X)) :
    ∃ (g : G) (X' : C), γ.component g X' ∧ Nonempty (Retract X' X) ∧
      Nonempty (Retract S (Φ.obj X')) := by
  have : HasKernels E := IsLocallyFinite.hasKernels k E
  obtain ⟨n, g, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  obtain ⟨i, hi⟩ := exists_retract_of_sum_eq_id r (V := fun i => Φ.obj (Y i))
    (fun i => Φ.map (e.hom ≫ b.π i)) (fun i => Φ.map (b.ι i ≫ e.inv)) (by
      calc ∑ i, Φ.map (e.hom ≫ b.π i) ≫ Φ.map (b.ι i ≫ e.inv)
          = Φ.map (e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv) := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
              Φ.map_sum, Φ.map_comp]
        _ = 𝟙 _ := by rw [IsBilimit.total hb]; simp)
  exact ⟨g i, Y i, hY i, ⟨⟨b.ι i ≫ e.inv, e.hom ≫ b.π i, by simp⟩⟩, hi⟩

variable [Finite G]

/-- The degrees of the homogeneous objects `X` such that the unit object is a retract of
`Φ X`: a submonoid of the grading group, hence a subgroup when the group is finite. -/
def Grading.unitDegrees (h1 : Nonempty (Retract (𝟙_ E) (Φ.obj (𝟙_ C))))
    (h2 : ∀ X Y : C, Nonempty (Retract (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y)))) : Subgroup G :=
  let M : Submonoid G :=
    { carrier := {g | ∃ X, γ.component g X ∧ Nonempty (Retract (𝟙_ E) (Φ.obj X))}
      one_mem' := ⟨𝟙_ C, γ.unit_mem, h1⟩
      mul_mem' := by
        rintro a b ⟨X, hX, ⟨r⟩⟩ ⟨X', hX', ⟨r'⟩⟩
        obtain ⟨s⟩ := h2 X X'
        exact ⟨X ⊗ X', γ.tensor_mem hX hX',
          ⟨((Retract.ofIso (λ_ (𝟙_ E)).symm).trans (retractTensor r r')).trans s⟩⟩ }
  { M with inv_mem' := fun ha => inv_mem_of_mem_submonoid_of_finite M ha }

omit [MonoidalCategory E] in
/-- A retract of a zero object is a zero object. -/
theorem isZero_of_retract {V W : E} (r : Retract V W) (hW : IsZero W) : IsZero V := by
  rw [IsZero.iff_id_eq_zero, ← r.retract, hW.eq_of_tgt r.i 0, zero_comp]

/-- The degrees of the homogeneous objects `X` with `Φ X` not zero: a submonoid of the
grading group, since tensor products of non-zero objects of a fusion category are not zero,
hence a subgroup when the group is finite. -/
def Grading.imageDegrees (h1 : Nonempty (Retract (𝟙_ E) (Φ.obj (𝟙_ C))))
    (h2 : ∀ X Y : C, Nonempty (Retract (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y)))) : Subgroup G :=
  let M : Submonoid G :=
    { carrier := {g | ∃ X, γ.component g X ∧ ¬ IsZero (Φ.obj X)}
      one_mem' := by
        obtain ⟨r⟩ := h1
        have : Simple (𝟙_ E) := IsFusion.simple_unit k E
        exact ⟨𝟙_ C, γ.unit_mem, fun h0 => Simple.not_isZero (𝟙_ E) (isZero_of_retract r h0)⟩
      mul_mem' := by
        rintro a b ⟨X, hX, hX0⟩ ⟨X', hX', hX0'⟩
        obtain ⟨s⟩ := h2 X X'
        exact ⟨X ⊗ X', γ.tensor_mem hX hX', fun h0 =>
          not_isZero_tensor_of_isFusion k hX0 hX0' (isZero_of_retract s h0)⟩ }
  { M with inv_mem' := fun ha => inv_mem_of_mem_submonoid_of_finite M ha }

variable [HasBinaryBiproducts C]

include k in
/-- Two homogeneous objects under whose values the same simple object lies have degrees that
differ by an element of `unitDegrees`. -/
theorem Grading.mul_inv_mem_unitDegrees (h1 : Nonempty (Retract (𝟙_ E) (Φ.obj (𝟙_ C))))
    (h2 : ∀ X Y : C, Nonempty (Retract (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y))))
    {T : E} [Simple T] {a b : G} {X X' : C} (hX : γ.component a X) (hX' : γ.component b X')
    (r : Retract T (Φ.obj X)) (r' : Retract T (Φ.obj X')) :
    a * b⁻¹ ∈ γ.unitDegrees Φ h1 h2 := by
  have hP := isThickMonoidal_retractImage Φ h1 h2
  have : HasKernels E := IsLocallyFinite.hasKernels k E
  have : MonoidalPreadditive E := IsMultitensor.monoidalPreadditiveB k
  let _ : RigidCategory E := IsMultitensor.rigidCategory k E
  have hT : retractImage Φ ⊤ T := ⟨X, trivial, ⟨r⟩⟩
  have hT' : retractImage Φ ⊤ (Tᘁ) :=
    IsThickMonoidal.prop_rightDual k (retractImage Φ ⊤) (X := T) (Y := Tᘁ) hT
  obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := exists_bicone_simple k (Tᘁ)
  obtain ⟨u⟩ := nonempty_retract_unit_tensor k (T := T) (T' := Tᘁ) (Simple.not_isZero T)
  have : Simple (𝟙_ E) := IsFusion.simple_unit k E
  obtain ⟨j, ⟨uj⟩⟩ := exists_retract_of_sum_eq_id u (V := fun j => T ⊗ S j)
    (fun j => T ◁ (e.hom ≫ c.π j)) (fun j => T ◁ (c.ι j ≫ e.inv)) (by
      calc ∑ j, T ◁ (e.hom ≫ c.π j) ≫ T ◁ (c.ι j ≫ e.inv)
          = T ◁ (e.hom ≫ (∑ j, c.π j ≫ c.ι j) ≫ e.inv) := by
            simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc,
              whiskerLeft_sum, MonoidalCategory.whiskerLeft_comp]
        _ = 𝟙 _ := by rw [IsBilimit.total hc]; simp)
  have := hS j
  have hSj : retractImage Φ ⊤ (S j) :=
    retractImage_of_retract Φ ⊤ ⟨c.ι j ≫ e.inv, e.hom ≫ c.π j, by simp⟩ hT'
  obtain ⟨X'', -, ⟨rj⟩⟩ := hSj
  obtain ⟨d, W, hW, -, ⟨rW⟩⟩ := γ.exists_homogeneous_retract k Φ rj
  obtain ⟨s⟩ := h2 X W
  obtain ⟨s'⟩ := h2 X' W
  have ha : a * d ∈ γ.unitDegrees Φ h1 h2 :=
    ⟨X ⊗ W, γ.tensor_mem hX hW, ⟨(uj.trans (retractTensor r rW)).trans s⟩⟩
  have hb : b * d ∈ γ.unitDegrees Φ h1 h2 :=
    ⟨X' ⊗ W, γ.tensor_mem hX' hW, ⟨(uj.trans (retractTensor r' rW)).trans s'⟩⟩
  have hab : a * b⁻¹ = (a * d) * (b * d)⁻¹ := by group
  rw [hab]
  exact mul_mem ha (inv_mem hb)

variable [MonoidalPreadditive C] [HasFiniteBiproducts C]

include k in
/-- **The step.** Let `γ` be a grading of `C` by a finite cyclic group `G` and `Φ` an additive
functor to a fusion category such that the unit object is a retract of `Φ 𝟙` and `Φ X ⊗ Φ Y`
is a retract of `Φ (X ⊗ Y)`. Then the category of retracts of the values of `Φ` is faithfully
graded by a cyclic group, a subquotient of `G`, and the component of degree `1` consists of
the retracts of the values of `Φ` at the objects of degree `1`. -/
theorem Grading.exists_grading_retractImage [IsCyclic G]
    (h1 : Nonempty (Retract (𝟙_ E) (Φ.obj (𝟙_ C))))
    (h2 : ∀ X Y : C, Nonempty (Retract (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y))))
    (P : ObjectProperty E) [IsThickMonoidal P] (hP : ∀ Y, P Y ↔ retractImage Φ ⊤ Y) :
    ∃ (Z : Type x) (_ : Group Z) (_ : IsCyclic Z) (γ' : Grading Z P.FullSubcategory),
      γ'.IsFaithful ∧
        ∀ Y : P.FullSubcategory,
          γ'.component 1 Y ↔ retractImage Φ (γ.component 1) Y.obj := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : HasKernels E := IsLocallyFinite.hasKernels k E
  have hcomm : ∀ a b : G, a * b = b * a := fun a b =>
    (IsCyclic.isMulCommutative (α := G)).is_comm.comm a b
  have hN : (γ.unitDegrees Φ h1 h2).Normal :=
    ⟨fun n hn g => by rw [hcomm g n, mul_inv_cancel_right]; exact hn⟩
  let π : G →* G ⧸ γ.unitDegrees Φ h1 h2 := QuotientGroup.mk' (γ.unitDegrees Φ h1 h2)
  let H : Subgroup (G ⧸ γ.unitDegrees Φ h1 h2) := (γ.imageDegrees k Φ h1 h2).map π
  have hcyc : IsCyclic (G ⧸ γ.unitDegrees Φ h1 h2) :=
    isCyclic_of_surjective π (QuotientGroup.mk'_surjective _)
  -- a simple object of the image has one degree only
  have key : ∀ {T : E} [Simple T] {z z' : G ⧸ γ.unitDegrees Φ h1 h2},
      retractImage Φ ((γ.coarsen π).component z) T →
      retractImage Φ ((γ.coarsen π).component z') T → z = z' := by
    rintro T _ z z' ⟨X, hX, ⟨r⟩⟩ ⟨X', hX', ⟨r'⟩⟩
    obtain ⟨a, X₁, ha, ⟨s₁⟩, ⟨r₁⟩⟩ := γ.exists_homogeneous_retract k Φ r
    obtain ⟨b, X₁', hb, ⟨s₁'⟩, ⟨r₁'⟩⟩ := γ.exists_homogeneous_retract k Φ r'
    have h0 : ¬ IsZero X₁ := fun h0 =>
      Simple.not_isZero T (isZero_of_retract r₁ (Φ.map_isZero h0))
    have h0' : ¬ IsZero X₁' := fun h0 =>
      Simple.not_isZero T (isZero_of_retract r₁' (Φ.map_isZero h0))
    have hz : π a = z := (γ.coarsen π).eq_of_mem_of_mem h0 (γ.coarsen_component_of_mem π ha)
      ((γ.coarsen π).of_retract s₁.i s₁.r s₁.retract hX)
    have hz' : π b = z' := (γ.coarsen π).eq_of_mem_of_mem h0'
      (γ.coarsen_component_of_mem π hb) ((γ.coarsen π).of_retract s₁'.i s₁'.r s₁'.retract hX')
    have hmem := γ.mul_inv_mem_unitDegrees k Φ h1 h2 ha hb r₁ r₁'
    have h1' : π (a * b⁻¹) = 1 := (QuotientGroup.eq_one_iff _).2 hmem
    rw [map_mul, map_inv, mul_inv_eq_one] at h1'
    rw [← hz, ← hz', h1']
  -- a simple object of the image has a degree in `H`
  have hdeg : ∀ {T : E} [Simple T], P T →
      ∃ h : H, retractImage Φ ((γ.coarsen π).component (h : G ⧸ γ.unitDegrees Φ h1 h2)) T := by
    intro T _ hT
    obtain ⟨X, -, ⟨r⟩⟩ := (hP T).1 hT
    obtain ⟨a, W, hW, -, ⟨rW⟩⟩ := γ.exists_homogeneous_retract k Φ r
    have ha : a ∈ γ.imageDegrees k Φ h1 h2 :=
      ⟨W, hW, fun h0 => Simple.not_isZero T (isZero_of_retract rW h0)⟩
    exact ⟨⟨π a, Subgroup.mem_map_of_mem π ha⟩, W, γ.coarsen_component_of_mem π hW, ⟨rW⟩⟩
  have hadd : MonoidalPreadditive E := IsMultitensor.monoidalPreadditiveB k
  let γ' : Grading H P.FullSubcategory :=
    Grading.ofTensorAdditive
      (component := fun h => fun Y =>
        retractImage Φ ((γ.coarsen π).component (h : G ⧸ γ.unitDegrees Φ h1 h2)) Y.obj)
      (tensor_mem := fun hX hY =>
        retractImage_tensor Φ h2 (fun _ _ hA hB => (γ.coarsen π).tensor_mem hA hB) hX hY)
      (eq_zero_of_ne := by
        intro g h hne X Y hX hY f
        by_contra hf
        have hf' : f.hom ≠ 0 := fun h0 => hf (by ext; exact h0)
        obtain ⟨T, hT, ⟨rT⟩, ⟨rT'⟩⟩ := exists_simple_retract_of_ne_zero
          (exists_bicone_simple k X.obj) (exists_bicone_simple k Y.obj) f.hom hf'
        exact hne (Subtype.ext (key (retractImage_of_retract Φ _ rT hX)
          (retractImage_of_retract Φ _ rT' hY))))
      (exists_decomposition := by
        intro X
        obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := exists_bicone_simple k X.obj
        have hPS : ∀ i, P (S i) := fun i =>
          P.prop_of_retract ⟨c.ι i ≫ e.inv, e.hom ≫ c.π i, by simp⟩ X.property
        have hpt : P c.pt := P.prop_of_retract ⟨e.inv, e.hom, e.inv_hom_id⟩ X.property
        have hd : ∀ i, ∃ h : H, retractImage Φ
            ((γ.coarsen π).component (h : G ⧸ γ.unitDegrees Φ h1 h2)) (S i) := fun i =>
          haveI := hS i
          hdeg (hPS i)
        choose g hg using hd
        let b' : Bicone fun i => (⟨S i, hPS i⟩ : P.FullSubcategory) :=
          { pt := ⟨c.pt, hpt⟩
            π := fun i => ObjectProperty.homMk (c.π i)
            ι := fun i => ObjectProperty.homMk (c.ι i)
            ι_π := fun i j => by
              ext
              by_cases hij : i = j
              · subst hij
                simp
              · simp [hij, bicone_ι_π_ne c hij] }
        refine ⟨n, g, fun i => ⟨S i, hPS i⟩, b', hg, ⟨isBilimitOfTotal b' ?_⟩, ⟨P.isoMk e⟩⟩
        ext
        have hsum : (∑ i, b'.π i ≫ b'.ι i).hom = ∑ i, (b'.π i ≫ b'.ι i).hom :=
          map_sum (InducedCategory.homAddEquiv (F := ObjectProperty.FullSubcategory.obj)) _ _
        rw [hsum]
        exact IsBilimit.total hc)
      (biproduct_mem := fun h _ _ b hb hY =>
        retractImage_bicone Φ _ (fun c hc hX => (γ.coarsen π).biproduct_mem _ c hc hX)
          (P.ι.mapBicone b) (isBilimitOfPreserves P.ι hb) hY)
  refine ⟨H, inferInstance, inferInstance, γ', ?_, ?_⟩
  · -- faithful
    intro h
    obtain ⟨a, ha, hah⟩ := h.property
    obtain ⟨W, hW, hW0⟩ := ha
    refine ⟨⟨Φ.obj W, (hP _).2 ⟨W, trivial, ⟨Retract.refl _⟩⟩⟩, ?_, ?_⟩
    · refine ⟨W, ?_, ⟨Retract.refl _⟩⟩
      have := γ.coarsen_component_of_mem π hW
      rwa [hah] at this
    · rw [isZero_fullSubcategory_iff]
      exact hW0
  · -- the component of degree `1`
    intro Y
    constructor
    · rintro ⟨X, hX, ⟨r⟩⟩
      obtain ⟨n, S, c, hS, ⟨hc⟩, ⟨e⟩⟩ := exists_bicone_simple k Y.obj
      refine retractImage_of_retract Φ _ (Retract.ofIso e)
        (retractImage_bicone Φ _ (fun c hc hX => γ.biproduct_mem 1 c hc hX) c hc fun i => ?_)
      have := hS i
      have ri : Retract (S i) (Φ.obj X) :=
        (⟨c.ι i ≫ e.inv, e.hom ≫ c.π i, by simp⟩ : Retract (S i) Y.obj).trans r
      obtain ⟨a, W, hW, ⟨sW⟩, ⟨rW⟩⟩ := γ.exists_homogeneous_retract k Φ ri
      have hW0 : ¬ IsZero W := fun h0 =>
        Simple.not_isZero (S i) (isZero_of_retract rW (Φ.map_isZero h0))
      have ha : π a = 1 := γ.map_eq_one_of_mem_of_coarsen π hW
        ((γ.coarsen π).of_retract sW.i sW.r sW.retract hX) hW0
      have haN : a ∈ γ.unitDegrees Φ h1 h2 := (QuotientGroup.eq_one_iff a).1 ha
      obtain ⟨V, hV, ⟨u⟩⟩ := inv_mem haN
      obtain ⟨s⟩ := h2 W V
      refine ⟨W ⊗ V, ?_, ⟨(((Retract.ofIso (ρ_ (S i)).symm).trans
        (retractTensor rW u))).trans s⟩⟩
      have := γ.tensor_mem hW hV
      rwa [mul_inv_cancel] at this
    · rintro ⟨X, hX, r⟩
      refine ⟨X, ?_, r⟩
      have := γ.coarsen_component_of_mem π hX
      rwa [map_one] at this

end Step

section Vec

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

variable {k} in
/-- In a category tensor equivalent to the vector spaces the identity of every object is a
finite sum of morphisms through the unit object. -/
theorem exists_sum_comp_eq_id_of_isTensorEquivalent_vec
    (h : IsTensorEquivalent k C (FGModuleCat.{w} k)) (X : C) :
    ∃ (n : ℕ) (p : Fin n → (X ⟶ 𝟙_ C)) (i : Fin n → (𝟙_ C ⟶ X)), ∑ j, p j ≫ i j = 𝟙 X := by
  obtain ⟨F, hM, hF, hE⟩ := h
  have := hF.additive
  obtain ⟨n, π, ι, hπι⟩ : ∃ (n : ℕ) (π : Fin n → (F.obj X ⟶ 𝟙_ (FGModuleCat.{w} k)))
      (ι : Fin n → (𝟙_ (FGModuleCat.{w} k) ⟶ F.obj X)), ∑ i, π i ≫ ι i = 𝟙 (F.obj X) :=
    ⟨_, (fgModuleCatBasisBicone (F.obj X)).π, (fgModuleCatBasisBicone (F.obj X)).ι,
      fgModuleCatBasisBicone_total (F.obj X)⟩
  refine ⟨n, fun i => F.preimage (π i ≫ (Functor.Monoidal.εIso F).hom),
    fun i => F.preimage ((Functor.Monoidal.εIso F).inv ≫ ι i), ?_⟩
  apply F.map_injective
  rw [F.map_sum, F.map_id, ← hπι]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [F.map_comp, F.map_preimage, F.map_preimage, Category.assoc, Iso.hom_inv_id_assoc]

/-- A fusion category in which the identity of every object is a finite sum of morphisms
through the unit object is tensor equivalent to the category of finite-dimensional vector
spaces. -/
theorem isTensorEquivalent_fgModuleCat_of_forall_sum [IsFusion k C]
    (h : ∀ X : C, ∃ (n : ℕ) (i : Fin n → (𝟙_ C ⟶ X)) (p : Fin n → (X ⟶ 𝟙_ C)),
      ∑ j, p j ≫ i j = 𝟙 X) : IsTensorEquivalent k C (FGModuleCat.{w} k) := by
  have : LocallySmall.{w} C := ⟨fun X Y =>
    haveI := IsLocallyFinite.finite_hom (k := k) X Y
    Module.Finite.small.{w} k (X ⟶ Y)⟩
  obtain ⟨D, _, _, _, _, hCD⟩ := exists_isTensorEquivalent_of_locallySmall.{w, w} k C
  have : IsFusion k D := hCD.isFusion
  have : MonoidalPreadditive D := IsMultitensor.monoidalPreadditiveB k
  have : MonoidalLinear k D := IsMultitensor.monoidalLinear
  have : HasFiniteBiproducts D := IsLocallyFinite.hasFiniteBiproducts k D
  have hunit : Function.Bijective fun a : k => a • 𝟙 (𝟙_ D) := by
    have e : (fun a : k => a • 𝟙 (𝟙_ D)) = algebraMap k (End (𝟙_ D)) := by
      funext a
      rw [Algebra.algebraMap_eq_smul_one]
      rfl
    rw [e]
    exact IsFusion.unit_end
  refine hCD.trans (isTensorEquivalent_fgModuleCat_of_unit hunit fun Y => ?_)
  obtain ⟨F, _, hF, _⟩ := hCD
  have := hF.additive
  obtain ⟨n, i, p, hip⟩ := h (F.objPreimage Y)
  refine ⟨n, fun j => (Functor.Monoidal.εIso F).hom ≫ F.map (i j) ≫ (F.objObjPreimageIso Y).hom,
    fun j => (F.objObjPreimageIso Y).inv ≫ F.map (p j) ≫ (Functor.Monoidal.εIso F).inv, ?_⟩
  calc ∑ j, ((F.objObjPreimageIso Y).inv ≫ F.map (p j) ≫ (Functor.Monoidal.εIso F).inv) ≫
        (Functor.Monoidal.εIso F).hom ≫ F.map (i j) ≫ (F.objObjPreimageIso Y).hom
      = ∑ j, (F.objObjPreimageIso Y).inv ≫ F.map (p j ≫ i j) ≫ (F.objObjPreimageIso Y).hom := by
        simp
    _ = (F.objObjPreimageIso Y).inv ≫ F.map (∑ j, p j ≫ i j) ≫
          (F.objObjPreimageIso Y).hom := by
        rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum]
    _ = 𝟙 Y := by
        rw [hip]
        simp

end Vec

section Main

variable (k : Type w) [Field k] [IsAlgClosed k]
  {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [IsFusion k E]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- **The image of a cyclically nilpotent fusion category.** Let `C` be a cyclically nilpotent
fusion category, `E` a fusion category and `Φ : C ⥤ E` an additive functor that sends the unit
object to the unit object and such that `Φ X ⊗ Φ Y` is a retract of `Φ (X ⊗ Y)` for all `X`
and `Y`. Then the retracts of the values of `Φ` form a fusion subcategory of `E` that is
cyclically nilpotent. -/
theorem IsCyclicallyNilpotent.fullSubcategory_retractImage (h : IsCyclicallyNilpotent k C) :
    IsFusion k C → ∀ (Φ : C ⥤ E) [Φ.Additive], Nonempty (Φ.obj (𝟙_ C) ≅ 𝟙_ E) →
      (∀ X Y : C, Nonempty (Retract (Φ.obj X ⊗ Φ.obj Y) (Φ.obj (X ⊗ Y)))) →
      ∀ (P : ObjectProperty E) [IsThickMonoidal P], (∀ Y, P Y ↔ retractImage Φ ⊤ Y) →
        IsCyclicallyNilpotent k P.FullSubcategory := by
  induction h with
  | vec C hvec =>
    intro hC Φ _ h1 h2 P _ hP
    have : IsFusion k P.FullSubcategory := IsThickMonoidal.isFusion_fullSubcategory k P
    refine IsCyclicallyNilpotent.vec _ (isTensorEquivalent_fgModuleCat_of_forall_sum k fun Y => ?_)
    obtain ⟨X, -, ⟨r⟩⟩ := (hP Y.obj).1 Y.property
    obtain ⟨n, p, i, hsum⟩ := exists_sum_comp_eq_id_of_isTensorEquivalent_vec hvec X
    obtain ⟨e1⟩ := h1
    refine ⟨n, fun j => ObjectProperty.homMk (e1.inv ≫ Φ.map (i j) ≫ r.r),
      fun j => ObjectProperty.homMk (r.i ≫ Φ.map (p j) ≫ e1.hom), ?_⟩
    ext
    have hs : (∑ j, (ObjectProperty.homMk (r.i ≫ Φ.map (p j) ≫ e1.hom) : Y ⟶ 𝟙_ P.FullSubcategory) ≫
        (ObjectProperty.homMk (e1.inv ≫ Φ.map (i j) ≫ r.r) : 𝟙_ P.FullSubcategory ⟶ Y)).hom =
        ∑ j, ((ObjectProperty.homMk (r.i ≫ Φ.map (p j) ≫ e1.hom) : Y ⟶ 𝟙_ P.FullSubcategory) ≫
          (ObjectProperty.homMk (e1.inv ≫ Φ.map (i j) ≫ r.r) : 𝟙_ P.FullSubcategory ⟶ Y)).hom :=
      map_sum (InducedCategory.homAddEquiv (F := ObjectProperty.FullSubcategory.obj)) _ _
    rw [hs]
    calc ∑ j, (r.i ≫ Φ.map (p j) ≫ e1.hom) ≫ e1.inv ≫ Φ.map (i j) ≫ r.r
        = r.i ≫ Φ.map (∑ j, p j ≫ i j) ≫ r.r := by
          simp only [Φ.map_sum, Φ.map_comp, Preadditive.comp_sum, Preadditive.sum_comp,
            Category.assoc, Iso.hom_inv_id_assoc]
      _ = 𝟙 _ := by rw [hsum, Φ.map_id, Category.id_comp, r.retract]
  | extension C D G γ hγ hD _ ih =>
    intro hC Φ _ h1 h2 P _ hP
    have hfin : Finite G := γ.finite_of_isFusion k hγ
    have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
    have : HasFiniteBiproducts C := IsLocallyFinite.hasFiniteBiproducts k C
    have : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
    have h1r : Nonempty (Retract (𝟙_ E) (Φ.obj (𝟙_ C))) := h1.map fun e => Retract.ofIso e.symm
    obtain ⟨Z, _, _, γ', hγ', hone⟩ := γ.exists_grading_retractImage k Φ h1r h2 P hP
    have hD' : IsFusion k D := γ.isFusion_of_isTensorEquivalent_component_one k hD
    obtain ⟨F, hM, hF, hE⟩ := hD
    have := hF.additive
    have : HasFiniteBiproducts D := IsLocallyFinite.hasFiniteBiproducts k D
    have : HasBinaryBiproducts D := hasBinaryBiproducts_of_finite_biproducts D
    let Φ' : D ⥤ E := F ⋙ (γ.component 1).ι ⋙ Φ
    have h1' : Nonempty (Φ'.obj (𝟙_ D) ≅ 𝟙_ E) := by
      obtain ⟨e1⟩ := h1
      exact ⟨Φ.mapIso ((γ.component 1).ι.mapIso (Functor.Monoidal.εIso F).symm) ≪≫ e1⟩
    have h2' : ∀ X Y : D, Nonempty (Retract (Φ'.obj X ⊗ Φ'.obj Y) (Φ'.obj (X ⊗ Y))) := by
      intro X Y
      obtain ⟨s⟩ := h2 (F.obj X).obj (F.obj Y).obj
      exact ⟨s.trans (Retract.ofIso
        (Φ.mapIso ((γ.component 1).ι.mapIso (Functor.Monoidal.μIso F X Y))))⟩
    have hP' : IsThickMonoidal (retractImage Φ' ⊤) :=
      isThickMonoidal_retractImage Φ' (h1'.map fun e => Retract.ofIso e.symm) h2'
    have ihD := ih hD' Φ' h1' h2' (retractImage Φ' ⊤) (fun Y => Iff.rfl)
    have hPP' : ∀ Y : E, retractImage Φ' ⊤ Y ↔ retractImage Φ (γ.component 1) Y := by
      intro Y
      constructor
      · rintro ⟨X, -, r⟩
        exact ⟨(F.obj X).obj, (F.obj X).property, r⟩
      · rintro ⟨X, hX, ⟨r⟩⟩
        let X₁ : (γ.component 1).FullSubcategory := ⟨X, hX⟩
        exact ⟨F.objPreimage X₁, trivial, ⟨r.trans (Retract.ofIso
          (Φ.mapIso ((γ.component 1).ι.mapIso (F.objObjPreimageIso X₁).symm)))⟩⟩
    have hle : ∀ d : (retractImage Φ' ⊤).FullSubcategory, P ((retractImage Φ' ⊤).ι.obj d) :=
      fun d => (hP _).2 (retractImage_mono Φ le_top _ ((hPP' _).1 d.property))
    let J : (retractImage Φ' ⊤).FullSubcategory ⥤ P.FullSubcategory :=
      P.lift (retractImage Φ' ⊤).ι hle
    let _ : J.Monoidal := SubcategoryLift.monoidal _ _ hle
    have : J.Additive := SubcategoryLift.additive _ _ hle
    have : J.Linear k := SubcategoryLift.linear (k := k) _ _ hle
    have : J.Full := inferInstanceAs (P.lift _ hle).Full
    have : J.Faithful := inferInstanceAs (P.lift _ hle).Faithful
    have he : IsTensorEquivalent k (retractImage Φ' ⊤).FullSubcategory
        (γ'.component 1).FullSubcategory :=
      SubcategoryLift.isTensorEquivalent (γ'.component 1) J
        (fun d => (hone _).2 ((hPP' _).1 d.property))
        (fun Y hY => ⟨⟨Y.obj, (hPP' _).2 ((hone Y).1 hY)⟩, ⟨Iso.refl _⟩⟩)
    exact IsCyclicallyNilpotent.of_grading γ' hγ' he ihD

end Main

end TensorCat

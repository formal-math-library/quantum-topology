import Canon.Lemmas.TensorCat.Measurement.Block
import Canon.Lemmas.TensorCat.Measurement.Protocol
import Canon.Lemmas.TensorCat.Unitary
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Strands on a line, their crossings and their pairwise charge measurements

A list of objects stands for strands on a line, with the right-nested tensor product ending in
the unit. Crossings of neighbouring strands generate the frames between layouts, and the charge
measurements of neighbouring strands, seen in all frames, are the pairwise measurements.

* `TensorCat.Measurement.strands l`: the tensor product of the strands `l`.
* `TensorCat.Measurement.Frame l m f`: `f` is a composite of crossings from `l` to `m`.
* `TensorCat.Measurement.Pairwise P l q`: `q` is the measurement of the charge of two strands
  along some curve, for the projectors `P` of neighbouring pairs.
* `TensorCat.Measurement.Carried P l E F`: some protocol of pairwise measurements of the layout
  `l` carries `E` to a multiple of `F`.
-/

universe v u

namespace TensorCat.Measurement

open CategoryTheory MonoidalCategory DaggerCategory IsUnitaryFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of a list of strands, nested to the right and ending in the unit. -/
@[reducible] def strands : List C → C
  | [] => 𝟙_ C
  | a :: l => a ⊗ strands l

section Braided

variable [BraidedCategory C]

/-- The composites of crossings of neighbouring strands between two layouts. -/
inductive Frame : ∀ l m : List C, (strands l ⟶ strands m) → Prop
  | id (l : List C) : Frame l l (𝟙 (strands l))
  | cross (a b : C) (l : List C) :
      Frame (a :: b :: l) (b :: a :: l) (atFirst (β_ a b).hom (strands l))
  | crossInv (a b : C) (l : List C) :
      Frame (a :: b :: l) (b :: a :: l) (atFirst (β_ b a).inv (strands l))
  | cons (a : C) {l m : List C} {f : strands l ⟶ strands m} :
      Frame l m f → Frame (a :: l) (a :: m) (a ◁ f)
  | comp {l m n : List C} {f : strands l ⟶ strands m} {g : strands m ⟶ strands n} :
      Frame l m f → Frame m n g → Frame l n (f ≫ g)

end Braided

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C]

section Charges

variable [BraidedCategory C] {Z : Type*}

/-- The measurements of the charge of two strands along a curve: a neighbouring pair at the
front, such a measurement behind a further strand, or one of them seen in another frame. -/
inductive Pairwise (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) :
    ∀ l : List C, (Z → (strands l ⟶ strands l)) → Prop
  | head (a b : C) (l : List C) :
      Pairwise P (a :: b :: l) fun z => atFirst (P a b z) (strands l)
  | cons (a : C) {l : List C} {q : Z → (strands l ⟶ strands l)} :
      Pairwise P l q → Pairwise P (a :: l) fun z => a ◁ q z
  | frame {l m : List C} {q : Z → (strands l ⟶ strands l)} {f : strands l ⟶ strands m} :
      Frame l m f → Pairwise P l q → Pairwise P m fun z => dagger f ≫ q z ≫ f

/-- Some adaptive protocol of pairwise measurements of the layout `l` carries `E` to a multiple
of `F`. -/
def Carried [Fintype Z] (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) (l : List C) {X : C}
    (E F : X ⟶ strands l) : Prop :=
  ∃ next : List Z → Option {q : Z → (strands l ⟶ strands l) // Pairwise P l q},
    Carries (fun q => q.1) next E F

/-- The families of projectors of neighbouring pairs: a measurement for each pair. -/
def IsPairFamily [Fintype Z] (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) : Prop :=
  ∀ a b : C, IsMeasurement (fun _ : Unit => P a b)

end Charges

section Unitary

variable [IsFusion ℂ C]

section Fusion

variable [IsUnitaryFusion C]

/-- The adjoint of an action at the front is the action of the adjoint. -/
theorem dagger_atFirst {x y x' y' : C} (p : x ⊗ y ⟶ x' ⊗ y') (R : C) :
    dagger (atFirst p R) = atFirst (dagger p) R := by
  simp [atFirst, dagger_comp, dagger_whiskerRight, dagger_associator, dagger_associator_inv,
    Category.assoc]

/-- A pair created by an isometry in front is an isometry. -/
theorem pairFirst_comp_dagger {a b : C} {u : 𝟙_ C ⟶ a ⊗ b}
    (hu : u ≫ dagger u = 𝟙 (𝟙_ C)) (X : C) :
    pairFirst u X ≫ dagger (pairFirst u X) = 𝟙 X := by
  simp only [pairFirst, dagger_comp, dagger_whiskerRight, dagger_associator,
    dagger_leftUnitor_inv, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hu]
  simp

/-- An isometry stays one behind a strand. -/
theorem whiskerLeft_comp_dagger {a X Y : C} {f : X ⟶ Y} (hf : f ≫ dagger f = 𝟙 X) :
    a ◁ f ≫ dagger (a ◁ f) = 𝟙 (a ⊗ X) := by
  rw [dagger_whiskerLeft, ← whiskerLeft_comp, hf, MonoidalCategory.whiskerLeft_id]

/-- An action of a unitary at the front is an isometry. -/
theorem atFirst_comp_dagger {x y x' y' : C} {p : x ⊗ y ⟶ x' ⊗ y'}
    (hp : p ≫ dagger p = 𝟙 (x ⊗ y)) (R : C) :
    atFirst p R ≫ dagger (atFirst p R) = 𝟙 (x ⊗ (y ⊗ R)) := by
  rw [dagger_atFirst, atFirst_comp, hp, atFirst_id]

end Fusion

variable [BraidedCategory C] [IsUnitaryBraidedFusion C]

/-- A frame is unitary. -/
theorem Frame.unitary {l m : List C} {f : strands l ⟶ strands m} (hf : Frame l m f) :
    f ≫ dagger f = 𝟙 _ ∧ dagger f ≫ f = 𝟙 _ := by
  induction hf with
  | id l => simp [dagger_id]
  | cross a b l =>
    rw [dagger_atFirst, IsUnitaryBraidedFusion.dagger_braiding]
    simp [strands, atFirst_comp]
  | crossInv a b l =>
    rw [dagger_atFirst, dagger_inv_of_dagger_hom _ (IsUnitaryBraidedFusion.dagger_braiding b a)]
    simp [strands, atFirst_comp]
  | cons a _ ih =>
    simp only [strands, dagger_whiskerLeft, ← MonoidalCategory.whiskerLeft_comp, ih.1, ih.2,
      MonoidalCategory.whiskerLeft_id, and_self]
  | comp _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩ <;> rw [dagger_comp, Category.assoc]
    · rw [reassoc_of% ih₂.1, ih₁.1]
    · rw [reassoc_of% ih₁.2, ih₂.2]

/-- The adjoint of a frame is a frame. -/
theorem Frame.dagger {l m : List C} {f : strands l ⟶ strands m} (hf : Frame l m f) :
    Frame m l (dagger f) := by
  induction hf with
  | id l => rw [dagger_id]; exact Frame.id l
  | cross a b l =>
    rw [dagger_atFirst, IsUnitaryBraidedFusion.dagger_braiding]
    exact Frame.crossInv b a l
  | crossInv a b l =>
    rw [dagger_atFirst, dagger_inv_of_dagger_hom _ (IsUnitaryBraidedFusion.dagger_braiding b a)]
    exact Frame.cross b a l
  | cons a _ ih => rw [dagger_whiskerLeft]; exact Frame.cons a ih
  | comp _ _ ih₁ ih₂ => rw [dagger_comp]; exact Frame.comp ih₂ ih₁

variable {Z : Type*} [Fintype Z] {P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)}

/-- Each pairwise measurement is a complete family of orthogonal projections. -/
theorem Pairwise.isMeasurement (hP : IsPairFamily P) {l : List C}
    {q : Z → (strands l ⟶ strands l)} (hq : Pairwise P l q) :
    IsMeasurement (fun _ : Unit => q) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  induction hq with
  | head a b l =>
    refine ⟨fun g z => ?_, fun g z => ?_, fun g => ?_⟩
    · exact (dagger_atFirst _ _).trans (congrArg (atFirst · _) ((hP a b).dagger_eq g z))
    · exact (atFirst_comp _ _ _).trans (congrArg (atFirst · _) ((hP a b).comp_self g z))
    · show ∑ z, atFirst (P a b z) (strands l) = 𝟙 _
      rw [show ∑ z, atFirst (P a b z) (strands l) = atFirst (∑ z, P a b z) (strands l) by
        simp [atFirst, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum],
        (hP a b).sum_eq g, atFirst_id]
  | @cons a l q _ ih =>
    refine ⟨fun g z => ?_, fun g z => ?_, fun g => ?_⟩
    · show DaggerCategory.dagger (a ◁ q z) = a ◁ q z
      rw [dagger_whiskerLeft, ih.dagger_eq g z]
    · show a ◁ q z ≫ a ◁ q z = a ◁ q z
      rw [← MonoidalCategory.whiskerLeft_comp, ih.comp_self g z]
    · show ∑ z, a ◁ q z = 𝟙 _
      rw [← whiskerLeft_sum, ih.sum_eq g, MonoidalCategory.whiskerLeft_id]
  | @frame l m q f hf _ ih =>
    refine ⟨fun g z => ?_, fun g z => ?_, fun g => ?_⟩
    · simp only [dagger_comp, dagger_dagger, ih.dagger_eq g z, Category.assoc]
    · simp only [Category.assoc, reassoc_of% hf.unitary.1, reassoc_of% ih.comp_self g z]
    · rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ih.sum_eq g, Category.id_comp,
        hf.unitary.2]

/-- The pairwise measurements of a layout, taken together. -/
theorem isMeasurement_pairwise (hP : IsPairFamily P) (l : List C) :
    IsMeasurement fun q : {q : Z → (strands l ⟶ strands l) // Pairwise P l q} => q.1 :=
  ⟨fun g z => (g.2.isMeasurement hP).dagger_eq () z,
    fun g z => (g.2.isMeasurement hP).comp_self () z,
    fun g => (g.2.isMeasurement hP).sum_eq ()⟩

omit [IsFusion ℂ C] [IsUnitaryBraidedFusion C] in
/-- Doing nothing carries a morphism to itself. -/
theorem Carried.refl (P : ∀ a b : C, Z → (a ⊗ b ⟶ a ⊗ b)) (l : List C) {X : C}
    (E : X ⟶ strands l) : Carried P l E E :=
  ⟨_, carries_halt _ 1 (one_smul ℂ E).symm⟩

/-- Protocols run in a row. -/
theorem Carried.trans (hP : IsPairFamily P) {l : List C} {X : C} {E F G : X ⟶ strands l}
    (h₁ : Carried P l E F) (h₂ : Carried P l F G) (hE : E ≫ DaggerCategory.dagger E = 𝟙 X)
    (hF : F ≫ DaggerCategory.dagger F = 𝟙 X) (hX : 𝟙 X ≠ 0) : Carried P l E G :=
  let ⟨_, h₁⟩ := h₁
  let ⟨_, h₂⟩ := h₂
  ⟨_, h₁.trans (isMeasurement_pairwise hP l) h₂ hE hF hX⟩

omit [IsFusion ℂ C] [IsUnitaryBraidedFusion C] in
/-- A protocol also carries what an isometry puts in front. -/
theorem Carried.precomp {l : List C} {X W : C} {E F : X ⟶ strands l} (h : Carried P l E F)
    (L : W ⟶ X) (hL : L ≫ DaggerCategory.dagger L = 𝟙 W) : Carried P l (L ≫ E) (L ≫ F) :=
  let ⟨_, h⟩ := h
  ⟨_, h.precomp L hL⟩

omit [IsFusion ℂ C] [IsUnitaryBraidedFusion C] in
/-- Multiples of the source and nonzero multiples of the target are carried alike. -/
theorem Carried.smul {l : List C} {X : C} {E F : X ⟶ strands l} (h : Carried P l E F) (c : ℂ)
    {d : ℂ} (hd : d ≠ 0) : Carried P l (c • E) (d • F) :=
  let ⟨_, h⟩ := h
  ⟨_, (h.smul_source c).smul_target (c := d⁻¹) (by rw [smul_smul, inv_mul_cancel₀ hd, one_smul])⟩

/-- A protocol seen in another frame. -/
theorem Carried.frame {l m : List C} {X : C} {E F : X ⟶ strands l} (h : Carried P l E F)
    {f : strands l ⟶ strands m} (hf : Frame l m f) : Carried P m (E ≫ f) (F ≫ f) :=
  let ⟨_, h⟩ := h
  ⟨_, h.map (fun q => ⟨fun z => DaggerCategory.dagger f ≫ q.1 z ≫ f, Pairwise.frame hf q.2⟩) f
    hf.unitary.1 fun q z => by rw [reassoc_of% hf.unitary.1]⟩

/-- A protocol stays one behind a further strand. -/
theorem Carried.cons {l : List C} {X : C} {E F : X ⟶ strands l} (h : Carried P l E F) (a : C) :
    Carried P (a :: l) (a ◁ E) (a ◁ F) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨next, h⟩ := h
  have h' := (h.functor (tensorLeft a) fun f => (dagger_whiskerLeft a f).symm).map
    (meas' := fun q : {q : Z → (strands (a :: l) ⟶ strands (a :: l)) // Pairwise P (a :: l) q} =>
      q.1)
    (fun q => ⟨fun z => a ◁ q.1 z, Pairwise.cons a q.2⟩) (𝟙 (strands (a :: l)))
    (((congrArg _ (dagger_id _)).trans (Category.comp_id _)).trans rfl) fun q z => by
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  exact ⟨_, by simpa [strands] using h'⟩

end Unitary

end TensorCat.Measurement

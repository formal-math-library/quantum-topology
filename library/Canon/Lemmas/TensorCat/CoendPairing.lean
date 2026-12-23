import Canon.TensorCat.CoendPairing
import Canon.Lemmas.TensorCat.DualCoendTensor
import Canon.Lemmas.TensorCat.PointedCoendPairing
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# The pairing of the coend: existence, uniqueness, and the pointed model

* `TensorCat.whiskerRight_comp_coendPairingTangle`,
  `TensorCat.whiskerLeft_comp_coendPairingTangle`: the morphism
  `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` is dinatural in `X` and in `Y`.
* `TensorCat.IsPairingOfCoend.eq_of_tensorHom_jointly_epi`: the pairing of the coend is unique
  when the morphisms `i_X ⊗ i_Y` are jointly epimorphic.
* `TensorCat.IsDualCoend.existsUnique_isPairingOfCoend`: a coend in a rigid category has a
  pairing, and only one.
* `TensorCat.IsPairingAnnihilator.exists_iso`, `TensorCat.IsPairingCokernel.exists_iso`:
  two annihilators of a pairing are the same subobject, and two quotients by the annihilator
  are isomorphic under `F`.
* `TensorCat.IsPairingOfCoend.isPairingCokernel_coimage_π`,
  `TensorCat.IsDualCoend.exists_isPairingCokernel`: in an abelian category in which `F`
  has a right dual, the projection to the coimage of the transpose `F ⟶ 𝟙 ⊗ F∨` of the pairing
  is the projection to the quotient by the annihilator; a coend in a rigid abelian category
  has a pairing and a quotient by its annihilator.
* `TensorCat.isPairingOfCoend_id_iff`: for a cowedge of the category itself, a morphism is
  the pairing exactly when the cowedge is universal and its legs are paired by the tangle.
* `TensorCat.Pointed.scalar_coendPairingTangle`: in the pointed category of a bicharacter `b`
  the morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` is the scalar
  `b(-x, y) b(y, -x)`.
* `TensorCat.Pointed.isPairingOfCoend_fiber_iff`, `TensorCat.Pointed.isPairingCokernel_fiber_iff`:
  the pairing of the coend of the pointed category, in `R`-modules, is
  `δ_x ⊗ δ_y ↦ b(-x, y) b(y, -x)`, and no other morphism; a morphism out of the coend is the
  projection to the quotient exactly when it is surjective with the kernel of this form.
* `TensorCat.isPairingCokernel_ofHom_lift_iff`: in `R`-modules the annihilator of the
  pairing of a bilinear form is the kernel of the form, and a morphism out of `F` is the
  projection to the quotient exactly when it is surjective with this kernel.
-/

universe v₁ v₂ u₁ u₂ u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

section Tangle

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding is natural in its first variable. -/
theorem whiskerRight_comp_doubleBraiding {V V' : C} (g : V ⟶ V') (Y : C) :
    g ▷ Y ≫ (β_ V' Y).hom ≫ (β_ Y V').hom = ((β_ V Y).hom ≫ (β_ Y V).hom) ≫ g ▷ Y := by
  rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right,
    Category.assoc]

/-- The double braiding is natural in its second variable. -/
theorem whiskerLeft_comp_doubleBraiding (V : C) {Y Y' : C} (f : Y ⟶ Y') :
    V ◁ f ≫ (β_ V Y').hom ≫ (β_ Y' V).hom = ((β_ V Y).hom ≫ (β_ Y V).hom) ≫ V ◁ f := by
  rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left,
    Category.assoc]

/-- The double braiding of `V` with `Y`, next to an object `Z`: the endomorphism
`(c_{Y,V} ∘ c_{V,Y}) ⊗ Z` of `V ⊗ (Y ⊗ Z)`. -/
def doubleBraidingLink (V Y Z : C) : V ⊗ (Y ⊗ Z) ⟶ V ⊗ (Y ⊗ Z) :=
  (α_ V Y Z).inv ≫ ((β_ V Y).hom ≫ (β_ Y V).hom) ▷ Z ≫ (α_ V Y Z).hom

/-- The double braiding next to an object is natural in the first variable. -/
theorem whiskerRight_comp_doubleBraidingLink {V V' : C} (g : V ⟶ V') (Y Z : C) :
    g ▷ (Y ⊗ Z) ≫ doubleBraidingLink V' Y Z = doubleBraidingLink V Y Z ≫ g ▷ (Y ⊗ Z) := by
  unfold doubleBraidingLink
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    whiskerRight_comp_doubleBraiding, comp_whiskerRight_assoc, associator_naturality_left]
  simp only [Category.assoc]

/-- The double braiding next to an object is natural in the second variable. -/
theorem whiskerLeft_whiskerRight_comp_doubleBraidingLink (V : C) {Y Y' : C} (f : Y ⟶ Y')
    (Z : C) :
    V ◁ (f ▷ Z) ≫ doubleBraidingLink V Y' Z = doubleBraidingLink V Y Z ≫ V ◁ (f ▷ Z) := by
  unfold doubleBraidingLink
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    whiskerLeft_comp_doubleBraiding, comp_whiskerRight_assoc, associator_naturality_middle]
  simp only [Category.assoc]

/-- The double braiding next to an object is natural in that object. -/
theorem whiskerLeft_whiskerLeft_comp_doubleBraidingLink (V Y : C) {Z Z' : C} (h : Z ⟶ Z') :
    V ◁ (Y ◁ h) ≫ doubleBraidingLink V Y Z' = doubleBraidingLink V Y Z ≫ V ◁ (Y ◁ h) := by
  unfold doubleBraidingLink
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  simp only [Category.assoc]

variable [LeftRigidCategory C]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` written with the double
braiding of `X∨` with `Y` next to `Y∨`. -/
theorem coendPairingTangle_eq (X Y : C) :
    coendPairingTangle X Y =
      (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).hom ≫ X ◁ doubleBraidingLink (ᘁX : C) Y (ᘁY : C) ≫
        (α_ X (ᘁX : C) (Y ⊗ (ᘁY : C))).inv ≫ (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁY : C) Y) ≫
          (λ_ (𝟙_ C)).hom := by
  simp [coendPairingTangle, doubleBraidingLink]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` is dinatural in `X`. -/
theorem whiskerRight_comp_coendPairingTangle {A B : C} (f : A ⟶ B) (Y : C) :
    (f ▷ (ᘁB : C)) ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle B Y =
      (A ◁ (ᘁf)) ▷ (Y ⊗ (ᘁY : C)) ≫ coendPairingTangle A Y := by
  have key : (f ▷ (ᘁB : C)) ▷ (Y ⊗ (ᘁY : C)) ≫ (ε_ (ᘁB : C) B ⊗ₘ ε_ (ᘁY : C) Y) =
      (A ◁ (ᘁf)) ▷ (Y ⊗ (ᘁY : C)) ≫ (ε_ (ᘁA : C) A ⊗ₘ ε_ (ᘁY : C) Y) := by
    rw [whiskerRight_comp_tensorHom, whiskerRight_comp_tensorHom,
      leftAdjointMate_comp_evaluation]
  rw [coendPairingTangle_eq, coendPairingTangle_eq, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc, reassoc_of% key,
    ← associator_inv_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerRight_comp_doubleBraidingLink, whiskerLeft_comp_assoc,
    ← associator_naturality_middle_assoc]

/-- The morphism `(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` is dinatural in `Y`. -/
theorem whiskerLeft_comp_coendPairingTangle (X : C) {A B : C} (f : A ⟶ B) :
    (X ⊗ (ᘁX : C)) ◁ (f ▷ (ᘁB : C)) ≫ coendPairingTangle X B =
      (X ⊗ (ᘁX : C)) ◁ (A ◁ (ᘁf)) ≫ coendPairingTangle X A := by
  have key : (X ⊗ (ᘁX : C)) ◁ (f ▷ (ᘁB : C)) ≫ (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁB : C) B) =
      (X ⊗ (ᘁX : C)) ◁ (A ◁ (ᘁf)) ≫ (ε_ (ᘁX : C) X ⊗ₘ ε_ (ᘁA : C) A) := by
    rw [whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom,
      leftAdjointMate_comp_evaluation]
  rw [coendPairingTangle_eq, coendPairingTangle_eq, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, whiskerLeft_whiskerRight_comp_doubleBraidingLink,
    whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, reassoc_of% key,
    ← associator_inv_naturality_right_assoc, ← whiskerLeft_comp_assoc,
    ← whiskerLeft_whiskerLeft_comp_doubleBraidingLink, whiskerLeft_comp_assoc,
    ← associator_naturality_right_assoc]

end Tangle

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- The pairing of the coend is unique when the morphisms `i_X ⊗ i_Y` are jointly
epimorphic. -/
theorem IsPairingOfCoend.eq_of_tensorHom_jointly_epi {ω ω' : F ⊗ F ⟶ 𝟙_ D}
    (h : IsPairingOfCoend ι F i ω) (h' : IsPairingOfCoend ι F i ω')
    (hepi : ∀ a a' : F ⊗ F ⟶ 𝟙_ D,
      (∀ X Y : C, (i X ⊗ₘ i Y) ≫ a = (i X ⊗ₘ i Y) ≫ a') → a = a') : ω = ω' :=
  hepi ω ω' fun X Y => (h.2 X Y).trans (h'.2 X Y).symm

/-- A coend in a rigid category has a pairing, and only one: if the coend `F` has a left dual
and the objects of `Ĉ` have right duals, the object `F ⊗ F` is the coend of
`(X ⊗ X∨) ⊗ (Y ⊗ Y∨)` in the two variables, and the morphisms
`(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` are dinatural in `X` and in `Y`. -/
theorem IsDualCoend.existsUnique_isPairingOfCoend [RightRigidCategory D] [HasLeftDual F]
    (h : IsDualCoend ι F i) : ∃! ω : F ⊗ F ⟶ 𝟙_ D, IsPairingOfCoend ι F i ω := by
  obtain ⟨ω, hω, huniq⟩ := h.existsUnique_tensorHom_comp
    (fun X Y => Functor.LaxMonoidal.μ ι (X ⊗ (ᘁX : C)) (Y ⊗ (ᘁY : C)) ≫
      ι.map (coendPairingTangle X Y) ≫ Functor.OplaxMonoidal.η ι)
    (fun A B f Y => by
      rw [Functor.LaxMonoidal.μ_natural_left_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
        ← ι.map_comp_assoc, ← ι.map_comp_assoc, whiskerRight_comp_coendPairingTangle])
    (fun X A B f => by
      rw [Functor.LaxMonoidal.μ_natural_right_assoc, Functor.LaxMonoidal.μ_natural_right_assoc,
        ← ι.map_comp_assoc, ← ι.map_comp_assoc, whiskerLeft_comp_coendPairingTangle])
  exact ⟨ω, ⟨h, hω⟩, fun ω' h' => huniq ω' h'.2⟩

variable [Preadditive D]

/-- Two annihilators of a pairing are the same subobject: there is an isomorphism between
them that commutes with the inclusions. -/
theorem IsPairingAnnihilator.exists_iso {ω : F ⊗ F ⟶ 𝟙_ D} {K K' : D} {incl : K ⟶ F}
    {incl' : K' ⟶ F} (h : IsPairingAnnihilator ω incl) (h' : IsPairingAnnihilator ω incl') :
    ∃ e : K ≅ K', e.hom ≫ incl' = incl := by
  obtain ⟨l, hl⟩ := h'.2.2 incl h.1 h.2.1
  obtain ⟨l', hl'⟩ := h.2.2 incl' h'.1 h'.2.1
  have := h.1
  have := h'.1
  refine ⟨⟨l, l', ?_, ?_⟩, hl⟩
  · rw [← cancel_mono incl, Category.assoc, hl', hl, Category.id_comp]
  · rw [← cancel_mono incl', Category.assoc, hl, hl', Category.id_comp]

/-- The projection to the quotient by the annihilator is an epimorphism. -/
theorem IsPairingCokernel.epi {ω : F ⊗ F ⟶ 𝟙_ D} {f : D} {π : F ⟶ f}
    (h : IsPairingCokernel ι F i ω π) : Epi π := by
  obtain ⟨-, K, incl, -, w, ⟨hc⟩⟩ := h
  exact epi_of_isColimit_cofork hc

/-- The projection to the quotient by the annihilator kills every subobject that the pairing
kills in the first variable. -/
theorem IsPairingCokernel.comp_eq_zero {ω : F ⊗ F ⟶ 𝟙_ D} {f : D} {π : F ⟶ f}
    (h : IsPairingCokernel ι F i ω π) {K' : D} (j : K' ⟶ F) [Mono j]
    (hj : j ▷ F ≫ ω = 0) : j ≫ π = 0 := by
  obtain ⟨-, K, incl, hann, w, -⟩ := h
  obtain ⟨l, rfl⟩ := hann.2.2 j inferInstance hj
  rw [Category.assoc, w, comp_zero]

/-- Where tensoring with an object on either side is a left adjoint, the tensor square of the
projection to the quotient is an epimorphism. -/
theorem IsPairingCokernel.epi_tensorHom [∀ Z : D, (tensorLeft Z).IsLeftAdjoint]
    [∀ Z : D, (tensorRight Z).IsLeftAdjoint] {ω : F ⊗ F ⟶ 𝟙_ D} {f : D} {π : F ⟶ f}
    (h : IsPairingCokernel ι F i ω π) : Epi (π ⊗ₘ π) := by
  have := h.epi
  rw [MonoidalCategory.tensorHom_def]
  have h₁ : Epi (π ▷ F) := (tensorRight F).map_epi π
  have h₂ : Epi (f ◁ π) := (tensorLeft f).map_epi π
  exact epi_comp _ _

/-- Two quotients of the coend by the annihilator of its pairing are isomorphic, by an
isomorphism that commutes with the projections. -/
theorem IsPairingCokernel.exists_iso {ω : F ⊗ F ⟶ 𝟙_ D} {f f' : D} {π : F ⟶ f}
    {π' : F ⟶ f'} (h : IsPairingCokernel ι F i ω π)
    (h' : IsPairingCokernel ι F i ω π') : ∃ e : f ≅ f', π ≫ e.hom = π' := by
  obtain ⟨-, K, incl, hann, w, ⟨hc⟩⟩ := h
  obtain ⟨-, K', incl', hann', w', ⟨hc'⟩⟩ := h'
  obtain ⟨e, he⟩ := hann.exists_iso hann'
  have hw : incl ≫ π' = 0 := by rw [← he, Category.assoc, w', comp_zero]
  have hw' : incl' ≫ π = 0 := by
    rw [← cancel_epi e.hom, ← Category.assoc, he, w, comp_zero]
  have hd : π ≫ hc.desc (CokernelCofork.ofπ π' hw) = π' :=
    hc.fac (CokernelCofork.ofπ π' hw) WalkingParallelPair.one
  have hd' : π' ≫ hc'.desc (CokernelCofork.ofπ π hw') = π :=
    hc'.fac (CokernelCofork.ofπ π hw') WalkingParallelPair.one
  refine ⟨⟨hc.desc (CokernelCofork.ofπ π' hw), hc'.desc (CokernelCofork.ofπ π hw'), ?_, ?_⟩, hd⟩
  · refine Cofork.IsColimit.hom_ext hc ?_
    change π ≫ _ ≫ _ = π ≫ 𝟙 _
    rw [← Category.assoc, hd, hd', Category.comp_id]
  · refine Cofork.IsColimit.hom_ext hc' ?_
    change π' ≫ _ ≫ _ = π' ≫ 𝟙 _
    rw [← Category.assoc, hd', hd, Category.comp_id]

end General

section Transpose

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D]

/-- If `F` has a right dual, a morphism `j` into `F` is killed by a pairing `ω : F ⊗ F ⟶ 𝟙` in
the first variable exactly when it is killed by the transpose `F ⟶ 𝟙 ⊗ F∨` of `ω`. -/
theorem whiskerRight_comp_eq_zero_iff_comp_tensorRightHomEquiv (F : D) [HasRightDual F]
    (ω : F ⊗ F ⟶ 𝟙_ D) {K : D} (j : K ⟶ F) :
    j ▷ F ≫ ω = 0 ↔ j ≫ tensorRightHomEquiv F F (Fᘁ) (𝟙_ D) ω = 0 := by
  have hL : (tensorRight F).IsLeftAdjoint := (tensorRightAdjunction F (Fᘁ)).isLeftAdjoint
  have hR : (tensorRight (Fᘁ)).IsRightAdjoint := (tensorRightAdjunction F (Fᘁ)).isRightAdjoint
  have h0 : ∀ A B : D, (0 : A ⟶ B) ▷ F = 0 := fun A B => (tensorRight F).map_zero A B
  have h0' : ∀ A B : D, (0 : A ⟶ B) ▷ (Fᘁ : D) = 0 := fun A B => (tensorRight (Fᘁ)).map_zero A B
  have key : (tensorRightHomEquiv K F (Fᘁ) (𝟙_ D)).symm
      (j ≫ tensorRightHomEquiv F F (Fᘁ) (𝟙_ D) ω) = j ▷ F ≫ ω := by
    rw [tensorRightHomEquiv_symm_naturality, Equiv.symm_apply_apply]
  constructor
  · intro h
    rw [h] at key
    have h1 := congrArg (tensorRightHomEquiv K F (Fᘁ) (𝟙_ D)) key
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    simp [tensorRightHomEquiv, h0']
  · intro h
    rw [← key, h]
    simp [tensorRightHomEquiv, h0]

/-- If `F` has a right dual and the transpose `F ⟶ 𝟙 ⊗ F∨` of a pairing `ω` has a kernel, the
inclusion of this kernel is the inclusion of the annihilator of `ω`. -/
theorem isPairingAnnihilator_kernel_ι (F : D) [HasRightDual F] (ω : F ⊗ F ⟶ 𝟙_ D)
    [HasKernel (tensorRightHomEquiv F F (Fᘁ) (𝟙_ D) ω)] :
    IsPairingAnnihilator ω (kernel.ι (tensorRightHomEquiv F F (Fᘁ) (𝟙_ D) ω)) := by
  refine ⟨inferInstance, ?_, fun K' j _ hj => ?_⟩
  · rw [whiskerRight_comp_eq_zero_iff_comp_tensorRightHomEquiv, kernel.condition]
  · exact ⟨kernel.lift _ j ((whiskerRight_comp_eq_zero_iff_comp_tensorRightHomEquiv F ω j).1 hj),
      kernel.lift_ι _ _ _⟩

end Transpose

section Abelian

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Abelian D]
  {ι : C ⥤ D} [ι.Monoidal] {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- In an abelian category in which the coend `F` has a right dual, the projection of `F` to
the coimage of the transpose `F ⟶ 𝟙 ⊗ F∨` of the pairing is the projection to the quotient of
`F` by the annihilator of the pairing. -/
theorem IsPairingOfCoend.isPairingCokernel_coimage_π [HasRightDual F] {ω : F ⊗ F ⟶ 𝟙_ D}
    (h : IsPairingOfCoend ι F i ω) :
    IsPairingCokernel ι F i ω
      (Abelian.coimage.π (tensorRightHomEquiv F F (Fᘁ) (𝟙_ D) ω)) :=
  ⟨h, _, _, isPairingAnnihilator_kernel_ι F ω, cokernel.condition _, ⟨cokernelIsCokernel _⟩⟩

/-- A coend in a rigid abelian category has a pairing and a quotient by the annihilator of
the pairing. -/
theorem IsDualCoend.exists_isPairingCokernel [RightRigidCategory D] [HasLeftDual F]
    (h : IsDualCoend ι F i) :
    ∃ (ω : F ⊗ F ⟶ 𝟙_ D) (f : D) (π : F ⟶ f), IsPairingCokernel ι F i ω π := by
  obtain ⟨ω, hω, -⟩ := h.existsUnique_isPairingOfCoend
  exact ⟨ω, _, _, hω.isPairingCokernel_coimage_π⟩

end Abelian

section Cowedge

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C]

/-- For a cowedge of the bifunctor `(B, A) ↦ A ⊗ B∨` of `C`, a morphism is the pairing of the
coend in `C` itself exactly when the cowedge is universal and the morphism pairs its legs by
the double braiding. -/
theorem isPairingOfCoend_id_iff (c : Cowedge (leftDualBifunctor C))
    (ω : c.pt ⊗ c.pt ⟶ 𝟙_ C) :
    IsPairingOfCoend (𝟭 C) c.pt (fun L => c.π L) ω ↔
      Nonempty (IsColimit c) ∧
        ∀ X Y : C, (c.π X ⊗ₘ c.π Y) ≫ ω = coendPairingTangle X Y := by
  unfold IsPairingOfCoend
  rw [isDualCoend_id_iff_isColimit]
  refine and_congr Iff.rfl (forall₂_congr fun X Y => ?_)
  change _ = 𝟙 _ ≫ coendPairingTangle X Y ≫ 𝟙 _ ↔ _
  rw [Category.id_comp, Category.comp_id]
  exact Iff.rfl

end Cowedge

section Annihilator

variable {R F : Type u} [CommRing R] [AddCommGroup F] [Module R F] (B : F →ₗ[R] F →ₗ[R] R)

/-- In `R`-modules the annihilator of the pairing of a bilinear form is the kernel of the
form. -/
theorem isPairingAnnihilator_ofHom_ker_subtype :
    IsPairingAnnihilator (ModuleCat.ofHom (TensorProduct.lift B) :
        ModuleCat.of R F ⊗ ModuleCat.of R F ⟶ 𝟙_ (ModuleCat.{u} R))
      (ModuleCat.ofHom (LinearMap.ker B).subtype) :=
  ⟨mono_ofHom_ker_subtype B, ofHom_ker_subtype_whiskerRight_comp B,
    fun _ j _ hj => exists_comp_ofHom_ker_subtype B j hj⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] {ι : C ⥤ ModuleCat.{u} R} [ι.Monoidal]
  {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ ModuleCat.of R F}

/-- In `R`-modules, a morphism `π` out of the coend is the projection to the quotient by the
annihilator of the pairing of a bilinear form `B` exactly when it is surjective and its kernel
is the kernel of `B`. -/
theorem isPairingCokernel_ofHom_lift_iff {f : ModuleCat.{u} R}
    (π : ModuleCat.of R F ⟶ f) :
    IsPairingCokernel ι (ModuleCat.of R F) i (ModuleCat.ofHom (TensorProduct.lift B)) π ↔
      IsPairingOfCoend ι (ModuleCat.of R F) i (ModuleCat.ofHom (TensorProduct.lift B)) ∧
        Function.Surjective π.hom ∧ LinearMap.ker π.hom = LinearMap.ker B := by
  constructor
  · rintro ⟨hω, K, incl, hann, w, ⟨hc⟩⟩
    obtain ⟨e, he⟩ := hann.exists_iso (isPairingAnnihilator_ofHom_ker_subtype B)
    obtain ⟨hs, hr⟩ := surjective_and_range_eq_ker_of_isColimit_cokernelCofork incl π w hc
    refine ⟨hω, hs, hr.symm.trans ?_⟩
    ext v
    constructor
    · rintro ⟨k, rfl⟩
      rw [← he]
      exact (e.hom.hom k).2
    · intro hv
      have he' : e.inv ≫ incl = ModuleCat.ofHom (LinearMap.ker B).subtype := by
        rw [← he, Iso.inv_hom_id_assoc]
      exact ⟨e.inv.hom ⟨v, hv⟩, congrArg (fun q : ModuleCat.of R (LinearMap.ker B) ⟶
        ModuleCat.of R F => q.hom ⟨v, hv⟩) he'⟩
  · rintro ⟨hω, hs, hk⟩
    have w : ModuleCat.ofHom (LinearMap.ker B).subtype ≫ π = 0 :=
      ModuleCat.hom_ext (LinearMap.ext fun k => by
        have hk' : (k : F) ∈ LinearMap.ker π.hom := by rw [hk]; exact k.2
        exact hk')
    exact ⟨hω, _, _, isPairingAnnihilator_ofHom_ker_subtype B, w,
      nonempty_isColimit_cokernelCofork_of_range_eq_ker _ π hs
        (by rw [hk]; exact Submodule.range_subtype _) w⟩

end Annihilator

namespace Pointed

variable {G R : Type u} [AddCommGroup G] [CommRing R] {b : Bicharacter G R}

attribute [local instance] Pointed.rigidCategory Pointed.fiberMonoidal

/-- In the pointed category of a bicharacter `b` the morphism
`(ev_X ⊗ ev_Y) ∘ (X ⊗ (c_{Y,X∨} ∘ c_{X∨,Y}) ⊗ Y∨)` is the scalar `b(-x, y) b(y, -x)`, for `X`
of degree `x` and `Y` of degree `y`. -/
theorem scalar_coendPairingTangle (X Y : Pointed b) :
    scalar (coendPairingTangle X Y) =
      (b.toFun (-X.deg) Y.deg : R) * (b.toFun Y.deg (-X.deg) : R) := by
  simp [coendPairingTangle]

/-- The pairing of the coend of the pointed category of a bicharacter `b`, in `R`-modules: on
the free module on `G` it is `δ_x ⊗ δ_y ↦ b(-x, y) b(y, -x)`. -/
theorem isPairingOfCoend_fiber :
    IsPairingOfCoend (fiber b) (ModuleCat.of R (G →₀ R))
      (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg))
      (pairingHom fun x y => (b.toFun (-x) y : R) * (b.toFun y (-x) : R)) :=
  ⟨isDualCoend_fiber, fun X Y =>
    tensorHom_lsingle_comp_pairingHom _ X Y _ _ _ (scalar_coendPairingTangle X Y)⟩

/-- A morphism is the pairing of the coend of the pointed category of a bicharacter `b`, in
`R`-modules, exactly when it is `δ_x ⊗ δ_y ↦ b(-x, y) b(y, -x)`. -/
theorem isPairingOfCoend_fiber_iff
    {ω : ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) ⟶ 𝟙_ (ModuleCat.{u} R)} :
    IsPairingOfCoend (fiber b) (ModuleCat.of R (G →₀ R))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω ↔
      ω = pairingHom fun x y => (b.toFun (-x) y : R) * (b.toFun y (-x) : R) :=
  ⟨fun h => h.eq_of_tensorHom_jointly_epi isPairingOfCoend_fiber fun _ _ => pairingHom_ext,
    fun h => h ▸ isPairingOfCoend_fiber⟩

/-- In `R`-modules, a morphism out of the coend of the pointed category of a bicharacter `b` is
the projection to the quotient by the annihilator of the pairing `ω` exactly when `ω` is
`δ_x ⊗ δ_y ↦ b(-x, y) b(y, -x)` and the morphism is surjective with kernel the kernel of this
form. -/
theorem isPairingCokernel_fiber_iff
    {ω : ModuleCat.of R (G →₀ R) ⊗ ModuleCat.of R (G →₀ R) ⟶ 𝟙_ (ModuleCat.{u} R)}
    {f : ModuleCat.{u} R} (π : ModuleCat.of R (G →₀ R) ⟶ f) :
    IsPairingCokernel (fiber b) (ModuleCat.of R (G →₀ R))
        (fun L => ModuleCat.ofHom (Finsupp.lsingle L.deg)) ω π ↔
      ω = (pairingHom fun x y => (b.toFun (-x) y : R) * (b.toFun y (-x) : R)) ∧
        Function.Surjective π.hom ∧
        LinearMap.ker π.hom =
          LinearMap.ker (pairingForm fun x y => (b.toFun (-x) y : R) * (b.toFun y (-x) : R)) := by
  constructor
  · intro h
    obtain rfl := isPairingOfCoend_fiber_iff.1 h.1
    exact ⟨rfl, ((isPairingCokernel_ofHom_lift_iff _ π).1 h).2⟩
  · rintro ⟨rfl, hs, hk⟩
    exact (isPairingCokernel_ofHom_lift_iff _ π).2 ⟨isPairingOfCoend_fiber, hs, hk⟩

end Pointed

end TensorCat

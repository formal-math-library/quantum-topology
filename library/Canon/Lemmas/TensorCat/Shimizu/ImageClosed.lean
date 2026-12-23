/-
Fully faithful exact functors into a braided rigid category: the image is closed under subquotients.
-/
import Canon.Lemmas.CategoryTheory.AdjointMate
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.Limits

/-!
# Fully faithful functors whose image is closed under subquotients

Let `E` be an abelian braided rigid monoidal category with simple unit, `P` an abelian category
and `G : P ⥤ E` an exact fully faithful functor such that the unit is a value of `G`, and the
tensor product of two values and the dual of a value are subquotients of values. Assume that
some Artinian projective object `Z₀` has an epimorphism onto the unit. Then every subquotient
of a value of `G` is a value of `G`, and `G` is an equivalence as soon as every object of `E`
is such a subquotient.

The subquotients of values are closed under subobjects, quotients, finite sums, tensor products
and duals. Among the quotients of `Z₀` in this class there is one, `Q`, through which all
morphisms from `Z₀` to the class factor; it is projective in the class and maps onto the unit.
So `Y ⊗ Q` is projective and `Y ⊗ Qᘁ` is injective in the class, and `W = Qᘁ ⊗ Q` is both and
maps onto the unit. For `V` in the class, `V ⊗ W` is then a direct summand of a value, hence a
value, and `V` is the cokernel of a morphism between two such objects.

## Main results

* `TensorCat.isImageSubquotient_iff_mem_essImage`: a subquotient of a value of `G` is a value.
* `TensorCat.isEquivalence_of_forall_isImageSubquotient`: if every object is a subquotient of
  a value, `G` is an equivalence.
-/

universe v v' u u'

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- The object `X` is a quotient of a subobject of a value of the functor `G`. -/
def IsImageSubquotient {P : Type u'} [Category.{v'} P] {E : Type u} [Category.{v} E]
    (G : P ⥤ E) (X : E) : Prop :=
  ∃ (N : P) (S : E) (i : S ⟶ G.obj N) (p : S ⟶ X), Mono i ∧ Epi p

section Subquotient

variable {P : Type u'} [Category.{v'} P] {E : Type u} [Category.{v} E] [Abelian E] {G : P ⥤ E}

omit [Abelian E] in
/-- A value of `G` is a subquotient of a value. -/
theorem IsImageSubquotient.obj (N : P) : IsImageSubquotient G (G.obj N) :=
  ⟨N, G.obj N, 𝟙 _, 𝟙 _, inferInstance, inferInstance⟩

omit [Abelian E] in
/-- A quotient of a subquotient of a value is one. -/
theorem IsImageSubquotient.of_epi {X Y : E} (h : IsImageSubquotient G X) (p : X ⟶ Y) [Epi p] :
    IsImageSubquotient G Y := by
  obtain ⟨N, S, i, q, hi, hq⟩ := h
  exact ⟨N, S, i, q ≫ p, hi, epi_comp q p⟩

/-- A subobject of a subquotient of a value is one. -/
theorem IsImageSubquotient.of_mono {X Y : E} (h : IsImageSubquotient G X) (j : Y ⟶ X) [Mono j] :
    IsImageSubquotient G Y := by
  obtain ⟨N, S, i, q, hi, hq⟩ := h
  exact ⟨N, pullback q j, pullback.fst q j ≫ i, pullback.snd q j, mono_comp _ i, inferInstance⟩

omit [Abelian E] in
/-- Being a subquotient of a value is invariant under isomorphism. -/
theorem IsImageSubquotient.of_iso {X Y : E} (h : IsImageSubquotient G X) (e : X ≅ Y) :
    IsImageSubquotient G Y :=
  h.of_epi e.hom

/-- The subquotients of values of a functor that preserves binary products are closed under
binary sums. -/
theorem IsImageSubquotient.biprod [Preadditive P] [HasBinaryBiproducts P]
    [PreservesLimitsOfShape (Discrete WalkingPair) G] {X Y : E} (hX : IsImageSubquotient G X)
    (hY : IsImageSubquotient G Y) : IsImageSubquotient G (X ⊞ Y) := by
  obtain ⟨N, S, i, p, hi, hp⟩ := hX
  obtain ⟨N', S', i', p', hi', hp'⟩ := hY
  have h : IsImageSubquotient G (G.obj N ⊞ G.obj N') :=
    (IsImageSubquotient.obj (N ⨯ N')).of_iso
      (PreservesLimitPair.iso G N N' ≪≫ (Limits.biprod.isoProd _ _).symm)
  have := h.of_mono (biprod.map i i')
  exact this.of_epi (biprod.map p p')

/-- An Artinian object has a greatest quotient among the subquotients of values: every
morphism from it to a subquotient of a value factors through it. -/
theorem exists_greatest_quotient [Preadditive P] [HasBinaryBiproducts P]
    [PreservesLimitsOfShape (Discrete WalkingPair) G] (N₀ : P) (Z₀ : E) [IsArtinianObject Z₀] :
    ∃ (Q : E) (q : Z₀ ⟶ Q), Epi q ∧ IsImageSubquotient G Q ∧
      ∀ (V : E), IsImageSubquotient G V → ∀ f : Z₀ ⟶ V, ∃ g : Q ⟶ V, q ≫ g = f := by
  let s : Set (Subobject Z₀) := {K | ∃ (Q : E) (q : Z₀ ⟶ Q),
    Epi q ∧ IsImageSubquotient G Q ∧ K = kernelSubobject q}
  have hs : s.Nonempty :=
    ⟨_, _, Abelian.factorThruImage (0 : Z₀ ⟶ G.obj N₀), inferInstance,
      (IsImageSubquotient.obj N₀).of_mono (Abelian.image.ι (0 : Z₀ ⟶ G.obj N₀)), rfl⟩
  obtain ⟨K, ⟨Q, q, hq, hQ, rfl⟩, hmin⟩ := wellFounded_lt.has_min s hs
  refine ⟨Q, q, hq, hQ, fun V hV f => ?_⟩
  let g : Z₀ ⟶ Q ⊞ V := biprod.lift q f
  let g' := Abelian.factorThruImage g
  have hg' : g' ≫ Abelian.image.ι g = g := Abelian.image.fac g
  have hle : kernelSubobject g' ≤ kernelSubobject q := le_kernelSubobject _ _ (by
    have h := kernelSubobject_arrow_comp g'
    have h2 : g' ≫ Abelian.image.ι g ≫ biprod.fst = q := by
      rw [reassoc_of% hg', biprod.lift_fst]
    rw [← h2, reassoc_of% h, zero_comp])
  have hmem : kernelSubobject g' ∈ s :=
    ⟨_, g', inferInstance, (hQ.biprod hV).of_mono (Abelian.image.ι g), rfl⟩
  have heq : kernelSubobject g' = kernelSubobject q :=
    eq_of_le_of_not_lt hle (hmin _ hmem)
  have hf : kernel.ι q ≫ f = 0 := by
    have h0 : (kernelSubobject g').Factors (kernel.ι q) := by
      rw [heq]
      exact kernelSubobject_factors q _ (kernel.condition q)
    have h : kernel.ι q ≫ g' = 0 := by
      rw [← Subobject.factorThru_arrow _ _ h0, Category.assoc, kernelSubobject_arrow_comp,
        comp_zero]
    have h2 : g' ≫ Abelian.image.ι g ≫ biprod.snd = f := by
      rw [reassoc_of% hg', biprod.lift_snd]
    rw [← h2, reassoc_of% h, zero_comp]
  exact ⟨Abelian.epiDesc q f hf, Abelian.comp_epiDesc q f hf⟩

end Subquotient

/-- A retract of a value of a fully faithful functor on an abelian category is a value. -/
theorem mem_essImage_of_retract {P : Type u'} [Category.{v'} P] [Abelian P] {E : Type u}
    [Category.{v} E] {G : P ⥤ E} [G.Full] [G.Faithful] {N : P} {V : E}
    (s : V ⟶ G.obj N) (r : G.obj N ⟶ V) (h : s ≫ r = 𝟙 V) : G.essImage V := by
  let e : N ⟶ N := G.preimage (r ≫ s)
  have he : G.map e = r ≫ s := G.map_preimage _
  have hee : e ≫ e = e := G.map_injective (by
    rw [G.map_comp, he, Category.assoc, reassoc_of% h])
  let a := Abelian.factorThruImage e
  let b := Abelian.image.ι e
  have hab : a ≫ b = e := Abelian.image.fac e
  have hba : b ≫ a = 𝟙 _ := by
    rw [← cancel_mono b, ← cancel_epi a]
    simp [hab, reassoc_of% hab, hee]
  refine ⟨Abelian.image e, ⟨⟨G.map b ≫ r, s ≫ G.map a, ?_, ?_⟩⟩⟩
  · calc (G.map b ≫ r) ≫ s ≫ G.map a = G.map b ≫ (r ≫ s) ≫ G.map a := by
          simp only [Category.assoc]
      _ = G.map (b ≫ (a ≫ b) ≫ a) := by rw [← he, hab, G.map_comp, G.map_comp]
      _ = 𝟙 _ := by
          rw [Category.assoc, hba, Category.comp_id, hba, G.map_id]
  · calc (s ≫ G.map a) ≫ G.map b ≫ r = s ≫ G.map (a ≫ b) ≫ r := by
          simp only [Category.assoc, G.map_comp]
      _ = (s ≫ r) ≫ s ≫ r := by simp only [hab, he, Category.assoc]
      _ = 𝟙 V := by rw [h, Category.comp_id]


section Monoidal

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E]

omit [BraidedCategory E] in
/-- Tensoring on the left in a right rigid category preserves monomorphisms. -/
theorem mono_whiskerLeft_of_rightRigid (X : E) {A B : E} (f : A ⟶ B) [Mono f] : Mono (X ◁ f) :=
  have := (tensorLeftAdjunction X Xᘁ).isRightAdjoint
  inferInstanceAs (Mono ((tensorLeft X).map f))

/-- Tensoring on the left in a braided rigid category preserves epimorphisms. -/
theorem epi_whiskerLeft_of_rightRigid (X : E) {A B : E} (f : A ⟶ B) [Epi f] : Epi (X ◁ f) :=
  letI := BraidedCategory.exactPairing_swap X Xᘁ
  have := (tensorLeftAdjunction Xᘁ X).isLeftAdjoint
  inferInstanceAs (Epi ((tensorLeft X).map f))

/-- Tensoring on the right in a braided rigid category preserves monomorphisms. -/
theorem mono_whiskerRight_of_rightRigid {A B : E} (f : A ⟶ B) [Mono f] (X : E) : Mono (f ▷ X) :=
  letI := BraidedCategory.exactPairing_swap X Xᘁ
  have := (tensorRightAdjunction Xᘁ X).isRightAdjoint
  inferInstanceAs (Mono ((tensorRight X).map f))

omit [BraidedCategory E] in
/-- Tensoring on the right in a right rigid category preserves epimorphisms. -/
theorem epi_whiskerRight_of_rightRigid {A B : E} (f : A ⟶ B) [Epi f] (X : E) : Epi (f ▷ X) :=
  have := (tensorRightAdjunction X Xᘁ).isLeftAdjoint
  inferInstanceAs (Epi ((tensorRight X).map f))

/-- The right dual of a monomorphism in a braided rigid category is an epimorphism. -/
theorem epi_rightAdjointMate_of_mono {A B : E} (m : A ⟶ B) [Mono m] : Epi (mᘁ) := by
  refine ⟨fun {Z} a b e => ?_⟩
  have key : ∀ g : Aᘁ ⟶ Z, η_ B Bᘁ ≫ B ◁ (mᘁ ≫ g) = (η_ A Aᘁ ≫ A ◁ g) ≫ m ▷ Z := by
    intro g
    rw [MonoidalCategory.whiskerLeft_comp, coevaluation_comp_rightAdjointMate_assoc,
      Category.assoc, whisker_exchange]
  have := mono_whiskerRight_of_rightRigid m Z
  have h := congrArg (tensorLeftHomEquiv _ A Aᘁ _).symm
    ((cancel_mono (m ▷ Z)).mp (((key a).symm.trans (by rw [e])).trans (key b)))
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
    tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] at h
  exact (cancel_epi (ρ_ Aᘁ).hom).mp h

/-- The right dual of an epimorphism in a braided rigid category is a monomorphism. -/
theorem mono_rightAdjointMate_of_epi {A B : E} (p : A ⟶ B) [Epi p] : Mono (pᘁ) := by
  refine ⟨fun {Z} a b e => ?_⟩
  have key : ∀ g : Z ⟶ Bᘁ, (g ≫ pᘁ) ▷ A ≫ ε_ A Aᘁ = Z ◁ p ≫ g ▷ B ≫ ε_ B Bᘁ := by
    intro g
    rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
      whisker_exchange_assoc]
  have := epi_whiskerLeft_of_rightRigid Z p
  have h := congrArg (tensorRightHomEquiv Z B Bᘁ (𝟙_ E))
    ((cancel_epi (Z ◁ p)).mp (((key a).symm.trans (by rw [e])).trans (key b)))
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,
    tensorRightHomEquiv_whiskerRight_comp_evaluation] at h
  exact (cancel_mono (λ_ Bᘁ).inv).mp h

end Monoidal

section Closed

variable {P : Type u'} [Category.{v'} P]
  {E : Type u} [Category.{v} E] [Abelian E] [MonoidalCategory E] [BraidedCategory E]
  [RightRigidCategory E] {G : P ⥤ E}

/-- The subquotients of values are closed under tensor products. -/
theorem IsImageSubquotient.tensor
    (hmul : ∀ N N' : P, IsImageSubquotient G (G.obj N ⊗ G.obj N')) {X Y : E}
    (hX : IsImageSubquotient G X) (hY : IsImageSubquotient G Y) :
    IsImageSubquotient G (X ⊗ Y) := by
  obtain ⟨N, S, i, p, hi, hp⟩ := hX
  obtain ⟨N', S', i', p', hi', hp'⟩ := hY
  have := mono_whiskerRight_of_rightRigid i S'
  have := mono_whiskerLeft_of_rightRigid (G.obj N) i'
  have := epi_whiskerRight_of_rightRigid p S'
  have := epi_whiskerLeft_of_rightRigid X p'
  exact ((hmul N N').of_mono (i ▷ S' ≫ G.obj N ◁ i')).of_epi (p ▷ S' ≫ X ◁ p')

/-- The subquotients of values are closed under right duals. -/
theorem IsImageSubquotient.rightDual (hdual : ∀ N : P, IsImageSubquotient G (G.obj N)ᘁ)
    {X : E} (hX : IsImageSubquotient G X) : IsImageSubquotient G Xᘁ := by
  obtain ⟨N, S, i, p, hi, hp⟩ := hX
  have := epi_rightAdjointMate_of_mono i
  have := mono_rightAdjointMate_of_epi p
  exact ((hdual N).of_epi (iᘁ)).of_mono (pᘁ)

variable [Abelian P] [MonoidalPreadditive E] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [G.Full] [G.Faithful] [Simple (𝟙_ E)]
  (hunit : G.essImage (𝟙_ E))
  (hmul : ∀ N N' : P, IsImageSubquotient G (G.obj N ⊗ G.obj N'))
  (hdual : ∀ N : P, IsImageSubquotient G (G.obj N)ᘁ)
  {Z₀ : E} [Projective Z₀] [IsArtinianObject Z₀] (z : Z₀ ⟶ 𝟙_ E) [Epi z]

include hunit hmul hdual z

omit [PreservesFiniteColimits G] in
/-- There is an object with an epimorphism onto the unit such that its product with any
subquotient of a value is a value. -/
theorem exists_epi_unit_forall_mem_essImage :
    ∃ (W : E) (w : W ⟶ 𝟙_ E), IsImageSubquotient G W ∧ Epi w ∧
      ∀ V : E, IsImageSubquotient G V → G.essImage (V ⊗ W) := by
  obtain ⟨N₁, ⟨e₁⟩⟩ := hunit
  have h1 : IsImageSubquotient G (𝟙_ E) := (IsImageSubquotient.obj N₁).of_iso e₁
  obtain ⟨Q, q, hq, hQ, huniv⟩ := exists_greatest_quotient (G := G) N₁ Z₀
  -- `Q` is projective among the subquotients of values
  have projQ : ∀ {A B : E}, IsImageSubquotient G A → ∀ (p : A ⟶ B), Epi p → ∀ g : Q ⟶ B,
      ∃ l : Q ⟶ A, l ≫ p = g := by
    intro A B hA p hp g
    obtain ⟨l, hl⟩ := huniv A hA (Projective.factorThru (q ≫ g) p)
    refine ⟨l, (cancel_epi q).mp ?_⟩
    rw [reassoc_of% hl, Projective.factorThru_comp]
  -- so is `Y ⊗ Q`
  have projYQ : ∀ {Y : E}, IsImageSubquotient G Y → ∀ {A B : E}, IsImageSubquotient G A →
      ∀ (p : A ⟶ B), Epi p → ∀ g : Y ⊗ Q ⟶ B, ∃ l : Y ⊗ Q ⟶ A, l ≫ p = g := by
    intro Y hY A B hA p hp g
    let _ := BraidedCategory.exactPairing_swap Y Yᘁ
    have := epi_whiskerLeft_of_rightRigid Yᘁ p
    obtain ⟨l, hl⟩ := projQ ((hY.rightDual hdual).tensor hmul hA) (Yᘁ ◁ p) this
      (tensorLeftHomEquiv Q Yᘁ Y B g)
    refine ⟨(tensorLeftHomEquiv Q Yᘁ Y A).symm l, ?_⟩
    apply (tensorLeftHomEquiv Q Yᘁ Y B).injective
    rw [tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply, hl]
  -- the right dual of `Q` is injective among them
  have injQ : ∀ {A B : E}, IsImageSubquotient G B → ∀ (m : A ⟶ B), Mono m → ∀ g : A ⟶ Qᘁ,
      ∃ h : B ⟶ Qᘁ, m ≫ h = g := by
    intro A B hB m hm g
    have := epi_rightAdjointMate_of_mono m
    let e : (Qᘁ)ᘁ ≅ Q :=
      rightDualIso (HasRightDual.exact (X := Qᘁ)) (BraidedCategory.exactPairing_swap Q Qᘁ)
    obtain ⟨l, hl⟩ := projQ (hB.rightDual hdual) (mᘁ) this (e.inv ≫ gᘁ)
    refine ⟨(ᘁ(e.hom ≫ l) : B ⟶ Qᘁ), ?_⟩
    calc m ≫ (ᘁ(e.hom ≫ l) : B ⟶ Qᘁ)
        = (ᘁ(mᘁ) : A ⟶ B) ≫ (ᘁ(e.hom ≫ l) : B ⟶ Qᘁ) := by
          rw [leftAdjointMate_rightAdjointMate m]
      _ = (ᘁ((e.hom ≫ l) ≫ mᘁ) : A ⟶ Qᘁ) := (comp_leftAdjointMate).symm
      _ = g := by
          rw [Category.assoc, hl, e.hom_inv_id_assoc, leftAdjointMate_rightAdjointMate]
  -- so is `Y ⊗ Qᘁ`
  have injYQ : ∀ {Y : E}, IsImageSubquotient G Y → ∀ {A B : E}, IsImageSubquotient G B →
      ∀ (m : A ⟶ B), Mono m → ∀ g : A ⟶ Y ⊗ Qᘁ, ∃ h : B ⟶ Y ⊗ Qᘁ, m ≫ h = g := by
    intro Y hY A B hB m hm g
    have := mono_whiskerLeft_of_rightRigid Yᘁ m
    obtain ⟨h, hh⟩ := injQ ((hY.rightDual hdual).tensor hmul hB) (Yᘁ ◁ m) this
      ((tensorLeftHomEquiv A Y Yᘁ Qᘁ).symm g)
    refine ⟨tensorLeftHomEquiv B Y Yᘁ Qᘁ h, ?_⟩
    apply (tensorLeftHomEquiv A Y Yᘁ Qᘁ).symm.injective
    rw [tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply, hh]
  -- the evaluation of `Q` is an epimorphism
  obtain ⟨u, hu⟩ := huniv _ h1 z
  have hev : ε_ Q Qᘁ ≠ 0 := by
    intro h0
    have hid : 𝟙 Q = 0 := by
      have h := ExactPairing.evaluation_coevaluation Q Qᘁ
      rw [h0, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at h
      calc 𝟙 Q = (λ_ Q).inv ≫ ((λ_ Q).hom ≫ (ρ_ Q).inv) ≫ (ρ_ Q).hom := by simp
        _ = 0 := by rw [← h, zero_comp, comp_zero]
    have hz : z = 0 := by
      rw [← hu, ← Category.id_comp u, hid, zero_comp, comp_zero]
    exact id_nonzero (𝟙_ E) ((cancel_epi z).mp (by rw [hz, zero_comp, zero_comp]))
  refine ⟨Qᘁ ⊗ Q, ε_ Q Qᘁ, (hQ.rightDual hdual).tensor hmul hQ,
    epi_of_nonzero_to_simple hev, fun V hV => ?_⟩
  obtain ⟨N, S, i, p, hi, hp⟩ := hV.tensor hmul ((hQ.rightDual hdual).tensor hmul hQ)
  have hS : IsImageSubquotient G S := (IsImageSubquotient.obj N).of_mono i
  obtain ⟨s, hs⟩ : ∃ s : V ⊗ (Qᘁ ⊗ Q) ⟶ S, s ≫ p = 𝟙 _ := by
    obtain ⟨l, hl⟩ := projYQ (hV.tensor hmul (hQ.rightDual hdual)) hS p hp (α_ V Qᘁ Q).hom
    exact ⟨(α_ V Qᘁ Q).inv ≫ l, by rw [Category.assoc, hl, Iso.inv_hom_id]⟩
  have : Mono s := mono_of_mono_fac hs
  let e : V ⊗ (Qᘁ ⊗ Q) ≅ (V ⊗ Q) ⊗ Qᘁ :=
    whiskerLeftIso V (β_ Qᘁ Q) ≪≫ (α_ V Q Qᘁ).symm
  obtain ⟨h, hh⟩ := injYQ (hV.tensor hmul hQ) (IsImageSubquotient.obj N) (s ≫ i)
    (mono_comp s i) e.hom
  exact mem_essImage_of_retract (s ≫ i) (h ≫ e.inv) (by
    rw [← Category.assoc (s ≫ i), hh, Iso.hom_inv_id])

/-- The essential image of a fully faithful exact functor with these properties consists of
all subquotients of its values, so it is closed under subobjects and quotients. -/
theorem isImageSubquotient_iff_mem_essImage (V : E) :
    IsImageSubquotient G V ↔ G.essImage V := by
  refine ⟨fun hV => ?_, fun ⟨N, ⟨e⟩⟩ => (IsImageSubquotient.obj N).of_iso e⟩
  obtain ⟨W, w, hW, hw, hmem⟩ := exists_epi_unit_forall_mem_essImage hunit hmul hdual z
  have := epi_whiskerLeft_of_rightRigid V w
  obtain ⟨N₁, ⟨e₁⟩⟩ := hmem V hV
  let p : G.obj N₁ ⟶ V := e₁.hom ≫ V ◁ w ≫ (ρ_ V).hom
  have : Epi p := inferInstance
  have hK : IsImageSubquotient G (kernel p) := (IsImageSubquotient.obj N₁).of_mono (kernel.ι p)
  have := epi_whiskerLeft_of_rightRigid (kernel p) w
  obtain ⟨N₂, ⟨e₂⟩⟩ := hmem _ hK
  let d : G.obj N₂ ⟶ kernel p := e₂.hom ≫ kernel p ◁ w ≫ (ρ_ _).hom
  have : Epi d := inferInstance
  let f : N₂ ⟶ N₁ := G.preimage (d ≫ kernel.ι p)
  refine ⟨cokernel f, ⟨PreservesCokernel.iso G f ≪≫ cokernelIsoOfEq (G.map_preimage _) ≪≫
    cokernelEpiComp d (kernel.ι p) ≪≫ ?_⟩⟩
  exact (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
    (kernelIsKernel p)).coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι p)) |>.symm

/-- If moreover every object is a subquotient of a value, the functor is an equivalence. -/
theorem isEquivalence_of_forall_isImageSubquotient (hall : ∀ V : E, IsImageSubquotient G V) :
    G.IsEquivalence :=
  have : G.EssSurj :=
    ⟨fun V => (isImageSubquotient_iff_mem_essImage hunit hmul hdual z V).mp (hall V)⟩
  { }

end Closed

end TensorCat

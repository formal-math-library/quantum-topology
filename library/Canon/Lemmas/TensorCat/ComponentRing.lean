import Canon.Lemmas.TensorCat.ComponentFusion
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.Lemmas.Grothendieck.BasedRing
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.Subcategory
import Mathlib.CategoryTheory.Limits.FullSubcategory
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Module

/-!
# Semisimplicity of the unit object and the ring categories `C_ii`

Results of §4.3 of Etingof–Gelaki–Nikshych–Ostrik for a monoidal abelian category `C` with
biadditive tensor product that is exact in each variable.

* `unitEnd_eq_zero_of_comp_self_eq_zero`, `isSemisimpleRing_unitEnd`: `End (𝟙_ C)` has no
  non-zero element of square zero, hence is semisimple when `C` is locally finite
  (Theorem 4.3.1).
* `bijective_algebraMap_unitEnd`: over an algebraically closed field it consists of the
  scalars when the unit object is indecomposable.
* `isLocallyFinite_component` and the exactness instances of the component: a diagonal
  component is again such a category (Remark 4.3.4 (3)).
* `simple_unit_of_rightDuals`: the unit object is simple when it is indecomposable and every
  object has a dual `X*` with `X* ⊗ X ⟶ 𝟙` and `𝟙 ⟶ X ⊗ X*` (Theorem 4.3.8 (i));
  `simple_summand_of_rightDuals` transfers this to a direct summand of the unit object through
  its component (Theorem 4.3.8 (ii)).
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section SquareZero

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- Theorem 4.3.1: when the tensor product is exact in each variable, an endomorphism of the
unit object whose square is zero is zero. -/
theorem unitEnd_eq_zero_of_comp_self_eq_zero (a : 𝟙_ C ⟶ 𝟙_ C) (h : a ≫ a = 0) : a = 0 := by
  have hsym : a ▷ 𝟙_ C = 𝟙_ C ◁ a := by
    rw [whiskerRight_id, id_whiskerLeft, unitors_equal, unitors_inv_equal]
  let e : 𝟙_ C ⟶ Limits.image a := factorThruImage a
  let m : Limits.image a ⟶ 𝟙_ C := image.ι a
  have hem : e ≫ m = a := image.fac a
  -- the image has zero square
  have hJJ : IsZero (Limits.image a ⊗ Limits.image a) := by
    have : Epi (e ▷ 𝟙_ C) := (tensorRight (𝟙_ C)).map_epi e
    have : Epi (Limits.image a ◁ e) := (tensorLeft (Limits.image a)).map_epi e
    have : Mono (Limits.image a ◁ m) := (tensorLeft (Limits.image a)).map_mono m
    have : Mono (m ▷ 𝟙_ C) := (tensorRight (𝟙_ C)).map_mono m
    have h0 : (e ▷ 𝟙_ C ≫ Limits.image a ◁ e) ≫ Limits.image a ◁ m ≫ m ▷ 𝟙_ C = 0 := by
      rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hem, whisker_exchange,
        ← comp_whiskerRight_assoc, hem, ← hsym, ← comp_whiskerRight, h,
        MonoidalPreadditive.zero_whiskerRight]
    rw [Category.assoc, ← comp_zero (f := e ▷ 𝟙_ C), cancel_epi,
      ← comp_zero (f := Limits.image a ◁ e), cancel_epi] at h0
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (Limits.image a ◁ m ≫ m ▷ 𝟙_ C),
      Category.id_comp, zero_comp, h0]
  -- the kernel annihilates the image
  have hKJ : IsZero (kernel a ⊗ Limits.image a) := by
    have : Mono (kernel.ι a ▷ 𝟙_ C) := (tensorRight (𝟙_ C)).map_mono _
    have : Epi (kernel a ◁ e) := (tensorLeft (kernel a)).map_epi e
    have : Mono (kernel a ◁ m) := (tensorLeft (kernel a)).map_mono m
    have h0 : kernel a ◁ a = 0 := by
      rw [← cancel_mono (kernel.ι a ▷ 𝟙_ C), whisker_exchange, ← hsym, ← comp_whiskerRight,
        kernel.condition, MonoidalPreadditive.zero_whiskerRight, zero_comp]
    have h1 : kernel a ◁ e ≫ kernel a ◁ m = kernel a ◁ e ≫ 0 := by
      rw [← MonoidalCategory.whiskerLeft_comp, hem, h0, comp_zero]
    rw [cancel_epi] at h1
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (kernel a ◁ m), Category.id_comp, zero_comp, h1]
  -- tensor the exact sequence `kernel → 𝟙 → image` with the image
  have hke : kernel.ι a ≫ e = 0 := by
    rw [← cancel_mono m, Category.assoc, hem, kernel.condition, zero_comp]
  let S := ShortComplex.mk (kernel.ι a) e hke
  have hS : S.Exact := ShortComplex.exact_of_f_is_kernel S
    (KernelFork.IsLimit.ofι' (kernel.ι a) hke fun g hg =>
      ⟨kernel.lift a g (by rw [← hem, reassoc_of% hg, zero_comp]), kernel.lift_ι a g _⟩)
  have hT := hS.map (tensorRight (Limits.image a))
  have hmid : IsZero (𝟙_ C ⊗ Limits.image a) :=
    hT.isZero_X₂ (hKJ.eq_of_src _ _) (hJJ.eq_of_tgt _ _)
  rw [← hem, (hmid.of_iso (λ_ (Limits.image a)).symm).eq_of_tgt e 0, zero_comp]

end SquareZero

section Scalars

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [IsLocallyFinite k C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

include k in
/-- Theorem 4.3.1: the algebra of endomorphisms of the unit object is semisimple. -/
theorem isSemisimpleRing_unitEnd : IsSemisimpleRing (End (𝟙_ C)) := by
  let : CommRing (End (𝟙_ C)) :=
    { (inferInstance : Ring (End (𝟙_ C))) with mul_comm := fun f g => unit_end_comm g f }
  have hfin : Module.Finite k (End (𝟙_ C)) := IsLocallyFinite.finite_hom (𝟙_ C) (𝟙_ C)
  have : IsArtinianRing (End (𝟙_ C)) := IsArtinianRing.of_finite k (End (𝟙_ C))
  have : IsReduced (End (𝟙_ C)) := (isReduced_iff_pow_one_lt 2 (by norm_num)).2 fun f hf =>
    unitEnd_eq_zero_of_comp_self_eq_zero f (by rwa [sq] at hf)
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

variable {C}

include k in
/-- When the unit object is indecomposable, its non-zero endomorphisms are isomorphisms. -/
theorem isIso_of_ne_zero_unitEnd (he : ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → e = 0 ∨ e = 𝟙 _)
    {f : 𝟙_ C ⟶ 𝟙_ C} (hf : f ≠ 0) : IsIso f := by
  have := isSemisimpleRing_unitEnd k C
  obtain ⟨e, hee, hspan⟩ :=
    IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {End.of f})
  rcases he e hee with h | h
  · exfalso
    apply hf
    subst h
    have h1 : End.of f ∈ Ideal.span {(0 : End (𝟙_ C))} :=
      hspan ▸ Ideal.mem_span_singleton_self _
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
    exact hb.symm.trans (mul_zero b)
  · subst h
    have h1 : (1 : End (𝟙_ C)) ∈ Ideal.span {End.of f} :=
      hspan ▸ Ideal.mem_span_singleton_self _
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
    exact ⟨b, hb, (unit_end_comm _ _).trans hb⟩

/-- Over an algebraically closed field the endomorphisms of an indecomposable non-zero unit
object are the scalars. -/
theorem bijective_algebraMap_unitEnd [IsAlgClosed k] (h0 : ¬ IsZero (𝟙_ C))
    (he : ∀ e : 𝟙_ C ⟶ 𝟙_ C, e ≫ e = e → e = 0 ∨ e = 𝟙 _) :
    Function.Bijective (algebraMap k (End (𝟙_ C))) := by
  have hfin : Module.Finite k (End (𝟙_ C)) := IsLocallyFinite.finite_hom (𝟙_ C) (𝟙_ C)
  have : Nontrivial (End (𝟙_ C)) :=
    ⟨⟨1, 0, fun h => h0 ((IsZero.iff_id_eq_zero _).2 h)⟩⟩
  have : NoZeroDivisors (End (𝟙_ C)) := ⟨fun {f g} hfg => by
    by_cases hf : f = 0
    · exact Or.inl hf
    · have := isIso_of_ne_zero_unitEnd k he hf
      right
      have hfg' : g ≫ f = 0 := hfg
      rwa [← cancel_mono f, zero_comp]⟩
  have : IsDomain (End (𝟙_ C)) := NoZeroDivisors.to_isDomain _
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

end Scalars

section UnitSimple

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, HasRightDual X]

/-- Theorem 4.3.8 (i), in the form used here: the unit object is simple when it is Artinian
and not zero, its non-zero endomorphisms are isomorphisms, and every object `X` has a dual
`X*` with evaluation `X* ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ X*` (a left dual in the sense of
the source, a right dual in Mathlib's). -/
theorem simple_unit_of_rightDuals [IsArtinianObject (𝟙_ C)] (h0 : ¬ IsZero (𝟙_ C))
    (hf : ∀ f : 𝟙_ C ⟶ 𝟙_ C, f ≠ 0 → IsIso f) : Simple (𝟙_ C) := by
  obtain ⟨S, hS⟩ := exists_simple_subobject h0
  let X : C := S
  let m : X ⟶ 𝟙_ C := S.arrow
  have hX0 : ¬ IsZero X := fun h => id_nonzero X (h.eq_of_src _ _)
  -- the dual of the inclusion is an epimorphism
  let g : 𝟙_ C ⟶ Xᘁ := η_ X (Xᘁ) ≫ m ▷ Xᘁ ≫ (λ_ Xᘁ).hom
  have : Epi g := Preadditive.epi_of_cancel_zero _ fun {Z} h hg => by
    have : Mono (m ▷ Z) := (tensorRight Z).map_mono m
    have h1 : η_ X (Xᘁ) ≫ X ◁ h = 0 := by
      rw [← cancel_mono (m ▷ Z), zero_comp, ← cancel_mono (λ_ Z).hom, zero_comp,
        Category.assoc, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
      simpa only [g, Category.assoc] using hg
    have h2 : (ρ_ Xᘁ).hom ≫ h ≫ (λ_ Z).inv = 0 := by
      calc (ρ_ Xᘁ).hom ≫ h ≫ (λ_ Z).inv
          = ((ρ_ Xᘁ).hom ≫ (λ_ Xᘁ).inv) ≫ 𝟙_ C ◁ h := by
            rw [Category.assoc, leftUnitor_inv_naturality]
        _ = Xᘁ ◁ (η_ X (Xᘁ) ≫ X ◁ h) ≫ (α_ Xᘁ X Z).inv ≫ ε_ X (Xᘁ) ▷ Z := by
            rw [← ExactPairing.coevaluation_evaluation X (Xᘁ), Category.assoc, Category.assoc,
              ← whisker_exchange, ← associator_inv_naturality_right_assoc,
              MonoidalCategory.whiskerLeft_comp_assoc]
        _ = 0 := by rw [h1, MonoidalPreadditive.whiskerLeft_zero, zero_comp]
    rw [← comp_zero (f := (ρ_ Xᘁ).hom), cancel_epi, ← zero_comp (f := (λ_ Z).inv),
      cancel_mono] at h2
    exact h2
  have hη : η_ X (Xᘁ) ≠ 0 := by
    intro h
    apply hX0
    have hz := ExactPairing.evaluation_coevaluation X (Xᘁ)
    rw [h, MonoidalPreadditive.zero_whiskerRight, zero_comp] at hz
    rw [IsZero.iff_id_eq_zero]
    have hid : 𝟙 X = (λ_ X).inv ≫ ((λ_ X).hom ≫ (ρ_ X).inv) ≫ (ρ_ X).hom := by simp
    rw [hid, ← hz, zero_comp, comp_zero]
  have : Epi (X ◁ g) := (tensorLeft X).map_epi g
  have : Simple (X ⊗ 𝟙_ C) := Simple.of_iso (ρ_ X)
  have hne : X ◁ g ≠ 0 := by
    intro h
    apply hη
    have hz : IsZero (X ⊗ Xᘁ) := by
      rw [IsZero.iff_id_eq_zero, ← cancel_epi (X ◁ g), Category.comp_id, comp_zero, h]
    exact hz.eq_of_tgt _ _
  have : IsIso (X ◁ g) := isIso_of_epi_of_nonzero hne
  -- a non-zero endomorphism of the unit object through the subobject
  let u : 𝟙_ C ⟶ X := η_ X (Xᘁ) ≫ inv (X ◁ g) ≫ (ρ_ X).hom
  have hu : u ≫ m ≠ 0 := by
    intro h
    rw [← zero_comp (f := m), cancel_mono] at h
    apply hη
    calc η_ X (Xᘁ) = u ≫ (ρ_ X).inv ≫ X ◁ g := by simp [u]
      _ = 0 := by rw [h, zero_comp]
  have := hf _ hu
  have : Epi m := epi_of_epi u m
  have : IsIso m := isIso_of_mono_of_epi m
  exact Simple.of_iso (asIso m).symm

end UnitSimple

section Closure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {p q : 𝟙_ C ⟶ 𝟙_ C}

/-- A component is closed under all colimits that exist in the ambient category. -/
instance componentSubcategory_isClosedUnderColimitsOfShape (J : Type*) [Category J] :
    (componentSubcategory p q).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    rw [componentSubcategory_iff_unitor]
    have hd := fun j => (componentSubcategory_iff_unitor _).mp (h.prop_diag_obj j)
    constructor
    · apply h.isColimit.hom_ext
      intro j
      change h.ι.app j ≫ ((λ_ X).inv ≫ p ▷ X ≫ (λ_ X).hom) = h.ι.app j ≫ 𝟙 X
      exact (leftUnitor_conj_naturality p _).symm.trans (by rw [(hd j).1]; simp)
    · apply h.isColimit.hom_ext
      intro j
      change h.ι.app j ≫ ((ρ_ X).inv ≫ X ◁ q ≫ (ρ_ X).hom) = h.ι.app j ≫ 𝟙 X
      exact (rightUnitor_conj_naturality q _).symm.trans (by rw [(hd j).2]; simp)

variable [Preadditive C]

instance componentSubcategory_isClosedUnderKernels :
    (componentSubcategory p q).IsClosedUnderKernels where
  kernels_le := by
    rintro X ⟨f, c, hc, hf⟩
    have : Mono c.ι := mono_of_isLimit_fork hc
    exact componentSubcategory_of_mono c.ι hf.1

instance componentSubcategory_isClosedUnderCokernels :
    (componentSubcategory p q).IsClosedUnderCokernels where
  cokernels_le := by
    rintro X ⟨f, c, hc, hf⟩
    have : Epi c.π := epi_of_isColimit_cofork hc
    exact componentSubcategory_of_epi c.π hf.2

instance componentSubcategory_containsZero [HasZeroObject C] [MonoidalPreadditive C] :
    (componentSubcategory p q).ContainsZero where
  exists_zero := by
    open ZeroObject in
    refine ⟨0, isZero_zero C, ?_, ?_⟩
    · exact IsZero.eq_of_src
        ((isZero_zero C).of_iso (λ_ (0 : C))) _ _
    · exact IsZero.eq_of_src
        ((isZero_zero C).of_iso (ρ_ (0 : C))) _ _

end Closure

section Component

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  {U : C} (R : Retract U (𝟙_ C))

omit [MonoidalPreadditive C] in
/-- The inclusion of a component of an abelian category preserves finite limits. -/
theorem component_ι_preservesFiniteLimits (p q : 𝟙_ C ⟶ 𝟙_ C) :
    PreservesFiniteLimits (componentSubcategory p q).ι :=
  ⟨fun _ => inferInstance⟩

omit [MonoidalPreadditive C] in
/-- The inclusion of a component of an abelian category preserves finite colimits. -/
theorem component_ι_preservesFiniteColimits (p q : 𝟙_ C ⟶ 𝟙_ C) :
    PreservesFiniteColimits (componentSubcategory p q).ι :=
  ⟨fun _ => inferInstance⟩

/-- Tensoring from the left in a component is left exact when it is so in the ambient
category. -/
theorem component_tensorLeft_preservesFiniteLimits
    (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) [PreservesFiniteLimits (tensorLeft X.obj)] :
    PreservesFiniteLimits (tensorLeft X) := by
  have := component_ι_preservesFiniteLimits (R.r ≫ R.i) (R.r ≫ R.i)
  have := comp_preservesFiniteLimits (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι
    (tensorLeft X.obj)
  have : PreservesFiniteLimits (tensorLeft X ⋙ ObjectProperty.ι _) :=
    preservesFiniteLimits_of_natIso (F := ObjectProperty.ι _ ⋙ tensorLeft X.obj)
      (NatIso.ofComponents fun _ => Iso.refl _)
  exact preservesFiniteLimits_of_reflects_of_preserves _ (ObjectProperty.ι _)

/-- Tensoring from the left in a component is right exact when it is so in the ambient
category. -/
theorem component_tensorLeft_preservesFiniteColimits
    (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) [PreservesFiniteColimits (tensorLeft X.obj)] :
    PreservesFiniteColimits (tensorLeft X) := by
  have := component_ι_preservesFiniteColimits (R.r ≫ R.i) (R.r ≫ R.i)
  have := comp_preservesFiniteColimits (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι
    (tensorLeft X.obj)
  have : PreservesFiniteColimits (tensorLeft X ⋙ ObjectProperty.ι _) :=
    preservesFiniteColimits_of_natIso (F := ObjectProperty.ι _ ⋙ tensorLeft X.obj)
      (NatIso.ofComponents fun _ => Iso.refl _)
  exact preservesFiniteColimits_of_reflects_of_preserves _ (ObjectProperty.ι _)

/-- Tensoring from the right in a component is left exact when it is so in the ambient
category. -/
theorem component_tensorRight_preservesFiniteLimits
    (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) [PreservesFiniteLimits (tensorRight X.obj)] :
    PreservesFiniteLimits (tensorRight X) := by
  have := component_ι_preservesFiniteLimits (R.r ≫ R.i) (R.r ≫ R.i)
  have := comp_preservesFiniteLimits (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι
    (tensorRight X.obj)
  have : PreservesFiniteLimits (tensorRight X ⋙ ObjectProperty.ι _) :=
    preservesFiniteLimits_of_natIso (F := ObjectProperty.ι _ ⋙ tensorRight X.obj)
      (NatIso.ofComponents fun _ => Iso.refl _)
  exact preservesFiniteLimits_of_reflects_of_preserves _ (ObjectProperty.ι _)

/-- Tensoring from the right in a component is right exact when it is so in the ambient
category. -/
theorem component_tensorRight_preservesFiniteColimits
    (X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) [PreservesFiniteColimits (tensorRight X.obj)] :
    PreservesFiniteColimits (tensorRight X) := by
  have := component_ι_preservesFiniteColimits (R.r ≫ R.i) (R.r ≫ R.i)
  have := comp_preservesFiniteColimits (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).ι
    (tensorRight X.obj)
  have : PreservesFiniteColimits (tensorRight X ⋙ ObjectProperty.ι _) :=
    preservesFiniteColimits_of_natIso (F := ObjectProperty.ι _ ⋙ tensorRight X.obj)
      (NatIso.ofComponents fun _ => Iso.refl _)
  exact preservesFiniteColimits_of_reflects_of_preserves _ (ObjectProperty.ι _)

variable (k : Type w) [Field k] [Linear k C]

/-- A component of a locally finite category is locally finite: it is abelian, has finite
dimensional morphism spaces, and each of its objects has finite length in it. -/
theorem isLocallyFinite_component [IsLocallyFinite k C] (p q : 𝟙_ C ⟶ 𝟙_ C) :
    IsLocallyFinite k (componentSubcategory p q).FullSubcategory where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom X Y :=
    have := IsLocallyFinite.finite_hom (k := k) X.obj Y.obj
    Module.Finite.equiv (InducedCategory.homLinearEquiv (R := k) (X := X) (Y := Y)).symm
  hasFiniteLength X := by
    have := component_ι_preservesFiniteLimits p q
    suffices ∀ Y : C, HasFiniteLength Y → ∀ hY : componentSubcategory p q Y,
        HasFiniteLength (⟨Y, hY⟩ : (componentSubcategory p q).FullSubcategory) from
      this X.obj (IsLocallyFinite.hasFiniteLength (k := k) X.obj) X.property
    intro Y hlen
    induction hlen with
    | zero Z hZ =>
      exact fun hY => HasFiniteLength.zero _ (SemisimpleAbelian.isZero_fullSubcategory _ hZ)
    | @step A B Z i π w hi hp hA hZ ih =>
      intro hB
      have hA' : componentSubcategory p q A := componentSubcategory_of_mono i hB
      obtain ⟨hp⟩ := hp
      have : Epi π := epi_of_isColimit_cofork hp
      have hZ' : componentSubcategory p q Z := componentSubcategory_of_epi π hB
      let Z' : (componentSubcategory p q).FullSubcategory := ⟨Z, hZ'⟩
      have : Simple Z' :=
        { mono_isIso_iff_nonzero := fun {W} f hf => by
            have : Mono f.hom := (componentSubcategory p q).ι.map_mono f
            rw [← isIso_iff_of_reflects_iso f (componentSubcategory p q).ι]
            exact (Simple.mono_isIso_iff_nonzero f.hom).trans
              ⟨fun h hf0 => h (by rw [hf0]; rfl), fun h hf0 => h (by ext; exact hf0)⟩ }
      refine HasFiniteLength.step (X := ⟨A, hA'⟩) (Z := Z') (ObjectProperty.homMk i)
        (ObjectProperty.homMk π) (by ext; exact w) ?_ ?_ (ih hA') inferInstance
      · exact (componentSubcategory p q).ι.mono_of_mono_map hi
      · exact ⟨isColimitOfReflects (componentSubcategory p q).ι
          ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm hp)⟩

variable [IsAlgClosed k] [IsLocallyFinite k C]
  [∀ X : C, PreservesFiniteLimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteColimits (tensorLeft X)]
  [∀ X : C, PreservesFiniteLimits (tensorRight X)]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- Remark 4.3.4 (3): for an indecomposable summand `U` of the unit object the endomorphisms
of the unit object of its component are the scalars, so that the component is a ring
category. -/
theorem bijective_algebraMap_component_unitEnd (hU : ¬ IsZero U)
    (he : ∀ e : U ⟶ U, e ≫ e = e → e = 0 ∨ e = 𝟙 U) :
    Function.Bijective (algebraMap k (End (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory))) := by
  have := isLocallyFinite_component k (R.r ≫ R.i) (R.r ≫ R.i)
  have := fun X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory =>
    component_tensorLeft_preservesFiniteLimits R X
  have := fun X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory =>
    component_tensorLeft_preservesFiniteColimits R X
  have := fun X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory =>
    component_tensorRight_preservesFiniteLimits R X
  have := fun X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory =>
    component_tensorRight_preservesFiniteColimits R X
  refine bijective_algebraMap_unitEnd k (fun h => hU ((ObjectProperty.ι _).map_isZero h)) ?_
  intro e hee
  rcases he e.hom (congrArg InducedCategory.Hom.hom hee) with h | h
  · exact Or.inl (ObjectProperty.hom_ext _ h)
  · exact Or.inr (ObjectProperty.hom_ext _ h)

variable [∀ X : C, HasRightDual X]

include k R in
omit [IsAlgClosed k] in
/-- Theorem 4.3.8 (ii): with duals, an indecomposable summand of the unit object is simple,
being the unit object of the ring category on its component. -/
theorem simple_summand_of_rightDuals (hU : ¬ IsZero U)
    (he : ∀ e : U ⟶ U, e ≫ e = e → e = 0 ∨ e = 𝟙 U) : Simple U := by
  have hloc := isLocallyFinite_component k (R.r ≫ R.i) (R.r ≫ R.i)
  have := fun X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory =>
    component_tensorLeft_preservesFiniteLimits R X
  have := fun X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory =>
    component_tensorLeft_preservesFiniteColimits R X
  have := fun X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory =>
    component_tensorRight_preservesFiniteLimits R X
  have := fun X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory =>
    component_tensorRight_preservesFiniteColimits R X
  let : ∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory, HasRightDual X := fun X =>
    { rightDual := ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩
      exact := componentExactPairing R X
        ⟨X.objᘁ, componentSubcategory_of_exactPairing_left X.obj X.objᘁ X.property⟩ }
  have : IsArtinianObject (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) :=
    ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject _).1
      (hloc.hasFiniteLength _)).1
  have h0 : ¬ IsZero (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) := fun h => hU ((ObjectProperty.ι _).map_isZero h)
  have hs : Simple (𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) := simple_unit_of_rightDuals h0 fun f hf =>
    isIso_of_ne_zero_unitEnd k (fun e hee => by
      rcases he e.hom (congrArg InducedCategory.Hom.hom hee) with h | h
      · exact Or.inl (ObjectProperty.hom_ext _ h)
      · exact Or.inr (ObjectProperty.hom_ext _ h)) hf
  exact
    { mono_isIso_iff_nonzero := fun {W} f hf => by
        let W' : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := ⟨W, componentSubcategory_of_mono f (componentSubcategory_retract R)⟩
        let f' : W' ⟶ 𝟙_ (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory := ObjectProperty.homMk f
        have : Mono f' := (componentSubcategory _ _).ι.mono_of_mono_map hf
        exact ((componentSubcategory _ _).isIso_hom_iff f').trans
          ((Simple.mono_isIso_iff_nonzero f').trans
            ⟨fun h hf0 => h (ObjectProperty.hom_ext _ hf0),
              fun h hf0 => h (congrArg InducedCategory.Hom.hom hf0)⟩) }

end Component

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]

/-- In a rigid category tensoring from the left preserves finite limits. -/
theorem tensorLeft_preservesFiniteLimits_of_rigid (X : C) :
    PreservesFiniteLimits (tensorLeft X) := by
  have := (tensorLeftAdjunction X Xᘁ).rightAdjoint_preservesLimits.{0, 0}
  exact PreservesLimitsOfSize.preservesFiniteLimits _

/-- In a rigid category tensoring from the left preserves finite colimits. -/
theorem tensorLeft_preservesFiniteColimits_of_rigid (X : C) :
    PreservesFiniteColimits (tensorLeft X) := by
  have := (tensorLeftAdjunction (ᘁX) X).leftAdjoint_preservesColimits.{0, 0}
  exact PreservesColimitsOfSize.preservesFiniteColimits _

/-- In a rigid category tensoring from the right preserves finite limits. -/
theorem tensorRight_preservesFiniteLimits_of_rigid (X : C) :
    PreservesFiniteLimits (tensorRight X) := by
  have := (tensorRightAdjunction (ᘁX) X).rightAdjoint_preservesLimits.{0, 0}
  exact PreservesLimitsOfSize.preservesFiniteLimits _

/-- In a rigid category tensoring from the right preserves finite colimits. -/
theorem tensorRight_preservesFiniteColimits_of_rigid (X : C) :
    PreservesFiniteColimits (tensorRight X) := by
  have := (tensorRightAdjunction X Xᘁ).leftAdjoint_preservesColimits.{0, 0}
  exact PreservesColimitsOfSize.preservesFiniteColimits _

end Rigid

end TensorCat

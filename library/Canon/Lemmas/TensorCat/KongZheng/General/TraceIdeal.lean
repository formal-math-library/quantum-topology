/-
In an indecomposable multitensor category every nonzero object covers the unit object.
-/
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.Column.CentralIdempotent
import Canon.Lemmas.TensorCat.FiniteLength

/-!
# The trace ideal of an object

Let `s` be an object of a rigid abelian monoidal category.  The objects covered by `s`, the
quotients of objects `c ⊗ s ⊗ c'`, have a largest one among the subobjects of the unit object, the
*trace ideal* of `s`.  It is a direct summand, and its idempotent is central.

## Main results

* `TensorCat.exists_epi_tensor_of_isIndecomposable`: in an indecomposable multitensor category the
  unit object is a quotient of `c ⊗ s ⊗ c'` for every nonzero `s` and some `c` and `c'`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

/-- The object `X` is covered by `s`: it is a quotient of some `c ⊗ s ⊗ c'`. -/
def IsCoveredBy {C : Type*} [Category C] [MonoidalCategory C] (s X : C) : Prop :=
  ∃ (c c' : C) (f : c ⊗ s ⊗ c' ⟶ X), Epi f

namespace IsCoveredBy

section Rigid

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {s X Y : C}

theorem refl (s : C) : IsCoveredBy s s :=
  ⟨𝟙_ C, 𝟙_ C, (λ_ _).hom ≫ (ρ_ s).hom, epi_comp _ _⟩

theorem of_epi (h : IsCoveredBy s X) (g : X ⟶ Y) [Epi g] : IsCoveredBy s Y := by
  obtain ⟨c, c', f, hf⟩ := h
  exact ⟨c, c', f ≫ g, epi_comp f g⟩

variable [RigidCategory C]

theorem whiskerLeft (h : IsCoveredBy s X) (Y : C) : IsCoveredBy s (Y ⊗ X) := by
  obtain ⟨c, c', f, hf⟩ := h
  have := Functor.preservesEpimorphisms_of_adjunction (tensorLeftAdjunction (ᘁY) Y)
  have : Epi (Y ◁ f) := (tensorLeft Y).map_epi f
  exact ⟨Y ⊗ c, c', (α_ Y c (s ⊗ c')).hom ≫ Y ◁ f, epi_comp _ _⟩

theorem whiskerRight (h : IsCoveredBy s X) (Y : C) : IsCoveredBy s (X ⊗ Y) := by
  obtain ⟨c, c', f, hf⟩ := h
  have := Functor.preservesEpimorphisms_of_adjunction (tensorRightAdjunction Y Yᘁ)
  have : Epi (f ▷ Y) := (tensorRight Y).map_epi f
  exact ⟨c, c' ⊗ Y, c ◁ (α_ s c' Y).inv ≫ (α_ c (s ⊗ c') Y).inv ≫ f ▷ Y, epi_comp _ _⟩

/-- The dual of an object covered by `s` is covered by `s`. -/
theorem rightDual (h : IsCoveredBy s X) : IsCoveredBy s Xᘁ := by
  have hz := ExactPairing.coevaluation_evaluation X Xᘁ
  let p : Xᘁ ⊗ X ⊗ Xᘁ ⟶ Xᘁ := (α_ _ _ _).inv ≫ ε_ X Xᘁ ▷ Xᘁ ≫ (λ_ Xᘁ).hom
  have hp : ((ρ_ Xᘁ).inv ≫ Xᘁ ◁ η_ X Xᘁ) ≫ p = 𝟙 _ := by simp [p, reassoc_of% hz]
  have : Epi p := epi_of_epi_fac hp
  exact ((h.whiskerRight Xᘁ).whiskerLeft Xᘁ).of_epi p

end Rigid

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] [HasBinaryBiproducts C] {s X Y : C}

/-- The sum of two objects covered by `s` is covered by `s`. -/
theorem biprod (hX : IsCoveredBy s X) (hY : IsCoveredBy s Y) : IsCoveredBy s (X ⊞ Y) := by
  obtain ⟨c, c', f, hf⟩ := hX
  obtain ⟨d, d', g, hg⟩ := hY
  let F : (c ⊞ d) ⊗ s ⊗ (c' ⊞ d') ⟶ X ⊞ Y :=
    biprod.lift ((biprod.fst ⊗ₘ s ◁ biprod.fst) ≫ f) ((biprod.snd ⊗ₘ s ◁ biprod.snd) ≫ g)
  have hF : (biprod.inl ⊗ₘ s ◁ biprod.inl) ≫ F = f ≫ biprod.inl := by
    ext <;> simp [F, ← MonoidalCategory.whiskerLeft_comp]
  have hF' : (biprod.inr ⊗ₘ s ◁ biprod.inr) ≫ F = g ≫ biprod.inr := by
    ext <;> simp [F, ← MonoidalCategory.whiskerLeft_comp]
  refine ⟨c ⊞ d, c' ⊞ d', F, Preadditive.epi_of_cancel_zero _ fun t ht => ?_⟩
  apply biprod.hom_ext'
  · rw [← cancel_epi f, ← Category.assoc, ← hF, Category.assoc, ht]
    simp
  · rw [← cancel_epi g, ← Category.assoc, ← hF', Category.assoc, ht]
    simp

end IsCoveredBy

namespace TraceIdeal

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

/-- Among the subobjects of a Noetherian object that are covered by `s` there is a largest one. -/
theorem exists_largest_isCoveredBy (s X : C) [IsNoetherianObject X] :
    ∃ (J : C) (i : J ⟶ X), Mono i ∧ IsCoveredBy s J ∧
      ∀ (Y : C) (f : Y ⟶ X), IsCoveredBy s Y → ∃ t : Y ⟶ J, t ≫ i = f := by
  have hbot : IsCoveredBy s ((⊥ : Subobject X) : C) :=
    have h : IsZero ((⊥ : Subobject X) : C) :=
      (isZero_zero C).of_iso Subobject.botCoeIsoZero
    ⟨𝟙_ C, 𝟙_ C, 0, ⟨fun _ _ _ => h.eq_of_src _ _⟩⟩
  obtain ⟨S, hS, hmax⟩ : ∃ S : Subobject X, IsCoveredBy s (S : C) ∧
      ∀ T : Subobject X, IsCoveredBy s (T : C) → ¬ S < T :=
    (wellFounded_gt (α := Subobject X)).has_min {S | IsCoveredBy s (S : C)} ⟨⊥, hbot⟩
  refine ⟨S, S.arrow, inferInstance, hS, fun Y f hY => ?_⟩
  let T : Subobject X := Subobject.mk (image.ι (biprod.desc S.arrow f))
  have hT : IsCoveredBy s (T : C) := by
    have h := (hS.biprod hY).of_epi (factorThruImage (biprod.desc S.arrow f))
    exact h.of_epi (Subobject.underlyingIso _).inv
  have hST : S ≤ T := Subobject.le_mk_of_comm
    (biprod.inl ≫ factorThruImage (biprod.desc S.arrow f)) (by simp)
  have hTS : T ≤ S := by
    by_contra h
    exact hmax T hT (lt_of_le_not_ge hST h)
  refine ⟨biprod.inr ≫ factorThruImage (biprod.desc S.arrow f) ≫
    (Subobject.underlyingIso _).inv ≫ Subobject.ofLE T S hTS, ?_⟩
  simp [T]

end Abelian

section Ideal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {s J : C}
  {i : J ⟶ 𝟙_ C} (hi : ∀ (X : C) (f : X ⟶ 𝟙_ C), IsCoveredBy s X → ∃ t : X ⟶ J, t ≫ i = f)

include hi

/-- A morphism from an object covered by `s` to `X` factors through `J ⊗ X`. -/
theorem exists_factor_left {G X : C} (hG : IsCoveredBy s G) (f : G ⟶ X) :
    ∃ t : G ⟶ J ⊗ X, t ≫ i ▷ X ≫ (λ_ X).hom = f := by
  obtain ⟨t, ht⟩ := hi _ ((tensorRightHomEquiv G (ᘁX : C) X (𝟙_ C)).symm (f ≫ (λ_ X).inv))
    (hG.whiskerRight _)
  refine ⟨tensorRightHomEquiv G (ᘁX : C) X J t, ?_⟩
  rw [← Category.assoc, ← tensorRightHomEquiv_naturality, ht]
  simp

/-- A morphism from an object covered by `s` to `X` factors through `X ⊗ J`. -/
theorem exists_factor_right {G X : C} (hG : IsCoveredBy s G) (f : G ⟶ X) :
    ∃ t : G ⟶ X ⊗ J, t ≫ X ◁ i ≫ (ρ_ X).hom = f := by
  obtain ⟨t, ht⟩ := hi _ ((tensorLeftHomEquiv G X Xᘁ (𝟙_ C)).symm (f ≫ (ρ_ X).inv))
    (hG.whiskerLeft _)
  refine ⟨tensorLeftHomEquiv G X Xᘁ J t, ?_⟩
  rw [← Category.assoc, ← tensorLeftHomEquiv_naturality, ht]
  simp

/-- The trace ideal is a direct summand of the unit object. -/
theorem exists_retraction [Mono i] (hJ : IsCoveredBy s J) : ∃ r : 𝟙_ C ⟶ J, i ≫ r = 𝟙 J := by
  obtain ⟨t, ht⟩ := exists_factor_right hi hJ.rightDual (𝟙 Jᘁ)
  obtain ⟨e, he⟩ := hi _ (ε_ J Jᘁ) (hJ.whiskerLeft Jᘁ)
  refine ⟨η_ J Jᘁ ≫ i ▷ Jᘁ ≫ (λ_ Jᘁ).hom ≫ t ≫ e, ?_⟩
  have hJJ : J ◁ i ≫ (ρ_ J).hom = i ▷ J ≫ (λ_ J).hom := by
    rw [← cancel_mono i, Category.assoc, Category.assoc, ← rightUnitor_naturality,
      ← leftUnitor_naturality, whisker_exchange_assoc, unitors_equal]
  -- evaluating after inserting a copy of `J` forgets the copy
  have h1 : t ▷ J ≫ ε_ J Jᘁ ▷ J ≫ (λ_ J).hom ≫ i = ε_ J Jᘁ := by
    calc t ▷ J ≫ ε_ J Jᘁ ▷ J ≫ (λ_ J).hom ≫ i
        = t ▷ J ≫ (Jᘁ ⊗ J) ◁ i ≫ (ρ_ (Jᘁ ⊗ J)).hom ≫ ε_ J Jᘁ := by
          rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
            rightUnitor_naturality]
      _ = t ▷ J ≫ (α_ Jᘁ J J).hom ≫ Jᘁ ◁ (J ◁ i ≫ (ρ_ J).hom) ≫ ε_ J Jᘁ := by monoidal
      _ = (t ≫ Jᘁ ◁ i ≫ (ρ_ Jᘁ).hom) ▷ J ≫ ε_ J Jᘁ := by
          rw [hJJ]
          monoidal
      _ = ε_ J Jᘁ := by rw [ht, id_whiskerRight, Category.id_comp]
  rw [← cancel_mono i]
  simp only [Category.assoc, he, Category.id_comp]
  let w : 𝟙_ C ⟶ 𝟙_ C := η_ J Jᘁ ≫ i ▷ Jᘁ ≫ (λ_ Jᘁ).hom ≫ t ≫ ε_ J Jᘁ
  calc i ≫ w = unitLeftMul w J ≫ i := by
        rw [unitLeftMul_naturality]
        simp [unitLeftMul, unitors_equal, unitors_inv_equal]
    _ = (λ_ J).inv ≫ η_ J Jᘁ ▷ J ≫ (i ▷ Jᘁ ≫ (λ_ Jᘁ).hom) ▷ J ≫
          t ▷ J ≫ ε_ J Jᘁ ▷ J ≫ (λ_ J).hom ≫ i := by simp [unitLeftMul, w]
    _ = (λ_ J).inv ≫ η_ J Jᘁ ▷ J ≫ (α_ J Jᘁ J).hom ≫ i ▷ (Jᘁ ⊗ J) ≫
          (λ_ (Jᘁ ⊗ J)).hom ≫ ε_ J Jᘁ := by
        rw [h1]
        monoidal
    _ = (λ_ J).inv ≫ (η_ J Jᘁ ▷ J ≫ (α_ J Jᘁ J).hom ≫ J ◁ ε_ J Jᘁ) ≫ (ρ_ J).hom ≫ i := by
        rw [← leftUnitor_naturality, ← whisker_exchange_assoc, unitors_equal,
          rightUnitor_naturality]
        simp only [Category.assoc]
    _ = i := by rw [ExactPairing.evaluation_coevaluation]; simp

/-- The idempotent of the trace ideal is central. -/
theorem isCentralUnitEnd_of_retraction (hJ : IsCoveredBy s J) {r : 𝟙_ C ⟶ J}
    (hr : i ≫ r = 𝟙 J) : IsCentralUnitEnd (r ≫ i) := by
  have hl : ∀ {G : C}, IsCoveredBy s G → unitLeftMul (r ≫ i) G = 𝟙 G := fun {G} hG => by
    obtain ⟨t, ht⟩ := exists_factor_left hi hG (𝟙 G)
    rw [← Category.id_comp (unitLeftMul _ G), ← ht]
    simp only [unitLeftMul, Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
      reassoc_of% hr]
  have hr' : ∀ {G : C}, IsCoveredBy s G → unitRightMul (r ≫ i) G = 𝟙 G := fun {G} hG => by
    obtain ⟨t, ht⟩ := exists_factor_right hi hG (𝟙 G)
    rw [← Category.id_comp (unitRightMul _ G), ← ht]
    simp only [unitRightMul, Category.assoc, Iso.hom_inv_id_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% hr]
  intro X
  have h1 : unitLeftMul (r ≫ i) X ≫ unitRightMul (r ≫ i) X = unitLeftMul (r ≫ i) X := by
    have h : unitLeftMul (r ≫ i) X = ((λ_ X).inv ≫ r ▷ X) ≫ i ▷ X ≫ (λ_ X).hom := by
      simp [unitLeftMul]
    rw [h, Category.assoc, ← unitRightMul_naturality, hr' (hJ.whiskerRight X), Category.id_comp]
  have h2 : unitRightMul (r ≫ i) X ≫ unitLeftMul (r ≫ i) X = unitRightMul (r ≫ i) X := by
    have h : unitRightMul (r ≫ i) X = ((ρ_ X).inv ≫ X ◁ r) ≫ X ◁ i ≫ (ρ_ X).hom := by
      simp [unitRightMul]
    rw [h, Category.assoc, ← unitLeftMul_naturality, hl (hJ.whiskerLeft X), Category.id_comp]
  rw [← h1, ← unitRightMul_naturality, h2]

end Ideal

end TraceIdeal

open TraceIdeal in
/-- **The unit object is covered by every nonzero object** of an indecomposable multitensor
category. -/
theorem exists_epi_tensor_of_isIndecomposable (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsMultitensor k C]
    (hC : MonoidalCategory.IsIndecomposable C) (s : C) (hs : ¬ IsZero s) :
    ∃ (c c' : C) (f : c ⊗ s ⊗ c' ⟶ 𝟙_ C), Epi f := by
  let := IsLocallyFinite.toAbelian k C
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject (𝟙_ C)).1
    (IsLocallyFinite.hasFiniteLength (k := k) _)).2
  obtain ⟨J, i, hi, hJ, hmax⟩ := exists_largest_isCoveredBy s (𝟙_ C)
  obtain ⟨r, hr⟩ := exists_retraction hmax hJ
  have hrr : (r ≫ i) ≫ r ≫ i = r ≫ i := by simp [reassoc_of% hr]
  rcases CentralSummand.eq_zero_or_eq_id_of_isIndecomposable hC hrr
    (isCentralUnitEnd_of_retraction hmax hJ hr) with h | h
  · refine absurd ?_ hs
    obtain ⟨t, ht⟩ := hmax _ (ε_ s sᘁ) ((IsCoveredBy.refl s).whiskerLeft sᘁ)
    have hε : ε_ s sᘁ = 0 := by
      rw [← ht, ← Category.id_comp i, ← hr, Category.assoc, h, comp_zero, comp_zero]
    have hz := ExactPairing.evaluation_coevaluation s sᘁ
    rw [hε, MonoidalPreadditive.whiskerLeft_zero, comp_zero, comp_zero] at hz
    rw [IsZero.iff_id_eq_zero, ← cancel_epi (λ_ s).hom, ← cancel_mono (ρ_ s).inv]
    simp [← hz]
  · have : Epi i := epi_of_epi_fac h
    exact hJ.of_epi i

end TensorCat

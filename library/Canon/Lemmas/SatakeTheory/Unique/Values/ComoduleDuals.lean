import Canon.Lemmas.ClassicalLanglands.Representation.RegularRepresentation
import Canon.Lemmas.SatakeTheory.Unique.Values.UnitSummands
import Canon.Lemmas.SemisimpleAbelian.Fusion

/-!
# Irreducible representations and their duals

When the finite-dimensional comodules over a Hopf algebra are semisimple, the unit is a summand of
the tensor product of an irreducible comodule `V` and its dual, by the only map from the unit up to
a factor.  An additive functor is full and faithful on maps to the unit when it is so on those from
irreducible comodules.

## Main results

* `SatakeTheory.exists_simple_retract`
* `SatakeTheory.exists_unit_retract`
* `SatakeTheory.exists_eq_comp_of_simple_comod`
* `SatakeTheory.bijective_map_to_unit`
-/

universe u

open CategoryTheory Limits MonoidalCategory

namespace SatakeTheory

/-- A functor that keeps a coproduct is bijective on the maps from it as soon as it is so on the
maps from the terms. -/
theorem bijective_map_of_isColimit {C 𝒟 ι : Type*} [Category* C] [Category* 𝒟] (T : C ⥤ 𝒟)
    {S : ι → C} {V W : C} {m : ∀ j, S j ⟶ V} (hm : IsColimit (Cofan.mk V m))
    [PreservesColimit (Discrete.functor S) T]
    (h : ∀ j, Function.Bijective (T.map : (S j ⟶ W) → (T.obj (S j) ⟶ T.obj W))) :
    Function.Bijective (T.map : (V ⟶ W) → (T.obj V ⟶ T.obj W)) := by
  have hT := isColimitOfPreserves T hm
  refine ⟨fun f g hfg => hm.hom_ext fun ⟨j⟩ => (h j).1 ?_, fun φ => ?_⟩
  · simp [hfg]
  · choose f hf using fun j => (h j).2 (T.map (m j) ≫ φ)
    refine ⟨hm.desc (Cofan.mk W f), hT.hom_ext fun ⟨j⟩ => ?_⟩
    exact (T.map_comp _ _).symm.trans ((congrArg T.map (hm.fac (Cofan.mk W f) ⟨j⟩)).trans (hf j))

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Injective endomorphisms of a representation are isomorphisms. -/
theorem isIso_of_mono_end {W : FDComod.{u, u} k A} (g : W ⟶ W) [Mono g] : IsIso g := by
  have : FiniteDimensional k (W ⟶ W) := inferInstanceAs (Module.Finite k (FDComod.homSubmodule W W))
  obtain ⟨r, hr⟩ := LinearMap.surjective_of_injective (f := Linear.rightComp k W g)
    (fun a b h => (cancel_mono g).1 h) (𝟙 W)
  have := IsSplitEpi.mk' ⟨r, hr⟩
  exact isIso_of_mono_of_isSplitEpi g

/-- Maps from the unit to the tensor product of an irreducible representation and its dual are
unique up to a factor. -/
theorem exists_eq_comp_of_simple_comod [IsAlgClosed k] {V : FDComod.{u, u} k A} [Simple V]
    [HasRightDual V] (f g : 𝟙_ (FDComod k A) ⟶ V ⊗ (Vᘁ : FDComod.{u, u} k A)) (hf : f ≠ 0) :
    ∃ t : 𝟙_ (FDComod k A) ⟶ 𝟙_ _, g = t ≫ f := by
  have : FiniteDimensional k (V ⟶ V) := inferInstanceAs (Module.Finite k (FDComod.homSubmodule V V))
  refine exists_eq_comp_of_simple (k := k) (fun f g hf => ?_) hf
  obtain ⟨a, rfl⟩ := endomorphism_simple_eq_smul_id k f
  obtain ⟨b, rfl⟩ := endomorphism_simple_eq_smul_id k g
  have ha : a ≠ 0 := fun h => hf (by rw [h, zero_smul])
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ _ ha]⟩

variable (hA : TensorCat.IsSemisimple (FDComod.{u, u} k A)) {V : FDComod.{u, u} k A}

include hA

/-- Semisimple representations have simple summands. -/
theorem exists_simple_retract (hV : ¬ IsZero V) :
    ∃ (U : FDComod.{u, u} k A) (i : U ⟶ V) (r : V ⟶ U), Simple U ∧ i ≫ r = 𝟙 U := by
  obtain ⟨n, U, b, hU, ⟨hb⟩, ⟨e⟩⟩ := TensorCat.IsSemisimple.isSemisimpleObject V
  obtain _ | n := n
  · exact absurd (((IsZero.iff_id_eq_zero _).2
      (hb.isLimit.hom_ext fun j => j.as.elim0)).of_iso e) hV
  · exact ⟨U 0, b.ι 0 ≫ e.inv, e.hom ≫ b.π 0, hU 0, by simp⟩

/-- **The unit is a retract** of the tensor product of an irreducible representation and its
dual. -/
theorem exists_unit_retract [Simple V] [HasRightDual V] :
    ∃ (i : 𝟙_ (FDComod k A) ⟶ V ⊗ (Vᘁ : FDComod.{u, u} k A))
      (r : V ⊗ (Vᘁ : FDComod.{u, u} k A) ⟶ 𝟙_ _), i ≫ r = 𝟙 _ := by
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have h : η_ V (Vᘁ : FDComod.{u, u} k A) ≠ 0 := fun h => Simple.not_isZero V (by
    have := ExactPairing.evaluation_coevaluation V (Vᘁ : FDComod.{u, u} k A)
    rw [h] at this
    simp only [MonoidalPreadditive.zero_whiskerRight, zero_comp] at this
    rw [IsZero.iff_id_eq_zero]
    simpa using congr((λ_ V).inv ≫ $this ≫ (ρ_ V).hom).symm)
  have := mono_of_nonzero_from_simple h
  obtain ⟨g, hg⟩ := SemisimpleAbelian.exists_regular_of_isSemisimple k
    (η_ V (Vᘁ : FDComod.{u, u} k A))
  exact ⟨_, g, (cancel_mono (η_ V (Vᘁ : FDComod.{u, u} k A))).1 (by
    rw [Category.assoc, hg, Category.id_comp])⟩

/-- The dual of an irreducible representation is irreducible. -/
theorem simple_rightDual [IsAlgClosed k] [Simple V] [HasRightDual V] :
    Simple (Vᘁ : FDComod.{u, u} k A) := by
  have hη {W : FDComod.{u, u} k A} {f g : (Vᘁ : FDComod.{u, u} k A) ⟶ W}
      (h : η_ V (Vᘁ : FDComod.{u, u} k A) ≫ V ◁ f = η_ V (Vᘁ : FDComod.{u, u} k A) ≫ V ◁ g) :
      f = g := by
    have := congrArg (tensorLeftHomEquiv (𝟙_ _) V (Vᘁ : FDComod.{u, u} k A) W).symm h
    simpa [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft] using this
  obtain ⟨j, q, hjq⟩ := exists_unit_retract hA (V := V)
  obtain ⟨U, i, r, hU, hir⟩ := exists_simple_retract hA (V := (Vᘁ : FDComod.{u, u} k A)) fun h =>
    Simple.not_isZero (𝟙_ (FDComod.{u, u} k A)) ((IsZero.iff_id_eq_zero _).2 (by
      rw [← hjq, ((tensorLeft V).map_isZero h).eq_of_tgt j 0, zero_comp]))
  have hr : η_ V (Vᘁ : FDComod.{u, u} k A) ≫ V ◁ (r ≫ i) ≠ 0 := fun h => Simple.not_isZero U
    ((IsZero.iff_id_eq_zero U).2 (by
      have h₀ : r ≫ i = 0 := hη (by simpa using h)
      simpa [hir] using congr(i ≫ $h₀ ≫ r)))
  obtain ⟨t, ht⟩ := exists_eq_comp_of_simple_comod _ (η_ V (Vᘁ : FDComod.{u, u} k A)) hr
  have h₁ : r ≫ i = 𝟙 _ := hη (by
    have := congr($ht ≫ V ◁ (r ≫ i))
    simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, reassoc_of% hir] at this
    rw [this, MonoidalCategory.whiskerLeft_id, Category.comp_id]
    simpa using ht.symm)
  exact Simple.of_iso ⟨r, i, h₁, hir⟩

/-- **Maps to the unit** of a functor on semisimple representations. -/
theorem bijective_map_to_unit {𝒟 : Type*} [Category* 𝒟] (T : FDComod.{u, u} k A ⥤ 𝒟)
    [PreservesFiniteCoproducts T]
    (h : Function.Bijective (T.map : (𝟙_ _ ⟶ 𝟙_ _) → (T.obj (𝟙_ _) ⟶ T.obj (𝟙_ _))))
    (h' : ∀ V : FDComod.{u, u} k A, Simple V → IsEmpty (V ≅ 𝟙_ _) →
      Subsingleton (T.obj V ⟶ T.obj (𝟙_ _))) (V : FDComod.{u, u} k A) :
    Function.Bijective (T.map : (V ⟶ 𝟙_ _) → (T.obj V ⟶ T.obj (𝟙_ _))) := by
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hA.isSemisimpleObject V
  have hc : IsColimit (Cofan.mk V fun j => b.ι j ≫ e.inv) :=
    hb.isColimit.ofIsoColimit (Cofan.ext e.symm fun _ => rfl)
  refine bijective_map_of_isColimit T hc fun j => ?_
  have := hS j
  by_cases hj : Nonempty (S j ≅ 𝟙_ (FDComod.{u, u} k A))
  · obtain ⟨i⟩ := hj
    refine ⟨fun f g hfg => (cancel_epi i.inv).1 (h.1 ?_), fun φ => ?_⟩
    · simp [hfg]
    · obtain ⟨f, hf⟩ := h.2 (T.map i.inv ≫ φ)
      exact ⟨i.hom ≫ f, by simp [hf, ← T.map_comp_assoc]⟩
  · have := not_nonempty_iff.1 hj
    have := h' (S j) (hS j) this
    have h₀ (f : S j ⟶ 𝟙_ (FDComod.{u, u} k A)) : f = 0 := by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hj ⟨asIso f⟩
    exact ⟨fun f g _ => (h₀ f).trans (h₀ g).symm, fun φ => ⟨0, Subsingleton.elim _ _⟩⟩

end SatakeTheory

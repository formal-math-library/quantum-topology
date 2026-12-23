import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Simple
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-!
# Subobjects seen through the lowest cohomology

The lowest cohomology of an object of a derived category maps to it, and maps out of it to a simple
object detect isomorphisms.  Let two categories map to a third, one of them a derived category, so
that morphisms out of certain objects are the same on either side.  Then a monomorphism in the
first to the counterpart of a simple object is an isomorphism as soon as its source has a
counterpart with lowest cohomology in the degree of the simple object.

## Main results

* `SatakeTheory.exists_lowestCohomology`: the lowest cohomology as a subobject.
* `SatakeTheory.subsingleton_hom_of_counterparts`: orthogonality of counterparts.
* `SatakeTheory.exists_mono_of_counterparts`: the lowest cohomology of a subobject.
* `SatakeTheory.isIso_of_counterparts`: monomorphisms to counterparts of simple objects.
-/

open CategoryTheory Limits Triangulated DerivedCategory

universe w v u

noncomputable section

namespace SatakeTheory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- **The lowest cohomology is a subobject**: placed in its degree it maps to the object, and no
map from an object in lower degrees becomes zero there. -/
theorem exists_lowestCohomology (K : DerivedCategory A) (d : ℤ) [K.IsGE d] :
    ∃ (H : A) (τ : (singleFunctor A d).obj H ⟶ K),
      Nonempty (H ≅ (homologyFunctor A d).obj K) ∧
      ∀ {Y : DerivedCategory A} [Y.IsLE d] (g : Y ⟶ (singleFunctor A d).obj H),
        g ≫ τ = 0 → g = 0 := by
  let t : TStructure (DerivedCategory A) := TStructure.t
  have : t.IsGE ((t.truncLE d).obj K) d := inferInstance
  have : ((t.truncLE d).obj K).IsGE d := this
  have : ((t.truncLE d).obj K).IsLE d := inferInstanceAs (t.IsLE _ d)
  obtain ⟨H, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE ((t.truncLE d).obj K) d
  refine ⟨H, e.inv ≫ (t.truncLEι d).app K,
    ⟨((singleFunctorCompHomologyFunctorIso A d).app H).symm ≪≫
      (homologyFunctor A d).mapIso e.symm ≪≫ ?_⟩, fun {Y} _ g hg => ?_⟩
  · have hT := t.triangleLTGE_distinguished (d + 1) K
    have hz : ∀ n < d + 1, IsZero ((homologyFunctor A n).obj ((t.truncGE (d + 1)).obj K)) :=
      (isGE_iff _ _).1 (inferInstanceAs (t.IsGE ((t.truncGE (d + 1)).obj K) (d + 1)))
    have : Epi ((homologyFunctor A d).map ((t.truncLEι d).app K)) :=
      (HomologySequence.epi_homologyMap_mor₁_iff _ hT d).2 ((hz d (by lia)).eq_of_tgt _ _)
    have : Mono ((homologyFunctor A d).map ((t.truncLEι d).app K)) :=
      (HomologySequence.mono_homologyMap_mor₁_iff _ hT (d - 1) d (by lia)).2
        ((hz (d - 1) (by lia)).eq_of_src _ _)
    have : IsIso ((homologyFunctor A d).map ((t.truncLEι d).app K)) := isIso_of_mono_of_epi _
    exact asIso ((homologyFunctor A d).map ((t.truncLEι d).app K))
  · have : t.IsLE Y (d + 1 - 1) := by
      rw [add_sub_cancel_right]
      exact ‹Y.IsLE d›
    have h : g ≫ e.inv = 0 := t.to_truncLT_obj_ext (n := d + 1)
      ((Category.assoc _ _ _).trans (hg.trans zero_comp.symm))
    exact (cancel_mono e.inv).1 (h.trans zero_comp.symm)

variable {D : Type*} [Category* D] {Q : Type*} [Category* Q]
  (U : D ⥤ Q) (V : DerivedCategory A ⥤ Q)

/-- **Counterparts of objects in lower and in higher degrees are orthogonal.** -/
theorem subsingleton_hom_of_counterparts {F N : D} {K L : DerivedCategory A} (d : ℤ) [K.IsLE d]
    [L.IsGE (d + 1)] (eF : U.obj F ≅ V.obj K) (eN : U.obj N ≅ V.obj L)
    (hU : Function.Injective (U.map : (F ⟶ N) → _))
    (hV : Function.Surjective (V.map : (K ⟶ L) → _)) : Subsingleton (F ⟶ N) := by
  refine ⟨fun f g => hU ?_⟩
  obtain ⟨f', hf⟩ := hV (eF.inv ≫ U.map f ≫ eN.hom)
  obtain ⟨g', hg⟩ := hV (eF.inv ≫ U.map g ≫ eN.hom)
  have h : f' = g' := (TStructure.t.zero_of_isLE_of_isGE f' d (d + 1) (by lia) ‹_› ‹_›).trans
    (TStructure.t.zero_of_isLE_of_isGE g' d (d + 1) (by lia) ‹_› ‹_›).symm
  rw [← cancel_epi eF.inv, ← cancel_mono eN.hom, Category.assoc, Category.assoc, ← hf, ← hg, h]

section Subobjects

variable {R P : ObjectProperty D} (hPR : P ≤ R) {S : ObjectProperty A} {d : ℤ}
  (hS : ∀ {X Y : A} (i : X ⟶ Y) [Mono i], S Y → S X)
  (hU : ∀ N N', P N → R N' → Function.Bijective (U.map : (N ⟶ N') → _))
  (hV : ∀ H L, S H → Function.Bijective (V.map : ((singleFunctor A d).obj H ⟶ L) → _))
  (hP : ∀ H, S H → ∃ N, P N ∧ Nonempty (U.obj N ≅ V.obj ((singleFunctor A d).obj H)))
  {F m : D} (hF : R F) (hm : R m) (f : m ⟶ F)
  (hf : ∀ w, R w → Function.Injective fun g : w ⟶ m => g ≫ f) {M : A}
  (eF : U.obj F ≅ V.obj ((singleFunctor A d).obj M)) {K : DerivedCategory A} [K.IsGE d]
  (em : U.obj m ≅ V.obj K) (hSK : S ((homologyFunctor A d).obj K))

include hPR hS hU hV hP hF hm hf eF em hSK

/-- **The lowest cohomology of a subobject is a subobject**, and comes from a map to it. -/
theorem exists_mono_of_counterparts : ∃ (H : A) (φ : H ⟶ M) (N : D) (a : N ⟶ m)
    (eN : U.obj N ≅ V.obj ((singleFunctor A d).obj H)),
      Nonempty (H ≅ (homologyFunctor A d).obj K) ∧ Mono φ ∧ P N ∧
      U.map (a ≫ f) = eN.hom ≫ V.map ((singleFunctor A d).map φ) ≫ eF.inv := by
  obtain ⟨H, τ, ⟨eH⟩, hτ⟩ := exists_lowestCohomology K d
  have hSH : S H := hS eH.hom hSK
  obtain ⟨N, hN, ⟨eN⟩⟩ := hP H hSH
  obtain ⟨a, ha⟩ := (hU N m hN hm).2 (eN.hom ≫ V.map τ ≫ em.inv)
  obtain ⟨φ', hφ'⟩ := (hV H _ hSH).2 (eN.inv ≫ U.map (a ≫ f) ≫ eF.hom)
  obtain ⟨φ, rfl⟩ := (singleFunctor A d).map_surjective φ'
  have hUf : U.map (a ≫ f) = eN.hom ≫ V.map ((singleFunctor A d).map φ) ≫ eF.inv := by
    simp [hφ']
  refine ⟨H, φ, N, a, eN, ⟨eH⟩, ?_, hN, hUf⟩
  obtain ⟨N', hN', ⟨e'⟩⟩ := hP _ (hS (kernel.ι φ) hSH)
  obtain ⟨b, hb⟩ := (hU N' N hN' (hPR _ hN)).2
    (e'.hom ≫ V.map ((singleFunctor A d).map (kernel.ι φ)) ≫ eN.inv)
  obtain ⟨c, hc⟩ := (hU N' N hN' (hPR _ hN)).2
    (e'.hom ≫ V.map ((singleFunctor A d).map 0) ≫ eN.inv)
  have h₁ : b ≫ a = c ≫ a := hf _ (hPR _ hN') ((hU N' F hN' hF).1 (by
    simp only [Category.assoc]
    rw [U.map_comp, U.map_comp c, hUf, hb, hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← V.map_comp_assoc, ← Functor.map_comp]
    rw [kernel.condition, zero_comp]))
  have h₂ := congrArg U.map h₁
  rw [U.map_comp, U.map_comp, ha, hb, hc] at h₂
  simp only [Category.assoc, Iso.inv_hom_id_assoc, cancel_epi, ← V.map_comp_assoc,
    cancel_mono] at h₂
  have h₃ := (hV _ _ (hS (kernel.ι φ) hSH)).1 h₂
  rw [Functor.map_zero, zero_comp] at h₃
  exact Preadditive.mono_of_kernel_zero ((singleFunctor A d).map_injective
    ((hτ _ h₃).trans (Functor.map_zero _ _ _).symm))

/-- **A monomorphism to the counterpart of a simple object is an isomorphism** when its source has
a counterpart with lowest cohomology in the degree of the simple object. -/
theorem isIso_of_counterparts (hF' : P F) [Simple M]
    (hK : ¬ IsZero ((homologyFunctor A d).obj K)) : IsIso f := by
  obtain ⟨H, φ, N, a, eN, ⟨eH⟩, hφ, hN, ha⟩ :=
    exists_mono_of_counterparts U V hPR hS hU hV hP hF hm f hf eF em hSK
  have hφ0 : φ ≠ 0 := fun h => hK (IsZero.of_iso ((IsZero.iff_id_eq_zero H).2
    ((cancel_mono φ).1 (by rw [h, comp_zero, comp_zero]))) eH.symm)
  have : IsIso φ := isIso_of_mono_of_nonzero hφ0
  obtain ⟨s, hs⟩ := (hU F N hF' (hPR _ hN)).2
    (eF.hom ≫ V.map ((singleFunctor A d).map (inv φ)) ≫ eN.inv)
  have hsf : (s ≫ a) ≫ f = 𝟙 F := (hU F F hF' hF).1 (by
    rw [Category.assoc, U.map_comp, ha, hs]
    simp)
  exact ⟨s ≫ a, hf m hm (by
    change (f ≫ s ≫ a) ≫ f = 𝟙 m ≫ f
    rw [Category.assoc, hsf, Category.comp_id, Category.id_comp]), hsf⟩

end Subobjects

end SatakeTheory

end

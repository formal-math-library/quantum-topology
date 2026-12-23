import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.InfinityCat.SegalFibrationHomotopy
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.FibreFinal
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.TransportedFinal
import Mathlib.CategoryTheory.Retract

/-!
# Final arrows from direct summands in the fibres

Let `F` and `T` be maps over the nerve of a category.  If `z` is a direct summand of `x` and `T z`
is a value of `F`, then the arrow from this value to `T x` is final over an object as soon as this
holds in the homotopy categories of the fibres.

## Main results

* `SatakeTheory.exists_retract_of_isFibreModel`: direct summands in the fibres.
* `SatakeTheory.isFinalFrom_of_fibre`: final arrows from direct summands.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory

/-- Direct summands over an identity come from a model of the fibre. -/
theorem exists_retract_of_isFibreModel {𝒮 𝒳 A : Type*} [Category* 𝒮] [Category* 𝒳] [Category* A]
    {π : 𝒳 ⥤ 𝒮} {R : 𝒮} {ι : A ⥤ 𝒳} (h : π.IsFibreModel R ι) {x y : A}
    (s : Retract (ι.obj x) (ι.obj y)) (hi : π.IsHomLift (𝟙 R) s.i) (hr : π.IsHomLift (𝟙 R) s.r) :
    ∃ s₀ : Retract x y, ι.map s₀.i = s.i := by
  obtain ⟨i, hi⟩ := h.exists_map_eq s.i hi
  obtain ⟨r, hr⟩ := h.exists_map_eq s.r hr
  exact ⟨⟨i, r, h.map_injective (by simp [hi, hr])⟩, hi⟩

variable {D : Type u} [Category.{v} D] {L M N : SSet.{max u v}} {p' : L ⟶ nerve D}
  {p : M ⟶ nerve D} {q : N ⟶ nerve D} {F : M ⟶ N} {T : L ⟶ N} (hF : F ≫ q = p) (hT : T ≫ q = p')
  [InnerFibration p'] [InnerFibration p] [InnerFibration q]

/-- The values of a map over a nerve at the objects of a fibre. -/
def fibreHoMapIso (a : D) :
    fibreHo p a ⋙ mapHo F ≅ mapHo (fibreMap F hF (nerveEquiv.symm a)) ⋙ fibreHo q a :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} g => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective y
    have : Quasicategory (fibreQCat p a).obj := (fibreQCat p a).property
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq g
    exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- **Final arrows from a direct summand**, from those in the fibre. -/
theorem isFinalFrom_of_fibre {a : D} {z x : (fibreQCat p' a).obj _⦋0⦌}
    (h : ∀ (s : Retract (HomotopyCategory.mk (V := (truncation 2).obj (fibreQCat p' a).obj) z)
      (HomotopyCategory.mk x)) {b} (η : (mapHo (fibreMap F hF (nerveEquiv.symm a))).obj b ≅
        (mapHo (fibreMap T hT (nerveEquiv.symm a))).obj (HomotopyCategory.mk z)) c,
      Function.Bijective fun ψ : c ⟶ b => (mapHo (fibreMap F hF (nerveEquiv.symm a))).map ψ ≫
        η.hom ≫ (mapHo (fibreMap T hT (nerveEquiv.symm a))).map s.i)
    (s : Retract (HomotopyCategory.mk (V := (truncation 2).obj L) z.1) (HomotopyCategory.mk x.1))
    (hi : (indexFunctor p').IsHomLift (𝟙 a) s.i) (hr : (indexFunctor p').IsHomLift (𝟙 a) s.r)
    {b : ((truncation 2).obj M).HomotopyCategory}
    (η : (mapHo F).obj b ≅ (mapHo T).obj (HomotopyCategory.mk z.1))
    (hη : (indexFunctor q).IsHomLift (𝟙 a) η.hom) :
    IsFinalFrom (indexFunctor p) (indexFunctor q) (mapHo F) a (η.hom ≫ (mapHo T).map s.i) := by
  have hFq : mapHo F ⋙ indexFunctor q = indexFunctor p := by rw [mapHo_comp_indexFunctor, hF]
  obtain ⟨b, rfl⟩ := (isFibreModel_fibreHo (p := p) a).exists_obj_eq b
    ((congrArg (fun G : _ ⥤ D => G.obj b) hFq).symm.trans
      (IsHomLift.domain_eq (indexFunctor q) (𝟙 a) η.hom))
  obtain ⟨s₀, hs⟩ := exists_retract_of_isFibreModel (isFibreModel_fibreHo (p := p') a)
    (x := HomotopyCategory.mk z) (y := HomotopyCategory.mk x) s hi hr
  obtain ⟨η₀, hη₀⟩ := exists_iso_of_isFibreModel (isFibreModel_fibreHo (p := q) a)
    (x := (mapHo (fibreMap F hF (nerveEquiv.symm a))).obj b)
    (y := (mapHo (fibreMap T hT (nerveEquiv.symm a))).obj (HomotopyCategory.mk z)) η hη
  have e : η.hom ≫ (mapHo T).map s.i = (fibreHoMapIso hF a).hom.app b ≫ (fibreHo q a).map
      (η₀.hom ≫ (mapHo (fibreMap T hT (nerveEquiv.symm a))).map s₀.i) := by
    have h₁ := (fibreHo q a).map_comp η₀.hom ((mapHo (fibreMap T hT (nerveEquiv.symm a))).map s₀.i)
    have h₂ : (mapHo T).map s.i =
        (fibreHo q a).map ((mapHo (fibreMap T hT (nerveEquiv.symm a))).map s₀.i) :=
      ((congrArg (mapHo T).map hs).symm.trans (Category.comp_id _).symm).trans
        (((fibreHoMapIso hT a).hom.naturality s₀.i).trans (Category.id_comp _))
    exact (congrArg₂ (· ≫ ·) hη₀.symm h₂).trans (h₁.symm.trans (Category.id_comp _).symm)
  rw [e]
  exact (isFinalFrom_iff_of_isFibreModel (isFibreModel_fibreHo (p := p) a)
    (isFibreModel_fibreHo (p := q) a) hFq (fibreHoMapIso hF a) (fun b =>
      (isFibreModel_fibreHo (p := q) a).isHomLift (𝟙 ((mapHo (fibreMap F hF _)).obj b))) _).2
        (h s₀ η₀)

end SatakeTheory

end

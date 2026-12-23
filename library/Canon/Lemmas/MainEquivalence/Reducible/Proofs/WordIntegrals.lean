import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorWords
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.CoverSquares
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordMaps

/-!
# Direct images of integrals of words

Let `S` be a perfect Artin stack.  The direct image to `L` of an integral over the tuples of points
is an integral over the tuples of a direct image.  For words of exterior products this is compatible
with maps of words, and with maps between the tuples.

## Main definitions

* `SatakeTheory.MainEquivalence.IsWordIntegral`: integrals that are direct images of words.

## Main results

* `SatakeTheory.MainEquivalence.exists_isWordIntegral`: words have integrals.
* `SatakeTheory.MainEquivalence.IsWordIntegral.exists_map_comp`: the integrals are natural.
* `SatakeTheory.MainEquivalence.IsWordIntegral.exists_integralMap_comp`: maps between the tuples.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement Functor.LaxMonoidal Functor.OplaxMonoidal
  _root_.MainEquivalence SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- Restrictions of arrows to equal sheaves. -/
theorem restrictPairing_comp_eqToHom {k : Type u} [Field k] [CharZero k] {Z Z₀ : Prestack k}
    (z : Z ⟶ Z₀) {A A' N N' : sheafColours Z₀} (η : A ⊗ A' ⟶ N) (e : N = N')
    {W W' M M' : sheafColours Z} (h : W = (colourPullback z).obj A)
    (h' : W' = (colourPullback z).obj A') (h'' : (colourPullback z).obj N = M)
    (k' : (colourPullback z).obj N' = M') : restrictPairing z (η ≫ eqToHom e) h h' k' =
      restrictPairing z η h h' h'' ≫ eqToHom (h''.symm.trans ((congrArg _ e).trans k')) := by
  subst e h'' k'
  simp

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {ι κ : Type u} [Fintype ι] [Fintype κ] {S L : Prestack k}

instance : IsIso (swapBase S L) :=
  ⟨swapBase L S, by
    refine ⟨prod.hom_ext ?_ ?_, prod.hom_ext ?_ ?_⟩ <;>
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, Category.id_comp]⟩

variable {R : sheafColours (prod L S) ⥤ sheafColours L} (adj : colourPullback (prod.fst L S) ⊣ R)

/-- **Integrals of words**: the direct image to `L` of the integral of an exterior product of `a`
and `b` over the tuples is the integral of the product of `a` with the direct image `P` of `b`. -/
def IsWordIntegral {a : sheafColours (prod L (tuplesDeRham X ι))}
    {b : sheafColours (prod S (tuplesDeRham X ι))} {m : sheafColours (prod L S)}
    (β : (colourPullback (prod.snd S (prod L (tuplesDeRham X ι)))).obj a ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X ι)))).obj b ⟶
        (colourPullback (toBase S L (tuplesDeRham X ι))).obj m)
    {P : sheafColours (tuplesDeRham X ι)}
    (A : (integrate X L ι).obj (a ⊗ (colourPullback (prod.snd L _)).obj P) ⟶ R.obj m) : Prop :=
  ∃ ε : (colourPullback (prod.snd S _)).obj P ⟶ b, IsDirectImage _ ε ∧
    ∃ α : a ⊗ (colourPullback (prod.snd L _)).obj P ⟶ (colourPullback (prod.fst L _)).obj (R.obj m),
      A = ((integrateAdjunction X L ι).homEquiv _ _).symm α ∧
        (colourPullback (prod.snd S (prod L _))).map α ≫ pullImage (prod.map_snd _ _)
            (restrictImage (prod.lift_fst _ _) (adj.counit.app m)) =
          imageProduct _ ε a ≫ β ≫ eqToHom (colourPullback_obj_of_comp rfl m)

variable {a : sheafColours (prod L (tuplesDeRham X ι))}
  {b : sheafColours (prod S (tuplesDeRham X ι))} {m m' : sheafColours (prod L S)}
  {β : (colourPullback (prod.snd S (prod L (tuplesDeRham X ι)))).obj a ⊗
    (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X ι)))).obj b ⟶
      (colourPullback (toBase S L (tuplesDeRham X ι))).obj m}

/-- **Words have integrals.** -/
theorem exists_isWordIntegral (hS : IsPerfectArtinStack S)
    (hβ : (colourPullback (toBase S L (tuplesDeRham X ι))).IsUniversalArrowTo β) :
    ∃ (P : sheafColours (tuplesDeRham X ι))
      (A : (integrate X L ι).obj (a ⊗ (colourPullback (prod.snd L _)).obj P) ⟶ R.obj m),
        IsWordIntegral adj β A ∧ IsIso A := by
  have := Tori.isEquivalence_colourPullback (isPointwiseEquivalence_of_isIso (swapBase S L))
  obtain ⟨P, ε, hε⟩ := exists_isDirectImage hS (tuplesDeRham X ι) b
  have hβ' : (colourPullback (prod.map (𝟙 S) (prod.fst L (tuplesDeRham X ι)))).IsUniversalArrowTo
      (β ≫ eqToHom (colourPullback_obj_of_comp rfl m)) :=
    (Functor.IsUniversalArrowTo.map_equivalence_congr_iff (K := 𝟭 _) ((Functor.comp_id _).trans
      (colourPullback_comp
        (rfl : prod.map (𝟙 S) (prod.fst L (tuplesDeRham X ι)) ≫ swapBase S L = _))) β).2 hβ
  obtain ⟨α, hα, hα'⟩ := exists_pushedArrow hS
    (Tori.isUniversallyLeftAdjointable_prodFst_tuplesDeRham X ι) hε
    ((isDirectImage_counit adj m).restrictImage_of_isIso (prod.lift_fst _ _)) hβ'
  refine ⟨P, _, ⟨ε, hε, α, rfl, hα⟩, ?_⟩
  refine Functor.IsUniversalArrowTo.isIso_of_comp
    ((integrateAdjunction X L ι).isUniversalArrowTo_unit _) ?_
  exact (congrArg _ (((integrateAdjunction X L ι).homEquiv_unit ..).symm.trans
    (Equiv.apply_symm_apply _ _))).mpr hα'

namespace IsWordIntegral

variable {adj} (hS : IsPerfectArtinStack S) {P : sheafColours (tuplesDeRham X ι)}
  {A : (integrate X L ι).obj (a ⊗ (colourPullback (prod.snd L _)).obj P) ⟶ R.obj m}
  (hA : IsWordIntegral adj β A)

include hS hA

/-- **Integrals of words are natural.** -/
theorem exists_map_comp {a' : sheafColours (prod L (tuplesDeRham X ι))}
    {b' : sheafColours (prod S (tuplesDeRham X ι))}
    {β' : (colourPullback (prod.snd S (prod L (tuplesDeRham X ι)))).obj a' ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X ι)))).obj b' ⟶
        (colourPullback (toBase S L (tuplesDeRham X ι))).obj m'}
    {P' : sheafColours (tuplesDeRham X ι)}
    {A' : (integrate X L ι).obj (a' ⊗ (colourPullback (prod.snd L _)).obj P') ⟶ R.obj m'}
    (hA' : IsWordIntegral adj β' A') {φ : a' ⟶ a} {ψ : b' ⟶ b} {θ : m' ⟶ m}
    (h : ((colourPullback (prod.snd S (prod L _))).map φ ⊗ₘ
      (colourPullback (prod.map (𝟙 S) (prod.snd L _))).map ψ) ≫ β =
      β' ≫ (colourPullback (toBase S L _)).map θ) :
    ∃ χ : P' ⟶ P, (integrate X L ι).map (φ ⊗ₘ (colourPullback (prod.snd _ _)).map χ) ≫ A =
      A' ≫ R.map θ := by
  obtain ⟨ε, hε, α, rfl, hα⟩ := hA
  obtain ⟨ε', hε', α', rfl, hα'⟩ := hA'
  refine exists_integrate_map_comp hS hε
    ((isDirectImage_counit adj m).restrictImage_of_isIso (prod.lift_fst _ _)) hα hα'
    (map_comp_restrictImage (i := θ) _ (adj.counit.naturality θ)) (ψ := ψ) ?_
  rw [reassoc_of% h, colourPullback_map_eqToHom rfl θ, Category.assoc]

/-- **Integrals of words, with a map between the tuples.** -/
theorem exists_integralMap_comp (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι)
    {a' : sheafColours (prod L (tuplesDeRham X κ))} {b' : sheafColours (prod S (tuplesDeRham X κ))}
    {β' : (colourPullback (prod.snd S (prod L (tuplesDeRham X κ)))).obj a' ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X κ)))).obj b' ⟶
        (colourPullback (toBase S L (tuplesDeRham X κ))).obj m'}
    {P' : sheafColours (tuplesDeRham X κ)}
    {A' : (integrate X L κ).obj (a' ⊗ (colourPullback (prod.snd L _)).obj P') ⟶ R.obj m'}
    (hA' : IsWordIntegral adj β' A') {φ : a' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj a}
    {ψ : b' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj b} {θ : m' ⟶ m}
    (h : IsWordSquare f φ ψ β β' θ) (h₁) : ∃ χ : P' ⟶ (colourPullback f).obj P,
      (integrate X L κ).map (𝟙 a' ⊗ₘ (colourPullback (prod.snd _ _)).map χ) ≫
        integralMap f ((φ ⊗ₘ eqToHom h₁) ≫ μ (colourPullback _) _ _) ≫ A = A' ≫ R.map θ := by
  obtain ⟨ε, hε, α, rfl, hα⟩ := hA
  obtain ⟨ε', hε', α', rfl, hα'⟩ := hA'
  have h₃ : prod.snd S (prod L (tuplesDeRham X κ)) ≫ prod.map (𝟙 L) f =
    prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.snd S _ := (prod.map_snd _ _).symm
  have h₄ : prod.map (𝟙 S) (prod.snd L (tuplesDeRham X κ)) ≫ prod.map (𝟙 S) f =
      prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.snd L _) := by
    rw [prod.map_map, prod.map_map, prod.map_snd]
  have h₅ : prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.fst L _) =
      prod.map (𝟙 S) (prod.fst L _) := by
    rw [prod.map_map, prod.map_fst, Category.comp_id, Category.comp_id]
  refine MainEquivalence.exists_integralMap_comp hS f hε
    ((isDirectImage_counit adj m).restrictImage_of_isIso (prod.lift_fst _ _)) hα hα'
    (map_comp_restrictImage (i := θ) _ (adj.counit.naturality θ)) (ψ := ψ)
    (h₃ := colourPullback_obj_eq h₃ a) (h₄ := colourPullback_obj_eq h₄ b)
    (h₅ := (colourPullback_obj_of_comp h₅ _).symm) ?_
  rw [restrictPairing_comp_eqToHom
      (h'' := (colourPullback_obj_of_comp (prodMap_toBase S L f) m).symm),
    reassoc_of% (h (colourPullback_obj_eq h₃ a) (colourPullback_obj_eq h₄ b)
      (colourPullback_obj_of_comp (prodMap_toBase S L f) m).symm), colourPullback_map_eqToHom rfl θ,
    Category.assoc]

end IsWordIntegral

end SatakeTheory.MainEquivalence

end

import Canon.CategoryTheory.Linear.Semisimple
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Involutions of triangulated categories that keep bounds

Let a functor take simple objects to a triangulated category, where they have a sharp bound.  An
involution of the triangulated category that keeps bounds permutes the images of the simple objects.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_of_comp_eq_id`: retracts of the images.
* `SatakeTheory.MainEquivalence.exists_iso_of_involution`: involutions.
* `SatakeTheory.MainEquivalence.exists_iso_of_isSemisimpleCategory`: images of sums.
-/

open CategoryTheory Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

/-- What receives a split epimorphism from the image of a simple object is its image, if the
endomorphisms of the image come from the object. -/
theorem nonempty_iso_of_comp_eq_id {𝒱 𝒯 : Type*} [Category* 𝒱] [Preadditive 𝒱] [HasKernels 𝒱]
    [Category* 𝒯] [Preadditive 𝒯] {S : 𝒱 ⥤ 𝒯} [S.PreservesZeroMorphisms] {V : 𝒱} [Simple V]
    (hV : Function.Surjective (S.map : (V ⟶ V) → _)) {A : 𝒯} {f : S.obj V ⟶ A} {r : A ⟶ S.obj V}
    (hf : f ≠ 0) (h : r ≫ f = 𝟙 A) : Nonempty (A ≅ S.obj V) := by
  obtain ⟨e, he⟩ := hV (f ≫ r)
  have hfr : (f ≫ r) ≫ f = f := by rw [Category.assoc, h, Category.comp_id]
  have : IsIso e := isIso_of_hom_simple fun h₀ => hf (by
    rw [← hfr, ← he, h₀, S.map_zero, zero_comp])
  have : IsIso (f ≫ r) := he ▸ inferInstance
  exact ⟨⟨r, f, h, (cancel_epi (f ≫ r)).1 (by rw [← Category.assoc, hfr, Category.comp_id])⟩⟩

/-- **An involution of a triangulated category that keeps bounds** carries the image of a simple
object to the image of another one.  Here each image has the bound `b` and not the bound `b'`, the
cone of a nonzero map from it keeps the bound `b`, and an object with the bound `b` only receives a
nonzero map from one of them. -/
theorem exists_iso_of_involution {𝒱 𝒯 : Type*} [Category* 𝒱] [Preadditive 𝒱] [HasKernels 𝒱]
    [Category* 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯] [HasShift 𝒯 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] {S : 𝒱 ⥤ 𝒯}
    [S.PreservesZeroMorphisms] (hfull : ∀ V, Function.Surjective (S.map : (V ⟶ V) → _)) {σ : 𝒯 ⥤ 𝒯}
    [σ.CommShift ℤ] [σ.IsTriangulated] (hσ : σ ⋙ σ = 𝟭 𝒯) {b b' : ObjectProperty 𝒯}
    (hb : ∀ A, b A → b (σ.obj A)) (hb' : ∀ A, b' A → b' (σ.obj A))
    (hs : ∀ A, b (A⟦(1 : ℤ)⟧) → b' A) (hS : ∀ V, b (S.obj V)) (hS' : ∀ V, Simple V → ¬ b' (S.obj V))
    (hcone : ∀ V, Simple V → ∀ T ∈ distTriang 𝒯, Nonempty (T.obj₁ ≅ S.obj V) → T.mor₁ ≠ 0 →
      b T.obj₂ → b T.obj₃)
    (hmap : ∀ A, b A → ¬ b' A → ∃ V, Simple V ∧ ∃ f : S.obj V ⟶ A, f ≠ 0) (V : 𝒱) [Simple V] :
    ∃ V' : 𝒱, Simple V' ∧ Nonempty (σ.obj (S.obj V) ≅ S.obj V') := by
  have hσ' (A : 𝒯) : σ.obj (σ.obj A) = A := Functor.congr_obj hσ A
  have hneg (W : 𝒱) (hW : Simple W) (h : b' (σ.obj (S.obj W))) : False :=
    hS' W hW (hσ' (S.obj W) ▸ hb' _ h)
  obtain ⟨V', hV', f, hf⟩ := hmap _ (hb _ (hS V)) fun h => hneg V ‹_› h
  refine ⟨V', hV', ?_⟩
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle f
  have hC : b C := hcone V' hV' _ hT ⟨Iso.refl _⟩ hf (hb _ (hS V))
  have hg : σ.map g = 0 := by
    by_contra hg
    have h : b ((σ.mapTriangle.obj (Triangle.mk f g δ)).rotate.obj₃) :=
      hcone V ‹_› _ (rot_of_distTriang _ (σ.map_distinguished _ hT))
        ⟨eqToIso (hσ' (S.obj V))⟩ hg (hb _ hC)
    exact hneg V' hV' (hs _ h)
  have : (σ ⋙ σ).Faithful := hσ ▸ inferInstance
  have : σ.Faithful := Functor.Faithful.of_comp σ σ
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 _) (σ.map_injective (by
    rw [σ.map_zero]
    exact (congrArg σ.map (Category.id_comp g)).trans hg))
  exact nonempty_iso_of_comp_eq_id (hfull V') hf hr.symm

/-- **Images of sums.**  If the images of simple objects under one additive functor are images
under another one, then so are the images of all objects. -/
theorem exists_iso_of_isSemisimpleCategory {𝒱 𝒯 : Type*} [Category* 𝒱] [Preadditive 𝒱]
    [IsSemisimpleCategory 𝒱] [Category* 𝒯] [Preadditive 𝒯] {S T : 𝒱 ⥤ 𝒯} [S.Additive] [T.Additive]
    (h : ∀ V, Simple V → ∃ V', Nonempty (T.obj V' ≅ S.obj V)) (V : 𝒱) :
    ∃ V', Nonempty (T.obj V' ≅ S.obj V) := by
  obtain ⟨n, s, b, hs, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject V
  choose s' i using fun j => h (s j) (hs j)
  have : HasBiproduct s := ⟨⟨b, hb⟩⟩
  exact ⟨⨁ s', ⟨T.mapBiproduct s' ≪≫ biproduct.mapIso (fun j => (i j).some) ≪≫
    (S.mapBiproduct s).symm ≪≫ S.mapIso (biproduct.uniqueUpToIso _ hb).symm ≪≫ S.mapIso e⟩⟩

end SatakeTheory.MainEquivalence

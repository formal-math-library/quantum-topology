import Canon.Other.Proofs.Lemmas.Category.Monoidal.Lift
import Mathlib.CategoryTheory.EssentialImage
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Braided equivalences from two commuting embeddings with one image

Two braided categories `C` and `D` are embedded by fully faithful monoidal functors `i` and `j` in
a monoidal category `T`, with the same image. Suppose that the images commute by half-braidings
that restrict on `i C` to the braiding of `C` and on `j D` to the inverse braiding of `D`. Then
the identification of the images is a braided equivalence of `C` with `D`. In this way a
Lagrangian algebra meeting both factors of `C ⊠ Dʳᵉᵛ` trivially gives an equivalence `C ≃ D`.

## Main results

* `Canon.CommonImage.equiv`: the equivalence, with `Canon.CommonImage.compIso` over `T`.
* `Canon.CommonImage.exists_braidedEquivalenceUnder`: it is braided, linear, and compatible with
  every common subcategory of `C` and `D`.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃ w w'

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
  {T : Type u₃} [Category.{v₃} T] [MonoidalCategory T]

/-- The essential image of a monoidal functor is closed under tensor products and contains the
unit. -/
instance essImage_isMonoidal (F : C ⥤ T) [F.Monoidal] : F.essImage.IsMonoidal where
  prop_unit := ⟨_, ⟨(Functor.Monoidal.εIso F).symm⟩⟩
  prop_tensor := fun _ _ ⟨X, ⟨e⟩⟩ ⟨Y, ⟨e'⟩⟩ =>
    ⟨X ⊗ Y, ⟨(Functor.Monoidal.μIso F X Y).symm ≪≫ (e ⊗ᵢ e')⟩⟩

/-- A natural transformation is monoidal if it is so after composing with a faithful monoidal
functor. -/
theorem isMonoidal_of_whiskerRight {F G : C ⥤ D} [F.LaxMonoidal] [G.LaxMonoidal] (τ : F ⟶ G)
    (H : D ⥤ T) [H.Monoidal] [H.Faithful]
    [NatTrans.IsMonoidal (Functor.whiskerRight τ H)] : NatTrans.IsMonoidal τ where
  unit := H.map_injective <| by
    have h := NatTrans.IsMonoidal.unit (τ := Functor.whiskerRight τ H)
    simp only [Functor.LaxMonoidal.comp_ε, Functor.whiskerRight_app, Category.assoc] at h
    rw [Functor.map_comp]
    exact (cancel_epi (ε H)).1 h
  tensor X Y := H.map_injective <| by
    have h := NatTrans.IsMonoidal.tensor (τ := Functor.whiskerRight τ H) X Y
    simp only [Functor.LaxMonoidal.comp_μ, Functor.whiskerRight_app, Category.assoc,
      μ_natural_assoc] at h
    rw [Functor.map_comp, Functor.map_comp]
    exact (cancel_epi (μ H _ _)).1 (h.trans (by simp))

namespace CommonImage

variable (i : C ⥤ T) [i.Monoidal] [i.Full] [i.Faithful]
  (j : D ⥤ T) [j.Monoidal] [j.Full] [j.Faithful] (h : i.essImage = j.essImage)

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory T] [i.Monoidal] [i.Full]
  [i.Faithful] [j.Monoidal] [j.Full] [j.Faithful] in
include h in
/-- Every object in the image of `i` is in the image of `j`. -/
theorem mem_image (X : C) : j.essImage (i.obj X) :=
  h ▸ i.obj_mem_essImage X

/-- The first embedding, with values in the image of the second. -/
noncomputable abbrev toImage : C ⥤ j.EssImageSubcategory :=
  j.essImage.lift i (mem_image i j h)

/-- The equivalence of the sources of two fully faithful functors with the same image. -/
noncomputable def equiv : C ⥤ D :=
  toImage i j h ⋙ j.toEssImage.asEquivalence.inverse

/-- The equivalence followed by the second embedding is the first. -/
noncomputable def compIso : equiv i j h ⋙ j ≅ i :=
  NatIso.ofComponents
    (fun X => j.essImage.ι.mapIso
      (j.toEssImage.asEquivalence.counitIso.app ((toImage i j h).obj X)))
    fun f => congrArg (fun g => g.hom)
      (j.toEssImage.asEquivalence.counitIso.hom.naturality ((toImage i j h).map f))

omit [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory T] [i.Monoidal] [j.Monoidal] in
/-- The equivalence is essentially surjective, hence an equivalence. -/
theorem equiv_isEquivalence : (equiv i j h).IsEquivalence := by
  have : (toImage i j h).EssSurj :=
    ⟨fun Y => by
      obtain ⟨X, ⟨e⟩⟩ := (h.symm ▸ Y.2 : i.essImage Y.1)
      exact ⟨X, ⟨j.essImage.isoMk e⟩⟩⟩
  have : (toImage i j h).IsEquivalence := { }
  unfold equiv
  infer_instance

/-- The monoidal structure of the equivalence. -/
@[instance_reducible]
noncomputable def equivMonoidal : (equiv i j h).Monoidal :=
  letI : (toImage i j h).Monoidal := liftMonoidal _ _ _
  letI : j.toEssImage.asEquivalence.functor.Monoidal := liftMonoidal _ _ _
  letI := j.toEssImage.asEquivalence.inverseMonoidal
  inferInstanceAs (toImage i j h ⋙ j.toEssImage.asEquivalence.inverse).Monoidal

omit [i.Full] [i.Faithful] in
set_option backward.isDefEq.respectTransparency false in
/-- The identification over `T` is monoidal. -/
theorem compIso_isMonoidal :
    letI := equivMonoidal i j h
    NatTrans.IsMonoidal (compIso i j h).hom := by
  let e := j.toEssImage.asEquivalence
  let : (toImage i j h).Monoidal := liftMonoidal _ _ _
  let : e.functor.Monoidal := liftMonoidal _ _ _
  let := e.inverseMonoidal
  let := equivMonoidal i j h
  have : e.IsMonoidal := inferInstance
  have happ : ∀ X, (compIso i j h).hom.app X = (e.counit.app ((toImage i j h).obj X)).hom :=
    fun _ => rfl
  constructor
  · have hn := congrArg (fun g => g.hom) (e.counit.naturality (ε (toImage i j h)))
    have hu := congrArg (fun g => g.hom) (NatTrans.IsMonoidal.unit (τ := e.counit))
    simp only [Functor.LaxMonoidal.comp_ε, Functor.LaxMonoidal.id_ε] at hu
    change (ε j ≫ j.map (ε e.inverse)) ≫ (e.counit.app (𝟙_ _)).hom = 𝟙 (𝟙_ T) at hu
    rw [Category.assoc] at hu
    change j.map (e.inverse.map (ε (toImage i j h))) ≫ _ = _ ≫ ε i at hn
    change (ε j ≫ j.map (ε e.inverse ≫ e.inverse.map (ε (toImage i j h)))) ≫ _ = ε i
    rw [Functor.map_comp, Category.assoc, Category.assoc, happ, hn, reassoc_of% hu]
  · intro X Y
    have hn := congrArg (fun g => g.hom) (e.counit.naturality (μ (toImage i j h) X Y))
    have hu := congrArg (fun g => g.hom) (NatTrans.IsMonoidal.tensor (τ := e.counit)
      ((toImage i j h).obj X) ((toImage i j h).obj Y))
    change (μ j _ _ ≫ j.map (μ e.inverse _ _)) ≫ _ = (_ ⊗ₘ _) ≫ 𝟙 _ at hu
    change j.map (e.inverse.map (μ (toImage i j h) X Y)) ≫ _ = _ ≫ μ i X Y at hn
    change (μ j _ _ ≫ j.map (μ e.inverse _ _ ≫ e.inverse.map (μ (toImage i j h) X Y))) ≫ _ = _
    rw [Category.comp_id, Category.assoc] at hu
    rw [Functor.map_comp, Category.assoc, Category.assoc, happ, hn, reassoc_of% hu, happ, happ]

variable [BraidedCategory C] [BraidedCategory D]

omit [i.Full] [i.Faithful] [j.Full] [j.Faithful] in
/-- The braiding of `C` in `T`, through identifications of `i X`, `i Y` with objects `j a`, `j b`,
is the braiding of `D`. -/
theorem map_braiding_of_iso
    (s : ∀ x m, i.obj x ⊗ j.obj m ⟶ j.obj m ⊗ i.obj x)
    (σ₁ : ∀ x Z, i.obj x ⊗ Z ⟶ Z ⊗ i.obj x)
    (hσ₁ : ∀ x {Z Z'} (g : Z ⟶ Z'), (i.obj x ◁ g) ≫ σ₁ x Z' = σ₁ x Z ≫ g ▷ i.obj x)
    (hσ₁i : ∀ x y, σ₁ x (i.obj y) = μ i x y ≫ i.map (β_ x y).hom ≫ δ i y x)
    (hσ₁j : ∀ x m, σ₁ x (j.obj m) = s x m)
    (σ₂ : ∀ n Z, j.obj n ⊗ Z ⟶ Z ⊗ j.obj n)
    (hσ₂ : ∀ n {Z Z'} (g : Z ⟶ Z'), (j.obj n ◁ g) ≫ σ₂ n Z' = σ₂ n Z ≫ g ▷ j.obj n)
    (hσ₂j : ∀ n m, σ₂ n (j.obj m) = μ j n m ≫ j.map (β_ m n).inv ≫ δ j m n)
    (hσ₂i : ∀ x n, s x n ≫ σ₂ n (i.obj x) = 𝟙 _) {X Y : C} {a b : D}
    (eX : j.obj a ≅ i.obj X) (eY : j.obj b ≅ i.obj Y) :
    μ i X Y ≫ i.map (β_ X Y).hom = (eX.inv ⊗ₘ eY.inv) ≫
      μ j a b ≫ j.map (β_ a b).hom ≫ δ j b a ≫ (eY.hom ⊗ₘ eX.hom) ≫ μ i Y X := by
  have hs : s X b = (eX.inv ▷ j.obj b) ≫ μ j a b ≫ j.map (β_ a b).hom ≫ δ j b a ≫
      (j.obj b ◁ eX.hom) := by
    have hn := hσ₂ b eX.hom
    rw [hσ₂j] at hn
    have h2 : σ₂ b (i.obj X) = (j.obj b ◁ eX.inv) ≫ μ j b a ≫ j.map (β_ a b).inv ≫
        δ j a b ≫ (eX.hom ▷ j.obj b) := by
      rw [← cancel_epi (j.obj b ◁ eX.hom), hn]
      simp
    have hiso : IsIso (σ₂ b (i.obj X)) := by rw [h2]; infer_instance
    rw [← cancel_mono (σ₂ b (i.obj X)), hσ₂i, h2]
    simp [← Functor.map_comp_assoc]
  have hn := hσ₁ X eY.hom
  rw [hσ₁i, hσ₁j, hs, ← cancel_epi (i.obj X ◁ eY.inv)] at hn
  simp only [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp] at hn
  rw [← cancel_mono (δ i Y X), Category.assoc, hn]
  simp [MonoidalCategory.tensorHom_def']

omit [i.Full] [i.Faithful] in
/-- The equivalence is braided when the two images commute by half-braidings `σ₁`, `σ₂` that
give the braiding of `C` and the inverse braiding of `D` on themselves and each other's inverse
on one another. -/
theorem map_braiding
    (s : ∀ x m, i.obj x ⊗ j.obj m ⟶ j.obj m ⊗ i.obj x)
    (σ₁ : ∀ x Z, i.obj x ⊗ Z ⟶ Z ⊗ i.obj x)
    (hσ₁ : ∀ x {Z Z'} (g : Z ⟶ Z'), (i.obj x ◁ g) ≫ σ₁ x Z' = σ₁ x Z ≫ g ▷ i.obj x)
    (hσ₁i : ∀ x y, σ₁ x (i.obj y) = μ i x y ≫ i.map (β_ x y).hom ≫ δ i y x)
    (hσ₁j : ∀ x m, σ₁ x (j.obj m) = s x m)
    (σ₂ : ∀ n Z, j.obj n ⊗ Z ⟶ Z ⊗ j.obj n)
    (hσ₂ : ∀ n {Z Z'} (g : Z ⟶ Z'), (j.obj n ◁ g) ≫ σ₂ n Z' = σ₂ n Z ≫ g ▷ j.obj n)
    (hσ₂j : ∀ n m, σ₂ n (j.obj m) = μ j n m ≫ j.map (β_ m n).inv ≫ δ j m n)
    (hσ₂i : ∀ x n, s x n ≫ σ₂ n (i.obj x) = 𝟙 _) (X Y : C) :
    letI := equivMonoidal i j h
    μ (equiv i j h) X Y ≫ (equiv i j h).map (β_ X Y).hom =
      (β_ ((equiv i j h).obj X) ((equiv i j h).obj Y)).hom ≫ μ (equiv i j h) Y X := by
  let := equivMonoidal i j h
  have : NatTrans.IsMonoidal (compIso i j h).hom := compIso_isMonoidal i j h
  have hμ : ∀ A B, μ j ((equiv i j h).obj A) ((equiv i j h).obj B) ≫
      j.map (μ (equiv i j h) A B) ≫ (compIso i j h).hom.app (A ⊗ B) =
      ((compIso i j h).hom.app A ⊗ₘ (compIso i j h).hom.app B) ≫ μ i A B := fun A B => by
    have := NatTrans.IsMonoidal.tensor (τ := (compIso i j h).hom) A B
    simpa using this
  have hβ := map_braiding_of_iso i j s σ₁ hσ₁ hσ₁i hσ₁j σ₂ hσ₂ hσ₂j hσ₂i
    ((compIso i j h).app X) ((compIso i j h).app Y)
  simp only [Iso.app_hom, Iso.app_inv] at hβ
  apply j.map_injective
  rw [← cancel_epi (μ j ((equiv i j h).obj X) ((equiv i j h).obj Y)),
    ← cancel_mono ((compIso i j h).hom.app (Y ⊗ X))]
  simp only [Functor.map_comp, Category.assoc]
  have hnat := (compIso i j h).hom.naturality (β_ X Y).hom
  simp only [Functor.comp_map] at hnat
  rw [hnat, reassoc_of% (hμ X Y), hβ, MonoidalCategory.tensorHom_comp_tensorHom_assoc]
  simp only [Iso.hom_inv_id_app, Functor.comp_obj, MonoidalCategory.id_tensorHom_id,
    Category.id_comp]
  rw [← hμ Y X]
  simp

variable (R : Type*) [Semiring R] [Preadditive C] [CategoryTheory.Linear R C] [Preadditive D]
  [CategoryTheory.Linear R D] [Preadditive T] [CategoryTheory.Linear R T]
  [i.Additive] [i.Linear R] [j.Additive] [j.Linear R]
  {B : Type w} [Category.{w'} B] [MonoidalCategory B]

include h in
/-- Two braided categories embedded with the same image, with commuting half-braidings as in
`map_braiding`, are equivalent by a braided linear equivalence, compatibly with any category that
maps monoidally to both over `T`. -/
theorem exists_braidedEquivalenceUnder
    (s : ∀ x m, i.obj x ⊗ j.obj m ⟶ j.obj m ⊗ i.obj x)
    (σ₁ : ∀ x Z, i.obj x ⊗ Z ⟶ Z ⊗ i.obj x)
    (hσ₁ : ∀ x {Z Z'} (g : Z ⟶ Z'), (i.obj x ◁ g) ≫ σ₁ x Z' = σ₁ x Z ≫ g ▷ i.obj x)
    (hσ₁i : ∀ x y, σ₁ x (i.obj y) = μ i x y ≫ i.map (β_ x y).hom ≫ δ i y x)
    (hσ₁j : ∀ x m, σ₁ x (j.obj m) = s x m)
    (σ₂ : ∀ n Z, j.obj n ⊗ Z ⟶ Z ⊗ j.obj n)
    (hσ₂ : ∀ n {Z Z'} (g : Z ⟶ Z'), (j.obj n ◁ g) ≫ σ₂ n Z' = σ₂ n Z ≫ g ▷ j.obj n)
    (hσ₂j : ∀ n m, σ₂ n (j.obj m) = μ j n m ≫ j.map (β_ m n).inv ≫ δ j m n)
    (hσ₂i : ∀ x n, s x n ≫ σ₂ n (i.obj x) = 𝟙 _)
    (K : B ⥤ C) [K.Monoidal] (L : B ⥤ D) [L.Monoidal] (θ : K ⋙ i ≅ L ⋙ j)
    [NatTrans.IsMonoidal θ.hom] :
    ∃ (Φ : C ⥤ D) (_ : Φ.Braided) (_ : Φ.Additive) (_ : Φ.Linear R) (_ : Φ.IsEquivalence)
      (k : K ⋙ Φ ≅ L), NatTrans.IsMonoidal k.hom := by
  let := equivMonoidal i j h
  have : NatTrans.IsMonoidal (compIso i j h).hom := compIso_isMonoidal i j h
  let Φ := equiv i j h
  let e := compIso i j h
  have hmap : ∀ {X Y : C} (f : X ⟶ Y),
      j.map (Φ.map f) = e.hom.app X ≫ i.map f ≫ e.inv.app Y := fun f => by
    rw [← Category.assoc, ← e.hom.naturality f]
    simp [Φ]
  have hadd : Φ.Additive :=
    { map_add := fun {X Y f g} => j.map_injective <| by
        rw [j.map_add, hmap, hmap, hmap, i.map_add, Preadditive.add_comp,
          Preadditive.comp_add] }
  have hlin : Φ.Linear R :=
    { map_smul := fun {X Y} f r => j.map_injective <| by
        rw [j.map_smul, hmap, hmap, i.map_smul, Linear.smul_comp, Linear.comp_smul] }
  let k : K ⋙ Φ ≅ L := NatIso.ofComponents
    (fun b => j.preimageIso (e.app (K.obj b) ≪≫ θ.app b)) fun {b b'} f => j.map_injective <| by
      simp only [Functor.map_comp, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom,
        Iso.app_hom, Functor.comp_map]
      have h1 := e.hom.naturality (K.map f)
      have h2 := θ.hom.naturality f
      simp only [Functor.comp_map] at h1 h2
      rw [reassoc_of% h1, h2, Category.assoc]
  have : NatTrans.IsMonoidal (Functor.whiskerRight k.hom j) := by
    have hk : Functor.whiskerRight k.hom j = (Functor.associator K Φ j).hom ≫
        Functor.whiskerLeft K e.hom ≫ θ.hom := by
      ext b
      simp [k]
    rw [hk]
    infer_instance
  let : Φ.Braided :=
    { braided := fun X Y => map_braiding i j h s σ₁ hσ₁ hσ₁i hσ₁j σ₂ hσ₂ hσ₂j hσ₂i X Y }
  exact ⟨Φ, inferInstance, hadd, hlin, equiv_isEquivalence i j h, k,
    isMonoidal_of_whiskerRight k.hom j⟩

end CommonImage

end Canon

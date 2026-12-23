import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ComposedImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.DirectImagePush
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ProjectedImages
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.TransformedFamily
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.LabelWords
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.SheafPullback

/-!
# Direct images of integrals of exterior products

Let `S` be a perfect Artin stack and `Y` the tuples of points of a proper curve.  An integral over
`Y` of an exterior product `a ⊠ b`, of sheaves on `L × Y` and on `S × Y`, is a sheaf on `L × S`.
Its direct image to `L` is the integral over `Y` of the product of `a` with the direct image of `b`.
This is natural in `a` and `b`, and holds with maps between the tuples.

Integrals are written with universal arrows `a ⊠ b ⟶ p ^* M`, direct images with couniversal ones.

## Main definitions

* `SatakeTheory.MainEquivalence.restrictPairing`: the restriction of an arrow from a product.
* `SatakeTheory.MainEquivalence.imageProduct`: products with a direct image.

## Main results

* `SatakeTheory.MainEquivalence.exists_pushedArrow`: direct images of universal arrows are universal.
* `SatakeTheory.MainEquivalence.exists_integrate_map_comp`: they are natural.
* `SatakeTheory.MainEquivalence.exists_integralMap_comp`: maps between the tuples.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsStatement Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

/-- Transposes of arrows, with a map of adjunctions. -/
theorem map_comp_transpose {C D D' : Type*} [Category* C] [Category* D] [Category* D']
    {I : D ⥤ C} {G : C ⥤ D} (adj : I ⊣ G) {I' : D' ⥤ C} {G' : C ⥤ D'} (adj' : I' ⊣ G') {t : D ⥤ D'}
    (h : G ⋙ t = G') {A : D} {A' B' : D'} {N N' : C} {x : A' ⟶ B'} {y : B' ⟶ t.obj A}
    {α : A ⟶ G.obj N} {α' : A' ⟶ G'.obj N'} {ν : N' ⟶ N} {h₁ : t.obj (G.obj N) = G'.obj N}
    {h₂ : t.obj (G.obj (I.obj A)) = G'.obj (I.obj A)}
    (hα : x ≫ y ≫ t.map α ≫ eqToHom h₁ = α' ≫ G'.map ν) :
    I'.map x ≫ (adj'.homEquiv _ _).symm (y ≫ t.map (adj.unit.app A) ≫ eqToHom h₂) ≫
      (adj.homEquiv _ _).symm α = (adj'.homEquiv _ _).symm α' ≫ ν := by
  subst h
  have hA : adj.unit.app A ≫ G.map ((adj.homEquiv _ _).symm α) = α :=
    (adj.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply _ _)
  rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_right_symm,
    ← Adjunction.homEquiv_naturality_left_symm, ← hα]
  congr 2
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, Category.assoc,
    Functor.comp_map, ← t.map_comp, hA]

variable {k : Type u} [Field k] [CharZero k] {S L Y : Prestack k}

/-- The projection formula for direct images along perfect stacks. -/
theorem IsDirectImage.whiskerLeft (hS : IsPerfectArtinStack S) {W : Prestack k}
    {P : sheafColours W} {b : sheafColours (prod S W)}
    {ε : (colourPullback (prod.snd S W)).obj P ⟶ b} (hε : IsDirectImage _ ε) (a : sheafColours W) :
    IsDirectImage (prod.snd S W) (δ (colourPullback (prod.snd S W)) a P ≫
      (colourPullback (prod.snd S W)).obj a ◁ ε) := by
  have := quasicategory_dgAlgebra k
  obtain ⟨R, adj, -, h⟩ := exists_pushforward_prodSnd
    (hm := isCoCartesianFamily_moduleFamilyProj k) hS W
  intro V
  have := h b a
  have h₁ := (adj.bijective_whiskerRight hε (B := a) V).comp (β_ a P).homToEquiv.bijective
  refine ((β_ _ b).homToEquiv.bijective.of_comp_iff' _).1
    (Eq.mp (congrArg Function.Bijective (funext fun φ => ?_)) h₁)
  have h₂ := Functor.map_braiding (colourPullback (prod.snd S W)) a P
  simp [h₂]

variable (Y) in
/-- The product of a sheaf with a direct image maps to the exterior product. -/
def imageProduct {P : sheafColours Y} {b : sheafColours (prod S Y)}
    (ε : (colourPullback (prod.snd S Y)).obj P ⟶ b) (a : sheafColours (prod L Y)) :
    (colourPullback (prod.snd S (prod L Y))).obj (a ⊗ (colourPullback (prod.snd L Y)).obj P) ⟶
      (colourPullback (prod.snd S (prod L Y))).obj a ⊗
        (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b :=
  δ (colourPullback (prod.snd S (prod L Y))) _ _ ≫ _ ◁ pullImage (prod.map_snd _ _) ε

/-- The restriction of an arrow. -/
def restrictHom {Z Z₀ : Prestack k} (z : Z ⟶ Z₀) {A N : sheafColours Z₀} (x : A ⟶ N)
    {W M : sheafColours Z} (h : W = (colourPullback z).obj A) (h' : (colourPullback z).obj N = M) :
    W ⟶ M :=
  eqToHom h ≫ (colourPullback z).map x ≫ eqToHom h'

theorem restrictMap_restrictMap {Z Z' Z₀ : Prestack k} {f : Z' ⟶ Z} {z : Z ⟶ Z₀} {z' : Z' ⟶ Z₀}
    (w : f ≫ z = z') {A N : sheafColours Z₀} (x : A ⟶ N) {W M : sheafColours Z}
    (h : W = (colourPullback z).obj A) (h' : (colourPullback z).obj N = M) {V M' : sheafColours Z'}
    (k : V = (colourPullback f).obj W) (k' : (colourPullback f).obj M = M') :
    restrictHom f (restrictHom z x h h') k k' = restrictHom z' x
      (k.trans ((congrArg _ h).trans (colourPullback_obj_of_comp w A).symm))
      ((colourPullback_obj_of_comp w N).trans ((congrArg _ h').trans k')) := by
  subst h h' k k' w
  have h := Functor.congr_hom (colourPullback_comp (rfl : f ≫ z = _)) x
  simp [restrictHom, h]

/-- The restriction of an arrow from a product. -/
def restrictPairing {Z Z₀ : Prestack k} (z : Z ⟶ Z₀) {A A' N : sheafColours Z₀} (η : A ⊗ A' ⟶ N)
    {W W' M : sheafColours Z} (h : W = (colourPullback z).obj A)
    (h' : W' = (colourPullback z).obj A') (h'' : (colourPullback z).obj N = M) : W ⊗ W' ⟶ M :=
  (eqToHom h ⊗ₘ eqToHom h') ≫ μ (colourPullback z) A A' ≫ (colourPullback z).map η ≫ eqToHom h''

/-- Restriction in two steps. -/
theorem restrictPairing_restrictPairing {Z Z' Z₀ : Prestack k} {f : Z' ⟶ Z} {z : Z ⟶ Z₀}
    {z' : Z' ⟶ Z₀} (w : f ≫ z = z') {A A' N : sheafColours Z₀} (η : A ⊗ A' ⟶ N)
    {W W' M : sheafColours Z} (h : W = (colourPullback z).obj A)
    (h' : W' = (colourPullback z).obj A') (h'' : (colourPullback z).obj N = M)
    {V V' M' : sheafColours Z'} (k : V = (colourPullback f).obj W)
    (k' : V' = (colourPullback f).obj W') (k'' : (colourPullback f).obj M = M') :
    restrictPairing f (restrictPairing z η h h' h'') k k' k'' = restrictPairing z' η
      (k.trans ((congrArg _ h).trans (colourPullback_obj_of_comp w A).symm))
      (k'.trans ((congrArg _ h').trans (colourPullback_obj_of_comp w A').symm))
      ((colourPullback_obj_of_comp w N).trans ((congrArg _ h'').trans k'')) := by
  subst h h' h'' k k' k'' w
  have := quasicategory_dgAlgebra k
  have hm : NatTrans.IsMonoidal (eqToHom (colourPullback_comp (rfl : f ≫ z = _)).symm) :=
    CoarseFunctor.isMonoidal_pullbackColourMap_comp
      (isCoCartesianFamily_moduleFamilyProj k) rfl
  have h₁ := hm.tensor A A'
  have h₂ := (eqToHom (colourPullback_comp (rfl : f ≫ z = _)).symm).naturality η
  simp only [eqToHom_app, Functor.LaxMonoidal.comp_μ] at h₁ h₂
  simp only [restrictPairing, eqToHom_refl, id_tensorHom_id, Category.id_comp, Category.comp_id,
    Functor.map_comp]
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, eqToHom_trans, eqToHom_refl, Category.comp_id]

theorem restrictPairing_comp {Z Z₀ : Prestack k} (z : Z ⟶ Z₀) {A A' N N' : sheafColours Z₀}
    (η : A ⊗ A' ⟶ N) (ν : N ⟶ N') {W W' M M' : sheafColours Z} (h : W = (colourPullback z).obj A)
    (h' : W' = (colourPullback z).obj A') (h'' : (colourPullback z).obj N = M)
    (k : (colourPullback z).obj N' = M') : restrictPairing z (η ≫ ν) h h' k =
      restrictPairing z η h h' h'' ≫ restrictHom z ν h''.symm k := by
  subst h h' h'' k
  simp [restrictPairing, restrictHom]

theorem tensorHom_comp_restrictPairing {Z Z₀ : Prestack k} (z : Z ⟶ Z₀)
    {A A' B B' N : sheafColours Z₀} (x : A ⟶ B) (x' : A' ⟶ B') (η : B ⊗ B' ⟶ N)
    {W W' V V' M : sheafColours Z} (h : W = (colourPullback z).obj A)
    (h' : W' = (colourPullback z).obj A') (k : V = (colourPullback z).obj B)
    (k' : V' = (colourPullback z).obj B') (h'' : (colourPullback z).obj N = M) :
    restrictPairing z ((x ⊗ₘ x') ≫ η) h h' h'' =
      (restrictHom z x h k.symm ⊗ₘ restrictHom z x' h' k'.symm) ≫
        restrictPairing z η k k' h'' := by
  subst h h' h'' k k'
  simp [restrictPairing, restrictHom]

theorem restrictPairing_rfl {Z Z₀ : Prestack k} (z : Z ⟶ Z₀) {A A' N : sheafColours Z₀}
    (η : A ⊗ A' ⟶ N) : restrictPairing z η rfl rfl rfl =
      μ (colourPullback z) A A' ≫ (colourPullback z).map η := by
  simp [restrictPairing]

theorem pullImage_eq_restrictMap {X Y X' Y' : Prestack k} {p : X ⟶ Y} {u : X' ⟶ X} {p' : X' ⟶ Y'}
    {v : Y' ⟶ Y} (w : u ≫ p = p' ≫ v) {M : sheafColours Y} {R : sheafColours X}
    (a : (colourPullback p).obj M ⟶ R) :
    pullImage w a = restrictHom u a (colourPullback_obj_eq w M).symm rfl := by
  simp [pullImage, restrictHom]

variable {P : sheafColours Y} {b : sheafColours (prod S Y)}
  {ε : (colourPullback (prod.snd S Y)).obj P ⟶ b} {a : sheafColours (prod L Y)} {N : sheafColours L}
  {M : sheafColours (prod S L)} {c : (colourPullback (prod.snd S L)).obj N ⟶ M}
  {β : (colourPullback (prod.snd S (prod L Y))).obj a ⊗
    (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b ⟶
      (colourPullback (prod.map (𝟙 S) (prod.fst L Y))).obj M}

/-- **Direct images of universal arrows from exterior products.** -/
theorem exists_pushedArrow (hS : IsPerfectArtinStack S)
    (hY : IsUniversallyLeftAdjointable (prod.fst L Y)) (hε : IsDirectImage _ ε)
    (hc : IsDirectImage _ c)
    (hβ : (colourPullback (prod.map (𝟙 S) (prod.fst L Y))).IsUniversalArrowTo β) :
    ∃ α : a ⊗ (colourPullback (prod.snd L Y)).obj P ⟶ (colourPullback (prod.fst L Y)).obj N,
      (colourPullback (prod.snd S (prod L Y))).map α ≫ pullImage (prod.map_snd _ _) c =
        imageProduct Y ε a ≫ β ∧ (colourPullback (prod.fst L Y)).IsUniversalArrowTo α := by
  obtain ⟨α, hα⟩ := (IsDirectImage.pullImage hS (prod.fst L Y) hc _).2 (imageProduct Y ε a ≫ β)
  exact ⟨α, hα, IsDirectImage.isUniversalArrowTo hS hY hβ
    ((IsDirectImage.pullImage hS (prod.snd L Y) hε).whiskerLeft hS a) hc hα⟩

/-- Exterior products with direct images are natural. -/
theorem imageProduct_naturality {P' : sheafColours Y} {b' : sheafColours (prod S Y)}
    {ε' : (colourPullback (prod.snd S Y)).obj P' ⟶ b'} {χ : P' ⟶ P} {ψ : b' ⟶ b}
    (h : (colourPullback (prod.snd S Y)).map χ ≫ ε = ε' ≫ ψ) {a' : sheafColours (prod L Y)}
    (φ : a' ⟶ a) : (colourPullback (prod.snd S (prod L Y))).map
        (φ ⊗ₘ (colourPullback (prod.snd L Y)).map χ) ≫ imageProduct Y ε a =
      imageProduct Y ε' a' ≫ ((colourPullback (prod.snd S (prod L Y))).map φ ⊗ₘ
        (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).map ψ) := by
  have h₁ := map_map_comp_pullImage (prod.map_snd (𝟙 S) (prod.snd L Y)) h
  rw [imageProduct, imageProduct, ← id_tensorHom, ← id_tensorHom, ← δ_natural_assoc,
    Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁, Category.id_comp,
    Category.comp_id]

/-- **Direct images of universal arrows are natural.** -/
theorem pushedArrow_naturality (hS : IsPerfectArtinStack S) (hc : IsDirectImage _ c)
    {α : a ⊗ (colourPullback (prod.snd L Y)).obj P ⟶ (colourPullback (prod.fst L Y)).obj N}
    (hα : (colourPullback (prod.snd S (prod L Y))).map α ≫ pullImage (prod.map_snd _ _) c =
      imageProduct Y ε a ≫ β) {P' : sheafColours Y} {b' : sheafColours (prod S Y)}
    {ε' : (colourPullback (prod.snd S Y)).obj P' ⟶ b'} {a' : sheafColours (prod L Y)}
    {N' : sheafColours L} {M' : sheafColours (prod S L)}
    {c' : (colourPullback (prod.snd S L)).obj N' ⟶ M'}
    {β' : (colourPullback (prod.snd S (prod L Y))).obj a' ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b' ⟶
        (colourPullback (prod.map (𝟙 S) (prod.fst L Y))).obj M'}
    {α' : a' ⊗ (colourPullback (prod.snd L Y)).obj P' ⟶ (colourPullback (prod.fst L Y)).obj N'}
    (hα' : (colourPullback (prod.snd S (prod L Y))).map α' ≫ pullImage (prod.map_snd _ _) c' =
      imageProduct Y ε' a' ≫ β') {χ : P' ⟶ P} {ψ : b' ⟶ b} {φ : a' ⟶ a} {θ : M' ⟶ M} {ν : N' ⟶ N}
    (h₁ : (colourPullback (prod.snd S Y)).map χ ≫ ε = ε' ≫ ψ)
    (h₂ : (colourPullback (prod.snd S L)).map ν ≫ c = c' ≫ θ)
    (h₃ : ((colourPullback (prod.snd S (prod L Y))).map φ ⊗ₘ
      (colourPullback (prod.map (𝟙 S) (prod.snd L Y))).map ψ) ≫ β =
        β' ≫ (colourPullback (prod.map (𝟙 S) (prod.fst L Y))).map θ) :
    (φ ⊗ₘ (colourPullback (prod.snd L Y)).map χ) ≫ α =
      α' ≫ (colourPullback (prod.fst L Y)).map ν := by
  refine (IsDirectImage.pullImage hS (prod.fst L Y) hc _).1 ?_
  have h₄ := map_map_comp_pullImage (prod.map_snd (𝟙 S) (prod.fst L Y)) h₂
  dsimp only
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hα, h₄,
    reassoc_of% hα', reassoc_of% (imageProduct_naturality h₁ φ), h₃]

/-- **Direct images of universal arrows restrict.** -/
theorem restrictPairing_pushedArrow
    {α : a ⊗ (colourPullback (prod.snd L Y)).obj P ⟶ (colourPullback (prod.fst L Y)).obj N}
    (hα : (colourPullback (prod.snd S (prod L Y))).map α ≫ pullImage (prod.map_snd _ _) c =
      imageProduct Y ε a ≫ β) {Y' : Prestack k} (f : Y' ⟶ Y)
    (h₁ : (colourPullback (prod.snd L Y')).obj ((colourPullback f).obj P) =
      (colourPullback (prod.map (𝟙 L) f)).obj ((colourPullback (prod.snd L Y)).obj P))
    (h₂ : (colourPullback (prod.map (𝟙 L) f)).obj ((colourPullback (prod.fst L Y)).obj N) =
      (colourPullback (prod.fst L Y')).obj N)
    (h₃ : (colourPullback (prod.snd S (prod L Y'))).obj
        ((colourPullback (prod.map (𝟙 L) f)).obj a) =
      (colourPullback (prod.map (𝟙 S) (prod.map (𝟙 L) f))).obj
        ((colourPullback (prod.snd S (prod L Y))).obj a))
    (h₄ : (colourPullback (prod.map (𝟙 S) (prod.snd L Y'))).obj
        ((colourPullback (prod.map (𝟙 S) f)).obj b) =
      (colourPullback (prod.map (𝟙 S) (prod.map (𝟙 L) f))).obj
        ((colourPullback (prod.map (𝟙 S) (prod.snd L Y))).obj b))
    (h₅ : (colourPullback (prod.map (𝟙 S) (prod.map (𝟙 L) f))).obj
        ((colourPullback (prod.map (𝟙 S) (prod.fst L Y))).obj M) =
      (colourPullback (prod.map (𝟙 S) (prod.fst L Y'))).obj M) :
    (colourPullback (prod.snd S (prod L Y'))).map
        (restrictPairing (prod.map (𝟙 L) f) α rfl h₁ h₂) ≫ pullImage (prod.map_snd _ _) c =
      imageProduct Y' (pullImage (u := prod.map (𝟙 S) f) (prod.map_snd _ _) ε)
          ((colourPullback (prod.map (𝟙 L) f)).obj a) ≫
        restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) β h₃ h₄ h₅ := by
  have w : prod.snd S (prod L Y') ≫ prod.map (𝟙 L) f =
    prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.snd S (prod L Y) := (prod.map_snd _ _).symm
  have hα' : restrictPairing (prod.snd S (prod L Y)) α rfl rfl rfl ≫
      pullImage (prod.map_snd _ _) c = (𝟙 _ ⊗ₘ pullImage (prod.map_snd _ _) ε) ≫ β := by
    rw [restrictPairing_rfl, Category.assoc, hα, imageProduct, Category.assoc,
      Functor.Monoidal.μ_δ_assoc, id_tensorHom]
  have k' := (congrArg (colourPullback (prod.snd S (prod L Y'))).obj h₁).trans
    (colourPullback_obj_eq w ((colourPullback (prod.snd L Y)).obj P))
  have k'' := (colourPullback_obj_eq w ((colourPullback (prod.fst L Y)).obj N)).symm.trans
    (congrArg (colourPullback (prod.snd S (prod L Y'))).obj h₂)
  have h₆ : prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.fst L Y) =
      prod.map (𝟙 S) (prod.fst L Y') := by
    rw [prod.map_map, prod.map_fst, Category.comp_id, Category.comp_id]
  have h₇ : prod.map (𝟙 S) (prod.map (𝟙 L) f) ≫ prod.map (𝟙 S) (prod.snd L Y) =
      prod.map (𝟙 S) (prod.snd L Y') ≫ prod.map (𝟙 S) f := by
    rw [prod.map_map, prod.map_snd, prod.map_map]
  have e₁ : pullImage (prod.map_snd (𝟙 S) (prod.fst L Y')) c =
      restrictHom (prod.map (𝟙 S) (prod.map (𝟙 L) f)) (pullImage (prod.map_snd _ _) c) k''.symm
        h₅ := by
    rw [pullImage_eq_restrictMap, pullImage_eq_restrictMap, restrictMap_restrictMap h₆]
  have e₂ : pullImage (prod.map_snd (𝟙 S) (prod.snd L Y'))
        (pullImage (u := prod.map (𝟙 S) f) (prod.map_snd _ _) ε) =
      restrictHom (prod.map (𝟙 S) (prod.map (𝟙 L) f)) (pullImage (prod.map_snd _ _) ε) k'
        h₄.symm := by
    simp only [pullImage_eq_restrictMap]
    rw [restrictMap_restrictMap h₇, restrictMap_restrictMap rfl]
  have e₃ : restrictHom (prod.map (𝟙 S) (prod.map (𝟙 L) f))
      (𝟙 ((colourPullback (prod.snd S (prod L Y))).obj a)) h₃ h₃.symm = 𝟙 _ := by
    simp [restrictHom]
  rw [← cancel_epi (μ (colourPullback (prod.snd S (prod L Y'))) _ _), ← Category.assoc,
    ← restrictPairing_rfl, restrictPairing_restrictPairing w,
    ← restrictPairing_restrictPairing (f := prod.map (𝟙 S) (prod.map (𝟙 L) f)) rfl α rfl rfl rfl h₃
      k' k'', e₁, ← restrictPairing_comp, hα', tensorHom_comp_restrictPairing _ _ _ _ _ _ h₃ h₄,
    e₃, ← e₂, imageProduct, Category.assoc, Functor.Monoidal.μ_δ_assoc, id_tensorHom]

section Tuples

variable {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {ι κ : Type u} [Fintype ι]
  [Fintype κ]

/-- **Integrals with a map between the tuples**, followed by a map. -/
theorem integralMap_comp_of_square (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι)
    {a : sheafColours (prod L (tuplesDeRham X ι))} {P : sheafColours (tuplesDeRham X ι)}
    {N N' : sheafColours L} {α : a ⊗ (colourPullback (prod.snd _ _)).obj P ⟶
      (colourPullback (prod.fst L (tuplesDeRham X ι))).obj N}
    {a' : sheafColours (prod L (tuplesDeRham X κ))} {P' : sheafColours (tuplesDeRham X κ)}
    {α' : a' ⊗ (colourPullback (prod.snd _ _)).obj P' ⟶
      (colourPullback (prod.fst L (tuplesDeRham X κ))).obj N'}
    {φ : a' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj a} {χ : P' ⟶ (colourPullback f).obj P}
    {ν : N' ⟶ N} {h₁ h₂} (h : (φ ⊗ₘ (colourPullback (prod.snd _ _)).map χ) ≫
      restrictPairing (prod.map (𝟙 L) f) α rfl h₁ h₂ = α' ≫ (colourPullback (prod.fst _ _)).map ν) :
    (integrate X L κ).map (𝟙 a' ⊗ₘ (colourPullback (prod.snd _ _)).map χ) ≫
        integralMap f ((φ ⊗ₘ eqToHom h₁) ≫ μ (colourPullback _) _ _) ≫
          ((integrateAdjunction X L ι).homEquiv _ _).symm α =
      ((integrateAdjunction X L κ).homEquiv _ _).symm α' ≫ ν := by
  have hw : prod.map (𝟙 L) f ≫ prod.fst L (tuplesDeRham X ι) = prod.fst _ _ :=
    (prod.map_fst _ _).trans (Category.comp_id _)
  refine map_comp_transpose (integrateAdjunction X L ι) (integrateAdjunction X L κ)
    ((colourPullback_comp rfl).symm.trans (congrArg colourPullback hw)) (h₁ := h₂)
      (Eq.trans ?_ h)
  rw [restrictPairing, Category.assoc, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, eqToHom_refl, Category.comp_id]

variable (hS : IsPerfectArtinStack S)

include hS

/-- **Direct images of integrals of exterior products are natural.** -/
theorem exists_integrate_map_comp {P : sheafColours (tuplesDeRham X ι)}
    {b : sheafColours (prod S (tuplesDeRham X ι))} {ε : (colourPullback (prod.snd S _)).obj P ⟶ b}
    (hε : IsDirectImage _ ε) {a : sheafColours (prod L (tuplesDeRham X ι))} {N : sheafColours L}
    {M : sheafColours (prod S L)} {c : (colourPullback (prod.snd S L)).obj N ⟶ M}
    (hc : IsDirectImage _ c)
    {β : (colourPullback (prod.snd S (prod L (tuplesDeRham X ι)))).obj a ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X ι)))).obj b ⟶
        (colourPullback (prod.map (𝟙 S) (prod.fst L (tuplesDeRham X ι)))).obj M}
    {α : a ⊗ (colourPullback (prod.snd L _)).obj P ⟶ (colourPullback (prod.fst L _)).obj N}
    (hα : (colourPullback (prod.snd S (prod L _))).map α ≫ pullImage (prod.map_snd _ _) c =
      imageProduct _ ε a ≫ β)
    {P' : sheafColours (tuplesDeRham X ι)} {b' : sheafColours (prod S (tuplesDeRham X ι))}
    {ε' : (colourPullback (prod.snd S _)).obj P' ⟶ b'}
    {a' : sheafColours (prod L (tuplesDeRham X ι))} {N' : sheafColours L}
    {M' : sheafColours (prod S L)} {c' : (colourPullback (prod.snd S L)).obj N' ⟶ M'}
    {β' : (colourPullback (prod.snd S (prod L (tuplesDeRham X ι)))).obj a' ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X ι)))).obj b' ⟶
        (colourPullback (prod.map (𝟙 S) (prod.fst L (tuplesDeRham X ι)))).obj M'}
    {α' : a' ⊗ (colourPullback (prod.snd L _)).obj P' ⟶ (colourPullback (prod.fst L _)).obj N'}
    (hα' : (colourPullback (prod.snd S (prod L _))).map α' ≫ pullImage (prod.map_snd _ _) c' =
      imageProduct _ ε' a' ≫ β') {φ : a' ⟶ a} {ψ : b' ⟶ b} {θ : M' ⟶ M} {ν : N' ⟶ N}
    (hν : (colourPullback (prod.snd S L)).map ν ≫ c = c' ≫ θ)
    (h : ((colourPullback (prod.snd S (prod L _))).map φ ⊗ₘ
      (colourPullback (prod.map (𝟙 S) (prod.snd L _))).map ψ) ≫ β =
      β' ≫ (colourPullback (prod.map (𝟙 S) (prod.fst L _))).map θ) :
    ∃ χ : P' ⟶ P, (integrate X L ι).map (φ ⊗ₘ (colourPullback (prod.snd _ _)).map χ) ≫
        ((integrateAdjunction X L ι).homEquiv _ _).symm α =
      ((integrateAdjunction X L ι).homEquiv _ _).symm α' ≫ ν := by
  obtain ⟨χ, hχ⟩ := (hε _).2 (ε' ≫ ψ)
  refine ⟨χ, ?_⟩
  rw [← Adjunction.homEquiv_naturality_left_symm, ← Adjunction.homEquiv_naturality_right_symm,
    pushedArrow_naturality hS hc hα hα' hχ hν h]

/-- **Direct images of integrals of exterior products, with a map between the tuples.** -/
theorem exists_integralMap_comp (f : tuplesDeRham X κ ⟶ tuplesDeRham X ι)
    {P : sheafColours (tuplesDeRham X ι)} {b : sheafColours (prod S (tuplesDeRham X ι))}
    {ε : (colourPullback (prod.snd S _)).obj P ⟶ b} (hε : IsDirectImage _ ε)
    {a : sheafColours (prod L (tuplesDeRham X ι))} {N : sheafColours L}
    {M : sheafColours (prod S L)} {c : (colourPullback (prod.snd S L)).obj N ⟶ M}
    (hc : IsDirectImage _ c)
    {β : (colourPullback (prod.snd S (prod L (tuplesDeRham X ι)))).obj a ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X ι)))).obj b ⟶
        (colourPullback (prod.map (𝟙 S) (prod.fst L (tuplesDeRham X ι)))).obj M}
    {α : a ⊗ (colourPullback (prod.snd L _)).obj P ⟶ (colourPullback (prod.fst L _)).obj N}
    (hα : (colourPullback (prod.snd S (prod L _))).map α ≫ pullImage (prod.map_snd _ _) c =
      imageProduct _ ε a ≫ β)
    {P' : sheafColours (tuplesDeRham X κ)} {b' : sheafColours (prod S (tuplesDeRham X κ))}
    {ε' : (colourPullback (prod.snd S _)).obj P' ⟶ b'}
    {a' : sheafColours (prod L (tuplesDeRham X κ))} {N' : sheafColours L}
    {M' : sheafColours (prod S L)} {c' : (colourPullback (prod.snd S L)).obj N' ⟶ M'}
    {β' : (colourPullback (prod.snd S (prod L (tuplesDeRham X κ)))).obj a' ⊗
      (colourPullback (prod.map (𝟙 S) (prod.snd L (tuplesDeRham X κ)))).obj b' ⟶
        (colourPullback (prod.map (𝟙 S) (prod.fst L (tuplesDeRham X κ)))).obj M'}
    {α' : a' ⊗ (colourPullback (prod.snd L _)).obj P' ⟶ (colourPullback (prod.fst L _)).obj N'}
    (hα' : (colourPullback (prod.snd S (prod L _))).map α' ≫ pullImage (prod.map_snd _ _) c' =
      imageProduct _ ε' a' ≫ β')
    {φ : a' ⟶ (colourPullback (prod.map (𝟙 L) f)).obj a}
    {ψ : b' ⟶ (colourPullback (prod.map (𝟙 S) f)).obj b} {θ : M' ⟶ M} {ν : N' ⟶ N}
    (hν : (colourPullback (prod.snd S L)).map ν ≫ c = c' ≫ θ)
    {h₁ : (colourPullback (prod.snd L _)).obj ((colourPullback f).obj P) =
      (colourPullback (prod.map (𝟙 L) f)).obj ((colourPullback (prod.snd L _)).obj P)}
    {h₃ h₄ h₅}
    (h : ((colourPullback (prod.snd S (prod L _))).map φ ⊗ₘ
      (colourPullback (prod.map (𝟙 S) (prod.snd L _))).map ψ) ≫
        restrictPairing (prod.map (𝟙 S) (prod.map (𝟙 L) f)) β h₃ h₄ h₅ =
      β' ≫ (colourPullback (prod.map (𝟙 S) (prod.fst L _))).map θ) :
    ∃ χ : P' ⟶ (colourPullback f).obj P,
      (integrate X L κ).map (𝟙 a' ⊗ₘ (colourPullback (prod.snd _ _)).map χ) ≫
        integralMap f ((φ ⊗ₘ eqToHom h₁) ≫ μ (colourPullback _) _ _) ≫
          ((integrateAdjunction X L ι).homEquiv _ _).symm α =
      ((integrateAdjunction X L κ).homEquiv _ _).symm α' ≫ ν := by
  obtain ⟨χ, hχ⟩ := (IsDirectImage.pullImage hS f hε _).2 (ε' ≫ ψ)
  have h₂ : (colourPullback (prod.map (𝟙 L) f)).obj ((colourPullback (prod.fst L _)).obj N) =
      (colourPullback (prod.fst L _)).obj N :=
    (colourPullback_obj_of_comp ((prod.map_fst _ _).trans (Category.comp_id _)) N).symm
  exact ⟨χ, integralMap_comp_of_square f (h₁ := h₁) (h₂ := h₂)
    (pushedArrow_naturality hS hc (restrictPairing_pushedArrow hα f h₁ h₂ h₃ h₄ h₅) hα' hχ hν h)⟩

end Tuples

end SatakeTheory.MainEquivalence

end

import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedImages
import Canon.Lemmas.MainEquivalence.Reducible.DualArrows
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.ExteriorHoms

/-!
# Duality for exterior products

Let `K` be the homology along the projection `G × T ⟶ G` of the product of a sheaf `W` with a dual
and a sheaf `P` on `T`.  Then the maps `K ⊗ A ⟶ Z` are the maps from the exterior product of `A`
with `P` to the product of the dual of `W` with `Z`.  This is natural for maps of the second factor,
and a further factor of `W` acts first.

## Main definitions

* `SatakeTheory.MainEquivalence.pullProducts`: products with a sheaf pull back to products.
* `SatakeTheory.MainEquivalence.dualHom`: the duality.

## Main results

* `SatakeTheory.MainEquivalence.dualHom_map`: the duality is natural.
* `SatakeTheory.MainEquivalence.evaluate_dualHom_symm`: a further factor.
-/

noncomputable section

universe u

open CategoryTheory Function MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  SatakeTheory SatakeTheory.CoarseFunctor _root_.MainEquivalence

namespace SatakeTheory.MainEquivalence

section General

variable {𝒜 𝒞 𝒟 : Type*} [Category* 𝒜] [Category* 𝒞] [Category* 𝒟] [MonoidalCategory 𝒞]
  [MonoidalCategory 𝒟]

/-- Products with a sheaf pull back to products. -/
def pullTensor {F : 𝒜 ⥤ 𝒞} {G : 𝒞 ⥤ 𝒟} [G.OplaxMonoidal] {F' : 𝒜 ⥤ 𝒟} (e : F ⋙ G ⟶ F') {W : 𝒞}
    {W' : 𝒟} (φ : G.obj W ⟶ W') : (F ⋙ tensorLeft W) ⋙ G ⟶ F' ⋙ tensorLeft W' where
  app Z := δ G W (F.obj Z) ≫ (φ ⊗ₘ e.app Z)
  naturality Z Z' f := by
    have h := e.naturality f
    dsimp at h ⊢
    rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, Category.assoc, ← id_tensorHom,
      ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h, Category.id_comp,
      Category.comp_id]

/-- A further factor of a product is a factor of the other one. -/
def splitTensor {F : 𝒞 ⥤ 𝒟} [F.LaxMonoidal] {L : 𝒞} {V W : 𝒟} (j : V ⟶ W ⊗ F.obj L) :
    F ⋙ tensorLeft V ⟶ tensorLeft L ⋙ F ⋙ tensorLeft W where
  app Z := j ▷ F.obj Z ≫ (α_ _ _ _).hom ≫ W ◁ μ F L Z
  naturality Z Z' f := by simp [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp]

end General

variable {k : Type u} [Field k] [CharZero k] {G T T' : Prestack k}

/-- Products with a sheaf on `G × T` pull back to products. -/
def pullProducts {f : T' ⟶ T} {W : sheafColours (prod G T)} {W' : sheafColours (prod G T')}
    (φ : (colourPullback (prod.map (𝟙 G) f)).obj W ⟶ W') :
    (colourPullback (prod.fst G T) ⋙ tensorLeft W) ⋙ colourPullback (prod.map (𝟙 G) f) ⟶
      colourPullback (prod.fst G T') ⋙ tensorLeft W' :=
  pullTensor (F := colourPullback (prod.fst G T)) (G := colourPullback (prod.map (𝟙 G) f))
    (eqToHom ((colourPullback_comp rfl).symm.trans
      (congrArg colourPullback (prodMap_id_fst G f)))) φ

theorem pullProducts_app {f : T' ⟶ T} {W : sheafColours (prod G T)} {W' : sheafColours (prod G T')}
    (φ : (colourPullback (prod.map (𝟙 G) f)).obj W ⟶ W') (Z : sheafColours G) :
    (pullProducts φ).app Z = δ (colourPullback (prod.map (𝟙 G) f)) W _ ≫
      (φ ⊗ₘ eqToHom (colourPullback_obj_of_comp (prodMap_id_fst G f) Z).symm) :=
  congrArg (fun a => _ ≫ (φ ⊗ₘ a)) (eqToHom_app _ Z)

section Duality

variable {W W' : sheafColours (prod G T)} [ExactPairing W' W] {P : sheafColours T}
  {K : sheafColours G}
  {x : W ⊗ (colourPullback (prod.snd G T)).obj P ⟶ (colourPullback (prod.fst G T)).obj K}
  (hx : IsTensorUniversal (colourPullback (prod.fst G T)) x)

/-- **Duality**: maps from the product of `A` with the integral of `W ⊗ P`. -/
def dualHom (A Z : sheafColours G) :
    (K ⊗ A ⟶ Z) ≃ ExteriorHom (𝟙 G) A P (W' ⊗ (colourPullback (prod.fst G T)).obj Z) :=
  (hx.dualEquiv A Z).trans ExteriorHom.ofHom

theorem dualHom_comp {A Z Z' : sheafColours G} (g : K ⊗ A ⟶ Z) (f : Z ⟶ Z') :
    dualHom hx (W' := W') A Z' (g ≫ f) = dualHom hx A Z g ≫
      (colourPullback (prod.map (𝟙 G) (𝟙 T))).map (W' ◁ (colourPullback (prod.fst G T)).map f) :=
  (congrArg ExteriorHom.ofHom (hx.dualEquiv_comp g f)).trans (ExteriorHom.ofHom_comp _ _)

theorem dualHom_whiskerLeft {A A' Z : sheafColours G} (f : A' ⟶ A) (g : K ⊗ A ⟶ Z) :
    dualHom hx (W' := W') A' Z (K ◁ f ≫ g) =
      (colourPullback (prod.fst G T)).map f ▷ _ ≫ dualHom hx A Z g :=
  (congrArg ExteriorHom.ofHom (hx.dualEquiv_whiskerLeft f g)).trans (ExteriorHom.comp_ofHom _ _)

/-- **Duality is natural** for maps of tuples. -/
theorem dualHom_map {f : T' ⟶ T} {W₁ W₁' : sheafColours (prod G T')} [ExactPairing W₁' W₁]
    {P₁ : sheafColours T'} {K₁ : sheafColours G}
    {x₁ : W₁ ⊗ (colourPullback (prod.snd G T')).obj P₁ ⟶ (colourPullback (prod.fst G T')).obj K₁}
    (hx₁ : IsTensorUniversal (colourPullback (prod.fst G T')) x₁)
    {φ : W₁ ⟶ (colourPullback (prod.map (𝟙 G) f)).obj W}
    {φ' : (colourPullback (prod.map (𝟙 G) f)).obj W' ⟶ W₁'}
    (hφ : φ ▷ (colourPullback (prod.map (𝟙 G) f)).obj W' ≫
      mapPairing (colourPullback (prod.map (𝟙 G) f)) (ε_ W' W) = W₁ ◁ φ' ≫ ε_ W₁' W₁)
    (p : P₁ ⟶ (colourPullback f).obj P) {k : K₁ ⟶ K}
    (hk : x₁ ≫ (colourPullback (prod.fst G T')).map k =
      arrowMul (colourPullback (prod.map (𝟙 G) f)) φ (pullCrystals G p) ≫
        (colourPullback (prod.map (𝟙 G) f)).map x ≫
          eqToHom (colourPullback_obj_of_comp (prodMap_id_fst G f) K).symm)
    {A Z : sheafColours G} (g : K ⊗ A ⟶ Z) :
    dualHom hx₁ A Z (k ▷ A ≫ g) =
      ExteriorHom.along (M := W₁' ⊗ (colourPullback (prod.fst G T')).obj Z)
        (M' := W' ⊗ (colourPullback (prod.fst G T)).obj Z) f p ((pullProducts φ').app Z)
          (dualHom hx A Z g) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_of_comp (prodMap_id_fst G f)
  have he' : e.inv.app A = eqToHom (colourPullback_obj_of_comp (prodMap_id_fst G f) A) := by
    rw [← cancel_epi (e.hom.app A), Iso.hom_inv_id_app, he, eqToHom_trans, eqToHom_refl]
  have h := hx.dualEquiv_map e hx₁ hφ (q := pullCrystals G p) (k := k) (by rw [he]; exact hk) g
  rw [he, he'] at h
  refine (congrArg ExteriorHom.ofHom h).trans ((congrArg ExteriorHom.ofHom ?_).trans
    (ExteriorHom.along_ofHom f p _ _).symm)
  rw [pullProducts_app]
  rfl

/-- **Duality in two factors.** -/
theorem evaluate_dualHom_symm {V V' : sheafColours (prod G T)} [ExactPairing V' V]
    {K' : sheafColours G}
    {y : V ⊗ (colourPullback (prod.snd G T)).obj P ⟶ (colourPullback (prod.fst G T)).obj K'}
    (hy : IsTensorUniversal (colourPullback (prod.fst G T)) y) {L L' : sheafColours G}
    [ExactPairing L' L] {i : (colourPullback (prod.fst G T)).obj L ⊗ W ⟶ V}
    {j : V' ⟶ W' ⊗ (colourPullback (prod.fst G T)).obj L'}
    (h : i ▷ V' ≫ ε_ V' V = (α_ _ _ _).hom ≫ (colourPullback (prod.fst G T)).obj L ◁ evaluate j ≫
      mapPairing (colourPullback (prod.fst G T)) (ε_ L' L)) {τ : L ⊗ K ⟶ K'}
    (hτ : arrowMul (colourPullback (prod.fst G T)) (𝟙 ((colourPullback (prod.fst G T)).obj L)) x ≫
      (colourPullback (prod.fst G T)).map τ = (α_ _ _ _).inv ≫ i ▷ _ ≫ y) {A Z : sheafColours G}
    (r : ExteriorHom (𝟙 G) A P (V' ⊗ (colourPullback (prod.fst G T)).obj Z)) :
    evaluate ((dualHom hx A (L' ⊗ Z)).symm (ExteriorHom.along
      (M := W' ⊗ (colourPullback (prod.fst G T)).obj (L' ⊗ Z)) (𝟙 T)
        (eqToHom (colourPullback_obj_of_id rfl P).symm)
          (eqToHom (colourPullback_obj_of_id (prodMap_eq_id rfl) _) ≫ (splitTensor j).app Z) r)) =
      (α_ _ _ _).inv ≫ τ ▷ A ≫ (dualHom hy A Z).symm r := by
  obtain ⟨r, rfl⟩ := ExteriorHom.ofHom.surjective r
  refine (congrArg (fun a => evaluate ((dualHom hx A (L' ⊗ Z)).symm a))
    (ExteriorHom.along_id r _)).trans ?_
  have h₁ {V V' : sheafColours (prod G T)} [ExactPairing V' V] {K : sheafColours G}
      {y : V ⊗ (colourPullback (prod.snd G T)).obj P ⟶ (colourPullback (prod.fst G T)).obj K}
      (hy : IsTensorUniversal (colourPullback (prod.fst G T)) y) {A Z}
      (r : _ ⟶ V' ⊗ (colourPullback (prod.fst G T)).obj Z) :
      (dualHom hy A Z).symm (ExteriorHom.ofHom r) = (hy.dualEquiv A Z).symm r :=
    congrArg (hy.dualEquiv A Z).symm (ExteriorHom.ofHom.symm_apply_apply r)
  rw [h₁, h₁]
  exact hx.evaluate_dualEquiv_symm hy h hτ r

end Duality

end SatakeTheory.MainEquivalence

end

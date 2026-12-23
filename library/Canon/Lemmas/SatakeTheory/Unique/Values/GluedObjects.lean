import Canon.Lemmas.SatakeTheory.Unique.Values.TriangulatedGluing
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Gluing isomorphisms over two opens in triangulated categories

Let two restrictions of a triangulated category have fully faithful right adjoints and detect zero
objects together, and let the extension from the first part keep the objects that vanish on the
second.  Then objects with isomorphisms over both parts that agree where both are defined are
isomorphic: both are the fibre of one map.

## Main results

* `SatakeTheory.exists_iso_of_square`: isomorphisms of restrictions from a square of functors.
* `SatakeTheory.nonempty_iso_of_locally`: gluing isomorphisms.
-/

open CategoryTheory Limits Pretriangulated

/-- Isomorphisms lift along a functor that is bijective on the maps between some objects. -/
theorem CategoryTheory.Functor.exists_mapIso_eq {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {P : ObjectProperty C}
    (h : ∀ {A B}, P A → P B → Function.Bijective (F.map : (A ⟶ B) → _)) {M N : C} (hM : P M)
    (hN : P N) (e : F.obj M ≅ F.obj N) : ∃ i : M ≅ N, F.mapIso i = e := by
  have : (P.ι ⋙ F).Full :=
    ⟨fun {A B} f => ((h A.2 B.2).2 f).imp' ObjectProperty.homMk fun _ e => e⟩
  have : (P.ι ⋙ F).Faithful := ⟨fun {A B} _ _ e => ObjectProperty.hom_ext _ ((h A.2 B.2).1 e)⟩
  let e' : (P.ι ⋙ F).obj ⟨M, hM⟩ ≅ (P.ι ⋙ F).obj ⟨N, hN⟩ := e
  exact ⟨P.ι.mapIso ((P.ι ⋙ F).preimageIso e'), Iso.ext ((P.ι ⋙ F).map_preimage e'.hom)⟩

namespace SatakeTheory

/-- Isomorphisms lift in a square of functors, compatibly with maps to a third object. -/
theorem exists_iso_of_square {𝒟 𝒰 𝒢 𝒬 : Type*} [Category* 𝒟] [Category* 𝒰] [Category* 𝒢]
    [Category* 𝒬] {J : 𝒟 ⥤ 𝒰} {Q : 𝒰 ⥤ 𝒬} {G : 𝒟 ⥤ 𝒢} {U : 𝒢 ⥤ 𝒬} (θ : J ⋙ Q ≅ G ⋙ U)
    {P : ObjectProperty 𝒰} (hQ : ∀ {A B}, P A → P B → Function.Bijective (Q.map : (A ⟶ B) → _))
    {M N : 𝒟} (hM : P (J.obj M)) (hN : P (J.obj N)) (ψ : G.obj M ≅ G.obj N) :
    ∃ i : J.obj M ≅ J.obj N, ∀ {L : 𝒟} (f : M ⟶ L) (b : N ⟶ L), J.map f = i.hom ≫ J.map b →
      U.map (G.map f) = U.map (ψ.hom ≫ G.map b) := by
  obtain ⟨i, hi⟩ := Q.exists_mapIso_eq hQ hM hN (θ.app M ≪≫ U.mapIso ψ ≪≫ (θ.app N).symm)
  have hi' : Q.map i.hom = θ.hom.app M ≫ U.map ψ.hom ≫ θ.inv.app N := congrArg Iso.hom hi
  refine ⟨i, fun {L} f b h => (cancel_epi (θ.hom.app M)).1 ?_⟩
  have hf : Q.map (J.map f) ≫ θ.hom.app L = θ.hom.app M ≫ U.map (G.map f) := θ.hom.naturality f
  have hb : Q.map (J.map b) ≫ θ.hom.app L = θ.hom.app N ≫ U.map (G.map b) := θ.hom.naturality b
  rw [← hf, h, Q.map_comp, hi', Category.assoc, hb, U.map_comp]
  simp

/-- A map on a part, as a map to an object extended from the part. -/
theorem map_homEquiv {𝒟 𝒰 : Type*} [Category* 𝒟] [Category* 𝒰] {J : 𝒟 ⥤ 𝒰} {R : 𝒰 ⥤ 𝒟}
    (adj : J ⊣ R) [R.Full] [R.Faithful] {M N : 𝒟} (i : J.obj M ⟶ J.obj N) :
    J.map (adj.homEquiv M (J.obj N) i) = i ≫ J.map (adj.unit.app N) := by
  rw [← cancel_mono (adj.counit.app (J.obj N)), Category.assoc, adj.left_triangle_components,
    Category.comp_id]
  exact (adj.homEquiv_counit ..).symm.trans ((adj.homEquiv M (J.obj N)).symm_apply_apply i)

variable {𝒟 : Type*} [Category* 𝒟] [HasZeroObject 𝒟] [Preadditive 𝒟] [HasShift 𝒟 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [Pretriangulated 𝒟]

/-- Distinguished triangles with the same second map have isomorphic first objects. -/
theorem nonempty_iso_of_distinguished {X X' Y Z : 𝒟} {f : X ⟶ Y} {f' : X' ⟶ Y} {g : Y ⟶ Z}
    {δ : Z ⟶ X⟦(1 : ℤ)⟧} {δ' : Z ⟶ X'⟦(1 : ℤ)⟧} (hT : Triangle.mk f g δ ∈ distTriang 𝒟)
    (hT' : Triangle.mk f' g δ' ∈ distTriang 𝒟) : Nonempty (X ≅ X') :=
  ⟨(shiftFunctor 𝒟 (1 : ℤ)).preimageIso (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _
    (rot_of_distTriang _ hT) (rot_of_distTriang _ hT') (Iso.refl Y) (Iso.refl Z)
      ((Category.comp_id g).trans (Category.id_comp g).symm)))⟩

variable {𝒰 𝒰' : Type*} [Category* 𝒰] [Category* 𝒰'] [HasZeroObject 𝒰] [HasZeroObject 𝒰']
  [Preadditive 𝒰] [Preadditive 𝒰'] [HasShift 𝒰 ℤ] [HasShift 𝒰' ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒰 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒰' n).Additive]
  [Pretriangulated 𝒰] [Pretriangulated 𝒰'] {J : 𝒟 ⥤ 𝒰} [J.CommShift ℤ] [J.IsTriangulated]
  {R : 𝒰 ⥤ 𝒟} (adj : J ⊣ R) [R.Full] [R.Faithful] {J' : 𝒟 ⥤ 𝒰'} [J'.CommShift ℤ]
  [J'.IsTriangulated] {R' : 𝒰' ⥤ 𝒟} (adj' : J' ⊣ R') [R'.Full] [R'.Faithful]

include adj adj'

/-- **Gluing isomorphisms over two opens**, which agree after composition with maps to the extension
of the restriction to the intersection. -/
theorem nonempty_iso_of_locally (hz : ∀ K, IsZero (J.obj K) → IsZero (J'.obj K) → IsZero K)
    (hz' : ∀ K, IsZero (J'.obj K) → IsZero (J'.obj (R.obj (J.obj K)))) {M N : 𝒟}
    (i : J.obj M ≅ J.obj N) (i' : J'.obj M ≅ J'.obj N)
    (h : ∀ (f g : M ⟶ R.obj (J.obj (R'.obj (J'.obj N))))
      (b : N ⟶ R.obj (J.obj (R'.obj (J'.obj N)))),
        J.map f = i.hom ≫ J.map b → J'.map g = i'.hom ≫ J'.map b → f = g) : Nonempty (M ≅ N) := by
  have hJ {K L : 𝒟} (f : K ⟶ L) (h₁ : IsIso (J.map f)) (h₂ : IsIso (J'.map f)) : IsIso f := by
    obtain ⟨C, u, v, hT⟩ := distinguished_cocone_triangle f
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hz C
      (Triangle.isZero₃_of_isIso₁ _ (J.map_distinguished _ hT) h₁)
      (Triangle.isZero₃_of_isIso₁ _ (J'.map_distinguished _ hT) h₂))
  let _ := adj.rightAdjointCommShift ℤ
  have := adj.commShift_of_leftAdjoint ℤ
  have := adj.isTriangulated_rightAdjoint
  let b := adj'.unit.app N
  have hd : IsIso (J'.map (R.map (J.map b))) := by
    obtain ⟨C, u, v, hT⟩ := distinguished_cocone_triangle b
    exact (Triangle.isZero₃_iff_isIso₁ _ (J'.map_distinguished _ (R.map_distinguished _
      (J.map_distinguished _ hT)))).1 (hz' C (Triangle.isZero₃_of_isIso₁ _
        (J'.map_distinguished _ hT) (inferInstanceAs (IsIso (J'.map (adj'.unit.app N))))))
  have hb : adj.unit.app N ≫ R.map (J.map b) = b ≫ adj.unit.app _ := adj.unit_naturality b
  have key {K : 𝒟} (j : J.obj K ≅ J.obj N) (j' : J'.obj K ≅ J'.obj N)
      (e : adj.homEquiv K (J.obj N) j.hom ≫ R.map (J.map b) =
        adj'.homEquiv K (J'.obj N) j'.hom ≫ adj.unit.app _) :=
    exists_iso_of_locally (𝟭 𝒟) J J' hJ e (by rw [map_homEquiv]; infer_instance)
      (inferInstanceAs (IsIso (J.map (adj.unit.app _)))) (by rw [map_homEquiv]; infer_instance) hd
  obtain ⟨c, e, e', δ, ⟨u⟩, hT⟩ := key i i' (h _ _ (adj.unit.app N ≫ R.map (J.map b))
    (by rw [J.map_comp, map_homEquiv, Category.assoc, J.map_comp])
    (by rw [J'.map_comp, map_homEquiv, Category.assoc, hb, J'.map_comp]))
  obtain ⟨c', e₁, e₁', δ', ⟨u'⟩, hT'⟩ := key (Iso.refl _) (Iso.refl _)
    ((congrArg (· ≫ _) (adj.homEquiv_id N)).trans
      (hb.trans (congrArg (· ≫ _) (adj'.homEquiv_id N)).symm))
  obtain ⟨a⟩ := nonempty_iso_of_distinguished hT hT'
  exact ⟨u ≪≫ a ≪≫ u'.symm⟩

end SatakeTheory

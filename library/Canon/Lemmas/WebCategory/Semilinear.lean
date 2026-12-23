/-
Endomorphisms of the scalars act on categories of planar webs.
-/
import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Skein.Spider.PlanarWeb
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Webs under an endomorphism of the scalars

An endomorphism `σ` of the ring of scalars acts on the coefficients of combinations of webs.  When
it sends relations to relations it gives an additive monoidal functor from the category of webs to
itself, which is semilinear for `σ`.

* `Skein.PlanarWebSignature.mapCoeff`: the action on combinations of lists of layers.
* `Skein.PlanarWebCategory.twist`: the functor.
* `Skein.PlanarWebCategory.two_nsmul_eq_zero_of_twist`: an additive monoidal functor takes other
  values on closed webs after it, if `σ` changes the sign of a square root of `-1`.
-/

universe u

open CategoryTheory MonoidalCategory PresentedBicategory

namespace Skein

namespace PlanarWebSignature

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} (σ : K →+* K)

/-- The endomorphism `σ` applied to the coefficients of a combination of lists of layers. -/
noncomputable def mapCoeff : S.Diagram K →+* S.Diagram K :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.toRingHom.comp
    (MonoidAlgebra.mapRingHom (FreeMonoid S.Layer) σ)).comp
      FreeAlgebra.equivMonoidAlgebraFreeMonoid.toRingHom

/-- A layer has coefficient one. -/
@[simp]
theorem mapCoeff_ι (x : S.Layer) : mapCoeff σ (FreeAlgebra.ι K x) = FreeAlgebra.ι K x := by
  simp [mapCoeff, FreeAlgebra.equivMonoidAlgebraFreeMonoid]

/-- The action on scalars. -/
@[simp]
theorem mapCoeff_algebraMap (c : K) :
    mapCoeff σ (algebraMap K (S.Diagram K) c) = algebraMap K (S.Diagram K) (σ c) := by
  rw [← FreeAlgebra.equivMonoidAlgebraFreeMonoid.symm.commutes (σ c)]
  simp [mapCoeff]

/-- A layer given by its parts has coefficient one. -/
@[simp]
theorem mapCoeff_layer (l : List S.Colour) (p : S.Piece) (r : List S.Colour) :
    mapCoeff σ (layer K l p r) = layer K l p r :=
  mapCoeff_ι σ _

/-- The action is semilinear. -/
theorem mapCoeff_smul (c : K) (m : S.Diagram K) :
    mapCoeff σ (c • m) = σ c • mapCoeff σ m := by
  rw [Algebra.smul_def, map_mul, mapCoeff_algebraMap, ← Algebra.smul_def]

/-- A list of layers has coefficient one. -/
@[simp]
theorem mapCoeff_layerProd (d : List S.Layer) :
    mapCoeff σ (layerProd K d) = layerProd K d := by
  rw [layerProd, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => mapCoeff_ι σ x

/-- The action commutes with a linear substitution of layers that has integral coefficients. -/
theorem mapCoeff_algHom {T : PlanarWebSignature} (f : S.Diagram K →ₐ[K] T.Diagram K)
    (hf : ∀ x, mapCoeff σ (f (FreeAlgebra.ι K x)) = f (FreeAlgebra.ι K x)) (m : S.Diagram K) :
    mapCoeff σ (f m) = f (mapCoeff σ m) := by
  induction m using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 x => rw [hf, mapCoeff_ι]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

/-- The action commutes with strands on the two sides. -/
theorem mapCoeff_whisk (l r : List S.Colour) (m : S.Diagram K) :
    mapCoeff σ (whisk K l r m) = whisk K l r (mapCoeff σ m) :=
  mapCoeff_algHom σ (whisk K l r) (by simp) m

/-- Combinations of webs go to combinations of webs. -/
theorem mapCoeff_mem {s t : List S.Colour} {m : S.Diagram K} (hm : m ∈ webSpan K s t) :
    mapCoeff σ m ∈ webSpan K s t := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨d, hd, rfl⟩ := hm
    exact (mapCoeff_layerProd σ d).symm ▸ prod_mem_cells hd
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mapCoeff_smul]; exact Submodule.smul_mem _ _ ha

end PlanarWebSignature

open PlanarWebSignature

namespace PlanarWebCategory

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K} (σ : K →+* K)
  (h : ∀ s t, ∀ m ∈ rel s t, mapCoeff σ m ∈ rel s t)

include h in
/-- Consequences of the relations go to consequences of the relations. -/
theorem mapCoeff_mem_ideal {s t : List S.Colour} {m : S.Diagram K}
    (hm : m ∈ ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod (allRelations rel) () s t) :
    mapCoeff σ m ∈
      ideal K (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod (allRelations rel) () s t := by
  induction hm using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨u, v, x, y, ρ, α, β, hρ, hc, hα, hβ, rfl⟩ := hm
    refine Submodule.subset_span ⟨u, v, x, y, mapCoeff σ ρ, mapCoeff σ α, mapCoeff σ β, ?_,
      mapCoeff_mem σ hc, mapCoeff_mem σ hα, mapCoeff_mem σ hβ, ?_⟩
    · obtain (⟨a, b, hab, rfl⟩ | hr) | ⟨p, g, q, g', r, h₁, h₂, rfl⟩ := hρ
      · exact .inl (.inl ⟨a, b, hab, by simp⟩)
      · exact .inl (.inr (h _ _ _ hr))
      · exact .inr ⟨p, g, q, g', r, h₁, h₂, by simp⟩
    · rw [map_mul, map_mul, mapCoeff_whisk]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mapCoeff_smul]; exact Submodule.smul_mem _ _ ha

/-- The functor that applies `σ`, which sends relations to relations, to the coefficients of
webs. -/
noncomputable def twist : PlanarWebCategory S rel ⥤ PlanarWebCategory S rel where
  obj X := X
  map f := Quotient.liftOn' f
    (fun m => Hom₂.mk (allRelations rel) (mapCoeff σ m.1) (mapCoeff_mem σ m.2)) fun _ _ hm =>
      Hom₂.mk_eq_mk_iff.2 (by
        have hd := (Submodule.quotientRel_def _).1 hm
        rw [← map_sub]
        exact mapCoeff_mem_ideal σ h hd)
  map_id _ := Hom₂.mk_congr (map_one _)
  map_comp f g := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    exact Hom₂.mk_congr (map_mul _ m n)

/-- The value on a combination of webs. -/
theorem twist_homMk {s t : PlanarWebCategory S rel} {m : S.Diagram K}
    (hm : m ∈ webSpan K s.word t.word) :
    (twist σ h).map (homMk m hm : s ⟶ t) = homMk (mapCoeff σ m) (mapCoeff_mem σ hm) := rfl

/-- The functor is semilinear. -/
theorem twist_smul {s t : PlanarWebCategory S rel} (c : K) (f : s ⟶ t) :
    (twist σ h).map (c • f) = σ c • (twist σ h).map f := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  exact Hom₂.mk_congr (mapCoeff_smul σ c m)

/-- The functor is additive. -/
instance : (twist σ h).Additive where
  map_add {_ _ f g} := by
    obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
    obtain ⟨n, hn, rfl⟩ := Hom₂.exists_mk g
    exact Hom₂.mk_congr (map_add _ m n)

/-- The functor fixes the empty web between equal words. -/
theorem twist_eqToHom {s t : PlanarWebCategory S rel} (e : s = t) :
    (twist σ h).map (eqToHom e) = eqToHom e := by
  subst e
  exact (twist σ h).map_id _

/-- The functor fixes a vertex. -/
theorem twist_vertex (v : S.Vertex) : (twist σ h).map (vertex rel v) = vertex rel v :=
  ((twist σ h).map_comp (pieceHom rel [] (.vertex v) []) (eqToHom _)).trans
    (congrArg₂ (fun f g => f ≫ g) (homMk_congr (mapCoeff_ι σ _)) (twist_eqToHom σ h _))

/-- The functor commutes with strands on the left. -/
theorem twist_whiskerLeft (X : PlanarWebCategory S rel) {Y Z : PlanarWebCategory S rel}
    (f : Y ⟶ Z) : (twist σ h).map (X ◁ f) = X ◁ (twist σ h).map f := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  exact Hom₂.mk_congr (mapCoeff_whisk σ _ _ m)

/-- The functor commutes with strands on the right. -/
theorem twist_whiskerRight {Y Z : PlanarWebCategory S rel} (f : Y ⟶ Z)
    (X : PlanarWebCategory S rel) : (twist σ h).map (f ▷ X) = (twist σ h).map f ▷ X := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  exact Hom₂.mk_congr (mapCoeff_whisk σ _ _ m)

/-- The functor is strictly monoidal. -/
noncomputable instance : (twist σ h).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f X =>
        ((Category.comp_id _).trans (twist_whiskerRight σ h f X).symm).trans
          (Category.id_comp _).symm
      μIso_hom_natural_right := fun X f =>
        ((Category.comp_id _).trans (twist_whiskerLeft σ h X f).symm).trans
          (Category.id_comp _).symm
      associativity := fun X Y Z => by
        refine Eq.trans (congrArg (fun g => 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ g)
          (twist_eqToHom σ h (congrArg mk (List.append_assoc X.word Y.word Z.word)))) ?_
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
        simp
      left_unitality := fun X => by
        refine Eq.trans ?_ (congrArg (fun g => 𝟙 (𝟙_ _) ▷ X ≫ 𝟙 (𝟙_ _ ⊗ X) ≫ g)
          (twist_eqToHom σ h (congrArg mk (List.nil_append X.word)))).symm
        change (λ_ X).hom = 𝟙 (𝟙_ _) ▷ X ≫ 𝟙 (𝟙_ _ ⊗ X) ≫ (λ_ X).hom
        simp
      right_unitality := fun X => by
        refine Eq.trans ?_ (congrArg (fun g => X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 (X ⊗ 𝟙_ _) ≫ g)
          (twist_eqToHom σ h (congrArg mk (List.append_nil X.word)))).symm
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ _) ≫ 𝟙 (X ⊗ 𝟙_ _) ≫ (ρ_ X).hom
        simp }

section Values

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {D : Type*} [Category* D] [MonoidalCategory D]

/-- Isomorphic monoidal functors have the same values on endomorphisms of the unit. -/
theorem value_eq_of_iso {C : Type*} [Category* C] [MonoidalCategory C] {F G : C ⥤ D} [F.Monoidal]
    [G.Monoidal] (e : F ≅ G) (f : 𝟙_ C ⟶ 𝟙_ C) :
    ε F ≫ F.map f ≫ η F = ε G ≫ G.map f ≫ η G := by
  have h : (ε F ≫ F.map f ≫ η F) ≫ ε F ≫ e.hom.app _ ≫ η G =
      (ε F ≫ e.hom.app _ ≫ η G) ≫ ε G ≫ G.map f ≫ η G := by simp
  rw [RibbonCategory.tensorUnit_end_comm (ε F ≫ e.hom.app _ ≫ η G)] at h
  simpa using congrArg (· ≫ ε G ≫ e.inv.app _ ≫ η F) h

variable [Preadditive D] (F : PlanarWebCategory S rel ⥤ D) [F.Monoidal] [F.Additive] {c : K}

/-- If `σ` changes the sign of a square root of `-1`, then an additive monoidal functor has other
values on closed webs after the twist, unless `2` is zero. -/
theorem two_nsmul_eq_zero_of_twist (hc : c * c = -1) (hσ : σ c = -c)
    (hF : ∀ f : 𝟙_ (PlanarWebCategory S rel) ⟶ 𝟙_ _,
      ε (twist σ h ⋙ F) ≫ (twist σ h ⋙ F).map f ≫ η (twist σ h ⋙ F) = ε F ≫ F.map f ≫ η F) :
    2 • 𝟙 (𝟙_ D) = 0 := by
  have hε : ε (twist σ h ⋙ F) = ε F :=
    (congrArg (ε F ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hη : η (twist σ h ⋙ F) = η F :=
    (congrArg (fun g : F.obj (𝟙_ _) ⟶ F.obj (𝟙_ _) => g ≫ η F) (F.map_id _)).trans
      (Category.id_comp _)
  obtain ⟨i, hi, ht⟩ : ∃ i : 𝟙_ (PlanarWebCategory S rel) ⟶ 𝟙_ _,
      i ≫ i = -𝟙 _ ∧ (twist σ h).map i = -i :=
    ⟨c • 𝟙 _, by rw [Linear.smul_comp, Category.id_comp, smul_smul, hc, neg_one_smul],
      (twist_smul σ h c (𝟙 _)).trans ((congrArg (σ c • ·) ((twist σ h).map_id _)).trans
        (by rw [hσ, neg_smul]; rfl))⟩
  have key : ε F ≫ F.map (-i) ≫ η F = ε F ≫ F.map i ≫ η F := by
    have := hF i
    rwa [hε, hη, Functor.comp_map, ht] at this
  rw [F.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, neg_eq_iff_add_eq_zero] at key
  have hsq : (ε F ≫ F.map i ≫ η F) ≫ ε F ≫ F.map i ≫ η F = -𝟙 (𝟙_ D) := by
    simp only [Category.assoc, Functor.Monoidal.η_ε_assoc]
    rw [← F.map_comp_assoc, hi, F.map_neg, F.map_id]
    simp
  have h2 := congrArg (· ≫ ε F ≫ F.map i ≫ η F) key
  rw [Preadditive.add_comp, hsq, Limits.zero_comp, ← neg_add, neg_eq_zero] at h2
  rw [two_nsmul, h2]

end Values

end PlanarWebCategory

end Skein

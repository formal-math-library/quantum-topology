import Canon.Lemmas.LanglandsTheory.Hecke.CurveRootTarget
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.SliceCriterion

/-!
# Points of a 2-fibre product under a point of the second factor

The points of the 2-fibre product of `F : X ⟶ Z` and `G : Y ⟶ Z` that receive a map from a point `v`
of `Y` are the points of `X` whose image receives a map from `G v`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.productSlice`: the map.
* `SatakeTheory.MainEquivalence.bijective_map_productSlice`,
  `SatakeTheory.MainEquivalence.exists_productSlice_eq`: it is an equivalence.
-/

universe u

open CategoryTheory Opposite DerivedGeometry LanglandsSpectral
open DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X Y Z : ClassicalPrestack k}
  (F : X.toBasedCategory ⥤ᵇ Z.toBasedCategory) (G : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
  (v : Y.obj)

variable {F G v} in
theorem map_comp_iso_inv {P Q : FiberProductPoint F G} (m : v ⟶ P.snd) (χ : P ⟶ Q) :
    (G.map m ≫ P.iso.inv) ≫ F.map χ.fst = G.map (m ≫ χ.snd) ≫ Q.iso.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, Category.assoc, χ.w, Iso.inv_hom_id_assoc, G.map_comp]

/-- A point of the product under a point of the second factor, as a point of the first factor. -/
def productSlice : (sliceTotal (fiberProductSnd F G) v).toBasedCategory ⥤ᵇ
    (sliceTotal F (G.obj v)).toBasedCategory where
  obj y := ⟨y.1.fst, G.map y.2 ≫ y.1.iso.inv⟩
  map {_ z} φ := ⟨φ.1.fst, (map_comp_iso_inv _ φ.1).trans
    (congrArg (fun m => G.map m ≫ z.1.iso.inv) φ.2)⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable {F G v}

/-- The isomorphism of a point of the product lies over an identification of algebras. -/
theorem map_iso_hom (P : FiberProductPoint F G) :
    Z.p.map P.iso.hom = eqToHom ((F.w_obj _).trans (P.base_eq.symm.trans (G.w_obj _).symm)) := by
  have := P.isHomLift
  rw [IsHomLift.fac' Z.p (𝟙 (X.p.obj P.fst)) P.iso.hom]
  simp

theorem existsUnique_productHom {P Q : FiberProductPoint F G} {m : v ⟶ P.snd} {m' : v ⟶ Q.snd}
    (ψ : P.fst ⟶ Q.fst) (h : (G.map m ≫ P.iso.inv) ≫ F.map ψ = G.map m' ≫ Q.iso.inv) :
    ∃! χ : P ⟶ Q, χ.fst = ψ ∧ m ≫ χ.snd = m' := by
  have hF {x y : X.obj} (f : x ⟶ y) : Z.p.map (F.map f) =
    eqToHom (F.w_obj x) ≫ X.p.map f ≫ eqToHom (F.w_obj y).symm := Functor.congr_hom F.w f
  have hG {x y : Y.obj} (f : x ⟶ y) : Z.p.map (G.map f) =
    eqToHom (G.w_obj x) ≫ Y.p.map f ≫ eqToHom (G.w_obj y).symm := Functor.congr_hom G.w f
  let n : G.obj P.snd ⟶ G.obj Q.snd := P.iso.inv ≫ F.map ψ ≫ Q.iso.hom
  have hn : G.map m ≫ n = G.map m' := by
    rw [← cancel_mono Q.iso.inv, ← h]
    simp [n]
  let g : Y.p.obj P.snd ⟶ Y.p.obj Q.snd :=
    eqToHom P.base_eq ≫ X.p.map ψ ≫ eqToHom Q.base_eq.symm
  have hg : Z.p.map n = eqToHom (G.w_obj _) ≫ g ≫ eqToHom (G.w_obj _).symm := by
    have hi : Z.p.map P.iso.inv = eqToHom _ :=
      LanglandsTheory.Hecke.map_inv_eq_eqToHom Z.p P.iso (map_iso_hom P)
    rw [Z.p.map_comp, Z.p.map_comp, hi, hF, map_iso_hom]
    simp [g]
  have hm : Y.p.map m ≫ g = Y.p.map m' := by
    have h₁ := congrArg Z.p.map hn
    rw [Z.p.map_comp, hg, hG, hG] at h₁
    rw [← cancel_epi (eqToHom (G.w_obj v)), ← cancel_mono (eqToHom (G.w_obj Q.snd).symm)]
    simpa using h₁
  obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := Y.existsUnique_factor m m' g hm
  have hw : G.map χ = n :=
    LanglandsTheory.Hecke.point_ext_of_comp (G.map m) ((hG χ).trans (hχ ▸ hg.symm))
      ((G.map_comp _ _).symm.trans ((congrArg G.map hχ').trans hn.symm))
  refine ⟨⟨ψ, χ, by rw [hw]; simp [n]⟩, ⟨rfl, hχ'⟩, fun χ' ⟨h₁, h₂⟩ => ?_⟩
  refine FiberProductPoint.Hom.ext h₁ (hu _ ⟨?_, h₂⟩)
  subst h₁
  have := FiberProductPoint.isHomLift_snd χ'
  exact IsHomLift.fac' Y.p (X.p.map χ'.fst) χ'.snd

/-- **Maps under the point are those of the first factor.** -/
theorem bijective_map_productSlice (y z : (sliceTotal (fiberProductSnd F G) v).obj) :
    Function.Bijective ((productSlice F G v).map : (y ⟶ z) → _) := by
  refine ⟨fun φ φ' h => CategoryOfElements.ext _ _ _ ?_, fun ψ => ?_⟩
  · exact (existsUnique_productHom φ.1.fst ((productSlice F G v).map φ).2).unique ⟨rfl, φ.2⟩
      ⟨(congrArg (·.1) h).symm, φ'.2⟩
  · obtain ⟨χ, ⟨h₁, h₂⟩, -⟩ := existsUnique_productHom (m := y.2) (m' := z.2) ψ.1 ψ.2
    exact ⟨⟨χ, h₂⟩, CategoryOfElements.ext _ _ _ h₁⟩

/-- **Every point of the first factor occurs.** -/
theorem exists_productSlice_eq (x : (sliceTotal F (G.obj v)).obj) :
    ∃ y, (productSlice F G v).obj y = x := by
  obtain ⟨x, m⟩ := x
  change G.obj v ⟶ F.obj x at m
  have hG {x y : Y.obj} (f : x ⟶ y) : Z.p.map (G.map f) =
    eqToHom (G.w_obj x) ≫ Y.p.map f ≫ eqToHom (G.w_obj y).symm := Functor.congr_hom G.w f
  obtain ⟨b, g, hg⟩ := Y.exists_lift v
    (eqToHom (G.w_obj v).symm ≫ Z.p.map m ≫ eqToHom (F.w_obj x))
  have hb : Y.p.obj b = X.p.obj x := IsHomLift.codomain_eq Y.p
    (eqToHom (G.w_obj v).symm ≫ Z.p.map m ≫ eqToHom (F.w_obj x)) g
  obtain ⟨θ, ⟨hθ, hθ'⟩, -⟩ := Z.existsUnique_factor m (G.map g)
    (eqToHom ((F.w_obj x).trans (hb.symm.trans (G.w_obj b).symm))) (by
      rw [hG, IsHomLift.fac' Y.p (eqToHom (G.w_obj v).symm ≫ Z.p.map m ≫ eqToHom (F.w_obj x)) g]
      simp)
  have : IsIso θ := LanglandsTheory.Hecke.isIso_of_isIso_map θ (hθ ▸ inferInstance)
  exact ⟨⟨⟨x, b, asIso θ, IsHomLift.of_fac' Z.p (𝟙 (X.p.obj x)) θ (F.w_obj x)
    ((G.w_obj b).trans hb) (hθ.trans (by simp))⟩, g⟩, Sigma.ext rfl (heq_of_eq
      ((IsIso.comp_inv_eq θ).2 hθ'.symm))⟩

end SatakeTheory.MainEquivalence

end

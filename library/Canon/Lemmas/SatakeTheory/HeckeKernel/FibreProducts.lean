import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence

/-!
# Morphisms to fibre products and lifts through equivalences

A morphism to a fibre product of prestacks is a pair of morphisms with a transformation between
their composites.  A morphism lifts, up to a transformation, through a full and faithful one that
reaches every point.

## Main definitions

* `SatakeTheory.HeckeKernel.fiberProductMapFst`, `SatakeTheory.HeckeKernel.pairLift`

## Main results

* `SatakeTheory.HeckeKernel.exists_lift_through`, `SatakeTheory.HeckeKernel.fullyFaithful_of_lift`
-/

universe u

open CategoryTheory DerivedGeometry LanglandsTheory.BunPicard
open DerivedGeometry.ClassicalPrestack (FiberProductPoint fiberProduct)

noncomputable section

namespace SatakeTheory.HeckeKernel

variable {k : Type u} [CommRing k] {X Y Z T V : ClassicalPrestack k}

section Map

variable (U : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) (p : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory)
  (q : T.toBasedCategory ⥤ᵇ Z.toBasedCategory)

/-- The map of fibre products given by a morphism of the first prestacks over the third. -/
def fiberProductMapFst : (fiberProduct (U.comp p) q).toBasedCategory ⥤ᵇ
    (fiberProduct p q).toBasedCategory where
  obj P := ⟨U.obj P.fst, P.snd, P.iso, by
    have h : Z.p.IsHomLift (𝟙 (X.p.obj P.fst)) P.iso.hom := P.isHomLift
    exact U.w_obj P.fst ▸ h⟩
  map m := ⟨U.map m.fst, m.snd, m.w⟩
  map_id P := FiberProductPoint.Hom.ext (U.map_id _) rfl
  map_comp f g := FiberProductPoint.Hom.ext (U.map_comp _ _) rfl
  w := CategoryTheory.Functor.ext (fun P => U.w_obj P.fst) fun _ _ m => Functor.congr_hom U.w m.fst

instance [U.toFunctor.Faithful] : (fiberProductMapFst U p q).toFunctor.Faithful where
  map_injective e := by
    have h₁ := congrArg FiberProductPoint.Hom.fst e
    have h₂ := congrArg FiberProductPoint.Hom.snd e
    exact FiberProductPoint.Hom.ext (U.toFunctor.map_injective h₁) h₂

instance [U.toFunctor.Full] : (fiberProductMapFst U p q).toFunctor.Full where
  map_surjective {P Q} m := by
    obtain ⟨μ, hμ⟩ := U.toFunctor.map_surjective (show U.obj P.fst ⟶ U.obj Q.fst from m.fst)
    exact ⟨⟨μ, m.snd, (congrArg (fun z => p.map z ≫ Q.iso.hom) hμ).trans m.w⟩,
      FiberProductPoint.Hom.ext hμ rfl⟩

variable {U} in
/-- It reaches every point when the morphism does. -/
theorem reachesPoints_fiberProductMapFst (h : ReachesPoints U) :
    ReachesPoints (fiberProductMapFst U p q) := fun w => by
  obtain ⟨a, μ, hμ⟩ := h w.fst
  have := isIso_of_isHomLift_id Y μ (R := Y.p.obj w.fst)
  have hd := IsHomLift.domain_eq Y.p (𝟙 (Y.p.obj w.fst)) μ
  have hc := IsHomLift.codomain_eq Y.p (𝟙 (Y.p.obj w.fst)) μ
  have hf := IsHomLift.fac' Y.p (𝟙 (Y.p.obj w.fst)) μ
  have ha : X.p.obj a = Y.p.obj w.fst := (U.w_obj a).symm.trans hd
  have h₁ : Z.p.IsHomLift (𝟙 (Y.p.obj w.fst)) (p.map μ) := (p.isHomLift_iff _ _).2 hμ
  have h₂ : Z.p.IsHomLift (𝟙 (Y.p.obj w.fst)) (p.map μ ≫ w.iso.hom) :=
    have := w.isHomLift
    IsHomLift.comp_lift_id_right' Z.p (𝟙 (Y.p.obj w.fst)) (p.map μ) (Y.p.obj w.fst) w.iso.hom
  have h₃ := isIso_of_isHomLift_id Z (p.map μ) (R := Y.p.obj w.fst)
  refine ⟨⟨a, w.snd, (@asIso _ _ _ _ (p.map μ) h₃).trans w.iso, ha ▸ h₂⟩, ⟨μ, 𝟙 w.snd, ?_⟩, ?_⟩
  · exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (q.map_id _).symm)
  · exact IsHomLift.of_fac' (fiberProduct p q).p _ _ hd hc hf

end Map

/-- **The morphism to a fibre product** of two morphisms with a transformation over the third. -/
def pairLift (A : V.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (B : V.toBasedCategory ⥤ᵇ Y.toBasedCategory) {p : X.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {q : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (α : A.comp p ⟶ B.comp q) : V.toBasedCategory ⥤ᵇ (fiberProduct p q).toBasedCategory where
  obj v := ⟨A.obj v, B.obj v, @asIso _ _ _ _ (α.app v)
    (@isIso_of_isHomLift_id _ _ Z (V.p.obj v) _ _ (α.app v) (α.isHomLift' v)),
      (A.w_obj v).symm ▸ α.isHomLift' v⟩
  map m := ⟨A.map m, B.map m, α.naturality m⟩
  map_id _ := FiberProductPoint.Hom.ext (A.map_id _) (B.map_id _)
  map_comp _ _ := FiberProductPoint.Hom.ext (A.map_comp _ _) (B.map_comp _ _)
  w := A.w

/-- **Morphisms lift through an equivalence**, up to a transformation. -/
theorem exists_lift_through (F : Z.toBasedCategory ⥤ᵇ V.toBasedCategory) [F.toFunctor.Full]
    [F.toFunctor.Faithful] (hF : ReachesPoints F) (G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory) :
    ∃ Ψ : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory, Nonempty (Ψ.comp F ⟶ G) := by
  choose x φ hφ using fun y => hF (G.obj y)
  have hiso (y : Y.obj) : IsIso (φ y) := isIso_of_isHomLift_id V (φ y) (R := V.p.obj (G.obj y))
  have hx (y : Y.obj) : Z.p.obj (x y) = Y.p.obj y :=
    (F.w_obj (x y)).symm.trans
      ((IsHomLift.domain_eq V.p (𝟙 (V.p.obj (G.obj y))) (φ y)).trans (G.w_obj y))
  have hφ' (y : Y.obj) : V.p.IsHomLift (𝟙 (Y.p.obj y)) (φ y) := G.w_obj y ▸ hφ y
  choose μ hμ using fun (a b : Y.obj) (m : a ⟶ b) =>
    F.toFunctor.map_surjective (φ a ≫ G.map m ≫ inv (φ b))
  have hnat (a b : Y.obj) (m : a ⟶ b) : F.map (μ a b m) ≫ φ b = φ a ≫ G.map m := by
    rw [hμ, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let Ψ : Y.obj ⥤ Z.obj :=
    { obj := x
      map := fun {a b} m => μ a b m
      map_id := fun a => F.toFunctor.map_injective (by
        rw [← cancel_mono (φ a), hnat, G.map_id, F.map_id, Category.comp_id, Category.id_comp])
      map_comp := fun {a b c} m n => F.toFunctor.map_injective (by
        rw [← cancel_mono (φ c), hnat, G.map_comp, F.map_comp, Category.assoc, hnat,
          reassoc_of% (hnat a b m)]) }
  have hw : Ψ ⋙ Z.p = Y.p := by
    refine CategoryTheory.Functor.ext hx fun a b m => ?_
    have h : Z.p.IsHomLift (Y.p.map m) (μ a b m) := by
      rw [← F.isHomLift_iff, hμ]
      have := IsHomLift.lift_id_inv_isIso V.p (Y.p.obj b) (φ b)
      have : V.p.IsHomLift (Y.p.map m) (G.map m ≫ inv (φ b)) :=
        IsHomLift.comp_lift_id_right' V.p (Y.p.map m) (G.map m) (Y.p.obj b) (inv (φ b))
      exact IsHomLift.comp_lift_id_left' V.p (Y.p.obj a) (φ a) (Y.p.map m) (G.map m ≫ inv (φ b))
    exact IsHomLift.fac' Z.p (Y.p.map m) (μ a b m)
  exact ⟨{ toFunctor := Ψ, w := hw }, ⟨{ app := φ, naturality := hnat, isHomLift' := hφ' }⟩⟩

/-- A lift of a full, faithful morphism reaching every point through one that is so too. -/
theorem fullyFaithful_of_lift {Ψ : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}
    {F : Z.toBasedCategory ⥤ᵇ V.toBasedCategory} {G : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
    [F.toFunctor.Full] [F.toFunctor.Faithful] [G.toFunctor.Full] [G.toFunctor.Faithful]
    (hG : ReachesPoints G) (τ : Ψ.comp F ⟶ G) :
    Ψ.toFunctor.Full ∧ Ψ.toFunctor.Faithful ∧ ReachesPoints Ψ := by
  let t (y : Y.obj) : F.obj (Ψ.obj y) ⟶ G.obj y := τ.app y
  have ht (y : Y.obj) : V.p.IsHomLift (𝟙 (Y.p.obj y)) (t y) := τ.isHomLift' y
  have hiso (y : Y.obj) : IsIso (t y) := isIso_of_isHomLift_id V (t y) (R := Y.p.obj y)
  have hnat {a b : Y.obj} (m : a ⟶ b) : F.map (Ψ.map m) ≫ t b = t a ≫ G.map m := τ.naturality m
  refine ⟨⟨fun {a b} m => ?_⟩, ⟨fun {a b m n} e => ?_⟩, fun z => ?_⟩
  · obtain ⟨n, hn⟩ := G.toFunctor.map_surjective (inv (t a) ≫ F.map m ≫ t b)
    refine ⟨n, F.toFunctor.map_injective ?_⟩
    rw [← cancel_mono (t b), hnat, hn, IsIso.hom_inv_id_assoc]
  · refine G.toFunctor.map_injective ?_
    rw [← cancel_epi (t a), ← hnat, ← hnat, e]
  · obtain ⟨y, φ, hφ⟩ := hG (F.obj z)
    have hy : Y.p.obj y = V.p.obj (F.obj z) :=
      (G.w_obj y).symm.trans (IsHomLift.domain_eq V.p (𝟙 (V.p.obj (F.obj z))) φ)
    obtain ⟨ψ, hψ⟩ := F.toFunctor.map_surjective (t y ≫ φ)
    refine ⟨y, ψ, (F.isHomLift_iff _ _).1 ?_⟩
    rw [hψ, ← F.w_obj z]
    have : V.p.IsHomLift (𝟙 (V.p.obj (F.obj z))) (t y) := hy ▸ ht y
    exact IsHomLift.comp_lift_id_right' V.p (𝟙 (V.p.obj (F.obj z))) (t y) (V.p.obj (F.obj z)) φ

end SatakeTheory.HeckeKernel

end

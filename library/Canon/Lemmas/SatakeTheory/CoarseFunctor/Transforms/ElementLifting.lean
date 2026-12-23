import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.RelativeLifting

/-!
# Maps to a product with a functor of sets that lift along thickenings

## Main result

* `DerivedGeometry.ClassicalPrestack.isFormallySmooth_prodLift`: maps of prestacks to a product with
  a functor of sets are formally smooth if the points with given elements lift.
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {W X : ClassicalPrestack k} {T : CommAlgCat.{u} k ⥤ Type u}

/-- Morphisms to a product with a functor of sets are determined by the first component. -/
theorem prod_ofFunctor_hom_ext {a b : (X.prod (ofFunctor T)).obj} {f g : a ⟶ b}
    (h : f.fst = g.fst) : f = g :=
  FiberProductPoint.Hom.ext h (CategoryOfElements.ext _ _ _
    ((cancel_epi a.iso.hom).1 (f.w.symm.trans
      ((congrArg (fun m => X.toFinal.map m ≫ b.iso.hom) h).trans g.w))))

/-- The element of a functor of sets at the image of a point. -/
abbrev imageElement (F : W.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ (ofFunctor T).toBasedCategory) (w : W.obj) :
    T.obj (X.p.obj (F.obj w)) :=
  T.map (eqToHom ((G.w_obj w).trans (F.w_obj w).symm)) (G.obj w).2

private theorem map_eq_iff {A A' B B' : CommAlgCat.{u} k} (e : A ≅ B) (e' : A' ≅ B') (f : A ⟶ A')
    {b : T.obj B} {b' : T.obj B'} : T.map (e.inv ≫ f ≫ e'.hom) b = b' ↔
      T.map f (T.map e.inv b) = T.map e'.inv b' := by
  rw [Functor.map_comp_apply, Functor.map_comp_apply]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, ← Functor.map_comp_apply T e'.hom, e'.hom_inv_id, Functor.map_id_apply]
  · rw [h, ← Functor.map_comp_apply, e'.inv_hom_id, Functor.map_id_apply]

/-- **Maps to a product with a functor of sets** that lift along thickenings. -/
theorem isFormallySmooth_prodLift {F : W.toBasedCategory ⥤ᵇ X.toBasedCategory}
    {G : W.toBasedCategory ⥤ᵇ (ofFunctor T).toBasedCategory}
    (h : ∀ ⦃w₀ : W.obj⦄ ⦃x : X.obj⦄ (p : x ⟶ F.obj w₀), IsThickening (X.p.map p) →
      ∀ y : T.obj (X.p.obj x), T.map (X.p.map p) y = imageElement F G w₀ →
        ∃ (w : W.obj) (f : w ⟶ w₀) (j : F.obj w ⟶ x), IsIso (X.p.map j) ∧ j ≫ p = F.map f ∧
          T.map (X.p.map j) (imageElement F G w) = y) :
    IsFormallySmooth (prodLift F G) := by
  intro w₀ z p hp
  let e : X.p.obj z.fst ≅ z.snd.1 := z.iso
  let e₀ (w : W.obj) : X.p.obj (F.obj w) ≅ (G.obj w).1 := ((prodLift F G).obj w).iso
  have hp' : e.inv ≫ X.p.map p.fst ≫ (e₀ w₀).hom = p.snd.1 := (Iso.inv_comp_eq e).2 p.w
  obtain ⟨w, f, j, hj, hjp, hjy⟩ := h p.fst hp _ ((map_eq_iff e (e₀ w₀) (X.p.map p.fst)).1
    ((congrArg (fun m => T.map m z.snd.2) hp').trans p.snd.2))
  let J : (prodLift F G).obj w ⟶ z :=
    ⟨j, CategoryOfElements.homMk _ _ ((e₀ w).inv ≫ X.p.map j ≫ e.hom)
      ((map_eq_iff (e₀ w) e (X.p.map j)).2 hjy), ((e₀ w).hom_inv_id_assoc _).symm⟩
  have : IsIso ((X.prod (ofFunctor T)).p.map J) := hj
  have := isIso_of_isIso_map J
  exact ⟨w, f, asIso J, prod_ofFunctor_hom_ext hjp⟩

end DerivedGeometry.ClassicalPrestack

end

import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.SliceCharts

/-!
# Affine spaces of elements

A transformation `f : F ⟶ G` of functors to sets on a prestack gives a map of prestacks of elements.
If tuples of numbers act on the elements of `F`, simply transitively on the elements with the same
image in `G`, then this map is an affine space.

## Main definition

* `DerivedGeometry.ClassicalPrestack.elementsMap`: maps of prestacks of elements.

## Main result

* `SatakeTheory.Transforms.hasUniversalPoints_elementsMap`: affine spaces of elements.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {F G : X.obj ⥤ Type u}

/-- The map of prestacks of elements given by a transformation. -/
def DerivedGeometry.ClassicalPrestack.elementsMap (f : F ⟶ G) :
    (elementsPrestack X F).toBasedCategory ⥤ᵇ (elementsPrestack X G).toBasedCategory where
  toFunctor := CategoryOfElements.map f
  w := rfl

namespace SatakeTheory.Transforms

/-- **Affine spaces of elements.** If the tuples of numbers act on the elements of `F`, simply
transitively on the elements with the same image in `G`, then these form an affine space. -/
theorem hasUniversalPoints_elementsMap (f : F ⟶ G) {J : Type} [Finite J]
    (a : ∀ z, F.obj z → (J → X.p.obj z) → F.obj z)
    (hF : ∀ {z w : X.obj} (g : z ⟶ w) (e : F.obj z) (s : J → X.p.obj z),
      F.map g (a z e s) = a w (F.map g e) fun j => X.p.map g (s j))
    (hs : ∀ z, Function.Surjective (f.app z)) (hf : ∀ z e s, f.app z (a z e s) = f.app z e)
    (ha : ∀ z e e', f.app z e = f.app z e' → ∃! s, a z e s = e') :
    HasUniversalPoints (polynomialMaps k) (elementsMap f) where
  leftFibrations := leftFibrations_nerveMap_elementsMap f
  exists_universal := fun ⟨z, g⟩ => by
    obtain ⟨e, rfl⟩ := hs z g
    obtain ⟨n, ⟨i⟩⟩ := Finite.exists_equiv_fin J
    obtain ⟨c, m, x, hm⟩ : ∃ (c : X.obj) (m : z ⟶ c) (x : Fin n → X.p.obj c),
        BunUnipotent.IsFreeExtension (X.p.map m) x := by
      obtain ⟨B, j, x, hj, -⟩ := BunUnipotent.exists_isFreeExtension (X.p.obj z) n
      obtain ⟨c, m, hm⟩ := X.exists_lift z j
      obtain rfl := IsHomLift.codomain_eq X.p j m
      exact ⟨c, m, x, IsHomLift.eq_of_isHomLift X.p j m ▸ hj⟩
    let v : F.obj c := a c (F.map m e) (x ∘ i)
    have hv : G.map m (f.app z e) = f.app c v :=
      (NatTrans.naturality_apply f m e).symm.trans (hf c _ _).symm
    have key {y : X.obj} (χ : c ⟶ y) :
        F.map χ v = a y (F.map (m ≫ χ) e) fun j => X.p.map χ (x (i j)) := by
      rw [Functor.map_comp_apply]
      exact hF χ _ _
    refine ⟨⟨c, v⟩, ⟨m, hv⟩, ⟨n, x, ?_⟩, fun ⟨y, w⟩ => ⟨fun χ χ' h => ?_, fun ψ => ?_⟩⟩
    · change BunUnipotent.IsFreeExtension (X.p.map m ≫ 𝟙 _) x
      rwa [Category.comp_id]
    · have h1 : m ≫ χ.1 = m ≫ χ'.1 := congrArg Subtype.val h
      have h2 : F.map χ.1 v = w := χ.2
      have h3 : F.map χ'.1 v = w := χ'.2
      rw [key, h1] at h2
      rw [key] at h3
      have h4 := (ha y _ w ((hf y _ _).symm.trans (congrArg (f.app y) h3))).unique h2 h3
      refine CategoryOfElements.ext F _ _ (X.hom_ext_of_factor m ?_ h1)
      refine (hm _ (X.p.map (m ≫ χ'.1)) fun t => X.p.map χ'.1 (x t)).unique
        ⟨by rw [← Functor.map_comp, h1], fun t => ?_⟩ ⟨(X.p.map_comp _ _).symm, fun _ => rfl⟩
      simpa using congrFun h4 (i.symm t)
    · obtain ⟨(ψ : z ⟶ y), hψ⟩ := ψ
      obtain ⟨s, hs, -⟩ := ha y _ w ((NatTrans.naturality_apply f ψ e).trans hψ)
      obtain ⟨h, ⟨h2, h3⟩, -⟩ := hm _ (X.p.map ψ) (s ∘ i.symm)
      obtain ⟨χ, rfl, rfl⟩ := X.exists_factor m ψ h h2.symm
      exact ⟨⟨χ, (key χ).trans (by simpa [h3] using hs)⟩, CategoryOfElements.ext G _ _ rfl⟩

end SatakeTheory.Transforms

end

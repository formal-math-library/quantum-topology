import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.MainEquivalence.SmoothCharts
import Canon.MainEquivalence.SmoothElements

/-!
# Smooth charts of prestacks of elements

The elements of a functor with smooth elements on a prestack with smooth charts form a prestack with
smooth charts: the universal elements over the charts.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasSmoothCharts.elementsPrestack`
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k}

/-- **Elements of a functor with smooth elements have smooth charts** if the points have them. -/
theorem HasSmoothCharts.elementsPrestack (hX : X.HasSmoothCharts) {F : X.obj ⥤ Type u}
    (hF : HasSmoothElements F) : (elementsPrestack X F).HasSmoothCharts := by
  obtain ⟨Λ, a, ha, hp, hc⟩ := hX
  choose b m e hm he using fun i => hF (a i)
  refine ⟨Λ, fun i => (⟨b i, e i⟩ : F.Elements), fun i => ?_, fun x hx p => ?_, fun i x hx => ?_⟩
  · let := (X.p.map (m i)).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj (a i)) (X.p.obj (b i)) :=
      .of_algebraMap_eq fun r => ((X.p.map (m i)).hom.commutes r).symm
    have : Algebra.Smooth (X.p.obj (a i)) (X.p.obj (b i)) := hm i
    have := ha i
    exact Algebra.Smooth.comp k (X.p.obj (a i)) (X.p.obj (b i))
  · obtain ⟨i, y, n, ⟨g⟩, hn, hp⟩ := hp x.1 hx p
    obtain ⟨t, ⟨-, ht⟩, -⟩ := he i g (F.map n x.2)
    exact ⟨i, (⟨y, F.map n x.2⟩ : F.Elements), CategoryOfElements.homMk x _ n rfl,
      ⟨CategoryOfElements.homMk (F := F) ⟨b i, e i⟩ ⟨y, F.map n x.2⟩ t ht⟩, hn, hp⟩
  · obtain ⟨c, n, l, hn, hc⟩ := hc i x.1 hx
    obtain ⟨t, ⟨ht, ht'⟩, -⟩ := he i l (F.map n x.2)
    refine ⟨(⟨c, F.map n x.2⟩ : F.Elements), CategoryOfElements.homMk x _ n rfl,
      CategoryOfElements.homMk (F := F) ⟨b i, e i⟩ ⟨c, F.map n x.2⟩ t ht', hn, fun {y} f g => ?_⟩
    obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := hc f.1 (m i ≫ g.1)
    have h : F.map s (F.map n x.2) = y.2 := by
      rw [← f.2, ← hs]
      exact (Functor.map_comp_apply F n s x.2).symm
    refine ⟨CategoryOfElements.homMk (F := F) ⟨c, F.map n x.2⟩ y s h,
      ⟨CategoryOfElements.ext F _ _ hs, CategoryOfElements.ext F _ _ ?_⟩, fun s' h => ?_⟩
    · refine (he i (m i ≫ g.1) y.2).unique ⟨?_, ?_⟩ ⟨rfl, g.2⟩
      · rw [← hs', ← ht, Category.assoc]
        rfl
      · exact (Functor.map_comp_apply F t s (e i)).trans ((congrArg (F.map s) ht').trans h)
    · exact CategoryOfElements.ext F _ _ (hu s'.1 ⟨congrArg Subtype.val h.1, by
        rw [← h.2, ← ht, Category.assoc]; rfl⟩)

end DerivedGeometry.ClassicalPrestack

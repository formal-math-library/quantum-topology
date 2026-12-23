import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.ProductPoints

/-!
# Lifting along thickenings for products of points

A product of a point that lifts along thickenings with another point lifts relative to the latter.
Points that are smooth over such a point do so, too.

## Main results

* `DerivedGeometry.ClassicalPrestack.HasLiftingOver.comp`: smooth maps.
* `SatakeTheory.Transforms.IsProduct.hasLiftingOver`: products of points.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- Lifts along thickenings extend to points that are formally smooth. -/
theorem exists_lift_of_formallySmooth {a a' t t₀ : X.obj} {f : a ⟶ a'}
    (hf : (X.p.map f).hom.toRingHom.FormallySmooth) {p : t ⟶ t₀} (hp : IsThickening (X.p.map p))
    {f₁ : a' ⟶ t₀} {g : a ⟶ t} (h : g ≫ p = f ≫ f₁) : ∃ g' : a' ⟶ t, g' ≫ p = f₁ ∧ f ≫ g' = g := by
  let _ := (X.p.map f).hom.toRingHom.toAlgebra
  let _ := (X.p.map g).hom.toRingHom.toAlgebra
  let _ := (X.p.map (f ≫ f₁)).hom.toRingHom.toAlgebra
  have : Algebra.FormallySmooth (X.p.obj a) (X.p.obj a') := hf
  have h0 : X.p.map g ≫ X.p.map p = X.p.map (f ≫ f₁) :=
    (X.p.map_comp g p).symm.trans (congrArg X.p.map h)
  let α : X.p.obj a' →ₐ[X.p.obj a] X.p.obj t₀ :=
    { (X.p.map f₁).hom.toRingHom with
      commutes' := fun z =>
        (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom (X.p.map_comp f f₁)) z).symm }
  let β : X.p.obj t →ₐ[X.p.obj a] X.p.obj t₀ :=
    { (X.p.map p).hom.toRingHom with
      commutes' := fun z => AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h0) z }
  have hβ : IsNilpotent (RingHom.ker (β : X.p.obj t →+* X.p.obj t₀)) :=
    ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy => hp.2 x y hx hy))⟩
  let l := Algebra.FormallySmooth.liftOfSurjective α β hp.1 hβ
  have hl (z : X.p.obj a') : β (l z) = α z :=
    Algebra.FormallySmooth.liftOfSurjective_apply α β hp.1 hβ z
  let ρ : X.p.obj a' ⟶ X.p.obj t := CommAlgCat.ofHom
    { l.toRingHom with
      commutes' := fun c => by
        have h1 := l.commutes (algebraMap k (X.p.obj a) c)
        have h2 : algebraMap (X.p.obj a) (X.p.obj a') (algebraMap k _ c) = algebraMap k _ c :=
          (X.p.map f).hom.commutes c
        have h3 : algebraMap (X.p.obj a) (X.p.obj t) (algebraMap k _ c) = algebraMap k _ c :=
          (X.p.map g).hom.commutes c
        rw [h2, h3] at h1
        exact h1 }
  obtain ⟨g', hg', hfg⟩ := X.exists_factor f g ρ (by
    ext z
    exact (l.commutes z).symm)
  refine ⟨g', X.hom_ext_of_factor f ?_ ?_, hfg⟩
  · rw [Functor.map_comp, hg']
    ext z
    exact hl z
  · rw [← Category.assoc, hfg, h]

/-- **Relative lifting** passes to points that are formally smooth over a point. -/
theorem HasLiftingOver.comp {F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {y : Y.obj} {a a' : X.obj}
    {m : y ⟶ F.obj a} (h : HasLiftingOver F m) {f : a ⟶ a'}
    (hf : (X.p.map f).hom.toRingHom.FormallySmooth) : HasLiftingOver F (m ≫ F.map f) := by
  intro t t₀ p hp f₁ n hn
  obtain ⟨g, hg, hmg⟩ := h p hp (f ≫ f₁) n (by rw [hn, Functor.map_comp, Category.assoc])
  obtain ⟨g', hg', hfg⟩ := exists_lift_of_formallySmooth hf hp hg
  exact ⟨g', hg', by rw [Category.assoc, ← Functor.map_comp, hfg, hmg]⟩

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.Transforms.IsProduct

variable {k : Type u} [CommRing k] {E X Y : ClassicalPrestack k}
  {s : E.toBasedCategory ⥤ᵇ X.toBasedCategory} {t : E.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  (h : IsProduct s t) {x : X.obj} {y : Y.obj} {e : E.obj} {m : x ⟶ s.obj e} {n : y ⟶ t.obj e}
  (he : Function.Bijective
    (Algebra.TensorProduct.productMap (imageMap t n).hom (imageMap s m).hom))
  (hx : X.HasInfinitesimalLifting x)

include h he hx

/-- **Products with points that lift** lift relative to the other factor. -/
theorem hasLiftingOver : HasLiftingOver t n := by
  intro t' t₀ p hp f n' hn
  obtain ⟨a, ha⟩ := hx (s.map p) ((isThickening_map_iff s p).2 hp).1
    ((isThickening_map_iff s p).2 hp).2 (m ≫ s.map f)
  obtain ⟨g, ⟨hg, hg'⟩, -⟩ := h.existsUnique_of_tensorPoint he a n'
  refine ⟨g, (h.existsUnique_of_tensorPoint he (m ≫ s.map f) (n ≫ t.map f)).unique
    ⟨?_, ?_⟩ ⟨rfl, rfl⟩, hg'⟩
  · rw [Functor.map_comp, ← Category.assoc, hg, ha]
  · rw [Functor.map_comp, ← Category.assoc, hg', hn]

end SatakeTheory.Transforms.IsProduct

end

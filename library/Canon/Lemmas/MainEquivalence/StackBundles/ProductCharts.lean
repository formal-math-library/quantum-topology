import Canon.Lemmas.MainEquivalence.Covectors.ProductPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.SmoothOverReduced
import Canon.MainEquivalence.SmoothCharts

/-!
# Smooth charts of products

The products of smooth charts of two prestacks in groupoids are smooth charts of the product of the
prestacks.

## Main results

* `SatakeTheory.MainEquivalence.exists_productCharts`: the products of charts.
* `DerivedGeometry.ClassicalPrestack.HasSmoothCharts.prod`: products have smooth charts.
-/

universe u

open CategoryTheory TensorProduct

namespace DerivedGeometry.ClassicalPrestack

section Functors

variable {k : Type u} [CommRing k] {W X : ClassicalPrestack k}
  (π : W.toBasedCategory ⥤ᵇ X.toBasedCategory)

/-- A morphism out of the image of a point is the image of a morphism, up to an isomorphism of the
targets, and this one is smooth if the given one is. -/
theorem exists_hom_lifting {w : W.obj} {c : X.obj} (m : π.obj w ⟶ c) :
    ∃ (d : W.obj) (n : w ⟶ d) (e : c ≅ π.obj d), m ≫ e.hom = π.map n ∧
      ((X.p.map m).hom.toRingHom.Smooth → (W.p.map n).hom.toRingHom.Smooth) := by
  obtain ⟨d, n, hn⟩ := W.exists_lift w (eqToHom (π.w_obj w).symm ≫ X.p.map m)
  rw [IsHomLift.lift_eqToHom_comp_iff] at hn
  have := (π.isHomLift_iff (X.p.map m) n).2 hn
  have := X.isStronglyCocartesian_of_isHomLift (X.p.map m) (π.map n)
  have := X.isStronglyCocartesian m
  let e : c ≅ π.obj d := Functor.IsCocartesian.codomainUniqueUpToIso X.p (X.p.map m) m (π.map n)
  have he : m ≫ e.hom = π.map n := Functor.IsCocartesian.fac X.p (X.p.map m) m (π.map n)
  have key (q : W.obj ⥤ CommAlgCat.{u} k) (h : π.toFunctor ⋙ X.p = q)
      (hm : (X.p.map m).hom.toRingHom.Smooth) : (q.map n).hom.toRingHom.Smooth := by
    subst h
    change (X.p.map (π.map n)).hom.toRingHom.Smooth
    rw [← he, X.p.map_comp]
    exact hm.comp (.of_bijective (CommAlgCat.algEquivOfIso (X.p.mapIso e)).bijective)
  exact ⟨d, n, e, he, key W.p π.w⟩

/-- Morphisms out of a point factor through one another if their images do. -/
theorem existsUnique_hom_of_map {w d y : W.obj} (n : w ⟶ d) (f : w ⟶ y) (r : π.obj d ⟶ π.obj y)
    (h : π.map n ≫ r = π.map f) : ∃! t : d ⟶ y, n ≫ t = f ∧ π.map t = r := by
  have hp {a b : W.obj} (g : a ⟶ b) :
      X.p.map (π.map g) = eqToHom (π.w_obj a) ≫ W.p.map g ≫ eqToHom (π.w_obj b).symm :=
    Functor.congr_hom π.w g
  obtain ⟨t, ht, ht'⟩ := W.exists_factor n f
    (eqToHom (π.w_obj d).symm ≫ X.p.map r ≫ eqToHom (π.w_obj y)) (by
      have := congrArg X.p.map h
      rw [X.p.map_comp, hp, hp] at this
      rw [← cancel_epi (eqToHom (π.w_obj w)), ← cancel_mono (eqToHom (π.w_obj y).symm)]
      simpa using this.symm)
  refine ⟨t, ⟨ht', X.hom_ext_of_factor (π.map n) (by simp [hp, ht]) ?_⟩, fun t' h' =>
    W.hom_ext_of_factor n ?_ (h'.1.trans ht'.symm)⟩
  · rw [← π.map_comp, ht', h]
  · rw [ht, ← h'.2, hp]
    simp

/-- Points that reach all points of a prestack smooth locally reach those of a prestack over it. -/
theorem exists_reach_map {Λ : Type*} {a : Λ → X.obj}
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : Λ) (x' : X.obj) (m : x ⟶ x'), Nonempty (a i ⟶ x') ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (w : W.obj) (hw : IsReduced (W.p.obj w)) (p : PrimeSpectrum (W.p.obj w)) :
    ∃ (i : Λ) (w' : W.obj) (m : w ⟶ w'), Nonempty (a i ⟶ π.obj w') ∧
      (W.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (W.p.map m).hom.toRingHom) := by
  have key (q : W.obj ⥤ CommAlgCat.{u} k) (h : π.toFunctor ⋙ X.p = q) (hw : IsReduced (q.obj w))
      (p : PrimeSpectrum (q.obj w)) : ∃ (i : Λ) (c : X.obj) (m : π.obj w ⟶ c),
        Nonempty (a i ⟶ c) ∧ (X.p.map m).hom.toRingHom.Smooth ∧
          ∀ {d : W.obj} (n : w ⟶ d) (e : c ≅ π.obj d), m ≫ e.hom = π.map n →
            p ∈ Set.range (PrimeSpectrum.comap (q.map n).hom.toRingHom) := by
    subst h
    obtain ⟨i, c, m, g, hm, z, rfl⟩ := ha (π.obj w) hw p
    refine ⟨i, c, m, g, hm, fun {d} n e he => ?_⟩
    let σ := CommAlgCat.algEquivOfIso (X.p.mapIso e)
    refine ⟨z.comap σ.symm.toRingEquiv.toRingHom, PrimeSpectrum.ext (Ideal.ext fun r => ?_)⟩
    change σ.symm ((X.p.map (π.map n)).hom r) ∈ z.asIdeal ↔ (X.p.map m).hom r ∈ z.asIdeal
    rw [← he, X.p.map_comp]
    exact (σ.symm_apply_apply ((X.p.map m).hom r)).symm ▸ .rfl
  obtain ⟨i, c, m, ⟨g⟩, hm, hp⟩ := key W.p π.w hw p
  obtain ⟨d, n, e, he, hn⟩ := exists_hom_lifting π m
  exact ⟨i, d, n, ⟨g ≫ e.hom⟩, hn hm, hp n e he⟩

/-- Smooth coproducts with the image of a point of a prestack over another one, as points of it. -/
theorem exists_coproduct_map {w : W.obj} {a c : X.obj} {m : π.obj w ⟶ c} {n : a ⟶ c}
    (hm : (X.p.map m).hom.toRingHom.Smooth)
    (h : ∀ {y : X.obj} (f : π.obj w ⟶ y) (g : a ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
    ∃ (d : W.obj) (m' : w ⟶ d) (n' : a ⟶ π.obj d), (W.p.map m').hom.toRingHom.Smooth ∧
      ∀ {y : W.obj} (f : w ⟶ y) (g : a ⟶ π.obj y), ∃! t : d ⟶ y, m' ≫ t = f ∧ n' ≫ π.map t = g := by
  obtain ⟨d, m', e, he, hm'⟩ := exists_hom_lifting π m
  refine ⟨d, m', n ≫ e.hom, hm' hm, fun {y} f g => ?_⟩
  obtain ⟨s, ⟨hs, hs'⟩, hu⟩ := h (π.map f) g
  obtain ⟨t, ⟨ht, ht'⟩, hu'⟩ := existsUnique_hom_of_map π m' f (e.inv ≫ s) (by simp [← he, hs])
  refine ⟨t, ⟨ht, by simp [ht', hs']⟩, fun t' h' => hu' t' ⟨h'.1, ?_⟩⟩
  rw [Iso.eq_inv_comp]
  exact hu _ ⟨by rw [← Category.assoc, he, ← π.map_comp, h'.1], by rw [← h'.2, Category.assoc]⟩

variable {Y : ClassicalPrestack k} {π} {ρ : W.toBasedCategory ⥤ᵇ Y.toBasedCategory} {w : W.obj}
  {a : X.obj} {b : Y.obj} {m : a ⟶ π.obj w} {n : b ⟶ ρ.obj w}

/-- **Products of points with smooth coproducts** have smooth coproducts. -/
theorem exists_coproduct_of_pair
    (h : ∀ {y : W.obj} (f : a ⟶ π.obj y) (g : b ⟶ ρ.obj y),
      ∃! t : w ⟶ y, m ≫ π.map t = f ∧ n ≫ ρ.map t = g)
    (ha : ∀ x : X.obj, Algebra.Smooth k (X.p.obj x) →
      ∃ (c : X.obj) (m : x ⟶ c) (n : a ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : a ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hb : ∀ x : Y.obj, Algebra.Smooth k (Y.p.obj x) →
      ∃ (c : Y.obj) (m : x ⟶ c) (n : b ⟶ c), (Y.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : Y.obj} (f : x ⟶ y) (g : b ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (x : W.obj) (hx : Algebra.Smooth k (W.p.obj x)) :
    ∃ (d : W.obj) (m : x ⟶ d) (n : w ⟶ d), (W.p.map m).hom.toRingHom.Smooth ∧
      ∀ {y : W.obj} (f : x ⟶ y) (g : w ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
  obtain ⟨c₁, q₁, r₁, h₁, hc₁⟩ := ha (π.obj x) (π.w_obj x ▸ hx)
  obtain ⟨x₁, m₁, n₁, hm₁, hx₁⟩ := exists_coproduct_map π h₁ hc₁
  have hx' : Algebra.Smooth k (W.p.obj x₁) := by
    rw [← RingHom.smooth_algebraMap, ← (W.p.map m₁).hom.comp_algebraMap]
    exact (RingHom.smooth_algebraMap.2 hx).comp hm₁
  obtain ⟨c₂, q₂, r₂, h₂, hc₂⟩ := hb (ρ.obj x₁) (ρ.w_obj x₁ ▸ hx')
  obtain ⟨x₂, m₂, n₂, hm₂, hx₂⟩ := exists_coproduct_map ρ h₂ hc₂
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := h (n₁ ≫ π.map m₂) n₂
  refine ⟨x₂, m₁ ≫ m₂, s, ?_, fun {y} f g => ?_⟩
  · rw [W.p.map_comp]
    exact hm₁.comp hm₂
  obtain ⟨t₁, ⟨ht₁, ht₁'⟩, hu₁⟩ := hx₁ f (m ≫ π.map g)
  obtain ⟨t₂, ⟨ht₂, ht₂'⟩, hu₂⟩ := hx₂ t₁ (n ≫ ρ.map g)
  refine ⟨t₂, ⟨by rw [Category.assoc, ht₂, ht₁], (h _ _).unique ⟨?_, ?_⟩ ⟨rfl, rfl⟩⟩,
    fun t ⟨h', h''⟩ => hu₂ t ⟨hu₁ _ ⟨by rw [← h', Category.assoc], ?_⟩, ?_⟩⟩
  · rw [π.map_comp, reassoc_of% hs, ← π.map_comp, ht₂, ht₁']
  · rw [ρ.map_comp, reassoc_of% hs', ht₂']
  · rw [← h'', π.map_comp, π.map_comp, reassoc_of% hs]
  · rw [← h'', ρ.map_comp, reassoc_of% hs']

end Functors

/-- A product of points is smooth over the second one if the first one is smooth. -/
theorem IsProductPoint.smooth_snd {k : Type u} [CommRing k] {X Y : ClassicalPrestack k} {a : X.obj}
    {b : Y.obj} {P : (X.prod Y).obj} {m : a ⟶ P.fst} {n : b ⟶ P.snd} (h : IsProductPoint m n)
    [Algebra.Smooth k (X.p.obj a)] : (Y.p.map n).hom.toRingHom.Smooth := by
  let e : Y.p.obj b ⊗[k] X.p.obj a ≃ₐ[k] Y.p.obj P.snd :=
    (Algebra.TensorProduct.comm k _ _).trans ((AlgEquiv.ofBijective _ h).trans
      (CommAlgCat.algEquivOfIso (eqToIso P.base_eq.symm)))
  have he : (Y.p.map n).hom.toRingHom = e.toRingEquiv.toRingHom.comp
      (algebraMap (Y.p.obj b) (Y.p.obj b ⊗[k] X.p.obj a)) := RingHom.ext fun r => by
    change (Y.p.map n).hom r = (eqToHom P.base_eq.symm).hom ((X.p.map m).hom 1 *
      (Y.p.map n ≫ eqToHom P.base_eq).hom r)
    have h' : (Y.p.map n ≫ eqToHom P.base_eq) ≫ eqToHom P.base_eq.symm = Y.p.map n := by simp
    rw [map_one, one_mul]
    exact (AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom h') r).symm
  rw [he]
  exact (RingHom.smooth_algebraMap.2 inferInstance).comp (.of_bijective e.bijective)

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {X Y : ClassicalPrestack k}

/-- **The products of smooth charts of two prestacks** are smooth charts of their product, and they
are smooth over the charts of the second one. -/
theorem exists_productCharts {Λ M : Type (u + 1)} (a : Λ → X.obj) (b : M → Y.obj)
    [∀ i, Algebra.Smooth k (X.p.obj (a i))] [∀ j, Algebra.Smooth k (Y.p.obj (b j))]
    (ha : ∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
      ∃ (i : Λ) (x' : X.obj) (m : x ⟶ x'), Nonempty (a i ⟶ x') ∧
        (X.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom))
    (hb : ∀ x : Y.obj, IsReduced (Y.p.obj x) → ∀ p : PrimeSpectrum (Y.p.obj x),
      ∃ (j : M) (x' : Y.obj) (m : x ⟶ x'), Nonempty (b j ⟶ x') ∧
        (Y.p.map m).hom.toRingHom.Smooth ∧
          p ∈ Set.range (PrimeSpectrum.comap (Y.p.map m).hom.toRingHom))
    (ha' : ∀ (i : Λ) (x : X.obj), Algebra.Smooth k (X.p.obj x) →
      ∃ (c : X.obj) (m : x ⟶ c) (n : a i ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : X.obj} (f : x ⟶ y) (g : a i ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g)
    (hb' : ∀ (j : M) (x : Y.obj), Algebra.Smooth k (Y.p.obj x) →
      ∃ (c : Y.obj) (m : x ⟶ c) (n : b j ⟶ c), (Y.p.map m).hom.toRingHom.Smooth ∧
        ∀ {y : Y.obj} (f : x ⟶ y) (g : b j ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g) :
    ∃ c : Λ × M → (X.prod Y).obj,
      (∀ i, Algebra.Smooth k ((X.prod Y).p.obj (c i)) ∧
        ∃ m : b i.2 ⟶ (c i).snd, (Y.p.map m).hom.toRingHom.Smooth) ∧
      (∀ x : (X.prod Y).obj, IsReduced ((X.prod Y).p.obj x) →
        ∀ p : PrimeSpectrum ((X.prod Y).p.obj x), ∃ (i : Λ × M) (x' : (X.prod Y).obj) (m : x ⟶ x'),
          Nonempty (c i ⟶ x') ∧ ((X.prod Y).p.map m).hom.toRingHom.Smooth ∧
            p ∈ Set.range (PrimeSpectrum.comap ((X.prod Y).p.map m).hom.toRingHom)) ∧
      ∀ (i : Λ × M) (x : (X.prod Y).obj), Algebra.Smooth k ((X.prod Y).p.obj x) →
        ∃ (d : (X.prod Y).obj) (m : x ⟶ d) (n : c i ⟶ d),
          ((X.prod Y).p.map m).hom.toRingHom.Smooth ∧
            ∀ {y : (X.prod Y).obj} (f : x ⟶ y) (g : c i ⟶ y),
              ∃! t : d ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
  choose c m n h using fun i : Λ × M => exists_isProductPoint (a i.1) (b i.2)
  refine ⟨c, fun i => ⟨(h i).smooth, n i, (h i).smooth_snd⟩, fun x hx p => ?_, fun i x hx => ?_⟩
  · obtain ⟨i, x₁, m₁, ⟨g₁⟩, h₁, p₁, rfl⟩ := exists_reach_map (fiberProductFst _ _) ha x hx p
    have hx₁ : IsReduced ((X.prod Y).p.obj x₁) := by
      algebraize [((X.prod Y).p.map m₁).hom.toRingHom]
      exact isReduced_of_smooth ((X.prod Y).p.obj x) _
    obtain ⟨j, x₂, m₂, ⟨g₂⟩, h₂, p₂, rfl⟩ := exists_reach_map (fiberProductSnd _ _) hb x₁ hx₁ p₁
    obtain ⟨t, -, -⟩ := (h (i, j)).existsUnique (z := x₂) (g₁ ≫ m₂.fst) g₂
    refine ⟨(i, j), x₂, m₁ ≫ m₂, ⟨t⟩, ?_, p₂, ?_⟩
    · rw [Functor.map_comp]
      exact h₁.comp h₂
    · rw [Functor.map_comp]
      rfl
  · exact exists_coproduct_of_pair (π := fiberProductFst X.toFinal Y.toFinal)
      (ρ := fiberProductSnd X.toFinal Y.toFinal) (h i).existsUnique (ha' i.1) (hb' i.2) x hx

end SatakeTheory.MainEquivalence

/-- **Products of prestacks with smooth charts** have them. -/
theorem DerivedGeometry.ClassicalPrestack.HasSmoothCharts.prod {k : Type u} [CommRing k]
    {X Y : ClassicalPrestack k} (hX : X.HasSmoothCharts) (hY : Y.HasSmoothCharts) :
    (X.prod Y).HasSmoothCharts := by
  obtain ⟨Λ, a, h₁, h₂, h₃⟩ := hX
  obtain ⟨M, b, h₁', h₂', h₃'⟩ := hY
  obtain ⟨c, hc, hc', hc''⟩ :=
    SatakeTheory.MainEquivalence.exists_productCharts a b h₂ h₂' h₃ h₃'
  exact ⟨Λ × M, c, fun i => (hc i).1, hc', hc''⟩

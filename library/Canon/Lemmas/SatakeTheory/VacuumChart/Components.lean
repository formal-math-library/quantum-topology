import Canon.Lemmas.DerivedGeometry.ClassicalDeRham.CentreAction
import Canon.Lemmas.RingTheory.NoetherianIdempotents
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.DisjointUnions

/-!
# Components of the coproduct of a point with itself

A functor between prestacks in groupoids takes a point `b` to a point whose maps to connected images
are elements of the centre before images of maps. Then the coproduct of the image of `b` with itself
is a finite disjoint union of images of the coproduct of `b` with itself.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_components`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {N Y : ClassicalPrestack k}
  (s : N.toBasedCategory ⥤ᵇ Y.toBasedCategory)

/-- A map of algebras out of a point under the image of a point `b` is that of a map to the image of
a point under `b`, up to an isomorphism. -/
theorem exists_comp_eq_map {b : N.obj} {d : Y.obj} (m : s.obj b ⟶ d) {S : CommAlgCat.{u} k}
    (π : Y.p.obj d ⟶ S) : ∃ (y : N.obj) (g : b ⟶ y) (q : d ⟶ s.obj y)
      (e : S ≅ Y.p.obj (s.obj y)), m ≫ q = s.map g ∧ Y.p.map q = π ≫ e.hom := by
  obtain ⟨y, g, _⟩ := N.exists_lift b (eqToHom (s.w_obj b).symm ≫ Y.p.map m ≫ π)
  have h := IsHomLift.fac' Y.p (eqToHom (s.w_obj b).symm ≫ Y.p.map m ≫ π) (s.map g)
  let e : S ≅ Y.p.obj (s.obj y) := eqToIso (IsHomLift.codomain_eq Y.p
    (eqToHom (s.w_obj b).symm ≫ Y.p.map m ≫ π) (s.map g)).symm
  obtain ⟨q, ⟨hq, hq'⟩, -⟩ := Y.existsUnique_factor m (s.map g) (π ≫ e.hom) (by simp [h, e])
  exact ⟨y, g, q, e, hq', hq⟩

/-- A map between images of points under `b` is the image of a map under `b` if it is one under the
image of `b`. -/
theorem exists_map_eq_of_map_comp_eq {b c c' : N.obj} (f : b ⟶ c) {f' : b ⟶ c'}
    {t : s.obj c ⟶ s.obj c'} (h : s.map f ≫ t = s.map f') :
    ∃ w : c ⟶ c', s.map w = t ∧ f ≫ w = f' := by
  let g : N.p.obj c ⟶ N.p.obj c' := eqToHom (s.w_obj c).symm ≫ Y.p.map t ≫ eqToHom (s.w_obj c')
  have := IsHomLift.of_fac _ g t (s.w_obj c) (s.w_obj c') rfl
  have : Y.p.IsHomLift (N.p.map f ≫ g) (s.map f') := h ▸ inferInstance
  have := s.isHomLift_map (N.p.map f ≫ g) f'
  obtain ⟨w, ⟨hw, hfw⟩, -⟩ := N.existsUnique_factor f f' g
    (IsHomLift.eq_of_isHomLift N.p _ f')
  have : N.p.IsHomLift g w := hw ▸ inferInstance
  refine ⟨w, ?_, hfw⟩
  have hp : Y.p.map (s.map w) = Y.p.map t :=
    (IsHomLift.fac' Y.p g (s.map w)).trans (IsHomLift.fac' Y.p g t).symm
  exact (Y.existsUnique_factor (s.map f) (s.map f ≫ t) (Y.p.map t) (Y.p.map_comp _ _).symm).unique
    ⟨hp, by rw [← Functor.map_comp, hfw, h]⟩ ⟨rfl, rfl⟩

variable {s} [s.toFunctor.Faithful] {b c : N.obj} {m₁ m₂ : b ⟶ c}
  (hc : ∀ {y : N.obj} (f g : b ⟶ y), ∃! t : c ⟶ y, m₁ ≫ t = f ∧ m₂ ≫ t = g)
  (hconn : ∀ e : N.p.obj c, e * e = e → e = 0 ∨ e = 1) {d : Y.obj} {m m' : s.obj b ⟶ d}
  (hd : ∀ {y : Y.obj} (f g : s.obj b ⟶ y), ∃! t : d ⟶ y, m ≫ t = f ∧ m' ≫ t = g)
  {B : Set Y.baseCenter}
  (h : ∀ {y : N.obj}, (b ⟶ y) → (∀ e : N.p.obj y, e * e = e → e = 0 ∨ e = 1) →
    ∀ f : s.obj b ⟶ s.obj y, ∃ β ∈ B, ∃ g : b ⟶ y, f = β.1.app _ ≫ s.map g)

include hc hconn hd h

/-- A connected component of the coproduct of the image of `b` with itself is the image of the
coproduct of `b` with itself, moved by an element of the centre. -/
theorem exists_component {e : Y.p.obj d} (he : e * e = e) (h₀ : e ≠ 0)
    (hp : ∀ x, x * x = x → e * x = x → x = 0 ∨ x = e) :
    ∃ β ∈ B, ∃ v : d ⟶ s.obj c, m ≫ v = s.map m₁ ∧ m' ≫ v = β.1.app _ ≫ s.map m₂ ∧
      (∀ x y, (Y.p.map v).hom x = (Y.p.map v).hom y ↔ e * x = e * y) ∧
        Function.Surjective (Y.p.map v).hom := by
  obtain ⟨y, g₀, q, ε, hq, hqε⟩ := exists_comp_eq_map s m
    (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (Ideal.span {1 - e})))
  have hε := (CommAlgCat.algEquivOfIso ε).bijective
  have hs : Function.Surjective (Y.p.map q).hom := by
    rw [hqε]
    exact hε.2.comp Ideal.Quotient.mk_surjective
  have hk (x z) : (Y.p.map q).hom x = (Y.p.map q).hom z ↔ e * x = e * z := by
    rw [hqε]
    refine hε.1.eq_iff.trans (Ideal.Quotient.eq.trans (Ideal.mem_span_singleton.trans
      ⟨fun ⟨a, ha⟩ => ?_, fun h => ⟨x - z, ?_⟩⟩))
    · linear_combination e * ha - a * he
    · linear_combination h
  have hqe : (Y.p.map q).hom e = 1 := by
    rw [← map_one (Y.p.map q).hom, hk, he, mul_one]
  have hy : ∀ x : Y.p.obj (s.obj y), x * x = x → x = 0 ∨ x = 1 := by
    intro x hx
    obtain ⟨r, rfl⟩ := hs x
    rw [← map_mul, hk] at hx
    have hr : (Y.p.map q).hom (e * r) = (Y.p.map q).hom r := by rw [map_mul, hqe, one_mul]
    refine (hp (e * r) ?_ ?_).imp (fun h => ?_) fun h => ?_
    · linear_combination (r * r) * he + hx
    · linear_combination r * he
    · rw [← hr, h, map_zero]
    · rw [← hr, h, hqe]
  obtain ⟨β, hβ, g, hg⟩ := h g₀ (s.w_obj y ▸ hy) (m' ≫ q)
  obtain ⟨u, ⟨hu₁, hu₂⟩, -⟩ := hc g₀ g
  obtain ⟨v, ⟨hv₁, hv₂⟩, -⟩ := hd (s.map m₁) (β.1.app _ ≫ s.map m₂)
  have hvu : v ≫ s.map u = q := by
    refine (hd (s.map g₀) (m' ≫ q)).unique ⟨?_, ?_⟩ ⟨hq, rfl⟩
    · rw [← Category.assoc, hv₁, ← Functor.map_comp, hu₁]
    · rw [← Category.assoc, hv₂, Category.assoc, ← Functor.map_comp, hu₂, hg]
  have hve : (Y.p.map v).hom e = 1 := by
    have hc' : ∀ x : Y.p.obj (s.obj c), x * x = x → x = 0 ∨ x = 1 := (s.w_obj c).symm ▸ hconn
    refine (hc' _ (by rw [← map_mul, he])).resolve_left fun h => h₀ ?_
    refine he.symm.trans (((hk e 0).1 ?_).trans (mul_zero e))
    rw [← hvu, Y.p.map_comp]
    exact congrArg (Y.p.map (s.map u)).hom (h.trans (map_zero (Y.p.map v).hom).symm)
  obtain ⟨v', hv'⟩ := exists_comp_eq_of_surjective hs v fun r hr => by
    have := (hk r 0).1 (hr.trans (map_zero _).symm)
    rw [← one_mul ((Y.p.map v).hom r), ← hve, ← map_mul, this, mul_zero, map_zero]
  have h₁ : v' ≫ s.map u = 𝟙 _ := eq_of_comp_eq_of_surjective hs (by
    rw [← Category.assoc, hv', hvu, Category.comp_id])
  obtain ⟨w, hw, hw₁⟩ := exists_map_eq_of_map_comp_eq s m₁ (f' := m₁) (t := s.map u ≫ v') (by
    rw [← Category.assoc, ← Functor.map_comp, hu₁, ← hq, Category.assoc, hv', hv₁])
  have hw₂ : m₂ ≫ w = m₂ := by
    have := Y.isStronglyCocartesian (β.1.app (s.obj b))
    have : IsIso (Y.p.map (β.1.app (s.obj b))) := β.2 (s.obj b) ▸ inferInstance
    have := Functor.IsStronglyCocartesian.isIso_of_base_isIso Y.p
      (Y.p.map (β.1.app (s.obj b))) (β.1.app (s.obj b))
    refine s.toFunctor.map_injective ((cancel_epi (β.1.app (s.obj b))).1 ?_)
    rw [Functor.map_comp, hw, ← Functor.map_comp_assoc, hu₂, ← Category.assoc, ← hg, Category.assoc,
      hv', hv₂]
  have h₂ : s.map u ≫ v' = 𝟙 _ := by
    rw [← hw, (hc m₁ m₂).unique ⟨hw₁, hw₂⟩ ⟨Category.comp_id _, Category.comp_id _⟩]
    exact s.toFunctor.map_id c
  have hv'' := (CommAlgCat.algEquivOfIso (Y.p.mapIso ⟨v', s.map u, h₁, h₂⟩)).bijective
  refine ⟨β, hβ, v, hv₁, hv₂, fun x z => ?_, ?_⟩
  · rw [← hk, ← hv', Y.p.map_comp]
    exact hv''.1.eq_iff
  · rw [← hv', Y.p.map_comp]
    exact hv''.2.comp hs

variable (s) in
/-- **Components of the coproduct of a point with itself.** If the maps from the image of a point
`b` to connected images are elements of a part `B` of the centre before images of maps, the
coproduct `d` of the image with itself is a finite disjoint union of images of the coproduct `c` of
`b` with itself, if this is connected. -/
theorem exists_components [IsNoetherianRing (Y.p.obj d)] :
    ∃ (ι : Type) (_ : Finite ι) (β : ι → Y.baseCenter) (p : ι → (d ⟶ s.obj c)),
      (Function.Bijective fun (r : Y.p.obj d) i => (Y.p.map (p i)).hom r) ∧
      ∀ i, β i ∈ B ∧ m ≫ p i = s.map m₁ ∧ m' ≫ p i = (β i).1.app _ ≫ s.map m₂ := by
  obtain ⟨n, e, he, hp⟩ := IsNoetherianRing.exists_completeOrthogonalIdempotents (Y.p.obj d)
  choose β hβ v hv hv' hk hs using fun i =>
    exists_component hc hconn hd h (he.idem i) (hp i).1 (hp i).2
  refine ⟨Fin n, inferInstance, β, v, ⟨fun x y hxy => ?_, fun z => ?_⟩, fun i =>
    ⟨hβ i, hv i, hv' i⟩⟩
  · rw [← one_mul x, ← one_mul y, ← he.complete, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (hk i x y).1 (congrFun hxy i)
  · choose r hr using fun i => hs i (z i)
    refine ⟨∑ j, e j * r j, funext fun i => (hr i).symm ▸ (hk i _ _).2 ?_⟩
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hj => ?_) (by simp), ← mul_assoc, he.idem i]
    rw [← mul_assoc, he.ortho hj.symm, zero_mul]

end DerivedGeometry.ClassicalPrestack

end

import Canon.Lemmas.SatakeTheory.Values.Proofs.OpenCharts
import Canon.Lemmas.LanglandsStatement.Whittaker.InfinitesimalLifting
import Canon.MainEquivalence.SmoothCharts

/-!
# Smooth charts that are integral

A prestack in groupoids with smooth charts over a field has smooth charts whose algebras are
domains: basic open parts of the given ones.

## Main definitions and results

* `DerivedGeometry.ClassicalPrestack.IsAway`: basic open parts of a point.
* `DerivedGeometry.ClassicalPrestack.HasSmoothCharts.exists_isDomain`
-/

noncomputable section

universe u

open CategoryTheory SatakeTheory

namespace DerivedGeometry.ClassicalPrestack

section Away

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {a b : X.obj}

/-- A map of points is *a basic open part* if its algebras are a localisation at one element. -/
def IsAway (m : a ⟶ b) (g : X.p.obj a) : Prop :=
  letI := (X.p.map m).hom.toRingHom.toAlgebra
  IsLocalization.Away g (X.p.obj b)

/-- Points have basic open parts. -/
theorem exists_isAway (a : X.obj) (g : X.p.obj a) : ∃ (b : X.obj) (m : a ⟶ b), IsAway m g := by
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso a (CommAlgCat.ofHom
    (IsScalarTower.toAlgHom k (X.p.obj a) (Localization.Away g)))
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  exact ⟨b, m, IsLocalization.isLocalization_of_algEquiv (.powers g) (AlgEquiv.ofRingEquiv
    (f := (CommAlgCat.algEquivOfIso e).toRingEquiv) fun r =>
      (congrArg (fun g => g.hom r) hm).symm : Localization.Away g ≃ₐ[_] X.p.obj b)⟩

variable {m : a ⟶ b} {g : X.p.obj a} (h : IsAway m g)
include h

namespace IsAway

/-- Basic open parts are smooth. -/
theorem smooth : (X.p.map m).hom.toRingHom.Smooth :=
  letI := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsLocalization.Away g (X.p.obj b) := h
  Algebra.Smooth.of_isLocalization_Away g

/-- The primes of a basic open part are those that do not contain the element. -/
theorem range_comap : Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom) =
    (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum (X.p.obj a))) :=
  letI := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsLocalization.Away g (X.p.obj b) := h
  PrimeSpectrum.localization_away_comap_range (X.p.obj b) g

/-- The element is invertible on the basic open part. -/
theorem isUnit : IsUnit ((X.p.map m).hom g) :=
  letI := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsLocalization.Away g (X.p.obj b) := h
  IsLocalization.Away.algebraMap_isUnit g

/-- Maps out of a basic open part are determined by those of the point. -/
theorem hom_ext {c : X.obj} {f f' : b ⟶ c} (hf : m ≫ f = m ≫ f') : f = f' := by
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsLocalization.Away g (X.p.obj b) := h
  refine X.hom_ext_of_factor m (CommAlgCat.hom_ext (AlgHom.coe_ringHom_injective
    (IsLocalization.ringHom_ext (.powers g) (RingHom.ext fun r => ?_)))) hf
  exact ConcreteCategory.congr_hom
    ((X.p.map_comp m f).symm.trans ((congrArg X.p.map hf).trans (X.p.map_comp m f'))) r

/-- **Maps out of a basic open part** are maps that make the element invertible. -/
theorem exists_comp_eq {c : X.obj} (f : a ⟶ c) (hf : IsUnit ((X.p.map f).hom g)) :
    ∃ t : b ⟶ c, m ≫ t = f := by
  let _ := (X.p.map m).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj a) (X.p.obj b) :=
    .of_algebraMap_eq fun r => ((X.p.map m).hom.commutes r).symm
  have : IsLocalization.Away g (X.p.obj b) := h
  have hg (y : Submonoid.powers g) : IsUnit ((X.p.map f).hom y) := by
    obtain ⟨_, n, rfl⟩ := y
    exact map_pow (X.p.map f).hom g n ▸ hf.pow n
  obtain ⟨t, -, ht⟩ := X.exists_factor m f
    (CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := .powers g) (f := (X.p.map f).hom) hg))
    (CommAlgCat.hom_ext (AlgHom.ext fun r =>
      (IsLocalization.lift_eq (M := .powers g) (S := X.p.obj b) hg r).symm))
  exact ⟨t, ht⟩

end IsAway

end Away

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- A smooth algebra is a domain near each prime. -/
theorem exists_isDomain_away_of_smooth (k : Type u) [Field k] {A : Type u} [CommRing A]
    [Algebra k A] [Algebra.Smooth k A] (p : PrimeSpectrum A) :
    ∃ g ∉ p.asIdeal, IsDomain (Localization.Away g) :=
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := isRegularLocalRing_of_smooth k p
  have := IsRegularLocalRing.isDomain (Localization.AtPrime p.asIdeal)
  exists_isDomain_away p.asIdeal

/-- **Prestacks with smooth charts have integral smooth charts.** -/
theorem HasSmoothCharts.exists_isDomain (hX : X.HasSmoothCharts) :
    ∃ (Λ : Type (u + 1)) (a : Λ → X.obj),
      (∀ i, Algebra.Smooth k (X.p.obj (a i)) ∧ IsDomain (X.p.obj (a i))) ∧
      (∀ x : X.obj, IsReduced (X.p.obj x) → ∀ p : PrimeSpectrum (X.p.obj x),
        ∃ (i : Λ) (b : X.obj) (m : x ⟶ b), Nonempty (a i ⟶ b) ∧
          (X.p.map m).hom.toRingHom.Smooth ∧
            p ∈ Set.range (PrimeSpectrum.comap (X.p.map m).hom.toRingHom)) ∧
      ∀ (i : Λ) (x : X.obj), Algebra.Smooth k (X.p.obj x) →
        ∃ (c : X.obj) (m : x ⟶ c) (n : a i ⟶ c), (X.p.map m).hom.toRingHom.Smooth ∧
          ∀ {y : X.obj} (f : x ⟶ y) (g : a i ⟶ y), ∃! t : c ⟶ y, m ≫ t = f ∧ n ≫ t = g := by
  obtain ⟨Λ, a, ha, hp, hc⟩ := hX
  refine ⟨{b : X.obj // (Algebra.Smooth k (X.p.obj b) ∧ IsDomain (X.p.obj b)) ∧
    ∃ (i : Λ) (m : a i ⟶ b) (g : X.p.obj (a i)), IsAway m g}, Subtype.val, fun i => i.2.1,
    fun x hx p => ?_, ?_⟩
  · obtain ⟨i, b, m, ⟨n⟩, hm, q, rfl⟩ := hp x hx p
    have := ha i
    obtain ⟨g, hg, hd⟩ := exists_isDomain_away_of_smooth k
      (PrimeSpectrum.comap (X.p.map n).hom.toRingHom q)
    obtain ⟨a', j, hj⟩ := exists_isAway (a i) g
    obtain ⟨b', l, hl⟩ := exists_isAway b ((X.p.map n).hom g)
    obtain ⟨n', hn'⟩ := hj.exists_comp_eq (n ≫ l) (by
      rw [X.p.map_comp]
      exact hl.isUnit)
    let _ := (X.p.map j).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj (a i)) (X.p.obj a') :=
      .of_algebraMap_eq fun r => ((X.p.map j).hom.commutes r).symm
    have : IsLocalization.Away g (X.p.obj a') := hj
    have : Algebra.Smooth (X.p.obj (a i)) (X.p.obj a') := hj.smooth
    obtain ⟨r, rfl⟩ : q ∈ Set.range (PrimeSpectrum.comap (X.p.map l).hom.toRingHom) :=
      hl.range_comap.symm ▸ hg
    exact ⟨⟨a', ⟨.comp k (X.p.obj (a i)) _, (IsLocalization.algEquiv (.powers g)
      (Localization.Away g) (X.p.obj a')).symm.toMulEquiv.isDomain _⟩, i, j, g, hj⟩, b', m ≫ l,
      ⟨n'⟩, (X.p.map_comp m l).symm ▸ hm.comp hl.smooth, r, by rw [X.p.map_comp]; rfl⟩
  · rintro ⟨a', h, i, j, g, hj⟩ x hx
    obtain ⟨c, m, n, hm, hc⟩ := hc i x hx
    obtain ⟨c', l, hl⟩ := exists_isAway c ((X.p.map n).hom g)
    obtain ⟨n', hn'⟩ := hj.exists_comp_eq (n ≫ l) (by
      rw [X.p.map_comp]
      exact hl.isUnit)
    refine ⟨c', m ≫ l, n', (X.p.map_comp m l).symm ▸ hm.comp hl.smooth, fun {y} f f' => ?_⟩
    obtain ⟨t, ⟨ht, ht'⟩, hu⟩ := hc f (j ≫ f')
    have e := ConcreteCategory.congr_hom
      ((X.p.map_comp n t).symm.trans ((congrArg X.p.map ht').trans (X.p.map_comp j f'))) g
    obtain ⟨t', rfl⟩ := hl.exists_comp_eq t (e ▸ hj.isUnit.map (X.p.map f').hom)
    refine ⟨t', ⟨?_, ?_⟩, fun s hs => ?_⟩
    · rw [Category.assoc, ht]
    · exact hj.hom_ext (by rw [reassoc_of% hn', ht'])
    · exact hl.hom_ext (hu _ ⟨by rw [← hs.1, Category.assoc], by rw [← hs.2, ← reassoc_of% hn']⟩)

end DerivedGeometry.ClassicalPrestack

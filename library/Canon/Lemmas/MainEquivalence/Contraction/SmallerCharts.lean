import Canon.LanglandsStatement.StackLine
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Coordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.LocallyDomain
import Canon.Lemmas.MainEquivalence.Chart.PolynomialLines
import Canon.Lemmas.MainEquivalence.Contraction.CommonPoints
import Canon.Lemmas.MainEquivalence.Truncation.LocalisedChart

/-!
# Smaller contracting charts

Near a point over the ground field the base of a contracting chart may be replaced by a smaller one
that is a domain and has coordinates, and such that a given line has a generator on the chart. The
common points with other charts keep the bound of their dimension.

## Main definition

* `DerivedGeometry.ClassicalPrestack.ContractingChart.IsSmaller`: smaller contracting charts.

## Main results

* `DerivedGeometry.ClassicalPrestack.ContractingChart.exists_isSmaller_coordinateSystem`
* `DerivedGeometry.ClassicalPrestack.ContractingChart.exists_isSmaller_generator`
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement

open MvPolynomial in
/-- Invertible modules over an algebra that is isomorphic to polynomials over a smooth algebra have
a generator near each point of the latter. -/
theorem AlgEquiv.exists_smul_mem_span_singleton {k A R σ : Type*} [Field k] [CommRing R]
    [IsDomain R] [Algebra k R] [Algebra.Smooth k R] [CommRing A] [Algebra k A]
    (e : A ≃ₐ[k] MvPolynomial σ R) (p : Ideal R) [p.IsPrime] (M : Type*) [AddCommGroup M]
    [Module A M] [Module.Invertible A M] :
    ∃ m : M, ∃ g ∉ p, ∀ y : M, e.symm (C g) • y ∈ Submodule.span A {m} := by
  let _ : Algebra A (MvPolynomial σ R) := e.toRingHom.toAlgebra
  let _ : Module (MvPolynomial σ R) M := Module.compHom M e.symm.toRingHom
  have : IsScalarTower A (MvPolynomial σ R) M := .of_algebraMap_smul fun a m ↦
    congrArg (· • m) (e.symm_apply_apply a)
  have : IsLocalization (⊥ : Submonoid A) (MvPolynomial σ R) :=
    .of_le_isUnit_of_bijective (by rintro _ ⟨_, rfl, rfl⟩; exact isUnit_one.map (algebraMap A _))
      e.bijective
  have := isLocalizedModule_id (⊥ : Submonoid A) M (MvPolynomial σ R)
  have := Module.Invertible.of_isLocalization (A := MvPolynomial σ R) (⊥ : Submonoid A)
    (LinearMap.id : M →ₗ[A] M)
  obtain ⟨m, g, hg, h⟩ := MvPolynomial.exists_smul_mem_span_singleton (σ := σ) k p M
  refine ⟨m, g, hg, fun y ↦ ?_⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h y)
  exact Submodule.mem_span_singleton.2 ⟨e.symm a, ha⟩

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] ContractingChart.CommonPoint.commRing

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- A contracting chart `d` is *smaller* than `c` if its zero section comes from the one of `c` and
common points of `c` and another chart give such points of `d`, with an algebra of at most the same
dimension. -/
structure ContractingChart.IsSmaller (d c : X.ContractingChart) : Prop where
  exists_hom : ∃ g : c.point ⟶ d.point, d.zeroIdeal = c.zeroIdeal.map (X.p.map g).hom
  exists_commonPoint {c' : X.ContractingChart} (p : c.CommonPoint c') :
    ∃ q : d.CommonPoint c', ringKrullDim q.core ≤ ringKrullDim p.core

namespace ContractingChart

variable {c d e : X.ContractingChart}

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth

/-- Smaller charts of smaller charts. -/
theorem IsSmaller.trans (h : e.IsSmaller d) (h' : d.IsSmaller c) : e.IsSmaller c where
  exists_hom := by
    obtain ⟨g, hg⟩ := h.exists_hom
    obtain ⟨g', hg'⟩ := h'.exists_hom
    exact ⟨g' ≫ g, by rw [hg, hg', map_comp_eq]⟩
  exists_commonPoint p := by
    obtain ⟨q, hq⟩ := h'.exists_commonPoint p
    obtain ⟨r, hr⟩ := h.exists_commonPoint q
    exact ⟨r, hr.trans hq⟩

/-- The common points of two smaller charts. -/
theorem IsSmaller.exists_commonPoint₂ {c' d' : X.ContractingChart} (h : d.IsSmaller c)
    (h' : d'.IsSmaller c') (p : c.CommonPoint c') :
    ∃ q : d.CommonPoint d', ringKrullDim q.core ≤ ringKrullDim p.core := by
  obtain ⟨q, hq⟩ := h.exists_commonPoint p
  obtain ⟨r, hr⟩ := h'.exists_commonPoint q.symm
  exact ⟨r.symm, hr.trans hq⟩

/-- The points of a contracting chart give points of its base. -/
def basePoint (c : X.ContractingChart) {x : X.obj} (f : c.point ⟶ x) : c.base →ₐ[k] X.p.obj x :=
  (X.p.map f).hom.comp (c.coordinates.symm.toAlgHom.comp (IsScalarTower.toAlgHom k c.base _))

variable (c) in
/-- The chart over a localisation of the base is smaller. -/
theorem exists_isSmaller {x : X.obj} (f : c.point ⟶ x) {s : c.base}
    (hs : IsUnit (c.basePoint f s)) : ∃ (d : X.ContractingChart) (g : c.point ⟶ d.point),
      d.IsSmaller c ∧ IsUnit (c.basePoint g s) ∧ Nonempty (Localization.Away s ≃ₐ[k] d.base) ∧
      Nonempty (d.point ⟶ x) := by
  obtain ⟨d, g, _, hz, he, hg⟩ := c.exists_epi_away s
  obtain ⟨f', -⟩ := (hg f).2 hs
  exact ⟨d, g, ⟨⟨g, hz⟩, fun {c'} p ↦ p.exists_away (g' := 𝟙 _) (s' := 1) hg
    (fun f ↦ ⟨fun _ ↦ by rw [map_one]; exact isUnit_one, fun _ ↦ ⟨f, Category.id_comp _⟩⟩) hz (by
      rw [X.p.map_id]; exact (Ideal.map_id _).symm)⟩, (hg g).1 ⟨𝟙 _, Category.comp_id _⟩, he, ⟨f'⟩⟩

variable {x : X.obj} (hx : Function.Bijective (algebraMap k (X.p.obj x)))

include hx

/-- A function that does not vanish at a point over the ground field is a unit there. -/
theorem isUnit_basePoint {f : c.point ⟶ x} {s : c.base} (hs : s ∉ RingHom.ker (c.basePoint f)) :
    IsUnit (c.basePoint f s) := isUnit_of_bijective hx hs

/-- The functions that vanish at a point over the ground field form a prime ideal. -/
theorem isPrime_ker_basePoint (f : c.point ⟶ x) : (RingHom.ker (c.basePoint f)).IsPrime := by
  have : IsDomain (X.p.obj x) := (RingEquiv.ofBijective _ hx).symm.toMulEquiv.isDomain
  exact RingHom.ker_isPrime _

/-- The base of a smaller chart has coordinates. -/
theorem exists_isSmaller_coordinateSystem (f : c.point ⟶ x) : ∃ d : X.ContractingChart,
    d.IsSmaller c ∧ (∃ n, Nonempty (CoordinateSystem k d.base (Fin n))) ∧
      Nonempty (d.point ⟶ x) := by
  have := isPrime_ker_basePoint hx f
  obtain ⟨s, hs, h⟩ := exists_coordinateSystem_away (k := k) (RingHom.ker (c.basePoint f))
  obtain ⟨d, g, hd, -, ⟨e⟩, hf⟩ := c.exists_isSmaller f (isUnit_basePoint hx hs)
  let _ : Algebra c.base d.base := (e.toRingHom.comp (algebraMap c.base _)).toAlgebra
  have : IsScalarTower k c.base d.base := .of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have : IsLocalization.Away s d.base :=
    IsLocalization.isLocalization_of_algEquiv (.powers s)
      (AlgEquiv.ofRingEquiv (f := e.toRingEquiv) fun _ ↦ rfl)
  exact ⟨d, hd, h d.base, hf⟩

/-- The base of a smaller chart is a domain. -/
theorem exists_isSmaller_isDomain (f : c.point ⟶ x) : ∃ d : X.ContractingChart,
    d.IsSmaller c ∧ IsDomain d.base ∧ Nonempty (d.point ⟶ x) := by
  have := isPrime_ker_basePoint hx f
  have : IsRegularRing c.base := Algebra.Smooth.isRegularRing k _
  have : IsDomain (Localization.AtPrime (RingHom.ker (c.basePoint f))) :=
    IsRegularLocalRing.isDomain _
  obtain ⟨s, hs, h⟩ := exists_away_isDomain (RingHom.ker (c.basePoint f))
  obtain ⟨d, g, hd, -, ⟨e⟩, hf⟩ := c.exists_isSmaller f (isUnit_basePoint hx hs)
  have := h (Localization.Away s)
  exact ⟨d, hd, e.symm.toMulEquiv.isDomain, hf⟩

/-- A line has a generator on a smaller chart. -/
theorem exists_isSmaller_generator (f : c.point ⟶ x) (L : StackLine X) :
    ∃ d : X.ContractingChart, d.IsSmaller c ∧ IsDomain d.base ∧ (∃ ω : L.module d.point,
      Submodule.span (X.p.obj d.point) {ω} = ⊤) ∧ Nonempty (d.point ⟶ x) := by
  obtain ⟨c', hc, _, ⟨f⟩⟩ := exists_isSmaller_isDomain hx f
  have := isPrime_ker_basePoint hx f
  obtain ⟨ω, s, hs, h⟩ := c'.coordinates.exists_smul_mem_span_singleton
    (RingHom.ker (c'.basePoint f)) (L.module c'.point)
  obtain ⟨d, g, hd, hu, ⟨e⟩, hf⟩ := c'.exists_isSmaller f (isUnit_basePoint hx hs)
  have : IsDomain (Localization.Away s) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hs (h ▸ zero_mem _))
  refine ⟨d, hd.trans hc, e.symm.toMulEquiv.isDomain, ⟨L.map g ω, ?_⟩, hf⟩
  rw [eq_top_iff, ← L.span_range_map g, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h y)
  refine (Submodule.smul_mem_iff_of_isUnit _ hu).1 ?_
  exact Submodule.mem_span_singleton.2 ⟨(X.p.map g).hom a, by
    rw [← L.map_smul, ha, L.map_smul]; rfl⟩

end ContractingChart

end DerivedGeometry.ClassicalPrestack

import Canon.Lemmas.MainEquivalence.Truncation.LocalisedChart

/-!
# Small charts

Principal open parts of smooth charts of a prestack in groupoids are smooth charts. Near a point of
its zero section, a contracting chart may be replaced by a localisation that lies in a given open
part and has coordinates on its base.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_principalPart`
* `DerivedGeometry.ClassicalPrestack.ContractingChart.exists_small`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth ContractingChart.smooth_point

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- Principal open parts of smooth charts are smooth charts. -/
theorem exists_principalPart {a : X.obj} (ha : Algebra.Smooth k (X.p.obj a))
    (ha' : X.HasInfinitesimalLifting a) (g : X.p.obj a) :
    ∃ (b : X.obj) (m : a ⟶ b), Algebra.Smooth k (X.p.obj b) ∧ X.HasInfinitesimalLifting b ∧ Epi m ∧
      ∀ {x : X.obj} (f : a ⟶ x), (∃ f', m ≫ f' = f) ↔ IsUnit ((X.p.map f).hom g) := by
  let B := Localization.Away g
  obtain ⟨b, m, e, hm⟩ := X.exists_lift_iso a (S := .of k B)
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k (X.p.obj a) B))
  have : Algebra.Smooth k B :=
    have := Algebra.Smooth.of_isLocalization_Away (R := X.p.obj a) (A := B) g
    Algebra.Smooth.comp k (X.p.obj a) B
  exact ⟨b, m, .of_equiv (CommAlgCat.algEquivOfIso e), ha'.of_isLocalization g e hm,
    epi_of_isLocalization g e hm, fun f ↦ exists_comp_eq_iff g e hm f⟩

/-- Isomorphisms of the algebras of points keep the zeros of ideals. -/
theorem map_comp_eq_top_iff {a x y : X.obj} (f : a ⟶ x) {g : x ⟶ y}
    (hg : Function.Bijective (X.p.map g).hom) (I : Ideal (X.p.obj a)) :
    I.map (X.p.map (f ≫ g)).hom = ⊤ ↔ I.map (X.p.map f).hom = ⊤ := by
  rw [map_comp_eq]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ Ideal.map_top _⟩
  rw [← Ideal.comap_map_of_bijective (X.p.map g).hom hg (I := I.map (X.p.map f).hom), h,
    Ideal.comap_top]

namespace ContractingChart

variable [IsAlgClosed k] (c : X.ContractingChart) {W : ObjectProperty X.obj} (hW : X.IsOpenPart W)
  {x : X.obj} (hx : Function.Bijective (algebraMap k (X.p.obj x))) (f : c.point ⟶ x)
  (hf : c.zeroIdeal.map (X.p.map f).hom ≠ ⊤) (hWx : W x)

include hW hx hf hWx

/-- An open part that meets the zero section contains the chart where some function of the base is
invertible. -/
private theorem exists_forall_isUnit : ∃ s : c.base,
    IsUnit ((X.p.map f).hom (c.coordinates.symm (MvPolynomial.C s))) ∧
      ∀ {y : X.obj} (g : c.point ⟶ y),
        IsUnit ((X.p.map g).hom (c.coordinates.symm (MvPolynomial.C s))) → W y := by
  obtain ⟨I, hI⟩ := hW.exists_ideal c.point
  obtain ⟨i, hi, hfi⟩ := (map_eq_top_iff hx f I).1 ((hI x f).1 hWx)
  let s := MvPolynomial.constantCoeff (c.coordinates i)
  let u := c.coordinates.symm (MvPolynomial.C s)
  have hu : u - i ∈ c.zeroIdeal := (c.mem_zeroIdeal_iff _).2 (by simp [u, s])
  have hfu : (X.p.map f).hom u = (X.p.map f).hom i := by
    rw [← sub_eq_zero, ← map_sub]
    by_contra h
    exact hf ((map_eq_top_iff hx f _).2 ⟨_, hu, h⟩)
  obtain ⟨n, hn⟩ := FurtherNotions.WeightFiltration.exists_pow_mem_of_forall_point (I := I) (f := u)
    fun q hq ↦ c.apply_eq_zero hI q hq hi
  refine ⟨s, hfu ▸ isUnit_of_bijective hx hfi, fun {y} g hg ↦ (hI y g).2 ?_⟩
  exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hn)
    (map_pow (X.p.map g).hom u n ▸ hg.pow n)

/-- **Small contracting charts**: near a point of the zero section in an open part, a localisation
of the chart lies in this part and has coordinates on its base. -/
theorem exists_small : ∃ (c' : X.ContractingChart) (g : c.point ⟶ c'.point) (s : X.p.obj c.point),
    Epi g ∧
    (∀ {y : X.obj} (f : c.point ⟶ y), (∃ f', g ≫ f' = f) ↔ IsUnit ((X.p.map f).hom s)) ∧
    c'.zeroIdeal = c.zeroIdeal.map (X.p.map g).hom ∧ W c'.point ∧ (∃ f', g ≫ f' = f) ∧
    ∃ n, Nonempty (CoordinateSystem k c'.base (Fin n)) := by
  obtain ⟨r, hr, hr'⟩ := c.exists_forall_isUnit hW hx f hf hWx
  let φ : c.base →+* X.p.obj x :=
    (X.p.map f).hom.toRingHom.comp (c.coordinates.symm.toRingEquiv.toRingHom.comp MvPolynomial.C)
  have : IsDomain (X.p.obj x) := (RingEquiv.ofBijective _ hx).symm.toMulEquiv.isDomain k
  have := RingHom.ker_isPrime φ
  obtain ⟨u, hu, hcoord⟩ := SatakeTheory.CoarseFunctor.Presentation.exists_mul_coordinates (k := k)
    (RingHom.ker φ) r
  obtain ⟨c', g, hg, hz, ⟨e⟩, hloc⟩ := c.exists_epi_away (u * r)
  have hmul {y : X.obj} (f : c.point ⟶ y) : (X.p.map f).hom (c.coordinates.symm
      (MvPolynomial.C (u * r))) = (X.p.map f).hom (c.coordinates.symm (MvPolynomial.C u)) *
        (X.p.map f).hom (c.coordinates.symm (MvPolynomial.C r)) := by
    simp only [map_mul]
  obtain ⟨n, ⟨h⟩⟩ := hcoord (Localization.Away (u * r))
  refine ⟨c', g, _, hg, hloc, hz, hr' g (isUnit_of_mul_isUnit_right
    (hmul g ▸ (hloc g).1 ⟨𝟙 _, Category.comp_id _⟩)), (hloc f).2 ?_, n, h.nonempty_of_algEquiv e⟩
  rw [hmul]
  exact (isUnit_of_bijective hx hu).mul hr

end ContractingChart

end DerivedGeometry.ClassicalPrestack

end

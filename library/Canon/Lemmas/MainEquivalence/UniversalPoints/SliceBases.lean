import Canon.Lemmas.MainEquivalence.Contraction.ChartsOfType
import Canon.Lemmas.MainEquivalence.UniversalPoints.SlicePoints

/-!
# Bases of slices

Let `p : P → B` and `q : P → M` be morphisms of prestacks in groupoids. Universal points of `P` over
a chart of `M` that form a contracting chart are a slice of `B`. Near a given point the chart of `M`
may be chosen in given open parts, such that it has coordinates and a given line has a generator on
it. Open parts that contain the zero section of a contracting chart contain the chart.

## Main results

* `DerivedGeometry.ClassicalPrestack.exists_sliceChart_of_isInitial`
* `DerivedGeometry.ClassicalPrestack.IsOpenPart.of_zeroSection`
* `DerivedGeometry.ClassicalPrestack.HasInfinitesimalLifting.exists_span_eq_top`
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement

namespace DerivedGeometry.ClassicalPrestack

attribute [local instance] ContractingChart.commRing ContractingChart.algebra
  ContractingChart.smooth_point

/-- The inverse image of an open part is open. -/
theorem IsOpenPart.inverseImage {k : Type u} [CommRing k] {B P : ClassicalPrestack k}
    {U : ObjectProperty B.obj} (hU : B.IsOpenPart U)
    (p : P.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    P.IsOpenPart (U.inverseImage p.toFunctor) where
  of_hom f := hU.of_hom (p.map f)
  exists_ideal x h := by
    have : Algebra.FiniteType k (B.p.obj (p.obj x)) := p.w_obj x ▸ h
    obtain ⟨I, hI⟩ := hU.exists_ideal (p.obj x)
    have h : ∃ I : Ideal ((p.toFunctor ⋙ B.p).obj x), ∀ (y : P.obj) (f : x ⟶ y),
        U (p.obj y) ↔ I.map ((p.toFunctor ⋙ B.p).map f).hom = ⊤ :=
      ⟨I, fun y f ↦ hI _ (p.map f)⟩
    exact p.w ▸ h

section Slice

variable {k : Type u} [CommRing k] {B P M : ClassicalPrestack k}
  {p : P.toBasedCategory ⥤ᵇ B.toBasedCategory} {q : P.toBasedCategory ⥤ᵇ M.toBasedCategory}

/-- Images of universal points over the same point are isomorphic. -/
theorem nonempty_iso_of_isInitial {a : M.obj} {E E' : StructuredArrow a q.toFunctor}
    (hE : Limits.IsInitial E) (hE' : Limits.IsInitial E') {c : P.obj} {d : B.obj} (e : E.right ≅ c)
    (g : p.obj E'.right ≅ d) : Nonempty (p.obj c ≅ d) :=
  ⟨p.toFunctor.mapIso (e.symm ≪≫ (StructuredArrow.proj _ _).mapIso (hE.uniqueUpToIso hE')) ≪≫ g⟩

/-- Universal points over a chart that form a contracting chart are a slice. -/
theorem exists_sliceChart_of_isInitial {U : ObjectProperty B.obj} {a : M.obj}
    {E : StructuredArrow a q.toFunctor} (hE : Limits.IsInitial E) {c : P.ContractingChart}
    (e : E.right ≅ c.point) {t : M.p.obj a →ₐ[k] c.base} (ht : Function.Bijective t)
    (hc : ∀ s, c.coordinates ((P.p.map e.hom).hom ((algebraMapOver E).hom s)) =
      MvPolynomial.C (t s))
    [IsDomain (M.p.obj a)] {n : ℕ} (x : CoordinateSystem k (M.p.obj a) (Fin n))
    (hl : B.HasInfinitesimalLifting (p.obj c.point))
    (hU : ∀ {y : P.obj} (f : c.point ⟶ y),
      U (p.obj y) ↔ c.zeroIdeal.map (P.p.map f).hom = ⊤) :
    ∃ S : SliceChart p q U, S.base = a ∧ S.chart = c := by
  let ε : M.p.obj a ≃ₐ[k] c.base := .ofBijective t ht
  obtain ⟨z⟩ := x.nonempty_of_algEquiv ε
  exact ⟨{
    base := a
    chart := c
    hom := E.hom ≫ q.map e.hom
    isInitial := hE.ofIso (StructuredArrow.isoMk e rfl)
    equiv := ε
    coordinates_hom := fun s ↦ (congrArg (fun m ↦ c.coordinates (m.hom s))
      (algebraMapOver_comp_map (a := .mk (E.hom ≫ q.map e.hom)) e.hom rfl).symm).trans (hc s)
    isDomain := ε.symm.toMulEquiv.isDomain (M.p.obj a)
    system := ⟨n, z⟩
    hasInfinitesimalLifting := hl
    iff_map_eq_top := hU }, rfl, rfl⟩

end Slice

section Field

variable {k : Type u} [Field k] {X : ClassicalPrestack k}

/-- **An open part that contains the zero section** of a contracting chart contains the chart. -/
theorem IsOpenPart.of_zeroSection [IsAlgClosed k] {W : ObjectProperty X.obj} (hW : X.IsOpenPart W)
    {c : X.ContractingChart} {x : X.obj} {m : c.point ⟶ x}
    (hm : Function.Surjective (X.p.map m).hom)
    (hm' : RingHom.ker (X.p.map m).hom ≤ c.zeroIdeal) (hx : W x) : W c.point := by
  obtain ⟨I, hI⟩ := hW.exists_ideal c.point
  obtain ⟨i, hi, hi'⟩ := (Ideal.mem_map_iff_of_surjective _ hm).1
    (((hI x m).1 hx).ge (Submodule.mem_top (x := 1)))
  have h₁ : MvPolynomial.constantCoeff (c.coordinates i) = 1 := by
    have h := (c.mem_zeroIdeal_iff (i - 1)).1 (hm' (by
      rw [RingHom.mem_ker, map_sub, map_one]
      exact sub_eq_zero.2 hi'))
    rwa [map_sub, map_sub, map_one, map_one, sub_eq_zero] at h
  by_contra hc
  obtain ⟨q, hq⟩ : ∃ q : X.p.obj c.point →ₐ[k] k, ∀ r ∈ I, q r = 0 := by
    by_contra! h
    refine hc ((hI _ (𝟙 _)).2 ?_)
    obtain ⟨n, hn⟩ := FurtherNotions.WeightFiltration.exists_pow_mem_of_forall_point
      (I := I) (f := 1) fun q hq ↦ by
        obtain ⟨r, hr, hr'⟩ := h q
        exact (hr' (hq r hr)).elim
    rw [one_pow] at hn
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ hn) (by simp)
  have h₂ := c.apply_eq_zero hI q hq hi
  rw [h₁, map_one, map_one, map_one] at h₂
  exact one_ne_zero h₂

/-- A line has a generator near each point of an integral smooth chart. -/
theorem exists_lineGenerator (L : StackLine X) {a : X.obj} [Algebra.Smooth k (X.p.obj a)]
    [IsDomain (X.p.obj a)] (p : Ideal (X.p.obj a)) [p.IsPrime] :
    ∃ (ω : L.module a), ∃ s ∉ p, ∀ {y : X.obj} (m : a ⟶ y),
      IsUnit ((X.p.map m).hom s) → Submodule.span (X.p.obj y) {L.map m ω} = ⊤ := by
  let e := MvPolynomial.isEmptyAlgEquiv (X.p.obj a) PEmpty.{1}
  obtain ⟨ω, s, hs, h⟩ := (e.symm.restrictScalars k).exists_smul_mem_span_singleton p (L.module a)
  refine ⟨ω, s, hs, fun {y} m hu ↦ ?_⟩
  rw [eq_top_iff, ← L.span_range_map m, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (h y)
  refine (Submodule.smul_mem_iff_of_isUnit _ hu).1 (Submodule.mem_span_singleton.2
    ⟨(X.p.map m).hom b, ?_⟩)
  rw [← L.map_smul, hb, L.map_smul]
  exact congrArg (fun t ↦ (X.p.map m).hom t • L.map m y) (e.commutes s)

/-- Near a point over the ground field in two open parts, a smooth chart may be replaced by one in
both parts with coordinates, where a given line has a generator and a given function is
invertible. -/
theorem HasInfinitesimalLifting.exists_span_eq_top {a x : X.obj}
    (ha : X.HasInfinitesimalLifting a) (_ : Algebra.Smooth k (X.p.obj a))
    (hx : Function.Bijective (algebraMap k (X.p.obj x))) {U W : ObjectProperty X.obj}
    (hU : X.IsOpenPart U) (hW : X.IsOpenPart W) (hUx : U x) (hWx : W x) (v : a ⟶ x)
    {s : X.p.obj a} (hs : IsUnit ((X.p.map v).hom s)) (L : StackLine X) :
    ∃ (b : X.obj) (m : a ⟶ b), Algebra.Smooth k (X.p.obj b) ∧ X.HasInfinitesimalLifting b ∧ U b ∧
      W b ∧ IsDomain (X.p.obj b) ∧ (∃ n, Nonempty (CoordinateSystem k (X.p.obj b) (Fin n))) ∧
      IsUnit ((X.p.map m).hom s) ∧ (∃ ω : L.module b, Submodule.span (X.p.obj b) {ω} = ⊤) ∧
      Nonempty (b ⟶ x) := by
  have := hx.1.nontrivial
  obtain ⟨b, m, _, hb, hUb, _, hm, ⟨v₁⟩⟩ := ha.exists_isDomain hx hU hUx v hs.ne_zero
  obtain ⟨c, n, _, hc, hWc, _, -, ⟨v₂⟩⟩ := hb.exists_isDomain hx hW hWx v₁ (s := 1) (by simp)
  have := isPrime_ker_map hx v₂
  obtain ⟨ω, r, hr, hω⟩ := exists_lineGenerator L (RingHom.ker (X.p.map v₂).hom)
  obtain ⟨d, l, hd, hd', hi, hz, hr', hv⟩ := hc.exists_coordinateSystem hx v₂ hr
  exact ⟨d, m ≫ n ≫ l, hd, hd', hU.of_hom (n ≫ l) hUb, hW.of_hom l hWc, hi, hz,
    X.p.map_comp m (n ≫ l) ▸ hm.map (X.p.map (n ≫ l)).hom, ⟨L.map l ω, hω l hr'⟩, hv⟩

end Field

end DerivedGeometry.ClassicalPrestack

end

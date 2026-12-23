import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartFrame
import Canon.Lemmas.MainEquivalence.Push.OffZeros
import Canon.Lemmas.MainEquivalence.Push.SectionOrders
import Canon.Lemmas.MainEquivalence.Torsors.OrbitCocycles
import Canon.Lemmas.MainEquivalence.Torsors.PointParameter
import Canon.Lemmas.MainEquivalence.Zeros.UniqueLine
import Canon.Lemmas.SatakeTheory.PointFibre.ConstantDisc

/-!
# Frames of a line with a section on two charts

Let a line on a curve have a section whose only zero is a point of the second of two charts, of
order `n`. Then there are frames of the line on the charts whose transition is the power `-n` of a
coordinate at the point, and on the first frame the section is one.

## Main definitions

* `MainEquivalence.toConstant`: maps to the curve as ones to the constant family.
* `MainEquivalence.unitPoint`: the point of the multiplicative group at an invertible function.

## Main results

* `SatakeTheory.MainEquivalence.IsChartCoordinate.exists_eval`: the value at the point.
* `MainEquivalence.exists_lineFrames`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open BunUnipotent ClassicalLanglands LanglandsStatement SatakeTheory.MainEquivalence
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.PointFibre (ratPoint ideal_comap_ker_of_eq)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

instance isIso_fst_ground : IsIso (fst X ((algSpec (.of k)).obj (op (.of k k)))) := by
  let T := (algSpec (.of k)).obj (op (CommAlgCat.of k k))
  have hT : T.hom = 𝟙 _ := SatakeTheory.PointFibre.testScheme_hom_self
  have h {Y : Over (Spec (CommRingCat.of k))} (f g : Y ⟶ T) : f = g :=
    Over.OverMorphism.ext (by
      rw [← Category.comp_id f.left, ← Category.comp_id g.left]
      exact (congrArg (f.left ≫ ·) hT.symm).trans ((Over.w f).trans ((Over.w g).symm.trans
        (congrArg (g.left ≫ ·) hT))))
  exact ⟨lift (𝟙 X) (Over.homMk X.hom ((congrArg (X.hom ≫ ·) hT).trans (Category.comp_id _))),
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (h _ _), lift_fst _ _⟩

/-- A map from an affine scheme, as one to the constant family over the ground field. -/
abbrev toConstant {A : Type u} [CommRing A] [Algebra k A]
    (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X) :
    (Spec (.of A)).asOver (Spec (.of k)) ⟶ X ⊗ (algSpec (.of k)).obj (op (.of k k)) :=
  lift j (algHomEquivSpec (Algebra.ofId k A))

variable {A : Type u} [CommRing A] [Algebra k A] (j : (Spec (.of A)).asOver (Spec (.of k)) ⟶ X)

instance isOpenImmersion_toConstant [IsOpenImmersion j.left] :
    IsOpenImmersion (toConstant j).left := by
  let p := fst X ((algSpec (.of k)).obj (op (.of k k)))
  have : IsIso p.left := inferInstanceAs (IsIso ((Over.forget _).map p))
  have h : toConstant j ≫ p = j := lift_fst _ _
  have : IsOpenImmersion ((toConstant j).left ≫ p.left) :=
    (congrArg (fun f ↦ IsOpenImmersion f.left) h).mpr inferInstance
  exact IsOpenImmersion.of_comp _ p.left

variable {j} [IsSmoothProjectiveCurve X.hom] {y : testScheme (CommAlgCat.of k k) ⟶ X}

/-- On a chart the zeros of a section at a point are a power of an equation of the point. -/
theorem comap_graphsIdeal_toConstant [IsOpenImmersion j.left] {ε : A →ₐ[k] k}
    (hε : algHomEquivSpec ε ≫ j = y) {f : A} (hf : RingHom.ker ε.toRingHom = Ideal.span {f})
    (n : ℕ) : (graphsIdeal fun _ : Fin n => y).comap (toConstant j).left =
      (lineZero k).comap (lineMonoidEquiv.symm (f ^ n)).left := by
  let g : Spec (.of k) ⟶ pullback X.hom (testScheme (.of k k)).hom :=
    pullback.lift y.left (𝟙 _) ((Over.w y).trans (Category.id_comp _).symm)
  have : IsClosedImmersion g := isClosedImmersion_graph y
  let t : Spec (.of A) ⟶ pullback X.hom (testScheme (.of k k)).hom := (toConstant j).left
  have : IsOpenImmersion t := isOpenImmersion_toConstant j
  have h₀ : algHomEquivSpec ε ≫ algHomEquivSpec (Algebra.ofId k A) = 𝟙 _ :=
    (algHomEquivSpec_comp _ _).symm.trans ((congrArg algHomEquivSpec
      (Subsingleton.elim (ε.comp (Algebra.ofId k A)) (AlgHom.id k k))).trans algHomEquivSpec_id)
  have hg : g = Spec.map (CommRingCat.ofHom ε.toRingHom) ≫ t :=
    (congrArg CommaMorphism.left ((comp_lift _ _ _).trans (congrArg₂ lift hε h₀))).symm
  have h₁ : (graphsIdeal fun _ : Fin n => y).comap t = g.ker.comap t ^ n :=
    (congrArg (·.comap t) (Fin.prod_const n g.ker)).trans (Scheme.IdealSheafData.comap_pow _ _ _)
  have h₂ : Scheme.IdealSheafData.equivOfIsAffine (g.ker.comap t) =
      Ideal.span {(Scheme.ΓSpecIso (.of A)).inv f} :=
    (ideal_comap_ker_of_eq t (CommRingCat.ofHom ε.toRingHom) g hg).trans
      ((congrArg (Ideal.map _) hf).trans ((Ideal.map_span _ _).trans (by rw [Set.image_singleton])))
  refine h₁.trans (Scheme.IdealSheafData.ext_of_isAffine (X := Spec (.of A)) ?_)
  refine (map_pow Scheme.IdealSheafData.equivOfIsAffine (g.ker.comap t) n).trans
    ((congrArg (· ^ n) h₂).trans (Eq.trans ?_ (ideal_comap_lineZero_top
      (lineMonoidEquiv.symm (f ^ n))).symm))
  rw [MulEquiv.apply_symm_apply, Ideal.span_singleton_pow, map_pow]

/-- On a chart without the point a section has no zeros. -/
theorem comap_graphsIdeal_toConstant_of_ne
    (h : ∀ p : PrimeSpectrum A, j.left p ≠ ratPointImage (ratPoint y)) (n : ℕ) :
    (graphsIdeal fun _ : Fin n => y).comap (toConstant j).left =
      (lineZero k).comap (lineMonoidEquiv.symm (1 : A)).left := by
  have h₁ : (graphsIdeal fun _ : Fin n => y).comap (toConstant j).left = ⊤ := by
    rw [← Scheme.IdealSheafData.support_eq_bot_iff, Scheme.IdealSheafData.support_comap, eq_bot_iff]
    intro p hp
    have hp' : (toConstant j).left p ∈ ((graphsIdeal fun _ : Fin n => y).support :
      Set ↑(pullback X.hom (testScheme (.of k k)).hom)) := hp
    rw [support_graphsIdeal] at hp'
    obtain ⟨i, q, hq⟩ := Set.mem_iUnion.1 hp'
    have h₂ : (fst X (testScheme (.of k k))).left ((toConstant j).left p) = y.left q := by
      rw [← hq]
      exact congrArg (fun f : Spec (.of k) ⟶ X.left ↦ f q) (pullback.lift_fst _ _ _)
    refine h p ?_
    have h₃ : toConstant j ≫ fst X (testScheme (.of k k)) = j := lift_fst _ _
    refine (congrArg (fun f ↦ f.left p) h₃).symm.trans (h₂.trans ?_)
    exact congrArg (fun q : PrimeSpectrum k ↦ y.left q) (Subsingleton.elim _ _)
  refine h₁.trans (Scheme.IdealSheafData.ext_of_isAffine (X := Spec (.of A)) ?_)
  refine Eq.trans ?_ (ideal_comap_lineZero_top (lineMonoidEquiv.symm (1 : A))).symm
  rw [MulEquiv.apply_symm_apply, map_one, Ideal.span_singleton_one]
  rfl

variable [IsAlgClosed k]

/-- **The value at a point of the second chart** has the coordinate there as its equation. -/
theorem _root_.SatakeTheory.MainEquivalence.IsChartCoordinate.exists_eval
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))} (ht : IsUniformizerAt (ratPoint y) t)
    {C : TwoChartCover X.hom} {τ : C.toTwoChartCurve.Aˣ} (hτ : IsChartCoordinate C t τ) :
    ∃ (ε : C.toTwoChartCurve.A₁ →ₐ[k] k) (a : C.toTwoChartCurve.A₁),
      algHomEquivSpec ε ≫ C.ι₁ = y ∧ RingHom.ker ε.toRingHom = Ideal.span {a} ∧
        C.toTwoChartCurve.i₁ a = τ := by
  have := CurveBridge.isIntegral X.hom
  have := C.nonempty_inf
  obtain ⟨q, hq⟩ := hτ.exists_pointParameter ht
  have : IsOpenImmersion C.ι₁.left := C.isAffineOpen₁.isOpenImmersion_fromSpec
  have hx : ratPointImage (ratPoint y) ∈ C.U₁ :=
    (TopologicalSpace.Opens.mem_sup.1 (C.sup_eq_top.ge
      (TopologicalSpace.Opens.mem_top _))).resolve_left hτ.notMem
  obtain ⟨ε, hε⟩ := exists_algHom_comp_eq (T := k) C.ι₁ y (by
    rintro _ ⟨z, rfl⟩
    refine C.isAffineOpen₁.range_fromSpec.ge ?_
    exact (congrArg (fun q : PrimeSpectrum k ↦ y.left q ∈ C.U₁) (Subsingleton.elim _ _)).mpr hx)
  have h₀ : ε q.parameter = 0 := by
    have h : ε q.parameter ∈ IsLocalRing.maximalIdeal k :=
      (q.eq_point_iff ((algHomEquivSpec ε).left (IsLocalRing.closedPoint k))).1
        (congrArg (fun f ↦ f.left (IsLocalRing.closedPoint k)) hε)
    rwa [IsLocalRing.maximalIdeal_eq_bot] at h
  refine ⟨ε, q.parameter, hε, le_antisymm (fun b hb ↦ ?_)
    ((Ideal.span_singleton_le_iff_mem _).2 h₀), hq⟩
  obtain ⟨c, b', h⟩ := hτ.exists_eq_add_mul ht b
  have h' : b = algebraMap k _ c + q.parameter * b' := by
    refine map_injective_of_isIntegral X.left (homOfLE (inf_le_right : C.U₀ ⊓ C.U₁ ≤ C.U₁)) ?_
    refine h.trans (Eq.symm ?_)
    exact (map_add C.toTwoChartCurve.i₁ _ _).trans (congrArg₂ (· + ·) (AlgHom.commutes _ c)
      ((map_mul _ _ _).trans (congrArg (· * _) hq)))
  have hc : c = 0 := by
    have hb' : ε b = 0 := hb
    rwa [h', map_add, map_mul, h₀, zero_mul, add_zero, AlgHom.commutes] at hb'
  rw [h', hc, map_zero, zero_add]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

variable (k) in
/-- The point of the multiplicative group at an invertible function. -/
def unitPoint (u : Aˣ) : (Spec (.of A)).asOver (Spec (.of k)) ⟶ lineUnits k :=
  algHomEquivSpec (AddMonoidAlgebra.lift k A ℤ ((Units.coeHom A).comp (zpowersHom Aˣ u)))

omit [IsAlgClosed k] in
theorem unitPoint_comp_lineUnitsInclusion (u : Aˣ) :
    unitPoint k u ≫ lineUnitsInclusion k = lineMonoidEquiv.symm (u : A) := by
  have h : unitPoint k u ≫ lineUnitsInclusion k = algHomEquivSpec ((AddMonoidAlgebra.lift k A ℤ
      ((Units.coeHom A).comp (zpowersHom Aˣ u))).comp
        (AddMonoidAlgebra.mapDomainAlgHom k k (Nat.castAddMonoidHom ℤ))) :=
    (algHomEquivSpec_comp _ _).symm
  refine lineMonoidEquiv.injective ?_
  rw [h, MulEquiv.apply_symm_apply, lineMonoidEquiv_algHomEquivSpec, AlgHom.comp_apply,
    AddMonoidAlgebra.mapDomainAlgHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.lift_single]
  simp

variable {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {s : SectionOfLine L} {n : ℕ}

/-- A frame of a line on a chart for each equation of the zeros of its section. -/
theorem exists_lineFrame [IsOpenImmersion j.left] (hs : s.HasZeros fun _ : Fin n => y) {f : A}
    (hf : (graphsIdeal fun _ : Fin n => y).comap (toConstant j).left =
      (lineZero k).comap (lineMonoidEquiv.symm f).left) :
    ∃ l : (Spec (.of A)).asOver (Spec (.of k)) ⟶ L.tot, l ≫ L.proj = toConstant j ∧
      l ≫ s.toFun = lineMonoidEquiv.symm f :=
  SectionOfLine.exists_comp_toFun_eq (hasRegularEquations_graphsIdeal_family fun _ : Fin n => y)
    hf hs

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Frames are known from the value of the section, if this is invertible. -/
theorem eq_lift_unitPoint {l l' : (Spec (.of A)).asOver (Spec (.of k)) ⟶ L.tot}
    (h : l ≫ L.proj = l' ≫ L.proj) (hl : l ≫ s.toFun = 1) {u : Aˣ}
    (hl' : l' ≫ s.toFun = lineMonoidEquiv.symm ((u⁻¹ : Aˣ) : A)) :
    l' = lift l (unitPoint k u) ≫ L.act := by
  obtain ⟨v, hv, -⟩ := L.existsUnique_translation l l' h
  have h₁ := s.lift_act_mul l v
  rw [← Category.assoc, hv, hl', hl] at h₁
  rw [← hv, eq_of_comp_lineUnitsInclusion (u := v) (v := unitPoint k u) ?_]
  refine (one_mul _).symm.trans (Eq.trans ?_ (unitPoint_comp_lineUnitsInclusion u).symm)
  rw [← map_one lineMonoidEquiv.symm, ← u.mul_inv, map_mul, mul_assoc, h₁, mul_one]

/-- **Frames of a line with a section**, on two charts of which only the second contains the zeros
of the section: it is a power of the coordinate. -/
theorem exists_lineFrames {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))}
    (ht : IsUniformizerAt (ratPoint y) t) {C : TwoChartCover X.hom} {τ : C.toTwoChartCurve.Aˣ}
    (hτ : IsChartCoordinate C t τ) (hs : s.HasZeros fun _ : Fin n => y) :
    ∃ (l₀ : (Spec (.of C.toTwoChartCurve.A₀)).asOver (Spec (.of k)) ⟶ L.tot)
      (l₁ : (Spec (.of C.toTwoChartCurve.A₁)).asOver (Spec (.of k)) ⟶ L.tot),
      l₀ ≫ L.proj = toConstant C.ι₀ ∧ l₁ ≫ L.proj = toConstant C.ι₁ ∧ l₀ ≫ s.toFun = 1 ∧
      algHomEquivSpec C.toTwoChartCurve.i₁ ≫ l₁ =
        lift (algHomEquivSpec C.toTwoChartCurve.i₀ ≫ l₀) (unitPoint k (τ⁻¹ ^ n)) ≫ L.act := by
  have : IsOpenImmersion C.ι₀.left := C.isAffineOpen₀.isOpenImmersion_fromSpec
  have : IsOpenImmersion C.ι₁.left := C.isAffineOpen₁.isOpenImmersion_fromSpec
  obtain ⟨ε, a, hε, ha, hat⟩ := hτ.exists_eval ht
  obtain ⟨l₀, h₀, h₀'⟩ := exists_lineFrame hs (comap_graphsIdeal_toConstant_of_ne (j := C.ι₀)
    (fun p hp ↦ hτ.notMem (hp ▸ C.isAffineOpen₀.range_fromSpec.le ⟨p, rfl⟩)) n)
  obtain ⟨l₁, h₁, h₁'⟩ := exists_lineFrame hs (comap_graphsIdeal_toConstant hε ha n)
  have hp : algHomEquivSpec C.toTwoChartCurve.i₀ ≫ toConstant C.ι₀ =
      algHomEquivSpec C.toTwoChartCurve.i₁ ≫ toConstant C.ι₁ :=
    (comp_lift _ _ _).trans ((congrArg₂ lift C.isPullback_ι.w ((algHomEquivSpec_comp _ _).symm.trans
      ((congrArg algHomEquivSpec (Subsingleton.elim _ _)).trans (algHomEquivSpec_comp _ _)))).trans
        (comp_lift _ _ _).symm)
  refine ⟨l₀, l₁, h₀, h₁, h₀'.trans (map_one _), eq_lift_unitPoint (s := s) ?_ ?_ ?_⟩
  · rw [Category.assoc, h₀, Category.assoc, h₁, hp]
  · rw [Category.assoc, h₀', map_one, MonObj.comp_one]
  · rw [Category.assoc, h₁']
    refine lineMonoidEquiv.injective ((lineMonoidEquiv_comp _ _).trans ?_)
    rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, map_pow, hat]
    simp

end MainEquivalence

end

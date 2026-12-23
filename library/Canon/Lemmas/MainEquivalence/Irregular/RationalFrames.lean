import Canon.Lemmas.ClassicalLanglands.Picard.Descent.UniqueExtension
import Canon.Lemmas.MainEquivalence.Higgs.FieldExpansions
import Canon.Lemmas.MainEquivalence.Irregular.GeneralPoints
import Canon.Lemmas.MainEquivalence.Regular.RegularForm
import Canon.Lemmas.MainEquivalence.Uniformisation.ConstantFrame
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ReductiveTorsors.CurveTorsors
import Canon.MainEquivalence.DiscFrame

/-!
# Rational sections of a bundle as frames on discs

A bundle under a reductive group on a curve has a section over an open set.  At a point of this set
the section is a frame on the disc, and tangent vectors of the group over the field of rational
functions that have no pole there are power series.

## Main results

* `HopfAlgebra.AffineTorsor.exists_algHom_of_section`: sections over an open set as points.
* `HopfAlgebra.CellDatum.exists_integral_eq`: tangent vectors without pole.
* `SatakeTheory.MainEquivalence.exists_discFrame_hom_eq`: frames on discs as power series points.
* `SatakeTheory.MainEquivalence.exists_rationalFrame`: a matrix of rational functions that is not zero
  is not zero at some point where the section is a frame.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField
  HopfAlgebra IsUniformizerAt KaehlerDifferential LanglandsStatement LaurentSeries Opposite
  TensorProduct
open ClassicalLanglands.FunctionField (expansion ofOverlap)
open ClassicalLanglands.Picard (TwoChartCover TwoChartCurve)
open SatakeTheory.CoarseFunctor.Presentation (Restriction)
open scoped LaurentSeries PowerSeries

/-- **Sections of a torsor over an open set** give points with values in all algebras where the
function that defines this set is invertible. -/
theorem HopfAlgebra.AffineTorsor.exists_algHom_of_section {k H A F : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] [CommRing A] [Algebra k A] [CommRing F] [Algebra k F]
    (P : AffineTorsor k H A) {b : A} (s : P →ₐ[A] Localization.Away b) {ψ : A →ₐ[k] F}
    (hb : IsUnit (ψ b)) : ∃ p : P.baseChange ψ →ₐ[k] F, (∀ a, p (algebraMap F _ a) = a) ∧
      ∀ {R R' : Type u} [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] {e : A →ₐ[k] R}
        {i : R →ₐ[k] R'} {j : F →ₐ[k] R'}, IsUnit (e b) → (∀ a, i (e a) = j (ψ a)) →
          ∃ σ : P →ₐ[k] R, (∀ a, σ (algebraMap A P a) = e a) ∧
            i.comp σ = (j.comp p).comp (P.baseChangeHom ψ).toAlgHom := by
  obtain ⟨l, hl⟩ := AlgebraicGeometry.exists_algHom_away (K := Localization.Away b) ψ hb
  obtain ⟨p, ⟨hp, hp'⟩, -⟩ := (P.baseChangeHom ψ).existsUnique_algHom
    (l.comp (s.restrictScalars k)) (AlgHom.id k F) fun a ↦
      (congrArg l (s.commutes a)).trans (DFunLike.congr_fun hl a)
  refine ⟨p, DFunLike.congr_fun hp', fun {R R'} _ _ _ _ {e i j} he h ↦ ?_⟩
  obtain ⟨m, hm⟩ := AlgebraicGeometry.exists_algHom_away (K := Localization.Away b) e he
  refine ⟨m.comp (s.restrictScalars k), fun a ↦
    (congrArg m (s.commutes a)).trans (DFunLike.congr_fun hm a), ?_⟩
  rw [AlgHom.comp_assoc, hp, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc]
  congr 1
  refine AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext (.powers b) ?_)
  exact RingHom.ext fun a ↦ (congrArg i (DFunLike.congr_fun hm a)).trans
    ((h a).trans (congrArg j (DFunLike.congr_fun hl a)).symm)

/-- **Tangent vectors over a field of fractions** have power series at the points where a common
denominator does not vanish. -/
theorem HopfAlgebra.CellDatum.exists_integral_eq {k H : Type u} [Field k] [CommRing H]
    [HopfAlgebra k H] {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    [Finite ι] [Module.Finite ℤ X] {A F : Type u} [CommRing A] [IsDomain A] [Algebra k A]
    [Field F] [Algebra k F] {ψ : A →ₐ[k] F} (hψ : ∀ z, ∃ a b, b ≠ 0 ∧ ψ b * z = ψ a)
    (w : tangentSpace k H F) :
    ∃ d : A, d ≠ 0 ∧ ∀ {L : Type u} [Field L] [Algebra k L] {e : A →ₐ[k] L⟦X⟧} {j : F →ₐ[k] L⸨X⸩},
      (∀ a, (e a : L⸨X⸩) = j (ψ a)) → (e d).constantCoeff ≠ 0 →
        ∃ v : tangentSpace k H L⟦X⟧, integral v = tangentBaseChange j w := by
  have hw := (D.span_tangentBaseChange F).ge (Submodule.mem_top (x := w))
  induction hw using Submodule.span_induction with
  | zero =>
    have h0 {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (φ : R →ₐ[k] S) :
        tangentBaseChange φ (0 : tangentSpace k H R) = 0 := by
      simpa using tangentBaseChange_smul φ 0 (0 : tangentSpace k H R)
    exact ⟨1, one_ne_zero, fun _ _ ↦ ⟨0, (h0 _).trans (h0 _).symm⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨d, hd, h⟩ := hx
    obtain ⟨d', hd', h'⟩ := hy
    refine ⟨d * d', mul_ne_zero hd hd', fun {L} _ _ {e j} he h0 ↦ ?_⟩
    rw [map_mul, map_mul] at h0
    obtain ⟨v, hv⟩ := h he (left_ne_zero_of_mul h0)
    obtain ⟨v', hv'⟩ := h' he (right_ne_zero_of_mul h0)
    exact ⟨v + v', by rw [integral, tangentBaseChange_add, tangentBaseChange_add, ← hv, ← hv']⟩
  | smul r x _ hx =>
    obtain ⟨d, hd, h⟩ := hx
    obtain ⟨a, b, hb, hr⟩ := hψ r
    refine ⟨d * b, mul_ne_zero hd hb, fun {L} _ _ {e j} he h0 ↦ ?_⟩
    rw [map_mul, map_mul] at h0
    obtain ⟨v, hv⟩ := h he (left_ne_zero_of_mul h0)
    refine ⟨(e a * (e b)⁻¹) • v, (tangentBaseChange_smul _ _ _).trans ?_⟩
    rw [tangentBaseChange_smul, ← hv]
    refine congrArg (· • _) ((PowerSeries.coe_mul _ _).trans ?_)
    rw [he, ← hr, map_mul, ← he, mul_right_comm, ← PowerSeries.coe_mul,
      PowerSeries.mul_inv_cancel _ (right_ne_zero_of_mul h0), PowerSeries.coe_one, one_mul]
  | mem x hx =>
    obtain ⟨ξ, rfl⟩ := hx
    refine ⟨1, one_ne_zero, fun _ _ ↦ ⟨tangentBaseChange (Algebra.ofId k _) ξ, ?_⟩⟩
    rw [integral, tangentBaseChange_comp, tangentBaseChange_comp]
    exact congrArg (tangentBaseChange · ξ) (Subsingleton.elim _ _)

namespace SatakeTheory.MainEquivalence

/-- A function over a field extension does not vanish where one of its coordinates does not. -/
theorem exists_constantCoeff_expansionWith_ne_zero {k A L : Type u} [Field k] [CommRing A]
    [Algebra k A] [Field L] [Algebra k L] {c : L ⊗[k] A} (hc : c ≠ 0) :
    ∃ a : A, a ≠ 0 ∧ ∀ f : A →ₐ[k] k⟦X⟧, (f a).constantCoeff ≠ 0 →
      (expansionWith f L c).constantCoeff ≠ 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k L
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1
    ((TensorProduct.equivFinsuppOfBasisLeft b).map_ne_zero_iff.2 hc)
  refine ⟨_, hi, fun f hf h0 ↦ hf ?_⟩
  have h (z : L ⊗[k] A) : b.repr (expansionWith f L z).constantCoeff i =
      (f (TensorProduct.equivFinsuppOfBasisLeft b z i)).constantCoeff := by
    induction z with
    | zero => simp
    | add z w hz hw => simp only [map_add, Finsupp.add_apply, hz, hw]
    | tmul r a =>
      have h := coeff_expansionWith f r a 0
      rw [PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_zero_eq_constantCoeff] at h
      rw [h]
      simp [mul_comm]
  rw [← h, h0, map_zero, Finsupp.zero_apply]

/-- Expansions over the smaller field of constants. -/
theorem exists_algHom_eq_expansion {k L F : Type u} [Field k] [Field L] [Algebra k L] [Field F]
    [Algebra L F] [Algebra k F] [IsScalarTower k L F] (ε : F →ₐ[L] L⸨X⸩) :
    ∃ ε' : F →ₐ[k] L⸨X⸩, ∀ a, ε' a = ε a := by
  refine ⟨{ (ε : F →+* L⸨X⸩) with commutes' := fun c ↦ ?_ }, fun _ ↦ rfl⟩
  refine (congrArg ε (IsScalarTower.algebraMap_apply k L F c)).trans ((ε.commutes _).trans
    ((HahnSeries.algebraMap_apply' _ _).trans ?_))
  rw [← IsScalarTower.algebraMap_apply k L L⟦X⟧]
  exact (ofPowerSeriesAlgHom k L).commutes c

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}

/-- **Frames on discs in the overlap of the charts** are power series points of the torsor. -/
theorem exists_discFrame_hom_eq [Algebra.FinitePresentation k H] {L : Type u} [CommRing L]
    [Algebra k L] {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
    {B : Restriction C ⟨.of k L, T⟩} {y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {s : X.left.presheaf.stalk (ratPointImage y)} (hs : IsUniformizerAt y s)
    {f : C.toTwoChartCurve.A →ₐ[k] k⟦X⟧} (hf : ∀ a, expansion hs (ofOverlap C (1 ⊗ₜ a)) = f a)
    {σ : B.family.P →ₐ[k] L⟦X⟧} (hσ : ∀ a, σ (algebraMap _ B.family.P a) = expansionWith f L a) :
    ∃ r : DiscFrame hs ⟨.of k L, T⟩,
      r.hom = B.family.P.pointEquiv σ ≫ B.family.ι₀.specMap ≫ B.map₀ := by
  have hy : ratPointImage y ∈ C.U₀ := by
    refine (coord_mem_ring_iff C y).1.1 ((mem_place_ring_iff hs _).2 fun n hn ↦ ?_)
    have h : (C.toTwoChartCurve.coord k : k ⊗[k] C.toTwoChartCurve.A) =
      1 ⊗ₜ C.toTwoChartCurve.i₀ C.toTwoChartCurve.t := (C.toTwoChartCurve.res₀_tmul_t k).symm
    rw [h, hf, PowerSeries.coeff_coe, if_pos hn]
  obtain ⟨ε₀, hε₀, hε⟩ := exists_chartExpansion₀ hs hy
  have hf₀ (a) : f (C.toTwoChartCurve.i₀ a) = ε₀ a :=
    HahnSeries.ofPowerSeries_injective (Γ := ℤ) ((hf _).symm.trans (hε a))
  refine ⟨⟨_, ?_⟩, rfl⟩
  have h₀ : (σ.comp B.family.ι₀.toAlgHom).comp (IsScalarTower.toAlgHom k _ B.family.P₀) =
      expansionWith ε₀ L := by
    refine AlgHom.ext fun a ↦ (congrArg σ (B.family.ι₀.map_algebraMap a)).trans ((hσ _).trans ?_)
    refine DFunLike.congr_fun (f := (expansionWith f L).comp
      ((C.toTwoChartCurve.res₀ L).restrictScalars k)) (Algebra.TensorProduct.ext' fun r a ↦ ?_) a
    refine PowerSeries.ext fun n ↦ (coeff_expansionWith f r (C.toTwoChartCurve.i₀ a) n).trans ?_
    rw [hf₀, coeff_expansionWith]
  have h₁ : B.family.P.pointEquiv σ ≫ B.family.ι₀.specMap ≫ B.map₀ =
      B.family.P₀.pointEquiv (σ.comp B.family.ι₀.toAlgHom) ≫ B.map₀ :=
    (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ B.map₀) (AffineTorsor.pointEquiv_specMap B.family.ι₀ σ))
  refine (congrArg (· ≫ T.proj) h₁).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) B.isRealisation.isBaseChange₀.isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans (.trans (congrArg (· ≫ C.chart₀ L)
        ((AffineTorsor.pointEquiv_proj _).trans (congrArg _ h₀))) ?_))))
  exact IsUniformizerAt.algHomEquivSpec_expansionWith_comp hs hε₀ L

variable {L F : Type u} [Field L] [Algebra k L] [Field F] [Algebra L F]
  {ψ : L ⊗[k] C.toTwoChartCurve.A →ₐ[L] F}

/-- **Expansions at general points**: some rational function is a coordinate there, up to its
value. -/
theorem exists_fieldExpansion_sub [CharZero k] (hψ : TwoChartCurve.IsFunctionField ψ) :
    ∃ a₀ b₀ : C.toTwoChartCurve.A, b₀ ≠ 0 ∧ ∀ χ : C.toTwoChartCurve.A →ₐ[k] k, χ b₀ ≠ 0 →
      ∃ (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
        (s : X.left.presheaf.stalk (ratPointImage y)) (hs : IsUniformizerAt y s)
        (f : C.toTwoChartCurve.A →ₐ[k] k⟦X⟧) (ε : F →ₐ[L] L⸨X⸩),
          (∀ a, expansion hs (ofOverlap C (1 ⊗ₜ a)) = f a) ∧ (∀ a, (f a).constantCoeff = χ a) ∧
          (∀ a, ε (ψ (1 ⊗ₜ a)) =
            mapCoeffAlgHom (Algebra.ofId k L) (expansion hs (ofOverlap C (1 ⊗ₜ a)))) ∧
          (∀ a, ε (ψ a) = (expansionWith f L a : L⟦X⟧)) ∧
          ε (ψ (1 ⊗ₜ a₀) - algebraMap L F (algebraMap k L (χ a₀))) = HahnSeries.single 1 1 := by
  obtain ⟨a₀, b₀, hb₀, hχ⟩ := exists_uniformizer_sub C
  refine ⟨a₀, b₀, hb₀, fun χ h ↦ ?_⟩
  obtain ⟨y, s, hs, f, hf, hf₀, hf₁⟩ := hχ χ h
  obtain ⟨ε, hε⟩ := exists_fieldExpansion hs hψ
  have hε' (a) : ε (ψ a) = (expansionWith f L a : L⟦X⟧) :=
    fieldExpansion_map hε (i := AlgHom.id k _) hf (f := RingHom.id _) (fun _ _ ↦ rfl) a
  refine ⟨y, s, hs, f, ε, hf, hf₀, hε, hε', ?_⟩
  have h : expansionWith f L (1 ⊗ₜ a₀) =
      PowerSeries.C (algebraMap k L (χ a₀)) + PowerSeries.X := by
    refine PowerSeries.ext fun n ↦ (coeff_expansionWith f 1 a₀ n).trans ?_
    rw [hf₁, map_add, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C, PowerSeries.coeff_X,
      PowerSeries.coeff_X, Algebra.smul_def, mul_one, map_add, apply_ite (algebraMap k L),
      apply_ite (algebraMap k L), map_zero, map_one]
  rw [map_sub, hε' (1 ⊗ₜ a₀), AlgHom.commutes, HahnSeries.algebraMap_apply', h,
    PowerSeries.coe_add, PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    add_sub_cancel_left, PowerSeries.coe_X]

variable [IsAlgClosed L] [IsCurveField L F]

/-- The differential of a rational function that is a uniformiser at a point is not zero. -/
theorem D_ne_zero_of_expansion {ε : F →ₐ[L] L⸨X⸩} {z : F} {c : L}
    (h : ε (z - algebraMap L F c) = HahnSeries.single 1 1) : KaehlerDifferential.D L F z ≠ 0 := by
  have he (c : L) : (ε : F →+* L⸨X⸩) (algebraMap L F c) = HahnSeries.C c :=
    (ε.commutes c).trans ((HahnSeries.algebraMap_apply' _ _).trans (HahnSeries.ofPowerSeries_C c))
  obtain ⟨P, hP, -⟩ := exists_place_of_expansion (e := (ε : F →+* L⸨X⸩)) he h
  have := D_ne_zero_of_ord_eq_one P hP
  rwa [map_sub, Derivation.map_algebraMap, sub_zero] at this

variable [Algebra k F] [IsScalarTower k L F] [CharZero k] [Algebra.Smooth k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k L)))}
  (B : Restriction C ⟨.of k L, T⟩) {ι Λ Y : Type u} [Fintype ι] [AddCommGroup Λ] [AddCommGroup Y]
  [Module.Finite ℤ Λ] {D : CellDatum k H ι Λ Y} {n : ℕ} {V : WeightRep D.torus n}

/-- **A rational section is a frame at general points.**  A power of the matrix of a tangent vector
over the rational functions that is not zero has a value that is not zero at one of them. -/
theorem exists_rationalFrame (hG : IsReductive k H) (hψ : TwoChartCurve.IsFunctionField ψ) :
    ∃ (p : B.family.generic ψ →ₐ[k] F) (z : F), (∀ a, p (algebraMap F _ a) = a) ∧
      KaehlerDifferential.D L F z ≠ 0 ∧
      ∀ {w : tangentSpace k H F} {m : ℕ}, V.tangentMat w ^ m ≠ 0 →
        ∃ (y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
          (s : X.left.presheaf.stalk (ratPointImage y)) (hs : IsUniformizerAt y s)
          (r : DiscFrame hs ⟨.of k L, T⟩) (ε : F →ₐ[L] L⸨X⸩) (ε' : F →ₐ[k] L⸨X⸩) (c : L)
          (v : tangentSpace k H L⟦X⟧),
          (∀ a, ε (ψ (1 ⊗ₜ a)) = mapCoeffAlgHom (Algebra.ofId k L)
            (expansion hs (ofOverlap C (1 ⊗ₜ a)))) ∧ (∀ a, ε' a = ε a) ∧
          B.family.P.pointEquiv ((ε'.comp p).comp (B.family.genericHom ψ).toAlgHom) ≫
            B.family.ι₀.specMap ≫ B.map₀ = puncturedDiscInclusion k L ≫ r.hom ∧
          ε (z - algebraMap L F c) = HahnSeries.single 1 1 ∧ integral v = tangentBaseChange ε' w ∧
            V.tangentMat (tangentBaseChange (constantAlgHom k L) v) ^ m ≠ 0 := by
  have := C.isDedekindDomain₀ L
  have := C.isDedekindDomain₁ L
  have := C.toTwoChartCurve.isDedekindDomain_tensor L
  have : Algebra.FiniteType k C.toTwoChartCurve.A := C.toTwoChartCurve.finiteType
  obtain ⟨a₀, b₀, hb₀, key⟩ := exists_fieldExpansion_sub hψ
  obtain ⟨b, hb, ⟨s⟩⟩ := CoarseFunctor.exists_section_away (A := L ⊗[k] C.toTwoChartCurve.A) L hG
    B.family.P
  obtain ⟨p, hp, hp'⟩ := B.family.P.exists_algHom_of_section s (ψ := ψ.restrictScalars k)
    ((map_ne_zero_iff ψ hψ.injective).2 hb).isUnit
  obtain ⟨χ₀, hχ₀⟩ := Picard.exists_algHom_ne_zero (k := k) hb₀
  obtain ⟨_, _, _, _, ε₀, -, -, -, -, hε₀⟩ := key χ₀ hχ₀
  refine ⟨p, ψ (1 ⊗ₜ a₀), hp, D_ne_zero_of_expansion hε₀, fun {w m} hm ↦ ?_⟩
  obtain ⟨i, j, hij⟩ : ∃ i j, (V.tangentMat w ^ m) i j ≠ 0 := by
    by_contra! h
    exact hm (Matrix.ext h)
  obtain ⟨q, q', hq⟩ := hψ.exists_eq_div ((V.tangentMat w ^ m) i j)
  have hq₀ : ψ q ≠ 0 ∧ ψ q' ≠ 0 := div_ne_zero_iff.1 (hq ▸ hij)
  have hq₁ : q ≠ 0 := fun h ↦ hq₀.1 (by rw [h, map_zero])
  obtain ⟨d, hd, hd'⟩ := D.exists_integral_eq (ψ := ψ.restrictScalars k) (fun z ↦ by
    obtain ⟨a, b, rfl⟩ := hψ.exists_eq_div z
    by_cases h : ψ b = 0
    · exact ⟨0, 1, one_ne_zero, by rw [h, div_zero, mul_zero, map_zero]⟩
    · exact ⟨a, b, fun h' ↦ h (by rw [h', map_zero]), mul_div_cancel₀ _ h⟩) w
  obtain ⟨a, ha, ha'⟩ := exists_constantCoeff_expansionWith_ne_zero
    (mul_ne_zero (mul_ne_zero hb hd) hq₁)
  obtain ⟨χ, hχ'⟩ := Picard.exists_algHom_ne_zero (k := k) (mul_ne_zero ha hb₀)
  rw [map_mul] at hχ'
  obtain ⟨y, s, hs, f, ε, hf, hf₀, hε, hε₁, hz⟩ := key χ (right_ne_zero_of_mul hχ')
  obtain ⟨ε', hε'⟩ := exists_algHom_eq_expansion (k := k) ε
  have h := ha' f (by rw [hf₀]; exact left_ne_zero_of_mul hχ')
  rw [map_mul, map_mul, map_mul, map_mul] at h
  have hj (a) : (expansionWith f L a : L⸨X⸩) = ε' (ψ a) := ((hε' _).trans (hε₁ a)).symm
  obtain ⟨σ, hσ, hσ'⟩ := hp' (e := expansionWith f L) (i := ofPowerSeriesAlgHom k L) (j := ε')
    (PowerSeries.isUnit_iff_constantCoeff.2 (left_ne_zero_of_mul (left_ne_zero_of_mul h)).isUnit) hj
  obtain ⟨r, hr⟩ := exists_discFrame_hom_eq hs hf hσ
  obtain ⟨v, hv⟩ := hd' (e := expansionWith f L) hj (right_ne_zero_of_mul (left_ne_zero_of_mul h))
  refine ⟨y, s, hs, r, ε, ε', _, v, hε, hε', ?_, hz, hv, fun h0 ↦ ?_⟩
  · exact (congrArg (B.family.P.pointEquiv · ≫ _) hσ'.symm).trans
      ((congrArg (· ≫ _) (AffineTorsor.pointEquiv_comp _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) hr.symm)))
  · refine right_ne_zero_of_mul h ?_
    have h₁ : (V.tangentMat v ^ m) i j * expansionWith f L q' = expansionWith f L q := by
      refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ((PowerSeries.coe_mul _ _).trans ?_)
      have h₂ := congrFun₂ ((V.tangentMat_tangentBaseChange_pow _ v m).symm.trans
        ((congrArg (V.tangentMat · ^ m) hv).trans (V.tangentMat_tangentBaseChange_pow ε' w m))) i j
      rw [hj, hj]
      refine (congrArg (· * _) h₂).trans ?_
      rw [Matrix.map_apply, hq, ← map_mul, div_mul_cancel₀ _ hq₀.2]
    rw [V.tangentMat_tangentBaseChange_pow] at h0
    rw [← h₁, map_mul]
    exact mul_eq_zero_of_left (congrFun₂ h0 i j) _

end SatakeTheory.MainEquivalence

import Canon.Lemmas.ClassicalLanglands.CurveBridge.LineClass
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacterExistence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Residue
import Canon.Lemmas.SatakeTheory.PairAtlas.PointedCover
import Canon.Lemmas.SatakeTheory.PointFibre.ToGrassmannian

/-!
# Traces of differentials are residues

Functions on a curve have expansions at a point in the powers of a coordinate that vanishes there.
By the residue theorem a trace of differentials on two charts at the point is a multiple of the
residue, for differentials whose poles in the second chart all lie at the point.

## Main results

* `SatakeTheory.IsCoordinate.isUniformizerAt`: coordinates are uniformisers at their zeros.
* `LanglandsStatement.IsCechTrace.residue_eq_zero`: the residue theorem for traces.
* `LanglandsStatement.IsCechTrace.exists_residue`: the trace in terms of the expansion.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet ClassicalLanglands CurveField
open ClassicalLanglands.CurveBridge LanglandsStatement KaehlerDifferential
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.PointFibre (ratPoint)

/-- A function that vanishes at a place is a uniformiser if its differential generates the regular
forms. -/
theorem CurveField.ord_eq_one_of_forall_mem_ring {k K : Type*} [Field k] [Field K] [Algebra k K]
    [IsAlgClosed k] [IsCurveField k K] {P : Place k K} {s : K} (hs : 0 < ord P s)
    (h : ∀ a, a • D k K s ∈ regularForms P → a ∈ P.ring) : ord P s = 1 := by
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one P
  by_contra hne
  have hs0 : s ≠ 0 := fun h0 ↦ by simp [h0] at hs
  have hπr : π ∈ P.ring := mem_ring_of_ord_nonneg P (by omega)
  obtain ⟨g, hgs⟩ : ∃ g, s = π * (π * g) :=
    ⟨π⁻¹ * (π⁻¹ * s), by rw [mul_inv_cancel_left₀ hπ0, mul_inv_cancel_left₀ hπ0]⟩
  have hg0 : g ≠ 0 := fun h0 ↦ hs0 (by rw [hgs, h0, mul_zero, mul_zero])
  have hgr : g ∈ P.ring := mem_ring_of_ord_nonneg P (by
    rw [hgs, ord_mul P hπ0 (mul_ne_zero hπ0 hg0), ord_mul P hπ0 hg0, hπ] at hs hne
    omega)
  have h1 := h π⁻¹ (by
    rw [hgs, Derivation.leibniz, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hπ0, one_smul,
      inv_mul_cancel_left₀ hπ0]
    exact add_mem (D_mem_regularForms (mul_mem hπr hgr))
      (smul_mem_regularForms hgr (D_mem_regularForms hπr)))
  rw [mem_ring_iff P (inv_ne_zero hπ0), ord_inv, hπ] at h1
  omega

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The differential of a coordinate generates the forms regular at a point. -/
theorem IsCoordinate.smul_mem_regularForms_iff [IsIntegral X.left] {U : X.left.Opens} [Nonempty U]
    {s : Γ(X.left, U)} (hs : IsCoordinate X.hom s) (hU : IsAffineOpen U) (y : closedPoints X.left)
    (hy : y.1 ∈ U) (a : X.left.functionField) :
    letI := functionFieldAlgebra X.hom
    haveI := isCurveField X.hom
    a • D k _ (X.left.germToFunctionField U s) ∈ regularForms (toPlace X.hom y) ↔
      a ∈ (toPlace X.hom y).ring := by
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  have hf := Scheme.Modules.isGenerator_iff_isFrame.1 (hs.isGenerator hU)
  rw [← smul_frame_mem_lattice_iff hf y hy a, mem_lattice_canonicalBundle_iff, map_smul,
    omegaFibre_toFibre_canonicalDifferential]

/-- **A coordinate is a uniformiser at its zeros.** -/
theorem IsCoordinate.isUniformizerAt {U : X.left.Opens} {s : Γ(X.left, U)}
    (hs : IsCoordinate X.hom s) (hU : IsAffineOpen U)
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} (hx : ratPointImage x ∈ U)
    (h : ratPointImage x ∉ X.left.basicOpen s) :
    IsUniformizerAt x (X.left.presheaf.germ U _ hx s) := by
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  let y : closedPoints X.left := ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  have := isDiscreteValuationRing_stalk X.hom y.2
  have : Nonempty U := ⟨⟨_, hx⟩⟩
  obtain ⟨t, ht⟩ := exists_isUniformizerAt x
  let P := toPlace X.hom y
  have hπ : ord P (algebraMap _ X.left.functionField t) = 1 :=
    (CoarseFunctor.isExpansion_laurentExpansion ht).1
  obtain ⟨g, hg⟩ := Ideal.mem_span_singleton'.1 (ht.span_eq.ge ((IsLocalRing.mem_maximalIdeal _).2
    fun hu ↦ h ((Scheme.mem_basicOpen X.left _ _ hx).2 hu)))
  have hgs : X.left.germToFunctionField U s = algebraMap _ _ g * algebraMap _ _ t := by
    rw [← map_mul, hg, Scheme.algebraMap_germ_eq_germToFunctionField]
  have hK := hs.smul_mem_regularForms_iff hU y hx
  have hg0 : algebraMap _ X.left.functionField g ≠ 0 := fun h0 ↦ by
    refine ring_ne_top P (top_unique fun a _ ↦ (hK a).1 ?_)
    rw [hgs, h0, zero_mul, map_zero, smul_zero]
    exact zero_mem _
  have ht0 : algebraMap _ X.left.functionField t ≠ 0 := fun h0 ↦ by simp [h0] at hπ
  have hgr : 0 ≤ ord P (algebraMap _ X.left.functionField g) :=
    (mem_ring_iff P hg0).1 ⟨g, rfl⟩
  have h1 := ord_eq_one_of_forall_mem_ring (P := P) (s := X.left.germToFunctionField U s)
    (by rw [hgs, ord_mul P hg0 ht0]; omega) fun a ↦ (hK a).1
  rw [hgs, ord_mul P hg0 ht0, hπ] at h1
  obtain ⟨g', hg'⟩ : (algebraMap _ X.left.functionField g)⁻¹ ∈ P.ring :=
    (mem_ring_iff P (inv_ne_zero hg0)).2 (by rw [ord_inv]; omega)
  have hu : IsUnit g := .of_mul_eq_one g' <| IsFractionRing.injective _ X.left.functionField <| by
    rw [map_mul, map_one]
    exact (congrArg (_ * ·) hg').trans (mul_inv_cancel₀ hg0)
  rw [← hg]
  exact ⟨(Ideal.span_singleton_mul_left_unit hu t).trans ht.span_eq,
    mul_mem hu.mem_nonZeroDivisors ht.regular⟩

variable [CharZero k]

/-- By the residue theorem a differential of trace zero has no residue at a point outside the first
chart, if that is its only pole in the second one. -/
theorem _root_.LanglandsStatement.IsCechTrace.residue_eq_zero [IsIntegral X.left]
    {D : TwoChartCover X.hom} [Nonempty (D.U₀ ⊓ D.U₁ : X.left.Opens)]
    {t : Γ(Scheme.canonicalBundle X.hom, D.U₀ ⊓ D.U₁) → k} (ht : IsCechTrace D.U₀ D.U₁ t)
    {y : closedPoints X.left} (hy : y.1 ∉ D.U₀)
    {w : Γ(Scheme.canonicalBundle X.hom, D.U₀ ⊓ D.U₁)} (h : t w = 0) :
    letI := functionFieldAlgebra X.hom
    haveI := isCurveField X.hom
    (∀ q : closedPoints X.left, q ≠ y → q.1 ∈ D.U₁ →
      omegaFibre X.hom (toFibre _ _ w) ∈ regularForms (toPlace X.hom q)) →
    placeResidue (toPlace X.hom y) (omegaFibre X.hom (toFibre _ _ w)) = 0 := by
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  have : Nonempty D.U₀ := ⟨⟨_, (Classical.arbitrary (D.U₀ ⊓ D.U₁ : X.left.Opens)).2.1⟩⟩
  have : Nonempty D.U₁ := ⟨⟨_, (Classical.arbitrary (D.U₀ ⊓ D.U₁ : X.left.Opens)).2.2⟩⟩
  intro hw
  have hreg {U : X.left.Opens} [Nonempty U] (p : Γ(Scheme.canonicalBundle X.hom, U))
      {q : closedPoints X.left} (hq : q.1 ∈ U) :
      omegaFibre X.hom (toFibre _ U p) ∈ regularForms (toPlace X.hom q) :=
    (mem_lattice_canonicalBundle_iff X.hom _ _).1
      ((mem_lattice_toPlace X.hom).2 (toFibre_mem_stalkSubgroup p hq))
  obtain ⟨p, q, rfl⟩ := (ht.eq_zero_iff w).1 h
  have e : omegaFibre X.hom (toFibre _ (D.U₀ ⊓ D.U₁) (Scheme.Modules.sectionRes _ inf_le_left p -
        Scheme.Modules.sectionRes _ inf_le_right q)) =
      omegaFibre X.hom (toFibre _ D.U₀ p) - omegaFibre X.hom (toFibre _ D.U₁ q) := by
    rw [map_sub, map_sub]
    exact congrArg₂ (fun a b ↦ omegaFibre X.hom a - omegaFibre X.hom b)
      (toFibre_res inf_le_left p) (toFibre_res inf_le_right q)
  rw [e] at hw ⊢
  have hy₁ : y.1 ∈ D.U₁ := (D.sup_eq_top.ge (Set.mem_univ y.1)).resolve_left hy
  rw [map_sub, placeResidue_eq_zero (hreg q hy₁), sub_zero,
    ← finsum_placeResidue_eq_zero (k := k) (omegaFibre X.hom (toFibre _ D.U₀ p))]
  refine (finsum_eq_single (fun Q ↦ placeResidue Q _) _ fun Q hQ ↦ ?_).symm
  obtain ⟨r, rfl⟩ := toPlace_surjective X.hom Q
  by_cases hr : r.1 ∈ D.U₀
  · exact placeResidue_eq_zero (hreg p hr)
  · have hr₁ : r.1 ∈ D.U₁ := (D.sup_eq_top.ge (Set.mem_univ r.1)).resolve_left hr
    refine placeResidue_eq_zero ?_
    rw [← sub_add_cancel (omegaFibre X.hom (toFibre _ D.U₀ p))
      (omegaFibre X.hom (toFibre _ D.U₁ q))]
    exact add_mem (hw r (fun h ↦ hQ (congrArg _ h)) hr₁) (hreg q hr₁)

variable {x : testScheme (.of k k) ⟶ X} {D : PointedCover x}

/-- **The trace of differentials with a pole at one point is their residue**, up to a factor: the
coefficient in the expansion. -/
theorem _root_.LanglandsStatement.IsCechTrace.exists_residue
    {t : Γ(Scheme.canonicalBundle X.hom, D.U₀ ⊓ D.U₁) → k} (ht : IsCechTrace D.U₀ D.U₁ t) :
    ∃ (ε : D.R₁ →ₐ[k] PowerSeries k) (z : k), z ≠ 0 ∧
      (∀ o : D.R₁, (∀ p, x.left p ∈ X.left.basicOpen (o : Γ(X.left, D.U₁))) → IsUnit (ε o)) ∧
      ε D.coordinate = PowerSeries.X ∧ ∀ (o : D.R₁) (j : ℤ),
        t ((show Γ(X.left, D.U₀ ⊓ D.U₁) from D.a₁ o *
          ((D.isUnit_coordinate.unit ^ (-j) : (D.R)ˣ) : D.R)) •
          Scheme.Modules.sectionRes _ inf_le_right
            (Scheme.canonicalDifferential X.hom D.U₁ D.coordinate)) =
          if 0 < j then z * PowerSeries.coeff (j - 1).toNat (ε o) else 0 := by
  have : IsIntegral X.left := CurveBridge.isIntegral X.hom
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  let y : closedPoints X.left :=
    ⟨ratPointImage (ratPoint x), isClosed_singleton_ratPointImage (ratPoint x)⟩
  have hy₀ : y.1 ∉ D.U₀ := D.notMem _
  have hy₁ : y.1 ∈ D.U₁ := D.le_preimage trivial
  have hys : y.1 ∉ X.left.basicOpen D.coordinate := (D.notMem_basicOpen_iff _ hy₁).2 ⟨_, rfl⟩
  have hu := D.isCoordinate.isUniformizerAt D.isAffineOpen₁ hy₁ hys
  let ε : D.R₁ →ₐ[k] PowerSeries k :=
    { hu.expansion.comp (X.left.presheaf.germ D.U₁ _ hy₁).hom with
      commutes' := fun c ↦ (congrArg hu.expansion (TopCat.Presheaf.germ_res_apply _ _ _ _ _)).trans
        (congrArg (fun φ ↦ φ.hom c) hu.constantsToStalk_comp_expansion) }
  have : Nonempty D.U₁ := ⟨⟨_, hy₁⟩⟩
  have : Nonempty (D.U₀ ⊓ D.U₁ : X.left.Opens) := D.nonempty_inf
  have := isDiscreteValuationRing_stalk X.hom y.2
  let σ := X.left.germToFunctionField D.U₁ D.coordinate
  let w (o : D.R₁) (j : ℤ) : Γ(Scheme.canonicalBundle X.hom, D.U₀ ⊓ D.U₁) :=
    (show Γ(X.left, D.U₀ ⊓ D.U₁) from
      D.a₁ o * ((D.isUnit_coordinate.unit ^ (-j) : (D.R)ˣ) : D.R)) •
        Scheme.Modules.sectionRes _ inf_le_right
          (Scheme.canonicalDifferential X.hom D.U₁ D.coordinate)
  have hw (o : D.R₁) (j : ℤ) : omegaFibre X.hom (toFibre _ _ (w o j)) =
      (X.left.germToFunctionField D.U₁ o * σ ^ (-j)) • KaehlerDifferential.D k _ σ := by
    rw [toFibre_smul, map_smul]
    refine congrArg₂ (· • ·) ?_ ((congrArg (omegaFibre X.hom) (toFibre_res inf_le_right _)).trans
      (omegaFibre_toFibre_canonicalDifferential X.hom D.U₁ D.coordinate))
    let φ : D.R →+* X.left.functionField := (X.left.germToFunctionField (D.U₀ ⊓ D.U₁)).hom
    have hφ (o : D.R₁) : φ (D.a₁ o) = X.left.germToFunctionField D.U₁ o :=
      TopCat.Presheaf.germ_res_apply _ _ _ _ _
    refine (map_mul φ _ _).trans (congrArg₂ (· * ·) (hφ o) ?_)
    exact (congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) D.isUnit_coordinate.unit _)).trans
      ((Units.val_zpow_eq_zpow_val _ _).trans (congrArg (· ^ (-j)) (hφ D.coordinate)))
  obtain ⟨hπ, he, hreg, heπ⟩ := CoarseFunctor.isExpansion_laurentExpansion hu
  have hr (o : D.R₁) (j : ℤ) : placeResidue (toPlace X.hom y) (omegaFibre X.hom
      (toFibre _ _ (w o j))) = if 0 < j then PowerSeries.coeff (j - 1).toNat (ε o) else 0 := by
    have hσ : hu.laurentExpansion σ = HahnSeries.single 1 1 :=
      (congrArg _ (Scheme.algebraMap_germ_eq_germToFunctionField _ _ _).symm).trans heπ
    have ho : hu.laurentExpansion (X.left.germToFunctionField D.U₁ o) =
        HahnSeries.ofPowerSeries ℤ k (ε o) :=
      (congrArg _ (Scheme.algebraMap_germ_eq_germToFunctionField _ hy₁ o).symm).trans
        (hu.laurentExpansion_algebraMap _)
    have hd : LaurentSeries.derivative k (HahnSeries.single (1 : ℤ) (1 : k)) = 1 := by
      rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single]
      simp
    rw [hw, CoarseFunctor.placeResidue_smul_D_eq_coeff _ hπ hu.laurentExpansion he hreg heπ, hσ,
      hd, mul_one, map_mul, ho, map_zpow₀, hσ, ← RatFunc.single_zpow,
      show (-1 : ℤ) = (j - 1) + -j by ring, HahnSeries.coeff_mul_single_add, mul_one,
      PowerSeries.coeff_coe]
    rcases lt_or_ge 0 j with hj | hj
    · rw [if_neg (by omega), if_pos hj, show (j - 1).natAbs = (j - 1).toNat by omega]
    · rw [if_pos (by omega), if_neg (by omega)]
  have hq (o : D.R₁) (j : ℤ) (q : closedPoints X.left) (hqy : q ≠ y) (hq : q.1 ∈ D.U₁) :
      omegaFibre X.hom (toFibre _ _ (w o j)) ∈ regularForms (toPlace X.hom q) := by
    have hs : q.1 ∈ X.left.basicOpen D.coordinate := by_contra fun h ↦ by
      obtain ⟨p, hp⟩ := (D.notMem_basicOpen_iff _ hq).1 h
      exact hqy (Subtype.ext (hp.symm.trans
        (congrArg x.left (@Subsingleton.elim (PrimeSpectrum k) _ p _))))
    obtain ⟨v, hv⟩ := ((Scheme.mem_basicOpen X.left _ _ hq).1 hs).exists_right_inv
    have hσ : σ ∈ (toPlace X.hom q).ring := CoarseFunctor.germToFunctionField_mem_ring hq _
    have hσ' : σ⁻¹ ∈ (toPlace X.hom q).ring := ⟨v, eq_inv_of_mul_eq_one_right <| by
      rw [← map_one (algebraMap (X.left.presheaf.stalk q.1) X.left.functionField), ← hv, map_mul,
        Scheme.algebraMap_germ_eq_germToFunctionField]⟩
    rw [hw]
    refine smul_mem_regularForms (mul_mem (CoarseFunctor.germToFunctionField_mem_ring hq o) ?_)
      (D_mem_regularForms hσ)
    obtain ⟨n, rfl | rfl⟩ := j.eq_nat_or_neg
    · rw [zpow_neg, zpow_natCast, ← inv_pow]
      exact pow_mem hσ' n
    · rw [neg_neg, zpow_natCast]
      exact pow_mem hσ n
  have hz : t (w 1 1) ≠ 0 := fun h0 ↦ by
    have h1 := ht.residue_eq_zero hy₀ h0 (hq 1 1)
    rw [hr, if_pos one_pos, map_one] at h1
    simp at h1
  refine ⟨ε, t (w 1 1), hz, fun o ho ↦ ((Scheme.mem_basicOpen X.left _ _ hy₁).1 (ho _)).map
    hu.expansion, hu.expansion_self, fun o j ↦ ?_⟩
  have hc (c : k) : omegaFibre X.hom (toFibre _ _ ((show Γ(X.left, D.U₀ ⊓ D.U₁) from
      algebraMap k (overSections X.hom (D.U₀ ⊓ D.U₁)) c) • w 1 1)) =
        c • omegaFibre X.hom (toFibre _ _ (w 1 1)) := by
    rw [toFibre_smul, map_smul, ← algebraMap_smul X.left.functionField c]
    exact congrArg (· • _) (germToFunctionField_constants X.hom _ c)
  have h0 : t (w o j - (show Γ(X.left, D.U₀ ⊓ D.U₁) from algebraMap k
      (overSections X.hom (D.U₀ ⊓ D.U₁)) (t (w o j) * (t (w 1 1))⁻¹)) • w 1 1) = 0 := by
    refine (eq_sub_of_add_eq ((ht.map_add _ _).symm.trans
      (congrArg t (sub_add_cancel _ _)))).trans ?_
    rw [ht.map_smul, inv_mul_cancel_right₀ hz, sub_self]
  have h1 := ht.residue_eq_zero hy₀ h0 fun q hqy hq₁ ↦ by
    rw [map_sub, map_sub, hc]
    exact sub_mem (hq o j q hqy hq₁) (Submodule.smul_mem _ _ (hq 1 1 q hqy hq₁))
  rw [map_sub, map_sub, hc, map_sub, LinearMap.map_smul, hr, hr, if_pos one_pos, map_one, sub_self,
    Int.toNat_zero, PowerSeries.coeff_zero_one, smul_eq_mul, mul_one, sub_eq_zero] at h1
  refine Eq.trans ?_ ((congrArg (t (w 1 1) * ·) h1.symm).trans (by rw [mul_ite, mul_zero]))
  exact (mul_inv_cancel_right₀ hz _).symm.trans (by rw [mul_right_comm, mul_comm])

end SatakeTheory

end

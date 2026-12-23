import Canon.Other.Proofs.Lemmas.Knot.CableSurface.CableTorus
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.GluedInjective
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Horizontal
import Canon.Other.Proofs.Lemmas.Topology.SeamInjective

/-!
# Cables of a knot with incompressible boundary torus

When the boundary torus of the companion is injective on fundamental groups in its exterior, the
exterior of the cable is glued along a torus that is injective on both sides, so both parts are
injective in it. Hence the boundary torus of the cable is injective, the cabling annulus is
injective and boundary injective, and so is every surface glued from copies of an injective and
boundary injective straight surface of the companion.

## Main results

* `Canon.CableSurface.isPi1Injective_range_fromCompanion`,
  `Canon.CableSurface.isPi1Injective_range_fromSpace`
* `Canon.CableSurface.isPi1Injective_boundaryTorus_cableTube_of_knotted`
* `Canon.CableSurface.isBoundaryInjective_cablingAnnulus_of_knotted`
* `Canon.CableSurface.StraightSurface.isPi1Injective_horizontal`,
  `Canon.CableSurface.StraightSurface.isBoundaryInjective_horizontal`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon.CableSurface

/-- The cable space is path connected: every point scales to the core or to the outer torus. -/
theorem isPathConnected_space {p : ℤ} {q : ℕ} (hq : 1 ≤ q) : IsPathConnected (space p q) := by
  -- scaling the second coordinate
  have hscale : ∀ (x : Circle × ℂ) (t : ℝ),
      orbitCoord p q (x.1, (t : ℂ) * x.2) = (t ^ q : ℝ) * orbitCoord p q x := fun x t => by
    simp only [orbitCoord]
    push_cast
    ring
  have key : ∀ (ζ : ℂ) (s : ℝ), 1 / 2 ≤ ‖ζ - 1‖ →
      0 ≤ (s - 1) * ((s + 1) * Complex.normSq ζ - 2 * ζ.re) → 1 / 2 ≤ ‖(s : ℂ) * ζ - 1‖ := by
    intro ζ s h hs
    refine h.trans (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_)
    simp only [Complex.sq_norm, Complex.normSq_apply] at hs ⊢
    simp
    nlinarith
  have hray : ∀ (x : Circle × ℂ) (a b : ℝ), a ≤ b →
      (∀ t ∈ Icc a b, (x.1, (t : ℂ) * x.2) ∈ space p q) →
      JoinedIn (space p q) (x.1, (a : ℂ) * x.2) (x.1, (b : ℂ) * x.2) := fun x a b hab hx => by
    refine ((((convex_Icc a b).isPathConnected ⟨a, left_mem_Icc.2 hab⟩).image
      (f := fun t : ℝ => ((x.1, (t : ℂ) * x.2) : Circle × ℂ)) (by fun_prop)).joinedIn _
      (mem_image_of_mem _ (left_mem_Icc.2 hab)) _
      (mem_image_of_mem _ (right_mem_Icc.2 hab))).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hx t ht
  -- down to the core
  have hdown : ∀ x ∈ space p q,
      (∀ r ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ ‖(r : ℂ) * orbitCoord p q x - 1‖) →
      JoinedIn (space p q) x (x.1, 0) := fun x hx hR => by
    have := (hray x 0 1 zero_le_one fun t ht => ⟨?_, ?_⟩).symm
    · simpa using this
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_one₀ ht.2 (norm_nonneg _) hx.1
    · rw [hscale]
      exact hR _ ⟨pow_nonneg ht.1 q, pow_le_one₀ ht.1 ht.2⟩
  have hmem : ∀ z : Torus, ((z.1, (z.2 : ℂ)) : Circle × ℂ) ∈ space p q := fun z =>
    (outerTorus p hq z).2
  -- up to the outer torus
  have hup : ∀ x ∈ space p q, (orbitCoord p q x).re < Complex.normSq (orbitCoord p q x) →
      ∃ z : Torus, JoinedIn (space p q) x (z.1, (z.2 : ℂ)) := fun x hx hR => by
    have hw : x.2 ≠ 0 := fun h => by
      simp [orbitCoord, h, zero_pow (Nat.one_le_iff_ne_zero.1 hq)] at hR
    have hn : 0 < ‖x.2‖ := norm_pos_iff.2 hw
    have h1 : 1 ≤ ‖x.2‖⁻¹ := (one_le_inv₀ hn).2 hx.1
    refine ⟨(x.1, unitDirection ⟨x.2, hw⟩), ?_⟩
    have := hray x 1 ‖x.2‖⁻¹ h1 fun t ht => ⟨?_, ?_⟩
    · convert this using 1
      · simp
      · refine Prod.ext rfl ?_
        show x.2 / (‖x.2‖ : ℂ) = _
        push_cast
        ring
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht.1)]
      exact (mul_le_mul_of_nonneg_right ht.2 hn.le).trans (inv_mul_cancel₀ hn.ne').le
    · rw [hscale]
      have ht1 : (1 : ℝ) ≤ t ^ q := one_le_pow₀ ht.1
      exact key _ _ hx.2 (mul_nonneg (sub_nonneg.2 ht1)
        (by nlinarith [Complex.normSq_nonneg (orbitCoord p q x)]))
  have hcore : IsPathConnected ((fun u : Circle => ((u, 0) : Circle × ℂ)) '' univ) :=
    isPathConnected_univ.image (by fun_prop)
  have hcs : (fun u : Circle => ((u, 0) : Circle × ℂ)) '' univ ⊆ space p q := by
    rintro _ ⟨u, -, rfl⟩
    refine ⟨by simp, ?_⟩
    simp [orbitCoord, zero_pow (Nat.one_le_iff_ne_zero.1 hq)]
    norm_num
  have hzero : ∀ u : Circle, JoinedIn (space p q) (u, 0) (1, 0) := fun u =>
    (hcore.joinedIn _ ⟨u, mem_univ _, rfl⟩ _ ⟨1, mem_univ _, rfl⟩).mono hcs
  have houter : ∀ z : Torus, JoinedIn (space p q) (z.1, (z.2 : ℂ)) (1, 0) := fun z => by
    have hj : JoinedIn (space p q) (z.1, (z.2 : ℂ))
        ((1 : Circle), ((Circle.exp (Real.pi / q) : Circle) : ℂ)) :=
      ((isPathConnected_univ.image (f := fun z : Torus => ((z.1, (z.2 : ℂ)) : Circle × ℂ))
        (by fun_prop)).joinedIn _ ⟨z, mem_univ _, rfl⟩ _
        ⟨(1, Circle.exp (Real.pi / q)), mem_univ _, rfl⟩).mono
        (by rintro _ ⟨z, -, rfl⟩; exact hmem z)
    refine hj.trans ((hdown _ (hmem (1, _)) fun r hr => ?_).trans (hzero 1))
    have he : orbitCoord p q ((1 : Circle), ((Circle.exp (Real.pi / q) : Circle) : ℂ)) =
        ((-(2 ^ q) : ℝ) : ℂ) := by
      rw [orbitCoord, one_zpow, mul_pow, ← Circle.coe_pow, ← Circle.exp_natCast_mul,
        show (q : ℝ) * (Real.pi / q) = Real.pi by field_simp, Circle.coe_exp, Complex.exp_pi_mul_I]
      push_cast
      simp
    rw [he]
    refine le_trans ?_ (Complex.abs_re_le_norm _)
    refine le_trans ?_ (neg_le_abs _)
    rw [← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
    nlinarith [hr.1, pow_pos (two_pos : (0 : ℝ) < 2) q]
  refine ⟨(1, 0), hcs ⟨1, mem_univ _, rfl⟩, fun {x} hx => ?_⟩
  rcases le_or_gt (Complex.normSq (orbitCoord p q x)) (orbitCoord p q x).re with h | h
  · refine ((hdown x hx fun r hr => key _ _ hx.2 ?_).trans (hzero x.1)).symm
    nlinarith [mul_nonneg (sub_nonneg.2 hr.2)
      (mul_nonneg (sub_nonneg.2 hr.2) (Complex.normSq_nonneg (orbitCoord p q x))), hr.2,
      mul_nonneg (sub_nonneg.2 hr.2) (sub_nonneg.2 h)]
  · obtain ⟨z, hz⟩ := hup x hx h
    exact (hz.trans (houter z)).symm

variable {p : ℤ} {q : ℕ} {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {f : Circle × ℂ → X}
  (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ)) [T2Space X]
  [LocallyPathConnectedSpace X] [PreconnectedSpace X] (hτ : IsTube τ)
  (hX : manifoldInterior 3 X = univ)
  (hT : IsPi1Injective (range (hτ.isTubeFamily.boundaryTorus ())))

include hτ hX hT in
/-- Paths in one half of the exterior of the cable that are homotopic in the exterior are
homotopic in that half. -/
theorem homotopic_of_homotopic_cableHalf (s : Bool) {a b : cableHalf hf hfτ hq hpq s}
    (γ δ : Path a b)
    (h : (γ.map continuous_subtype_val).Homotopic (δ.map continuous_subtype_val)) :
    γ.Homotopic δ := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hτ' : IsTube (cableTube τ p q hq1) := isTube_cableTube _ hf hfτ hpq
  have := hτ'.locallyPathConnectedSpace_knotExterior
  have := hτ.pathConnectedSpace_knotExterior
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_space (p := p) hq1)
  have hC : cableHalf hf hfτ hq hpq true ∩ cableHalf hf hfτ hq hpq false =
      seamTorus hf hfτ hq hpq := by
    refine (cableHalf_inter_subset hf hfτ hq hpq hτ).antisymm ?_
    rintro _ ⟨z, rfl⟩
    exact ⟨(bicollar_mem_half_iff hf hfτ hq hpq true _).2 (by simp),
      (bicollar_mem_half_iff hf hfτ hq hpq false _).2 (by simp)⟩
  have : PathConnectedSpace (cableHalf hf hfτ hq hpq true) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_range (isEmbedding_fromCompanion (τ := τ) (p := p) hq1).continuous)
  have : PathConnectedSpace (cableHalf hf hfτ hq hpq false) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_range (isEmbedding_fromSpace hf hfτ hq1 hpq).continuous)
  have : PathConnectedSpace (seamTorus hf hfτ hq hpq) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_range (isEmbedding_seamTorus hf hfτ hq hpq).continuous)
  let T := (isEmbedding_seamTorus hf hfτ hq hpq).toHomeomorph
  -- the seam in the exterior of the companion is its boundary torus
  have hA : ∀ z, fromCompanion (p := p) hq1 (hτ.isTubeFamily.boundaryTorus () z) = (T z).1 :=
    fun z => Subtype.ext (by
      show (hτ.isTubeFamily.boundaryTorus () z : X) = f (radialPoint (z, ⟨0, _⟩))
      rw [coe_boundaryTorus hτ hfτ]
      simp [radialPoint])
  have hB : ∀ z, fromSpace hf hfτ hq1 hpq (outerTorus p hq1 z) = (T z).1 :=
    fun z => Subtype.ext (by
      show f (z.1, (z.2 : ℂ)) = f (radialPoint (z, ⟨0, _⟩))
      simp [radialPoint])
  have hi : ∀ x : seamTorus hf hfτ hq hpq, Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hC.ge.trans inter_subset_left)) x) := fun x => by
    refine (fundamentalGroup_map_injective_iff _ x).2 fun l hl => ?_
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    have hι := isEmbedding_fromCompanion (τ := τ) (p := p) hq1
    let η := l.map T.symm.continuous
    let e : C(cableHalf hf hfτ hq hpq true, knotExterior τ) :=
      ⟨hι.toHomeomorph.symm, hι.toHomeomorph.symm.continuous⟩
    have he : ∀ (y : seamTorus hf hfτ hq hpq) (hy : y.1 ∈ cableHalf hf hfτ hq hpq true),
        e ⟨y.1, hy⟩ = hτ.isTubeFamily.boundaryTorus () (T.symm y) := fun y hy =>
      hι.injective ((congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨y.1, hy⟩)).trans
        ((hA _).trans (congrArg Subtype.val (T.apply_symm_apply y))).symm)
    obtain ⟨F⟩ := ((Path.Homotopic.map (Path.Homotopic.Quotient.eq.1 hl) e).pathCast
      (he x _).symm (he x _).symm)
    have hη : η.Homotopic (Path.refl _) := homotopic_of_isPi1Injective_range
      (hτ.isEmbedding.comp (SolidTorus.continuous_boundaryMap.isClosedEmbedding
        SolidTorus.boundaryMap_injective).isEmbedding |>.codRestrict _ _) hT η (Path.refl _)
      ⟨F.cast (Path.ext (funext fun t => he (l t) _))
        (Path.ext (funext fun _ => he x _))⟩
    obtain ⟨F⟩ := (hη.map (⟨T, T.continuous⟩ : C(Torus, seamTorus hf hfτ hq hpq))).pathCast
      (T.apply_symm_apply x).symm (T.apply_symm_apply x).symm
    exact Path.Homotopic.Quotient.eq.2 ⟨F.cast
      (Path.ext (funext fun t => T.apply_symm_apply (l t)))
      (Path.ext (funext fun _ => T.apply_symm_apply x))⟩
  have hi' : ∀ x : seamTorus hf hfτ hq hpq, Function.Injective (FundamentalGroup.map
      (ContinuousMap.inclusion (hC.ge.trans inter_subset_right)) x) := fun x => by
    refine (fundamentalGroup_map_injective_iff _ x).2 fun l hl => ?_
    induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
    have hι := isEmbedding_fromSpace hf hfτ hq1 hpq
    let η := l.map T.symm.continuous
    let e : C(cableHalf hf hfτ hq hpq false, space p q) :=
      ⟨hι.toHomeomorph.symm, hι.toHomeomorph.symm.continuous⟩
    have he : ∀ (y : seamTorus hf hfτ hq hpq) (hy : y.1 ∈ cableHalf hf hfτ hq hpq false),
        e ⟨y.1, hy⟩ = outerTorus p hq1 (T.symm y) := fun y hy =>
      hι.injective ((congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply ⟨y.1, hy⟩)).trans
        ((hB _).trans (congrArg Subtype.val (T.apply_symm_apply y))).symm)
    obtain ⟨F⟩ := ((Path.Homotopic.map (Path.Homotopic.Quotient.eq.1 hl) e).pathCast
      (he x _).symm (he x _).symm)
    have hη := (fundamentalGroup_map_injective_iff _ _).1
      (injective_map_outerTorus (p := p) hq1 (T.symm x)) (.mk η)
      (Path.Homotopic.Quotient.eq.2 ⟨F.cast (Path.ext (funext fun t => he (l t) _))
        (Path.ext (funext fun _ => he x _))⟩)
    obtain ⟨F⟩ := ((Path.Homotopic.Quotient.eq.1 hη).map
      (⟨T, T.continuous⟩ : C(Torus, seamTorus hf hfτ hq hpq))).pathCast
      (T.apply_symm_apply x).symm (T.apply_symm_apply x).symm
    exact Path.Homotopic.Quotient.eq.2 ⟨F.cast
      (Path.ext (funext fun t => T.apply_symm_apply (l t)))
      (Path.ext (funext fun _ => T.apply_symm_apply x))⟩
  cases s
  · exact homotopic_of_homotopic_of_seam (exists_nullLoops_nhds_of_isOpen hX hτ')
      (isClosed_cableHalf hf hfτ hq hpq hτ false) (isClosed_cableHalf hf hfτ hq hpq hτ true)
      ((union_comm _ _).trans (cableHalf_union hf hfτ hq hpq)) ((inter_comm _ _).trans hC)
      (isOpenEmbedding_seamCollar hf hfτ hq hpq) (seamCollar_zero hf hfτ hq hpq) hi' hi γ δ h
  · exact homotopic_of_homotopic_of_seam (exists_nullLoops_nhds_of_isOpen hX hτ')
      (isClosed_cableHalf hf hfτ hq hpq hτ true) (isClosed_cableHalf hf hfτ hq hpq hτ false)
      (cableHalf_union hf hfτ hq hpq) hC
      (isOpenEmbedding_seamCollar hf hfτ hq hpq) (seamCollar_zero hf hfτ hq hpq) hi hi' γ δ h

include hτ hX hT in
/-- A half is injective on fundamental groups. -/
theorem isPi1Injective_cableHalf (s : Bool) : IsPi1Injective (cableHalf hf hfτ hq hpq s) := by
  intro x
  refine (fundamentalGroup_map_injective_iff _ x).2 fun l hl => ?_
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact Path.Homotopic.Quotient.eq.2 (homotopic_of_homotopic_cableHalf hf hfτ hq hpq hτ hX hT s l _
    (Path.Homotopic.Quotient.eq.1 hl))

include hf hfτ hpq hτ hX hT in
/-- The exterior of the companion is injective in the exterior of the cable. -/
theorem isPi1Injective_range_fromCompanion :
    IsPi1Injective (range (fromCompanion (τ := τ) (p := p) (one_le_two.trans hq))) :=
  isPi1Injective_cableHalf hf hfτ hq hpq hτ hX hT true

include hτ hX hT in
/-- The cable space is injective in the exterior of the cable. -/
theorem isPi1Injective_range_fromSpace :
    IsPi1Injective (range (fromSpace hf hfτ (one_le_two.trans hq) hpq)) :=
  isPi1Injective_cableHalf hf hfτ hq hpq hτ hX hT false

include hτ hX hT in
/-- The boundary torus of the cable is injective in its exterior. -/
theorem isPi1Injective_boundaryTorus_cableTube_of_knotted :
    IsPi1Injective
      (range
        ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ())) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  refine isPi1Injective_range (isEmbedding_boundaryTorus_cableTube hf hfτ hq hpq) fun a l hl => ?_
  obtain ⟨F⟩ := hl
  have h := homotopic_of_isPi1Injective_range (isEmbedding_fromSpace hf hfτ hq1 hpq)
    (isPi1Injective_range_fromSpace hf hfτ hq hpq hτ hX hT)
    (l.map (innerTorus (p := p) hq1).continuous) (Path.refl _)
    ⟨(F.pathCast (boundaryTorus_eq_fromSpace hf hfτ hq hpq a).symm
      (boundaryTorus_eq_fromSpace hf hfτ hq hpq a).symm).cast
      (Path.ext (funext fun t => boundaryTorus_eq_fromSpace hf hfτ hq hpq (l t)))
      (Path.ext (funext fun _ => boundaryTorus_eq_fromSpace hf hfτ hq hpq a))⟩
  exact Path.Homotopic.Quotient.eq.1 ((fundamentalGroup_map_injective_iff _ a).1
    (injective_map_innerTorus hq1 a) (.mk l) (Path.Homotopic.Quotient.eq.2 h))

include hτ hX hT in
/-- The cabling annulus is injective in the exterior of the cable. -/
theorem isPi1Injective_cablingAnnulus_of_knotted :
    IsPi1Injective (cablingAnnulus hf hfτ hq hpq).carrier := by
  refine isPi1Injective_range (isEmbedding_annulusMap hf hfτ hq hpq) fun a l hl => ?_
  have h := homotopic_of_isPi1Injective_range
    (isEmbedding_fromSpace hf hfτ (one_le_two.trans hq) hpq)
    (isPi1Injective_range_fromSpace hf hfτ hq hpq hτ hX hT)
    (l.map (spaceAnnulus (p := p) hq).continuous) (Path.refl _) hl
  exact Path.Homotopic.Quotient.eq.1 ((fundamentalGroup_map_injective_iff _ a).1
    (injective_map_spaceAnnulus hq a) (.mk l) (Path.Homotopic.Quotient.eq.2 h))

include hτ hX hT in
/-- The cabling annulus is boundary injective in the exterior of the cable. -/
theorem isBoundaryInjective_cablingAnnulus_of_knotted :
    (cablingAnnulus hf hfτ hq hpq).IsBoundaryInjective := by
  intro x y α β hβ hαβ
  have hq1 : 1 ≤ q := one_le_two.trans hq
  have hι := isEmbedding_fromSpace hf hfτ hq1 hpq
  let φ := annulusHomeomorph hf hfτ hq hpq
  let T := (isEmbedding_boundaryTorus_cableTube hf hfτ hq hpq).toHomeomorph
  have hT' : ∀ z, fromSpace hf hfτ hq1 hpq (innerTorus hq1 (T.symm z)) = z.1 := fun z =>
    (boundaryTorus_eq_fromSpace hf hfτ hq hpq _).symm.trans
      (congrArg Subtype.val (T.apply_symm_apply z))
  have hφ : ∀ z, fromSpace hf hfτ hq1 hpq (spaceAnnulus hq (φ.symm z)) = z.1 := fun z =>
    congrArg Subtype.val (φ.apply_symm_apply z)
  let β₀ : Path (T.symm ⟨x.1, β.source ▸ hβ 0⟩) (T.symm ⟨y.1, β.target ▸ hβ 1⟩) :=
    { toFun := fun t => T.symm ⟨β t, hβ t⟩
      continuous_toFun := T.symm.continuous.comp (β.continuous.subtype_mk _)
      source' := by simp
      target' := by simp }
  have ex := hι.injective ((hT' ⟨x.1, β.source ▸ hβ 0⟩).trans (hφ x).symm)
  have ey := hι.injective ((hT' ⟨y.1, β.target ▸ hβ 1⟩).trans (hφ y).symm)
  have hh : ((α.map φ.symm.continuous).map (spaceAnnulus hq).continuous).Homotopic
      ((β₀.map (innerTorus hq1).continuous).cast ex.symm ey.symm) :=
    homotopic_of_isPi1Injective_range hι (isPi1Injective_range_fromSpace hf hfτ hq hpq hτ hX hT)
      _ _ (by
        obtain ⟨F⟩ := hαβ.pathCast (hφ x) (hφ y)
        exact ⟨F.cast (Path.ext (funext fun t => (hφ (α t)).symm))
          (Path.ext (funext fun t => (hT' ⟨β t, hβ t⟩).symm))⟩)
  have hrim : ∀ (u : Torus) (z : range (annulusMap hf hfτ hq hpq)),
      innerTorus hq1 u = spaceAnnulus (p := p) hq (φ.symm z) →
      ((φ.symm z).2 : ℝ) = 1 ∨ ((φ.symm z).2 : ℝ) = -1 := by
    intro u z he
    rcases eq_or_eq_of_innerTorus_eq hq hpq he with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> simp [h]
  -- an arc between the two rims does not return
  have hxy : (φ.symm y).2 = (φ.symm x).2 := by
    by_contra hne
    obtain hxt | hxt := hrim _ x ex <;> obtain hyt | hyt := hrim _ y ey
    · exact hne (Subtype.ext (hyt.trans hxt.symm))
    · have e₁ : φ.symm x = ((φ.symm x).1, (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1)) :=
        Prod.ext rfl (Subtype.ext hxt)
      have e₂ : φ.symm y = ((φ.symm y).1, (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1)) :=
        Prod.ext rfl (Subtype.ext hyt)
      refine not_homotopic_innerTorus hq ((α.map φ.symm.continuous).cast e₁.symm e₂.symm) β₀
        (ex.trans (congrArg _ e₁)) (ey.trans (congrArg _ e₂)) ?_
      obtain ⟨F⟩ := hh.pathCast (congrArg (spaceAnnulus hq) e₁).symm
        (congrArg (spaceAnnulus hq) e₂).symm
      exact ⟨F.cast (Path.ext rfl) (Path.ext rfl)⟩
    · have e₁ : φ.symm y = ((φ.symm y).1, (⟨1, by norm_num⟩ : Icc (-1 : ℝ) 1)) :=
        Prod.ext rfl (Subtype.ext hyt)
      have e₂ : φ.symm x = ((φ.symm x).1, (⟨-1, by norm_num⟩ : Icc (-1 : ℝ) 1)) :=
        Prod.ext rfl (Subtype.ext hxt)
      refine not_homotopic_innerTorus hq ((α.symm.map φ.symm.continuous).cast e₁.symm e₂.symm)
        β₀.symm (ey.trans (congrArg _ e₁)) (ex.trans (congrArg _ e₂)) ?_
      obtain ⟨F⟩ := hh.pathCast rfl rfl
      obtain ⟨G⟩ := (show Path.Homotopic _ _ from ⟨F.symm₂⟩).pathCast
        (congrArg (spaceAnnulus hq) e₁).symm (congrArg (spaceAnnulus hq) e₂).symm
      exact ⟨G.cast (Path.ext rfl) (Path.ext rfl)⟩
    · exact hne (Subtype.ext (hyt.trans hxt.symm))
  exact exists_path_in_rim hf hfτ hq hpq α
    (by rcases hrim _ x ex with h | h <;> rw [h] <;> norm_num) hxy

namespace StraightSurface

variable [CompactSpace X] [SecondCountableTopology X] {a : ℤ} (S : StraightSurface hτ a)
  (hk : p - q * a ≠ 0) (hbd : S.IsBoundaryInjective)

omit [SecondCountableTopology X] in
include hX hT hk hbd in
/-- The glued surface of a knotted companion is injective on fundamental groups. -/
theorem isPi1Injective_horizontal (hS : IsPi1Injective S.carrier) :
    IsPi1Injective (S.glued hf hfτ hq hpq) :=
  S.isPi1Injective_glued hf hfτ hq hpq hX hk
    (isPi1Injective_range_fromCompanion hf hfτ hq hpq hτ hX hT)
    (isPi1Injective_range_fromSpace hf hfτ hq hpq hτ hX hT) hbd hS

include hX hT hbd in
/-- The glued surface of a knotted companion is boundary injective. -/
theorem isBoundaryInjective_horizontal :
    (S.horizontal hf hfτ hq hpq hk hX).IsBoundaryInjective := fun _ _ α β hβ hαβ =>
  S.exists_path_homotopic_boundary_glued hf hfτ hq hpq hX hk
    (isPi1Injective_range_fromCompanion hf hfτ hq hpq hτ hX hT)
    (isPi1Injective_range_fromSpace hf hfτ hq hpq hτ hX hT) hbd α β hβ hαβ

end StraightSurface

end Canon.CableSurface

end

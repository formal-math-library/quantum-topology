import Canon.Other.Proofs.Lemmas.Knot.CableSurface.AnnulusSeam

/-!
# The boundary torus of a cable is incompressible

For `|p| ≥ 2` and `q ≥ 2` no arc of the boundary torus of the cable returns to the cabling annulus
on either side. So, lifting to a simply connected covering, a path of the torus that can be pushed
into one side in the exterior can be pushed there in the torus: the torus is injective on
fundamental groups and the annulus is boundary injective, for every companion with a meridian
coordinate.

## Main results

* `Canon.CableSurface.isPi1Injective_annulus`
* `Canon.CableSurface.isPi1Injective_boundaryTorus_cableTube`
* `Canon.CableSurface.isBoundaryInjective_cablingAnnulus`
-/

noncomputable section

open Set Real Topology
open scoped unitInterval

namespace Canon.CableSurface

variable {p : ℤ} {q : ℕ} {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {f : Circle × ℂ → X}
  (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ)) [T2Space X] [CompactSpace X] (hτ : IsTube τ)
  (hX : manifoldInterior 3 X = univ) (ψ : C(knotExterior τ, Circle))
  (hψ : ∀ t : Torus, ψ (hτ.isTubeFamily.boundaryTorus () t) = t.2)

include hX hψ in
/-- A path of the boundary torus that is homotopic in the exterior into a side is homotopic in
the torus into that side. -/
theorem exists_path_homotopic_annulusHalf [LocallyPathConnectedSpace X] [PreconnectedSpace X]
    (hp : 2 ≤ p.natAbs) {x y : Torus} (α : Path x y)
    (β : Path ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () x)
      ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () y))
    {s : Bool} (hβ : ∀ t, β t ∈ annulusHalf τ p f hq s)
    (hom : (α.map
        (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).continuous_boundaryTorus).Homotopic β) :
    ∃ γ : Path x y, (∀ t, 0 ≤ SeamPaths.sideSign s * (lineAngle (p * q) (γ t) : ℂ).re) ∧
      α.Homotopic γ := by
  have hτ' : IsTube (cableTube τ p q (one_le_two.trans hq)) := isTube_cableTube _ hf hfτ hpq
  have := hτ'.pathConnectedSpace_knotExterior
  have := hτ'.locallyPathConnectedSpace_knotExterior
  obtain ⟨E, _, π', hπ, hsurj, _, _⟩ :=
    exists_simplyConnected_covering (exists_nullLoops_nhds_knotExterior hX hτ')
  have : LocallyPathConnectedSpace Circle :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective |>.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (range (annulusMap hf hfτ hq hpq)) :=
    locallyPathConnectedSpace_of_isLocalHomeomorph
      (annulusHomeomorph hf hfτ hq hpq).symm.isLocalHomeomorph
  let T := (isEmbedding_boundaryTorus_cableTube hf hfτ hq hpq).toHomeomorph
  have hT : ∀ z, (T z).1 =
      (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus () z :=
    fun z => rfl
  have hT' : ∀ z, (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ()
      (T.symm z) = z.1 := fun z => congrArg Subtype.val (T.apply_symm_apply z)
  let e : (Circle × Bool) × Ioo (-1 : ℝ) 1 → _ :=
    fun w => T (lineHomeo (p * q) (w.1.1, stripAngle (w.1.2, w.2)))
  have he : IsOpenEmbedding e := T.isOpenEmbedding.comp ((lineHomeo (p * q)).isOpenEmbedding.comp
    ((IsOpenEmbedding.id.prodMap isOpenEmbedding_stripAngle).comp
      (Homeomorph.prodAssoc _ _ _).isOpenEmbedding))
  have hline : ∀ v, lineAngle (p * q) (lineHomeo (p * q) v) = v.2 := fun v =>
    congrArg Prod.snd ((lineHomeo (p * q)).symm_apply_apply v)
  refine (SeamPaths.exists_path_homotopic (e := e)
    (H := annulusHalf τ p f hq) (C := range (annulusMap hf hfτ hq hpq))
    (isClosed_annulusHalf hf hq hτ) (annulusHalf_union hf hfτ hq hpq)
    (annulusHalf_inter hf hfτ hq hpq).le he ?_ ?_
    (isCompact_range (isEmbedding_annulusMap hf hfτ hq hpq).continuous)
    (c := fun w => annulusWidth hf hfτ hq hpq
      ((annulusHomeomorph hf hfτ hq hpq).symm w.1, w.2))
    ((isOpenEmbedding_annulusWidth hf hfτ hq hpq).comp
      ((annulusHomeomorph hf hfτ hq hpq).symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding)
    (fun z => congrArg Subtype.val ((annulusHomeomorph hf hfτ hq hpq).apply_symm_apply z))
    ?_ hπ ?_ hsurj (α.map T.continuous) β hβ ⟨hom.some.cast (Path.ext rfl) rfl⟩).elim
    fun γ ⟨hγ, hαγ⟩ => ?main
  case main =>
    refine ⟨(γ.map T.symm.continuous).cast (T.symm_apply_apply x).symm
      (T.symm_apply_apply y).symm, fun t => ?_, ?_⟩
    · rw [← boundaryTorus_mem_annulusHalf_iff hf hfτ hq hpq s]
      show (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ()
        (T.symm (γ t)) ∈ _
      rw [hT']
      exact hγ t
    · convert (hαγ.map (T.symm : C(_, Torus))).pathCast (T.symm_apply_apply x).symm
        (T.symm_apply_apply y).symm using 1
      ext t <;> simp
  · intro z hz
    obtain ⟨v, rfl⟩ := T.surjective z
    rw [hT, boundaryTorus_mem_range_annulusMap_iff hf hfτ hq hpq] at hz
    obtain ⟨b, hb⟩ : ∃ b, lineAngle (p * q) v = stripAngle (b, ⟨0, by simp⟩) := by
      have hn := Circle.normSq_coe (lineAngle (p * q) v)
      rw [Complex.normSq_apply, hz, mul_zero, zero_add] at hn
      rcases mul_self_eq_one_iff.1 hn with h | h
      · refine ⟨true, Circle.ext ?_⟩
        simp only [stripAngle, cond_true, one_mul, sub_zero, mul_one, coe_exp_pi_div_two]
        exact Complex.ext (by simp [hz]) (by simp [h])
      · refine ⟨false, Circle.ext ?_⟩
        simp only [stripAngle, cond_false, neg_one_mul, sub_zero, mul_one, coe_exp_neg_pi_div_two]
        exact Complex.ext (by simp [hz]) (by simp [h])
    refine ⟨((v.1, b), ⟨0, by simp⟩), congrArg T ?_⟩
    show lineHomeo (p * q) (v.1, stripAngle (b, _)) = v
    rw [← hb]
    exact (lineHomeo (p * q)).apply_symm_apply v
  · intro u w hw
    rw [hT, boundaryTorus_mem_annulusHalf_iff hf hfτ hq hpq, hline, re_stripAngle]
    rcases le_or_gt 0 (w.2 : ℝ) with h | h
    · have := sin_nonneg_of_nonneg_of_le_pi (x := π / 2 * (w.2 : ℝ)) (by positivity)
        (by nlinarith [w.2.2.2, pi_pos])
      cases u
      · have h0 : (w.2 : ℝ) = 0 := le_antisymm (by simpa [SeamPaths.sideSign] using hw) h
        simp [h0]
      · simpa [SeamPaths.sideSign] using this
    · have := sin_nonpos_of_nonpos_of_neg_pi_le (x := π / 2 * (w.2 : ℝ))
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h.le) (by nlinarith [w.2.2.1, pi_pos])
      cases u
      · simpa [SeamPaths.sideSign] using this
      · exact absurd hw (by simpa [SeamPaths.sideSign] using h)
  · rintro u z ⟨w, rfl⟩
    rw [annulusWidth_mem_annulusHalf_iff hf hfτ hq hpq]
    rw [TwoSidedLift.height_apply]
    exact fun v v' h => Prod.ext ((annulusHomeomorph hf hfτ hq hpq).symm.injective
      (congrArg Prod.fst ((isOpenEmbedding_annulusWidth hf hfτ hq hpq).injective h) :))
      (congrArg Prod.snd ((isOpenEmbedding_annulusWidth hf hfτ hq hpq).injective h) :)
  · intro u a b ha hb α' hα' β' hβ' hom'
    let φ := annulusHomeomorph hf hfτ hq hpq
    let β₀ : Path (φ.symm ⟨a.1, ha⟩) (φ.symm ⟨b.1, hb⟩) :=
      { toFun := fun t => φ.symm ⟨β' t, hβ' t⟩
        continuous_toFun := φ.symm.continuous.comp (β'.continuous.subtype_mk _)
        source' := by simp
        target' := by simp }
    have hφ : ∀ z, annulusMap hf hfτ hq hpq (φ.symm z) = z.1 := fun z =>
      congrArg Subtype.val (φ.apply_symm_apply z)
    have hhalf : ∀ t, 0 ≤ SeamPaths.sideSign u *
        (lineAngle (p * q) ((α'.map T.symm.continuous) t) : ℂ).re := fun t => by
      rw [← boundaryTorus_mem_annulusHalf_iff hf hfτ hq hpq u]
      show (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ()
        (T.symm (α' t)) ∈ _
      rw [hT']
      exact hα' t
    obtain ⟨hab, -⟩ := lineAngle_eq_of_homotopic hf hfτ hq hpq hτ ψ hψ hp
      (α'.map T.symm.continuous) hhalf β₀ ((hT' a).trans (hφ ⟨a.1, ha⟩).symm)
      ((hT' b).trans (hφ ⟨b.1, hb⟩).symm)
      (by
        convert hom'.pathCast (hT' a) (hT' b) using 1 <;> ext t
        · exact congrArg Subtype.val (hT' (α' t))
        · exact congrArg Subtype.val (hφ ⟨β' t, hβ' t⟩))
    obtain ⟨η, hη, hαη⟩ := exists_path_line (α'.map T.symm.continuous) hhalf hab
    refine ⟨(η.map T.continuous).cast (T.apply_symm_apply a).symm (T.apply_symm_apply b).symm,
      fun t => ?_, ?_⟩
    · show (T (η t)).1 ∈ _
      rw [hT, boundaryTorus_mem_range_annulusMap_iff hf hfτ hq hpq, hη,
        ← boundaryTorus_mem_range_annulusMap_iff hf hfτ hq hpq, hT']
      exact ha
    · obtain ⟨F⟩ := (hαη.map (T : C(Torus,
        range ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus
          ())))).pathCast (T.apply_symm_apply a).symm (T.apply_symm_apply b).symm
      exact ⟨F.cast (Path.ext (funext fun t => T.apply_symm_apply (α' t))) rfl⟩

include hψ in
/-- The middle annulus is injective on fundamental groups. -/
theorem isPi1Injective_annulus (hp : p ≠ 0) :
    IsPi1Injective (range (annulusMap hf hfτ hq hpq)) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  refine isPi1Injective_range (isEmbedding_annulusMap hf hfτ hq hpq) fun a l hl => ?_
  obtain ⟨Φ, hΦC, -⟩ := exists_levelExtension hq1 hτ hf hfτ hpq ψ hψ
  obtain ⟨G, hG, -⟩ := exists_annulusAngle (p := p) hq
  obtain ⟨B, hB⟩ := exists_lift_path
    (l.map (continuous_fst : Continuous (Prod.fst : Circle × Icc (-1 : ℝ) 1 → _)))
  obtain ⟨e, he⟩ := Circle.exp_surjective (Φ (annulusMap hf hfτ hq hpq a))
  have hw := winding_eq_of_homotopic Φ hl
    (L := ⟨fun t => ((p * q : ℤ) : ℝ) * B t + G (l t).2, by fun_prop⟩) (L' := .const I e)
    (fun t => by
      show Circle.exp (((p * q : ℤ) : ℝ) * B t + G (l t).2) = Φ (annulusMap hf hfτ hq hpq (l t))
      rw [annulusMap_eq_fromSpace, hΦC]
      exact exp_annulusLift hq hG _ (hB t))
    (fun t => by simp [he])
  simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, Path.source, Path.target, sub_self,
    add_sub_add_right_eq_sub, ← mul_sub, mul_eq_zero, Int.cast_eq_zero] at hw
  have hB1 : B 1 = B 0 := sub_eq_zero.1 (hw.resolve_left (by
    rw [not_or]; exact ⟨hp, by omega⟩))
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  exact homotopic_refl_of_lift (E := ℝ × Icc (-1 : ℝ) 1)
    ⟨fun w => (Circle.exp w.1, w.2), by fun_prop⟩ l ⟨fun t => (B t, (l t).2), by fun_prop⟩
    (fun t => by simp [hB]) (Prod.ext hB1 (by simp))

include hX hψ in
/-- The boundary torus of a cable with `|p| ≥ 2` and `q ≥ 2` is injective on fundamental groups
in the exterior, for every companion with a meridian coordinate. -/
theorem isPi1Injective_boundaryTorus_cableTube [LocallyPathConnectedSpace X] [PreconnectedSpace X]
    (hp : 2 ≤ p.natAbs) :
    IsPi1Injective
      (range
        ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ())) := by
  have hq1 : 1 ≤ q := one_le_two.trans hq
  refine isPi1Injective_range (isEmbedding_boundaryTorus_cableTube hf hfτ hq hpq) fun x l hl => ?_
  obtain ⟨s, hs⟩ := SeamPaths.mem_or_mem (annulusHalf_union hf hfτ hq hpq)
    ((isTube_cableTube hq1 hf hfτ hpq).isTubeFamily.boundaryTorus () x)
  obtain ⟨γ, hγ, hlγ⟩ := exists_path_homotopic_annulusHalf hf hfτ hq hpq hτ hX ψ hψ hp l
    (Path.refl _) (fun _ => hs) hl
  refine hlγ.trans ?_
  have hγ' := ((hlγ.map ⟨_, (isTube_cableTube hq1 hf hfτ hpq).continuous_boundaryTorus⟩).symm).trans
    hl
  obtain ⟨Φ, -, hΦ⟩ := exists_levelExtension hq1 hτ hf hfτ hpq ψ hψ
  obtain ⟨A, hA⟩ := exists_lift_path (γ.map (continuous_fst : Continuous (Prod.fst : Torus → _)))
  have hℓ : Continuous fun t => halfAngle s (lineAngle (p * q) (γ t)) :=
    continuous_halfAngle_comp ((lineAngle _).continuous.comp γ.continuous) hγ
  obtain ⟨e, he⟩ := Circle.exp_surjective x.2
  have hw := winding_eq_of_homotopic Φ hγ'
    (L := ⟨fun t => ((p * q : ℤ) : ℝ) * A t + halfAngle s (lineAngle (p * q) (γ t)),
      (continuous_const.mul A.continuous).add hℓ⟩) (L' := .const I e)
    (fun t => by
      show Circle.exp (((p * q : ℤ) : ℝ) * A t + halfAngle s (lineAngle (p * q) (γ t))) =
        Φ ((isTube_cableTube hq1 hf hfτ hpq).isTubeFamily.boundaryTorus () (γ t))
      rw [hΦ]
      exact exp_lineLift _ s _ (hA t))
    (fun t => by simp [he, hΦ])
  simp only [ContinuousMap.coe_mk, ContinuousMap.const_apply, Path.source, Path.target, sub_self,
    add_sub_add_right_eq_sub, ← mul_sub, mul_eq_zero, Int.cast_eq_zero] at hw
  have hA1 : A 1 = A 0 := sub_eq_zero.1 (hw.resolve_left (by
    rw [not_or]; exact ⟨by omega, by omega⟩))
  exact homotopic_refl_of_lift (E := ℝ × ℝ)
    ⟨fun w => lineHomeo (p * q) (Circle.exp w.1, Circle.exp w.2),
      (lineHomeo (p * q)).continuous.comp (by fun_prop)⟩
    γ ⟨fun t => (A t, halfAngle s (lineAngle (p * q) (γ t))), A.continuous.prodMk hℓ⟩
    (fun t => by
      show lineHomeo (p * q) (Circle.exp (A t),
        Circle.exp (halfAngle s (lineAngle (p * q) (γ t)))) = γ t
      rw [exp_halfAngle, hA]
      exact (lineHomeo (p * q)).apply_symm_apply (γ t))
    (Prod.ext hA1 (by simp))

omit [T2Space X] [CompactSpace X] in
/-- A path of the annulus between two points of one rim is homotopic in the annulus into that
rim. -/
theorem exists_path_in_rim {x y : range (annulusMap hf hfτ hq hpq)} (α : Path x y)
    (hx : |(((annulusHomeomorph hf hfτ hq hpq).symm x).2 : ℝ)| = 1)
    (hxy : ((annulusHomeomorph hf hfτ hq hpq).symm y).2 =
      ((annulusHomeomorph hf hfτ hq hpq).symm x).2) :
    ∃ γ : Path x y, (∀ t, (γ t : knotExterior (cableTube τ p q (one_le_two.trans hq))) ∈
      range ((isTube_cableTube (one_le_two.trans hq) hf hfτ hpq).isTubeFamily.boundaryTorus ())) ∧
      α.Homotopic γ := by
  let φ := annulusHomeomorph hf hfτ hq hpq
  have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
    (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
  let Q₁ : Path (φ.symm x).1 (φ.symm y).1 := (α.map φ.symm.continuous).map continuous_fst
  let Q₂ : Path (φ.symm x).2 (φ.symm y).2 := (Path.refl _).cast rfl hxy
  obtain ⟨K⟩ : ((α.map φ.symm.continuous).map continuous_snd).Homotopic Q₂ :=
    SimplyConnectedSpace.paths_homotopic _ _
  have hP : (α.map φ.symm.continuous).Homotopic (Q₁.prod Q₂) :=
    ⟨(Path.Homotopic.prodHomotopy (Path.Homotopy.refl Q₁) K).cast
      (Path.ext (funext fun _ => rfl)).symm rfl⟩
  refine ⟨((Q₁.prod Q₂).map φ.continuous).cast (φ.apply_symm_apply x).symm
    (φ.apply_symm_apply y).symm, fun t => ?_, ?_⟩
  · show annulusMap hf hfτ hq hpq ((φ.symm (α t)).1, (φ.symm x).2) ∈ _
    rw [annulusMap_eq_fromSpace, fromSpace_mem_boundaryTorus_iff hf hfτ hq hpq]
    show ‖orbitCoord p q (fibrePoint p q _ (bandPoint ((φ.symm x).2 : ℝ) 0)) - 1‖ = 1 / 2
    rw [orbitCoord_fibrePoint p q (one_le_two.trans hq), bandPoint_end hx, add_sub_cancel_left,
      norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hx, Complex.norm_I, one_mul,
      Complex.norm_ofNat]
  · obtain ⟨F⟩ := (hP.map
      (φ : C(Circle × Icc (-1 : ℝ) 1, range (annulusMap hf hfτ hq hpq)))).pathCast
      (φ.apply_symm_apply x).symm (φ.apply_symm_apply y).symm
    exact ⟨F.cast (Path.ext (funext fun t => φ.apply_symm_apply (α t))) rfl⟩

include hX hψ in
/-- The cabling annulus of a cable with `|p| ≥ 2` and `q ≥ 2` is boundary injective, for every
companion with a meridian coordinate. -/
theorem isBoundaryInjective_cablingAnnulus [LocallyPathConnectedSpace X] [PreconnectedSpace X]
    (hp : 2 ≤ p.natAbs) : (cablingAnnulus hf hfτ hq hpq).IsBoundaryInjective := by
  intro x y α β hβ hαβ
  have hq1 : 1 ≤ q := one_le_two.trans hq
  let φ := annulusHomeomorph hf hfτ hq hpq
  let T := (isEmbedding_boundaryTorus_cableTube hf hfτ hq hpq).toHomeomorph
  have hT' : ∀ z,
      (isTube_cableTube hq1 hf hfτ hpq).isTubeFamily.boundaryTorus () (T.symm z) = z.1 :=
    fun z => congrArg Subtype.val (T.apply_symm_apply z)
  have hφ : ∀ z, annulusMap hf hfτ hq hpq (φ.symm z) = z.1 := fun z =>
    congrArg Subtype.val (φ.apply_symm_apply z)
  let β₀ : Path (T.symm ⟨x.1, β.source ▸ hβ 0⟩) (T.symm ⟨y.1, β.target ▸ hβ 1⟩) :=
    { toFun := fun t => T.symm ⟨β t, hβ t⟩
      continuous_toFun := T.symm.continuous.comp (β.continuous.subtype_mk _)
      source' := by simp
      target' := by simp }
  obtain ⟨γ, hγ, hβγ⟩ := exists_path_homotopic_annulusHalf hf hfτ hq hpq hτ hX ψ hψ hp β₀
    ((α.map continuous_subtype_val).cast (hT' _) (hT' _)) (s := false)
    (fun t => ((annulusHalf_inter hf hfτ hq hpq).ge (α t).2).2) (by
      convert hαβ.symm.pathCast (hT' ⟨x.1, β.source ▸ hβ 0⟩) (hT' ⟨y.1, β.target ▸ hβ 1⟩) using 1
      ext t
      exact congrArg Subtype.val (hT' ⟨β t, hβ t⟩))
  obtain ⟨-, hxy⟩ := lineAngle_eq_of_homotopic hf hfτ hq hpq hτ ψ hψ hp γ hγ
    (α.map φ.symm.continuous) ((hT' _).trans (hφ _).symm) ((hT' _).trans (hφ _).symm) (by
      refine (hβγ.map ⟨_, (isTube_cableTube hq1 hf hfτ hpq).continuous_boundaryTorus⟩).symm.trans ?_
      obtain ⟨F⟩ := hαβ.symm.pathCast (hT' ⟨x.1, β.source ▸ hβ 0⟩) (hT' ⟨y.1, β.target ▸ hβ 1⟩)
      exact ⟨F.cast (Path.ext (funext fun t => (hT' ⟨β t, hβ t⟩).symm))
        (Path.ext (funext fun t => (hφ (α t)).symm))⟩)
  -- both ends lie on one rim, and the annulus retracts along its fibres
  refine exists_path_in_rim hf hfτ hq hpq α ?_ hxy.symm
  obtain ⟨v, hv⟩ :
      x.1 ∈ range ((isTube_cableTube hq1 hf hfτ hpq).isTubeFamily.boundaryTorus ()) :=
    β.source ▸ hβ 0
  have hv' := (isEmbedding_fromSpace hf hfτ hq1 hpq).injective
    ((boundaryTorus_eq_fromSpace hf hfτ hq hpq v).symm.trans
      (hv.trans ((hφ x).symm.trans (annulusMap_eq_fromSpace hf hfτ hq hpq (φ.symm x)))))
  rcases eq_or_eq_of_innerTorus_eq hq hpq hv' with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> simp

end Canon.CableSurface

end

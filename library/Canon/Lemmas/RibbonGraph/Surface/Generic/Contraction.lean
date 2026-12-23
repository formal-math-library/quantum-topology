/-
Contractions of the coupons of a path of diagrams.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Shrink
import Canon.Lemmas.RibbonGraph.Surface.Generic.TubeMotion

/-!
# Contracting the coupons

Along a path of diagrams there is a two-parameter family of motions `Φ (σ, l) t`, moving points
only inside a compact subset `Z` of a given open set around the coupons, which for `σ = 1` and
`l → 0` contracts every coupon to a point, keeps it upward for `l > 0`, and makes the height
along the attached ribbons change at a non-zero speed wherever their position depends on `l`:
in a compact set `C` inside `Z`, outside which nothing depends on `l`.

## Main definitions

* `RibbonGraphB.IsCouponContraction`: such families.

## Main statements

* `RibbonGraphB.IsDiagramPath.exists_couponContraction`: they exist.
-/

open Set Function Filter TopologicalSpace
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

/-- Around the product of `[0, 1]` and the square at `z = 0` an open set contains a box. -/
theorem exists_box_subset {A : Set (ℝ × ℝ × ℝ × ℝ)} (hA : IsOpen A)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (t, q.1, q.2, (0 : ℝ)) ∈ A) :
    ∃ η > 0, Icc (-η) (1 + η) ×ˢ shrinkBox η η ⊆ A := by
  set K : Set (ℝ × ℝ × ℝ × ℝ) := (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1, p.2.2, (0 : ℝ))) ''
    (Icc (0 : ℝ) 1 ×ˢ unitSquare) with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image (by fun_prop)
  have hKA : K ⊆ A := by
    rintro _ ⟨p, hp, rfl⟩
    exact h p.1 hp.1 p.2 hp.2
  obtain ⟨δ, hδ, hsub⟩ := hKc.exists_cthickening_subset_open hA hKA
  refine ⟨δ, hδ, fun w hw => hsub ?_⟩
  have hproj : ∀ r ∈ Icc (-δ) (1 + δ), ∃ r' ∈ Icc (0 : ℝ) 1, dist r r' ≤ δ := by
    intro r hr
    refine ⟨max 0 (min 1 r), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
    rw [Real.dist_eq, abs_le]
    rcases le_total r 1 with h1 | h1
    · rcases le_total r 0 with h0 | h0
      · rw [min_eq_right h1, max_eq_left h0]
        exact ⟨by linarith [hr.1], by linarith⟩
      · rw [min_eq_right h1, max_eq_right h0]
        exact ⟨by linarith, by linarith⟩
    · rw [min_eq_left h1, max_eq_right zero_le_one]
      exact ⟨by linarith, by linarith [hr.2]⟩
  obtain ⟨t, ht, ht'⟩ := hproj w.1 hw.1
  obtain ⟨x, hx, hx'⟩ := hproj w.2.1 hw.2.1
  obtain ⟨y, hy, hy'⟩ := hproj w.2.2.1 hw.2.2.1
  refine Metric.mem_cthickening_of_dist_le w (t, x, y, 0) δ K ⟨(t, x, y), ⟨ht, hx, hy⟩, rfl⟩ ?_
  simp only [Prod.dist_eq, max_le_iff]
  exact ⟨ht', hx', hy', by simpa [Real.dist_eq, abs_le] using hw.2.2.2⟩

/-- The height along a contracted leg changes at a non-zero speed unless the contracting factor
vanishes. -/
theorem factor_eq_zero_of_speed_eq_zero {a b dx dy L L' mu x y : ℝ} (hmu : 0 ≤ mu)
    (hlt : mu * |a| * (|dx| + |dy|) < b * |dy|) (hL : 0 ≤ L)
    (hxy : |x - 1 / 2| ≤ |y - 1 / 2|) (hL' : 0 ≤ (y - 1 / 2) * L')
    (h : a * (mu * (L * dx + (x - 1 / 2) * (L' * dy))) + b * ((L + (y - 1 / 2) * L') * dy) = 0) :
    L = 0 := by
  set f := L + (y - 1 / 2) * L' with hf
  have hb : 0 < b := by
    by_contra hb
    nlinarith [mul_nonneg (mul_nonneg hmu (abs_nonneg a)) (add_nonneg (abs_nonneg dx)
      (abs_nonneg dy)), abs_nonneg dy]
  have h1 : |L * dx + (x - 1 / 2) * (L' * dy)| ≤ f * (|dx| + |dy|) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hL]
    have h2 : |x - 1 / 2| * |L'| ≤ (y - 1 / 2) * L' := by
      rw [← abs_of_nonneg hL', abs_mul]
      exact mul_le_mul_of_nonneg_right hxy (abs_nonneg _)
    rw [← mul_assoc, hf]
    nlinarith [mul_nonneg hL' (abs_nonneg dx), mul_nonneg hL (abs_nonneg dy),
      mul_le_mul_of_nonneg_right h2 (abs_nonneg dy)]
  have hf0 : 0 ≤ f := by positivity
  have h3 : b * (f * |dy|) ≤ mu * |a| * (f * (|dx| + |dy|)) := by
    have h4 : b * (f * |dy|) = |b * (f * dy)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg hf0, abs_of_nonneg hb.le]
    rw [h4, eq_neg_of_add_eq_zero_right h, abs_neg, abs_mul, abs_mul, abs_of_nonneg hmu]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (abs_nonneg a) hmu)]
  have : f ≤ 0 := by
    by_contra hpos
    nlinarith [mul_lt_mul_of_pos_left hlt (not_le.1 hpos)]
  linarith

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The motions `Φ (σ, l) t` contract the coupons of the path of diagrams `γ`, `κ` inside `Z`,
depending on `l` only in `C`. -/
structure IsCouponContraction (Γ : RibbonGraphB) (γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ)
    (κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ) (Φ : ℝ × ℝ → ℝ → M × ℝ → M × ℝ)
    (Z C : Set (ℝ × M × ℝ)) : Prop where
  smooth : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))))
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : (ℝ × ℝ) × ℝ × M × ℝ => Φ z.1 z.2.1 z.2.2)
  zero : ∀ l t p, Φ (0, l) t p = p
  isCompact_Z : IsCompact Z
  isCompact_C : IsCompact C
  subset : C ⊆ Z
  eq_of_notMem : ∀ e t p, (t, p) ∉ Z → Φ e t p = p
  mapsTo : ∀ e t p, (t, p) ∈ Z → (t, Φ e t p) ∈ Z
  bijective : ∀ σ l t, 0 < l → Bijective (Φ (σ, l) t) ∧
    ∀ p, 0 < det3 (spaceMapDeriv (Φ (σ, l) t) p (1, 0, 0))
      (spaceMapDeriv (Φ (σ, l) t) p (0, 1, 0)) (spaceMapDeriv (Φ (σ, l) t) p (0, 0, 1))
  upward : ∀ σ l, 0 < l → ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare,
    0 < (spaceDeriv (fun y => Φ (σ, l) t (κ t c y)) q (0, 1)).2.2
  plaque_mem : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, (t, Φ e t (κ t c q)) ∈ C
  plaque_point : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    Φ (1, 0) t (κ t c q) = Φ (1, 0) t (κ t c q')
  strand_notMem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, ∀ s, (t, Φ (1, 1) t (γ t r s)) ∉ C →
    ∀ l, ∀ᶠ y in 𝓝 s, Φ (1, l) t (γ t r y) = Φ (1, 1) t (γ t r y)
  strand_mem : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    (t, Φ (1, 1) t (γ t r s)) ∈ C → ∀ l ∈ Icc (0 : ℝ) 1, (t, Φ (1, l) t (γ t r s)) ∈ C ∧
      (deriv (fun y => (Φ (1, l) t (γ t r y)).2) s = 0 → l = 0 ∧ (s = 0 ∨ s = 1))

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [T2Space M] {Γ : RibbonGraphB}
  {U : Opens M} {γ : ℝ → Fin Γ.ribbons → ℝ → M × ℝ} {κ : ℝ → Fin Γ.coupons → ℝ × ℝ → M × ℝ}

/-- **Contracting the coupons.** A path of diagrams has coupon contractions inside every open
set around its coupons, over the surface at heights in `(0, 1)`. -/
theorem IsDiagramPath.exists_couponContraction (hp : IsDiagramPath Γ U γ κ)
    {N : Set (ℝ × M × ℝ)} (hN : IsOpen N)
    (hκN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, (t, κ t c q) ∈ N) :
    ∃ (Φ : ℝ × ℝ → ℝ → M × ℝ → M × ℝ) (Z C : Set (ℝ × M × ℝ)),
      IsCouponContraction Γ γ κ Φ Z C ∧ Z ⊆ N ∩ univ ×ˢ ((U : Set M) ×ˢ Ioo 0 1) := by
  classical
  set N' : Set (ℝ × M × ℝ) := N ∩ univ ×ˢ ((U : Set M) ×ˢ Ioo 0 1) with hN'
  obtain ⟨T, W, hW, hW0, hT, hT0, hTh, hdet, hloc, hinj, hTN⟩ := exists_tubes hp.plaque_contMDiff
    hp.plaque_immersion hp.plaque_upward hp.plaque_injective
    (hN.inter (isOpen_univ.prod (U.isOpen.prod isOpen_Ioo)))
    fun t ht c q hq => ⟨hκN t ht c q hq, trivial, hp.plaque_mem t ht c q hq⟩
  have hinj' : ∀ c, InjOn (fun w : ℝ × ℝ × ℝ × ℝ => (w.1, T c w)) W := fun c w hw w' hw' h =>
    (hinj c c w hw w' hw' (Prod.mk.inj h).1 (Prod.mk.inj h).2).2
  -- the legs
  let Leg := {p : (Fin Γ.coupons × Bool) × Fin Γ.ribbons × Bool // p.2 ∈ Γ.legs p.1.1 p.1.2}
  have hlegs := fun i : Leg => hp.exists_leg_coordinates hW hW0 hT hT0 hdet hloc hinj' i.2
  choose δ hδ O u hO hu hmemO hOprop huz huy using hlegs
  set Hc : Fin Γ.coupons → ℝ × ℝ × ℝ → ℝ := fun c z => (κ z.1 c z.2).2 with hHc
  have hHs : ∀ c, ContDiff ℝ ∞ (Hc c) := fun c =>
    contMDiff_iff_contDiff.1 (contMDiff_snd.comp (hp.plaque_contMDiff c))
  set Hx : Fin Γ.coupons → ℝ × ℝ × ℝ → ℝ := fun c z => fderiv ℝ (Hc c) z (0, 1, 0) with hHx
  set Hy : Fin Γ.coupons → ℝ × ℝ × ℝ → ℝ := fun c z => fderiv ℝ (Hc c) z (0, 0, 1) with hHy
  have hHxc : ∀ c, Continuous (Hx c) := fun c =>
    ((hHs c).continuous_fderiv (by simp)).clm_apply continuous_const
  have hHyc : ∀ c, Continuous (Hy c) := fun c =>
    ((hHs c).continuous_fderiv (by simp)).clm_apply continuous_const
  -- the parts of the ribbons that the tubes avoid
  set Far : Fin Γ.coupons → Fin Γ.ribbons → Set ℝ := fun c r =>
    Icc (0 : ℝ) 1 ∩ ⋂ i : {i : Leg // i.1.1.1 = c ∧ i.1.2.1 = r},
      {s | δ i.1 ≤ |s - level i.1.1.2.2|} with hFar
  have hFarc : ∀ c r, IsCompact (Far c r) := fun c r => isCompact_Icc.inter_right
    (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))
  set Avoid : Fin Γ.coupons → Fin Γ.ribbons → Set (ℝ × M × ℝ) := fun c r =>
    (fun p : ℝ × ℝ => (p.1, γ p.1 r p.2)) '' (Icc 0 1 ×ˢ Far c r) with hAvoid
  have hAvc : ∀ c r, IsClosed (Avoid c r) := fun c r =>
    ((isCompact_Icc.prod (hFarc c r)).image
      (continuous_fst.prodMk (hp.strand_contMDiff r).continuous)).isClosed
  set A : Set (ℝ × ℝ × ℝ × ℝ) := W ∩ ⋂ c, (W ∩ (fun w => (w.1, T c w)) ⁻¹' (⋃ r, Avoid c r)ᶜ) ∩
    {w | 0 < Hy c (w.1, w.2.1, w.2.2.1)} with hA
  have hAo : IsOpen A := hW.inter (isOpen_iInter_of_finite fun c =>
    ((continuous_fst.continuousOn.prodMk (hT c).continuousOn).isOpen_inter_preimage hW
      (isClosed_iUnion_of_finite (hAvc c)).isOpen_compl).inter
        (isOpen_lt continuous_const ((hHyc c).comp (by fun_prop))))
  have hA0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (t, q.1, q.2, (0 : ℝ)) ∈ A := by
    intro t ht q hq
    refine ⟨hW0 t ht q hq, mem_iInter.2 fun c => ⟨⟨hW0 t ht q hq, ?_⟩, ?_⟩⟩
    · simp only [mem_preimage, mem_compl_iff, mem_iUnion, hAvoid, mem_image, not_exists]
      rintro r ⟨t', s⟩ ⟨⟨-, hs, hfar⟩, he⟩
      obtain rfl : t' = t := congrArg Prod.fst he
      have h2 : γ t' r s = κ t' c q := (congrArg Prod.snd he).trans (hT0 c t' q.1 q.2)
      obtain ⟨e, top, hleg, hse, -⟩ := hp.strand_plaque t' ht r c s hs q hq h2
      have := mem_iInter.1 hfar ⟨⟨((c, top), (r, e)), hleg⟩, rfl, rfl⟩
      simp only [mem_ofPred_eq, hse, sub_self, abs_zero] at this
      exact absurd this (not_le.2 (hδ _))
    · show 0 < Hy c (t, q.1, q.2)
      have := hp.plaque_upward t ht c q hq
      rwa [show (spaceDeriv (κ t c) q (0, 1)).2.2 = Hy c (t, q.1, q.2) from
        congrArg (fun L => L (0, 1)) (HasFDerivAt.comp (f := fun y : ℝ × ℝ => ((t, y) : ℝ × ℝ × ℝ))
          q ((hHs c).differentiable (by simp) _).hasFDerivAt
          (hasFDerivAt_prodMk_right t q)).fderiv] at this
  obtain ⟨η, hη, hbox⟩ := exists_box_subset hAo hA0
  -- the domains of the legs
  set D : Leg → Set (ℝ × ℝ) := fun i =>
    Icc (0 : ℝ) 1 ×ˢ (Icc 0 1 ∩ Metric.closedBall (level i.1.2.2) (δ i)) with hD
  have hDc : ∀ i, IsCompact (D i) := fun i =>
    isCompact_Icc.prod (isCompact_Icc.inter_right Metric.isClosed_closedBall)
  have hDO : ∀ i, D i ⊆ O i := fun i p hp' =>
    hmemO i p.1 hp'.1 p.2 (by simpa [Real.dist_eq] using hp'.2.2)
  have hDend : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, (t, s) ∈ D i →
      (u i (t, s)).2.1 ∈ Icc (0 : ℝ) 1 → s = level i.1.2.2 := by
    intro i t ht s hs hD' hy
    by_contra hne
    exact huy i t ht s hs (by simpa [Real.dist_eq] using hD'.2.2) hne hy
  obtain ⟨a, haprop, ha⟩ : ∃ a : ℝ, (∀ i, ∀ p ∈ D i,
      1 / 2 + a < |(u i p).2.1 - 1 / 2| ∨ 2 * (u i p).2.2 ^ 2 < η ^ 2) ∧ a ∈ Ioo 0 (η / 2) := by
    have h0 : ∀ i, ∀ᶠ a in 𝓝 (0 : ℝ), ∀ p ∈ D i,
        1 / 2 + a < |(u i p).2.1 - 1 / 2| ∨ 2 * (u i p).2.2 ^ 2 < η ^ 2 := by
      intro i
      refine (hDc i).eventually_forall_of_forall_eventually fun p hp' => ?_
      have hc : ContinuousAt (fun z : ℝ × ℝ × ℝ => u i z.2) (0, p) :=
        ((hu i).continuousOn.continuousAt ((hO i).mem_nhds (hDO i hp'))).comp'
          continuous_snd.continuousAt
      by_cases hy : (u i p).2.1 ∈ Icc (0 : ℝ) 1
      · have hs := hDend i p.1 hp'.1 p.2 hp'.2.1 hp' hy
        have hz : (u i p).2.2 = 0 := by
          rw [show p = (p.1, level i.1.2.2) from Prod.ext rfl hs]
          exact huz i p.1 hp'.1
        refine Eventually.mono ?_ fun z h => Or.inr h
        exact (continuousAt_const.mul (hc.snd.snd.pow 2)).eventually_lt continuousAt_const
          (show 2 * (u i p).2.2 ^ 2 < η ^ 2 by rw [hz]; nlinarith)
      · refine Eventually.mono ?_ fun z h => Or.inl h
        refine (continuousAt_const.add continuousAt_fst).eventually_lt
          ((hc.snd.fst.sub continuousAt_const).abs) ?_
        show 1 / 2 + 0 < |(u i p).2.1 - 1 / 2|
        rcases not_and_or.1 hy with h | h
        · rw [abs_of_neg (by linarith [not_le.1 h])]
          linarith [not_le.1 h]
        · rw [abs_of_pos (by linarith [not_le.1 h])]
          linarith [not_le.1 h]
    exact (((eventually_all.2 h0).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT (half_pos hη))).exists
  have ha0 : 0 < a := ha.1
  have hboxA : Icc (-η) (1 + η) ×ˢ shrinkBox η (2 * a) ⊆ A :=
    (prod_mono subset_rfl (prod_mono subset_rfl (prod_mono
      (Icc_subset_Icc (by linarith [ha.2]) (by linarith [ha.2])) subset_rfl))).trans hbox
  obtain ⟨m, hmprop, hm⟩ : ∃ m : ℝ, (∀ i : Leg, ∀ z ∈ D i ×ˢ (Icc 0 1 ×ˢ Icc (-η) (1 + η)),
      m * |Hx i.1.1.1 (z.1.1, z.2)| *
          (|(fderiv ℝ (u i) z.1 (0, 1)).1| + |(fderiv ℝ (u i) z.1 (0, 1)).2.1|) <
        Hy i.1.1.1 (z.1.1, z.2) * |(fderiv ℝ (u i) z.1 (0, 1)).2.1|) ∧ m ∈ Ioo (0 : ℝ) 1 := by
    have h0 : ∀ i : Leg, ∀ᶠ m in 𝓝 (0 : ℝ), ∀ z ∈ D i ×ˢ (Icc 0 1 ×ˢ Icc (-η) (1 + η)),
        m * |Hx i.1.1.1 (z.1.1, z.2)| *
            (|(fderiv ℝ (u i) z.1 (0, 1)).1| + |(fderiv ℝ (u i) z.1 (0, 1)).2.1|) <
          Hy i.1.1.1 (z.1.1, z.2) * |(fderiv ℝ (u i) z.1 (0, 1)).2.1| := by
      intro i
      refine ((hDc i).prod
        (isCompact_Icc.prod isCompact_Icc)).eventually_forall_of_forall_eventually
        fun z hz => ?_
      have hf : ContinuousAt (fderiv ℝ (u i)) z.1 :=
        ((hu i).continuousOn_fderiv_of_isOpen (hO i) (by simp)).continuousAt
          ((hO i).mem_nhds (hDO i hz.1))
      have h1 : ContinuousAt (fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ => fderiv ℝ (u i) w.2.1 (0, 1)) (0, z) :=
        (ContinuousAt.comp (f := fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ => w.2.1) (x := ((0 : ℝ), z)) hf
          (by fun_prop)).clm_apply continuousAt_const
      have h2 : ∀ {F : ℝ × ℝ × ℝ → ℝ}, Continuous F →
          ContinuousAt (fun w : ℝ × (ℝ × ℝ) × ℝ × ℝ => F (w.2.1.1, w.2.2)) (0, z) := fun hF =>
        (hF.comp (by fun_prop)).continuousAt
      refine ((continuousAt_fst.mul (h2 (hHxc i.1.1.1)).abs).mul
        (h1.fst.abs.add h1.snd.fst.abs)).eventually_lt
        ((h2 (hHyc i.1.1.1)).mul h1.snd.fst.abs) ?_
      simp only [Pi.mul_apply, Pi.add_apply, zero_mul]
      refine mul_pos ?_ (abs_pos.2 ((hOprop i z.1 (hDO i hz.1)).2.2.2))
      have hmem : (z.1.1, z.2.1, z.2.2, (0 : ℝ)) ∈ Icc (-η) (1 + η) ×ˢ shrinkBox η η :=
        ⟨⟨by linarith [hz.1.1.1], by linarith [hz.1.1.2]⟩,
          ⟨by linarith [hz.2.1.1], by linarith [hz.2.1.2]⟩, hz.2.2, by constructor <;> linarith⟩
      exact (mem_iInter.1 (hbox hmem).2 i.1.1.1).2
    exact (((eventually_all.2 h0).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT zero_lt_one)).exists
  -- the parameters
  set ρ : ℝ → ℝ := fun t => 1 - outsideWeight 0 η t with hρ
  set lam : ℝ × ℝ → ℝ → ℝ := fun e t =>
    1 - ρ t * Real.smoothTransition e.1 * (1 - Real.smoothTransition e.2) with hlam
  set mu : ℝ × ℝ → ℝ → ℝ := fun e t => 1 - ρ t * Real.smoothTransition e.1 * (1 - m) with hmu
  have hρI : ∀ t, ρ t ∈ Icc (0 : ℝ) 1 := fun t => by
    obtain ⟨h1, h2⟩ := outsideWeight_mem_Icc (d := 0) hη le_rfl t
    exact ⟨sub_nonneg.2 h2, sub_le_self _ h1⟩
  have hρσ : ∀ e : ℝ × ℝ, ∀ t, ρ t * Real.smoothTransition e.1 ∈ Icc (0 : ℝ) 1 := fun e t =>
    ⟨mul_nonneg (hρI t).1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ (hρI t).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have hlamI : ∀ e t, lam e t ∈ Icc (Real.smoothTransition e.2) 1 := fun e t => by
    obtain ⟨h1, h2⟩ := hρσ e t
    have h3 := Real.smoothTransition.nonneg e.2
    have h4 := Real.smoothTransition.le_one e.2
    simp only [hlam]
    constructor <;> nlinarith
  have hmuI : ∀ e t, mu e t ∈ Icc m 1 := fun e t => by
    obtain ⟨h1, h2⟩ := hρσ e t
    simp only [hmu]
    constructor <;> nlinarith [hm.1, hm.2]
  have hlam01 : ∀ e t, lam e t ∈ Icc (0 : ℝ) 1 := fun e t =>
    ⟨(Real.smoothTransition.nonneg _).trans (hlamI e t).1, (hlamI e t).2⟩
  have hmu01 : ∀ e t, mu e t ∈ Icc (0 : ℝ) 1 := fun e t =>
    ⟨hm.1.le.trans (hmuI e t).1, (hmuI e t).2⟩
  set k : ℝ × ℝ → ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun e t v => shrinkMap η a (lam e t) (mu e t) v with hk
  have hks : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ × ℝ => k z.1 z.2.1 z.2.2 := by
    have h1 := contDiff_outsideWeight 0 η
    have h2 : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    have h3 : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × ℝ × ℝ × ℝ × ℝ =>
        ((lam z.1 z.2.1, mu z.1 z.2.1), z.2.2) := by
      simp only [hlam, hmu, hρ]
      fun_prop
    exact (contDiff_shrinkMap η a).comp h3
  set Zb : Set (ℝ × ℝ × ℝ × ℝ) := Icc (-η) (1 + η) ×ˢ shrinkBox η (2 * a) with hZb
  set Cb : Set (ℝ × ℝ × ℝ × ℝ) := Icc (-η) (1 + η) ×ˢ shrinkBox η a with hCb
  have hZW : Zb ⊆ W := fun w hw => (hboxA hw).1
  have hCZ : Cb ⊆ Zb := prod_mono subset_rfl (prod_mono subset_rfl (prod_mono
    (Icc_subset_Icc (by linarith) (by linarith)) subset_rfl))
  have hbc : ∀ b, IsCompact (Icc (-η) (1 + η) ×ˢ shrinkBox η b) := fun b =>
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hid : ∀ e t v, (t, v) ∉ Zb → k e t v = v := by
    intro e t v hv
    by_cases ht : t ∈ Icc (-η) (1 + η)
    · exact shrinkMap_of_notMem hη ha0 fun h => hv ⟨ht, h⟩
    · have h0 : ρ t = 0 := sub_eq_zero.2 (outsideWeight_eq_one hη le_rfl
        fun h => ht (by simpa using Ioo_subset_Icc_self h)).symm
      simp only [hk, hlam, hmu, h0, zero_mul, sub_zero, shrinkMap_one_one]
  have hkbox : ∀ e t v b, v ∈ shrinkBox η b → k e t v ∈ shrinkBox η b := fun e t v b hv =>
    shrinkMap_mem_box hη ha0 (hlam01 e t) (hmu01 e t) hv
  obtain ⟨Φ, hΦs, happ, hout, hbij⟩ := exists_tube_motion hW hT hdet hloc hinj k hks
    (hbc (2 * a)) hZW hid fun e t v hv => ⟨hv.1, hkbox e t v _ hv.2⟩
  set Z : Set (ℝ × M × ℝ) := ⋃ c, (fun w => (w.1, T c w)) '' Zb with hZ
  set C : Set (ℝ × M × ℝ) := ⋃ c, (fun w => (w.1, T c w)) '' Cb with hC
  have hcompact : ∀ S ⊆ W, IsCompact S →
      IsCompact (⋃ c, (fun w => (w.1, T c w)) '' S) := fun S hS hSc => isCompact_iUnion fun c =>
    hSc.image_of_continuousOn (continuous_fst.continuousOn.prodMk ((hT c).continuousOn.mono hS))
  have happ' : ∀ e t c v, (t, v) ∈ W → Φ e t (T c (t, v)) = T c (t, k e t v) :=
    fun e t c v hv => happ e c (t, v) hv
  have houtZ : ∀ e t p, (t, p) ∉ Z → Φ e t p = p := fun e t p hp' =>
    hout e t p fun c w hw he => hp' (mem_iUnion.2 ⟨c, w, hw, he⟩)
  -- membership in the inner set
  have hCmem : ∀ e t p, (t, p) ∈ C → (t, Φ e t p) ∈ C := by
    intro e t p hp'
    obtain ⟨c, ⟨t', v⟩, hw, he⟩ := mem_iUnion.1 hp'
    obtain rfl : t' = t := congrArg Prod.fst he
    obtain rfl : T c (t', v) = p := congrArg Prod.snd he
    rw [happ' e t' c v (hZW (hCZ hw))]
    exact mem_iUnion.2 ⟨c, (t', k e t' v), ⟨hw.1, hkbox e t' v a hw.2⟩, rfl⟩
  have hone : ∀ t ∈ Icc (0 : ℝ) 1, ρ t = 1 := fun t ht => by
    simp only [hρ]
    rw [outsideWeight_eq_zero hη (by simpa using ht), sub_zero]
  have hk1 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ l v,
      k (1, l) t v = shrinkMap η a (Real.smoothTransition l) m v := by
    intro t ht l v
    simp only [hk, hlam, hmu, hone t ht, Real.smoothTransition.one, one_mul, sub_sub_cancel]
  have hnotC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, (t, p) ∉ C →
      (∀ l, Φ (1, l) t p = Φ (1, 1) t p) ∧ (t, Φ (1, 1) t p) ∉ C := by
    intro t ht p hp'
    by_cases hT' : ∃ c v, (t, v) ∈ W ∧ T c (t, v) = p
    · obtain ⟨c, v, hv, rfl⟩ := hT'
      have hvb : v ∉ shrinkBox η a := fun h =>
        hp' (mem_iUnion.2 ⟨c, (t, v), ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, h⟩, rfl⟩)
      have hkey := fun l => shrinkMap_eq_of_notMem (lam := l) (mu := m) hη ha0 hvb
      refine ⟨fun l => ?_, fun hmem => ?_⟩
      · rw [happ' _ t c v hv, happ' _ t c v hv, hk1 t ht, hk1 t ht, (hkey _).1,
          Real.smoothTransition.one]
      · obtain ⟨c', ⟨t', v'⟩, hw, he⟩ := mem_iUnion.1 hmem
        obtain rfl : t' = t := congrArg Prod.fst he
        have hkW : (t', k (1, 1) t' v) ∈ W := by
          by_cases hvZ : (t', v) ∈ Zb
          · exact hZW ⟨hvZ.1, hkbox _ t' v _ hvZ.2⟩
          · rwa [hid _ t' v hvZ]
        have h1 := hinj c' c (t', v') (hZW (hCZ hw)) _ hkW rfl
          ((congrArg Prod.snd he).trans (happ' (1, 1) t' c v hv))
        refine (hkey 1).2 ?_
        have h2 : v' = k (1, 1) t' v := congrArg Prod.snd h1.2
        rw [hk1 t' ht, Real.smoothTransition.one] at h2
        exact h2 ▸ hw.2
    · push Not at hT'
      have hid' : ∀ e, Φ e t p = p := fun e => hout e t p fun c w hw he => by
        obtain ⟨t', v⟩ := w
        obtain rfl : t' = t := congrArg Prod.fst he
        exact hT' c v (hZW hw) (congrArg Prod.snd he)
      exact ⟨fun l => (hid' _).trans (hid' _).symm, by rwa [hid']⟩
  refine ⟨Φ, Z, C, ⟨hΦs, fun l t p => ?_, hcompact Zb hZW (hbc _),
    hcompact Cb (hCZ.trans hZW) (hbc a), iUnion_mono fun c => image_mono hCZ, houtZ,
    fun e t p hp' => ?_, fun σ l t hl => ?_, fun σ l hl t ht c q hq => ?_,
    fun e t ht c q hq => ?_, fun t ht c q hq q' hq' => ?_, fun t ht r s hs l => ?_,
    fun t ht r s hs hC' l hl => ?_⟩, ?_⟩
  · by_cases hp' : (t, p) ∈ Z
    · obtain ⟨c, ⟨t', v⟩, hw, he⟩ := mem_iUnion.1 hp'
      obtain rfl : t' = t := congrArg Prod.fst he
      obtain rfl : T c (t', v) = p := congrArg Prod.snd he
      rw [happ' _ t' c v (hZW hw)]
      simp only [hk, hlam, hmu, Real.smoothTransition.zero, mul_zero, zero_mul, sub_zero,
        shrinkMap_one_one]
    · exact houtZ _ t p hp'
  · obtain ⟨c, ⟨t', v⟩, hw, he⟩ := mem_iUnion.1 hp'
    obtain rfl : t' = t := congrArg Prod.fst he
    obtain rfl : T c (t', v) = p := congrArg Prod.snd he
    rw [happ' e t' c v (hZW hw)]
    exact mem_iUnion.2 ⟨c, (t', k e t' v), ⟨hw.1, hkbox e t' v _ hw.2⟩, rfl⟩
  · have hl' : lam (σ, l) t ∈ Ioc (0 : ℝ) 1 :=
      ⟨(Real.smoothTransition.pos_of_pos hl).trans_le (hlamI (σ, l) t).1, (hlamI _ t).2⟩
    have hm' : mu (σ, l) t ∈ Ioc (0 : ℝ) 1 := ⟨hm.1.trans_le (hmuI _ t).1, (hmuI _ t).2⟩
    exact hbij (σ, l) t (bijective_shrinkMap hη ha0 hl' hm')
      (det3_fderiv_shrinkMap_pos hη ha0 hl' hm')
  · obtain ⟨x, y⟩ := q
    set L := lam (σ, l) t with hL
    set X := 1 / 2 + (x - 1 / 2) * (mu (σ, l) t * L) with hX
    have hL0 : 0 < L := (Real.smoothTransition.pos_of_pos hl).trans_le (hlamI (σ, l) t).1
    have hform : ∀ r ∈ Icc (0 : ℝ) 1,
        (Φ (σ, l) t (κ t c (x, r))).2 = Hc c (t, X, 1 / 2 + (r - 1 / 2) * L) := by
      intro r hr
      have hmem : (t, x, r, (0 : ℝ)) ∈ W := hW0 t ht (x, r) ⟨hq.1, hr⟩
      rw [← hT0 c t x r, happ' (σ, l) t c (x, r, 0) hmem, hTh]
      simp only [hk]
      rw [shrinkMap_of_mem hη ha0 (hlam01 _ t) (hmu01 _ t) hq.1 (by simp [sq_nonneg])]
      have e1 : outsideWeight a a r = 0 :=
        outsideWeight_eq_zero ha0 ⟨by linarith [hr.1], by linarith [hr.2]⟩
      have e2 : shrinkFactor a L r = L := by
        rw [shrinkFactor, outsideWeight_eq_zero ha0 (by simpa using hr), mul_zero, add_zero]
      simp only [e1, e2, mul_zero, add_zero, ← hL, ← hX, hHc]
    have hXY : (X, 1 / 2 + (y - 1 / 2) * L) ∈ unitSquare := by
      have hL1 : L ∈ Icc (0 : ℝ) 1 := hlam01 _ t
      have hmL : mu (σ, l) t * L ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg (hmu01 _ t).1 hL1.1, mul_le_one₀ (hmu01 _ t).2 hL1.1 hL1.2⟩
      exact ⟨by simpa [hX] using scale_mem_Icc (b := 0) (by simpa using hq.1) hmL,
        by simpa using scale_mem_Icc (b := 0) (by simpa using hq.2) hL1⟩
    have hsm : Differentiable ℝ fun z : ℝ × ℝ => (Φ (σ, l) t (κ t c z)).2 := by
      refine fun z => mdifferentiableAt_iff_differentiableAt.1 ((((contMDiff_snd.comp hΦs).comp
        ((contMDiff_const (c := ((σ, l) : ℝ × ℝ))).prodMk ((contMDiff_const (c := t)).prodMk
          ((hp.plaque_contMDiff c).comp
            (contDiff_const.prodMk contDiff_id).contMDiff)))).mdifferentiableAt (by simp)))
    have hd1 : HasDerivAt (fun r => (Φ (σ, l) t (κ t c (x, r))).2)
        ((spaceDeriv (fun z => Φ (σ, l) t (κ t c z)) (x, y) (0, 1)).2.2) y :=
      (hsm (x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    have hd2 : HasDerivAt (fun r => Hc c (t, X, 1 / 2 + (r - 1 / 2) * L))
        (Hy c (t, X, 1 / 2 + (y - 1 / 2) * L) * L) y := by
      have h1 : HasDerivAt (fun r : ℝ => (t, X, 1 / 2 + (r - 1 / 2) * L))
          ((0, 0, 1 * L) : ℝ × ℝ × ℝ) y :=
        (hasDerivAt_const y t).prodMk ((hasDerivAt_const y X).prodMk
          ((((hasDerivAt_id y).sub_const (1 / 2 : ℝ)).mul_const L).const_add (1 / 2 : ℝ)))
      refine (((hHs c).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt y h1).congr_deriv ?_
      rw [hHy, show ((0, 0, 1 * L) : ℝ × ℝ × ℝ) = L • ((0, 0, 1) : ℝ × ℝ × ℝ) by simp, map_smul,
        smul_eq_mul, mul_comm]
    rw [(uniqueDiffOn_Icc (zero_lt_one (α := ℝ)) y hq.2).eq_deriv (Icc (0 : ℝ) 1)
      hd1.hasDerivWithinAt (hd2.hasDerivWithinAt.congr hform (hform y hq.2))]
    refine mul_pos ?_ hL0
    exact (mem_iInter.1 (hA0 t ht _ hXY).2 c).2
  · refine hCmem e t _ (mem_iUnion.2 ⟨c, (t, q.1, q.2, 0),
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩,
      ⟨by linarith, by linarith⟩⟩, ?_⟩)
    show (t, T c (t, q.1, q.2, 0)) = (t, κ t c q)
    rw [hT0]
  · have key : ∀ q ∈ unitSquare, Φ (1, 0) t (κ t c q) = T c (t, 1 / 2, 1 / 2, 0) := by
      rintro ⟨x, y⟩ hq
      rw [← hT0 c t x y, happ' (1, 0) t c (x, y, 0) (hW0 t ht (x, y) hq), hk1 t ht,
        Real.smoothTransition.zero, shrinkMap_of_mem hη ha0 ⟨le_rfl, zero_le_one⟩
          ⟨hm.1.le, hm.2.le⟩ hq.1 (by simp [sq_nonneg]),
        shrinkFactor, outsideWeight_eq_zero (d := 0) ha0 (by simpa using hq.2)]
      simp
    rw [key q hq, key q' hq']
  · have hnot : (t, γ t r s) ∉ C := fun h => hs (hCmem _ t _ h)
    have hc : Continuous fun y => (t, γ t r y) :=
      continuous_const.prodMk ((hp.strand_contMDiff r).continuous.comp (Continuous.prodMk_right t))
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      ((hcompact Cb (hCZ.trans hZW) (hbc a)).isClosed.isOpen_compl.mem_nhds hnot)] with y hy
    exact (hnotC t ht _ hy).1 l
  · have horig : (t, γ t r s) ∈ C := by
      by_contra h
      exact (hnotC t ht _ h).2 hC'
    refine ⟨hCmem _ t _ horig, fun h0 => ?_⟩
    obtain ⟨c, ⟨t', v⟩, hw, he⟩ := mem_iUnion.1 horig
    obtain rfl : t' = t := congrArg Prod.fst he
    have hTv : T c (t', v) = γ t' r s := congrArg Prod.snd he
    have hwA := hboxA (hCZ hw)
    -- the point is on a leg of the coupon, near its end
    obtain ⟨i, hic, hir, hsd⟩ : ∃ i : Leg, i.1.1.1 = c ∧ i.1.2.1 = r ∧
        |s - level i.1.2.2| < δ i := by
      by_contra h
      push Not at h
      refine (mem_iInter.1 hwA.2 c).1.2 (mem_iUnion.2 ⟨r, (t', s), ⟨ht, hs, ?_⟩, ?_⟩)
      · exact mem_iInter.2 fun i => h i.1 i.2.1 i.2.2
      · show (t', γ t' r s) = (t', T c (t', v))
        rw [hTv]
    subst hic hir
    have hD' : (t', s) ∈ D i := ⟨ht, hs, by simpa [Real.dist_eq] using hsd.le⟩
    have hsO : (t', s) ∈ O i := hDO i hD'
    obtain ⟨huW, huT, hux, -⟩ := hOprop i _ hsO
    obtain rfl : v = u i (t', s) :=
      congrArg Prod.snd (hinj _ _ _ hwA.1 _ huW rfl (hTv.trans huT.symm)).2
    set x := (u i (t', s)).1 with hxdef
    set y := (u i (t', s)).2.1 with hydef
    have hy : y ∈ Icc (-a) (1 + a) := hw.2.2.1
    have hz : 2 * (u i (t', s)).2.2 ^ 2 < η ^ 2 :=
      (haprop i _ hD').resolve_left fun h => by
        have : |y - 1 / 2| ≤ 1 / 2 + a := abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
        linarith
    set lm := Real.smoothTransition l with hlm
    have hlm01 : lm ∈ Icc (0 : ℝ) 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    set dx := (fderiv ℝ (u i) (t', s) (0, 1)).1 with hdx
    set dy := (fderiv ℝ (u i) (t', s) (0, 1)).2.1 with hdy
    set Mf : ℝ → ℝ := fun r => m + (1 - m) * outsideWeight a a r with hMf
    set F : ℝ → ℝ := shrinkFactor a lm with hF
    -- the height near the point
    have hev : (fun r => (Φ (1, l) t' (γ t' i.1.2.1 r)).2) =ᶠ[𝓝 s] fun r =>
        Hc i.1.1.1 (t', 1 / 2 + ((u i (t', r)).1 - 1 / 2) *
            (Mf (u i (t', r)).2.1 * F (u i (t', r)).2.1),
          1 / 2 + ((u i (t', r)).2.1 - 1 / 2) * F (u i (t', r)).2.1) := by
      have h1 : ∀ᶠ r in 𝓝 s, (t', r) ∈ O i :=
        (Continuous.prodMk_right t').continuousAt.preimage_mem_nhds ((hO i).mem_nhds hsO)
      have h2 : ∀ᶠ r in 𝓝 s, 2 * (u i (t', r)).2.2 ^ 2 < η ^ 2 :=
        (continuousAt_const.mul (((((hu i).continuousOn.continuousAt ((hO i).mem_nhds hsO)).comp'
          (Continuous.prodMk_right t').continuousAt)).snd.snd.pow 2)).eventually_lt
          continuousAt_const hz
      filter_upwards [h1, h2] with r hr hr'
      obtain ⟨hrW, hrT, hrx, -⟩ := hOprop i _ hr
      rw [← hrT, happ' (1, l) t' _ _ hrW, hTh, hk1 t' ht,
        shrinkMap_of_mem hη ha0 hlm01 ⟨hm.1.le, hm.2.le⟩ (Ioo_subset_Icc_self hrx) hr'.le]
    -- its derivative
    have hud : HasDerivAt (fun r => u i (t', r)) (fderiv ℝ (u i) (t', s) (0, 1)) s :=
      (((hu i).contDiffAt ((hO i).mem_nhds hsO)).differentiableAt (by simp)).hasFDerivAt
        |>.comp_hasDerivAt s ((hasDerivAt_const s t').prodMk (hasDerivAt_id s))
    have hxd : HasDerivAt (fun r => (u i (t', r)).1) dx s :=
      hud.fst
    have hyd : HasDerivAt (fun r => (u i (t', r)).2.1) dy s :=
      hud.snd.fst
    have hS0 : HasDerivAt (outsideWeight a a) 0 y := by
      have hmin : IsLocalMin (outsideWeight a a) y := Filter.Eventually.of_forall fun r => by
        rw [outsideWeight_eq_zero ha0 hy]
        exact (outsideWeight_mem_Icc ha0 ha0.le r).1
      rw [← hmin.deriv_eq_zero]
      exact ((contDiff_outsideWeight a a).differentiable (by simp) y).hasDerivAt
    have hMd : HasDerivAt (fun r => Mf (u i (t', r)).2.1) 0 s := by
      have hM0 : HasDerivAt Mf 0 y := ((hS0.const_mul (1 - m)).const_add m).congr_deriv (by simp)
      exact (hM0.comp s hyd).congr_deriv (zero_mul dy)
    have hMy : Mf y = m := by simp [hMf, outsideWeight_eq_zero ha0 hy]
    have hFd : HasDerivAt (fun r => F (u i (t', r)).2.1) (deriv F y * dy) s := by
      have : ContDiff ℝ ∞ F := contDiff_const.add
        (contDiff_const.mul (contDiff_outsideWeight 0 a))
      have hF0 : HasDerivAt F (deriv F y) y := (this.differentiable (by simp) y).hasDerivAt
      exact HasDerivAt.comp (h₂ := F) (h := fun r => (u i (t', r)).2.1) s hF0 hyd
    have hXd := ((hxd.sub_const (1 / 2 : ℝ)).mul (hMd.mul hFd)).const_add (1 / 2 : ℝ)
    have hYd := ((hyd.sub_const (1 / 2 : ℝ)).mul hFd).const_add (1 / 2 : ℝ)
    set P := (t', 1 / 2 + (x - 1 / 2) * (Mf y * F y), 1 / 2 + (y - 1 / 2) * F y) with hP
    have htot := (((hHs i.1.1.1).differentiable (by simp) P).hasFDerivAt).comp_hasDerivAt s
      ((hasDerivAt_const s t').prodMk (hXd.prodMk hYd))
    have hlin : ∀ A B : ℝ, fderiv ℝ (Hc i.1.1.1) P (0, A, B) =
        Hx i.1.1.1 P * A + Hy i.1.1.1 P * B := by
      intro A B
      rw [hHx, hHy, show ((0, A, B) : ℝ × ℝ × ℝ) = A • ((0, 1, 0) : ℝ × ℝ × ℝ) +
        B • ((0, 0, 1) : ℝ × ℝ × ℝ) by simp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [hev.deriv_eq] at h0
    replace h0 := htot.deriv.symm.trans h0
    simp only [hlin, Pi.mul_apply, ← hxdef, ← hydef, hMy] at h0
    -- so the factor vanishes
    have hFI := shrinkFactor_mem_Icc ha0 hlm01 y
    have hy' : y ∉ Ioo (0 : ℝ) 1 := by
      intro hy'
      have hse := hDend i t' ht s hs hD' (Ioo_subset_Icc_self hy')
      obtain ⟨x', hx', hpos, -⟩ := hp.leg t' ht i.1.1.1 i.1.1.2 i.1.2 i.2
      have hw' : (t', x', level i.1.1.2, (0 : ℝ)) ∈ W := hW0 t' ht (x', level i.1.1.2)
        ⟨Ioo_subset_Icc_self hx', by cases i.1.1.2 <;> simp [level]⟩
      have heq := (hinj _ _ _ huW _ hw' rfl (huT.trans (by
        show γ t' i.1.2.1 s = _
        rw [hse, hT0]
        exact hpos))).2
      have hyl : y = level i.1.1.2 := congrArg (fun w : ℝ × ℝ × ℝ × ℝ => w.2.2.1) heq
      rw [hyl] at hy'
      generalize i.1.1.2 = top at hy'
      cases top <;> simp [level] at hy'
    have hzero : F y = 0 := by
      refine factor_eq_zero_of_speed_eq_zero (x := x) hm.1.le
        (hmprop i ((t', s), (P.2.1, P.2.2)) ⟨hD', ?_, ?_⟩) (hlm01.1.trans hFI.1) ?_
        (mul_deriv_shrinkFactor_nonneg ha0 hlm01.2 y) (Eq.trans ?_ h0)
      · have hfac := fstFactor_mem_Icc ha0 hlm01 (show m ∈ Icc (0 : ℝ) 1 from ⟨hm.1.le, hm.2.le⟩) y
        simpa [hP, hMf, hF] using scale_mem_Icc (b := 0)
          (by simpa using Ioo_subset_Icc_self hux) hfac
      · exact scale_mem_Icc ⟨by linarith [hy.1, ha.2], by linarith [hy.2, ha.2]⟩
          ⟨hlm01.1.trans hFI.1, hFI.2⟩
      · have hx1 := hux.1
        have hx2 := hux.2
        rcases not_and_or.1 hy' with h | h
        · rw [abs_le, abs_of_nonpos (by linarith [not_lt.1 h] : y - 1 / 2 ≤ 0)]
          constructor <;> linarith [not_lt.1 h]
        · rw [abs_le, abs_of_nonneg (by linarith [not_lt.1 h] : 0 ≤ y - 1 / 2)]
          constructor <;> linarith [not_lt.1 h]
      · simp only [← hdx, ← hdy, hP, hMy, ← hF]
        ring
    have hlm0 : lm = 0 := le_antisymm (hzero ▸ hFI.1) hlm01.1
    have hS : y ∈ Icc (0 : ℝ) 1 := by
      by_contra hS
      have := outsideWeight_pos (d := 0) ha0 (y := y) (by simpa using hS)
      simp only [hF, shrinkFactor, hlm0] at hzero
      linarith
    refine ⟨le_antisymm (Real.smoothTransition.zero_iff_nonpos.1 hlm0) hl.1, ?_⟩
    rw [hDend i t' ht s hs hD' hS]
    cases i.1.2.2 <;> simp [level]
  · exact iUnion_subset fun c => image_subset_iff.2 fun w hw => hTN c w (hZW hw)

end RibbonGraphB

end

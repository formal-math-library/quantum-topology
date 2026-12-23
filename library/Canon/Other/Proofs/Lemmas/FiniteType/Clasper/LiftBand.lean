import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.BandShapeExists

/-!
# Lifting the slammed lines to the band

The slammed crossings of the bundle are pushed down to the dip of a band while the descent of the
route is undone, and then the line beside the arm is moved to the plan of the band. The arcs miss
the cores of the model all along, so this does not change the type of the knot after the surgery.

## Main results

* `Canon.Clasper.RouteData.arcs_notMem_cores`
* `Canon.Clasper.BandShape.sameType_lift`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow chartArcs slabConj SameType sameType_of_family)
open RouteData (leafPoint leafPoint_im_mem)

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

lemma level_lt_level {a a' : ℝ} (ha : a ∈ D.route.I) (ha' : a' ∈ D.route.I) (h : a < a') :
    D.route.level a' < D.route.level a := by
  have hm : StrictMono (ClaspModel.clamp 2 (2 + M.δ)) := strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, he⟩ := ClaspModel.exists_hasDerivAt_clamp (b := 2) (B := 2 + M.δ) (by norm_num)
      (by linarith [M.delta_mem.1]) t
    rwa [he.deriv]
  rw [D.level_eq a ha, D.level_eq a' ha']
  exact hm (D.strictAntiOn_dist ha ha' h)

/-- The arcs miss the cores if no crossing runs through the tip of the hairpin and the line beside
the arm passes the disc outside it. -/
theorem arcs_notMem_cores {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {Δ : ℝ → ℝ → ℝ}
    (hΔ : D.route.IsLift Δ) {y : ℝ → ℝ} (hy1 : ∀ u, |y u| ≤ 3) (hy0 : y 0 < -3 / 2)
    (hzero : ∀ a ∈ D.route.I,
      D.route.level a + (1 - t) * D.route.psi (-3 / 2) + Δ a (-3 / 2) ≠ 0)
    {q : ℂ} (hq : q ∈ D.points) (u : ℝ) : D.arcs t Δ y q u ∉ M.cores := by
  classical
  intro hm
  obtain ⟨hC, hz⟩ := M.region_subset _ (M.cores_subset hm)
  rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, hS | ⟨-, e2⟩⟩⟩
  · obtain ⟨a, ha, rfl⟩ := hb
    rw [arcs, if_pos (show (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle from ⟨a, ha, rfl⟩)] at hm hC hz
    rw [D.shadow_curve_eq] at hC
    obtain ⟨hx, -, -⟩ := D.curve_plan_mem ha u
    by_cases hrt : u ∈ Ioo D.route.zt D.route.ztop
    swap
    · refine D.notMem_C _ ?_ hC
      simp [D.route.kappa_eq_zero u hrt]
    by_cases hφ : D.route.phi u = 0
    · -- above the tree
      simp only [LeafRoute.curve_apply_two, hφ, add_zero, D.route.psi_eq_zero a ha, mul_zero,
        sub_zero] at hz
      by_cases hw : u ∈ Icc D.route.Za D.route.Zb
      · have hl := D.route.level_eq a ha u hw
        rw [hφ, add_zero, D.route.psi_eq_zero a ha, sub_zero] at hl
        linarith [(D.level_mem ha).2, M.lt_hi, D.hi_lt_top, D.top_lt_zt, hrt.1]
      · simp only [LeafRoute.bump, if_neg hw, add_zero] at hz
        linarith [hz.2, D.hi_lt_top, D.top_lt_zt, hrt.1]
    have hk := D.route.kappa_eq_one u hφ
    have hcol : shadow (D.route.curve t Δ a u) ∈ leafColumn := by
      rw [D.shadow_curve_eq, hk]
      exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp⟩
    obtain ⟨⟨-, h02⟩, -, h2⟩ := M.column_subset _ (M.cores_subset hm) hcol
    rw [LeafRoute.curve_apply_two] at h2
    by_cases hw : u ∈ Icc D.route.Za D.route.Zb
    · have hl := D.route.level_eq a ha u hw
      simp only [LeafRoute.bump, if_pos hw] at h2
      obtain ⟨η, hη, hΔ0⟩ := hΔ.eq_zero a ha
      by_cases hx2 : |a + D.route.phi u| ≤ 2
      · have hh := M.cores_column _ hm hcol (by simpa using (abs_le.1 hx2).2)
        have e2 : D.route.curve t Δ a u 2 = 0 := hh.2.2
        have e1 : hairpinProfile (a + D.route.phi u) = 0 := by
          have := hh.2.1
          simp [hk] at this
          linarith
        have hxv : a + D.route.phi u = -3 / 2 := by
          have h3 : (-3 / 2 : ℝ) ≤ a + D.route.phi u := by
            simpa using neg_three_half_le_of_mem hh
          rcases le_or_gt (a + D.route.phi u) (-1) with h | h
          · rw [hairpinProfile, Real.smoothTransition.zero_of_nonpos (by linarith)] at e1
            linarith
          · linarith [half_le_profile h.le]
        rw [LeafRoute.curve_apply_two] at e2
        simp only [LeafRoute.bump, if_pos hw, hxv] at e2 hl
        exact hzero a ha (by linarith)
      · rw [hΔ0 _ (by linarith)] at h2
        nlinarith [h2.2, (D.level_mem ha).1, ht.2, D.route.psi_nonneg (a + D.route.phi u)]
    · simp only [LeafRoute.bump, if_neg hw, add_zero] at h2
      nlinarith [h2.2, D.descent a (.inr ha) u (Ioo_subset_Icc_self hrt), ht.2,
        D.route.psi_nonneg (a + D.route.phi u)]
  · rw [arcs, if_neg hb, if_pos rfl] at hm hC hz
    have hh := M.cores_column _ hm
      (by simpa [shadow, leafColumn] using And.intro (by norm_num) (hy1 u)) (by simp)
    have e2 : u = 0 := by simpa using hh.2.2
    have e1 := hh.2.1
    simp [e2, hairpinProfile, Real.smoothTransition.one_of_one_le] at e1
    rcases e1 with e1 | e1 <;> linarith
  · rw [arcs, if_neg hb, if_neg hp] at hm
    exact M.others_avoid _ hm (by simpa using hS)
  · rw [arcs, if_neg hb, if_neg hp] at hC
    exact D.notMem_C q (by linarith [e2.2]) (by simpa using hC)

end RouteData

namespace BandShape

variable {M : LeafModel} {D : RouteData M} (B : BandShape D)

/-- The dip is a lift. -/
theorem isLift : D.route.IsLift fun _ x => -B.dip x where
  contDiff _ _ := B.contDiff_dip.neg
  eq_zero _ _ := by
    obtain ⟨η, hη, h⟩ := B.dip_eq_zero
    exact ⟨η, hη, fun x hx => by rw [h x hx, neg_zero]⟩
  injective a ha a' ha' x e := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [D.level_lt_level ha ha' h]
    · linarith [D.level_lt_level ha' ha h]
  le_top a ha x := by
    linarith [(D.level_mem ha).2, M.lt_hi, D.hi_lt_top, B.dip_nonneg x]

/-- At the tip of the hairpin the band is above the tree. -/
theorem hi_lt_tip {a : ℝ} (ha : a ∈ D.route.I) :
    M.hi < D.route.level a + D.route.psi (-3 / 2) - B.dip (-3 / 2) := by
  by_contra hle
  rw [not_lt] at hle
  rcases lt_or_ge (D.route.level a + D.route.psi (-3 / 2) - B.dip (-3 / 2)) M.lo with h | h
  · linarith [(B.below a ha (-3 / 2) (by norm_num) h).1]
  · rcases B.legs a ha (-3 / 2) (by norm_num) ⟨h, hle⟩ with ⟨hb, -⟩ | ⟨hb, -⟩ <;>
      norm_num [abs_lt] at hb

/-- From the slammed arcs to the band. -/
theorem sameType_lift {Δ : ℝ → ℝ → ℝ} {y : ℝ → ℝ} (hΔ : D.route.IsLift Δ)
    (horder : ∀ a ∈ D.route.I, ∀ a' ∈ D.route.I, a < a' → ∀ x,
      D.route.level a' + Δ a' x < D.route.level a + Δ a x)
    (hΔ' : ∀ a ∈ D.route.I, (∀ x, 3 / 2 ≤ |x| → Δ a x = 0) ∧
      D.route.level a + Δ a 0 < -3 / 2 ∧ ∀ x, |D.route.level a + Δ a x| < 2 + M.δ)
    (hy : ContDiff ℝ ∞ y) (hyout : ∀ u, 3 / 2 ≤ |u| → y u = (leafPoint (M := M)).im)
    (hy0 : y 0 < -3 / 2) (hyb : ∀ u, |y u| < 2 + M.δ) :
    SameType D.C' D.points (slabConj D.Lo D.Hi M.psi) (slabConj D.Lo D.Hi M.psi)
      (chartArcs D.Lo D.Hi (D.arcs 1 Δ y)) (chartArcs D.Lo D.Hi B.arcs) := by
  classical
  have hδ := M.delta_mem
  have hlh := M.lo_lt
  have hhi := M.lt_hi
  have hpl := leafPoint_im_mem (M := M)
  have hLH : D.Lo < D.Hi := by linarith [D.Lo_lt_zt, D.zt_le_ztop, D.ztop_lt]
  set Δ' : ℝ → ℝ → ℝ := fun _ x => -B.dip x
  have hΔ'' : D.route.IsLift Δ' := B.isLift
  have hy3 : ∀ u, |y u| ≤ 3 := fun u => by linarith [hyb u, hδ.2]
  have hBy3 : ∀ u, |B.y u| ≤ 3 := fun u =>
    abs_le.2 ⟨by linarith [(B.y_mem u).1], by linarith [(B.y_mem u).2, hpl.2]⟩
  have hBy0 : B.y 0 < -3 / 2 := by
    rw [B.y_middle 0 ⟨by linarith [hδ.1], by linarith [hδ.1]⟩]; norm_num
  have hyout' : ∀ u ∉ Ioo D.Lo D.route.top, y u = (leafPoint (M := M)).im := fun u hu =>
    hyout u <| by
      rcases not_and_or.1 hu with h | h
      · linarith [neg_le_abs u, not_lt.1 h, D.Lo_lt, hδ.1]
      · linarith [le_abs_self u, not_lt.1 h, D.hi_lt_top, hδ.1]
  have hZC : ∀ p ∈ M.cores, shadow p ∈ D.C' ∧ p 2 ∈ Icc D.Lo D.Hi := fun p hp => by
    obtain ⟨h1, h2⟩ := M.region_subset p (M.cores_subset hp)
    exact ⟨D.C_subset h1, by linarith [h2.1, D.Lo_lt],
      by linarith [h2.2, D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  have hwin : ∀ a ∈ D.route.I, ∀ u ∈ Icc D.route.Za D.route.Zb,
      D.route.level a + Δ a (a + D.route.phi u) ∈ Ioo D.Lo D.Hi ∧
        D.route.level a + D.route.psi (a + D.route.phi u) + Δ' a (a + D.route.phi u) ∈
          Ioo D.Lo D.Hi := fun a ha u hu => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ((hΔ' a ha).2.2 (a + D.route.phi u))
    refine ⟨⟨by linarith [D.Lo_lt], by
        linarith [D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩, ?_, ?_⟩
    · simpa [Δ', ← sub_eq_add_neg] using B.Lo_lt_height a ha (a + D.route.phi u)
    · simp only [Δ']
      linarith [B.dip_nonneg (a + D.route.phi u), D.route.level_eq a ha u hu,
        (D.route.window_subset hu).2, D.ztop_lt]
  have hfix : ∀ p, ¬(shadow p ∈ D.C' ∧ p 2 ∈ Icc D.Lo D.Hi) → M.psi p = p := fun p hp =>
    M.psi_eq p fun hm => hp <| by
      obtain ⟨h1, h2, h3⟩ := M.region_subset p hm
      exact ⟨D.C_subset h1, by linarith [D.Lo_lt],
        by linarith [D.hi_lt_top, D.top_lt_zt, D.zt_le_ztop, D.ztop_lt]⟩
  -- first the bundle goes down to the dip
  have step₁ : SameType D.C' D.points (slabConj D.Lo D.Hi M.psi) (slabConj D.Lo D.Hi M.psi)
      (chartArcs D.Lo D.Hi (D.arcs 1 Δ y)) (chartArcs D.Lo D.Hi (D.arcs 0 Δ' y)) := by
    set Δs : ℝ → ℝ → ℝ → ℝ := fun s a x => (1 - s) * Δ a x + s * Δ' a x
    have hlift : ∀ s ∈ Icc (0 : ℝ) 1, D.route.IsLift (Δs s) := fun s hs =>
      hΔ.interpolate hΔ'' (fun a ha a' ha' hne x => by
        simp only [Δ']
        rcases lt_or_gt_of_ne hne with h | h
        · exact mul_pos (by linarith [horder a ha a' ha' h x])
            (by linarith [D.level_lt_level ha ha' h])
        · exact mul_pos_of_neg_of_neg (by linarith [horder a' ha' a ha h x])
            (by linarith [D.level_lt_level ha' ha h])) hs
    set c : ℝ → ℂ → ℝ → V := fun s => D.arcs (1 - s) (Δs s) y
    have e : D.arcs 1 Δ y = c 0 ∧ D.arcs 0 Δ' y = c 1 := by
      constructor <;> simp [c, Δs]
    rw [e.1, e.2]
    refine sameType_of_family hLH M.isClosed_cores hZC M.contDiffOn_psi M.injOn_psi
      M.injective_fderiv_psi hfix (fun q hq => ?_) (fun s hs => ?_) fun s hs q hq u _ => ?_
    · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩
      · obtain ⟨a, ha, rfl⟩ := hb
        have hbu : ∀ s u, D.route.bump (Δs s) a u =
            (1 - s) * D.route.bump Δ a u + s * D.route.bump Δ' a u := fun s u => by
          simp only [LeafRoute.bump, Δs]
          split <;> simp
        have hb0 : (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle := ⟨a, ha, rfl⟩
        simp only [c, RouteData.arcs, if_pos hb0]
        have hφ := D.route.contDiff_phi.comp (contDiff_snd (E := ℝ) (F := ℝ))
        refine contDiff_euclidean.2 fun i => ?_
        fin_cases i <;> simp [LeafRoute.curve, hbu]
        · exact contDiff_const.add hφ
        · exact contDiff_const.mul
            (contDiff_const.sub (D.route.contDiff_kappa.comp contDiff_snd))
        · exact (contDiff_snd.sub ((contDiff_const.sub contDiff_fst).mul
            (D.route.contDiff_psi.comp (contDiff_const.add hφ)))).add
            (((contDiff_const.sub contDiff_fst).mul
              ((LeafRoute.contDiff_bump hΔ ha).comp contDiff_snd)).add
              (contDiff_fst.mul ((LeafRoute.contDiff_bump hΔ'' ha).comp contDiff_snd)))
      · simp only [c, RouteData.arcs, if_neg hb, if_true]
        refine contDiff_euclidean.2 fun i => ?_
        fin_cases i <;> simp
        exacts [contDiff_const, hy.comp contDiff_snd, contDiff_snd]
      · simp only [c, RouteData.arcs, if_neg hb, if_neg hp]
        exact (PlaneMotion.contDiff_point_left q).comp contDiff_snd
    · refine D.isArcs_arcs ⟨by linarith [hs.2], by linarith [hs.1]⟩ (hlift s hs) hy hyout' hy3
        (fun a ha u hu => ?_) fun a ha => ?_
      · have hl := D.route.level_eq a ha u hu
        have key : u - (1 - s) * D.route.psi (a + D.route.phi u) + Δs s a (a + D.route.phi u) =
            (1 - s) • (D.route.level a + Δ a (a + D.route.phi u)) + s •
              (D.route.level a + D.route.psi (a + D.route.phi u) +
                Δ' a (a + D.route.phi u)) := by
          simp only [Δs, smul_eq_mul]
          linarith
        rw [key]
        exact convex_Ioo D.Lo D.Hi (hwin a ha u hu).1 (hwin a ha u hu).2 (by linarith [hs.2]) hs.1
          (by ring)
      · have hneg : D.route.level a + (1 - (1 - s)) * D.route.psi 0 + Δs s a 0 < -3 / 2 := by
          have h2 : D.route.level a + D.route.psi 0 + Δ' a 0 < -3 / 2 := by
            simp only [Δ']
            linarith [(B.bottom a ha).1, hδ.1]
          rcases eq_or_lt_of_le hs.1 with rfl | hs0
          · simpa [Δs] using (hΔ' a ha).2.1
          · simp only [Δs]
            nlinarith [mul_lt_mul_of_pos_left h2 hs0,
              mul_le_mul_of_nonneg_left (hΔ' a ha).2.1.le (sub_nonneg.2 hs.2)]
        have habs := neg_le_abs
          (D.route.level a + (1 - (1 - s)) * D.route.psi 0 + Δs s a 0)
        rw [hyout _ (by linarith)]
        linarith [hpl.1]
    · refine D.arcs_notMem_cores ⟨by linarith [hs.2], by linarith [hs.1]⟩ (hlift s hs) hy3 hy0
        (fun a ha => ne_of_gt ?_) hq u
      have h1 := B.hi_lt_tip ha
      have h2 := (D.level_mem ha).1
      simp only [Δs, Δ']
      rw [(hΔ' a ha).1 (-3 / 2) (by norm_num [abs_of_neg])]
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simp; linarith
      · nlinarith [mul_lt_mul_of_pos_left h1 hs0, mul_pos hs0 (show 0 < M.hi by linarith [hδ.1]),
          mul_nonneg (sub_nonneg.2 hs.2) (show (0 : ℝ) ≤ D.route.level a by linarith)]
  -- then the line beside the arm steps aside
  refine step₁.trans ?_
  set c : ℝ → ℂ → ℝ → V := fun s => D.arcs 0 Δ' fun u => (1 - s) * y u + s * B.y u
  have e : D.arcs 0 Δ' y = c 0 ∧ B.arcs = c 1 := by
    constructor <;> simp [c, Δ', BandShape.arcs]
  rw [e.1, e.2]
  have hint : ∀ s ∈ Icc (0 : ℝ) 1, ∀ {I : Set ℝ}, Convex ℝ I → ∀ {v w : ℝ}, v ∈ I → w ∈ I →
      (1 - s) * v + s * w ∈ I := fun s hs _ hI _ _ hv hw =>
    hI hv hw (by linarith [hs.2]) hs.1 (by ring)
  have hsum : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, |(1 - s) * y u + s * B.y u| ≤ 3 := fun s hs u =>
    abs_le.2 (hint s hs (convex_Icc (-3 : ℝ) 3) (abs_le.1 (hy3 u)) (abs_le.1 (hBy3 u)))
  refine sameType_of_family hLH M.isClosed_cores hZC M.contDiffOn_psi M.injOn_psi
    M.injective_fderiv_psi hfix (fun q hq => ?_) (fun s hs => ?_) fun s hs q hq u _ => ?_
  · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      have hb0 : (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle := ⟨a, ha, rfl⟩
      simp only [c, RouteData.arcs, if_pos hb0]
      exact ((LeafRoute.contDiff_curve hΔ'' ha).comp (f := fun x : ℝ × ℝ => ((0 : ℝ), x.2))
        (contDiff_const.prodMk contDiff_snd))
    · simp only [c, RouteData.arcs, if_neg hb, if_true]
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i <;> simp
      exacts [contDiff_const, ((contDiff_const.sub contDiff_fst).mul (hy.comp contDiff_snd)).add
        (contDiff_fst.mul (B.contDiff_y.comp contDiff_snd)), contDiff_snd]
    · simp only [c, RouteData.arcs, if_neg hb, if_neg hp]
      exact (PlaneMotion.contDiff_point_left q).comp contDiff_snd
  · refine D.isArcs_arcs (by simp) hΔ'' ((contDiff_const.mul hy).add
      (contDiff_const.mul B.contDiff_y)) (fun u hu => ?_) (hsum s hs) (fun a ha u hu => ?_)
      fun a ha => ?_
    · rw [hyout' u hu, B.y_outside u hu]; ring
    · have hl := D.route.level_eq a ha u hu
      have h := (hwin a ha u hu).2
      simpa [show D.route.level a + D.route.psi (a + D.route.phi u) = u by linarith] using h
    · obtain ⟨hb, hyb'⟩ := B.bottom a ha
      have hneg : D.route.level a + (1 - 0) * D.route.psi 0 + Δ' a 0 =
          D.route.level a + D.route.psi 0 - B.dip 0 := by simp only [Δ']; ring
      have habs := neg_le_abs (D.route.level a + D.route.psi 0 - B.dip 0)
      rw [hneg, hyout _ (by linarith [hδ.1]), hyb' _ le_rfl]
      linarith [hpl.1]
  · refine D.arcs_notMem_cores (by simp) hΔ'' (hsum s hs)
      (hint s hs (convex_Iio (-3 / 2 : ℝ)) hy0 hBy0) (fun a ha => ne_of_gt ?_) hq u
    have := B.hi_lt_tip ha
    simp only [Δ']
    linarith [hδ.1]

end BandShape

end Canon.Clasper

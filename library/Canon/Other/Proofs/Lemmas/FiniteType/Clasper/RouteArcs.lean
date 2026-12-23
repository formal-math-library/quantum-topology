import Canon.Other.Proofs.Lemmas.FiniteType.Clasper.RouteData

/-!
# The arcs of a lifted route

The lifted bundle, the line beside the arm over a plan and the straight lines form arcs in the
slab of the route, as soon as the bundle keeps inside the heights of the slab and does not meet the
line beside the arm.

## Main results

* `Canon.Clasper.RouteData.isArcs_arcs`
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.Clasper

open UnknotTube (V)
open PlaneMotion (point shadow chartArcs)
open ClaspModel (clamp clamp_props)

namespace RouteData

variable {M : LeafModel} (D : RouteData M)

lemma Lo_lt_zt : D.Lo < D.route.zt := by
  linarith [D.Lo_lt, M.lo_lt, M.lt_hi, M.delta_mem.1, D.hi_lt_top, D.top_lt_zt]

/-- The line beside the arm stands inside the column, on the positive side. -/
lemma leafPoint_im_mem : (leafPoint (M := M)).im ∈ Icc (2 : ℝ) 3 := by
  have hb : (0 : ℝ) ≤ 2 := by norm_num
  have hB : (2 : ℝ) < 2 + M.δ := by linarith [M.delta_mem.1]
  have h2 := (clamp_props hb hB 2).1 (by norm_num)
  have hm : StrictMono (clamp 2 (2 + M.δ)) := strictMono_of_deriv_pos fun t => by
    obtain ⟨d, hd, h⟩ := ClaspModel.exists_hasDerivAt_clamp hb hB t
    rwa [h.deriv]
  refine ⟨?_, by simp only [leafPoint]; linarith [(abs_lt.1 (clamp_props hb hB 18).2).2,
    M.delta_mem.2]⟩
  simp only [leafPoint]
  linarith [hm (show (2 : ℝ) < 18 by norm_num)]

/-- The line beside the arm is none of the bundle. -/
lemma leafPoint_notMem_bundle : leafPoint (M := M) ∉ D.bundle := by
  rintro ⟨a, -, e⟩
  have := congrArg Complex.im e
  dsimp at this
  linarith [(leafPoint_im_mem (M := M)).1, D.L_lt]

/-- The lines of the bundle and the line beside the arm are apart from the others. -/
lemma points_cases {q : ℂ} (hq : q ∈ D.points) :
    q ∈ D.bundle ∨ q ∉ D.bundle ∧
      (q = leafPoint (M := M) ∨ q ≠ leafPoint (M := M) ∧
        (q ∈ M.S ∨ q.re = D.side ∧ q.im ∈ Ioo (D.route.L - 3) (D.route.L - 2))) := by
  by_cases hb : q ∈ D.bundle
  · exact .inl hb
  refine .inr ⟨hb, ?_⟩
  by_cases hp : q = leafPoint (M := M)
  · exact .inl hp
  refine .inr ⟨hp, ?_⟩
  rcases hq with ((hq | hq) | hq) | ⟨b, hbo, rfl⟩
  · exact .inl hq
  · exact absurd hq hp
  · exact absurd hq hb
  · obtain ⟨h1, h2⟩ := D.offsets_subset hbo
    exact .inr ⟨rfl, by dsimp; linarith, by dsimp; linarith⟩

lemma shadow_curve_eq {a : ℝ} (t : ℝ) (Δ : ℝ → ℝ → ℝ) (u : ℝ) :
    shadow (D.route.curve t Δ a u) = ⟨a + D.route.phi u, D.route.L * (1 - D.route.kappa u)⟩ := by
  simp [shadow]

/-- The plan of a line of the bundle lies in the clearing, between the row and the column. -/
lemma curve_plan_mem {a : ℝ} (ha : a ∈ D.route.I) (u : ℝ) :
    a + D.route.phi u ∈ Icc (-9 / 2 : ℝ) (29 / 10) ∧
      D.route.L * (1 - D.route.kappa u) ∈ Icc D.route.L 0 ∧
      (⟨a + D.route.phi u, D.route.L * (1 - D.route.kappa u)⟩ : ℂ) ∈ leafClearing := by
  have h1 := D.phi_mem a (.inr ha) u
  obtain ⟨k0, k1⟩ := D.route.kappa_mem u
  have hL := D.L_lt
  have h2 : D.route.L * (1 - D.route.kappa u) ∈ Icc D.route.L 0 :=
    ⟨by nlinarith, by nlinarith⟩
  exact ⟨h1, h2, .inr ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by dsimp; linarith [h2.2]⟩⟩

/-- The lifted bundle, the line over `y` and the straight lines are arcs. -/
theorem isArcs_arcs {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {Δ : ℝ → ℝ → ℝ} (hΔ : D.route.IsLift Δ)
    {y : ℝ → ℝ} (hy : ContDiff ℝ ∞ y)
    (hy0 : ∀ u ∉ Ioo D.Lo D.route.top, y u = (leafPoint (M := M)).im) (hy1 : ∀ u, |y u| ≤ 3)
    (hwin : ∀ a ∈ D.route.I, ∀ u ∈ Icc D.route.Za D.route.Zb,
      u - t * D.route.psi (a + D.route.phi u) + Δ a (a + D.route.phi u) ∈ Ioo D.Lo D.Hi)
    (hcross : ∀ a ∈ D.route.I,
      y (D.route.level a + (1 - t) * D.route.psi 0 + Δ a 0) ≠ 0) :
    PlaneMotion.IsArcs D.C' D.points (chartArcs D.Lo D.Hi (D.arcs t Δ y)) := by
  classical
  have hLt := D.Lo_lt_zt
  have hlo : D.Lo < D.Hi := by linarith [D.zt_le_ztop, D.ztop_lt]
  have hline : ∀ q ∈ D.points, q ∉ D.bundle → q ≠ leafPoint (M := M) →
      D.arcs t Δ y q = point q := fun q _ hb hp => funext fun u => by simp [arcs, hb, hp]
  have hpl := leafPoint_im_mem (M := M)
  have hleaf := D.leafPoint_notMem_bundle
  have harcp : D.arcs t Δ y (leafPoint (M := M)) = fun u => !₂[0, y u, u] :=
    funext fun u => by simp [arcs, hleaf]
  have harcb : ∀ a ∈ D.route.I, D.arcs t Δ y ⟨a, D.route.L⟩ = D.route.curve t Δ a :=
    fun a ha => funext fun u => by
      rw [arcs, if_pos (show (⟨a, D.route.L⟩ : ℂ) ∈ D.bundle from ⟨a, ha, rfl⟩)]
  have hbd : ∀ a ∈ D.route.I, ∀ u ∈ Icc D.Lo D.Hi,
      D.route.curve t Δ a u 2 ∈ Icc D.Lo D.Hi := fun a ha u hu => by
    rw [LeafRoute.curve_apply_two]
    by_cases hw : u ∈ Icc D.route.Za D.route.Zb
    · simp only [LeafRoute.bump, if_pos hw]
      exact Ioo_subset_Icc_self (hwin a ha u hw)
    · simp only [LeafRoute.bump, if_neg hw, add_zero]
      by_cases hr : u ∈ Icc D.route.zt D.route.ztop
      · have h := D.descent a (.inr ha) u hr
        have h0 := D.route.psi_nonneg (a + D.route.phi u)
        exact ⟨by nlinarith [ht.2, D.Lo_lt, M.lo_lt, M.delta_mem.1],
          by nlinarith [ht.1, hr.2, D.ztop_lt]⟩
      · rw [D.route.phi_eq_zero u fun hm => hr (Ioo_subset_Icc_self hm), add_zero,
          D.route.psi_eq_zero a ha, mul_zero, sub_zero]
        exact hu
  have hC : ∀ w : ℂ, w.re ∈ Icc (-5 : ℝ) 7 → w.im ∈ Icc (D.route.L - 4) 4 → w ∈ D.C' :=
    fun w h1 h2 => interior_subset (D.rect_subset ⟨h1, h2⟩)
  refine PlaneMotion.isArcs_chartArcs hlo (fun q hq => ?_) (fun q hq u hu => ?_)
    (fun q hq u hu => ?_) (fun q hq u hu => ?_) (fun q hq q' hq' u hu u' hu' e => ?_)
  · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [harcb a ha]
      exact (LeafRoute.contDiff_curve hΔ ha).comp (f := fun u : ℝ => (t, u))
        (contDiff_const.prodMk contDiff_id)
    · rw [harcp]
      exact contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp
        exacts [contDiff_const, hy, contDiff_id]
    · rw [hline q hq hb hp]
      exact PlaneMotion.contDiff_point_left q
  · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [harcb a ha, D.route.curve_of_notMem ha t fun h => hu
        ⟨hLt.trans h.1, h.2.trans D.ztop_lt⟩]
      ext i; fin_cases i <;> simp [point]
    · rw [harcp]
      ext i
      fin_cases i <;> simp [point, leafPoint]
      exact hy0 u fun h => hu ⟨h.1, h.2.trans (D.top_lt_zt.trans (by
        linarith [D.ztop_lt, D.zt_le_ztop]))⟩
    · rw [hline q hq hb hp]
  · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, hS | ⟨e1, e2⟩⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [harcb a ha]
      refine ⟨?_, hbd a ha u hu⟩
      obtain ⟨h1, h2, -⟩ := D.curve_plan_mem ha u
      rw [D.shadow_curve_eq]
      exact hC _ ⟨by linarith [h1.1], by linarith [h1.2]⟩
        ⟨by dsimp; linarith [h2.1], by dsimp; linarith [h2.2]⟩
    · rw [harcp]
      refine ⟨hC _ (by simp [shadow]) ?_, by simpa using hu⟩
      obtain ⟨h1, h2⟩ := abs_le.1 (hy1 u)
      simp [shadow]
      constructor <;> linarith [D.L_lt]
    · rw [hline q hq hb hp]
      refine ⟨?_, by simpa using hu⟩
      simpa using D.C_subset (interior_subset (M.subset_interior (.inl hS)))
    · rw [hline q hq hb hp]
      refine ⟨?_, by simpa using hu⟩
      have h := D.abscissa_mem D.side (mem_insert _ _)
      simpa using hC q ⟨by rw [e1]; linarith [h.1], by rw [e1]; linarith [h.2]⟩
        ⟨by linarith [e2.1], by linarith [e2.2, D.L_lt]⟩
  · rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [harcb a ha]
      exact LeafRoute.deriv_curve_ne_zero hΔ ha t u
    · intro h0
      rw [harcp] at h0
      have hsm : ContDiff ℝ ∞ fun u : ℝ => (!₂[0, y u, u] : V) := contDiff_euclidean.2 fun i => by
        fin_cases i <;> simp
        exacts [contDiff_const, hy, contDiff_id]
      have h := PlaneMotion.hasDerivAt_two (hsm.differentiable (by simp) u).hasDerivAt
      rw [h0] at h
      have h' : HasDerivAt (fun s => (!₂[0, y s, s] : V) 2) 1 u := by simpa using hasDerivAt_id' u
      exact zero_ne_one (h.unique h')
    · rw [hline q hq hb hp, (PlaneMotion.hasDerivAt_point q u).deriv]
      exact fun h => one_ne_zero (α := ℝ) (by simpa using congrArg (fun v : V => v 2) h)
  · -- the arcs are disjoint
    have hbl : ∀ a ∈ D.route.I, ∀ w, D.route.curve t Δ a w ≠ !₂[0, y u, u] ∧
        D.route.curve t Δ a w ≠ !₂[0, y u', u'] := fun a ha w => by
      suffices key : ∀ v, D.route.curve t Δ a w ≠ !₂[0, y v, v] from ⟨key u, key u'⟩
      intro v e
      have e0 : a + D.route.phi w = 0 := by simpa using congrArg (fun r : V => r 0) e
      have e1 : D.route.L * (1 - D.route.kappa w) = y v := by
        simpa using congrArg (fun r : V => r 1) e
      have e2 : D.route.curve t Δ a w 2 = v := by simpa using congrArg (fun r : V => r 2) e
      rw [LeafRoute.curve_apply_two, e0] at e2
      have hk := D.route.kappa_eq_one w fun h0 => by
        have := D.abscissa_mem a (.inr ha)
        linarith [this.2]
      rw [hk, sub_self, mul_zero] at e1
      by_cases hw : w ∈ Icc D.route.Za D.route.Zb
      · have hl := D.route.level_eq a ha w hw
        rw [e0] at hl
        simp only [LeafRoute.bump, if_pos hw, e0] at e2
        refine hcross a ha ?_
        rw [show D.route.level a + (1 - t) * D.route.psi 0 + Δ a 0 = v by linarith]
        exact e1.symm
      · have hl := D.route.lt_outside a ha w hw (by rw [e0]; norm_num)
        rw [e0] at hl
        simp only [LeafRoute.bump, if_neg hw, add_zero] at e2
        rw [hy0 v fun h => by nlinarith [h.2, ht.2, D.route.psi_nonneg 0]] at e1
        linarith [hpl.1]
    have hbs : ∀ a ∈ D.route.I, ∀ w v, ∀ r ∈ D.points, r ∉ D.bundle →
        r ≠ leafPoint (M := M) → D.route.curve t Δ a w ≠ point r v := fun a ha w v r hr hrb hrp e =>
            by
      obtain ⟨h1, h2, h3⟩ := D.curve_plan_mem ha w
      have e' := congrArg shadow e
      rw [D.shadow_curve_eq, PlaneMotion.shadow_point] at e'
      rcases D.points_cases hr with h | ⟨-, h | ⟨-, hS | ⟨-, h4⟩⟩⟩
      exacts [hrb h, hrp h, disjoint_left.1 M.others_outside hS (e' ▸ h3), by
        have := congrArg Complex.im e'
        dsimp at this
        linarith [h4.2, h2.1]]
    have hps : ∀ w v, ∀ r ∈ D.points, r ∉ D.bundle → r ≠ leafPoint (M := M) →
        (!₂[0, y w, w] : V) ≠ point r v := fun w v r hr hrb hrp e => by
      have e' := congrArg shadow e
      rw [PlaneMotion.shadow_point] at e'
      have hre : r.re = 0 := by rw [← e']; simp [shadow]
      rcases D.points_cases hr with h | ⟨-, h | ⟨-, hS | ⟨h4, -⟩⟩⟩
      exacts [hrb h, hrp h, disjoint_left.1 M.others_outside hS (by
        rw [← e']
        exact .inr ⟨by norm_num [shadow], by simpa [shadow] using (abs_le.1 (hy1 w)).2⟩), by
        linarith [(D.abscissa_mem D.side (mem_insert _ _)).2, h4 ▸ hre]]
    rcases D.points_cases hq with hb | ⟨hb, rfl | ⟨hp, -⟩⟩ <;>
      rcases D.points_cases hq' with hb' | ⟨hb', rfl | ⟨hp', -⟩⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      obtain ⟨a', ha', rfl⟩ := hb'
      rw [harcb a ha, harcb a' ha'] at e
      obtain ⟨h1, h2⟩ := LeafRoute.curve_inj hΔ ha ha' t e
      exact ⟨by rw [h1], h2⟩
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [harcb a ha, harcp] at e
      exact absurd e (hbl a ha u).2
    · obtain ⟨a, ha, rfl⟩ := hb
      rw [harcb a ha, hline q' hq' hb' hp'] at e
      exact absurd e (hbs a ha u u' q' hq' hb' hp')
    · obtain ⟨a, ha, rfl⟩ := hb'
      rw [harcb a ha, harcp] at e
      exact absurd e.symm (hbl a ha u').1
    · rw [harcp] at e
      exact ⟨rfl, by simpa using congrArg (fun r : V => r 2) e⟩
    · rw [harcp, hline q' hq' hb' hp'] at e
      exact absurd e (hps u u' q' hq' hb' hp')
    · obtain ⟨a, ha, rfl⟩ := hb'
      rw [harcb a ha, hline q hq hb hp] at e
      exact absurd e.symm (hbs a ha u' u q hq hb hp)
    · rw [harcp, hline q hq hb hp] at e
      exact absurd e.symm (hps u' u q hq hb hp)
    · rw [hline q hq hb hp, hline q' hq' hb' hp'] at e
      exact PlaneMotion.point_inj.1 e

end RouteData

end Canon.Clasper

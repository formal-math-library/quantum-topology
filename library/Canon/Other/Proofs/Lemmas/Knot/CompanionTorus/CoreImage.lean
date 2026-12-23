import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SolidTorusMotion
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve
import Canon.Other.Proofs.Lemmas.Knot.SolidTorusPattern
import Canon.Other.Proofs.Lemmas.Manifold.ConvexBody

/-!
# The image of the core under a homeomorphism of the solid torus

Every homeomorphism of the solid torus carries the core to a curve ambient isotopic to it. A shrink
along the radii makes the homeomorphism the product of its boundary map and the radius near the
boundary; there the longitude of a parallel torus goes to a simple closed curve of that torus,
which is isotopic to a linear one of degree one along the core, and this is carried to the core by
a translation in each disc.

## Main results

* `Canon.areAmbientIsotopic_image_core`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon

open Manifold.CollaredDisc (direction coe_direction)
open SolidTorus

namespace SolidTorus

/-- The solid torus of radius `1/2`, as the image of the whole. -/
def halved (p : SolidTorus) : SolidTorus :=
  (p.1, ⟨(1 / 2 : ℝ) • (p.2 : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [mem_closedBall_zero_iff.1 p.2.2, norm_nonneg (p.2 : ℂ)])⟩)

/-- Doubling within radius `1/2`, and the radial projection to the boundary outside. -/
def doubled (p : SolidTorus) : SolidTorus :=
  (p.1, ⟨(max (1 / 2) ‖(p.2 : ℂ)‖)⁻¹ • (p.2 : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left (by norm_num)),
      inv_mul_le_one₀ (lt_max_of_lt_left (by norm_num))]
    exact le_max_right _ _)⟩)

theorem continuous_halved : Continuous halved := by unfold halved; fun_prop

theorem continuous_doubled : Continuous doubled := by
  have h : ∀ p : SolidTorus, max (1 / 2 : ℝ) ‖(p.2 : ℂ)‖ ≠ 0 := fun p =>
    ne_of_gt (lt_max_of_lt_left (by norm_num))
  unfold doubled
  fun_prop (disch := exact fun p => h p)

theorem radius_halved_le (p : SolidTorus) : (radius (halved p) : ℝ) ≤ 1 / 2 := by
  show ‖(1 / 2 : ℝ) • (p.2 : ℂ)‖ ≤ 1 / 2
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  linarith [mem_closedBall_zero_iff.1 p.2.2]

theorem doubled_halved (p : SolidTorus) : doubled (halved p) = p :=
  Prod.ext rfl (Subtype.ext (by
    show (max (1 / 2) ‖(1 / 2 : ℝ) • (p.2 : ℂ)‖)⁻¹ • (1 / 2 : ℝ) • (p.2 : ℂ) = p.2
    have h : ‖(1 / 2 : ℝ) • (p.2 : ℂ)‖ ≤ 1 / 2 := radius_halved_le p
    rw [max_eq_left h, smul_smul]
    norm_num))

theorem halved_doubled {p : SolidTorus} (hp : (radius p : ℝ) ≤ 1 / 2) :
    halved (doubled p) = p :=
  Prod.ext rfl (Subtype.ext (by
    show (1 / 2 : ℝ) • (max (1 / 2) ‖(p.2 : ℂ)‖)⁻¹ • (p.2 : ℂ) = p.2
    have h : ‖(p.2 : ℂ)‖ ≤ 1 / 2 := hp
    rw [max_eq_left h, smul_smul]
    norm_num))

/-- A map of the solid torus, halved, and continued to radius `1` by a map of the torus. -/
def halvedExtension (f : SolidTorus → SolidTorus) (b : Torus → Torus) (p : SolidTorus) :
    SolidTorus :=
  if (radius p : ℝ) ≤ 1 / 2 then halved (f (doubled p))
  else torusAt (radius p) (b (p.1, direction p.2))

theorem continuous_halvedExtension {f : SolidTorus → SolidTorus} {b : Torus → Torus}
    (hf : Continuous f) (hb : Continuous b) (h : ∀ x, f (boundaryMap x) = boundaryMap (b x)) :
    Continuous (halvedExtension f b) := by
  have hr : Continuous fun p : SolidTorus => (radius p : ℝ) :=
    continuous_subtype_val.comp continuous_radius
  rw [← continuousOn_univ]
  refine ContinuousOn.if (fun p hp => ?_)
    (continuous_halved.comp (hf.comp continuous_doubled)).continuousOn
    (ContinuousOn.mono ?_ fun p hp => closure_minimal (fun q hq => (not_le.1 hq).le)
      (isClosed_le continuous_const hr) hp.2)
  · have h1 : (radius p : ℝ) = 1 / 2 := by
      have := hp.2
      rw [(isClosed_le hr continuous_const).frontier_eq] at this
      refine le_antisymm this.1 ?_
      by_contra hc
      exact this.2 ((interior_maximal (fun q (hq : (radius q : ℝ) < 1 / 2) => hq.le)
        (isOpen_lt hr continuous_const)) (not_le.1 hc))
    have hd : doubled p = boundaryMap (p.1, direction p.2) := by
      refine Prod.ext rfl (Subtype.ext ?_)
      show (max (1 / 2) ‖(p.2 : ℂ)‖)⁻¹ • (p.2 : ℂ) = direction (p.2 : ℂ)
      have hn : ‖(p.2 : ℂ)‖ = 1 / 2 := h1
      rw [coe_direction (norm_ne_zero_iff.1 (by rw [hn]; norm_num)), max_eq_right hn.ge]
    show halved (f (doubled p)) = torusAt (radius p) (b (p.1, direction p.2))
    rw [hd, h]
    exact Prod.ext rfl (Subtype.ext (by
      show (1 / 2 : ℝ) • _ = (radius p : ℝ) • _
      rw [h1]; rfl))
  · refine continuous_torusAt.comp_continuousOn (continuous_radius.continuousOn.prodMk
      (hb.comp_continuousOn (continuousOn_polar.mono fun p hp h0 => ?_)))
    have : (1 / 2 : ℝ) ≤ ‖(p.2 : ℂ)‖ := hp
    rw [h0, norm_zero] at this
    linarith

theorem halvedExtension_halvedExtension {f g : SolidTorus → SolidTorus} {b c : Torus → Torus}
    (hfg : ∀ p, g (f p) = p) (hbc : ∀ x, c (b x) = x) (p : SolidTorus) :
    halvedExtension g c (halvedExtension f b p) = p := by
  by_cases hp : (radius p : ℝ) ≤ 1 / 2
  · simp only [halvedExtension, if_pos hp, if_pos (radius_halved_le _)]
    rw [doubled_halved, hfg, halved_doubled hp]
  · have hne : (radius p : ℝ) ≠ 0 := fun h0 => hp (by rw [h0]; norm_num)
    simp only [halvedExtension, if_neg hp, radius_torusAt, direction_torusAt hne]
    rw [show ((torusAt (radius p) (b (p.1, direction p.2))).1,
      (b (p.1, direction p.2)).2) = b (p.1, direction p.2) from rfl, hbc, torusAt_radius]

/-- A homeomorphism of the solid torus restricts to one of the boundary torus. -/
theorem exists_boundary_restriction (Φ : SolidTorus ≃ₜ SolidTorus) :
    ∃ β : Torus ≃ₜ Torus, ∀ x, Φ (boundaryMap x) = boundaryMap (β x) := by
  have hbd : ∀ (Ψ : SolidTorus ≃ₜ SolidTorus) (x : Torus), ‖((Ψ (boundaryMap x)).2 : ℂ)‖ = 1 := by
    intro Ψ x
    rw [← mem_manifoldBoundary_solidTorus_iff, ← image_manifoldBoundary Ψ]
    exact mem_image_of_mem Ψ ((mem_manifoldBoundary_solidTorus_iff _).2 (Circle.norm_coe _))
  let b : (SolidTorus ≃ₜ SolidTorus) → Torus → Torus := fun Ψ x =>
    ((Ψ (boundaryMap x)).1, direction (Ψ (boundaryMap x)).2)
  have hb : ∀ Ψ x, Ψ (boundaryMap x) = boundaryMap (b Ψ x) := fun Ψ x =>
    Prod.ext rfl (Subtype.ext (by
      show ((Ψ (boundaryMap x)).2 : ℂ) = direction ((Ψ (boundaryMap x)).2 : ℂ)
      conv_lhs => rw [← norm_smul_direction ((Ψ (boundaryMap x)).2 : ℂ), hbd, one_smul]))
  have hc : ∀ Ψ, Continuous (b Ψ) := fun Ψ => continuousOn_polar.comp_continuous
    (Ψ.continuous.comp continuous_boundaryMap) fun x h0 => by simpa [h0] using hbd Ψ x
  exact ⟨{ toFun := b Φ
           invFun := b Φ.symm
           left_inv := fun x => boundaryMap_injective (by
             rw [← hb, ← hb, Φ.symm_apply_apply])
           right_inv := fun x => boundaryMap_injective (by
             rw [← hb, ← hb, Φ.apply_symm_apply])
           continuous_toFun := hc Φ
           continuous_invFun := hc Φ.symm }, hb Φ⟩

end SolidTorus

/-- The image of the core under a homeomorphism of the solid torus is ambient isotopic to the
core. -/
theorem areAmbientIsotopic_image_core (Φ : SolidTorus ≃ₜ SolidTorus) :
    AreAmbientIsotopic (Φ '' range SolidTorus.core) (range SolidTorus.core) := by
  obtain ⟨β, hβ⟩ := exists_boundary_restriction Φ
  have hcore : Continuous SolidTorus.core := by unfold SolidTorus.core; fun_prop
  -- the image of the core keeps off the boundary
  obtain ⟨z₀, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((by fun_prop : Continuous fun z : Circle => ‖((Φ (SolidTorus.core z)).2 : ℂ)‖).continuousOn)
  set M := ‖((Φ (SolidTorus.core z₀)).2 : ℂ)‖ with hMdef
  have hM : M < 1 := by
    refine lt_of_le_of_ne (mem_closedBall_zero_iff.1 (Φ (SolidTorus.core z₀)).2.2) fun h => ?_
    rw [← mem_manifoldBoundary_solidTorus_iff, ← image_manifoldBoundary Φ,
      Φ.injective.mem_set_image, mem_manifoldBoundary_solidTorus_iff] at h
    simp [SolidTorus.core] at h
  have hM0 : 0 ≤ M := norm_nonneg _
  obtain ⟨R, hR, hR'⟩ := exists_areIsotopic_halve (ρ := (M + 1) / 2) (by linarith) (by linarith)
  let E : SolidTorus ≃ₜ SolidTorus :=
    { toFun := halvedExtension Φ β
      invFun := halvedExtension Φ.symm β.symm
      left_inv := halvedExtension_halvedExtension Φ.symm_apply_apply β.symm_apply_apply
      right_inv := halvedExtension_halvedExtension Φ.apply_symm_apply β.apply_symm_apply
      continuous_toFun := continuous_halvedExtension Φ.continuous β.continuous hβ
      continuous_invFun := continuous_halvedExtension Φ.symm.continuous β.symm.continuous
        fun x => Φ.symm_apply_eq.2 (by rw [hβ, β.apply_symm_apply]) }
  have hE : Φ '' range SolidTorus.core = R.symm '' (E '' range SolidTorus.core) := by
    simp only [← range_comp]
    refine congrArg range (funext fun z => (R.symm_apply_eq.2 ?_).symm)
    obtain ⟨h1, h2⟩ := hR' (Φ (SolidTorus.core z))
      ((isMaxOn_iff.1 hmax z trivial).trans (by rw [← hMdef]; linarith))
    have hr : (radius (SolidTorus.core z) : ℝ) ≤ 1 / 2 := by
      simp [radius, SolidTorus.core]
    have hd : doubled (SolidTorus.core z) = SolidTorus.core z :=
      Prod.ext rfl (Subtype.ext (by simp [doubled, SolidTorus.core]))
    show halvedExtension Φ β (SolidTorus.core z) = R (Φ (SolidTorus.core z))
    rw [halvedExtension, if_pos hr, hd]
    exact Prod.ext h1.symm (Subtype.ext h2.symm)
  have step1 : AreAmbientIsotopic (Φ '' range SolidTorus.core) (E '' range SolidTorus.core) :=
    ⟨R, hR, by rw [hE, ← image_comp]; simp⟩
  -- through a parallel torus
  let r : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have hr0 : (r : ℝ) ≠ 0 := by norm_num [r]
  have step2 : AreAmbientIsotopic (E '' range SolidTorus.core)
      (range fun z => torusAt r (β (z, 1))) := by
    have h := (areAmbientIsotopic_core_graph (v := fun _ => (torusAt r 1).2) continuous_const
      fun _ => by rw [norm_torusAt]; norm_num [r]).image_homeomorph E
    convert h using 1
    rw [← range_comp]
    refine congrArg range (funext fun z => Eq.symm ?_)
    show halvedExtension Φ β (torusAt r (z, 1)) = _
    rw [halvedExtension, if_neg (by rw [radius_torusAt]; norm_num [r]), radius_torusAt,
      direction_torusAt hr0]
    rfl
  -- the curve on that torus is linear up to isotopy
  let c : C(Circle, Torus) := ⟨fun z => β (z, 1), by fun_prop⟩
  have hc : IsNontrivialSimpleClosedCurve (range c) := by
    refine ⟨c, (c.continuous.isClosedEmbedding fun z w h =>
      congrArg Prod.fst (β.injective h)).isEmbedding, rfl, fun hn => ?_⟩
    have h := (hn.comp_right (β.symm : C(Torus, Torus))).comp_right ContinuousMap.fst
    exact one_ne_zero (Circle.eq_zero_of_nullhomotopic_zpow (n := 1) (fun z => by simp [c]) h)
  obtain ⟨p, q, hpq, γ, hγ, hγc⟩ := exists_areAmbientIsotopic_torusCurve hc
  obtain ⟨H, hH, hH'⟩ := exists_areIsotopic_collarMotion hγ
  have step3 : AreAmbientIsotopic (range fun z => torusAt r (β (z, 1)))
      (torusAt r '' range (torusCurve p q)) := by
    refine ⟨H, hH, ?_⟩
    rw [← hγc, ← range_comp, ← range_comp, ← range_comp]
    exact congrArg range (funext fun z => hH' _)
  -- its degree along the core is a unit
  have hq : q = 1 ∨ q = -1 := by
    obtain ⟨a, b, hab⟩ := hpq
    let ρ : C(Circle, Circle) := ⟨fun z => (γ (c z)).2 ^ a * (γ (c z)).1 ^ b, by fun_prop⟩
    have hρ : ∀ z, (γ (c z)).1 = ρ z ^ q := fun z => by
      obtain ⟨u, hu⟩ : γ (c z) ∈ range (torusCurve p q) :=
        hγc ▸ mem_image_of_mem γ (mem_range_self z)
      show _ = ((γ (c z)).2 ^ a * (γ (c z)).1 ^ b) ^ q
      rw [← hu]
      show u ^ q = ((u ^ p) ^ a * (u ^ q) ^ b) ^ q
      rw [← zpow_mul, ← zpow_mul, ← zpow_add, show p * a + q * b = 1 by linarith, zpow_one]
    let f₀ : C(Circle, Circle) := ⟨fun z => (Φ (SolidTorus.core z)).1, by fun_prop⟩
    let g₀ : C(Circle, Circle) := ⟨fun z => (Φ.symm (SolidTorus.core z)).1, by fun_prop⟩
    have h1 : f₀.Homotopic (ContinuousMap.fst.comp c) :=
      ⟨⟨⟨fun y => (Φ (torusAt y.1 (y.2, 1))).1,
          continuous_fst.comp (Φ.continuous.comp (continuous_torusAt.comp
            (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))⟩,
        fun z => congrArg (fun u => (Φ u).1) (Prod.ext rfl (Subtype.ext (by
          simp [torusAt, SolidTorus.core]))),
        fun z => by
          show (Φ (torusAt 1 (z, 1))).1 = (β (z, 1)).1
          rw [show torusAt 1 ((z, 1) : Torus) = boundaryMap (z, 1) from
            Prod.ext rfl (Subtype.ext (by simp [torusAt, boundaryMap])), hβ]
          rfl⟩⟩
    have h2 : (ContinuousMap.fst.comp c).Homotopic ⟨fun z => ρ z ^ q, by fun_prop⟩ := by
      obtain ⟨F, -, hF0, hF1⟩ := hγ
      exact ⟨⟨⟨fun y => (F (y.1, c y.2)).2.1, by fun_prop⟩,
        fun z => by simp [hF0], fun z => by simp [hF1, hρ]⟩⟩
    have h3 : (ContinuousMap.id Circle).Homotopic (g₀.comp f₀) := by
      refine ContinuousMap.Homotopic.symm ⟨⟨⟨fun y => (Φ.symm ((Φ (SolidTorus.core y.2)).1,
        ⟨(y.1 : ℝ) • ((Φ (SolidTorus.core y.2)).2 : ℂ), mem_closedBall_zero_iff.2 (by
          rw [norm_smul, Real.norm_of_nonneg y.1.2.1]
          exact mul_le_one₀ y.1.2.2 (norm_nonneg _)
            (mem_closedBall_zero_iff.1 (Φ (SolidTorus.core y.2)).2.2))⟩)).1, by fun_prop⟩,
        fun z => ?_, fun z => ?_⟩⟩
      · simp [f₀, g₀, SolidTorus.core]
      · show (Φ.symm ((Φ (SolidTorus.core z)).1, ⟨((1 : I) : ℝ) • _, _⟩)).1 = z
        simp [SolidTorus.core]
    obtain ⟨θ, d, hd⟩ := exists_eq_exp_mul_zpow g₀
    have h4 := h3.trans ((homotopic_zpow_of_eq_exp_mul hd).comp (h1.trans h2))
    let g : C(Circle, Circle) := ⟨fun z => ρ z ^ d, by fun_prop⟩
    exact Int.isUnit_eq_one_or (isUnit_of_zpow_homotopic_id (n := q) (g := g)
      (fun z => by
        show (ρ z ^ q) ^ d = (ρ z ^ d) ^ q
        rw [← zpow_mul, ← zpow_mul, mul_comm]) h4.symm)
  have hqq : q * q = 1 := by rcases hq with rfl | rfl <;> norm_num
  -- so it is a graph over the core
  have hgraph : torusAt r '' range (torusCurve p q) =
      range fun z => (z, (torusAt r ((z, z ^ (p * q)) : Torus)).2) := by
    rw [← range_comp]
    have hpt : ∀ z : Circle, torusAt r (torusCurve p q z) =
        (z ^ q, (torusAt r ((z ^ q, (z ^ q) ^ (p * q)) : Torus)).2) := fun z => by
      rw [show (z ^ q) ^ (p * q) = z ^ p by
        rw [← zpow_mul, mul_comm p q, ← mul_assoc, hqq, one_mul]]
      rfl
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨z ^ q, (hpt z).symm⟩
    · rintro _ ⟨z, rfl⟩
      refine ⟨z ^ q, (hpt _).trans ?_⟩
      rw [← zpow_mul, hqq, zpow_one]
  have step4 := (areAmbientIsotopic_core_graph
    (v := fun z => (torusAt r ((z, z ^ (p * q)) : Torus)).2)
    (continuous_snd.comp (continuous_torusAt.comp (continuous_const.prodMk (by fun_prop))))
    fun _ => by rw [norm_torusAt]; norm_num [r]).symm
  exact step1.trans (step2.trans (step3.trans (hgraph ▸ step4)))

end Canon

end

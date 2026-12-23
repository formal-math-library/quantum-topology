/-
Coordinates of the plane that join two given coordinates far away.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Topology.SphereMappingClass.Circle

/-!
# Bridging two coordinates of the plane

A homeomorphism `K` of the plane agrees on any closed disc with one that is, far out, the identity
or the reflection `z ↦ -conj z`, which keeps the imaginary part: a homeomorphism fixed far out
makes the image of the disc round, and a twist undoes the map induced on its boundary circle.  So
the imaginary part and the imaginary part after `K` extend from the parts of the plane where they
are small to two coordinates that agree, up to a translation, on a small disc far out.  The analogue
on the cylinder is `Canon.Lemmas.Topology.CylinderBand`.

## Main statements

* `Homeomorph.exists_eqOn_closedBall`: the modification of a homeomorphism of the plane.
* `Homeomorph.exists_band_bridge`: the two coordinates on the plane.
-/

open Filter Metric Set Topology
open scoped ComplexConjugate

noncomputable section

namespace Homeomorph

/-- Two homeomorphisms of the plane that keep the closed unit disc and agree on its boundary glue
to a homeomorphism that is the first one on the disc and the second one outside. -/
theorem exists_glue_closedBall (g T : ℂ ≃ₜ ℂ) (hg : ∀ z, ‖g z‖ ≤ 1 ↔ ‖z‖ ≤ 1)
    (hT : ∀ z, ‖T z‖ ≤ 1 ↔ ‖z‖ ≤ 1) (h : ∀ z, ‖z‖ = 1 → g z = T z) :
    ∃ g' : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ ≤ 1 → g' z = g z) ∧ ∀ z, 1 ≤ ‖z‖ → g' z = T z := by
  have hg' : ∀ z, ‖g.symm z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    rw [← hg, g.apply_symm_apply]
  have hT' : ∀ z, ‖T.symm z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    rw [← hT, T.apply_symm_apply]
  have hns : ∀ z, ‖z‖ = 1 → g.symm z = T.symm z := fun z hz => by
    have h1 : ‖g.symm z‖ = 1 := by
      refine le_antisymm ((hg' z).2 hz.le) ?_
      by_contra h1
      have hnhds : g '' ball 0 1 ∈ 𝓝 z := (g.isOpenMap _ isOpen_ball).mem_nhds
        ⟨g.symm z, mem_ball_zero_iff.2 (not_le.1 h1), g.apply_symm_apply z⟩
      have hsub : g '' ball 0 1 ⊆ closedBall 0 1 := by
        rintro _ ⟨w, hw, rfl⟩
        exact mem_closedBall_zero_iff.2 ((hg w).2 (mem_ball_zero_iff.1 hw).le)
      have hmem : z ∈ interior (closedBall (0 : ℂ) 1) :=
        mem_interior_iff_mem_nhds.2 (mem_of_superset hnhds hsub)
      rw [interior_closedBall (0 : ℂ) one_ne_zero, mem_ball_zero_iff, hz] at hmem
      exact lt_irrefl _ hmem
    rw [T.eq_symm_apply, ← h _ h1, g.apply_symm_apply]
  refine ⟨{ toFun := fun z => if ‖z‖ ≤ 1 then g z else T z
            invFun := fun z => if ‖z‖ ≤ 1 then g.symm z else T.symm z
            left_inv := fun z => ?_
            right_inv := fun z => ?_
            continuous_toFun := Continuous.if_le g.continuous T.continuous continuous_norm
              continuous_const h
            continuous_invFun := Continuous.if_le g.symm.continuous T.symm.continuous
              continuous_norm continuous_const hns }, fun z hz => if_pos hz, fun z hz => ?_⟩
  · by_cases hz : ‖z‖ ≤ 1
    · simp only [if_pos hz, if_pos ((hg z).2 hz), g.symm_apply_apply]
    · simp only [if_neg hz, if_neg (mt (hT z).1 hz), T.symm_apply_apply]
  · by_cases hz : ‖z‖ ≤ 1
    · simp only [if_pos hz, if_pos ((hg' z).2 hz), g.apply_symm_apply]
    · simp only [if_neg hz, if_neg (mt (hT' z).1 hz), T.apply_symm_apply]
  · show (if ‖z‖ ≤ 1 then g z else T z) = T z
    split_ifs with h1
    · exact h z (le_antisymm h1 hz)
    · rfl

/-- A homeomorphism of the plane that keeps the closed unit disc and has degree `1` on its
boundary agrees on the disc with one that is the identity from norm `2` on. -/
theorem exists_eqOn_closedBall_of_degree_eq_one (g : ℂ ≃ₜ ℂ) (hg : ∀ z, ‖g z‖ ≤ 1 ↔ ‖z‖ ≤ 1)
    (θ : Circle ≃ₜ Circle) (hθ : ∀ ζ : Circle, (θ ζ : ℂ) = g ζ)
    (hdeg : Circle.degree (θ : C(Circle, Circle)) = 1) :
    ∃ g' : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ ≤ 1 → g' z = g z) ∧ ∀ z, 2 ≤ ‖z‖ → g' z = z := by
  obtain ⟨H, H0, Hnorm, Hhom, H1⟩ := Circle.exists_norm_preserving_isotopy θ hdeg
  let τ : ℂ → unitInterval := fun z => Set.projIcc 0 1 zero_le_one (2 - ‖z‖)
  have hτc : Continuous τ :=
    continuous_projIcc.comp (continuous_const.sub continuous_norm)
  have hcont : Continuous fun z => H (τ z, z) := H.continuous.comp (hτc.prodMk continuous_id)
  have hbij : Function.Bijective fun z => H (τ z, z) := by
    refine ⟨fun z w hzw => ?_, fun z => ?_⟩
    · have hn : ‖z‖ = ‖w‖ := by
        rw [← Hnorm (τ z) z, ← Hnorm (τ w) w]
        exact congrArg norm hzw
      have hτ : τ w = τ z := by simp only [τ, hn]
      simp only [hτ] at hzw
      exact (Hhom (τ z)).injective hzw
    · obtain ⟨w, hw⟩ := (Hhom (τ z)).surjective z
      refine ⟨w, ?_⟩
      have hn : ‖w‖ = ‖z‖ := by
        rw [← Hnorm (τ z) w]
        exact congrArg norm hw
      have hτ : τ w = τ z := by simp only [τ, hn]
      simp only [hτ]
      exact hw
  let T := (isHomeomorph_of_bijective_of_norm_eq hcont hbij fun z => Hnorm _ z).homeomorph _
  have hT : ∀ z, T z = H (τ z, z) := fun z => rfl
  obtain ⟨g', h1, h2⟩ := exists_glue_closedBall g T hg (fun z => by rw [hT, Hnorm]) fun z hz => by
    have hτ : τ z = 1 := Subtype.ext (by norm_num [τ, Set.coe_projIcc, hz])
    rw [hT, hτ]
    exact ((H1 ⟨z, mem_sphere_zero_iff_norm.2 hz⟩).trans (hθ _)).symm
  refine ⟨g', h1, fun z hz => ?_⟩
  have hτ : τ z = 0 := Set.projIcc_of_le_left _ (by linarith)
  rw [h2 z (by linarith), hT, hτ, H0]

/-- The reflection in the imaginary axis. -/
def reflectRe : ℂ ≃ₜ ℂ :=
  Complex.conjCLE.toHomeomorph.trans (Homeomorph.neg ℂ)

/-- The reflection in the imaginary axis sends `z` to `-conj z`. -/
@[simp]
theorem reflectRe_apply (z : ℂ) : reflectRe z = -conj z :=
  rfl

/-- A homeomorphism of the plane agrees on the closed unit disc with one that is, far out, the
identity or the reflection in the imaginary axis. -/
theorem exists_eqOn_closedBall_one (K : ℂ ≃ₜ ℂ) :
    ∃ (K' : ℂ ≃ₜ ℂ) (b : ℝ), (∀ z, ‖z‖ ≤ 1 → K' z = K z) ∧
      ((∀ z, b ≤ ‖z‖ → K' z = z) ∨ ∀ z, b ≤ ‖z‖ → K' z = -conj z) := by
  obtain ⟨R, hR⟩ := ((isCompact_closedBall (0 : ℂ) 1).image K.continuous).isBounded.subset_ball 0
  obtain ⟨Ψ, hΨfix, hΨimg⟩ := Jordan.exists_homeomorph_image_ball (γ := K) (r := 1)
    (R := max R 2) one_pos (one_lt_two.trans_le (le_max_right _ _)) K.continuous.continuousOn
    K.injective.injOn fun z hz => ball_subset_ball (le_max_left _ _) (hR ⟨z, hz, rfl⟩)
  have hΨs : ∀ z, max R 2 ≤ ‖z‖ → Ψ.symm z = z := fun z hz => by
    rw [Ψ.symm_apply_eq, hΨfix z hz]
  set g : ℂ ≃ₜ ℂ := K.trans Ψ with hgdef
  have hball : g '' ball 0 1 = ball 0 1 := by
    rw [hgdef]
    exact (image_comp Ψ K _).trans hΨimg
  have hcball : g '' closedBall 0 1 = closedBall 0 1 := by
    rw [← closure_ball (0 : ℂ) one_ne_zero, g.image_closure, hball]
  have hg : ∀ z, ‖g z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := fun z => by
    rw [← mem_closedBall_zero_iff, ← mem_closedBall_zero_iff]
    conv_lhs => rw [← hcball]
    exact g.injective.mem_set_image
  have hsph : g '' sphere 0 1 = sphere 0 1 := by
    rw [← frontier_ball (0 : ℂ) one_ne_zero, g.image_frontier, hball]
  obtain ⟨θ, hθ⟩ := exists_circle_restriction g hsph
  have hback : ∀ z, Ψ.symm (g z) = K z := fun z => Ψ.symm_apply_apply (K z)
  rcases Circle.degree_homeomorph θ with hdeg | hdeg
  · obtain ⟨g', h1, h2⟩ := exists_eqOn_closedBall_of_degree_eq_one g hg θ hθ hdeg
    refine ⟨g'.trans Ψ.symm, max R 2, fun z hz => ?_, Or.inl fun z hz => ?_⟩
    · rw [trans_apply, h1 z hz, hback]
    · rw [trans_apply, h2 z ((le_max_right _ _).trans hz), hΨs z hz]
  · let ρ : Circle ≃ₜ Circle :=
      (Homeomorph.inv Circle).trans (Homeomorph.mulLeft (Circle.exp Real.pi))
    have hρdeg : Circle.degree (ρ : C(Circle, Circle)) = -1 := by
      refine Circle.degree_eq_of_lift (F := fun t => Real.pi - t) (by fun_prop) (fun t => ?_)
        (t := 0) (by push_cast; ring)
      simp [ρ, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]
    have hdeg' : Circle.degree ((ρ.trans θ : Circle ≃ₜ Circle) : C(Circle, Circle)) = 1 := by
      have e : ((ρ.trans θ : Circle ≃ₜ Circle) : C(Circle, Circle)) =
          (θ : C(Circle, Circle)).comp (ρ : C(Circle, Circle)) := rfl
      rw [e, Circle.degree_comp, hdeg, hρdeg]
      norm_num
    obtain ⟨g', h1, h2⟩ := exists_eqOn_closedBall_of_degree_eq_one (reflectRe.trans g)
      (fun z => by simp [hg]) (ρ.trans θ)
      (fun ζ => by
        rw [trans_apply, hθ]
        show g ((Circle.exp Real.pi * ζ⁻¹ : Circle) : ℂ) = g (-conj (ζ : ℂ))
        congr 1
        rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Circle.coe_exp, Complex.exp_pi_mul_I,
          neg_one_mul]) hdeg'
    refine ⟨reflectRe.trans (g'.trans Ψ.symm), max R 2, fun z hz => ?_, Or.inr fun z hz => ?_⟩
    · have h : ‖reflectRe z‖ ≤ 1 := by simpa using hz
      rw [trans_apply, trans_apply, h1 _ h, trans_apply, hback]
      simp
    · have h : max R 2 ≤ ‖reflectRe z‖ := by simpa using hz
      rw [trans_apply, trans_apply, h2 _ ((le_max_right _ _).trans h), hΨs _ h, reflectRe_apply]

/-- A homeomorphism of the plane agrees on any given disc about the origin with one that is, far
out, the identity or the reflection in the imaginary axis. -/
theorem exists_eqOn_closedBall (K : ℂ ≃ₜ ℂ) {r : ℝ} (hr : 0 < r) :
    ∃ (K' : ℂ ≃ₜ ℂ) (b : ℝ), (∀ z, ‖z‖ ≤ r → K' z = K z) ∧
      ((∀ z, b ≤ ‖z‖ → K' z = z) ∨ ∀ z, b ≤ ‖z‖ → K' z = -conj z) := by
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  let D : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (r : ℂ) hr'
  have hD : ∀ z, D.symm z = (r : ℂ)⁻¹ * z := fun z => rfl
  have hnorm : ∀ z, ‖D.symm z‖ = ‖z‖ / r := fun z => by
    rw [hD, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
  obtain ⟨K', b, h1, h2⟩ := exists_eqOn_closedBall_one (D.trans (K.trans D.symm))
  refine ⟨D.symm.trans (K'.trans D), r * b, fun z hz => ?_, ?_⟩
  · have h : ‖D.symm z‖ ≤ 1 := by rwa [hnorm, div_le_one hr]
    simp only [trans_apply]
    rw [h1 _ h]
    simp only [trans_apply, apply_symm_apply]
  · have h : ∀ z, r * b ≤ ‖z‖ → b ≤ ‖D.symm z‖ := fun z hz => by
      rwa [hnorm, le_div_iff₀ hr, mul_comm]
    refine h2.imp (fun h2 z hz => ?_) fun h2 z hz => ?_
    · simp only [trans_apply]
      rw [h2 _ (h z hz), apply_symm_apply]
    · simp only [trans_apply]
      rw [h2 _ (h z hz), hD, map_mul, map_inv₀, Complex.conj_ofReal]
      show (r : ℂ) * -((r : ℂ)⁻¹ * conj z) = -conj z
      rw [mul_neg, mul_inv_cancel_left₀ hr']

/-- For `a < b` and `a < c` an increasing homeomorphism of the line is the identity up to `a` and
the translation carrying `b` to `c` from `b` on. -/
theorem exists_bridge_real {a b c : ℝ} (hab : a < b) (hac : a < c) :
    ∃ ψ : ℝ ≃ₜ ℝ, (∀ t, t ≤ a → ψ t = t) ∧ ∀ t, b ≤ t → ψ t = t + (c - b) := by
  let d : ℝ := (c - b) / (b - a)
  have hd : -1 < d := by
    rw [lt_div_iff₀ (sub_pos.2 hab)]
    linarith
  let F : ℝ → ℝ := fun t => t + d * (max a (min t b) - a)
  have hlo : ∀ t, t ≤ a → F t = t := fun t ht => by
    simp [F, min_eq_left (ht.trans hab.le), max_eq_left ht]
  have hhi : ∀ t, b ≤ t → F t = t + (c - b) := fun t ht => by
    simp only [F, d, min_eq_right ht, max_eq_right hab.le]
    rw [div_mul_cancel₀ _ (sub_pos.2 hab).ne']
  have hmono : StrictMono F := by
    intro x y hxy
    have hq1 : max a (min x b) ≤ max a (min y b) :=
      max_le_max le_rfl (min_le_min hxy.le le_rfl)
    have hq2 : max a (min y b) - max a (min x b) ≤ y - x := by
      rcases le_total y b with hy | hy <;> rcases le_total x b with hx | hx <;>
        simp only [min_eq_left, min_eq_right, hx, hy] <;>
        rcases max_cases a x with ⟨e1, h1⟩ | ⟨e1, h1⟩ <;>
        rcases max_cases a y with ⟨e2, h2⟩ | ⟨e2, h2⟩ <;>
        rcases max_cases a b with ⟨e3, h3⟩ | ⟨e3, h3⟩ <;>
        linarith
    simp only [F]
    nlinarith [mul_nonneg (neg_lt_iff_pos_add.1 hd).le (sub_nonneg.2 hq1)]
  have hcont : Continuous F := by fun_prop
  have hsurj : Function.Surjective F := hcont.surjective
    ((tendsto_atTop_add_const_right atTop (c - b) tendsto_id).congr'
      ((eventually_ge_atTop b).mono fun t ht => (hhi t ht).symm))
    (tendsto_id.congr' ((eventually_le_atBot a).mono fun t ht => (hlo t ht).symm))
  exact ⟨(hmono.orderIsoOfSurjective F hsurj).toHomeomorph, hlo, hhi⟩

/-- **Bridging two coordinates of the plane.**  For a homeomorphism `K` of the plane there are
homeomorphisms `m`, `m'` and `f` such that `m` is the identity on the closed unit disc, `m'` is `K`
on the preimage of that disc, and on the disc moved by `f` both `m` and `m'` are the contraction
by `1 / 4` followed by the translation by `5 i`, the second one possibly after the reflection in
the imaginary axis. -/
theorem exists_band_bridge (K : ℂ ≃ₜ ℂ) :
    ∃ m m' f : ℂ ≃ₜ ℂ, (∀ z, ‖z‖ ≤ 1 → m z = z) ∧ (∀ z, ‖K z‖ ≤ 1 → m' z = K z) ∧
      (∀ z, ‖z‖ ≤ 1 → m (f z) = 5 * Complex.I + z / 4) ∧
      ((∀ z, ‖z‖ ≤ 1 → m' (f z) = 5 * Complex.I + z / 4) ∨
        ∀ z, ‖z‖ ≤ 1 → m' (f z) = 5 * Complex.I - conj z / 4) := by
  obtain ⟨r, hr⟩ :=
    (K.isCompact_preimage.2 (isCompact_closedBall (0 : ℂ) 1)).isBounded.subset_closedBall 0
  obtain ⟨K', b, hK', hout⟩ := exists_eqOn_closedBall K (zero_lt_one.trans_le (le_max_right r 1))
  set N : ℝ := max b 0 + 6 with hN
  have hN6 : 6 ≤ N := by linarith [le_max_right b 0]
  obtain ⟨ψ, hlo, hhi⟩ := exists_bridge_real (a := 2) (b := N - 1 / 4) (c := 5 - 1 / 4)
    (by linarith) (by norm_num)
  let e : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph
  let m : ℂ ≃ₜ ℂ := e.trans (((Homeomorph.refl ℝ).prodCongr ψ).trans e.symm)
  have hm : ∀ z : ℂ, m z = ⟨z.re, ψ z.im⟩ := fun z => by
    apply Complex.ext <;> simp [m, e]
  have him : ∀ z : ℂ, ‖z‖ ≤ 1 → m z = z := fun z hz => by
    rw [hm, hlo _ (by linarith [(abs_le.1 ((Complex.abs_im_le_norm z).trans hz)).2])]
  let f : ℂ ≃ₜ ℂ :=
    (Homeomorph.mulLeft₀ (4 : ℂ)⁻¹ (by norm_num)).trans (Homeomorph.addLeft ((N : ℂ) * Complex.I))
  have hf : ∀ z, f z = (N : ℂ) * Complex.I + z / 4 := fun z => by
    simp [f, div_eq_inv_mul]
  have hfim : ∀ z, (f z).im = N + z.im / 4 := fun z => by simp [hf]
  have hband : ∀ z : ℂ, ‖z‖ ≤ 1 → N - 1 / 4 ≤ (f z).im := fun z hz => by
    rw [hfim]
    linarith [(abs_le.1 ((Complex.abs_im_le_norm z).trans hz)).1]
  have hfb : ∀ z : ℂ, ‖z‖ ≤ 1 → b ≤ ‖f z‖ := fun z hz => by
    linarith [hband z hz, Complex.abs_im_le_norm (f z), le_abs_self (f z).im, le_max_left b 0]
  have hψ : ∀ z : ℂ, ‖z‖ ≤ 1 → ψ (f z).im = 5 + z.im / 4 := fun z hz => by
    rw [hhi _ (hband z hz), hfim]
    ring
  refine ⟨m, K'.trans m, f, him, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · have h : ‖z‖ ≤ max r 1 := (mem_closedBall_zero_iff.1
      (hr (show z ∈ K ⁻¹' closedBall 0 1 from mem_closedBall_zero_iff.2 hz))).trans
        (le_max_left _ _)
    rw [trans_apply, hK' z h, him _ hz]
  · rw [hm, hψ z hz]
    apply Complex.ext <;> simp [hf]
  · refine hout.imp (fun hout z hz => ?_) fun hout z hz => ?_
    · rw [trans_apply, hout _ (hfb z hz), hm, hψ z hz]
      apply Complex.ext <;> simp [hf]
    · rw [trans_apply, hout _ (hfb z hz), hm]
      have h : (-conj (f z)).im = (f z).im := by simp
      rw [h, hψ z hz]
      apply Complex.ext <;> simp [hf, neg_div, map_ofNat]

end Homeomorph

end

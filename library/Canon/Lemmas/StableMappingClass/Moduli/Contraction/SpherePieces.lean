/-
A sphere without one or two small coordinate discs.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Assemble
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Plane
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Sphere

/-!
# A sphere without small discs

A compact connected Riemann surface of genus zero, less a small open coordinate disc, is a
closed disc, and less two such discs an annulus, with the rims as boundary circles.

## Main results

* `StableMappingClass.Moduli.eventually_exists_disc_compl`
* `StableMappingClass.Moduli.eventually_exists_cylinder_compl`
-/

open Set Function Metric Filter Topology Bornology
open scoped Manifold ContDiff Pointwise unitInterval

noncomputable section

namespace StableMappingClass.Moduli

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X]

/-- Inversion conjugates a homeomorphism of the plane fixing zero and linear far out to a
homeomorphism. -/
private theorem continuous_inv_conj {Φ : ℂ ≃ₜ ℂ} {a : ℝ} {c : ℂ} (ha : 0 < a) (h0 : Φ 0 = 0)
    (hlin : ∀ v, a ≤ ‖v‖ → Φ v = c * v) : Continuous fun v => (Φ v⁻¹)⁻¹ := by
  refine continuous_iff_continuousAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · have he : (fun v : ℂ => (Φ v⁻¹)⁻¹) =ᶠ[𝓝 0] fun v => c⁻¹ * v := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.2 ha)] with v hv
      rcases eq_or_ne v 0 with rfl | hv0
      · simp [h0]
      · rw [mem_ball_zero_iff] at hv
        rw [hlin v⁻¹ ?_, mul_inv, inv_inv]
        rw [norm_inv]
        exact (le_inv_comm₀ ha (norm_pos_iff.2 hv0)).2 hv.le
    exact (continuous_const_mul c⁻¹).continuousAt.congr he.symm
  · refine ((Φ.continuous.continuousAt.comp (continuousAt_inv₀ hv))).inv₀ fun h => ?_
    exact inv_ne_zero hv (Φ.injective (h.trans h0.symm))

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- In the plane coordinate off `p` a punctured coordinate disc at `p` consists of the reciprocals
of its image under the coordinate change. -/
private theorem symm_mem_image_ball {p : X} {ψ e : OpenPartialHomeomorph X ℂ} (hs : ψ.source = {p}ᶜ)
    (ht : ψ.target = univ) (hp : p ∈ e.source) (he0 : e p = 0) {R : ℝ} {q : ℂ → ℂ}
    (hRt : ball 0 R ⊆ e.target) (hq0 : q 0 = 0)
    (hq : ∀ v ∈ ball (0 : ℂ) R, v ≠ 0 → ψ (e.symm v) ≠ 0 ∧ q v = (ψ (e.symm v))⁻¹) {r : ℝ}
    (hr : r < R) (w : ℂ) {S : Set ℂ} (hS : S ⊆ closedBall 0 r) :
    ψ.symm w ∈ e.symm '' S ↔ w ≠ 0 ∧ w⁻¹ ∈ q '' S := by
  have hwt : w ∈ ψ.target := ht.symm.subset (mem_univ w)
  have hwp : ψ.symm w ≠ p := by
    have := ψ.map_target hwt
    rwa [hs] at this
  have hSR : S ⊆ ball 0 R := hS.trans (closedBall_subset_ball hr)
  constructor
  · rintro ⟨v, hv, hve⟩
    have hv0 : v ≠ 0 := fun h => hwp (by rw [← hve, h, ← he0, e.left_inv hp])
    obtain ⟨h1, h2⟩ := hq v (hSR hv) hv0
    rw [hve, ψ.right_inv hwt] at h1 h2
    exact ⟨h1, v, hv, h2⟩
  · rintro ⟨hw, v, hv, hve⟩
    have hv0 : v ≠ 0 := fun h => inv_ne_zero hw (by rw [← hve, h, hq0])
    obtain ⟨h1, h2⟩ := hq v (hSR hv) hv0
    refine ⟨v, hv, ?_⟩
    have hvs : e.symm v ∈ ψ.source := by
      rw [hs]
      exact fun h => hv0 (by rw [← e.right_inv (hRt (hSR hv)), h, he0])
    rw [← ψ.left_inv hvs, show ψ (e.symm v) = w from inv_injective (h2.symm.trans hve)]

/-- A homeomorphism which is `q` after scaling on the closed unit disc gives the images under `q`
of the disc and of the circle of that radius. -/
private theorem image_scale {Φ : ℂ ≃ₜ ℂ} {q : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hin : ∀ v, ‖v‖ ≤ 1 → Φ v = q (r * v)) :
    q '' ball 0 r = Φ '' ball 0 1 ∧ q '' sphere 0 r = Φ '' sphere 0 1 := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have key : ∀ S : Set ℂ, S ⊆ closedBall 0 1 → q '' ((r : ℂ) • S) = Φ '' S := fun S hS => by
    rw [← image_smul, image_image]
    exact image_congr fun v hv => (hin v (mem_closedBall_zero_iff.1 (hS hv))).symm
  constructor
  · rw [← key _ ball_subset_closedBall, _root_.smul_ball hr0, smul_zero, Complex.norm_real,
      Real.norm_of_nonneg hr.le, mul_one]
  · rw [← key _ sphere_subset_closedBall, smul_sphere (r : ℂ) (0 : ℂ) zero_le_one, smul_zero,
      Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]

/-- A homeomorphism linear with factor `c` outside the disc of radius `a`, where `|c| a = 1`,
carries that disc and its circle to the unit disc and circle. -/
private theorem norm_apply_iff {Φ : ℂ ≃ₜ ℂ} {a : ℝ} {c : ℂ}
    (hlin : ∀ v, a ≤ ‖v‖ → Φ v = c * v) (hca : ‖c‖ * a = 1) (v : ℂ) :
    (‖Φ v‖ ≤ 1 ↔ ‖v‖ ≤ a) ∧ (‖Φ v‖ = 1 ↔ ‖v‖ = a) := by
  have hc : 0 < ‖c‖ := (norm_nonneg c).lt_of_ne fun h => by simp [← h] at hca
  by_cases hv : a ≤ ‖v‖
  · rw [hlin v hv, norm_mul, ← hca]
    exact ⟨mul_le_mul_iff_of_pos_left hc, mul_right_inj' hc.ne'⟩
  · have hlt : ‖Φ v‖ < 1 := by
      by_contra h
      rw [not_lt, ← hca, ← le_div_iff₀' hc, ← norm_div] at h
      have he : Φ (Φ v / c) = Φ v :=
        (hlin _ h).trans (mul_div_cancel₀ _ (norm_pos_iff.1 hc))
      exact hv (Φ.injective he ▸ h)
    exact ⟨iff_of_true hlt.le (not_le.1 hv).le, iff_of_false hlt.ne (not_le.1 hv).ne⟩

omit [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- **A sphere less a small coordinate disc is a disc.** -/
private theorem eventually_disc_of_coordinate {p : X} {ψ e : OpenPartialHomeomorph X ℂ}
    (hs : ψ.source = {p}ᶜ) (ht : ψ.target = univ) (hp : p ∈ e.source) (he0 : e p = 0) {R : ℝ}
    {q : ℂ → ℂ} (hR : 0 < R) (hRt : ball 0 R ⊆ e.target) (hqd : DifferentiableOn ℂ q (ball 0 R))
    (hq0 : q 0 = 0) (hd : deriv q 0 ≠ 0)
    (hq : ∀ v ∈ ball (0 : ℂ) R, v ≠ 0 → ψ (e.symm v) ≠ 0 ∧ q v = (ψ (e.symm v))⁻¹) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a : C(closedBall (0 : ℂ) 1, X), Injective a ∧
      range a = (e.symm '' ball 0 r)ᶜ ∧ a '' {w | ‖(w : ℂ)‖ = 1} = e.symm '' sphere 0 r := by
  filter_upwards [eventually_exists_homeomorph_round hR hqd hq0 hd, Ioo_mem_nhdsGT hR]
    with r hΦ hr
  obtain ⟨Φ, a, c, ha, -, h0, hin, hlin, -⟩ := hΦ
  obtain ⟨hball, hsphere⟩ := image_scale hr.1 hin
  let k : ℂ → ℂ := fun v => (Φ v⁻¹)⁻¹
  have hk : Continuous k := continuous_inv_conj (one_pos.trans ha) h0 hlin
  have hkb : Bijective k :=
    inv_involutive.bijective.comp (Φ.bijective.comp inv_involutive.bijective)
  have hwt : ∀ w, w ∈ ψ.target := fun w => ht.symm.subset (mem_univ w)
  let d : C(closedBall (0 : ℂ) 1, X) := ⟨fun v => ψ.symm (k v),
    ψ.continuousOn_symm.comp_continuous (hk.comp continuous_subtype_val) fun v => hwt _⟩
  have hmem : ∀ v : ℂ, ψ.symm (k v) ∈ e.symm '' ball 0 r ↔ 1 < ‖v‖ := fun v => by
    rw [symm_mem_image_ball hs ht hp he0 hRt hq0 hq hr.2 _ ball_subset_closedBall, hball]
    rcases eq_or_ne v 0 with rfl | hv
    · simp [k, h0]
    simp only [k, ne_eq, inv_eq_zero, inv_inv, Φ.injective.mem_set_image, mem_ball_zero_iff,
      norm_inv]
    rw [inv_lt_one₀ (norm_pos_iff.2 hv)]
    exact ⟨And.right, fun h => ⟨fun h' => inv_ne_zero hv (Φ.injective (h'.trans h0.symm)), h⟩⟩
  refine ⟨d, fun v w h => Subtype.ext (hkb.1 (ψ.symm.injOn (hwt _) (hwt _) h)), ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨v, rfl⟩ h
      exact ((hmem v).1 h).not_ge (mem_closedBall_zero_iff.1 v.2)
    · intro hx
      have hxp : x ∈ ψ.source := by
        rw [hs]
        refine fun h => hx ⟨0, mem_ball_self hr.1, ?_⟩
        rw [h, ← he0, e.left_inv hp]
      obtain ⟨v, hv⟩ := hkb.2 (ψ x)
      have hxv : ψ.symm (k v) = x := by rw [hv, ψ.left_inv hxp]
      refine ⟨⟨v, mem_closedBall_zero_iff.2 (not_lt.1 fun h => ?_)⟩, hxv⟩
      exact hx (hxv ▸ (hmem v).2 h)
  · have hsp : ∀ v : ℂ, ψ.symm (k v) ∈ e.symm '' sphere 0 r ↔ ‖v‖ = 1 := fun v => by
      rw [symm_mem_image_ball hs ht hp he0 hRt hq0 hq hr.2 _ sphere_subset_closedBall, hsphere]
      rcases eq_or_ne v 0 with rfl | hv
      · simp [k, h0]
      simp only [k, ne_eq, inv_eq_zero, inv_inv, Φ.injective.mem_set_image,
        mem_sphere_zero_iff_norm, norm_inv, inv_eq_one]
      exact ⟨And.right, fun h => ⟨fun h' => inv_ne_zero hv (Φ.injective (h'.trans h0.symm)), h⟩⟩
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact (hsp v).2 hv
    · rintro hx
      have hxp : x ∈ ψ.source := by
        rw [hs]
        rintro rfl
        obtain ⟨v, hv, hve⟩ := hx
        have hvR : v ∈ ball 0 R :=
          mem_ball_zero_iff.2 ((mem_sphere_zero_iff_norm.1 hv).trans_lt hr.2)
        rw [mem_sphere_zero_iff_norm, show v = 0 by rw [← e.right_inv (hRt hvR), hve, he0],
          norm_zero] at hv
        exact hr.1.ne hv
      obtain ⟨v, hv⟩ := hkb.2 (ψ x)
      have hxv : ψ.symm (k v) = x := by rw [hv, ψ.left_inv hxp]
      have h1 := (hsp v).1 (hxv.symm ▸ hx)
      exact ⟨⟨v, mem_closedBall_zero_iff.2 h1.le⟩, h1, hxv⟩

/-- **A surface of genus zero less a small coordinate disc is a closed disc.** -/
theorem eventually_exists_disc_compl (hg : Surface.genus X = 0) {p : X}
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (hp : p ∈ e.source) (he0 : e p = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a : C(closedBall (0 : ℂ) 1, X), Injective a ∧
      range a = (e.symm '' ball 0 r)ᶜ ∧ a '' {w | ‖(w : ℂ)‖ = 1} = e.symm '' sphere 0 r := by
  obtain ⟨ψ, hψ, hs, ht, hlim⟩ := exists_coordinate_compl_singleton hg p
  obtain ⟨R, q, hR, hRt, hqd, -, hq0, hd, hq⟩ := exists_inverse_coordinate hψ hs hlim he hp he0
  exact eventually_disc_of_coordinate hs ht hp he0 hR hRt hqd hq0 hd hq

omit [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] in
/-- In a plane coordinate off `p` a small coordinate disc at another point is a disc. -/
private theorem exists_change {p p' : X} {ψ e : OpenPartialHomeomorph X ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hs : ψ.source = {p}ᶜ) (hne : p' ≠ p)
    (hψ0 : ψ p' = 0) (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hp : p' ∈ e.source)
    (he0 : e p' = 0) :
    ∃ R : ℝ, 0 < R ∧ ball 0 R ⊆ e.target ∧ (∀ v ∈ ball (0 : ℂ) R, e.symm v ∈ ψ.source) ∧
      DifferentiableOn ℂ (ψ ∘ e.symm) (ball 0 R) ∧ (ψ ∘ e.symm) 0 = 0 ∧
      deriv (ψ ∘ e.symm) 0 ≠ 0 := by
  have he0' : e.symm 0 = p' := by rw [← he0, e.left_inv hp]
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.1
    (e.symm.continuousOn.isOpen_inter_preimage e.open_target ψ.open_source) 0
    ⟨he0 ▸ e.map_source hp, show e.symm 0 ∈ ψ.source by rw [he0', hs]; exact hne⟩
  have hd : DifferentiableOn ℂ (ψ ∘ e.symm) (ball 0 R) :=
    ((contMDiffOn_of_mem_maximalAtlas hψ).mdifferentiableOn (n := ω) (by simp) |>.comp
      (((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (n := ω) (by simp)).mono
        fun v hv => (hRt hv).1) fun v hv => (hRt hv).2).differentiableOn
  have hinj : InjOn (ψ ∘ e.symm) (ball 0 R) := fun v hv w hw h =>
    e.symm.injOn (hRt hv).1 (hRt hw).1 (ψ.injOn (hRt hv).2 (hRt hw).2 h)
  exact ⟨R, hR, fun v hv => (hRt hv).1, fun v hv => (hRt hv).2, hd,
    by rw [comp_apply, he0', hψ0],
    deriv_ne_zero_of_injOn isOpen_ball hd hinj (mem_ball_self hR)⟩

/-- **A surface of genus zero less two small coordinate discs is an annulus.** -/
theorem eventually_exists_cylinder_compl (hg : Surface.genus X = 0) {p p' : X} (hne : p' ≠ p)
    {e e' : OpenPartialHomeomorph X ℂ} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X)
    (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hp : p ∈ e.source) (he0 : e p = 0)
    (hp' : p' ∈ e'.source) (he0' : e' p' = 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ b : C(Circle × I, X), Injective b ∧
      range b = (e.symm '' ball 0 r ∪ e'.symm '' ball 0 r)ᶜ ∧
      b '' {w | w.2 = 0} = e.symm '' sphere 0 r ∧ b '' {w | w.2 = 1} = e'.symm '' sphere 0 r := by
  obtain ⟨ψ₀, hψ₀, hs₀, ht₀, hlim₀⟩ := exists_coordinate_compl_singleton hg p
  -- the plane coordinate vanishing at `p'`
  set ψ := ψ₀.transHomeomorph (affineHomeomorph (-ψ₀ p') (one_ne_zero (α := ℂ))) with hψdef
  have hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X :=
    transHomeomorph_affine_mem_maximalAtlas hψ₀ _ one_ne_zero
  have hψe : ∀ x, ψ x = -ψ₀ p' + 1 * ψ₀ x := fun x => rfl
  have hs : ψ.source = {p}ᶜ := hs₀
  have ht : ψ.target = univ := by
    rw [hψdef, OpenPartialHomeomorph.transHomeomorph_target, ht₀, preimage_univ]
  have hlim : Tendsto ψ (𝓝[≠] p) (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
    intro M
    filter_upwards [(tendsto_norm_atTop_iff_cobounded.2 hlim₀).eventually_ge_atTop
      (M + ‖ψ₀ p'‖)] with x hx
    have h2 := norm_sub_norm_le (ψ₀ x) (ψ₀ p')
    rw [hψe, one_mul, neg_add_eq_sub]
    linarith
  obtain ⟨R, q, hR, hRt, hqd, -, hq0, hd, hq⟩ := exists_inverse_coordinate hψ hs hlim he hp he0
  obtain ⟨R', hR', -, hmaps', hqd', hq0', hd'⟩ := exists_change hψ hs hne
    (by rw [hψe, one_mul, neg_add_cancel]) he' hp' he0'
  filter_upwards [eventually_exists_homeomorph_round hR hqd hq0 hd,
    eventually_exists_homeomorph_round hR' hqd' hq0' hd', Ioo_mem_nhdsGT (lt_min hR hR')]
    with r hΦ hΦ' hr
  obtain ⟨Φ, a, c, ha, -, h0, hin, hlin, hca⟩ := hΦ
  obtain ⟨Φ', a', c', ha', -, -, hin', hlin', hca'⟩ := hΦ'
  obtain ⟨hball, hsphere⟩ := image_scale hr.1 hin
  obtain ⟨hball', hsphere'⟩ := image_scale hr.1 hin'
  have hrR : r < R := hr.2.trans_le (min_le_left _ _)
  have hrR' : r < R' := hr.2.trans_le (min_le_right _ _)
  have hwt : ∀ w, w ∈ ψ.target := fun w => ht.symm.subset (mem_univ w)
  have hmem : ∀ w {S : Set ℂ}, S ⊆ closedBall 0 r →
      (ψ.symm w ∈ e.symm '' S ↔ w ≠ 0 ∧ w⁻¹ ∈ q '' S) := fun w _ hS =>
    symm_mem_image_ball hs ht hp he0 hRt hq0 hq hrR w hS
  have hmem' : ∀ w {S : Set ℂ}, S ⊆ closedBall 0 r →
      (ψ.symm w ∈ e'.symm '' S ↔ w ∈ (ψ ∘ e'.symm) '' S) := fun w _ hS => by
    constructor
    · rintro ⟨v, hv, hve⟩
      exact ⟨v, hv, by rw [comp_apply, hve, ψ.right_inv (hwt w)]⟩
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v, hv, (ψ.left_inv (hmaps' v (closedBall_subset_ball hrR' (hS hv)))).symm⟩
  have hcont : Continuous ψ.symm :=
    continuousOn_univ.1 (ψ.continuousOn_symm.mono ht.symm.subset)
  have hinjψ : Injective ψ.symm := fun v w h => ψ.symm.injOn (hwt v) (hwt w) h
  -- the half round `p'`
  obtain ⟨b', hb', hbr', hb0', hb1'⟩ := exists_cylinder_image (f := ψ.symm ∘ Φ') one_pos ha'
    (hcont.comp Φ'.continuous).continuousOn ((hinjψ.comp Φ'.injective).injOn)
  -- the half round `p`
  have hΦne : ∀ v : ℂ, 1 ≤ ‖v‖ → Φ v ≠ 0 := fun v hv h => by
    rw [Φ.injective (h.trans h0.symm), norm_zero] at hv
    linarith
  obtain ⟨b, hb, hbr, hb0, hb1⟩ := exists_cylinder_image (f := fun v => ψ.symm (Φ v)⁻¹)
    one_pos ha (hcont.comp_continuousOn (Φ.continuous.continuousOn.inv₀
      fun v hv => hΦne v hv.1)) fun v _ w _ h => Φ.injective (inv_injective (hinjψ h))
  obtain ⟨b₁, hb₁, hbr₁, hb₁0, hb₁1⟩ := exists_cylinder_reverse hb
  -- their ends
  have hsp : (fun v => ψ.symm (Φ v)⁻¹) '' sphere 0 1 = e.symm '' sphere 0 r := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hv
      refine (hmem _ sphere_subset_closedBall).2 ⟨inv_ne_zero (hΦne v hv.ge), ?_⟩
      rw [inv_inv, hsphere]
      exact mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 hv)
    · intro hx
      have hxs : x ∈ ψ.source := by
        rw [hs]
        rintro rfl
        obtain ⟨v, hv, hve⟩ := hx
        have hvR := mem_sphere_zero_iff_norm.1 hv
        have : v = 0 := by
          rw [← e.right_inv (hRt (mem_ball_zero_iff.2 (hvR.trans_lt hrR))), hve, he0]
        rw [this, norm_zero] at hvR
        exact hr.1.ne hvR
      rw [← ψ.left_inv hxs] at hx ⊢
      obtain ⟨-, hx⟩ := (hmem _ sphere_subset_closedBall).1 hx
      rw [hsphere] at hx
      obtain ⟨v, hv, hve⟩ := hx
      exact ⟨v, hv, by simp only [hve, inv_inv]⟩
  have hsp' : (ψ.symm ∘ Φ') '' sphere 0 1 = e'.symm '' sphere 0 r := by
    rw [image_comp, ← hsphere']
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hmem' _ sphere_subset_closedBall).2 hw
    · rintro ⟨v, hv, rfl⟩
      have hvs := hmaps' v (closedBall_subset_ball hrR' (sphere_subset_closedBall hv))
      exact ⟨_, ⟨v, hv, rfl⟩, ψ.left_inv hvs⟩
  have hmid : (fun v => ψ.symm (Φ v)⁻¹) '' sphere 0 a = ψ.symm '' sphere 0 1 ∧
      (ψ.symm ∘ Φ') '' sphere 0 a' = ψ.symm '' sphere 0 1 := by
    constructor <;> ext x <;> constructor
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      rw [norm_inv, (norm_apply_iff hlin hca v).2.2 (mem_sphere_zero_iff_norm.1 hv), inv_one]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, hv⟩ := Φ.surjective w⁻¹
      refine ⟨v, mem_sphere_zero_iff_norm.2 ((norm_apply_iff hlin hca v).2.1 ?_),
        by simp only [hv, inv_inv]⟩
      rw [hv, norm_inv, mem_sphere_zero_iff_norm.1 hw, inv_one]
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, mem_sphere_zero_iff_norm.2
        ((norm_apply_iff hlin' hca' v).2.2 (mem_sphere_zero_iff_norm.1 hv)), rfl⟩
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨v, rfl⟩ := Φ'.surjective w
      exact ⟨v, mem_sphere_zero_iff_norm.2
        ((norm_apply_iff hlin' hca' v).2.1 (mem_sphere_zero_iff_norm.1 hw)), rfl⟩
  obtain ⟨d, hd₁, hdr, hd0, hd1⟩ := exists_cylinder_append hb₁ hb'
    (hb₁1.trans (hb0.trans (hmid.1.trans (hmid.2.symm.trans hb0'.symm)))) (by
      rw [hbr₁, hbr, hbr', hb₁1, hb0, hmid.1]
      rintro _ ⟨⟨v, hv, rfl⟩, w, hw, hwe⟩
      have he1 : Φ' w = (Φ v)⁻¹ := hinjψ hwe
      have h1 := (norm_apply_iff hlin' hca' w).1.2 hw.2
      have h2 := (norm_apply_iff hlin hca v).1.2 hv.2
      rw [he1, norm_inv] at h1
      refine ⟨_, mem_sphere_zero_iff_norm.2 ?_, rfl⟩
      have h3 : 0 < ‖Φ v‖ := norm_pos_iff.2 (hΦne v hv.1)
      rw [norm_inv, le_antisymm h2 ((inv_le_one₀ h3).1 h1), inv_one])
  refine ⟨d, hd₁, ?_, hd0.trans (hb₁0.trans (hb1.trans hsp)), hd1.trans (hb1'.trans hsp')⟩
  rw [hdr, hbr₁, hbr, hbr']
  ext x
  constructor
  · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩) (h | h)
    · obtain ⟨-, h⟩ := (hmem _ ball_subset_closedBall).1 h
      rw [inv_inv, hball, Φ.injective.mem_set_image, mem_ball_zero_iff] at h
      exact h.not_ge hv.1
    · rw [hmem' _ ball_subset_closedBall, hball'] at h
      obtain ⟨u, hu, hue⟩ := h
      rw [mem_ball_zero_iff] at hu
      have h2 := (norm_apply_iff hlin hca v).1.2 hv.2
      have h3 := (norm_apply_iff hlin' hca' u).1.2 (hu.le.trans ha'.le)
      rw [hue, norm_inv] at h3
      have h4 : ‖Φ' u‖ = 1 := by
        rw [hue, norm_inv, le_antisymm h2 ((inv_le_one₀ (norm_pos_iff.2 (hΦne v hv.1))).1 h3),
          inv_one]
      exact (hu.trans ha').ne ((norm_apply_iff hlin' hca' u).2.1 h4)
    · obtain ⟨h0', h⟩ := (hmem _ ball_subset_closedBall).1 h
      rw [hball] at h
      obtain ⟨u, hu, hue⟩ := h
      rw [mem_ball_zero_iff] at hu
      have h2 := (norm_apply_iff hlin' hca' v).1.2 hv.2
      have h3 := (norm_apply_iff hlin hca u).1.2 (hu.le.trans ha.le)
      rw [hue, norm_inv] at h3
      have h4 : ‖Φ u‖ = 1 := by
        rw [hue, norm_inv,
          le_antisymm h2 ((inv_le_one₀ (norm_pos_iff.2 h0')).1 h3), inv_one]
      exact (hu.trans ha).ne ((norm_apply_iff hlin hca u).2.1 h4)
    · rw [comp_apply, hmem' _ ball_subset_closedBall, hball', Φ'.injective.mem_set_image,
        mem_ball_zero_iff] at h
      exact h.not_ge hv.1
  · intro hx
    have hxs : x ∈ ψ.source := by
      rw [hs]
      refine fun h => hx (.inl ⟨0, mem_ball_self hr.1, ?_⟩)
      rw [h, ← he0, e.left_inv hp]
    rw [← ψ.left_inv hxs] at hx ⊢
    generalize ψ x = w at hx
    by_cases hw : ‖w‖ ≤ 1
    · obtain ⟨v, rfl⟩ := Φ'.surjective w
      refine .inr ⟨v, ⟨not_lt.1 fun hv => hx (.inr ?_), (norm_apply_iff hlin' hca' v).1.1 hw⟩, rfl⟩
      rw [hmem' _ ball_subset_closedBall, hball']
      exact mem_image_of_mem _ (mem_ball_zero_iff.2 hv)
    · have hw0 : w ≠ 0 := fun h => hw (by simp [h])
      obtain ⟨v, hv⟩ := Φ.surjective w⁻¹
      refine .inl ⟨v, ⟨not_lt.1 fun hv' => hx (.inl ((hmem _ ball_subset_closedBall).2 ⟨hw0, ?_⟩)),
        (norm_apply_iff hlin hca v).1.1 ?_⟩, by simp only [hv, inv_inv]⟩
      · rw [hball, ← hv]
        exact mem_image_of_mem _ (mem_ball_zero_iff.2 hv')
      · rw [hv, norm_inv]
        exact inv_le_one_of_one_le₀ (not_le.1 hw).le

end StableMappingClass.Moduli

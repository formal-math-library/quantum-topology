/-
The vertical annulus of the thickened torus has no boundary compressing disc.
-/
import Canon.Lemmas.Jordan.AnnulusFilling
import Canon.Lemmas.Jordan.Ladder
import Canon.Lemmas.Manifold3.VerticalAnnulus
import Canon.Manifold3.EssentialByDiscs

/-!
# Boundary compressing discs of the vertical annulus

The vertical annulus `{1} × [0, 1] × S¹` of the thickened torus `(S¹ × [0, 1]) × S¹` has no
boundary compressing disc.  The arc of such a disc on the boundary lies on one of the two boundary
tori, so its arc on the annulus has both ends on one boundary circle.  Draw the annulus in the plane
with that circle as the unit circle and the other one as the circle of radius `1 / 2`.  The arc cuts
the unit disc in two, and one of the pieces misses the disc of radius `1 / 2`.

## Main results

* `Manifold3.isArc_upperArc`, `Manifold3.isArc_lowerArc`: the halves of the unit circle.
* `Manifold3.exists_disc_of_crosscut`: a crosscut of the unit disc off a smaller round disc cuts
  off a disc that misses the smaller one.
* `Manifold3.ThickenedTorus.isDiscBoundaryIncompressible_verticalAnnulus`
* `Manifold3.ThickenedTorus.not_exists_disc_of_across`: an arc from one boundary circle of the
  annulus to the other cuts off no disc.
-/

namespace Manifold3

open Set Topology

/-- The right end of the two halves of the unit circle. -/
private def one : Metric.closedBall (0 : ℂ) 1 := ⟨1, by simp⟩

/-- The left end of the two halves of the unit circle. -/
private def negOne : Metric.closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩

private theorem inter_eq : upperArc ∩ lowerArc = {one, negOne} := by
  ext z
  constructor
  · rintro ⟨⟨hn, h1⟩, -, h2⟩
    have him : (z : ℂ).im = 0 := le_antisymm h2 h1
    have hre : |(z : ℂ).re| = 1 := ((Complex.abs_re_eq_norm).2 him).trans hn
    rcases (abs_eq one_pos.le).1 hre with h | h
    · exact Or.inl (Subtype.ext (Complex.ext (by simp [one, h]) (by simp [one, him])))
    · exact Or.inr (Subtype.ext (Complex.ext (by simp [negOne, h]) (by simp [negOne, him])))
  · rintro (rfl | rfl) <;> simp [upperArc, lowerArc, one, negOne]

/-- A half of the unit circle, by the angle. -/
private theorem isArc_half {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    Jordan.IsArc {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1 ∧ 0 ≤ ε * (z : ℂ).im}
      one negOne := by
  let c : ℝ → Metric.closedBall (0 : ℂ) 1 := fun t =>
    ⟨Circle.exp (ε * (Real.pi * t)), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hre : ∀ t, (c t : ℂ).re = Real.cos (Real.pi * t) := fun t => by
    change (Circle.exp _ : ℂ).re = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rcases hε with rfl | rfl <;> simp
  have him : ∀ t, (c t : ℂ).im = ε * Real.sin (Real.pi * t) := fun t => by
    change (Circle.exp _ : ℂ).im = _
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rcases hε with rfl | rfl <;> simp
  have hpi : ∀ t ∈ Icc (0 : ℝ) 1, Real.pi * t ∈ Icc 0 Real.pi := fun t ht =>
    ⟨mul_nonneg Real.pi_pos.le ht.1, mul_le_of_le_one_right Real.pi_pos.le ht.2⟩
  refine ⟨c, (Continuous.subtype_mk (by fun_prop) _).continuousOn, fun s hs t ht h => ?_, ?_,
    Subtype.ext (Complex.ext ((hre 0).trans (by simp [one])) ((him 0).trans (by simp [one]))),
    Subtype.ext (Complex.ext ((hre 1).trans (by simp [negOne]))
      ((him 1).trans (by simp [negOne])))⟩
  · have h' := congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ).re) h
    simp only [hre] at h'
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos (hpi s hs) (hpi t ht) h')
  · ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Circle.norm_coe _, ?_⟩
      rw [him, ← mul_assoc, hεε, one_mul]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (hpi t ht).1 (hpi t ht).2
    · rintro ⟨hz, hi⟩
      have hb := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans hz.le)
      refine ⟨Real.arccos (z : ℂ).re / Real.pi, ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
        (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, Subtype.ext (Complex.ext ?_ ?_)⟩
      · rw [hre, mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos hb.1 hb.2]
      · rw [him, mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos]
        have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
        rw [show 1 - (z : ℂ).re ^ 2 = (ε * (z : ℂ).im) ^ 2 by
          rw [mul_pow, sq ε, hεε]; linarith, Real.sqrt_sq hi, ← mul_assoc, hεε, one_mul]

/-- The upper half of the unit circle is an arc. -/
theorem isArc_upperArc : Jordan.IsArc upperArc ⟨1, by simp⟩ ⟨-1, by simp⟩ := by
  have h := isArc_half (Or.inl rfl)
  simp only [one_mul] at h
  exact h

/-- The lower half of the unit circle is an arc. -/
theorem isArc_lowerArc : Jordan.IsArc lowerArc ⟨1, by simp⟩ ⟨-1, by simp⟩ := by
  have h := isArc_half (Or.inr rfl)
  simp only [neg_one_mul, neg_nonneg] at h
  exact h

/-- An arc of the unit disc with just its ends on the unit circle and off the disc of radius `r`
cuts off a disc that misses the inside of the disc of radius `r`. -/
theorem exists_disc_of_crosscut {L : Set ℂ} {p q : ℂ} (hL : Jordan.IsArc L p q) (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hLb : L ⊆ Metric.ball 0 1 ∪ {p, q}) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1)
    (hLr : Disjoint L (Metric.closedBall 0 r)) :
    ∃ H : Metric.closedBall (0 : ℂ) 1 → ℂ, Continuous H ∧ Function.Injective H ∧
      (∀ z, r ≤ ‖H z‖ ∧ ‖H z‖ ≤ 1) ∧ H '' upperArc = L ∧ ∀ z ∈ lowerArc, ‖H z‖ = 1 := by
  have hJ := Jordan.isJordanCurve_sphere one_pos
  obtain ⟨J₁, J₂, h₁, h₂, hun, hint⟩ := hJ.exists_arcs (mem_sphere_zero_iff_norm.2 hp)
    (mem_sphere_zero_iff_norm.2 hq) hL.ne
  have hcut : Jordan.IsCut (Metric.sphere 0 1) J₁ J₂ L p q :=
    ⟨hJ, h₁, h₂, hun, hint, hL, by rwa [Jordan.inside_sphere one_pos]⟩
  -- one of the two pieces misses the small disc
  obtain ⟨Q, Q', hcut, hdisj⟩ : ∃ Q Q', Jordan.IsCut (Metric.sphere 0 1) Q Q' L p q ∧
      Disjoint (Jordan.cell (Q ∪ L)) (Metric.closedBall 0 r) := by
    have hd : ∀ {Q : Set ℂ}, Q ⊆ Metric.sphere 0 1 → Disjoint (Q ∪ L) (Metric.closedBall 0 r) :=
      fun hQ => disjoint_union_left.2 ⟨disjoint_left.2 fun z hz hz' => hr1.not_ge
        ((mem_sphere_zero_iff_norm.1 (hQ hz)).ge.trans (mem_closedBall_zero_iff.1 hz')), hLr⟩
    have h0 : (0 : ℂ) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr
    rcases Jordan.IsJordanCurve.closedBall_subset_or_disjoint hr (hd hcut.left_subset) with h | h
    · exact ⟨J₂, J₁, hcut.symm, (Jordan.IsJordanCurve.closedBall_subset_or_disjoint hr
        (hd hcut.right_subset)).resolve_left fun h' => hcut.disjoint_inside.le_bot ⟨h h0, h' h0⟩⟩
    · exact ⟨J₁, J₂, hcut, h⟩
  have hU := isArc_upperArc.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  have hV := isArc_lowerArc.image continuous_subtype_val.continuousOn Subtype.val_injective.injOn
  have hUV : Subtype.val '' upperArc ∩ Subtype.val '' lowerArc = {(one : ℂ), (negOne : ℂ)} := by
    rw [← image_inter Subtype.val_injective, inter_eq, image_pair]
  have hLQ : L ∩ Q = {p, q} := by
    refine Subset.antisymm (fun z hz => (hcut.subset hz.1).resolve_left fun h =>
      (Jordan.disjoint_inside _).le_bot ⟨h, hcut.left_subset hz.2⟩) ?_
    rintro z (rfl | rfl)
    exacts [⟨hL.left_mem, hcut.left.left_mem⟩, ⟨hL.right_mem, hcut.left.right_mem⟩]
  obtain ⟨h₀, hc, hi, himg, ha, hb⟩ := hU.exists_map hL
  obtain ⟨H, hHc, hHi, hHimg, hHU, hHV, -⟩ := Jordan.exists_homeomorph_cell_of_crosscuts_of_arc
    (ι := Empty) ∅ hU hV hUV hL hcut.left hLQ hc hi himg ha hb Empty.elim Empty.elim Empty.elim
    Empty.elim Empty.elim (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have hcell : Jordan.cell (Subtype.val '' upperArc ∪ Subtype.val '' lowerArc) =
      Metric.closedBall (0 : ℂ) 1 := by
    refine (congrArg Jordan.cell (Subset.antisymm ?_ fun z h => ?_)).trans
      (Jordan.cell_sphere one_pos)
    · rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> exact mem_sphere_zero_iff_norm.2 hw.1
    · have hz := Metric.sphere_subset_closedBall h
      exact (le_total 0 z.im).imp (fun h' => ⟨⟨z, hz⟩, ⟨mem_sphere_zero_iff_norm.1 h, h'⟩, rfl⟩)
        fun h' => ⟨⟨z, hz⟩, ⟨mem_sphere_zero_iff_norm.1 h, h'⟩, rfl⟩
  rw [hcell] at hHc hHi hHimg
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, H z ∈ Jordan.cell (Q ∪ L) := fun z => by
    rw [union_comm, ← hHimg]
    exact mem_image_of_mem H z.2
  refine ⟨fun z => H z, hHc.domRestrict, fun z w h => Subtype.ext (hHi z.2 w.2 h),
    fun z => ⟨?_, ?_⟩, ?_, fun z hz => ?_⟩
  · exact (not_le.1 fun h => hdisj.le_bot ⟨hmem z, mem_closedBall_zero_iff.2 h⟩).le
  · exact mem_closedBall_zero_iff.1
      ((Jordan.cell_sphere one_pos).le (hcut.cell_left_subset (hmem z)))
  · rw [← himg, ← hHU.image_eq, image_image]
  · exact mem_sphere_zero_iff_norm.1 (hcut.left_subset
      (hHV ▸ mem_image_of_mem H (mem_image_of_mem _ hz)))

/-! ### The annulus in the plane -/

private theorem abs_sub_le (t t₀ : unitInterval) : |(t : ℝ) - t₀| ≤ 1 :=
  abs_sub_le_iff.2 ⟨by linarith [t.2.2, t₀.2.1], by linarith [t.2.1, t₀.2.2]⟩

/-- The annulus `[0, 1] × S¹` in the plane, with the boundary circle at the level `t₀`, which is `0` or
`1`, as unit circle. -/
private noncomputable def planar (t₀ : unitInterval) (x : unitInterval × Circle) : ℂ :=
  ((1 - |(x.1 : ℝ) - t₀| / 2 : ℝ) : ℂ) * x.2

private theorem norm_planar (t₀ : unitInterval) (x : unitInterval × Circle) :
    ‖planar t₀ x‖ = 1 - |(x.1 : ℝ) - t₀| / 2 := by
  rw [planar, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [abs_sub_le x.1 t₀])]

private theorem isEmbedding_planar {t₀ : unitInterval} (h : t₀ = 0 ∨ t₀ = 1) :
    IsEmbedding (planar t₀) := by
  refine (Continuous.isClosedEmbedding (by unfold planar; fun_prop) fun x y hxy => ?_).isEmbedding
  have hn := congrArg norm hxy
  rw [norm_planar, norm_planar] at hn
  have ht : x.1 = y.1 := by
    refine Subtype.ext ?_
    rcases h with rfl | rfl
    · rw [Icc.coe_zero, sub_zero, sub_zero, abs_of_nonneg x.1.2.1, abs_of_nonneg y.1.2.1] at hn
      linarith
    · rw [Icc.coe_one, abs_of_nonpos (by linarith [x.1.2.2]),
        abs_of_nonpos (by linarith [y.1.2.2])] at hn
      linarith
  exact Prod.ext ht (Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2
    (by linarith [abs_sub_le x.1 t₀])) (hxy.trans (by rw [planar, ← ht]))))

private theorem exists_planar_eq {t₀ : unitInterval} (h : t₀ = 0 ∨ t₀ = 1) {w : ℂ}
    (h1 : 1 / 2 ≤ ‖w‖) (h2 : ‖w‖ ≤ 1) : ∃ x, planar t₀ x = w := by
  have hw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, 1 - |(t : ℝ) - t₀| / 2 = ‖w‖ := by
    rcases h with rfl | rfl
    · refine ⟨⟨2 * (1 - ‖w‖), by linarith, by linarith⟩, ?_⟩
      rw [Icc.coe_zero, sub_zero, abs_of_nonneg (by linarith)]
      ring
    · refine ⟨⟨2 * ‖w‖ - 1, by linarith, by linarith⟩, ?_⟩
      rw [Icc.coe_one, abs_of_nonpos (by linarith)]
      ring
  refine ⟨(t, ⟨w / ‖w‖, mem_sphere_zero_iff_norm.2 ?_⟩), ?_⟩
  · rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith)]
  · rw [planar, ht]
    exact mul_div_cancel₀ w hw

namespace ThickenedTorus

/-- An arc on the boundary of the thickened torus lies on one of the two boundary tori. -/
private theorem exists_level {e : Metric.closedBall (0 : ℂ) 1 → (Circle × unitInterval) × Circle}
    (he : Continuous e) (h : ∀ z ∈ lowerArc, (e z).1.2 = 0 ∨ (e z).1.2 = 1) :
    ∃ t₀ : unitInterval, (t₀ = 0 ∨ t₀ = 1) ∧ ∀ z ∈ lowerArc, (e z).1.2 = t₀ :=
  isArc_lowerArc.isPreconnected.eqOn_const_of_mapsTo (T := {0, 1}) (toFinite _).isDiscrete
    ((continuous_snd.comp continuous_fst).comp he).continuousOn h ⟨0, Or.inl rfl⟩

/-- **The vertical annulus has no boundary compressing disc**: if a disc meets the annulus in one
arc of its boundary circle and the boundary of the thickened torus in the other, the first arc cuts
off a disc from the annulus. -/
theorem isDiscBoundaryIncompressible_verticalAnnulus :
    IsDiscBoundaryIncompressible verticalAnnulus := by
  intro e he hS hB
  change e ⁻¹' TopManifold.boundary 3 ((Circle × unitInterval) × Circle) = _ at hB
  rw [boundary_annulus_prod_circle] at hB
  have hS' : ∀ z ∈ upperArc, (e z).1.1 = 1 := fun z hz => hS.ge hz
  obtain ⟨t₀, ht₀, hlow⟩ := exists_level he.continuous fun z hz => hB.ge hz
  let x : Metric.closedBall (0 : ℂ) 1 → unitInterval × Circle := fun z => ((e z).1.2, (e z).2)
  have hx : Continuous x := by
    have := he.continuous
    fun_prop
  have hxi : InjOn x upperArc := fun z hz w hw h => he.injective
    (Prod.ext (Prod.ext ((hS' z hz).trans (hS' w hw).symm) (congrArg Prod.fst h :))
      (congrArg Prod.snd h :))
  have hφ := isEmbedding_planar ht₀
  have hn : ∀ z ∈ lowerArc, ‖(planar t₀ ∘ x) z‖ = 1 := fun z hz => by
    rw [Function.comp_apply, norm_planar, show (x z).1 = t₀ from hlow z hz]
    simp
  -- the arc meets the boundary only in its ends
  have hup : ∀ z ∈ upperArc, z = one ∨ z = negOne ∨
      1 / 2 < ‖(planar t₀ ∘ x) z‖ ∧ ‖(planar t₀ ∘ x) z‖ < 1 := by
    intro z hz
    by_cases hz' : z ∈ lowerArc
    · exact (inter_eq.le ⟨hz, hz'⟩).imp_right Or.inl
    · have h := not_or.1 fun h => hz' (hB.le h)
      have h0 : (0 : ℝ) < (x z).1 := unitInterval.pos_iff_ne_zero.2 h.1
      have h1 : ((x z).1 : ℝ) < 1 := unitInterval.lt_one_iff_ne_one.2 h.2
      refine Or.inr (Or.inr ?_)
      rw [Function.comp_apply, norm_planar]
      rcases ht₀ with rfl | rfl
      · rw [Icc.coe_zero, sub_zero, abs_of_pos h0]
        constructor <;> linarith
      · rw [Icc.coe_one, abs_of_neg (by linarith)]
        constructor <;> linarith
  have h1 := hn _ isArc_lowerArc.left_mem
  have h2 := hn _ isArc_lowerArc.right_mem
  obtain ⟨H, hHc, hHi, hHn, hHU, hHV⟩ := exists_disc_of_crosscut
    (isArc_upperArc.image (hφ.continuous.comp hx).continuousOn (hφ.injective.comp_injOn hxi))
    h1 h2 (r := 1 / 2) (by
      rintro _ ⟨z, hz, rfl⟩
      rcases hup z hz with rfl | rfl | h
      exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl (mem_ball_zero_iff.2 h.2)])
    (by norm_num) (by norm_num) (disjoint_left.2 (by
      rintro _ ⟨z, hz, rfl⟩ h
      have h := mem_closedBall_zero_iff.1 h
      rcases hup z hz with rfl | rfl | h'
      · exact absurd (h1.ge.trans h) (by norm_num)
      · exact absurd (h2.ge.trans h) (by norm_num)
      · exact h'.1.not_ge h))
  choose g hg using fun z => exists_planar_eq ht₀ (hHn z).1 (hHn z).2
  have hgc : Continuous g := hφ.continuous_iff.2 (hHc.congr fun z => (hg z).symm)
  have hgi : Function.Injective g := fun z w h => hHi (by rw [← hg, ← hg, h])
  have hgU : g '' upperArc = x '' upperArc := hφ.injective.image_injective (by
    rw [← image_comp, ← image_comp, ← hHU]
    exact image_congr fun z _ => hg z)
  refine ⟨fun z => ((1, (g z).1), (g z).2), ?_, ?_, ?_, ?_⟩
  · exact (Continuous.isClosedEmbedding (by fun_prop) fun z w h => hgi (Prod.ext
      (congrArg (fun p : (Circle × unitInterval) × Circle => p.1.2) h)
      (congrArg Prod.snd h :))).isEmbedding
  · rintro _ ⟨z, rfl⟩
    rfl
  · rw [← image_image (fun y : unitInterval × Circle => (((1 : Circle), y.1), y.2)) g, hgU,
      image_image]
    exact image_congr fun z hz => Prod.ext (Prod.ext (hS' z hz).symm rfl) rfl
  · rintro _ ⟨z, hz, rfl⟩
    have h := hHV z hz
    rw [← hg, norm_planar] at h
    have : (g z).1 = t₀ := Subtype.ext (sub_eq_zero.1 (abs_eq_zero.1 (by linarith)))
    refine boundary_annulus_prod_circle.ge ?_
    change (g z).1 = 0 ∨ (g z).1 = 1
    rwa [this]

/-- The arc `{1} × [0, 1] × {1}` across the vertical annulus does not cut off a disc from it. -/
theorem not_exists_disc_of_across :
    ¬ ∃ d : Metric.closedBall (0 : ℂ) 1 → (Circle × Icc (0 : ℝ) 1) × Circle, IsEmbedding d ∧
      range d ⊆ verticalAnnulus ∧ d '' upperArc = {p | p.1.1 = 1 ∧ p.2 = 1} ∧
        d '' lowerArc ⊆ TopManifold.boundary 3 ((Circle × Icc (0 : ℝ) 1) × Circle) := by
  rintro ⟨d, hd, -, hup, hlow⟩
  obtain ⟨t₀, -, ht⟩ := exists_level hd.continuous fun z hz =>
    boundary_annulus_prod_circle.le (hlow (mem_image_of_mem d hz))
  have h1 : ∀ z ∈ upperArc, (d z).1.1 = 1 ∧ (d z).2 = 1 := fun z hz =>
    hup.le (mem_image_of_mem d hz)
  have hl := h1 _ isArc_upperArc.left_mem
  have hr := h1 _ isArc_upperArc.right_mem
  exact isArc_upperArc.ne (hd.injective (Prod.ext (Prod.ext (hl.1.trans hr.1.symm)
    ((ht _ isArc_lowerArc.left_mem).trans (ht _ isArc_lowerArc.right_mem).symm))
    (hl.2.trans hr.2.symm)))

end ThickenedTorus

end Manifold3

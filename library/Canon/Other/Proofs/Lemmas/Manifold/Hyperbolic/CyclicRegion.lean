import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEightRigidity
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Invariant regions of a cyclic group with connected complement

Around every compact set, a cyclic group of Poincaré extensions without fixed points has an
invariant region with connected complement that lies in the translates of a compact set. A
uniformizing group covered by finitely many cosets of such a group has infinite covolume.

## Main results

* `Canon.UpperHalfSpace3.hasRegions_of_free`
* `Canon.IsUniformizingGroup.measure_eq_top_of_forall_mem`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

namespace UpperHalfSpace3

/-- Around every compact set there is a compact set the translates of which under the powers of
`g` leave a preconnected complement and contain those of the first. -/
def HasRegions (g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) : Prop :=
  ∀ C : Set UpperHalfSpace3, IsCompact C → ∃ A D, IsPreconnected Aᶜ ∧ IsCompact D ∧
    (∀ n : ℤ, ∀ p ∈ C, (g ^ n) p ∈ A) ∧ ∀ p ∈ A, ∃ n : ℤ, (g ^ n) p ∈ D

/-- The property does not change under conjugation. -/
theorem HasRegions.of_conj {g : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (k : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (h : HasRegions (k * g * k⁻¹)) : HasRegions g := by
  intro C hC
  obtain ⟨A, D, hA, hD, hCA, hAD⟩ := h (k '' C) (hC.image k.continuous)
  have key : ∀ (n : ℤ) p, k ((g ^ n) p) = ((k * g * k⁻¹) ^ n) (k p) := fun n p => by
    rw [conj_zpow, IsometryEquiv.mul_apply, IsometryEquiv.mul_apply,
      show k⁻¹ (k p) = p from k.symm_apply_apply p]
  refine ⟨k ⁻¹' A, k ⁻¹' D, ?_, k.toHomeomorph.isCompact_preimage.2 hD,
    fun n p hp => ?_, fun p hp => ?_⟩
  · rw [← preimage_compl]
    exact k.toHomeomorph.isPreconnected_preimage.2 hA
  · show k ((g ^ n) p) ∈ A
    rw [key]
    exact hCA n _ (mem_image_of_mem k hp)
  · obtain ⟨n, hn⟩ := hAD _ hp
    exact ⟨n, show k ((g ^ n) p) ∈ D by rwa [key]⟩

/-- A compact set lies in some region `|z| ≤ R`, `1 / R ≤ h ≤ R`. -/
theorem exists_le_of_isCompact {C : Set UpperHalfSpace3} (hC : IsCompact C) :
    ∃ R, 1 ≤ R ∧ ∀ p ∈ C, ‖p.base‖ ≤ R ∧ 1 / R ≤ p.height ∧ p.height ≤ R := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, le_rfl, by simp⟩
  obtain ⟨a, ha, hamax⟩ := hC.exists_isMaxOn hne (continuous_norm.comp continuous_base).continuousOn
  obtain ⟨b, hb, hbmax⟩ := hC.exists_isMaxOn hne continuous_height.continuousOn
  obtain ⟨c, hc, hcmin⟩ := hC.exists_isMinOn hne continuous_height.continuousOn
  refine ⟨max (max 1 ‖a.base‖) (max b.height (1 / c.height)), by simp, fun p hp => ⟨?_, ?_, ?_⟩⟩
  · exact ((isMaxOn_iff.1 hamax p hp).trans (le_max_right _ _)).trans (le_max_left _ _)
  · refine le_trans ?_ (isMinOn_iff.1 hcmin p hp)
    rw [div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = c.height * (1 / c.height) := by rw [mul_one_div_cancel c.height_pos.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
        c.height_pos.le
  · exact ((isMaxOn_iff.1 hbmax p hp).trans (le_max_left _ _)).trans (le_max_right _ _)

/-- The part of the space over a preconnected set of pairs of a point of the plane and a height. -/
theorem isPreconnected_of_image {S : Set (ℂ × ℝ)} (hS : IsPreconnected S)
    (hpos : ∀ x ∈ S, 0 < x.2) :
    IsPreconnected {p : UpperHalfSpace3 | (p.base, p.height) ∈ S} := by
  have := isPreconnected_iff_preconnectedSpace.1 hS
  have he : {p : UpperHalfSpace3 | (p.base, p.height) ∈ S} =
      range fun x : S => (⟨x.1.1, x.1.2, hpos x x.2⟩ : UpperHalfSpace3) := by
    ext p
    exact ⟨fun hp => ⟨⟨_, hp⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
  rw [he]
  exact isPreconnected_range (continuous_mk (continuous_fst.comp continuous_subtype_val)
    (continuous_snd.comp continuous_subtype_val) _)

/-- The identity has regions: balls. -/
theorem hasRegions_one : HasRegions 1 := by
  intro C hC
  obtain ⟨R, hR, hCR⟩ := exists_le_of_isCompact hC
  refine ⟨{p | ‖p.base‖ ≤ R ∧ 1 / R ≤ p.height ∧ p.height ≤ R}, _, ?_, ?_,
    fun n p hp => by rw [one_zpow]; exact hCR p hp,
    fun p hp => ⟨0, by rw [zpow_zero]; exact hp⟩⟩
  · have hR0 : 0 < 1 / R := by positivity
    have h1 : IsPreconnected {p : UpperHalfSpace3 | R < ‖p.base‖} := by
      have hcirc : PreconnectedSpace Circle :=
        Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
      let f : Circle × ℝ × ℝ → ℂ × ℝ := fun x => (((R + Real.exp x.2.1 : ℝ) : ℂ) * x.1,
        Real.exp x.2.2)
      refine (congrArg IsPreconnected ?_).mp (isPreconnected_of_image
        (isPreconnected_range (f := f) (by fun_prop)) (by
          rintro _ ⟨x, rfl⟩; exact Real.exp_pos _))
      ext p
      constructor
      · rintro ⟨x, hx⟩
        rw [mem_ofPred_eq, show p.base = (f x).1 from (congrArg Prod.fst hx).symm]
        simp only [f, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (show 0 < R + Real.exp x.2.1 by positivity)]
        linarith [Real.exp_pos x.2.1]
      · intro hp
        have hp0 : p.base ≠ 0 := fun h0 => by
          rw [mem_ofPred_eq, h0, norm_zero] at hp; linarith
        refine ⟨(Circle.exp (Complex.arg p.base), Real.log (‖p.base‖ - R), Real.log p.height),
          Prod.ext ?_ (Real.exp_log p.height_pos)⟩
        simp only [f, Real.exp_log (sub_pos.2 hp.out), add_sub_cancel, Circle.coe_exp]
        exact Complex.norm_mul_exp_arg_mul_I _
    have hset : ∀ a : Set ℝ, Convex ℝ a → (∀ t ∈ a, 0 < t) →
        IsPreconnected {p : UpperHalfSpace3 | p.height ∈ a} := fun a ha hpos => by
      refine (congrArg IsPreconnected ?_).mp (isPreconnected_of_image
        ((convex_univ (𝕜 := ℝ) (E := ℂ)).prod ha).isPreconnected fun x hx => hpos _ hx.2)
      ext p; simp
    have h2 := hset (Ioi R) (convex_Ioi R) fun t ht => lt_trans (by linarith) ht.out
    have h3 := hset (Ioo 0 (1 / R)) (convex_Ioo 0 _) fun t ht => ht.1
    refine (congrArg IsPreconnected ?_).mp ((h1.union ⟨(2 * R : ℝ), 2 * R, by linarith⟩
      (show R < ‖((2 * R : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
      (show 2 * R ∈ Ioi R by rw [mem_Ioi]; linarith) h2).union
      ⟨(2 * R : ℝ), 1 / (2 * R), by positivity⟩ (Or.inl (show R < ‖((2 * R : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith))
      (show 1 / (2 * R) ∈ Ioo 0 (1 / R) from
        ⟨by positivity, by gcongr; linarith⟩) h3)
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_Ioi, mem_Ioo, mem_compl_iff, p.height_pos,
      true_and, not_and, not_le]
    grind
  · have hK : IsCompact (Metric.closedBall (0 : ℂ) R ×ˢ Icc (1 / R) R) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have := isCompact_iff_compactSpace.1 hK
    refine (congrArg IsCompact ?_).mp (isCompact_range (f := fun x :
      (Metric.closedBall (0 : ℂ) R ×ˢ Icc (1 / R) R : Set (ℂ × ℝ)) =>
        (⟨x.1.1, x.1.2, lt_of_lt_of_le (by positivity) x.2.2.1⟩ : UpperHalfSpace3))
      (continuous_mk (continuous_fst.comp continuous_subtype_val)
        (continuous_snd.comp continuous_subtype_val) _))
    ext p
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      exact ⟨mem_closedBall_zero_iff.1 hx.1, by simpa using hx.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨(p.base, p.height), mem_closedBall_zero_iff.2 h1, by simpa using h2⟩, rfl⟩

/-- The powers of a translation. -/
theorem toIsometryEquiv_translationMatrix_zpow_height (w : ℂ) (n : ℤ) (p : UpperHalfSpace3) :
    ((toIsometryEquiv (translationMatrix w) ^ n) p).height = p.height := by
  induction n using Int.induction_on generalizing p with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, IsometryEquiv.mul_apply, ih, toIsometryEquiv_apply,
      translationMatrix_smul_height]
  | pred i ih =>
    rw [zpow_sub_one, IsometryEquiv.mul_apply, ih, ← map_inv, toIsometryEquiv_apply]
    conv_rhs => rw [← smul_inv_smul (translationMatrix w) p, translationMatrix_smul_height]

/-- The translation by one has regions: the translates of boxes. -/
theorem hasRegions_translationMatrix : HasRegions (toIsometryEquiv (translationMatrix 1)) := by
  intro C hC
  obtain ⟨R, hR, hCR⟩ := exists_le_of_isCompact hC
  set T := toIsometryEquiv (translationMatrix 1)
  have hbase : ∀ (n : ℤ) p, ((T ^ n) p).base = p.base + n := fun n p => by
    rw [toIsometryEquiv_translationMatrix_zpow, mul_one]
  refine ⟨{p | |p.base.im| ≤ R ∧ 1 / R ≤ p.height ∧ p.height ≤ R},
    {p | p.base.re ∈ Icc (0 : ℝ) 1 ∧ |p.base.im| ≤ R ∧ 1 / R ≤ p.height ∧ p.height ≤ R},
    ?_, ?_, fun n p hp => ?_, fun p hp => ⟨-⌊p.base.re⌋, ?_⟩⟩
  · -- outside the square in the coordinates `Im z` and `h`
    have hcirc : PreconnectedSpace Circle :=
      Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
    have hset : ∀ S : Set (ℝ × ℝ), Convex ℝ S → (∀ x ∈ S, 0 < x.2) →
        IsPreconnected {p : UpperHalfSpace3 | (p.base.im, p.height) ∈ S} := fun S hS hpos => by
      refine (congrArg IsPreconnected ?_).mp (isPreconnected_of_image
        (hS.linear_preimage (Complex.imLm.prodMap (LinearMap.id (R := ℝ) (M := ℝ)))).isPreconnected
        fun x hx => hpos _ hx)
      ext p; rfl
    have hR' : 1 / (2 * R) < 1 / R := by gcongr; linarith
    have hpos : (0 : ℝ) < 1 / (2 * R) := by positivity
    have a1 := hset (Ioi R ×ˢ Ioi 0) ((convex_Ioi R).prod (convex_Ioi 0)) fun x hx => hx.2
    have a2 := hset (Iio (-R) ×ˢ Ioi 0) ((convex_Iio _).prod (convex_Ioi 0)) fun x hx => hx.2
    have a3 := hset (univ ×ˢ Ioi R) (convex_univ.prod (convex_Ioi R))
      fun x hx => lt_trans (by linarith) hx.2.out
    have a4 := hset (univ ×ˢ Ioo 0 (1 / R)) (convex_univ.prod (convex_Ioo 0 _)) fun x hx => hx.2.1
    let P (y h : ℝ) (hh : 0 < h) : UpperHalfSpace3 := ⟨⟨0, y⟩, h, hh⟩
    have u := ((a1.union (P (2 * R) (2 * R) (by linarith))
      (by refine ⟨?_, ?_⟩ <;> simp [P] <;> linarith)
      (by refine ⟨trivial, ?_⟩; simp [P]; linarith) a3).union
      (P (-(2 * R)) (2 * R) (by linarith))
      (Or.inr (by refine ⟨trivial, ?_⟩; simp [P]; linarith))
      (by refine ⟨?_, ?_⟩ <;> simp [P] <;> linarith) a2).union
      (P (2 * R) (1 / (2 * R)) hpos)
      (Or.inl (Or.inl (by refine ⟨?_, hpos⟩; show R < 2 * R; linarith)))
      (by exact ⟨trivial, hpos, hR'⟩) a4
    refine (congrArg IsPreconnected ?_).mp u
    ext p
    simp only [mem_union, mem_ofPred_eq, mem_prod, mem_univ, mem_Ioi, mem_Iio, mem_Ioo,
      mem_compl_iff, p.height_pos, true_and, and_true, not_and, not_le, abs_le]
    grind
  · have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R ×ˢ Icc (1 / R) R) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have := isCompact_iff_compactSpace.1 hK
    refine (congrArg IsCompact ?_).mp (isCompact_range (f := fun x :
      (Icc (0 : ℝ) 1 ×ˢ Icc (-R) R ×ˢ Icc (1 / R) R : Set (ℝ × ℝ × ℝ)) =>
        (⟨(x.1.1 : ℂ) + x.1.2.1 * Complex.I, x.1.2.2,
          lt_of_lt_of_le (by positivity) x.2.2.2.1⟩ : UpperHalfSpace3))
      (continuous_mk (by fun_prop) (by fun_prop) _))
    ext p
    constructor
    · rintro ⟨⟨⟨a, b, c⟩, ha, hb, hc⟩, rfl⟩
      exact ⟨by simpa using ha, by simpa [abs_le] using hb, hc⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨(p.base.re, p.base.im, p.height), h1, abs_le.1 h2, h3⟩, ?_⟩
      ext1 <;> simp [Complex.re_add_im]
  · obtain ⟨h1, h2⟩ := hCR p hp
    rw [mem_ofPred_eq, hbase, toIsometryEquiv_translationMatrix_zpow_height]
    exact ⟨le_trans (by simpa using Complex.abs_im_le_norm p.base) h1, h2⟩
  · rw [mem_ofPred_eq, hbase, toIsometryEquiv_translationMatrix_zpow_height]
    exact ⟨⟨by simp; linarith [Int.floor_le p.base.re],
      by simp; linarith [Int.lt_floor_add_one p.base.re]⟩, by simpa using hp⟩

/-- A dilation off the unit circle has regions: cones about its axis. -/
theorem hasRegions_dilationMatrix {a : ℂˣ} (ha : Complex.normSq a ≠ 1) :
    HasRegions (toIsometryEquiv (dilationMatrix a)) := by
  intro C hC
  obtain ⟨R, hR, hCR⟩ := exists_le_of_isCompact hC
  set g := toIsometryEquiv (dilationMatrix a)
  set c := Complex.normSq a with hc
  have hc0 : 0 < c := Complex.normSq_pos.2 a.ne_zero
  have hpow : ∀ (n : ℤ) p, ((g ^ n) p).height = c ^ n * p.height ∧
      ‖((g ^ n) p).base‖ = c ^ n * ‖p.base‖ := fun n => by
    have hinv : ∀ p, (g⁻¹ p).height = c⁻¹ * p.height ∧ ‖(g⁻¹ p).base‖ = c⁻¹ * ‖p.base‖ :=
      fun p => by
      have h := dilationMatrix_smul_height (p := g⁻¹ p) a
      have h' := dilationMatrix_smul_base (p := g⁻¹ p) a
      rw [show dilationMatrix a • g⁻¹ p = p from g.apply_symm_apply p] at h h'
      constructor
      · rw [h, ← hc, inv_mul_cancel_left₀ hc0.ne']
      · rw [h', norm_mul, norm_pow, ← Complex.normSq_eq_norm_sq, ← hc,
          inv_mul_cancel_left₀ hc0.ne']
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro p
      rw [zpow_add_one, IsometryEquiv.mul_apply, (ih _).1, (ih _).2, toIsometryEquiv_apply,
        dilationMatrix_smul_height, dilationMatrix_smul_base, norm_mul, norm_pow,
        ← Complex.normSq_eq_norm_sq, ← hc, zpow_add_one₀ hc0.ne']
      constructor <;> ring
    | pred i ih =>
      intro p
      rw [zpow_sub_one, IsometryEquiv.mul_apply, (ih _).1, (ih _).2, (hinv p).1, (hinv p).2,
        zpow_sub_one₀ hc0.ne']
      constructor <;> ring
  set b := max c c⁻¹ with hb
  have hb1 : 1 < b := by
    rcases ha.lt_or_gt with h | h
    · exact lt_max_of_lt_right (one_lt_inv₀ hc0 |>.2 h)
    · exact lt_max_of_lt_left h
  refine ⟨{p | ‖p.base‖ ≤ R * R * p.height},
    {p | p.height ∈ Icc 1 b ∧ ‖p.base‖ ≤ R * R * p.height}, ?_, ?_, fun n p hp => ?_,
    fun p hp => ?_⟩
  · have hcirc : PreconnectedSpace Circle :=
      Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
    let f : Circle × ℝ × ℝ → ℂ × ℝ := fun x =>
      ((((R * R + Real.exp x.2.1) * Real.exp x.2.2 : ℝ) : ℂ) * x.1, Real.exp x.2.2)
    refine (congrArg IsPreconnected ?_).mp (isPreconnected_of_image
      (isPreconnected_range (f := f) (by fun_prop)) (by
        rintro _ ⟨x, rfl⟩; exact Real.exp_pos _))
    ext p
    simp only [mem_ofPred_eq, mem_compl_iff, not_le]
    constructor
    · rintro ⟨x, hx⟩
      rw [show p.base = (f x).1 from (congrArg Prod.fst hx).symm,
        show p.height = (f x).2 from (congrArg Prod.snd hx).symm]
      simp only [f, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        Real.abs_exp, abs_of_pos (show 0 < R * R + Real.exp x.2.1 by positivity)]
      nlinarith [mul_pos (Real.exp_pos x.2.1) (Real.exp_pos x.2.2)]
    · intro hp
      refine ⟨(Circle.exp (Complex.arg p.base), Real.log (‖p.base‖ / p.height - R * R),
        Real.log p.height), Prod.ext ?_ (Real.exp_log p.height_pos)⟩
      simp only [f, Real.exp_log p.height_pos, Real.exp_log (sub_pos.2
        ((lt_div_iff₀ p.height_pos).2 hp)), add_sub_cancel, Circle.coe_exp]
      rw [div_mul_cancel₀ _ p.height_pos.ne']
      exact Complex.norm_mul_exp_arg_mul_I _
  · have hK : IsCompact (Metric.closedBall (0 : ℂ) (R * R) ×ˢ Icc (1 : ℝ) b) :=
      (isCompact_closedBall _ _).prod isCompact_Icc
    have := isCompact_iff_compactSpace.1 hK
    refine (congrArg IsCompact ?_).mp (isCompact_range (f := fun x :
      (Metric.closedBall (0 : ℂ) (R * R) ×ˢ Icc (1 : ℝ) b : Set (ℂ × ℝ)) =>
        (⟨(x.1.2 : ℂ) * x.1.1, x.1.2, lt_of_lt_of_le one_pos x.2.2.1⟩ : UpperHalfSpace3))
      (continuous_mk (by fun_prop) (by fun_prop) _))
    ext p
    constructor
    · rintro ⟨⟨⟨w, h⟩, hw, hh⟩, rfl⟩
      refine ⟨hh, ?_⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hh.1])]
      nlinarith [mem_closedBall_zero_iff.1 hw, hh.1]
    · rintro ⟨h1, h2⟩
      refine ⟨⟨(p.base / (p.height : ℂ), p.height), ?_, h1⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos p.height_pos, div_le_iff₀ p.height_pos]
        exact h2
      · ext1
        · exact mul_div_cancel₀ _ (by exact_mod_cast p.height_pos.ne')
        · rfl
  · obtain ⟨h1, h2, -⟩ := hCR p hp
    rw [mem_ofPred_eq, (hpow n p).1, (hpow n p).2]
    have hh : R ≤ R * R * p.height :=
      calc R = R * R * (1 / R) := by field_simp
        _ ≤ _ := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left (h1.trans hh) (zpow_pos hc0 n).le]
  · obtain ⟨n, hn1, hn2⟩ : ∃ n : ℤ, 1 ≤ c ^ n * p.height ∧ c ^ n * p.height ≤ b := by
      obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow (inv_pos.2 p.height_pos) hb1
      have h1 : 1 ≤ b ^ (m + 1) * p.height := (inv_le_iff_one_le_mul₀ p.height_pos).1 hm2
      have h2 : b ^ (m + 1) * p.height ≤ b := by
        rw [zpow_add_one₀ (by linarith), mul_comm (b ^ m), mul_assoc]
        refine mul_le_of_le_one_right (by linarith) ?_
        have := mul_lt_mul_of_pos_right hm1 p.height_pos
        rw [inv_mul_cancel₀ p.height_pos.ne'] at this
        linarith
      rcases max_choice c c⁻¹ with hbc | hbc
      · exact ⟨m + 1, by rwa [← hbc], by conv_lhs => rw [← hbc]
                                         exact h2⟩
      · exact ⟨-(m + 1), by rwa [zpow_neg, ← inv_zpow, ← hbc],
          by conv_lhs => rw [zpow_neg, ← inv_zpow, ← hbc]
             exact h2⟩
    refine ⟨n, ?_, ?_⟩
    · rw [(hpow n p).1]; exact ⟨hn1, hn2⟩
    · rw [(hpow n p).1, (hpow n p).2]
      nlinarith [mul_le_mul_of_nonneg_left hp.out (zpow_pos hc0 n).le]

/-- A Poincaré extension that is the identity or has no fixed point has regions. -/
theorem hasRegions_of_free {g : SL(2, ℂ)}
    (hfree : toIsometryEquiv g = 1 ∨ ∀ p : UpperHalfSpace3, g • p ≠ p) :
    HasRegions (toIsometryEquiv g) := by
  rcases hfree with h | h
  · rw [h]; exact hasRegions_one
  by_cases htr : (g 0 0 + g 1 1) ^ 2 = 4
  · have hone : toIsometryEquiv g ≠ 1 := fun h1 => h default (by
      rw [← toIsometryEquiv_apply, h1]; rfl)
    obtain ⟨k, hk⟩ : ∃ k : SL(2, ℂ),
        toIsometryEquiv (k * g * k⁻¹) = toIsometryEquiv (translationMatrix 1) := by
      rcases mul_self_eq_mul_self_iff.1 (show (g 0 0 + g 1 1) * (g 0 0 + g 1 1) = 2 * 2 by
        linear_combination htr) with h2 | h2
      · obtain ⟨k, hk⟩ := exists_conj_eq_translationMatrix h2
          fun h1 => hone (by rw [h1, map_one])
        exact ⟨k, by rw [hk]⟩
      · obtain ⟨k, hk⟩ := exists_conj_eq_translationMatrix (A := -g)
          (by simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
              linear_combination -h2)
          fun h1 => hone (by rw [← toIsometryEquiv_neg, h1, map_one])
        exact ⟨k, by rw [← hk, map_mul, map_mul, map_mul, map_mul, toIsometryEquiv_neg]⟩
    refine .of_conj (toIsometryEquiv k) ?_
    rw [← map_inv, ← map_mul, ← map_mul, hk]
    exact hasRegions_translationMatrix
  · obtain ⟨k, a, hk⟩ := exists_conj_eq_dilationMatrix htr
    refine .of_conj (toIsometryEquiv k) ?_
    rw [← map_inv, ← map_mul, ← map_mul, hk]
    refine hasRegions_dilationMatrix fun ha => h (k⁻¹ • default) ?_
    have hd : dilationMatrix a • (default : UpperHalfSpace3) = default := by
      ext1 <;> simp [dilationMatrix_smul_base, dilationMatrix_smul_height, default, ha]
    rw [← hk, mul_smul, mul_smul, smul_eq_iff_eq_inv_smul] at hd
    exact hd

end UpperHalfSpace3

open UpperHalfSpace3

/-- A uniformizing group covered by finitely many cosets of the powers of one Poincaré extension
has infinite covolume. -/
theorem IsUniformizingGroup.measure_eq_top_of_forall_mem {X : Type*} [TopologicalSpace X]
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} (h : IsUniformizingGroup Γ X)
    {g : SL(2, ℂ)} (hg : toIsometryEquiv g ∈ Γ) {F : Set Γ} (hF : F.Finite)
    (hcov : ∀ γ : Γ, ∃ n : ℤ, ∃ f ∈ F, (⟨_, hg⟩ : Γ) ^ n * γ = f)
    {s : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure) :
    hyperbolicMeasure s = ⊤ := by
  have := h.countable
  obtain ⟨t, htm, ht⟩ := h.exists_measurableSet_existsUnique
  have htf : IsFundamentalDomain Γ t hyperbolicMeasure :=
    IsFundamentalDomain.mk' htm.nullMeasurableSet ht
  have hfree : toIsometryEquiv g = 1 ∨ ∀ p : UpperHalfSpace3, g • p ≠ p := by
    by_cases h1 : toIsometryEquiv g = 1
    · exact Or.inl h1
    · exact Or.inr fun p hp => h1 (congrArg Subtype.val (h.eq_one_of_smul_eq ⟨_, hg⟩ p hp))
  have htop : hyperbolicMeasure (⋃ f ∈ F, (fun p => f⁻¹ • p) ⁻¹' t) = ⊤ := by
    refine measure_eq_top_of_smul hfree (MeasurableSet.biUnion hF.countable fun f _ =>
      htm.preimage (measurable_const_smul _)) fun x => ?_
    obtain ⟨γ, hγ⟩ := (ht x).exists
    obtain ⟨n, f, hf, hnf⟩ := hcov γ⁻¹
    refine ⟨n, mem_iUnion₂.2 ⟨f, hf, ?_⟩⟩
    show f⁻¹ • ((⟨_, hg⟩ : Γ) ^ n).1 x ∈ t
    rw [← hnf, mul_inv_rev, inv_inv]
    show (γ * ((⟨_, hg⟩ : Γ) ^ n)⁻¹) • ((⟨_, hg⟩ : Γ) ^ n) • x ∈ t
    rwa [← mul_smul, inv_mul_cancel_right]
  rw [h.measure_eq hs htf]
  by_contra hne
  refine (lt_top_iff_ne_top.2 ?_).ne htop
  refine ne_top_of_le_ne_top (b := ∑ f ∈ hF.toFinset, hyperbolicMeasure t)
    (ENNReal.sum_ne_top.2 fun f _ => hne) ?_
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le hF.toFinset
    fun f => (fun p => f⁻¹ • p) ⁻¹' t).trans (Finset.sum_le_sum fun f _ => le_of_eq ?_))
  · exact fun x hx => by simpa using hx
  · exact (measurePreserving_isometryEquiv (f⁻¹).1).measure_preimage htm.nullMeasurableSet

end Canon

end

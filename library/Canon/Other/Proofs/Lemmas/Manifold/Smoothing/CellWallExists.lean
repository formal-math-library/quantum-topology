import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CellWall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Homotopy.Lifting

/-!
# Cell walls from wall charts

A function on the image of the shell cylinder whose zeros are a wall, with a chart of a band about
the round cylinder onto a neighbourhood of the zeros and a retraction onto them, gives a cell wall.
The term of the wall is the function saturated away from its zeros, and the chart is composed with
full turns of the round cylinder so that it does not wind round the axis.

## Main definitions

* `Canon.Smoothing.axisTurn`: the turn about the first axis by an angle that varies along it.

## Main results

* `Canon.Smoothing.nonempty_cellWall`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The turn of space about the first axis by the angle `θ t` at height `t`. -/
def axisTurn (θ : ℝ → ℝ) (x : E3) : E3 :=
  !₂[x 0, Real.cos (θ (x 0)) * x 1 - Real.sin (θ (x 0)) * x 2,
    Real.sin (θ (x 0)) * x 1 + Real.cos (θ (x 0)) * x 2]

theorem axisTurn_apply_zero (θ : ℝ → ℝ) (x : E3) : axisTurn θ x 0 = x 0 := by simp [axisTurn]

theorem cylinderRadius_axisTurn (θ : ℝ → ℝ) (x : E3) :
    cylinderRadius (axisTurn θ x) = cylinderRadius x := by
  unfold cylinderRadius
  congr 1
  simp [axisTurn]
  linear_combination (x 1 ^ 2 + x 2 ^ 2) * Real.sin_sq_add_cos_sq (θ (x 0))

theorem axisTurn_shellPoint (θ : ℝ → ℝ) (t r : ℝ) (z : Circle) :
    axisTurn θ (shellPoint t r z) = shellPoint t r (Circle.exp (θ t) * z) := by
  ext i
  fin_cases i <;> simp [axisTurn, shellPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im] <;> ring

theorem axisTurn_neg_axisTurn (θ : ℝ → ℝ) (x : E3) :
    axisTurn (fun t => -θ t) (axisTurn θ x) = x := by
  ext i
  fin_cases i <;> simp [axisTurn]
  · linear_combination x 1 * Real.sin_sq_add_cos_sq (θ (x 0))
  · linear_combination x 2 * Real.sin_sq_add_cos_sq (θ (x 0))

theorem axisTurn_eq_self {θ : ℝ → ℝ} {x : E3} {n : ℤ} (h : θ (x 0) = n * (2 * Real.pi)) :
    axisTurn θ x = x := by
  ext i
  fin_cases i <;> simp [axisTurn, h, Real.cos_int_mul_two_pi,
    show Real.sin (n * (2 * Real.pi)) = 0 by simpa using Real.sin_add_int_mul_two_pi 0 n]

theorem contDiff_axisTurn {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : ContDiff ℝ ∞ (axisTurn θ) := by
  refine contDiff_euclidean.2 fun i => ?_
  have hx : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : E3 => x j := fun j => by fun_prop
  have hc := Real.contDiff_cos.comp (hθ.comp (hx 0))
  have hs := Real.contDiff_sin.comp (hθ.comp (hx 0))
  fin_cases i <;> simp [axisTurn]
  exacts [hx 0, (hc.mul (hx 1)).sub (hs.mul (hx 2)), (hs.mul (hx 1)).add (hc.mul (hx 2))]

/-- The turn about the first axis as a diffeomorphism. -/
def axisTurnDiffeomorph {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 where
  toFun := axisTurn θ
  invFun := axisTurn fun t => -θ t
  left_inv := axisTurn_neg_axisTurn θ
  right_inv x := by simpa using axisTurn_neg_axisTurn (fun t => -θ t) x
  contMDiff_toFun := (contDiff_axisTurn hθ).contMDiff
  contMDiff_invFun := (contDiff_axisTurn hθ.neg).contMDiff

/-- Off a compact middle part of the axis a band is wherever the end clauses hold, so an open set
that holds the middle part of the wall holds the middle part of a thin band. -/
theorem exists_band_subset {O : Set E3} (hO : IsOpen O)
    (h : ∀ x, |x 0| ≤ 11 / 5 → cylinderRadius x = 3 / 2 → x ∈ O) :
    ∃ ε, 0 < ε ∧ ∀ x ∈ wallBand ε, |x 0| ≤ 11 / 5 → x ∈ O := by
  have hC : IsCompact ({x : E3 | |x 0| ≤ 11 / 5 ∧ cylinderRadius x ≤ 2} \ O) := by
    refine IsCompact.diff ?_ hO
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (f := fun x : E3 => |x 0|) (by fun_prop) continuous_const).inter
        (isClosed_le continuous_cylinderRadius continuous_const))
      (isBounded_iff_forall_norm_le.2 ⟨5, fun x hx => ?_⟩)
    have hr : x 1 ^ 2 + x 2 ^ 2 ≤ 2 ^ 2 :=
      (Real.sqrt_le_iff.1 hx.2).2
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_abs (x 0), abs_nonneg (x 0), hx.1, norm_nonneg x]
  rcases ({x : E3 | |x 0| ≤ 11 / 5 ∧ cylinderRadius x ≤ 2} \ O).eq_empty_or_nonempty with he | hne
  · refine ⟨1 / 4, by norm_num, fun x hx hx0 => by_contra fun hxO => ?_⟩
    exact he.subset ⟨⟨hx0,
      by linarith [(abs_lt.1 (show |cylinderRadius x - 3 / 2| < 1 / 4 from hx)).2]⟩, hxO⟩
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne
    (continuous_cylinderRadius.sub continuous_const).abs.continuousOn
  have hpos : 0 < |cylinderRadius p - 3 / 2| := abs_pos.2 fun h0 =>
    hp.2 (h p hp.1.1 (sub_eq_zero.1 h0))
  refine ⟨min (1 / 4) |cylinderRadius p - 3 / 2|, lt_min (by norm_num) hpos,
    fun x hx hx0 => by_contra fun hxO => ?_⟩
  have hx4 : |cylinderRadius x - 3 / 2| < 1 / 4 := hx.trans_le (min_le_left _ _)
  exact (not_lt.2 (isMinOn_iff.1 hmin x ⟨⟨hx0, by linarith [(abs_lt.1 hx4).2]⟩, hxO⟩))
    (hx.trans_le (min_le_right _ _))

/-- A continuous function on a round cylinder that is at least `1 / 4` in absolute value off the
middle, and has no zero, is bounded away from zero. -/
theorem exists_lt_abs_of_cylinder {f : E3 → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ContinuousOn f {x | cylinderRadius x = ρ}) (h0 : ∀ x, cylinderRadius x = ρ → f x ≠ 0)
    (hend : ∀ x, cylinderRadius x = ρ → 2 ≤ |x 0| → 1 / 4 ≤ |f x|) :
    ∃ ε, 0 < ε ∧ ∀ x, cylinderRadius x = ρ → ε < |f x| := by
  let C : Set E3 := {x | |x 0| ≤ 2 ∧ cylinderRadius x = ρ}
  have hC : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (f := fun x : E3 => |x 0|) (by fun_prop) continuous_const).inter
        (isClosed_eq continuous_cylinderRadius continuous_const))
      (isBounded_iff_forall_norm_le.2 ⟨ρ + 2, fun x hx => ?_⟩)
    have hr : x 1 ^ 2 + x 2 ^ 2 = ρ ^ 2 := by
      rw [← hx.2]; exact (Real.sq_sqrt (by positivity)).symm
    have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    nlinarith [sq_abs (x 0), abs_nonneg (x 0), hx.1, norm_nonneg x]
  have hne : C.Nonempty :=
    ⟨shellPoint 0 ρ 1, by simp [C, shellPoint_apply_zero, cylinderRadius_shellPoint hρ]⟩
  obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne (hf.mono fun x hx => hx.2).abs
  have hpos : 0 < |f p| := abs_pos.2 (h0 p hp.2)
  refine ⟨min (1 / 4) |f p| / 2, by positivity, fun x hx => ?_⟩
  rcases le_total |x 0| 2 with hx0 | hx0
  · linarith [isMinOn_iff.1 hmin x ⟨hx0, hx⟩, min_le_right (1 / 4) |f p|]
  · linarith [hend x hx hx0, min_le_left (1 / 4) |f p|, lt_min (by norm_num : (0:ℝ) < 1 / 4) hpos]

/-- An angle function on the round cylinder that is zero above and a full number of turns below is
unwound by turns about the axis. -/
theorem exists_axisTurn_winding {f : ℝ × Circle → Circle} (hf : Continuous f)
    (hend : ∀ t z, 11 / 5 ≤ |t| → f (t, z) = z) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 1 ≤ |t| → ∃ n : ℤ, θ t = n * (2 * Real.pi)) ∧
      ∀ z : Circle, ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, 11 / 5 ≤ |t| → ψ t = 0) ∧
        ∀ t, f (t, Circle.exp (θ t) * z) = z * Circle.exp (ψ t) := by
  let u : C(ℝ × ℝ, Circle) := ⟨fun p => f (p.1, Circle.exp p.2) / Circle.exp p.2, by fun_prop⟩
  have hu : ∀ p : ℝ × ℝ, 11 / 5 ≤ |p.1| → u p = 1 := fun p hp => by simp [u, hend _ _ hp]
  obtain ⟨φ, ⟨hφ₀, hφ⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts u
    (11 / 5, 0) (e₀ := (0 : ℝ)) (by rw [Circle.exp_zero, hu]; norm_num)
  have hexp : ∀ p, Circle.exp (φ p) = u p := congr_fun hφ
  have hconst : ∀ s : Set (ℝ × ℝ), IsPreconnected s → (∀ p ∈ s, 11 / 5 ≤ |p.1|) →
      ∀ p ∈ s, ∀ q ∈ s, φ p = φ q := fun s hs hs' p hp q hq => by
    have h1 : ∀ x ∈ s, φ x ∈ range (fun k : ℤ => (k : ℝ) * (2 * Real.pi)) := fun x hx =>
      (Circle.exp_eq_one.1 ((hexp x).trans (hu x (hs' x hx)))).imp fun k hk => hk.symm
    have hd : IsDiscrete (range fun k : ℤ => (k : ℝ) * (2 * Real.pi)) := by
      refine (isDiscrete_iff_discreteTopology.2 ?_)
      have : DiscreteTopology (AddSubgroup.zmultiples (2 * Real.pi)) := inferInstance
      refine DiscreteTopology.of_subset this ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨k, by simp⟩
    exact (hs.image φ φ.continuous.continuousOn).constant_of_mapsTo hd continuousOn_id
      (fun x hx => by obtain ⟨a, ha, rfl⟩ := hx; exact h1 a ha) ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
  have hup : ∀ p : ℝ × ℝ, 11 / 5 ≤ p.1 → φ p = 0 := fun p hp => by
    rw [← hφ₀]
    exact hconst (Ici (11 / 5) ×ˢ univ) (isPreconnected_Ici.prod isPreconnected_univ)
      (fun q hq => le_trans hq.1 (le_abs_self _)) p ⟨hp, trivial⟩ _ ⟨le_refl (11 / 5 : ℝ), trivial⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1
    ((hexp (-(11 / 5), 0)).trans (hu _ (by norm_num)))
  have hdown : ∀ p : ℝ × ℝ, p.1 ≤ -(11 / 5) → φ p = n * (2 * Real.pi) := fun p hp => by
    rw [← hn]
    exact hconst (Iic (-(11 / 5)) ×ˢ univ) (isPreconnected_Iic.prod isPreconnected_univ)
      (fun q hq => le_trans (by linarith [show q.1 ≤ -(11 / 5) from hq.1]) (neg_le_abs q.1)) p
      ⟨hp, trivial⟩ _ ⟨le_refl (-(11 / 5) : ℝ), trivial⟩
  let θ : ℝ → ℝ := fun t => -(n * (2 * Real.pi)) * Real.smoothTransition ((1 - t) / 2)
  have hθ : ContDiff ℝ ∞ θ :=
    contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const 2))
  have hθ1 : ∀ t, 1 ≤ t → θ t = 0 := fun t ht => by
    simp [θ, Real.smoothTransition.zero_of_nonpos (show (1 - t) / 2 ≤ 0 by linarith)]
  have hθ2 : ∀ t, t ≤ -1 → θ t = -(n * (2 * Real.pi)) := fun t ht => by
    simp [θ, Real.smoothTransition.one_of_one_le (show 1 ≤ (1 - t) / 2 by linarith)]
  refine ⟨θ, hθ, fun t ht => ?_, fun z => ?_⟩
  · rcases le_abs.1 ht with h | h
    · exact ⟨0, by simp [hθ1 t h]⟩
    · exact ⟨-n, by simp [hθ2 t (by linarith)]⟩
  refine ⟨fun t => φ (t, θ t + Complex.arg z) + θ t, ?_, fun t ht => ?_, fun t => ?_⟩
  · have := hθ.continuous
    fun_prop
  · rcases le_abs.1 ht with h | h
    · simp [hup (t, _) h, hθ1 t (by linarith)]
    · simp only []
      rw [hdown (t, _) (show t ≤ -(11 / 5) by linarith), hθ2 t (by linarith)]
      ring
  · have he : Circle.exp (θ t) * z = Circle.exp (θ t + Complex.arg z) := by
      rw [Circle.exp_add, Circle.exp_arg]
    rw [he, Circle.exp_add (φ _), hexp]
    show _ = z * (f (t, Circle.exp (θ t + Complex.arg z)) / Circle.exp (θ t + Complex.arg z) *
      Circle.exp (θ t))
    rw [← he, div_mul_eq_mul_div, mul_div_assoc', eq_div_iff_mul_eq']
    ac_rfl

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N]

/-- A wall function with a chart of a band and a retraction onto its zeros gives a cell wall. -/
theorem nonempty_cellWall {e : E3 → N} (he : IsOpenEmbedding (shellCylinder.domRestrict e))
    {H : N → ℝ} (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H (e '' shellCylinder))
    (hend : ∀ x ∈ shellCylinder, 2 ≤ |x 0| → H (e x) = cylinderRadius x - 3 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ : ∀ x ∈ shellCylinder,
      (cylinderRadius x ≤ 1 + δ → H (e x) < 0) ∧ (2 - δ ≤ cylinderRadius x → 0 < H (e x)))
    {η : ℝ} (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    {w : E3 → N} (hw : IsOpenEmbedding ((wallBand η).domRestrict w))
    (hwreg : wallBand η ⊆ regularSet w) (hwS : MapsTo w (wallBand η) (e '' shellCylinder))
    (hwend : ∀ x ∈ wallBand η, 11 / 5 ≤ |x 0| → w x = e x)
    (hwH : ∀ x ∈ wallBand η, H (w x) = cylinderRadius x - 3 / 2)
    (hwA : w '' {x | cylinderRadius x = 3 / 2} = {y ∈ e '' shellCylinder | H y = 0})
    {r : N → N} (hr : ContinuousOn r (e '' shellCylinder))
    (hrA : MapsTo r (e '' shellCylinder) {y ∈ e '' shellCylinder | H y = 0})
    (hrfix : ∀ y ∈ e '' shellCylinder, H y = 0 → r y = y) : Nonempty (CellWall e) := by
  set g := invFunOn e shellCylinder
  have hinj : InjOn e shellCylinder := injOn_iff_injective.2 he.injective
  have hg : LeftInvOn g e shellCylinder := hinj.leftInvOn_invFunOn
  have heg : ∀ y ∈ e '' shellCylinder, g y ∈ shellCylinder ∧ e (g y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hW : IsOpen (e '' shellCylinder) := by
    rw [← range_domRestrict]; exact he.isOpen_range
  have hgc : ContinuousOn g (e '' shellCylinder) := by
    refine (continuousOn_open_iff hW).2 fun U hU => ?_
    convert he.isOpenMap _ (hU.preimage continuous_subtype_val) using 1
    ext y
    constructor
    · rintro ⟨hy, hyU⟩
      exact ⟨⟨g y, (heg y hy).1⟩, hyU, (heg y hy).2⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x.1, x.2, rfl⟩, show g (e x.1) ∈ U by rw [hg x.2]; exact hx⟩
  have hHe : ContinuousOn (fun x => H (e x)) shellCylinder :=
    hH.continuousOn.comp (continuousOn_iff_continuous_domRestrict.2 he.continuous)
      (mapsTo_image e _)
  -- the saturation radii and the width
  set d := min δ (1 / 4) with hd
  have hd0 : 0 < d := lt_min hδ0 (by norm_num)
  have hd4 : d ≤ 1 / 4 := min_le_right _ _
  have hdδ : d ≤ δ := min_le_left _ _
  have hmemI : ∀ x, cylinderRadius x = 1 + d → x ∈ shellCylinder := fun x hx =>
    ⟨by linarith, by linarith⟩
  have hmemO : ∀ x, cylinderRadius x = 2 - d → x ∈ shellCylinder := fun x hx =>
    ⟨by linarith, by linarith⟩
  obtain ⟨ε₁, hε₁, hI⟩ := exists_lt_abs_of_cylinder (ρ := 1 + d) (by linarith) (hHe.mono hmemI)
    (fun x hx => ((hδ x (hmemI x hx)).1 (by linarith)).ne) fun x hx hx0 => by
      rw [hend x (hmemI x hx) hx0, abs_of_neg (by linarith)]; linarith
  obtain ⟨ε₂, hε₂, hO⟩ := exists_lt_abs_of_cylinder (ρ := 2 - d) (by linarith) (hHe.mono hmemO)
    (fun x hx => ((hδ x (hmemO x hx)).2 (by linarith)).ne') fun x hx hx0 => by
      rw [hend x (hmemO x hx) hx0, abs_of_pos (by linarith)]; linarith
  have hO' : IsOpen (wallBand η ∩ w ⁻¹' (e '' {x | 1 + d < cylinderRadius x ∧
      cylinderRadius x < 2 - d})) := by
    refine (continuousOn_iff_continuous_domRestrict.2 hw.continuous).isOpen_inter_preimage
      (isOpen_wallBand η) ?_
    have : IsOpen {p : shellCylinder | 1 + d < cylinderRadius p.1 ∧ cylinderRadius p.1 < 2 - d} :=
      ((isOpen_lt continuous_const continuous_cylinderRadius).inter
        (isOpen_lt continuous_cylinderRadius continuous_const)).preimage continuous_subtype_val
    convert he.isOpenMap _ this using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x.1, hx, rfl⟩
  obtain ⟨ε₃, hε₃, hM⟩ := exists_band_subset hO' fun x _ hx => by
    refine ⟨roundWall_subset_wallBand hη hx, ?_⟩
    obtain ⟨⟨p, hp, hpe⟩, h0⟩ := hwA.subset ⟨x, hx, rfl⟩
    rw [← hpe] at h0
    exact ⟨p, ⟨not_le.1 fun h => ((hδ p hp).1 (by linarith)).ne h0,
      not_le.1 fun h => ((hδ p hp).2 (by linarith)).ne' h0⟩, hpe⟩
  obtain ⟨ε₄, hε₄, hN⟩ : ∃ ε, 0 < ε ∧ ∀ x ∈ shellCylinder, |x 0| ≤ 11 / 5 →
      1 + d ≤ cylinderRadius x → cylinderRadius x ≤ 2 - d → |H (e x)| < ε →
      e x ∈ w '' wallBand η := by
    have hec := continuousOn_iff_continuous_domRestrict.2 he.continuous
    have hV : IsOpen (shellCylinder ∩ e ⁻¹' (w '' wallBand η)) :=
      hec.isOpen_inter_preimage isOpen_shellCylinder
        (by rw [← range_domRestrict]; exact hw.isOpen_range)
    set C := {x : E3 | |x 0| ≤ 11 / 5 ∧ 1 + d ≤ cylinderRadius x ∧ cylinderRadius x ≤ 2 - d} \
      (shellCylinder ∩ e ⁻¹' (w '' wallBand η))
    have hC : IsCompact C := by
      refine IsCompact.diff ?_ hV
      refine Metric.isCompact_of_isClosed_isBounded
        ((isClosed_le (f := fun x : E3 => |x 0|) (by fun_prop) continuous_const).inter
          ((isClosed_le continuous_const continuous_cylinderRadius).inter
            (isClosed_le continuous_cylinderRadius continuous_const)))
        (isBounded_iff_forall_norm_le.2 ⟨5, fun x hx => ?_⟩)
      have hr : x 1 ^ 2 + x 2 ^ 2 ≤ 2 ^ 2 :=
        (Real.sqrt_le_iff.1 (show cylinderRadius x ≤ 2 by linarith [hx.2.2])).2
      have hsq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      nlinarith [sq_abs (x 0), abs_nonneg (x 0), hx.1, norm_nonneg x]
    have hCs : C ⊆ shellCylinder := fun x hx =>
      ⟨by linarith [hx.1.2.1], by linarith [hx.1.2.2]⟩
    rcases C.eq_empty_or_nonempty with hCe | hne
    · exact ⟨1, one_pos, fun x hx h0 h1 h2 _ => by_contra fun h =>
        hCe.subset ⟨⟨h0, h1, h2⟩, fun h' => h h'.2⟩⟩
    obtain ⟨p, hp, hmin⟩ := hC.exists_isMinOn hne (hHe.mono hCs).abs
    refine ⟨|H (e p)|, abs_pos.2 fun h0 => hp.2 ⟨hCs hp, ?_⟩, fun x hx h0 h1 h2 hH' =>
      by_contra fun h => (isMinOn_iff.1 hmin x ⟨⟨h0, h1, h2⟩, fun h' => h h'.2⟩).not_gt hH'⟩
    obtain ⟨q, hq, hqe⟩ := hwA.ge ⟨mem_image_of_mem e (hCs hp), h0⟩
    exact ⟨q, roundWall_subset_wallBand hη hq, hqe⟩
  set η' := min (min η (1 / 4)) (min ε₁ (min ε₂ (min ε₃ ε₄))) with hη'
  have hη'0 : 0 < η' :=
    lt_min (lt_min hη (by norm_num)) (lt_min hε₁ (lt_min hε₂ (lt_min hε₃ hε₄)))
  have hη'η : η' ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hη'4 : η' ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη'1 : η' ≤ ε₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hη'2 : η' ≤ ε₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη'34 : η' ≤ min ε₃ ε₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη'3 : η' ≤ ε₃ := hη'34.trans (min_le_left _ _)
  have hη'4' : η' ≤ ε₄ := hη'34.trans (min_le_right _ _)
  have hband : wallBand η' ⊆ wallBand η := fun x (hx : |_| < η') => hx.trans_le hη'η
  -- the unwinding turn
  set cw := g ∘ w with hcw
  have hcwc : ContinuousOn cw (wallBand η) :=
    hgc.comp (continuousOn_iff_continuous_domRestrict.2 hw.continuous) hwS
  have hcws : MapsTo cw (wallBand η) shellCylinder := fun x hx => (heg _ (hwS hx)).1
  have hcwend : ∀ x ∈ wallBand η, 11 / 5 ≤ |x 0| → cw x = x := fun x hx hx0 => by
    show g (w x) = x
    rw [hwend x hx hx0]
    refine hg ?_
    by_contra hxs
    rcases not_and_or.1 hxs with h | h
    · linarith [(abs_lt.1 (show |cylinderRadius x - 3 / 2| < η from hx)).1, not_lt.1 h]
    · linarith [(abs_lt.1 (show |cylinderRadius x - 3 / 2| < η from hx)).2, not_lt.1 h]
  have hwall : ∀ (t : ℝ) (z : Circle), shellPoint t (3 / 2) z ∈ wallBand η := fun t z =>
    roundWall_subset_wallBand hη (cylinderRadius_shellPoint (by norm_num) t z)
  obtain ⟨θ, hθ, hθn, hwind⟩ := exists_axisTurn_winding
    (f := fun q => shellAngle (cw (shellPoint q.1 (3 / 2) q.2)))
    ((continuousOn_shellAngle.comp hcwc fun x hx => pos_of_mem_shellCylinder
      (hcws hx)).comp_continuous (continuous_shellPoint.comp
        (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))) fun q => hwall _ _)
    fun t z ht => by
      show shellAngle (cw (shellPoint t (3 / 2) z)) = z
      rw [hcwend _ (hwall t z) (by rwa [shellPoint_apply_zero]),
        shellAngle_shellPoint (by norm_num)]
  set R := axisTurnDiffeomorph hθ
  have hRρ : ∀ x, cylinderRadius (R x) = cylinderRadius x := cylinderRadius_axisTurn θ
  have hR0 : ∀ x, R x 0 = x 0 := axisTurn_apply_zero θ
  have hRb : ∀ x ∈ wallBand η', R x ∈ wallBand η := fun x hx => by
    show |cylinderRadius (R x) - 3 / 2| < η
    rw [hRρ]; exact hband hx
  have hRend : ∀ x, 1 ≤ |x 0| → R x = x := fun x hx =>
    let ⟨n, hn⟩ := hθn _ hx
    axisTurn_eq_self hn
  have hRwall : R '' {x | cylinderRadius x = 3 / 2} = {x | cylinderRadius x = 3 / 2} := by
    refine subset_antisymm ?_ fun x hx => ⟨R.symm x, ?_, R.apply_symm_apply x⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hRρ x).trans hx
    · show cylinderRadius (R.symm x) = 3 / 2
      rw [← hRρ, R.apply_symm_apply]; exact hx
  have hchartA : (cw ∘ R) '' {x | cylinderRadius x = 3 / 2} =
      g '' {y ∈ e '' shellCylinder | H y = 0} := by
    rw [image_comp, hRwall, hcw, image_comp, hwA]
  have hmid : ∀ x ∈ wallBand η', 1 + d < cylinderRadius (cw (R x)) ∧
      cylinderRadius (cw (R x)) < 2 - d := fun x hx => by
    have hb : R x ∈ wallBand η := hRb x hx
    have hρ := abs_lt.1 (show |cylinderRadius x - 3 / 2| < η' from hx)
    rcases le_total |R x 0| (11 / 5) with h | h
    · obtain ⟨p, hp, hpe⟩ := (hM (R x) (show |cylinderRadius (R x) - 3 / 2| < ε₃ by
        rw [hRρ]; exact lt_of_lt_of_le hx hη'3) h).2
      have : cw (R x) = p := by
        show g (w (R x)) = p
        rw [← hpe]
        exact hg ⟨by linarith [hp.1], by linarith [hp.2]⟩
      rw [this]; exact hp
    · rw [hcwend _ hb h, hRρ]
      exact ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
  -- the term
  let τ : E3 → ℝ := fun x => if cylinderRadius x ≤ 1 + d then 2 else
    if 2 - d ≤ cylinderRadius x then 0 else wallTerm η' (H (e x) + 3 / 2)
  have hτ2 : ∀ x, cylinderRadius x ≤ 1 + d → τ x = 2 := fun x hx => if_pos hx
  have hτ0 : ∀ x, 2 - d ≤ cylinderRadius x → τ x = 0 := fun x hx =>
    (if_neg (not_le.2 (show 1 + d < cylinderRadius x by linarith))).trans (if_pos hx)
  have hτ1 : ∀ x, 1 + d < cylinderRadius x → cylinderRadius x < 2 - d →
      τ x = wallTerm η' (H (e x) + 3 / 2) := fun x hx hx' =>
    (if_neg (not_le.2 hx)).trans (if_neg (not_le.2 hx'))
  have hneg : ∀ x, cylinderRadius x = 1 + d → H (e x) < -η' := fun x hx => by
    have := hI x hx
    rw [abs_of_neg ((hδ x (hmemI x hx)).1 (by linarith))] at this
    linarith
  have hpos : ∀ x, cylinderRadius x = 2 - d → η' < H (e x) := fun x hx => by
    have := hO x hx
    rw [abs_of_pos ((hδ x (hmemO x hx)).2 (by linarith))] at this
    linarith
  have hcases : ∀ x, (τ =ᶠ[𝓝 x] fun _ => 2) ∨ (τ =ᶠ[𝓝 x] fun _ => 0) ∨
      (x ∈ shellCylinder ∧ τ =ᶠ[𝓝 x] fun y => wallTerm η' (H (e y) + 3 / 2)) := fun x => by
    rcases lt_trichotomy (cylinderRadius x) (1 + d) with h | h | h
    · left
      filter_upwards [continuous_cylinderRadius.continuousAt.eventually (gt_mem_nhds h)] with y hy
      exact hτ2 y hy.le
    · left
      have hx := hmemI x h
      filter_upwards [continuous_cylinderRadius.continuousAt.eventually
          (gt_mem_nhds (show cylinderRadius x < 2 - d by linarith)),
        (hHe.continuousAt (isOpen_shellCylinder.mem_nhds hx)).eventually
          (gt_mem_nhds (hneg x h))] with y hy hy'
      simp only [τ]
      split_ifs with h1 h2
      · rfl
      · linarith
      · exact wallTerm_of_ge hη'0 (by linarith)
    rcases lt_trichotomy (cylinderRadius x) (2 - d) with h' | h' | h'
    · refine .inr (.inr ⟨⟨by linarith, by linarith⟩, ?_⟩)
      filter_upwards [continuous_cylinderRadius.continuousAt.eventually (lt_mem_nhds h),
        continuous_cylinderRadius.continuousAt.eventually (gt_mem_nhds h')] with y hy hy'
      exact hτ1 y hy hy'
    · refine .inr (.inl ?_)
      have hx := hmemO x h'
      filter_upwards [continuous_cylinderRadius.continuousAt.eventually
          (lt_mem_nhds (show 1 + d < cylinderRadius x by linarith)),
        (hHe.continuousAt (isOpen_shellCylinder.mem_nhds hx)).eventually
          (lt_mem_nhds (hpos x h'))] with y hy hy'
      simp only [τ, if_neg (not_le.2 hy)]
      split_ifs with h2
      · rfl
      · exact wallTerm_of_le hη'0 (by linarith)
    · refine .inr (.inl ?_)
      filter_upwards [continuous_cylinderRadius.continuousAt.eventually (lt_mem_nhds h')] with y hy
      exact hτ0 y hy.le
  have hwt : Continuous (wallTerm η') :=
    contDiff_ramp.continuous.comp (by fun_prop)
  refine ⟨{
    width := η', width_pos := hη'0, width_le := hη'4
    margin := d, margin_pos := hd0
    chart := cw ∘ R, term := τ, ret := g ∘ r ∘ e
    isOpenEmbedding_chart := ?_
    mapsTo_chart := fun x hx => hcws (hRb x hx)
    chart_end := fun x hx hx0 => by
      show cw (R x) = x
      rw [hRend x (by linarith), hcwend x (hband hx) hx0]
    regular_chart := ?_
    term_chart := fun x hx => ?_
    term_end := fun x hx => ?_
    term_outer := hτ0
    term_inner := hτ2
    term_mem_image := fun x hx => ?_
    continuous_term := ?_
    smooth_term := fun x hx => ?_
    continuousOn_ret := hgc.comp (hr.comp
      (continuousOn_iff_continuous_domRestrict.2 he.continuous) (mapsTo_image e _))
      fun x hx => (hrA (mem_image_of_mem e hx)).1
    mapsTo_ret := fun x hx => by
      rw [hchartA]; exact ⟨_, hrA (mem_image_of_mem e hx), rfl⟩
    ret_wall := fun x hx => ?_
    winding := fun z => ?_ }⟩
  · let F : wallBand η' → shellCylinder := fun x => ⟨cw (R x), hcws (hRb _ x.2)⟩
    have hF : IsOpenEmbedding F := by
      refine (IsOpenEmbedding.of_comp_iff F he).1 ?_
      have hfac : shellCylinder.domRestrict e ∘ F = (wallBand η).domRestrict w ∘
          fun x : wallBand η' => (⟨R x, hRb _ x.2⟩ : wallBand η) :=
        funext fun x => (heg _ (hwS (hRb _ x.2))).2
      rw [hfac]
      refine hw.comp ((IsOpenEmbedding.of_comp_iff _
        (isOpen_wallBand η).isOpenEmbedding_subtypeVal).1 ?_)
      exact R.toHomeomorph.isOpenEmbedding.comp (isOpen_wallBand η').isOpenEmbedding_subtypeVal
    exact isOpen_shellCylinder.isOpenEmbedding_subtypeVal.comp hF
  · intro x hx
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq (f := w ∘ R)
      (IsLocalDiffeomorphAt.comp (𝓡 3) N (R.isLocalDiffeomorph x) (hwreg (hRb x hx))) ?_
    filter_upwards [(isOpen_wallBand η').mem_nhds hx] with y hy
    exact (heg _ (hwS (hRb y hy))).2
  · obtain ⟨h1, h2⟩ := hmid x hx
    show τ (cw (R x)) = _
    simp only [τ, if_neg (not_le.2 h1), if_neg (not_le.2 h2)]
    rw [show e (cw (R x)) = w (R x) from (heg _ (hwS (hRb x hx))).2, hwH _ (hRb x hx), hRρ,
      sub_add_cancel]
  · simp only [τ]
    split_ifs with h1 h2
    · exact (wallTerm_of_ge hη'0 (by linarith)).symm
    · exact (wallTerm_of_le hη'0 (by linarith)).symm
    · rw [hend x ⟨by linarith, by linarith⟩ hx, sub_add_cancel]
  · have h1 : 1 + d < cylinderRadius x := not_le.1 fun h => by
      rw [hτ2 x h] at hx; exact lt_irrefl _ hx.2
    have h2 : cylinderRadius x < 2 - d := not_le.1 fun h => by
      rw [hτ0 x h] at hx; exact lt_irrefl _ hx.1
    rw [hτ1 x h1 h2] at hx
    have hs : x ∈ shellCylinder := ⟨by linarith, by linarith⟩
    have hsmall : |H (e x)| < η' := by
      refine abs_lt.2 ⟨not_le.1 fun h => ?_, not_le.1 fun h => ?_⟩
      · rw [wallTerm_of_ge hη'0 (by linarith)] at hx; exact lt_irrefl _ hx.2
      · rw [wallTerm_of_le hη'0 (by linarith)] at hx; exact lt_irrefl _ hx.1
    rcases le_total |x 0| (11 / 5) with h0 | h0
    · obtain ⟨y, hy, hye⟩ := hN x hs h0 h1.le h2.le (hsmall.trans_le hη'4')
      refine ⟨R.symm y, ?_, ?_⟩
      · show |cylinderRadius (R.symm y) - 3 / 2| < η'
        rwa [← hRρ, R.apply_symm_apply, ← hwH y hy, hye]
      · show g (w (R (R.symm y))) = x
        rw [R.apply_symm_apply, hye, hg hs]
    · have hb : x ∈ wallBand η' := by
        show |cylinderRadius x - 3 / 2| < η'
        rwa [← hend x hs (by linarith)]
      refine ⟨x, hb, ?_⟩
      show cw (R x) = x
      rw [hRend x (by linarith), hcwend x (hband hb) h0]
  · refine continuous_iff_continuousAt.2 fun x => ?_
    rcases hcases x with h | h | ⟨hs, h⟩
    · exact continuousAt_const.congr_of_eventuallyEq h
    · exact continuousAt_const.congr_of_eventuallyEq h
    · exact (hwt.continuousAt.comp ((hHe.continuousAt
        (isOpen_shellCylinder.mem_nhds hs)).add continuousAt_const)).congr_of_eventuallyEq h
  · have hgx : Tendsto g (𝓝 (e x)) (𝓝 x) := by
      have := (hgc.continuousAt (hW.mem_nhds (mem_image_of_mem e hx))).tendsto
      rwa [hg hx] at this
    rcases hcases x with h | h | ⟨-, h⟩
    · exact contMDiffAt_const.congr_of_eventuallyEq (hgx.eventually h)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hgx.eventually h)
    · have hcomp : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => wallTerm η' (H y + 3 / 2)) (e x) :=
        ContMDiff.contMDiffAt (contDiff_ramp.comp ((contDiff_const.sub
          (((contDiff_id.add contDiff_const).sub contDiff_const).div_const η')))).contMDiff
          |>.comp (e x) (hH.contMDiffAt (hW.mem_nhds (mem_image_of_mem e hx)))
      refine hcomp.congr_of_eventuallyEq ?_
      filter_upwards [hgx.eventually h, hW.mem_nhds (mem_image_of_mem e hx)] with y hy hyW
      show τ (g y) = _
      rw [hy, (heg y hyW).2]
  · have hRx : R x ∈ wallBand η := roundWall_subset_wallBand hη ((hRρ x).trans hx)
    have h0 : H (w (R x)) = 0 := by rw [hwH _ hRx, hRρ, hx, sub_self]
    show g (r (e (cw (R x)))) = cw (R x)
    rw [show e (cw (R x)) = w (R x) from (heg _ (hwS hRx)).2, hrfix _ (hwS hRx) h0]
    rfl
  · obtain ⟨ψ, hψ, hψ0, hψ1⟩ := hwind z
    refine ⟨ψ, hψ, hψ0, fun t => ?_⟩
    show shellAngle (cw (axisTurn θ (shellPoint t (3 / 2) z))) = _
    rw [axisTurn_shellPoint]
    exact hψ1 t

end Canon.Smoothing

end

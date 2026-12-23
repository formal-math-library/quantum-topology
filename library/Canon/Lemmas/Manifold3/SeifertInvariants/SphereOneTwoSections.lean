/-
Further sections of the fibration of type (1, 2) of the 3-sphere.
-/
import Canon.Lemmas.Manifold3.SeifertInvariants.SphereOneTwo

/-!
# Further sections in the fibration of type (1, 2) of the 3-sphere

The set where `u` is positive is a second section over the annulus `|u| / 2 ≤ |v| ≤ 2 |u|`; the
set that follows `slice` where `|u| ≤ |v|` and this section elsewhere meets each fibre of the
annulus once but is not closed.

* `Manifold3.SphereOneTwo.slicePos`, `Manifold3.SphereOneTwo.sliceJump`: the two sets.
* `Manifold3.SphereOneTwo.slicePos_boundary_regular`,
  `Manifold3.SphereOneTwo.slicePos_boundary_singular`: the curves of the first on the tori.
-/

open Set Metric Topology ComplexConjugate

noncomputable section

namespace Manifold3.SphereOneTwo

/-- The points of the annulus with `u` a positive real number. -/
def slicePos : Set S3 := {x | (‖v x‖ ≤ 2 * ‖u x‖ ∧ ‖u x‖ ≤ 2 * ‖v x‖) ∧ u x = (‖u x‖ : ℂ)}

/-- The points of `slice` with `|u| ≤ |v|` and those of `slicePos` with `|v| < |u|`. -/
def sliceJump : Set S3 := {x | ‖u x‖ ≤ ‖v x‖ ∧ x ∈ slice ∨ ‖v x‖ < ‖u x‖ ∧ x ∈ slicePos}

/-- The moduli of the coordinates are constant on fibres. -/
theorem norm_eq_of_fibres {x y : S3} (h : fibration.fibres x y) :
    ‖u y‖ = ‖u x‖ ∧ ‖v y‖ = ‖v x‖ := by
  obtain ⟨θ, hu, hv⟩ := fibres_iff.1 h
  rw [hu, hv, norm_mul, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, one_mul]
  exact ⟨rfl, rfl⟩

/-- The section with `u` positive is closed. -/
theorem isClosed_slicePos : IsClosed slicePos :=
  ((isClosed_le continuous_v.norm (continuous_const.mul continuous_u.norm)).inter
    (isClosed_le continuous_u.norm (continuous_const.mul continuous_v.norm))).inter
    (isClosed_eq continuous_u (Complex.continuous_ofReal.comp continuous_u.norm))

/-- Each fibre of the annulus meets the section with `u` positive once. -/
theorem existsUnique_slicePos {x : S3} (hx : ‖v x‖ ≤ 2 * ‖u x‖ ∧ ‖u x‖ ≤ 2 * ‖v x‖) :
    ∃! y, y ∈ slicePos ∧ fibration.fibres x y := by
  obtain ⟨hu, -⟩ := ne_zero_of_mem_remainder hx
  let θ : Circle := ⟨(‖u x‖ : ℂ) / u x, by simp [Submonoid.unitSphere, hu]⟩
  have hθ : (θ : ℂ) * u x = (‖u x‖ : ℂ) := div_mul_cancel₀ _ hu
  have h1 : Complex.normSq ((θ : ℂ) * u x) + Complex.normSq ((θ : ℂ) ^ 2 * v x) = 1 := by
    rw [map_mul, map_mul, map_pow, Circle.normSq_coe, one_pow, one_mul, one_mul,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_sq_add]
  let y : S3 := point ((θ : ℂ) * u x) ((θ : ℂ) ^ 2 * v x) (h1 ▸ one_pos)
  have hyu : u y = (θ : ℂ) * u x := by simp [y, factor_eq_one h1]
  have hyv : v y = (θ : ℂ) ^ 2 * v x := by simp [y, factor_eq_one h1]
  have hf : fibration.fibres x y := fibres_iff.2 ⟨θ, hyu, hyv⟩
  obtain ⟨n1, n2⟩ := norm_eq_of_fibres hf
  refine ⟨y, ⟨⟨by rw [n1, n2]; exact hx, by rw [n1, hyu, hθ]⟩, hf⟩, fun z hz => ?_⟩
  obtain ⟨⟨-, hzu'⟩, hzf⟩ := hz
  obtain ⟨η, hzu, hzv⟩ := fibres_iff.1 hzf
  rw [(norm_eq_of_fibres hzf).1, hzu] at hzu'
  have hη : η = θ := Circle.ext (mul_right_cancel₀ hu (hzu'.trans hθ.symm))
  exact ext (by rw [hzu, hyu, hη]) (by rw [hzv, hyv, hη])

/-- Each fibre of the annulus meets the jumping section once. -/
theorem existsUnique_sliceJump {x : S3} (hx : ‖v x‖ ≤ 2 * ‖u x‖ ∧ ‖u x‖ ≤ 2 * ‖v x‖) :
    ∃! y, y ∈ sliceJump ∧ fibration.fibres x y := by
  rcases le_or_gt ‖u x‖ ‖v x‖ with h | h
  · obtain ⟨y, ⟨hy, hf⟩, hu⟩ := slice_isSection.2 x hx
    obtain ⟨n1, n2⟩ := norm_eq_of_fibres hf
    refine ⟨y, ⟨Or.inl ⟨by rw [n1, n2]; exact h, hy⟩, hf⟩, fun z hz => hu z ⟨?_, hz.2⟩⟩
    obtain ⟨m1, m2⟩ := norm_eq_of_fibres hz.2
    exact (hz.1.resolve_right fun h' => by rw [m1, m2] at h'; exact h'.1.not_ge h).2
  · obtain ⟨y, ⟨hy, hf⟩, hu⟩ := existsUnique_slicePos hx
    obtain ⟨n1, n2⟩ := norm_eq_of_fibres hf
    refine ⟨y, ⟨Or.inr ⟨by rw [n1, n2]; exact h, hy⟩, hf⟩, fun z hz => hu z ⟨?_, hz.2⟩⟩
    obtain ⟨m1, m2⟩ := norm_eq_of_fibres hz.2
    exact (hz.1.resolve_left fun h' => by rw [m1, m2] at h'; exact h'.1.not_gt h).2

/-- The jump along `|u| = |v|` makes the set not closed. -/
theorem not_isClosed_sliceJump : ¬IsClosed sliceJump := by
  intro hc
  have hpos : ∀ t : ℝ, 0 < Complex.normSq 1 + Complex.normSq ((t : ℂ) * Complex.I) := fun t => by
    rw [map_one]; exact add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _)
  let f : ℝ → S3 := fun t => point 1 ((t : ℂ) * Complex.I) (hpos t)
  have hf : Continuous f := continuous_point (by fun_prop) (by fun_prop) hpos
  have hsub : f '' Ico (1 / 2) 1 ⊆ sliceJump := by
    rintro _ ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hk := factor_pos (hpos t)
    have hu : ‖u (f t)‖ = factor 1 ((t : ℂ) * Complex.I) := by
      simp [f, abs_of_pos hk]
    have hv : ‖v (f t)‖ = factor 1 ((t : ℂ) * Complex.I) * t := by
      simp [f, abs_of_pos hk, abs_of_pos (show (0 : ℝ) < t by linarith)]
    refine Or.inr ⟨by rw [hu, hv]; nlinarith, ⟨?_, ?_⟩, ?_⟩
    · rw [hu, hv]; nlinarith
    · rw [hu, hv]; nlinarith
    · rw [hu]; simp [f]
  have h1 : f 1 ∈ sliceJump := by
    refine (closure_minimal hsub hc) (image_closure_subset_closure_image hf ⟨1, ?_, rfl⟩)
    rw [closure_Ico (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  have hk := factor_pos (hpos 1)
  rw [Complex.ofReal_one, one_mul] at hk
  have hu : ‖u (f 1)‖ = factor 1 Complex.I := by simp [f, hk.le]
  have hv : ‖v (f 1)‖ = factor 1 Complex.I := by simp [f, hk.le]
  rcases h1 with ⟨-, -, h⟩ | ⟨h, -⟩
  · rw [hu, hv] at h
    have := congrArg Complex.re h
    simp [f] at this
    exact hk.ne' (by simpa using this)
  · rw [hu, hv] at h
    exact lt_irrefl _ h

/-! ### Curves on the boundary tori -/

/-- The section with `u` positive meets the regular torus in the curve `t ↦ (t, 1)`. -/
theorem slicePos_boundary_regular :
    range (fun t : Circle => regularMap 0 (1 / 2) (circlePoint t, 1)) =
      slicePos ∩ range fun x : Circle × Circle => regularMap 0 (1 / 2) (circlePoint x.1, x.2) := by
  have hu : ∀ a b : Circle, ‖u (regularMap 0 (1 / 2) (circlePoint a, b))‖ =
      factor (b : ℂ) ((0 + ((1 / 2 : ℝ) : ℂ) * conj (a : ℂ)) * (b : ℂ) ^ 2) := fun a b => by
    rw [norm_u_regularMap, coe_circlePoint]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ⟨(t, 1), rfl⟩⟩
    have hk := factor_pos (regular_pos 0 (1 / 2) (circlePoint t, 1))
    simp only [coe_circlePoint] at hk
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hu, norm_v_regularMap_boundary]; linarith
    · rw [hu, norm_v_regularMap_boundary]; linarith
    · rw [hu]; simp [regularMap]
  · rintro ⟨⟨-, hx⟩, ⟨a, b⟩, rfl⟩
    refine ⟨a, ?_⟩
    have hk := factor_pos (regular_pos 0 (1 / 2) (circlePoint a, b))
    rw [hu] at hx
    simp only [regularMap, u_point, coe_circlePoint] at hx hk
    have hb : b = 1 := Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hk.ne')
      (hx.trans (mul_one _).symm))
    rw [hb]

/-- The section with `u` positive meets the singular torus in the curve `t ↦ (1, t)`. -/
theorem slicePos_boundary_singular :
    range (fun t : Circle => singularMap (circlePoint 1, t)) =
      slicePos ∩ range fun x : Circle × Circle => singularMap (circlePoint x.1, x.2) := by
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ⟨(1, t), rfl⟩⟩
    have hk := factor_pos (singular_pos (circlePoint 1, t))
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [norm_u_singularMap, norm_v_singularMap]; simp at hk ⊢; linarith
    · rw [norm_u_singularMap, norm_v_singularMap]; simp at hk ⊢; linarith
    · rw [norm_u_singularMap]; simp [singularMap]
  · rintro ⟨⟨-, hx⟩, ⟨a, b⟩, rfl⟩
    refine ⟨b, ?_⟩
    have hk := factor_pos (singular_pos (circlePoint a, b))
    rw [norm_u_singularMap] at hx
    simp only [singularMap, u_point, coe_circlePoint, Circle.norm_coe] at hx hk
    push_cast at hx
    have ha : a⁻¹ = 1 := Circle.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hk.ne')
      (by rw [Circle.coe_inv_eq_conj, Circle.coe_one]; linear_combination 2 * hx))
    rw [inv_eq_one.1 ha]

end Manifold3.SphereOneTwo

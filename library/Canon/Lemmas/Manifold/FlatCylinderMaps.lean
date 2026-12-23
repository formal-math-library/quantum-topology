import Canon.Lemmas.Manifold.CylinderMaps.Affine
import Canon.Lemmas.Manifold.CylinderMaps.Collar
import Canon.Lemmas.Manifold.FlatCylinder

/-!
# Collars and affine maps of the flat cylinder

The collar maps of the two ends of the flat cylinder `FlatTorus d × [0, 1]` of length `τ` pull
its metric back to the product metric `g + dt²`, and the affine maps
`(y, t) ↦ (y, a + c t)` between flat cylinders of lengths `τ` and `τ'` are isometric when
`c τ' = ± τ`. The file also records where the affine maps send the two ends and how the images
of the lower and upper parts of a cylinder fit together.
-/

open Set Topology Manifold Fact.Manifold IntervalOverPoint
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.Cylinder

variable {M : Type*} {a c ρ τ : ℝ}

/-- The collar map of the end `0` starts at that end. -/
theorem collar_zero_bot (c : ℝ) (y : M) : collar 0 c (y, 0) = (y, ⊥) := by
  have h : (0 : ℝ) + c * (0 : EuclideanHalfSpace 1).1 0 = 0 := by
    change (0 : ℝ) + c * 0 = 0
    ring
  exact Prod.ext rfl ((congrArg (projIcc 0 1 zero_le_one) h).trans (projIcc_left zero_le_one))

/-- The collar map of the end `1` starts at that end. -/
theorem collar_one_top (c : ℝ) (y : M) : collar 1 c (y, 0) = (y, ⊤) := by
  have h : (1 : ℝ) + c * (0 : EuclideanHalfSpace 1).1 0 = 1 := by
    change (1 : ℝ) + c * 0 = 1
    ring
  exact Prod.ext rfl ((congrArg (projIcc 0 1 zero_le_one) h).trans (projIcc_right zero_le_one))

/-- An affine map of the cylinder sends the end `0` to the height `a`. -/
theorem affine_bot (ha : a ∈ Icc (0 : ℝ) 1) (y : M) : affine a c (y, ⊥) = (y, ⟨a, ha⟩) := by
  have h : a + c * ((⊥ : Icc (0 : ℝ) 1) : ℝ) = a := by
    change a + c * 0 = a
    ring
  exact Prod.ext rfl ((congrArg (projIcc 0 1 zero_le_one) h).trans (projIcc_of_mem zero_le_one ha))

/-- An affine map of the cylinder sends the end `1` to the height `a + c`. -/
theorem affine_top (hac : a + c ∈ Icc (0 : ℝ) 1) (y : M) :
    affine a c (y, ⊤) = (y, ⟨a + c, hac⟩) := by
  have h : a + c * ((⊤ : Icc (0 : ℝ) 1) : ℝ) = a + c := by
    change a + c * 1 = a + c
    ring
  exact Prod.ext rfl
    ((congrArg (projIcc 0 1 zero_le_one) h).trans (projIcc_of_mem zero_le_one hac))

/-- The map `t ↦ ρ t` keeps `[0, 1]` inside itself when `0 ≤ ρ ≤ 1`. -/
theorem lower_mem (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 + ρ * t ∈ Icc (0 : ℝ) 1 :=
  ⟨by have := mul_nonneg h0 ht.1; linarith, by
    have := mul_le_mul h1 ht.2 ht.1 zero_le_one; linarith⟩

/-- The map `t ↦ ρ + (1 - ρ) t` keeps `[0, 1]` inside itself when `0 ≤ ρ ≤ 1`. -/
theorem upper_mem (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ρ + (1 - ρ) * t ∈ Icc (0 : ℝ) 1 :=
  ⟨by have := mul_nonneg (sub_nonneg.2 h1) ht.1; linarith, by
    have := mul_le_mul (le_refl (1 - ρ)) ht.2 ht.1 (sub_nonneg.2 h1); linarith⟩

/-- The lower part `t ≤ ρ` and the upper part `ρ ≤ t` of the cylinder, the images of the maps
`(y, t) ↦ (y, ρ t)` and `(y, t) ↦ (y, ρ + (1 - ρ) t)`, cover it. -/
theorem range_lower_union_range_upper (h0 : 0 < ρ) (h1 : ρ < 1) :
    range (affine (M := M) 0 ρ) ∪ range (affine (M := M) ρ (1 - ρ)) = univ := by
  rw [range_affine h0 (lower_mem h0.le h1.le), range_affine (sub_pos.2 h1) (upper_mem h0.le h1.le)]
  refine eq_univ_of_forall fun p => ?_
  rcases le_total (p.2 : ℝ) ρ with h | h
  · exact Or.inl ⟨p.2.2.1, by linarith⟩
  · exact Or.inr ⟨h, by have := p.2.2.2; linarith⟩

/-- The lower and the upper part of the cylinder meet in the level `ρ`, the image of the end `1`
under the map `(y, t) ↦ (y, ρ t)`. -/
theorem range_lower_inter_range_upper (h0 : 0 < ρ) (h1 : ρ < 1) :
    range (affine (M := M) 0 ρ) ∩ range (affine (M := M) ρ (1 - ρ)) =
      range (affine (M := M) 0 ρ ∘ fun y => (y, ⊤)) := by
  rw [range_affine h0 (lower_mem h0.le h1.le), range_affine (sub_pos.2 h1) (upper_mem h0.le h1.le)]
  have hmem : (0 : ℝ) + ρ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  ext p
  constructor
  · rintro ⟨⟨-, h⟩, ⟨h', -⟩⟩
    refine ⟨p.1, ?_⟩
    rw [Function.comp_apply, affine_top hmem]
    exact Prod.ext rfl (Subtype.ext (by change (0 : ℝ) + ρ = p.2; linarith))
  · rintro ⟨y, rfl⟩
    rw [Function.comp_apply, affine_top hmem]
    exact ⟨⟨by change (0 : ℝ) ≤ 0 + ρ; linarith, by change (0 : ℝ) + ρ ≤ 0 + ρ; exact le_rfl⟩,
      ⟨by change ρ ≤ 0 + ρ; linarith, by change (0 : ℝ) + ρ ≤ ρ + (1 - ρ); linarith⟩⟩

variable [TopologicalSpace M]

/-- Near a point of the collar of width less than `τ`, the collar map of the end `0` of the
cylinder of length `τ` takes its values without clamping. -/
theorem eventually_collar_zero_mem (hτ : 0 < τ) {p : M × EuclideanHalfSpace 1}
    (hp : p.2.1 0 < τ) : ∀ᶠ q in 𝓝 p, 0 + 1 / τ * q.2.1 0 ∈ Icc (0 : ℝ) 1 := by
  have hcont : Continuous fun q : M × EuclideanHalfSpace 1 => q.2.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hp] with q hq
  have h0 : 0 ≤ q.2.1 0 := q.2.2
  have hq' : q.2.1 0 < τ := hq
  refine ⟨by positivity, ?_⟩
  rw [zero_add, one_div, inv_mul_le_iff₀ hτ, mul_one]
  exact hq'.le

/-- Near a point of the collar of width less than `τ`, the collar map of the end `1` of the
cylinder of length `τ` takes its values without clamping. -/
theorem eventually_collar_one_mem (hτ : 0 < τ) {p : M × EuclideanHalfSpace 1}
    (hp : p.2.1 0 < τ) : ∀ᶠ q in 𝓝 p, 1 + -(1 / τ) * q.2.1 0 ∈ Icc (0 : ℝ) 1 := by
  have hcont : Continuous fun q : M × EuclideanHalfSpace 1 => q.2.1 0 :=
    (PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_snd)
  filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds hp] with q hq
  have h0 : 0 ≤ q.2.1 0 := q.2.2
  have hq' : q.2.1 0 < τ := hq
  have h1 : 1 / τ * q.2.1 0 ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hτ, mul_one]
    exact hq'.le
  have h2 : 0 ≤ 1 / τ * q.2.1 0 := by positivity
  constructor <;> linarith

end Manifold.Cylinder

namespace Manifold.FlatTorus

variable (d : ℕ) {a c τ τ' : ℝ}

/-- A collar map `(y, t) ↦ (y, a + c t)` with `c τ = ± 1` pulls the flat metric of the cylinder
of length `τ` back to the product metric `g + dt²`. -/
theorem cylinderMetric_collar (hτ : 0 < τ) (hc : c ^ 2 * τ ^ 2 = 1)
    {p : FlatTorus d × EuclideanHalfSpace 1}
    (hp : ∀ᶠ q in 𝓝 p, a + c * q.2.1 0 ∈ Icc (0 : ℝ) 1) (v w : TangentSpace ((𝓡 d).prod (𝓡∂ 1)) p) :
    (cylinderMetric d τ hτ).inner (Cylinder.collar a c p)
      (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (Cylinder.collar a c) p v)
      (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (Cylinder.collar a c) p w) =
      (metric d).inner p.1 v.1 w.1 + inner ℝ v.2 w.2 := by
  rw [Cylinder.mfderiv_collar hp v, Cylinder.mfderiv_collar hp w]
  have hS := chartSign_mul_self (Cylinder.collar a c p).2
  refine (cylinderForm_apply d τ _ _).trans ?_
  rw [metric_inner]
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  linear_combination (inner ℝ v.2 w.2 * τ ^ 2 * c ^ 2) * hS + inner ℝ v.2 w.2 * hc

/-- An affine map `(y, t) ↦ (y, a + c t)` of the cylinder with `c τ' = ± τ` pulls the flat
metric of the cylinder of length `τ'` back to that of the cylinder of length `τ`. -/
theorem cylinderMetric_affine (hτ : 0 < τ) (hτ' : 0 < τ') (hc : c ^ 2 * τ' ^ 2 = τ ^ 2)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) (p : FlatTorus d × Icc (0 : ℝ) 1)
    (v w : TangentSpace ((𝓡 d).prod (𝓡∂ 1)) p) :
    (cylinderMetric d τ' hτ').inner (Cylinder.affine a c p)
      (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (Cylinder.affine a c) p v)
      (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) (Cylinder.affine a c) p w) =
      (cylinderMetric d τ hτ).inner p v w := by
  rw [Cylinder.mfderiv_affine h p v, Cylinder.mfderiv_affine h p w]
  have hS := chartSign_mul_self (Cylinder.affine a c p).2
  have hS' := chartSign_mul_self p.2
  refine (cylinderForm_apply d τ' _ _).trans ((cylinderForm_apply d τ v w).symm ▸ ?_)
  simp only [inner_smul_left, inner_smul_right, conj_trivial]
  linear_combination (inner ℝ v.2 w.2 * τ' ^ 2 * c ^ 2 * (chartSign p.2 * chartSign p.2)) * hS +
    (inner ℝ v.2 w.2 * τ' ^ 2 * c ^ 2) * hS' + inner ℝ v.2 w.2 * hc

/-- The flat cylinder of length `τ` has product collars at its two ends: the maps
`(y, t) ↦ (y, t / τ)` and `(y, t) ↦ (y, 1 - t / τ)` of `FlatTorus d × [0, ∞)` start at the ends
`0` and `1`, form together an open embedding of the two collars of width `τ / 2`, and are there
smooth and pull the metric `g + τ² dt²` back to the product metric `g + dt²`. -/
theorem exists_collar_cylinderMetric (hτ : 0 < τ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ c₀ c₁ : FlatTorus d × EuclideanHalfSpace 1 → FlatTorus d × Icc (0 : ℝ) 1,
        (∀ y, c₀ (y, 0) = (y, ⊥)) ∧ (∀ y, c₁ (y, 0) = (y, ⊤)) ∧
        IsOpenEmbedding (Sum.elim
          (Set.domRestrict {p : FlatTorus d × EuclideanHalfSpace 1 | p.2.1 0 < ε} c₀)
          (Set.domRestrict {p : FlatTorus d × EuclideanHalfSpace 1 | p.2.1 0 < ε} c₁)) ∧
        (∀ p : FlatTorus d × EuclideanHalfSpace 1, p.2.1 0 < ε →
          ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ c₀ p ∧
            ∀ v w : TangentSpace ((𝓡 d).prod (𝓡∂ 1)) p,
              (cylinderMetric d τ hτ).inner (c₀ p)
                (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) c₀ p v)
                (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) c₀ p w) =
                  (metric d).inner p.1 v.1 w.1 + inner ℝ v.2 w.2) ∧
        ∀ p : FlatTorus d × EuclideanHalfSpace 1, p.2.1 0 < ε →
          ContMDiffAt ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ c₁ p ∧
            ∀ v w : TangentSpace ((𝓡 d).prod (𝓡∂ 1)) p,
              (cylinderMetric d τ hτ).inner (c₁ p)
                (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) c₁ p v)
                (mfderiv ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) c₁ p w) =
                  (metric d).inner p.1 v.1 w.1 + inner ℝ v.2 w.2 := by
  have hc₀ : (1 / τ) ^ 2 * τ ^ 2 = 1 := by
    field_simp
  have hc₁ : (-(1 / τ)) ^ 2 * τ ^ 2 = 1 := by
    field_simp
  refine ⟨τ / 2, half_pos hτ, Cylinder.collar 0 (1 / τ), Cylinder.collar 1 (-(1 / τ)),
    Cylinder.collar_zero_bot _, Cylinder.collar_one_top _,
    Cylinder.isOpenEmbedding_sumElim_collar (half_pos hτ) (by linarith), fun p hp => ?_,
    fun p hp => ?_⟩
  · have hp' := Cylinder.eventually_collar_zero_mem hτ (hp.trans (half_lt_self hτ))
    exact ⟨Cylinder.contMDiffAt_collar hp', cylinderMetric_collar d hτ hc₀ hp'⟩
  · have hp' := Cylinder.eventually_collar_one_mem hτ (hp.trans (half_lt_self hτ))
    exact ⟨Cylinder.contMDiffAt_collar hp', cylinderMetric_collar d hτ hc₁ hp'⟩

end Manifold.FlatTorus

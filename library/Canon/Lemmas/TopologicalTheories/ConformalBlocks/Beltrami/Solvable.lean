/-
The Beltrami equation of one-forms has smooth solutions.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Beltrami.Change

/-!
# Smooth solutions of the Beltrami equation

Let `μ` be the Beltrami coefficient of a change of complex structure `φ : X → Y`.  Every smooth
form `σ` of type `(0, 1)` on `X` is `(∂̄u + k̄) - μ (∂u + k)` for a smooth function `u` and a
holomorphic form `k` of `X`: carried to `Y` the expressions with `k = 0` are the image of `∂̄`, the
holomorphic forms of `X` inject into the quotient by it, and so do those of `Y` for `φ⁻¹`, so the
dimensions agree.

## Main results

* `FarTopology.Beltrami.eq_zero_of_formEnergy_eq_zero`: the energy is definite.
* `FarTopology.Beltrami.finrank_le_of_isPositiveChange`: the numbers of holomorphic forms.
* `FarTopology.Beltrami.exists_eq_parts_sub`: the solutions.
-/

namespace FarTopology.Beltrami

open Complex StableMappingClass.Moduli RiemannSurface Set Filter MeasureTheory UniformSpace
open scoped ComplexConjugate ContDiff Topology Manifold

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]

/-- A smooth form of type `(0, 1)` of energy zero vanishes. -/
theorem eq_zero_of_formEnergy_eq_zero {τ : atlas ℂ X → ℂ → ℂ} (hτ : τ ∈ zeroOneForms X)
    (h : formEnergy τ = 0) : τ = 0 := by
  funext e z
  by_cases hz : z ∈ e.1.target
  · obtain ⟨r, hr, hS⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (e.1.open_target.mem_nhds hz)
    set S := Metric.closedBall z r
    have hSc : IsCompact S := isCompact_closedBall z r
    have hc := (hτ e e).1.continuousOn
    have hle := setIntegral_norm_le_sqrt_formEnergy (isDensity_normSq_of_mem hτ) e hc hSc hS
    rw [h, Real.sqrt_zero, mul_zero] at hle
    have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun w => norm_nonneg _)
      ((hc.mono hS).norm.integrableOn_compact hSc)).1
      (le_antisymm hle (integral_nonneg fun w => norm_nonneg _))
    exact norm_eq_zero.1 (Measure.eqOn_open_of_ae_eq (g := fun _ => (0 : ℝ))
      (ae_restrict_of_ae_restrict_of_subset Metric.ball_subset_closedBall h0) Metric.isOpen_ball
      ((hc.mono hS).norm.mono Metric.ball_subset_closedBall) continuousOn_const
      (Metric.mem_ball_self hr))
  · exact (hτ e e).2.1 hz

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : X ≃ₜ Y}

omit [CompactSpace X] in
/-- The form `(∂̄u + k̄) - μ (∂u + k)` is a smooth form of type `(0, 1)`. -/
theorem parts_sub_mem {μ : atlas ℂ X → ℂ → ℂ} (hμ : IsCoefficient μ)
    (w : smoothFunctions X × holomorphicOneForms X) :
    (fun e z => dbar w.1.1 e z + conj (w.2.1 e z) - μ e z * (del w.1.1 e z + w.2.1 e z)) ∈
      zeroOneForms X := by
  have h := sub_mem (parts w).coeff_mem (hμ.mul_conj_mem (otherPart LinearMap.id w).coeff_mem)
  convert h using 1
  funext e z
  simp

variable [RiemannSurface Y] [CompactSpace Y]

variable (Y) in
/-- The image of `∂̄`. -/
def dbarRange : Submodule ℝ (atlas ℂ Y → ℂ → ℂ) where
  carrier := {τ | ∃ v, IsSmoothFunction v ∧ dbar v = τ}
  zero_mem' := ⟨fun _ => 0, isSmoothFunction_const 0, dbar_const 0⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, hu.add hv, (dbar_add hu hv).1⟩
  smul_mem' := by
    rintro r _ ⟨u, hu, rfl⟩
    refine ⟨fun x => (r : ℂ) * u x, (isSmoothFunction_const _).mul hu, ?_⟩
    rw [(dbar_const_mul _ hu).1, Complex.coe_smul]

variable (Y) in
/-- The forms of type `(0, 1)` modulo the image of `∂̄`. -/
abbrev DbarQuotient : Type _ :=
  (zeroOneForms Y).restrictScalars ℝ ⧸
    (dbarRange Y).comap ((zeroOneForms Y).restrictScalars ℝ).subtype

/-- The class on `Y` of a form which a holomorphic form of `X` gives. -/
def holomorphicClass (hφ : IsPositiveChange φ) :
    holomorphicOneForms X →ₗ[ℝ] DbarQuotient Y where
  toFun k := Submodule.Quotient.mk ⟨transfer φ fun e z => conj (k.1 e z) -
      coefficientOf φ e z * k.1 e z, transfer_mem hφ (by
        have h := sub_mem (conjForm_mem k.2)
          ((isCoefficient_coefficientOf hφ).mul_conj_mem (conjForm_mem k.2))
        simpa only [Pi.sub_def, conj_conj] using h)⟩
  map_add' k l := by
    rw [← Submodule.Quotient.mk_add]
    refine congrArg _ (Subtype.ext ?_)
    simp only [Submodule.coe_add, ← map_add]
    refine congrArg _ (funext fun e => funext fun z => ?_)
    simp only [Pi.add_apply, map_add]
    ring
  map_smul' r k := by
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]
    refine congrArg _ (Subtype.ext ?_)
    simp only [Submodule.coe_smul_of_tower, ← LinearMap.map_smul_of_tower]
    refine congrArg _ (funext fun e => funext fun z => ?_)
    simp only [Pi.smul_apply, Complex.real_smul, map_mul, conj_ofReal]
    ring

omit [CompactSpace Y] in
/-- The holomorphic forms of `X` inject. -/
theorem injective_holomorphicClass (hφ : IsPositiveChange φ) :
    Function.Injective (holomorphicClass hφ) := by
  refine (injective_iff_map_eq_zero _).2 fun k hk => ?_
  obtain ⟨v, hv, hvk⟩ := (Submodule.Quotient.mk_eq_zero _).1 hk
  have hμ := isCoefficient_coefficientOf hφ
  have hu : IsSmoothFunction fun x => -v (φ x) := by
    have := (isSmoothFunction_const (-1)).mul (hφ.isSmoothFunction_comp hv)
    simpa [Pi.mul_def] using this
  have hd := dbar_const_mul (-1) (hφ.isSmoothFunction_comp hv)
  set w : smoothFunctions X × holomorphicOneForms X := (⟨fun x => -v (φ x), hu⟩, k)
  have hm := parts_sub_mem hμ ((⟨v ∘ φ, hφ.isSmoothFunction_comp hv⟩, 0) :
    smoothFunctions X × holomorphicOneForms X)
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, add_zero] at hm
  have hzero : (fun e z => dbar w.1.1 e z + conj (w.2.1 e z) -
      coefficientOf φ e z * (del w.1.1 e z + w.2.1 e z)) = 0 := by
    refine eq_zero_of_transfer_eq_zero hφ (parts_sub_mem hμ w) ?_
    have h1 : (fun e z => dbar w.1.1 e z + conj (w.2.1 e z) -
        coefficientOf φ e z * (del w.1.1 e z + w.2.1 e z)) =
        (fun e z => conj (k.1 e z) - coefficientOf φ e z * k.1 e z) -
          fun e z => dbar (v ∘ φ) e z - coefficientOf φ e z * del (v ∘ φ) e z := by
      funext e z
      simp only [w, show (fun x => -v (φ x)) = fun x => (-1) * (v ∘ φ) x by simp, hd.1, hd.2,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, map_sub, transfer_dbar_sub hφ hv hm, sub_eq_zero]
    exact hvk.symm
  obtain ⟨c, hc1, hc, hb⟩ := exists_norm_coefficientOf_le hφ
  have hs := parts_eq_solution (N := LinearMap.id) (fun _ => rfl) hμ hc hc1 hb w 0 hzero.symm
  rw [Completion.coe_zero, map_zero] at hs
  have hn : ‖parts w‖ = 0 := by rw [← Completion.norm_coe, hs, norm_zero]
  have hp : (parts w).coeff = 0 := by
    refine eq_zero_of_formEnergy_eq_zero (parts w).coeff_mem ?_
    rw [EnergyForm.norm_eq] at hn
    refine le_antisymm (Real.sqrt_eq_zero'.1 hn) ?_
    have := integralForm_re_mono (d := fun _ _ => (0 : ℝ))
      (d' := fun e z => normSq ((parts w).coeff e z)) (fun e e' =>
        ⟨locallyIntegrableOn_const _, fun z _ => by simp⟩)
      (isDensity_normSq_of_mem (parts w).coeff_mem) fun e z _ => normSq_nonneg _
    simpa [formEnergy, integralForm, Cutoffs.integral] using this
  have hkd : (fun e z => conj (k.1 e z)) = dbar (v ∘ φ) := by
    funext e z
    have h := congrFun (congrFun hp e) z
    simp only [coeff_parts, w, show (fun x => -v (φ x)) = fun x => (-1) * (v ∘ φ) x by simp, hd.1,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
    linear_combination h
  exact Subtype.ext (eq_zero_of_formPairing_conj_eq_zero k.2
    (by rw [hkd]; exact formPairing_dbar_eq_zero (hφ.isSmoothFunction_comp hv) k.2))

/-- The holomorphic forms of `X` are no more than those of `Y`. -/
theorem finrank_le_of_isPositiveChange (hφ : IsPositiveChange φ) :
    Module.Finite ℝ (DbarQuotient Y) ∧
      Module.finrank ℝ (DbarQuotient Y) ≤ Module.finrank ℝ (holomorphicOneForms Y) ∧
      Module.finrank ℝ (holomorphicOneForms X) ≤ Module.finrank ℝ (holomorphicOneForms Y) := by
  let π : holomorphicOneForms Y →ₗ[ℝ] DbarQuotient Y :=
    { toFun := fun k => Submodule.Quotient.mk ⟨fun e z => conj (k.1 e z), conjForm_mem k.2⟩
      map_add' := fun k l => congrArg Submodule.Quotient.mk
        (Subtype.ext (funext fun e => funext fun z => map_add _ _ _))
      map_smul' := fun r k => congrArg Submodule.Quotient.mk
        (Subtype.ext (funext fun e => funext fun z => by simp [Complex.real_smul])) }
  have hπ : Function.Surjective π := by
    rintro ⟨τ, hτ⟩
    obtain ⟨w, hw⟩ := parts_surjective (EnergyForm.of (hτ : τ ∈ zeroOneForms Y))
    refine ⟨w.2, (Submodule.Quotient.eq _).2 ⟨fun x => (-1) * w.1.1 x,
      (isSmoothFunction_const _).mul w.1.2, ?_⟩⟩
    funext e z
    have h := congrFun (congrFun (congrArg EnergyForm.coeff hw) e) z
    simp only [coeff_parts] at h
    change _ = τ e z at h
    simp only [(dbar_const_mul (-1) w.1.2).1, Submodule.subtype_apply, AddSubgroupClass.coe_sub,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -h
  have := Module.Finite.trans (R := ℝ) ℂ (holomorphicOneForms Y)
  have : Module.Finite ℝ (DbarQuotient Y) := Module.Finite.of_surjective π hπ
  have h1 := LinearMap.finrank_le_finrank_of_surjective (f := π) hπ
  exact ⟨‹_›, h1,
    (LinearMap.finrank_le_finrank_of_injective (injective_holomorphicClass hφ)).trans h1⟩

/-- **The Beltrami equation has smooth solutions.**  Every smooth form of type `(0, 1)` is
`(∂̄u + k̄) - μ (∂u + k)` for the coefficient `μ` of a change of complex structure. -/
theorem exists_eq_parts_sub (hφ : IsPositiveChange φ) {σ : atlas ℂ X → ℂ → ℂ}
    (hσ : σ ∈ zeroOneForms X) :
    ∃ w : smoothFunctions X × holomorphicOneForms X, σ = fun e z => dbar w.1.1 e z +
      conj (w.2.1 e z) - coefficientOf φ e z * (del w.1.1 e z + w.2.1 e z) := by
  obtain ⟨hfin, h1, -⟩ := finrank_le_of_isPositiveChange hφ
  have := hfin
  have := Module.Finite.trans (R := ℝ) ℂ (holomorphicOneForms X)
  have h2 := (finrank_le_of_isPositiveChange hφ.symm).2.2
  have hsurj : Function.Surjective (holomorphicClass hφ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (le_antisymm
      (LinearMap.finrank_le_finrank_of_injective (injective_holomorphicClass hφ))
      (h1.trans h2))).1 (injective_holomorphicClass hφ)
  obtain ⟨k, hk⟩ := hsurj (Submodule.Quotient.mk ⟨transfer φ σ, transfer_mem hφ hσ⟩)
  obtain ⟨v, hv, hvk⟩ := (Submodule.Quotient.eq _).1 hk.symm
  have hμ := isCoefficient_coefficientOf hφ
  set w : smoothFunctions X × holomorphicOneForms X :=
    (⟨v ∘ φ, hφ.isSmoothFunction_comp hv⟩, k)
  have hm := parts_sub_mem hμ ((⟨v ∘ φ, hφ.isSmoothFunction_comp hv⟩, 0) :
    smoothFunctions X × holomorphicOneForms X)
  simp only [ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, add_zero] at hm
  refine ⟨w, sub_eq_zero.1 (eq_zero_of_transfer_eq_zero hφ
    (sub_mem hσ (parts_sub_mem hμ w)) ?_)⟩
  have h : (fun e z => dbar w.1.1 e z + conj (w.2.1 e z) -
      coefficientOf φ e z * (del w.1.1 e z + w.2.1 e z)) =
      (fun e z => conj (k.1 e z) - coefficientOf φ e z * k.1 e z) +
        fun e z => dbar (v ∘ φ) e z - coefficientOf φ e z * del (v ∘ φ) e z := by
    funext e z
    simp only [w, Pi.add_apply]
    ring
  rw [h, map_sub, map_add, transfer_dbar_sub hφ hv hm, hvk]
  simp

end

end FarTopology.Beltrami

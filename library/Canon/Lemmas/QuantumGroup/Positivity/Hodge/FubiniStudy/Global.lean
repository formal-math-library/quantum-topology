/-
The Fubini–Study forms of compatible lines over a chart atlas.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Calculus
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.FubiniStudy.Basic

/-!
# The forms of lines over a chart atlas

A family of holomorphic vectors without zero, one in each chart, spans compatible lines if at the
same point of two charts the vectors are proportional.  Its forms `dd^c log ‖v‖²` are then one
closed global form of degree two, invariant under `i`; a sum of such forms with positive weights
is a Kähler form as soon as no nonzero vector is null for all of them.

* `HodgeRiemann.ChartAtlas.LineFamily`: the families.
* `HodgeRiemann.ChartAtlas.LineFamily.curvature`: the global form.
* `HodgeRiemann.ChartAtlas.isKahler_sum_curvature`: the criterion for a Kähler form.
-/

open Module Filter
open scoped ContDiff Topology

noncomputable section

namespace HodgeRiemann.ChartAtlas

variable {ι : Type} [Fintype ι] {d : ℕ}

/-- Compatible lines in `ℂ^m` given by holomorphic vectors in the charts. -/
structure LineFamily (X : ChartAtlas ι d) (m : Type) [Fintype m] where
  /-- The vector of the line in a chart. -/
  vec : ι → (Fin d → ℂ) → m → ℂ
  contDiff_vec : ∀ σ, ContDiff ℂ ∞ (vec σ)
  ne_zero : ∀ σ z, vec σ z ≠ 0
  compatible : ∀ σ τ, ∀ z ∈ X.dom σ τ, ∃ c : ℂ, vec τ (X.trans σ τ z) = c • vec σ z

namespace LineFamily

variable {X : ChartAtlas ι d} {m : Type} [Fintype m] (L : X.LineFamily m)

/-- The form of a family of lines. -/
def curvature : ι → (Fin d → ℂ) → Form d := fun σ => fsForm (L.vec σ)

theorem contDiffAt_two (σ : ι) (z : Fin d → ℂ) : ContDiffAt ℂ 2 (L.vec σ) z :=
  ((L.contDiff_vec σ).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt

/-- Near a point the vectors of two charts differ by a holomorphic factor without zero. -/
theorem exists_factor {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ) :
    ∃ g : (Fin d → ℂ) → ℂ, ContDiffAt ℂ 2 g z ∧ g z ≠ 0 ∧
      (L.vec τ ∘ X.trans σ τ) =ᶠ[𝓝 z] fun y => g y • L.vec σ y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (L.ne_zero σ z)
  have htr : ContDiffAt ℂ 2 (X.trans σ τ) z :=
    ((X.holomorphic σ τ).contDiffAt ((X.isOpen_dom σ τ).mem_nhds hz)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hσ := contDiffAt_pi.1 (L.contDiffAt_two σ z) i
  have hτ := contDiffAt_pi.1 ((L.contDiffAt_two τ _).comp z htr) i
  refine ⟨fun y => L.vec τ (X.trans σ τ y) i * (L.vec σ y i)⁻¹, hτ.mul (hσ.inv hi), ?_, ?_⟩
  · obtain ⟨c, hc⟩ := L.compatible σ τ z hz
    refine mul_ne_zero ?_ (inv_ne_zero hi)
    rw [hc, Pi.smul_apply, smul_eq_mul]
    refine mul_ne_zero (fun h => L.ne_zero τ (X.trans σ τ z) ?_) hi
    rw [hc, h, zero_smul]
  · filter_upwards [(X.isOpen_dom σ τ).mem_nhds hz, hσ.continuousAt.eventually_ne hi] with y hy hy'
    obtain ⟨c, hc⟩ := L.compatible σ τ y hy
    rw [Function.comp_apply, hc, Pi.smul_apply, smul_eq_mul, mul_assoc, mul_inv_cancel₀ hy',
      mul_one]

theorem isGlobal_curvature : X.IsGlobal L.curvature := by
  refine ⟨fun σ => contDiff_fsForm (L.contDiff_vec σ) (L.ne_zero σ), fun σ τ z hz => ?_⟩
  obtain ⟨g, hg, hg0, he⟩ := L.exists_factor hz
  have htr : ContDiffAt ℂ 2 (X.trans σ τ) z :=
    ((X.holomorphic σ τ).contDiffAt ((X.isOpen_dom σ τ).mem_nhds hz)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  rw [curvature, curvature, ← fsForm_comp (L.contDiffAt_two τ _) (L.ne_zero τ _) htr,
    fsForm_congr he, fsForm_smul (L.contDiffAt_two σ z) (L.ne_zero σ z) hg hg0]

theorem curvature_mem_globalForms : L.curvature ∈ X.globalForms :=
  L.isGlobal_curvature

theorem curvature_mem_gr : L.curvature ∈ gr 2 := fun σ z =>
  fsForm_mem_gr ((L.contDiffAt_two σ z).restrict_scalars ℝ) (L.ne_zero σ z)

theorem J_curvature (σ : ι) (z : Fin d → ℂ) :
    Form.J d (L.curvature σ z) = L.curvature σ z :=
  J_fsForm ((L.contDiffAt_two σ z).restrict_scalars ℝ) (L.ne_zero σ z)

theorem extD_curvature : extD L.curvature = 0 := by
  funext σ z
  have h : ContDiff ℝ ∞ fun y => Real.log (sumNormSq (L.vec σ y)) :=
    contDiff_iff_contDiffAt.2 fun y =>
      contDiffAt_potential (((L.contDiff_vec σ).restrict_scalars ℝ).contDiffAt) (L.ne_zero σ y)
  have hd : ContDiffAt ℝ 2 (dcForm fun y => Real.log (sumNormSq (L.vec σ y))) z :=
    contDiffAt_dcForm (h.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  exact Form.extD_extD hd

end LineFamily

variable {X : ChartAtlas ι d} {κ : Type} [Fintype κ] {m : κ → Type} [∀ k, Fintype (m k)]

/-- A positive combination of the forms of families of lines is a Kähler form if at every point
no nonzero vector moves none of the lines. -/
theorem isKahler_sum_curvature (L : ∀ k, X.LineFamily (m k)) {c : κ → ℝ} (hc : ∀ k, 0 < c k)
    (h : ∀ σ z (a : Fin d → ℂ), a ≠ 0 →
      ∃ k, ∀ b : ℂ, fderiv ℝ ((L k).vec σ) z a ≠ b • (L k).vec σ z) :
    X.IsKahler (∑ k, c k • (L k).curvature) where
  isGlobal := X.globalForms.sum_mem fun k _ =>
    X.globalForms.smul_mem (L k).curvature_mem_globalForms (c k)
  mem_gr := Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (L k).curvature_mem_gr
  closed := by
    classical
    have hg : ∀ s : Finset κ, X.IsGlobal (∑ k ∈ s, c k • (L k).curvature) ∧
        extD (∑ k ∈ s, c k • (L k).curvature) = 0 := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        refine ⟨X.globalForms.zero_mem, funext fun σ => funext fun z => ?_⟩
        change Form.extD (fun _ => (0 : Form d)) z = 0
        exact Form.extD_const 0
      | insert k s hk ih =>
        have hk' : X.IsGlobal (c k • (L k).curvature) :=
          X.globalForms.smul_mem (L k).curvature_mem_globalForms (c k)
        rw [Finset.sum_insert hk]
        refine ⟨X.globalForms.add_mem hk' ih.1, ?_⟩
        rw [X.extD_add hk' ih.1, ih.2, X.extD_smul _ (L k).isGlobal_curvature, (L k).extD_curvature,
          smul_zero, add_zero]
    exact (hg Finset.univ).2
  invariant σ z := by
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, LineFamily.J_curvature]
  positive σ z a ha := by
    obtain ⟨k, hk⟩ := h σ z a ha
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_pos' (fun j _ => mul_nonneg (hc j).le ?_) ⟨k, Finset.mem_univ k, ?_⟩
    · exact top_pullback_fsForm_nonneg ((L j).contDiffAt_two σ z) ((L j).ne_zero σ z) a
    · exact mul_pos (hc k)
        (top_pullback_fsForm_pos ((L k).contDiffAt_two σ z) ((L k).ne_zero σ z) hk)

end HodgeRiemann.ChartAtlas

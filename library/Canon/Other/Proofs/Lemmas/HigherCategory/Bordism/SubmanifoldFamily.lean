import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.TQFT.Extended.Submanifold
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Constant families of submanifolds

A submanifold of a finite-dimensional space is straightened, near each of its points, by a local
diffeomorphism of the space; so it is a fibrewise submanifold over any space of parameters.

## Main results

* `Canon.SubmanifoldChart.exists_straightening`: the local diffeomorphism.
* `Canon.IsSubmanifold.isFibrewiseSubmanifold`: the constant family.
-/

open Set Filter Topology
open scoped ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
  {S : Set E}

/-- Near a point of a submanifold of a finite-dimensional space there is a local diffeomorphism of
the space that carries the submanifold onto a linear subspace of its dimension. -/
theorem SubmanifoldChart.exists_straightening (c : SubmanifoldChart d S) {p : E}
    (hp : p ∈ S ∩ c.source) :
    ∃ (e : OpenPartialHomeomorph E E) (L : Submodule ℝ E), p ∈ e.source ∧
      Module.finrank ℝ L = d ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      ∀ v ∈ e.source, (v ∈ S ↔ e v ∈ L) := by
  set x₀ := c.coord p with hx₀
  have hx₀d : x₀ ∈ c.domain := c.coord_mem p hp.2
  have hpx : c.param x₀ = p := c.param_coord p hp
  set A := fderiv ℝ c.param x₀ with hA
  set R := fderiv ℝ c.coord p with hR
  have hRA : ∀ a, R (A a) = a := fun a ↦ by
    simpa [hR, hA, hpx] using c.fderiv_coord_param hx₀d a
  let φ : E → E := fun v ↦ A (c.coord v) + (v - c.param (c.coord v))
  have hφ : ContDiffOn ℝ ∞ φ c.source :=
    (A.contDiff.comp_contDiffOn c.contDiffOn_coord).add
      (contDiffOn_id.sub (c.contDiffOn_param.comp c.contDiffOn_coord c.coord_mem))
  have hφp : ContDiffAt ℝ ∞ φ p := hφ.contDiffAt (c.isOpen_source.mem_nhds hp.2)
  have hd : HasFDerivAt φ ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) p := by
    have hR' := (c.differentiableAt_coord hp.2).hasFDerivAt
    have h₁ : HasFDerivAt (fun v ↦ A (c.coord v)) (A.comp R) p := A.hasFDerivAt.comp p hR'
    have h₂ : HasFDerivAt (fun v ↦ c.param (c.coord v)) (A.comp R) p :=
      (c.differentiableAt_param hx₀d).hasFDerivAt.comp p hR'
    have := h₁.add ((hasFDerivAt_id p).sub h₂)
    rwa [add_sub_cancel] at this
  set e₀ := hφp.toOpenPartialHomeomorph φ hd (by simp) with he₀
  have hcoe : ⇑e₀ = φ := hφp.toOpenPartialHomeomorph_coe hd (by simp)
  have hp₀ : p ∈ e₀.source := hφp.mem_toOpenPartialHomeomorph_source hd (by simp)
  set W := c.source ∩ fderiv ℝ φ ⁻¹' range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E) with hW
  have hWo : IsOpen W := (hφ.continuousOn_fderiv_of_isOpen c.isOpen_source (by simp)
    ).isOpen_inter_preimage c.isOpen_source ContinuousLinearEquiv.isOpen
  set U₁ := e₀.source ∩ W with hU₁
  have hU₁o : IsOpen U₁ := e₀.open_source.inter hWo
  have hpU₁ : p ∈ U₁ := ⟨hp₀, hp.2, _, hd.fderiv.symm⟩
  have hψ : ContinuousOn (fun v ↦ R (φ v)) U₁ :=
    R.continuous.comp_continuousOn (hφ.continuousOn.mono fun v hv ↦ hv.2.1)
  set U₂ := U₁ ∩ (fun v ↦ R (φ v)) ⁻¹' (c.domain ∩ c.param ⁻¹' U₁) with hU₂
  have hU₂o : IsOpen U₂ := hψ.isOpen_inter_preimage hU₁o
    (c.contDiffOn_param.continuousOn.isOpen_inter_preimage c.isOpen_domain hU₁o)
  have hφx : ∀ x ∈ c.domain, φ (c.param x) = A x := fun x hx ↦ by
    simp [φ, c.coord_param x hx]
  have hRp : R (φ p) = x₀ := by rw [← hpx, hφx x₀ hx₀d, hRA]
  have hpU₂ : p ∈ U₂ := ⟨hpU₁, by
    simp only [mem_preimage, mem_inter_iff, hRp, hpx]
    exact ⟨hx₀d, hpU₁⟩⟩
  refine ⟨e₀.restrOpen U₂ hU₂o, LinearMap.range A.toLinearMap, ⟨hp₀, hpU₂⟩,
    (LinearMap.finrank_range_of_inj (Function.LeftInverse.injective (g := R) hRA)).trans
      (Module.finrank_fin_fun ℝ),
    ?_, fun y hy ↦ ?_, fun v hv ↦ ?_⟩
  · show ContDiffOn ℝ ∞ e₀ _
    rw [hcoe]
    exact hφ.mono fun v hv ↦ hv.2.1.2.1
  · have hv : e₀.symm y ∈ U₂ := hy.2
    obtain ⟨B, hB⟩ := hv.1.2.2
    have hc : ContDiffAt ℝ ∞ φ (e₀.symm y) := hφ.contDiffAt (c.isOpen_source.mem_nhds hv.1.2.1)
    have hdB : HasFDerivAt e₀ (B : E →L[ℝ] E) (e₀.symm y) := by
      rw [hcoe, hB]; exact (hc.differentiableAt (by simp)).hasFDerivAt
    exact (e₀.contDiffAt_symm hy.1 hdB (hcoe ▸ hc)).contDiffWithinAt
  · show v ∈ S ↔ e₀ v ∈ LinearMap.range A.toLinearMap
    rw [hcoe]
    constructor
    · exact fun hvS ↦ ⟨c.coord v, by
        simp [φ, c.param_coord v ⟨hvS, hv.2.1.2.1⟩]⟩
    · rintro ⟨z, hz⟩
      replace hz : A z = φ v := hz
      obtain ⟨hzd, hzU⟩ : z ∈ c.domain ∧ c.param z ∈ U₁ := by
        have := hv.2.2
        simpa [← hz, hRA] using this
      have h : c.param z = v := e₀.injOn hzU.1 hv.1 (by rw [hcoe, hφx z hzd, hz])
      exact h ▸ (c.param_mem z hzd).1

/-- A submanifold of a finite-dimensional space, taken at every value of the parameter, is a
fibrewise submanifold. -/
theorem IsSubmanifold.isFibrewiseSubmanifold (h : IsSubmanifold d S) {P : Type*}
    [TopologicalSpace P] : Bordism.IsFibrewiseSubmanifold d {q : E × P | q.1 ∈ S} := by
  intro q hq
  obtain ⟨c, hc⟩ := h q.1 hq
  obtain ⟨e, L, he, hL, hs, hs', hmem⟩ := c.exists_straightening ⟨hq, hc⟩
  refine ⟨e.prod (OpenPartialHomeomorph.refl P), L, ⟨he, mem_univ _⟩, hL, fun _ _ ↦ rfl, ?_, ?_,
    fun x hx ↦ hmem _ hx.1⟩
  · exact Bordism.isSmoothAlongFibres_iff_forall.2 fun k ↦
      (Bordism.IsContDiffAlongFibres.of_contDiffOn e.open_source
        (hs.of_le (mod_cast le_top))).mono fun x hx ↦ hx
  · exact Bordism.isSmoothAlongFibres_iff_forall.2 fun k ↦
      (Bordism.IsContDiffAlongFibres.of_contDiffOn e.open_target
        (hs'.of_le (mod_cast le_top))).mono fun x hx ↦ hx

end Canon

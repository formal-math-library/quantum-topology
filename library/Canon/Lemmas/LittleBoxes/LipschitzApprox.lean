import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.Normed.Group.Uniform

/-!
# Lipschitz approximation on compact metric spaces

On a compact metric space every continuous real function, and every continuous map into a
finite product of copies of `ℝ`, is a uniform limit of Lipschitz maps.  This is the
approximation step of the general-position argument in `Canon.Lemmas.LittleBoxes.CentreExtension`.
-/

open Set Metric

namespace LittleBoxes

variable {K : Type*} [MetricSpace K]

/-- The product of two Lipschitz real functions on a compact metric space is Lipschitz. -/
theorem exists_lipschitzWith_mul [CompactSpace K] {f g : K → ℝ} (hf : ∃ L, LipschitzWith L f)
    (hg : ∃ L, LipschitzWith L g) : ∃ L, LipschitzWith L (fun x => f x * g x) := by
  obtain ⟨Lf, hLf⟩ := hf
  obtain ⟨Lg, hLg⟩ := hg
  obtain ⟨Mf, hMf⟩ := (isCompact_range hLf.continuous).isBounded.exists_norm_le
  obtain ⟨Mg, hMg⟩ := (isCompact_range hLg.continuous).isBounded.exists_norm_le
  have hMf' : ∀ x, |f x| ≤ Mf := fun x => hMf _ (mem_range_self x)
  have hMg' : ∀ x, |g x| ≤ Mg := fun x => hMg _ (mem_range_self x)
  refine ⟨(Real.toNNReal (|Mf| * Lg + |Mg| * Lf)), LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 := hLf.dist_le_mul x y
  have h2 := hLg.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2 ⊢
  have hnn : (0 : ℝ) ≤ |Mf| * Lg + |Mg| * Lf := by positivity
  rw [Real.coe_toNNReal _ hnn]
  have e : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [e]
  calc |f x * (g x - g y) + g y * (f x - f y)|
      ≤ |f x| * |g x - g y| + |g y| * |f x - f y| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
    _ ≤ |Mf| * (Lg * dist x y) + |Mg| * (Lf * dist x y) := by
        have a1 : |f x| ≤ |Mf| := (hMf' x).trans (le_abs_self _)
        have a2 : |g y| ≤ |Mg| := (hMg' y).trans (le_abs_self _)
        gcongr
    _ = (|Mf| * Lg + |Mg| * Lf) * dist x y := by ring

/-- The Lipschitz functions, as a subalgebra of the continuous real functions on a compact
metric space. -/
def lipschitzSubalgebra (K : Type*) [MetricSpace K] [CompactSpace K] : Subalgebra ℝ C(K, ℝ) where
  carrier := {f | ∃ L, LipschitzWith L f}
  mul_mem' := fun {f g} hf hg => exists_lipschitzWith_mul hf hg
  add_mem' := fun {f g} hf hg => by
    obtain ⟨Lf, hLf⟩ := hf
    obtain ⟨Lg, hLg⟩ := hg
    exact ⟨Lf + Lg, hLf.add hLg⟩
  algebraMap_mem' := fun r => ⟨0, LipschitzWith.const (α := K) r⟩

/-- The Lipschitz functions separate the points of a metric space. -/
theorem lipschitzSubalgebra_separatesPoints [CompactSpace K] : (lipschitzSubalgebra K).SeparatesPoints := by
  intro x y hxy
  refine ⟨fun z => dist z x, ⟨⟨fun z => dist z x, by fun_prop⟩, ⟨1, LipschitzWith.dist_left x⟩, rfl⟩, ?_⟩
  simp only [dist_self]
  exact (dist_pos.mpr (Ne.symm hxy)).ne

/-- **Lipschitz approximation.** A continuous real function on a compact metric space is within
`ε` of a Lipschitz function. -/
theorem exists_lipschitz_approx [CompactSpace K] (f : C(K, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : K → ℝ, (∃ L, LipschitzWith L g) ∧ ∀ x, |g x - f x| < ε := by
  have hcl := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
    (lipschitzSubalgebra K) lipschitzSubalgebra_separatesPoints
  have hf : f ∈ (lipschitzSubalgebra K).topologicalClosure := by rw [hcl]; trivial
  rw [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, Metric.mem_closure_iff] at hf
  obtain ⟨g, hg, hfg⟩ := hf ε hε
  refine ⟨g, hg, fun x => ?_⟩
  have := (ContinuousMap.dist_lt_iff hε).1 hfg x
  rwa [Real.dist_eq, abs_sub_comm] at this

/-- **Lipschitz approximation, product form.** If every component of a map from a compact metric
space into a finite product of normed groups is a uniform limit of Lipschitz maps, so is the map
itself (sup norm on the product). -/
theorem exists_lipschitz_approx_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] (f : K → ∀ i, E i)
    (h : ∀ i, ∀ ε : ℝ, 0 < ε → ∃ g : K → E i, (∃ L, LipschitzWith L g) ∧ ∀ x, ‖g x - f x i‖ < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : K → ∀ i, E i, (∃ L, LipschitzWith L g) ∧ ∀ x, ‖g x - f x‖ < ε := by
  choose g hg hgf using fun i => h i ε hε
  choose L hL using hg
  refine ⟨fun x i => g i x, ⟨Finset.univ.sup L, ?_⟩, fun x => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hnn : (0 : ℝ) ≤ (Finset.univ.sup L : NNReal) * dist x y := by positivity
    rw [dist_pi_le_iff hnn]
    intro i
    exact ((hL i).weaken (Finset.le_sup (Finset.mem_univ i))).dist_le_mul x y
  · rw [pi_norm_lt_iff hε]
    intro i
    simpa using hgf i x

/-- **Lipschitz approximation, matrix form.** A continuous map from a compact metric space to
`A → ι → ℝ` (a finite family of points of a finite power of `ℝ`, sup norms) is within `ε` of a
Lipschitz map. -/
theorem exists_lipschitz_approx_pi_pi [CompactSpace K] {A ι : Type*} [Fintype A] [Fintype ι] (f : K → A → ι → ℝ)
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : K → A → ι → ℝ, (∃ L, LipschitzWith L g) ∧ ∀ x, ‖g x - f x‖ < ε := by
  refine exists_lipschitz_approx_pi f (fun a ε₁ hε₁ => ?_) hε
  refine exists_lipschitz_approx_pi (fun x => f x a) (fun i ε₂ hε₂ => ?_) hε₁
  obtain ⟨g, hg, hgf⟩ := exists_lipschitz_approx ⟨fun x => f x a i, by fun_prop⟩ hε₂
  exact ⟨g, hg, fun x => by simpa [Real.norm_eq_abs] using hgf x⟩

end LittleBoxes

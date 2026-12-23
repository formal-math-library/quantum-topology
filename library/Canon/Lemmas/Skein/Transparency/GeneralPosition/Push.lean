/-
Translations in a chart, cut off near infinity, as a family of diffeomorphisms of the manifold.
-/
import Canon.Lemmas.Manifold.AvoidCurves
import Canon.Lemmas.Skein.BandFamilyMap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A family of chart translations

For a parametrisation `q` of an open set of a manifold by a whole vector space `P` and a compact
set `L` of `P`, there is a family of diffeomorphisms `F v` of the manifold, smooth jointly in
`v : P` and the point, with `F 0` the identity, which for small `v` translates `q '' L` by `v`.

## Main results

* `Skein.Transparency.exists_chart_translations`: the family.
* `Skein.Transparency.isBandFamily_comp_of_isLocalDiffeomorph`: bands are carried to bands.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology NNReal

noncomputable section

namespace Skein.Transparency

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **Chart translations.**  Let `q` be an injective local diffeomorphism of `P` into `M` and `L`
a compact subset of `P`.  There are a family `F v` of bijective local diffeomorphisms of `M`,
smooth in `v` and the point together and with `F 0` the identity, and `δ > 0`, such that
`F v (q z) = q (z + v)` for `z ∈ L` and `‖v‖ ≤ δ`, and `F v` fixes the points outside the range of
`q`. -/
theorem exists_chart_translations {q : P → M}
    (hq : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, P) I ∞ q z) (hinj : Injective q) {L : Set P}
    (hL : IsCompact L) :
    ∃ (F : P → M → M) (δ : ℝ), 0 < δ ∧
      ContMDiff (𝓘(ℝ, P).prod I) I ∞ (fun p : P × M => F p.1 p.2) ∧
      (∀ v, Bijective (F v) ∧ IsLocalDiffeomorph I I ∞ (F v)) ∧ (∀ x, F 0 x = x) ∧
      (∀ v, ∀ x ∉ range q, F v x = x) ∧
      ∀ v, ‖v‖ ≤ δ → ∀ z ∈ L, F v (q z) = q (z + v) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have hinj' : InjOn q univ := hinj.injOn
  obtain ⟨ρ, C, hρ, hC, -, hρ1, hρ0⟩ :=
    Manifold.exists_cutoff_of_isCompact hL isOpen_univ (subset_univ L)
  obtain ⟨Lρ, hLρ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ)
    (HasCompactSupport.intro hC hρ0) hρ (by simp)
  set ε : ℝ := 1 / (2 * ((Lρ : ℝ) + 1)) with hε
  have hεpos : 0 < ε := by positivity
  let b : ContDiffBump (0 : P) := ⟨ε / 2, ε, half_pos hεpos, half_lt_self hεpos⟩
  set h : P × P → P := fun p => p.2 + (b p.1 * ρ p.2) • p.1 with hh
  have hhs : ContDiff ℝ ∞ h :=
    contDiff_snd.add (((b.contDiff.comp contDiff_fst).mul (hρ.comp contDiff_snd)).smul
      contDiff_fst)
  have hsmall : ∀ v : P, ‖b v • v‖ ≤ ε := by
    intro v
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg]
    by_cases hv : ‖v‖ ≤ ε
    · calc b v * ‖v‖ ≤ 1 * ‖v‖ := by gcongr; exact b.le_one
        _ ≤ ε := by linarith
    · rw [b.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hv).le), zero_mul]
      exact hεpos.le
  have hgen : ∀ v : P, ∃ g : P → P, ContDiff ℝ ∞ g ∧ ∃ k : ℝ≥0, k < 1 ∧
      LipschitzWith k g ∧ ∀ z, h (v, z) = z + g z := by
    intro v
    refine ⟨fun z => ρ z • (b v • v), hρ.smul contDiff_const, Lρ * ‖b v • v‖₊, ?_, ?_, fun z => ?_⟩
    · rw [← NNReal.coe_lt_coe]
      push_cast
      have h1 : (Lρ : ℝ) * ‖b v • v‖ ≤ Lρ * ε :=
        mul_le_mul_of_nonneg_left (hsmall v) Lρ.coe_nonneg
      have h2 : (Lρ : ℝ) * ε < 1 := by
        rw [hε, mul_one_div, div_lt_one (by positivity)]
        linarith [Lρ.coe_nonneg]
      linarith
    · refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
      push_cast
      have h1 : |ρ x - ρ y| ≤ Lρ * ‖x - y‖ := by simpa [dist_eq_norm] using hLρ.dist_le_mul x y
      calc |ρ x - ρ y| * ‖b v • v‖ ≤ Lρ * ‖x - y‖ * ‖b v • v‖ := by gcongr
        _ = Lρ * ‖b v • v‖ * ‖x - y‖ := by ring
    · show z + (b v * ρ z) • v = z + ρ z • (b v • v)
      rw [smul_smul, mul_comm]
  have hid : ∀ v, ∀ z ∉ C, h (v, z) = z := fun v z hz => by
    show z + (b v * ρ z) • v = z
    rw [hρ0 z hz, mul_zero, zero_smul, add_zero]
  have hbij : ∀ v, Bijective fun z => h (v, z) := fun v => by
    obtain ⟨g, -, k, hk, hgL, hgz⟩ := hgen v
    rw [funext hgz]
    exact (LipschitzPerturbation.homeomorph g hgL hk).bijective
  have hloc : ∀ v z, IsLocalDiffeomorphAt 𝓘(ℝ, P) 𝓘(ℝ, P) ∞ (fun z => h (v, z)) z := by
    intro v z
    obtain ⟨g, hg, k, hk, hgL, hgz⟩ := hgen v
    rw [funext hgz]
    exact Diffeomorph.isLocalDiffeomorph
      { toEquiv := (LipschitzPerturbation.homeomorph g hgL hk).toEquiv
        contMDiff_toFun :=
          (LipschitzPerturbation.contDiff_homeomorph hgL hk hg).contMDiff
        contMDiff_invFun :=
          (LipschitzPerturbation.contDiff_homeomorph_symm hgL hk (by simp) hg).contMDiff } z
  have hmaps : ∀ v : P, ∀ z ∈ (univ : Set P), h (v, z) ∈ (univ : Set P) := fun _ _ _ => mem_univ _
  refine ⟨fun v => Manifold.implantOn q univ fun z => h (v, z), ε / 2, half_pos hεpos,
    Manifold.contMDiff_implantOn isOpen_univ (fun z _ => hq z) hinj' hC (subset_univ C) hhs hid
      hmaps,
    fun v => ⟨Manifold.bijective_implantOn hinj' (hbij v) (fun z => hmaps v z)
        fun z hz => absurd (mem_univ z) hz,
      Manifold.isLocalDiffeomorphAt_implantOn isOpen_univ (fun z _ => hq z) hinj' hC (subset_univ C)
        (hloc v) (hid v) (fun z => hmaps v z)⟩,
    fun x => ?_, fun v x hx => Manifold.implantOn_of_notMem _ (by rwa [image_univ]),
    fun v hv z hz => ?_⟩
  · have e : (fun z => h ((0 : P), z)) = fun z => z := funext fun z => by
      show z + (b 0 * ρ z) • (0 : P) = z
      rw [smul_zero, add_zero]
    show Manifold.implantOn q univ (fun z => h ((0 : P), z)) x = x
    rw [e, Manifold.implantOn_id hinj']
  · show Manifold.implantOn q univ (fun z => h (v, z)) (q z) = q (z + v)
    rw [Manifold.implantOn_apply hinj' _ (mem_univ z)]
    show q (z + (b v * ρ z) • v) = q (z + v)
    rw [hρ1 z hz, mul_one, b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hv), one_smul]

omit [T2Space M] in
/-- A bijective local diffeomorphism carries a family of bands to a family of bands. -/
theorem isBandFamily_comp_of_isLocalDiffeomorph [IsManifold I 1 M] {n : ℕ}
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {f : M → M} (hf : Injective f)
    (hd : IsLocalDiffeomorph I I ∞ f) : IsBandFamily I fun i p => f (b i p) := by
  refine hb.comp_of_injOn hd.contMDiff hf.injOn (fun x _ => ?_) fun x hx => ?_
  · exact ((hd x).mfderivToContinuousLinearEquiv (by simp)).injective
  · obtain ⟨i, s, t, ht, rfl⟩ := hx
    exact ((hd (b i (s, t))).isInteriorPoint_iff (by simp)).1 (hb.2.2.2.2 i s t ht)

end Skein.Transparency

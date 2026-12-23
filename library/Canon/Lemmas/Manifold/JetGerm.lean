/-
Germs of smooth functions at a point: representatives, the maps induced on truncated germ
algebras, and the powers of the maximal ideal on the real line.
-/
import Canon.Geometry.Manifold.Jet.Basic
import Canon.Lemmas.Analysis.Hadamard
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Germs of smooth functions and their truncations

Lemmas on the ring `smoothGermAt I x` of germs at `x` of smooth real functions, on its maximal
ideal and on the maps `smoothGermAt.truncatedPullback` induced by smooth maps.

* `JetGerm.germOf x φ hφ`: the germ at `x` of a function `φ` smooth near `x`; every germ is one
  (`JetGerm.exists_eq_germOf`).
* `JetGerm.truncatedPullback_eq_iff`: two maps with the same value at `x` induce the same map
  modulo the `(k + 1)`-st powers of the maximal ideals exactly when, for every `φ` smooth near
  the value, the germ of `φ ∘ f - φ ∘ f'` lies in the `(k + 1)`-st power of the maximal ideal.
* `JetGerm.sigma_truncatedPullback_eq_iff`: the same for the induced maps packed with the point
  and the value.
* `JetGerm.exists_contDiff_eventuallyEq`: a function of the real line smooth near a point agrees
  near that point with a function smooth on the whole line.
* `JetGerm.germOf_mem_maximalIdeal_sq_iff`: Hadamard's lemma on the line, to first order. The
  germ at `t` of `φ` lies in the square of the maximal ideal exactly when `φ t = 0` and
  `deriv φ t = 0`.
* `JetGerm.germOf_mem_pow_iff_isBigO`: Hadamard's lemma on the line, to every order. The germ at
  `t` of `φ` lies in the `k`-th power of the maximal ideal exactly when `φ` is `O((s - t) ^ k)`
  near `t`.
* `JetGerm.isBigO_comp_sub_comp`: for `φ` smooth near the common value of `f` and `g` at `t`, the
  difference `φ ∘ f - φ ∘ g` is `O(f - g)` near `t`.
-/

open Filter Set Topology smoothGermAt
open scoped Manifold ContDiff

noncomputable section

namespace JetGerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The germ at `x` of a real function that is smooth at every point near `x`. -/
def germOf (x : M) (φ : M → ℝ) (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z) : smoothGermAt I x :=
  ⟨(φ : Germ (𝓝 x) ℝ), φ, hφ, rfl⟩

/-- Every element of the ring of germs is the germ of a function smooth near the point. -/
theorem exists_eq_germOf {x : M} (g : smoothGermAt I x) :
    ∃ (φ : M → ℝ) (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z), g = germOf x φ hφ := by
  obtain ⟨_, φ, hφ, rfl⟩ := g
  exact ⟨φ, hφ, rfl⟩

/-- The germ of `φ` lies in an ideal exactly when some element of the ideal is the germ of `φ`. -/
theorem germOf_mem_iff {x : M} {φ : M → ℝ} (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z)
    (J : Ideal (smoothGermAt I x)) :
    germOf x φ hφ ∈ J ↔ ∃ g ∈ J, (g : Germ (𝓝 x) ℝ) = (φ : Germ (𝓝 x) ℝ) :=
  ⟨fun h => ⟨_, h, rfl⟩, fun ⟨g, hg, h⟩ => (Subtype.ext h : g = germOf x φ hφ) ▸ hg⟩

/-- The germ of `φ` lies in the maximal ideal exactly when `φ` takes the value `0` at the
point. -/
theorem germOf_mem_maximalIdeal_iff (x : M) (φ : M → ℝ)
    (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z) :
    germOf x φ hφ ∈ maximalIdeal I x ↔ φ x = 0 := by
  rw [maximalIdeal, RingHom.mem_ker]
  rfl

/-- The composite of a function smooth near `y = f x` with a map `f` smooth near `x` is smooth
near `x`. -/
theorem eventually_contMDiffAt_comp {x : M} {y : N} {f : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hxy : f x = y) {g : N → ℝ}
    (hg : ∀ᶠ z in 𝓝 y, ContMDiffAt I' 𝓘(ℝ) ∞ g z) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ (g ∘ f) z :=
  (hf.and ((hxy ▸ hf.self_of_nhds.continuousAt : Tendsto f (𝓝 x) (𝓝 y)).eventually hg)).mono
    fun z h => h.2.comp z h.1

/-- The induced map sends the class of the germ of `g` at `y` to the class of the germ of
`g ∘ f` at `x`. -/
theorem truncatedPullback_mk_germOf (k : ℕ) {x : M} {y : N} {f : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hxy : f x = y) (g : N → ℝ)
    (hg : ∀ᶠ z in 𝓝 y, ContMDiffAt I' 𝓘(ℝ) ∞ g z) :
    truncatedPullback k hf hxy (Ideal.Quotient.mk _ (germOf y g hg)) =
      Ideal.Quotient.mk _ (germOf x (g ∘ f) (eventually_contMDiffAt_comp hf hxy hg)) :=
  rfl

/-- Two maps with the same value `y` at `x` induce the same map of truncated germ algebras
exactly when, for every function `φ` smooth near `y`, the germ at `x` of `φ ∘ f - φ ∘ f'` lies in
the `(k + 1)`-st power of the maximal ideal. -/
theorem truncatedPullback_eq_iff (k : ℕ) {x : M} {y : N} {f f' : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hf' : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f' z)
    (hxy : f x = y) (hxy' : f' x = y) :
    truncatedPullback k hf hxy = truncatedPullback k hf' hxy' ↔
      ∀ φ : N → ℝ, (∀ᶠ z in 𝓝 y, ContMDiffAt I' 𝓘(ℝ) ∞ φ z) →
        ∃ g ∈ maximalIdeal I x ^ (k + 1),
          (g : Germ (𝓝 x) ℝ) = ((φ ∘ f - φ ∘ f' : M → ℝ) : Germ (𝓝 x) ℝ) := by
  have key : ∀ (φ : N → ℝ) (hφ : ∀ᶠ z in 𝓝 y, ContMDiffAt I' 𝓘(ℝ) ∞ φ z),
      truncatedPullback k hf hxy (Ideal.Quotient.mk _ (germOf y φ hφ)) =
          truncatedPullback k hf' hxy' (Ideal.Quotient.mk _ (germOf y φ hφ)) ↔
        ∃ g ∈ maximalIdeal I x ^ (k + 1),
          (g : Germ (𝓝 x) ℝ) = ((φ ∘ f - φ ∘ f' : M → ℝ) : Germ (𝓝 x) ℝ) := by
    intro φ hφ
    rw [truncatedPullback_mk_germOf, truncatedPullback_mk_germOf, Ideal.Quotient.eq]
    exact germOf_mem_iff (((eventually_contMDiffAt_comp hf hxy hφ).and
      (eventually_contMDiffAt_comp hf' hxy' hφ)).mono fun _ h => h.1.sub h.2) _
  constructor
  · intro h φ hφ
    exact (key φ hφ).1 (by rw [h])
  · intro h
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun g => ?_)
    obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf g
    exact (key φ hφ).2 (h φ hφ)

/-- The induced maps of truncated germ algebras, packed with the point and the value, are equal
exactly when the points are equal, the values are equal, and the induced maps are. -/
theorem sigma_truncatedPullback_eq_iff (k : ℕ) {x x' : M} {y y' : N} {f f' : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hf' : ∀ᶠ z in 𝓝 x', ContMDiffAt I I' ∞ f' z)
    (hxy : f x = y) (hxy' : f' x' = y') :
    (⟨x, y, truncatedPullback k hf hxy⟩ : Σ x : M, Σ y : N,
        smoothGermAt I' y ⧸ maximalIdeal I' y ^ (k + 1) →+*
          smoothGermAt I x ⧸ maximalIdeal I x ^ (k + 1)) =
        ⟨x', y', truncatedPullback k hf' hxy'⟩ ↔
      ∃ (hx : x = x') (hy : y = y'),
        truncatedPullback k hf hxy =
          truncatedPullback k (f := f') (x := x) (y := y) (hx ▸ hf')
            (by rw [hx, hy]; exact hxy') := by
  constructor
  · intro h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
    exact ⟨rfl, rfl, eq_of_heq h3⟩
  · rintro ⟨rfl, rfl, h⟩
    rw [h]

/-- Composing the induced maps with the quotient maps of their sources loses nothing: the packed
data with the composites are equal exactly when the packed data are. -/
theorem sigma_comp_mk_eq_iff (k : ℕ) {x x' : M} {y y' : N} {f f' : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hf' : ∀ᶠ z in 𝓝 x', ContMDiffAt I I' ∞ f' z)
    (hxy : f x = y) (hxy' : f' x' = y') :
    (⟨x, y, (truncatedPullback k hf hxy).comp (Ideal.Quotient.mk _)⟩ : Σ x : M, Σ y : N,
        smoothGermAt I' y →+* smoothGermAt I x ⧸ maximalIdeal I x ^ (k + 1)) =
        ⟨x', y', (truncatedPullback k hf' hxy').comp (Ideal.Quotient.mk _)⟩ ↔
      (⟨x, y, truncatedPullback k hf hxy⟩ : Σ x : M, Σ y : N,
        smoothGermAt I' y ⧸ maximalIdeal I' y ^ (k + 1) →+*
          smoothGermAt I x ⧸ maximalIdeal I x ^ (k + 1)) =
        ⟨x', y', truncatedPullback k hf' hxy'⟩ := by
  constructor
  · intro h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
    rw [Ideal.Quotient.ringHom_ext (eq_of_heq h3)]
  · intro h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj_iff.1 h
    obtain ⟨rfl, h3⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h2)
    rw [eq_of_heq h3]

/-! ### On the real line -/

/-- A function of the real line smooth near `t` is differentiable at `t`. -/
theorem differentiableAt_of_eventually {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) : DifferentiableAt ℝ φ t :=
  (contMDiffAt_iff_contDiffAt.1 hφ.self_of_nhds).differentiableAt (by simp)

/-- A function of the real line smooth near `t` agrees near `t` with a function smooth on the
whole line. -/
theorem exists_contDiff_eventuallyEq {φ : ℝ → ℝ} {t : ℝ}
    (hφ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ ∀ᶠ z in 𝓝 t, ψ z = φ z := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hφ
  let χ : ContDiffBump t := ⟨ε / 3, ε / 2, by positivity, by linarith⟩
  refine ⟨fun z => χ z * φ z, contDiff_iff_contDiffAt.2 fun z => ?_, ?_⟩
  · by_cases hz : dist z t < ε
    · exact χ.contDiffAt.mul (contMDiffAt_iff_contDiffAt.1 (hball hz))
    · have hz' : z ∉ tsupport χ := by
        rw [χ.tsupport_eq, Metric.mem_closedBall]
        change ¬ dist z t ≤ ε / 2
        linarith
      have h0 : (fun w => χ w * φ w) =ᶠ[𝓝 z] fun _ => (0 : ℝ) :=
        (notMem_tsupport_iff_eventuallyEq.1 hz').mono fun w hw => by
          simp only [hw, Pi.zero_apply, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · exact χ.eventuallyEq_one.mono fun z hz => by simp only [hz, Pi.one_apply, one_mul]

/-- The derivative at `t` vanishes on the square of the maximal ideal (Leibniz rule). -/
theorem deriv_eq_zero_of_germOf_mem_sq {t : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z)
    (h : germOf t φ hφ ∈ maximalIdeal 𝓘(ℝ) t ^ 2) : deriv φ t = 0 := by
  have key : ∀ g ∈ maximalIdeal 𝓘(ℝ) t ^ 2, ∀ (ψ : ℝ → ℝ)
      (hψ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ ψ z), g = germOf t ψ hψ → deriv ψ t = 0 := by
    intro g hg
    rw [pow_two] at hg
    refine Submodule.smul_induction_on hg (fun a ha b hb ψ hψ hab => ?_)
      fun a b ha hb ψ hψ hab => ?_
    · obtain ⟨α, hα, rfl⟩ := exists_eq_germOf a
      obtain ⟨β, hβ, rfl⟩ := exists_eq_germOf b
      have h1 := (germOf_mem_maximalIdeal_iff t α hα).1 ha
      have h2 := (germOf_mem_maximalIdeal_iff t β hβ).1 hb
      have hd := HasDerivAt.mul (differentiableAt_of_eventually hα).hasDerivAt
        (differentiableAt_of_eventually hβ).hasDerivAt
      rw [h1, h2, mul_zero, zero_mul, add_zero] at hd
      have he : (α * β) =ᶠ[𝓝 t] ψ := Germ.coe_eq.1 (congrArg Subtype.val hab)
      rw [← he.deriv_eq]
      exact hd.deriv
    · obtain ⟨α, hα, rfl⟩ := exists_eq_germOf a
      obtain ⟨β, hβ, rfl⟩ := exists_eq_germOf b
      have hd := HasDerivAt.add (differentiableAt_of_eventually hα).hasDerivAt
        (differentiableAt_of_eventually hβ).hasDerivAt
      rw [ha α hα rfl, hb β hβ rfl, add_zero] at hd
      have he : (α + β) =ᶠ[𝓝 t] ψ := Germ.coe_eq.1 (congrArg Subtype.val hab)
      rw [← he.deriv_eq]
      exact hd.deriv
  exact key _ h φ hφ rfl

/-- Hadamard's lemma on the line, to first order: the germ at `t` of a function `φ` smooth near
`t` lies in the square of the maximal ideal exactly when `φ t = 0` and `deriv φ t = 0`. -/
theorem germOf_mem_maximalIdeal_sq_iff {t : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) :
    germOf t φ hφ ∈ maximalIdeal 𝓘(ℝ) t ^ 2 ↔ φ t = 0 ∧ deriv φ t = 0 := by
  constructor
  · intro h
    refine ⟨?_, deriv_eq_zero_of_germOf_mem_sq hφ h⟩
    exact (germOf_mem_maximalIdeal_iff t φ hφ).1 (Ideal.pow_le_self two_ne_zero h)
  · rintro ⟨h0, h1⟩
    obtain ⟨ψ, hψ, hψφ⟩ := exists_contDiff_eventuallyEq hφ
    have hψt : ψ t = 0 := hψφ.self_of_nhds.trans h0
    -- the translate of `ψ` to the origin, and its mean derivative
    have hH : ContDiff ℝ ∞ fun s : ℝ => ψ (t + s) := hψ.comp (contDiff_const.add contDiff_id)
    let k : ℝ → ℝ := fun z => Hadamard.meanFDeriv (fun s : ℝ => ψ (t + s)) (z - t) 1
    have hk : ContDiff ℝ ∞ k :=
      ((Hadamard.contDiff_meanFDeriv hH).comp (contDiff_id.sub contDiff_const)).clm_apply
        contDiff_const
    have hfac : ∀ z, ψ z = (z - t) * k z := by
      intro z
      have h2 := Hadamard.meanFDeriv_apply hH (z - t)
      simp only [add_sub_cancel, add_zero, hψt, sub_zero] at h2
      have h5 : Hadamard.meanFDeriv (fun s : ℝ => ψ (t + s)) (z - t) ((z - t) • (1 : ℝ)) =
          (z - t) • k z := map_smul _ _ _
      rw [smul_eq_mul, mul_one, smul_eq_mul] at h5
      rw [← h2, h5]
    have hkt : k t = 0 := by
      have h4 : k t = fderiv ℝ (fun s : ℝ => ψ (t + s)) 0 1 := by
        simp only [k, sub_self, Hadamard.meanFDeriv_zero]
      rw [h4, fderiv_apply_one_eq_deriv, deriv_comp_const_add, add_zero,
        (show ψ =ᶠ[𝓝 t] φ from hψφ).deriv_eq, h1]
    have hid : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun z : ℝ => z - t) z :=
      .of_forall fun _ => (contMDiff_id.sub contMDiff_const).contMDiffAt
    have hk' : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ k z :=
      .of_forall fun _ => hk.contMDiff.contMDiffAt
    have hprod : germOf t φ hφ = germOf t (fun z : ℝ => z - t) hid * germOf t k hk' :=
      Subtype.ext (Germ.coe_eq.2 (hψφ.mono fun z hz => by
        rw [← hz, hfac z]))
    rw [hprod, pow_two]
    exact Ideal.mul_mem_mul ((germOf_mem_maximalIdeal_iff t _ hid).2 (sub_self t))
      ((germOf_mem_maximalIdeal_iff t k hk').2 hkt)

/-- Germs in the `k`-th power of the maximal ideal at `t` vanish to order `k` at `t`: a function
smooth near `t` whose germ lies there is `O((s - t) ^ k)` near `t`. -/
theorem isBigO_of_germOf_mem_pow {t : ℝ} (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z)
    (h : germOf t φ hφ ∈ maximalIdeal 𝓘(ℝ) t ^ k) :
    φ =O[𝓝 t] fun s => (s - t) ^ k := by
  induction k generalizing φ with
  | zero =>
    simp only [pow_zero]
    exact (differentiableAt_of_eventually hφ).continuousAt.isBigO_one ℝ
  | succ k ih =>
    have key : ∀ g ∈ maximalIdeal 𝓘(ℝ) t ^ (k + 1), ∀ (ψ : ℝ → ℝ)
        (hψ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ ψ z), g = germOf t ψ hψ →
        ψ =O[𝓝 t] fun s => (s - t) ^ (k + 1) := by
      intro g hg
      rw [pow_succ] at hg
      refine Submodule.smul_induction_on hg (fun a ha b hb ψ hψ hab => ?_)
        fun a b ha hb ψ hψ hab => ?_
      · obtain ⟨α, hα, rfl⟩ := exists_eq_germOf a
        obtain ⟨β, hβ, rfl⟩ := exists_eq_germOf b
        have h1 := ih hα ha
        have h2 := (germOf_mem_maximalIdeal_iff t β hβ).1 hb
        have h3 : β =O[𝓝 t] fun s => s - t := by
          have h4 := (differentiableAt_of_eventually hβ).isBigO_sub
          simpa only [h2, sub_zero] using h4
        have he : (α * β) =ᶠ[𝓝 t] ψ := Germ.coe_eq.1 (congrArg Subtype.val hab)
        exact (h1.mul h3).congr' he (.of_forall fun s => (pow_succ (s - t) k).symm)
      · obtain ⟨α, hα, rfl⟩ := exists_eq_germOf a
        obtain ⟨β, hβ, rfl⟩ := exists_eq_germOf b
        have he : (α + β) =ᶠ[𝓝 t] ψ := Germ.coe_eq.1 (congrArg Subtype.val hab)
        exact ((ha α hα rfl).add (hb β hβ rfl)).congr' he .rfl
    exact key _ h φ hφ rfl

/-- Hadamard's lemma on the line, to every order: a function smooth near `t` which is
`O((s - t) ^ k)` near `t` has its germ in the `k`-th power of the maximal ideal. -/
theorem germOf_mem_pow_of_isBigO {t : ℝ} (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z)
    (h : φ =O[𝓝 t] fun s => (s - t) ^ k) :
    germOf t φ hφ ∈ maximalIdeal 𝓘(ℝ) t ^ k := by
  induction k generalizing φ with
  | zero => simp only [pow_zero, Ideal.one_eq_top, Submodule.mem_top]
  | succ k ih =>
    obtain ⟨c, hc⟩ := h.bound
    have h0 : φ t = 0 := by
      have := hc.self_of_nhds
      simpa using this
    obtain ⟨ψ, hψ, hψφ⟩ := exists_contDiff_eventuallyEq hφ
    have hψt : ψ t = 0 := hψφ.self_of_nhds.trans h0
    have hH : ContDiff ℝ ∞ fun s : ℝ => ψ (t + s) := hψ.comp (contDiff_const.add contDiff_id)
    let q : ℝ → ℝ := fun z => Hadamard.meanFDeriv (fun s : ℝ => ψ (t + s)) (z - t) 1
    have hq : ContDiff ℝ ∞ q :=
      ((Hadamard.contDiff_meanFDeriv hH).comp (contDiff_id.sub contDiff_const)).clm_apply
        contDiff_const
    have hfac : ∀ z, ψ z = (z - t) * q z := by
      intro z
      have h2 := Hadamard.meanFDeriv_apply hH (z - t)
      simp only [add_sub_cancel, add_zero, hψt, sub_zero] at h2
      have h5 : Hadamard.meanFDeriv (fun s : ℝ => ψ (t + s)) (z - t) ((z - t) • (1 : ℝ)) =
          (z - t) • q z := map_smul _ _ _
      rw [smul_eq_mul, mul_one, smul_eq_mul] at h5
      rw [← h2, h5]
    have hid : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun z : ℝ => z - t) z :=
      .of_forall fun _ => (contMDiff_id.sub contMDiff_const).contMDiffAt
    have hq' : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ q z :=
      .of_forall fun _ => hq.contMDiff.contMDiffAt
    -- away from `t` the quotient `q` is bounded by `c * |z - t| ^ k`, and at `t` by continuity
    have hne : ∀ᶠ z in 𝓝[≠] t, ‖q z‖ ≤ c * ‖(z - t) ^ k‖ := by
      have h1 : ∀ᶠ z in 𝓝[≠] t, ‖φ z‖ ≤ c * ‖(z - t) ^ (k + 1)‖ ∧ ψ z = φ z :=
        (hc.and hψφ).filter_mono nhdsWithin_le_nhds
      filter_upwards [h1, self_mem_nhdsWithin] with z hz hzt
      have hzt' : 0 < ‖z - t‖ := norm_pos_iff.2 (sub_ne_zero.2 hzt)
      have h2 : ‖z - t‖ * ‖q z‖ ≤ ‖z - t‖ * (c * ‖(z - t) ^ k‖) := by
        calc ‖z - t‖ * ‖q z‖ = ‖φ z‖ := by rw [← hz.2, hfac z, norm_mul]
          _ ≤ c * ‖(z - t) ^ (k + 1)‖ := hz.1
          _ = ‖z - t‖ * (c * ‖(z - t) ^ k‖) := by rw [pow_succ, norm_mul]; ring
      exact le_of_mul_le_mul_left h2 hzt'
    have hat : ‖q t‖ ≤ c * ‖(t - t) ^ k‖ := by
      have hl : Tendsto (fun z => ‖q z‖) (𝓝[≠] t) (𝓝 ‖q t‖) :=
        (hq.continuous.norm.tendsto t).mono_left nhdsWithin_le_nhds
      have hr : Tendsto (fun z : ℝ => c * ‖(z - t) ^ k‖) (𝓝[≠] t) (𝓝 (c * ‖(t - t) ^ k‖)) :=
        (Continuous.tendsto (by fun_prop) t).mono_left nhdsWithin_le_nhds
      exact le_of_tendsto_of_tendsto hl hr hne
    have hqO : q =O[𝓝 t] fun s => (s - t) ^ k := by
      refine Asymptotics.IsBigO.of_bound c ?_
      have h1 : ∀ᶠ z in 𝓝 t, z ≠ t → ‖q z‖ ≤ c * ‖(z - t) ^ k‖ :=
        eventually_nhdsWithin_iff.1 hne
      exact h1.mono fun z hz => by
        by_cases hzt : z = t
        · rw [hzt]; exact hat
        · exact hz hzt
    have hprod : germOf t φ hφ = germOf t (fun z : ℝ => z - t) hid * germOf t q hq' :=
      Subtype.ext (Germ.coe_eq.2 (hψφ.mono fun z hz => by
        rw [← hz, hfac z]))
    rw [hprod, pow_succ']
    exact Ideal.mul_mem_mul ((germOf_mem_maximalIdeal_iff t _ hid).2 (sub_self t)) (ih hq' hqO)

/-- The germ at `t` of a function smooth near `t` lies in the `k`-th power of the maximal ideal
exactly when the function vanishes to order `k` at `t`, that is, is `O((s - t) ^ k)` near `t`. -/
theorem germOf_mem_pow_iff_isBigO {t : ℝ} (k : ℕ) {φ : ℝ → ℝ}
    (hφ : ∀ᶠ z in 𝓝 t, ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) :
    germOf t φ hφ ∈ maximalIdeal 𝓘(ℝ) t ^ k ↔ φ =O[𝓝 t] fun s => (s - t) ^ k :=
  ⟨isBigO_of_germOf_mem_pow k hφ, germOf_mem_pow_of_isBigO k hφ⟩

/-- A function smooth near `y` changes no faster than its argument: for `f`, `g` continuous at
`t` with `f t = g t = y`, the difference `φ ∘ f - φ ∘ g` is `O(f - g)` near `t`. -/
theorem isBigO_comp_sub_comp {t : ℝ} {f g : ℝ → ℝ} (hf : ContinuousAt f t)
    (hg : ContinuousAt g t) (hfg : f t = g t) {φ : ℝ → ℝ}
    (hφ : ∀ᶠ z in 𝓝 (f t), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) :
    (fun s => φ (f s) - φ (g s)) =O[𝓝 t] fun s => f s - g s := by
  have hφ1 : ContDiffAt ℝ 1 φ (f t) :=
    (contMDiffAt_iff_contDiffAt.1 hφ.self_of_nhds).of_le (by norm_num)
  obtain ⟨K, U, hU, hK⟩ := hφ1.exists_lipschitzOnWith
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hf.preimage_mem_nhds hU, hg.preimage_mem_nhds (hfg ▸ hU)] with s hs1 hs2
  exact hK.norm_sub_le hs1 hs2

end JetGerm

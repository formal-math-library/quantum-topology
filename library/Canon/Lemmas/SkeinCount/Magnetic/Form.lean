/-
The standard form of ℂ³ with a magnetic term.
-/
import Canon.Lemmas.SkeinCount.HoledSpace

/-!
# Magnetic terms

To the standard form of `ℂ³` a multiple of the area of a complex coordinate can be added, on a part
of `ℂ³` which is bounded by hyperplanes.  Where the factor jumps `ℂ³` gets a hole.  So maps of discs
with boundary in `ℝ³` can have an area.

## Main definitions

* `SkeinsOnBranes.MagneticTerm`: magnetic terms.
* `SkeinsOnBranes.MagneticTerm.space`, `SkeinsOnBranes.MagneticTerm.symplectic`: the space and the
  form.
-/

noncomputable section

open Set Filter Topology Module
open Manifold.FlatKahlerPlane (area area_apply)
open scoped Manifold ContDiff ComplexConjugate

namespace SkeinsOnBranes

open Flat

namespace Magnetic

/-- The hermitian product with a vector. -/
def pairing (e : Fin 3 → ℂ) : (Fin 3 → ℂ) →L[ℝ] ℂ :=
  ∑ k, (ContinuousLinearMap.mul ℝ ℂ (conj (e k))).comp (ContinuousLinearMap.proj k)

theorem pairing_apply (e z : Fin 3 → ℂ) : pairing e z = ∑ k, conj (e k) * z k := by
  simp [pairing]

end Magnetic

open Magnetic

/-- A **magnetic term** on `ℂ³`: the density of a multiple of the area of a complex coordinate,
which is there where a linear function has its values in an open set. -/
structure MagneticTerm where
  /-- The vector which gives the coordinate. -/
  normal : Fin 3 → ℂ
  normal_ne_zero : normal ≠ 0
  /-- The linear function. -/
  side : (Fin 3 → ℂ) →L[ℝ] ℝ
  /-- The values at which the term is there. -/
  zone : Set ℝ
  isOpen_zone : IsOpen zone
  /-- The density. -/
  density : ℂ → ℝ
  contDiff_density : ContDiff ℝ ∞ density
  density_nonneg : ∀ z, 0 ≤ density z
  /-- A closed set of values of the coordinate which contains those with a density. -/
  hole : Set ℂ
  isClosed_hole : IsClosed hole
  density_eq_zero : ∀ z ∉ hole, density z = 0
  chainMap_notMem : ∀ w, pairing normal (Flat.chainMap w) ∈ hole →
    side (Flat.chainMap w) ∉ closure zone

namespace MagneticTerm

variable (T : MagneticTerm)

/-- The points of `ℂ³` which are not in the hole. -/
def space : TopologicalSpace.Opens (Fin 3 → ℂ) :=
  ⟨{z | T.side z ∈ frontier T.zone ∧ pairing T.normal z ∈ T.hole}ᶜ,
    ((isClosed_frontier.preimage T.side.continuous).inter
      (T.isClosed_hole.preimage (pairing T.normal).continuous)).isOpen_compl⟩

theorem mem_space {z : Fin 3 → ℂ} :
    z ∈ T.space ↔ (T.side z ∈ frontier T.zone → pairing T.normal z ∉ T.hole) :=
  not_and

open Classical in
/-- The factor of the magnetic term. -/
def factor (z : Fin 3 → ℂ) : ℝ :=
  if T.side z ∈ T.zone then T.density (pairing T.normal z) else 0

theorem factor_nonneg (z : Fin 3 → ℂ) : 0 ≤ T.factor z := by
  rw [factor]
  split_ifs
  exacts [T.density_nonneg _, le_rfl]

/-- Near a point of the space the factor is a function of the coordinate. -/
theorem exists_factor_eventuallyEq {x : Fin 3 → ℂ} (hx : x ∈ T.space) : ∃ ρ : ℂ → ℝ,
    ContDiff ℝ ∞ ρ ∧ T.factor =ᶠ[𝓝 x] fun z => ρ (pairing T.normal z) := by
  by_cases h : T.side x ∈ T.zone
  · exact ⟨T.density, T.contDiff_density, (T.side.continuous.continuousAt.eventually_mem
      (T.isOpen_zone.mem_nhds h)).mono fun z hz => if_pos hz⟩
  by_cases h' : T.side x ∈ closure T.zone
  · refine ⟨0, contDiff_const, ?_⟩
    filter_upwards [(T.isClosed_hole.isOpen_compl.preimage (pairing T.normal).continuous).mem_nhds
      (T.mem_space.1 hx (T.isOpen_zone.frontier_eq.symm ▸ ⟨h', h⟩))] with z hz
    rw [factor, T.density_eq_zero _ hz, ite_self]
    rfl
  · exact ⟨0, contDiff_const, (T.side.continuous.continuousAt.eventually_mem
      (isClosed_closure.isOpen_compl.mem_nhds h')).mono fun z hz => if_neg fun h =>
        hz (subset_closure h)⟩

/-- The area of the coordinate. -/
def flux : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  area.compContinuousLinearMap (pairing T.normal)

theorem flux_apply (v w : Fin 3 → ℂ) : T.flux ![v, w] =
    area ![pairing T.normal v, pairing T.normal w] := by
  rw [flux, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  exact congrArg area (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))

/-- Three-forms on the plane vanish, so the magnetic term is closed. -/
theorem extDeriv_flux {ρ : ℂ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (x : Fin 3 → ℂ) :
    extDeriv (fun z => ρ (pairing T.normal z) • T.flux) x = 0 := by
  have h : (fun z => ρ (pairing T.normal z) • T.flux) = fun z =>
      (ρ (pairing T.normal z) • area).compContinuousLinearMap (fderiv ℝ (pairing T.normal) z) :=
    funext fun z => by
      rw [(pairing T.normal).fderiv]
      rfl
  have hd : ContDiff ℝ ∞ fun z => ρ z • area := hρ.smul contDiff_const
  rw [h]
  refine (extDeriv_pullback (r := 2) (f := pairing T.normal) (hd.differentiable (by simp) _)
    (pairing T.normal).contDiff.contDiffAt (by simp)).trans ?_
  ext v
  refine AlternatingMap.map_linearDependent
    (extDeriv (fun z => ρ z • area) (pairing T.normal x)).toAlternatingMap _ fun hv => ?_
  have := hv.fintype_card_le_finrank
  simp [Complex.finrank_real_complex] at this

/-- The form with the magnetic term. -/
def form (z : Fin 3 → ℂ) : (Fin 3 → ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  Flat.form + T.factor z • T.flux

theorem form_apply (z v w : Fin 3 → ℂ) :
    T.form z ![v, w] = Flat.form ![v, w] + T.factor z * T.flux ![v, w] := rfl

/-! ### A change of frame -/

theorem conj_pairing (v w : Fin 3 → ℂ) : conj (pairing v w) = pairing w v := by
  rw [pairing_apply, pairing_apply, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_mul, Complex.conj_conj, mul_comm]

theorem pairing_add_smul (e v w : Fin 3 → ℂ) (a b : ℂ) : pairing (v + a • e) (w + b • e) =
    pairing v w + b * pairing v e + conj a * pairing e w + conj a * b * pairing e e := by
  simp only [pairing_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  ring

theorem flatForm_eq (v w : Fin 3 → ℂ) : Flat.form ![v, w] = (pairing v w).im := by
  rw [Flat.form_apply, pairing_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp
  ring

theorem area_eq (a b : ℂ) : area ![a, b] = (conj a * b).im := by
  rw [area_apply]
  simp
  ring

/-- The square of the norm of the normal vector. -/
def size : ℝ :=
  ∑ k, Complex.normSq (T.normal k)

theorem pairing_normal : pairing T.normal T.normal = T.size := by
  rw [pairing_apply, size, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, Complex.mul_conj]

theorem size_pos : 0 < T.size := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 T.normal_ne_zero
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨k, Finset.mem_univ _,
    Complex.normSq_pos.2 hk⟩

/-- The stretching of the normal vector by a factor. -/
def change (s : ℝ) : (Fin 3 → ℂ) →ₗ[ℝ] Fin 3 → ℂ where
  toFun v := v + (((s - 1) / T.size : ℝ) * pairing T.normal v) • T.normal
  map_add' v w := by
    rw [map_add, mul_add, add_smul]
    abel
  map_smul' c v := by
    rw [map_smul, RingHom.id_apply, smul_add, mul_smul_comm, smul_assoc]

theorem change_apply (s : ℝ) (v : Fin 3 → ℂ) : T.change s v =
    v + (((s - 1) / T.size : ℝ) * pairing T.normal v) • T.normal := rfl

theorem pairing_change (s : ℝ) (v : Fin 3 → ℂ) :
    pairing T.normal (T.change s v) = s * pairing T.normal v := by
  have h := pairing_add_smul T.normal T.normal v 0 (((s - 1) / T.size : ℝ) * pairing T.normal v)
  have h0 : (T.size : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 T.size_pos.ne'
  rw [zero_smul, add_zero, pairing_normal, map_zero, zero_mul, zero_mul, zero_mul, add_zero,
    add_zero] at h
  rw [change_apply, h]
  push_cast
  field_simp
  ring

theorem change_change (s t : ℝ) (v : Fin 3 → ℂ) :
    T.change s (T.change t v) = T.change (s * t) v := by
  rw [change_apply T s, pairing_change, change_apply, change_apply, add_assoc, ← add_smul]
  congr 2
  push_cast
  ring

theorem change_one (v : Fin 3 → ℂ) : T.change 1 v = v := by
  rw [change_apply, sub_self, zero_div, Complex.ofReal_zero, zero_mul, zero_smul, add_zero]

/-- The stretching by a positive factor is the square of another one, so its determinant is
positive. -/
theorem det_change_pos {s : ℝ} (hs : 0 < s) : 0 < LinearMap.det (T.change s) := by
  have h1 : T.change (√s) * T.change (√s) = T.change s := LinearMap.ext fun v => by
    rw [Module.End.mul_apply, change_change, Real.mul_self_sqrt hs.le]
  have h2 : T.change s * T.change s⁻¹ = 1 := LinearMap.ext fun v => by
    rw [Module.End.mul_apply, change_change, mul_inv_cancel₀ hs.ne', change_one]
    rfl
  have h3 := congrArg LinearMap.det h2
  rw [map_mul, map_one] at h3
  rw [← h1, map_mul] at h3 ⊢
  exact mul_self_pos.2 fun h => by simp [h] at h3

/-- The factor by which the form is stretched. -/
def scale (z : Fin 3 → ℂ) : ℝ :=
  (√(1 + T.factor z * T.size))⁻¹

theorem scale_sq (z : Fin 3 → ℂ) :
    0 < T.scale z ∧ T.scale z ^ 2 * (1 + T.factor z * T.size) = 1 := by
  have h : 0 < 1 + T.factor z * T.size := by
    have := mul_nonneg (T.factor_nonneg z) T.size_pos.le
    linarith
  refine ⟨inv_pos.2 (Real.sqrt_pos.2 h), ?_⟩
  rw [scale, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- The standard form is the form with the magnetic term after a change of frame. -/
theorem form_change (z v w : Fin 3 → ℂ) :
    T.form z ![T.change (T.scale z) v, T.change (T.scale z) w] = Flat.form ![v, w] := by
  have h1 := (T.scale_sq z).2
  have h2 := T.size_pos.ne'
  set s := T.scale z
  rw [form_apply, flux_apply, flatForm_eq, flatForm_eq, area_eq, pairing_change, pairing_change,
    change_apply, change_apply, pairing_add_smul, pairing_normal, ← conj_pairing T.normal v]
  have e : conj (((s - 1) / T.size : ℝ) * pairing T.normal v) = ((s - 1) / T.size : ℝ) *
      conj (pairing T.normal v) := by
    rw [map_mul, Complex.conj_ofReal]
  have e' : conj (s * pairing T.normal v) = s * conj (pairing T.normal v) := by
    rw [map_mul, Complex.conj_ofReal]
  rw [e, e']
  set a := conj (pairing T.normal v)
  set b := pairing T.normal w
  have h3 : (s - 1) / T.size * (2 + (s - 1)) + T.factor z * s ^ 2 = 0 := by
    field_simp
    linear_combination h1
  have h4 : pairing v w + ((s - 1) / T.size : ℝ) * b * a + ((s - 1) / T.size : ℝ) * a * b +
      ((s - 1) / T.size : ℝ) * a * (((s - 1) / T.size : ℝ) * b) * T.size =
      pairing v w + ((s - 1) / T.size * (2 + (s - 1)) : ℝ) * (a * b) := by
    have h5 : (T.size : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2
    push_cast
    field_simp
    ring
  have h6 : s * a * (s * b) = ((s ^ 2 : ℝ) : ℂ) * (a * b) := by
    push_cast
    ring
  rw [h4, h6, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
  linear_combination (a * b).im * h3

theorem form_nondegenerate (z v : Fin 3 → ℂ) (h : ∀ w, T.form z ![v, w] = 0) : v = 0 := by
  have hs := (T.scale_sq z).1.ne'
  have hv : T.change (T.scale z) (T.change (T.scale z)⁻¹ v) = v := by
    rw [change_change, mul_inv_cancel₀ hs, change_one]
  have h0 : T.change (T.scale z)⁻¹ v = 0 := Flat.form_nondegenerate _ fun w => by
    rw [← T.form_change z, hv]
    exact h _
  rw [← hv, h0, map_zero]

/-! ### The symplectic form -/

/-- A chart of an open subset covers it. -/
theorem mem_extChartAt_target (U : TopologicalSpace.Opens (Fin 3 → ℂ)) (x : U) {y : Fin 3 → ℂ}
    (hy : y ∈ U) : y ∈ (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x).target := by
  simpa [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq,
    OpenPartialHomeomorph.subtypeRestr_def] using hy

/-- The form in the charts of the space. -/
theorem localTwoForm_eventuallyEq (x : T.space) :
    Manifold.localTwoForm 𝓘(ℝ, Fin 3 → ℂ) T.space (fun z => T.form z.1) x
      =ᶠ[𝓝 (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x x)] T.form := by
  have hx : extChartAt 𝓘(ℝ, Fin 3 → ℂ) x x ∈ T.space := x.2
  refine Eventually.mono (T.space.isOpen.mem_nhds hx) fun y hy => ?_
  have h1 : ((extChartAt 𝓘(ℝ, Fin 3 → ℂ) x).symm y).1 = y :=
    (extChartAt 𝓘(ℝ, Fin 3 → ℂ) x).right_inv (mem_extChartAt_target _ x hy)
  ext v
  simp only [Manifold.localTwoForm, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ]
  rw [Holed.mfderiv_extChartAt_symm T.space x hy, h1]
  rfl

/-- The symplectic form with the magnetic term. -/
def symplectic : SymplecticForm 𝓘(ℝ, Fin 3 → ℂ) T.space where
  toFun z := T.form z.1
  contDiffWithinAt x := by
    obtain ⟨ρ, hρ, h⟩ := T.exists_factor_eventuallyEq x.2
    refine ContDiffAt.contDiffWithinAt ((ContDiff.contDiffAt (f := fun z =>
      Flat.form + ρ (pairing T.normal z) • T.flux) (contDiff_const.add
        ((hρ.comp (pairing T.normal).contDiff).smul contDiff_const))).congr_of_eventuallyEq
          ((T.localTwoForm_eventuallyEq x).trans (h.mono fun z hz => ?_)))
    simp only [form, hz]
  closed x := by
    obtain ⟨ρ, hρ, h⟩ := T.exists_factor_eventuallyEq x.2
    have h1 := (T.localTwoForm_eventuallyEq x).trans (g := T.form)
      (h := fun z => Flat.form + ρ (pairing T.normal z) • T.flux) (h.mono fun z hz => by
        simp only [form, hz])
    have h2 : ContDiff ℝ ∞ fun z => ρ (pairing T.normal z) • T.flux :=
      (hρ.comp (pairing T.normal).contDiff).smul contDiff_const
    rw [modelWithCornersSelf_coe, range_id, extDerivWithin_univ, h1.extDeriv_eq,
      extDeriv_fun_add (differentiableAt_const _) (h2.differentiable (by simp) _),
      T.extDeriv_flux hρ, add_zero]
    simp only [extDeriv, fderiv_fun_const, Pi.zero_apply]
    rw [← ContinuousAlternatingMap.alternatizeUncurryFinCLM_apply, map_zero]
  nondegenerate x v h := T.form_nondegenerate x.1 v h

end MagneticTerm

end SkeinsOnBranes

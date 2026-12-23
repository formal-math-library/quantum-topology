/-
Fields on an end with many sheets.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Integral

/-!
# Fields on an end with many sheets

The linearised equation, its adjoint along the plane and the operators along the cylinder take
smooth fields with compact support in the quotient to such fields. We only need a real function and
a section over the end which is holomorphic for the connection of the function.

## Main definitions

* `SeibergWitten.VortexEnd.IsEndPair`: such a function and section.

## Main results

* `SeibergWitten.VortexEnd.IsSheets.isEndPair`: the section of an end with many sheets.
* `SeibergWitten.VortexEnd.IsEndPair.isEndField_linearised`,
  `SeibergWitten.VortexEnd.IsEndPair.isEndField_adjointLinearised`,
  `SeibergWitten.VortexEnd.IsEndPair.isEndField_base`: the operators.
-/

open Complex Filter Set Metric Topology Polynomial SeibergWitten.PlaneVortex
  StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexEnd

/-- A real function and a section over the end which is holomorphic for its connection. -/
structure IsEndPair (τ φ S : ℝ) (m : ℤ) (g : ℂ → ℂ → ℝ) (α : ℂ → ℂ → ℂ) : Prop where
  contDiffOn_real : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => g p.1 p.2) {p | S < p.1.re}
  contDiffOn_section : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => α p.1 p.2) {p | S < p.1.re}
  dbar_fiber (b z : ℂ) (hb : S < b.re) : dbar (realConnection (g b)) (α b) z = 0
  dbar_base (b z : ℂ) (hb : S < b.re) :
    dbar (realConnection fun c => g c z) (fun c => α c z) b = 0
  real_apply_add (b z : ℂ) (hb : S < b.re) : g (b + τ * I) (exp (-(φ * I)) * z) = g b z
  section_apply_add (b z : ℂ) (hb : S < b.re) :
    α (b + τ * I) (exp (-(φ * I)) * z) = exp (-(m * φ * I)) * α b z

/-- The polynomials are smooth, and holomorphic along the cylinder. -/
theorem IsSheets.eval_sheetPolynomial {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets τ φ S a) (ρ : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => (sheetPolynomial ρ a p.1).eval p.2) {p | S < p.1.re} ∧
      ∀ b z, S < b.re → DifferentiableAt ℂ (fun c => (sheetPolynomial ρ a c).eval z) b := by
  have ho : IsOpen {b : ℂ | S < b.re} := isOpen_lt continuous_const continuous_re
  simp only [sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C]
  exact ⟨contDiffOn_prod fun i _ => contDiffOn_snd.sub (contDiffOn_const.mul
    ((((ha.differentiableOn i).contDiffOn ho).restrict_scalars ℝ).comp contDiff_fst.contDiffOn
      fun p hp => hp)), fun b z hb => DifferentiableAt.fun_finsetProd fun i _ =>
    (((ha.differentiableOn i).differentiableAt (ho.mem_nhds hb)).const_mul _).const_sub _⟩

/-- The polynomials under the rotation. -/
theorem IsSheets.eval_sheetPolynomial_add {τ φ S : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {b : ℂ}
    (ha : IsSheets τ φ S a) (ρ : ℝ) (hb : S < b.re) (z : ℂ) :
    (sheetPolynomial ρ a (b + τ * I)).eval (exp (-(φ * I)) * z) =
      exp (-(m * φ * I)) * (sheetPolynomial ρ a b).eval z := by
  obtain ⟨σ, hσ⟩ := ha.exists_apply_add
  simp only [sheetPolynomial, eval_prod, eval_sub, eval_X, eval_C]
  have h1 (i : Fin m) : exp (-(φ * I)) * z - ρ * a i (b + τ * I) =
      exp (-(φ * I)) * (z - ρ * a (σ i) b) := by
    rw [hσ i b hb]
    ring
  simp only [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← exp_nat_mul]
  rw [Equiv.prod_comp σ fun i => z - ρ * a i b]
  ring_nf

/-- The section of an end with many sheets. -/
theorem IsSheets.isEndPair {κ ρ τ φ S ε : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ} {g : ℂ → ℂ → ℝ}
    (ha : IsSheets τ φ S a) (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g) :
    IsEndPair τ φ S m g (endSection (sheetPolynomial ρ a) g) := by
  obtain ⟨hP, hP'⟩ := ha.eval_sheetPolynomial ρ
  exact {
    contDiffOn_real := hg.contDiffOn
    contDiffOn_section := hP.mul (ofRealCLM.contDiff.comp_contDiffOn hg.contDiffOn.exp)
    dbar_fiber b z hb := dbar_realConnection (differentiableAt_fiber_base hg.contDiffOn hb z).1
      (sheetPolynomial ρ a b).differentiableAt
    dbar_base b z hb := dbar_realConnection (P := fun c => (sheetPolynomial ρ a c).eval z)
      (differentiableAt_fiber_base hg.contDiffOn hb z).2 (hP' b z hb)
    real_apply_add b z hb := hg.apply_add b z hb
    section_apply_add b z hb := by
      rw [endSection, endSection, hg.apply_add b z hb, ha.eval_sheetPolynomial_add ρ hb, mul_assoc,
        Int.cast_natCast] }

variable {κ τ φ S : ℝ} {m k l : ℤ} {g : ℂ → ℂ → ℝ} {α : ℂ → ℂ → ℂ}
  {x y : ℂ → ℂ → EuclideanSpace ℂ (Fin 2)} {b z : ℂ}

/-- A pair of smooth functions is smooth. -/
theorem contDiffOn_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℂ}
    {s : Set E} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s) :
    ContDiffOn ℝ ∞ (fun p => (!₂[f p, g p] : EuclideanSpace ℂ (Fin 2))) s := by
  refine ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℂ).symm.contDiff).comp_contDiffOn
    (contDiffOn_pi.2 fun i => ?_)
  fin_cases i <;> assumption

/-- The components of a smooth field. -/
theorem contDiff_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) (i : Fin 2) :
    ContDiff ℝ ∞ fun p => x p i :=
  ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hx

/-- Where a field vanishes, so do its components and their derivatives. -/
theorem component_eq_zero {p : ℂ × ℂ} (h : (fun p : ℂ × ℂ => x p.1 p.2) =ᶠ[𝓝 p] 0)
    (i : Fin 2) : x p.1 p.2 i = 0 ∧
      (wirtinger (fun w => x p.1 w i) p.2 = 0 ∧ wirtingerBar (fun w => x p.1 w i) p.2 = 0) ∧
      wirtinger (fun c => x c p.2 i) p.1 = 0 ∧ wirtingerBar (fun c => x c p.2 i) p.1 = 0 := by
  have h1 : ∀ᶠ p : ℂ × ℂ in 𝓝 p, x p.1 p.2 i = 0 := h.mono fun p hp => by
    simp only [Pi.zero_apply] at hp
    rw [hp, PiLp.zero_apply]
  have h2 := wirtinger_congr ((Continuous.prodMk_right p.1).continuousAt.eventually h1)
  have h3 := wirtinger_congr ((Continuous.prodMk_left p.2).continuousAt.eventually h1)
  exact ⟨h1.self_of_nhds, ⟨h2.1.trans (wirtinger_zero _).1, h2.2.trans (wirtinger_zero _).2⟩,
    h3.1.trans (wirtinger_zero _).1, h3.2.trans (wirtinger_zero _).2⟩

/-- The phases of the weights. -/
theorem exp_weight (φ : ℝ) (m : ℤ) :
    exp (-((m + 1 : ℤ) * φ * I)) = exp (-(φ * I)) * exp (-(m * φ * I)) ∧
      conj (exp (-(m * φ * I))) * exp (-(m * φ * I)) = 1 := by
  rw [← exp_conj, ← exp_add, ← exp_add]
  refine ⟨?_, ?_⟩
  · push_cast
    ring_nf
  · simp

/-- The Wirtinger derivatives of a function with a weight. -/
theorem wirtinger_apply_add {f : ℂ → ℂ → ℂ} {c : ℂ}
    (hf : ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => f p.1 p.2) {p | S < p.1.re})
    (hper : ∀ b z, S < b.re → f (b + τ * I) (exp (-(φ * I)) * z) = c * f b z) (hb : S < b.re)
    (z : ℂ) :
    (exp (-(φ * I)) * wirtinger (f (b + τ * I)) (exp (-(φ * I)) * z) = c * wirtinger (f b) z ∧
      wirtingerBar (f (b + τ * I)) (exp (-(φ * I)) * z) =
        exp (-(φ * I)) * (c * wirtingerBar (f b) z)) ∧
    wirtinger (fun w => f w (exp (-(φ * I)) * z)) (b + τ * I) = c * wirtinger (fun w => f w z) b ∧
      wirtingerBar (fun w => f w (exp (-(φ * I)) * z)) (b + τ * I) =
        c * wirtingerBar (fun w => f w z) b := by
  obtain ⟨h1, h3⟩ := differentiableAt_fiber_base hf hb z
  have h2 := wirtinger_comp_mul_left (c := exp (-(φ * I))) (z := z) (f := f (b + τ * I))
    (differentiableAt_fiber_base hf (by simpa using hb) _).1
  have h4 : (fun w => f (b + τ * I) (exp (-(φ * I)) * w)) = fun w => c * f b w :=
    funext fun w => hper b w hb
  have h5 : (fun w => f (τ * I + w) (exp (-(φ * I)) * z)) =ᶠ[𝓝 b] fun w => c * f w z := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hb] with w hw
    rw [add_comm, hper w z hw]
  have h6 := (exp_weight φ 1).2
  rw [Int.cast_one, one_mul] at h6
  rw [h4] at h2
  rw [add_comm b, ← (wirtinger_comp_add_left _ _ _).1, ← (wirtinger_comp_add_left _ _ _).2,
    (wirtinger_congr h5).1, (wirtinger_congr h5).2, (wirtinger_const_mul c h3).1,
    (wirtinger_const_mul c h3).2, add_comm _ b, ← (wirtinger_const_mul c h1).1,
    ← (wirtinger_const_mul c h1).2, h2.2.1, h2.2.2]
  refine ⟨⟨mul_comm _ _, ?_⟩, rfl, rfl⟩
  linear_combination (-wirtingerBar (f (b + τ * I)) (exp (-(φ * I)) * z)) * h6

namespace IsEndField

theorem hasEndSupport (hx : IsEndField τ φ S k l x) :
    HasEndSupport S fun p : ℂ × ℂ => x p.1 p.2 := by
  obtain ⟨S', R, hS, h0⟩ := hx.eq_zero
  exact ⟨S', R, hS, fun p hp => h0 p.1 p.2 hp⟩

theorem component_apply_add (hx : IsEndField τ φ S k l x) (b z : ℂ) :
    x (b + τ * I) (exp (-(φ * I)) * z) 0 = exp (-(k * φ * I)) * x b z 0 ∧
      x (b + τ * I) (exp (-(φ * I)) * z) 1 = exp (-(l * φ * I)) * x b z 1 := by
  rw [hx.apply_add]
  exact ⟨rfl, rfl⟩

end IsEndField

/-- A field with support in the end has weights if it has them there. -/
theorem HasEndSupport.isEndField (hs : HasEndSupport S fun p : ℂ × ℂ => x p.1 p.2)
    (hx : ContDiff ℝ ∞ fun p : ℂ × ℂ => x p.1 p.2)
    (hw : ∀ b z, S < b.re → x (b + τ * I) (exp (-(φ * I)) * z) 0 = exp (-(k * φ * I)) * x b z 0 ∧
      x (b + τ * I) (exp (-(φ * I)) * z) 1 = exp (-(l * φ * I)) * x b z 1) :
    IsEndField τ φ S k l x := by
  obtain ⟨S', R, hS, h0⟩ := hs
  replace h0 (b z : ℂ) := h0 (b, z)
  refine ⟨hx, fun b z => ?_, S', R, hS, h0⟩
  ext i
  obtain hb | hb := lt_or_ge S b.re
  · fin_cases i
    · exact (hw b z hb).1
    · exact (hw b z hb).2
  · have h1 := h0 b z (.inl (hb.trans hS.le))
    have h2 := h0 (b + τ * I) (exp (-(φ * I)) * z) (.inl (by simpa using hb.trans hS.le))
    simp only at h1 h2
    rw [h1, h2]
    fin_cases i <;> simp

namespace IsEndField

/-- Differences of fields. -/
theorem smul_sub (hx : IsEndField τ φ S k l x) (hy : IsEndField τ φ S k l y) (c : ℂ) :
    IsEndField τ φ S k l fun b z => c • x b z - y b z :=
  (hx.hasEndSupport.map₂ hy.hasEndSupport (F := fun x y => c • x - y) (by simp)).isEndField
    ((hx.contDiff.const_smul c).sub hy.contDiff) fun b z _ => by
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hx.component_apply_add,
        hy.component_apply_add]
      constructor <;> ring

/-- The sum of the squares of two fields. -/
theorem norm_sq_add (hx : IsEndField τ φ S k l x) {k' l' : ℤ} (hy : IsEndField τ φ S k' l' y) :
    Continuous (fun p : ℂ × ℂ => ‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2) ∧
      HasEndSupport S fun p : ℂ × ℂ => ‖x p.1 p.2‖ ^ 2 + ‖y p.1 p.2‖ ^ 2 :=
  ⟨(hx.contDiff.continuous.norm.pow 2).add (hy.contDiff.continuous.norm.pow 2),
    hx.hasEndSupport.map₂ hy.hasEndSupport (F := fun x y => ‖x‖ ^ 2 + ‖y‖ ^ 2) (by simp)⟩

/-- The two parts of a field are fields. -/
theorem component (hx : IsEndField τ φ S k l x) :
    IsEndField τ φ S k l (fun b z => !₂[x b z 0, 0]) ∧
      IsEndField τ φ S k l fun b z => !₂[0, x b z 1] := by
  have h1 (i : Fin 2) := (contDiff_component hx.contDiff i).contDiffOn (s := univ)
  obtain ⟨S', R, hS, h0⟩ := hx.eq_zero
  constructor
  · refine ⟨contDiffOn_univ.1 (contDiffOn_pair (h1 0) contDiffOn_const), fun b z => ?_, S', R, hS,
      fun b z hb => ?_⟩
    · simp [hx.apply_add]
    · simp [h0 b z hb]
  · refine ⟨contDiffOn_univ.1 (contDiffOn_pair contDiffOn_const (h1 1)), fun b z => ?_, S', R, hS,
      fun b z hb => ?_⟩
    · simp [hx.apply_add]
    · simp [h0 b z hb]

end IsEndField

namespace IsEndPair

variable (h : IsEndPair τ φ S m g α)
include h

theorem contDiffOn_connection :
    ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => realConnection (g p.1) p.2) {p | S < p.1.re} ∧
      ContDiffOn ℝ ∞ (fun p : ℂ × ℂ => realConnection (fun c => g c p.2) p.1) {p | S < p.1.re} := by
  have h1 := contDiffOn_wirtinger_fiber (isOpen_end S) (f := fun b z => (g b z : ℂ))
    (ofRealCLM.contDiff.comp_contDiffOn h.contDiffOn_real)
  exact ⟨(contDiffOn_const.mul h1.1.2).neg, (contDiffOn_const.mul h1.2.2).neg⟩

/-- The connection along the plane and the cylinder under the rotation. -/
theorem realConnection_apply_add (hb : S < b.re) (z : ℂ) :
    realConnection (g (b + τ * I)) (exp (-(φ * I)) * z) =
        exp (-(φ * I)) * realConnection (g b) z ∧
      realConnection (fun c => g c (exp (-(φ * I)) * z)) (b + τ * I) =
        realConnection (fun c => g c z) b := by
  have h1 := wirtinger_apply_add (φ := φ) (c := 1) (f := fun b z => (g b z : ℂ))
    (ofRealCLM.contDiff.comp_contDiffOn h.contDiffOn_real)
    (fun b z hb => by rw [h.real_apply_add b z hb, one_mul]) hb z
  simp only [one_mul] at h1
  refine ⟨?_, ?_⟩
  · rw [realConnection, realConnection, h1.1.2]
    ring
  · rw [realConnection, realConnection, h1.2.2]

/-- The linearised equation takes fields to fields. -/
theorem isEndField_linearised (hx : IsEndField τ φ S 1 m x) :
    IsEndField τ φ S 0 (m + 1) fun b => linearised κ (realConnection (g b)) (α b) (x b) := by
  have hc (i : Fin 2) := (contDiff_component hx.contDiff i).contDiffOn (s := {p | S < p.1.re})
  have hd (i : Fin 2) := (contDiffOn_wirtinger_fiber (f := fun b z => x b z i) (isOpen_end S)
    (hc i)).1
  have h1 := hx.hasEndSupport.of_eventuallyEq (f' := fun p : ℂ × ℂ =>
    linearised κ (realConnection (g p.1)) (α p.1) (x p.1) p.2) fun p hp => by
      simp [linearised, dbar, component_eq_zero hp]
  refine h1.isEndField (h1.contDiff (contDiffOn_pair ((contDiffOn_const.mul (hd 0).1).add
    ((contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn h.contDiffOn_section)).mul (hc 1)))
    (((contDiffOn_const.mul (hd 1).2).sub ((contDiffOn_const.mul h.contDiffOn_connection.1).mul
      (hc 1))).sub ((contDiffOn_const.mul h.contDiffOn_section).mul (hc 0))))) fun b z hb => ?_
  have h3 := (wirtinger_apply_add (f := fun b z => x b z 0) (hc 0)
    (fun b z _ => (hx.component_apply_add b z).1) hb z).1.1
  have h4 := (wirtinger_apply_add (f := fun b z => x b z 1) (hc 1)
    (fun b z _ => (hx.component_apply_add b z).2) hb z).1.2
  obtain ⟨h5, h6⟩ := exp_weight φ m
  simp only [Int.cast_one, one_mul] at h3
  simp only [linearised, Matrix.cons_val_zero, Matrix.cons_val_one, dbar, h4, hx.apply_add,
    h.section_apply_add b z hb, (h.realConnection_apply_add hb z).1,
    mul_left_cancel₀ (exp_ne_zero _) h3, h5, map_mul, Int.cast_zero, Int.cast_one, zero_mul,
    neg_zero, exp_zero, one_mul]
  constructor
  · linear_combination (I * √(2 * κ) * conj (α b z) * x b z 1) * h6
  · ring

/-- The adjoint of the linearised equation takes fields to fields. -/
theorem isEndField_adjointLinearised (hx : IsEndField τ φ S 0 (m + 1) x) :
    IsEndField τ φ S 1 m fun b => adjointLinearised κ (realConnection (g b)) (α b) (x b) := by
  have hc (i : Fin 2) := (contDiff_component hx.contDiff i).contDiffOn (s := {p | S < p.1.re})
  have hd (i : Fin 2) := (contDiffOn_wirtinger_fiber (f := fun b z => x b z i) (isOpen_end S)
    (hc i)).1
  have h1 := hx.hasEndSupport.of_eventuallyEq (f' := fun p : ℂ × ℂ =>
    adjointLinearised κ (realConnection (g p.1)) (α p.1) (x p.1) p.2) fun p hp => by
      simp [adjointLinearised, del, component_eq_zero hp]
  refine h1.isEndField (h1.contDiff (contDiffOn_pair ((contDiffOn_const.mul (hd 0).2).neg.add
    ((contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn h.contDiffOn_section)).mul (hc 1)))
    (((contDiffOn_const.mul (hd 1).1).sub ((contDiffOn_const.mul (conjCLE.contDiff.comp_contDiffOn
      h.contDiffOn_connection.1)).mul (hc 1))).neg.sub
        ((contDiffOn_const.mul h.contDiffOn_section).mul (hc 0))))) fun b z hb => ?_
  have h3 := (wirtinger_apply_add (f := fun b z => x b z 0) (hc 0)
    (fun b z _ => (hx.component_apply_add b z).1) hb z).1.2
  have h4 := (wirtinger_apply_add (f := fun b z => x b z 1) (hc 1)
    (fun b z _ => (hx.component_apply_add b z).2) hb z).1.1
  obtain ⟨h5, h6⟩ := exp_weight φ m
  obtain ⟨-, h7⟩ := exp_weight φ 1
  simp only [Int.cast_zero, Int.cast_one, zero_mul, neg_zero, exp_zero, one_mul] at h3 h7
  rw [h5, mul_assoc] at h4
  simp only [adjointLinearised, Matrix.cons_val_zero, Matrix.cons_val_one, del, h3, hx.apply_add,
    h.section_apply_add b z hb, (h.realConnection_apply_add hb z).1,
    mul_left_cancel₀ (exp_ne_zero _) h4, h5, map_mul, Int.cast_zero, Int.cast_one, zero_mul,
    neg_zero, exp_zero, one_mul]
  constructor
  · linear_combination (I * √(2 * κ) * exp (-(φ * I)) * conj (α b z) * x b z 1) * h6
  · linear_combination (I * conj (realConnection (g b) z) * exp (-(m * φ * I)) * x b z 1) * h7

/-- The operators along the cylinder take fields to fields. -/
theorem isEndField_base (hx : IsEndField τ φ S k l x) :
    IsEndField τ φ S k l (baseDel g x) ∧ IsEndField τ φ S k l (baseBar g x) := by
  have hc (i : Fin 2) := (contDiff_component hx.contDiff i).contDiffOn (s := {p | S < p.1.re})
  have hd (i : Fin 2) := (contDiffOn_wirtinger_fiber (f := fun b z => x b z i) (isOpen_end S)
    (hc i)).2
  have hq := h.contDiffOn_connection.2
  have h1 := hx.hasEndSupport.of_eventuallyEq (f' := fun p : ℂ × ℂ => baseDel g x p.1 p.2)
    fun p hp => by simp [baseDel, del, component_eq_zero hp]
  have h2 := hx.hasEndSupport.of_eventuallyEq (f' := fun p : ℂ × ℂ => baseBar g x p.1 p.2)
    fun p hp => by simp [baseBar, dbar, component_eq_zero hp]
  have h3 (b : ℂ) (hb : S < b.re) (z : ℂ) := (wirtinger_apply_add (f := fun b z => x b z 0) (hc 0)
    (fun b z _ => (hx.component_apply_add b z).1) hb z).2
  have h4 (b : ℂ) (hb : S < b.re) (z : ℂ) := (wirtinger_apply_add (f := fun b z => x b z 1) (hc 1)
    (fun b z _ => (hx.component_apply_add b z).2) hb z).2
  refine ⟨h1.isEndField (h1.contDiff (contDiffOn_pair (contDiffOn_const.mul (hd 0).1)
      ((contDiffOn_const.mul (hd 1).1).sub ((contDiffOn_const.mul
        (conjCLE.contDiff.comp_contDiffOn hq)).mul (hc 1))))) fun b z hb => ?_,
    h2.isEndField (h2.contDiff (contDiffOn_pair (contDiffOn_const.mul (hd 0).2)
      ((contDiffOn_const.mul (hd 1).2).sub ((contDiffOn_const.mul hq).mul (hc 1)))))
        fun b z hb => ?_⟩
  · simp only [baseDel, Matrix.cons_val_zero, Matrix.cons_val_one, del, h3 b hb, h4 b hb,
      hx.apply_add, (h.realConnection_apply_add hb z).2]
    constructor <;> ring
  · simp only [baseBar, Matrix.cons_val_zero, Matrix.cons_val_one, dbar, h3 b hb, h4 b hb,
      hx.apply_add, (h.realConnection_apply_add hb z).2]
    constructor <;> ring

end IsEndPair

/-- The adjoint of the linearised equation takes fields to fields. -/
theorem IsSheets.isEndField_adjoint {ρ ε : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (ha : IsSheets τ φ S a) (hg : IsNearPotential κ ρ τ φ S ε (sheetPolynomial ρ a) g)
    (hx : IsEndField τ φ S 1 m x) (hy : IsEndField τ φ S 0 (m + 1) y) :
    IsEndField τ φ S 1 m (adjointFirst κ ρ (sheetPolynomial ρ a) g x y) ∧
      IsEndField τ φ S 0 (m + 1) (adjointSecond κ ρ (sheetPolynomial ρ a) g x y) :=
  have h := ha.isEndPair hg
  ⟨(h.isEndField_adjointLinearised hy).smul_sub (h.isEndField_base hx).1 ρ,
    (h.isEndField_linearised hx).smul_sub (h.isEndField_base hy).2 ρ⟩

end SeibergWitten.VortexEnd

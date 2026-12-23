/-
Families of vectors of finite type, depending smoothly on parameters.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Families of finite type

In a vector space without topology a family of vectors depends smoothly on parameters when it is a
combination of finitely many vectors with smooth coefficients.  Such families are moved by families
of operators and differentiated through the linear forms.

## Main definitions

* `FarTopology.ConformalBlocks.finiteFamilies`: the families of finite type.
* `FarTopology.ConformalBlocks.HasWeakLineDerivAt`: derivatives through the linear forms.

## Main results

* `FarTopology.ConformalBlocks.exists_hasWeakLineDerivAt`: the derivative is again such a family.
* `FarTopology.ConformalBlocks.hasLineDerivAt_apply_family`: the product rule.
-/

noncomputable section

open Set Submodule

namespace FarTopology.ConformalBlocks

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : WithTop ℕ∞} {J : Set P}

variable (H) in
/-- The families of finite type: the sums of `t ↦ a t • v` with `a` of class `C^n` on `J`. -/
def finiteFamilies (n : WithTop ℕ∞) (J : Set P) : Submodule ℂ (P → H) :=
  span ℂ {w | ∃ (a : P → ℂ) (v : H), ContDiffOn ℝ n a J ∧ w = fun t => a t • v}

/-- A multiple of a fixed vector is a family of finite type. -/
theorem smul_mem_finiteFamilies {a : P → ℂ} (ha : ContDiffOn ℝ n a J) (v : H) :
    (fun t => a t • v) ∈ finiteFamilies H n J :=
  subset_span ⟨a, v, ha, rfl⟩

/-- A fixed vector is a family of finite type. -/
theorem const_mem_finiteFamilies (v : H) : (fun _ : P => v) ∈ finiteFamilies H n J := by
  simpa using smul_mem_finiteFamilies (H := H) (contDiffOn_const (c := (1 : ℂ))
    (s := J) (n := n)) v

/-- Multiples by functions of class `C^n` of families of finite type are families of finite
type. -/
theorem funSmul_mem_finiteFamilies {g : P → ℂ} (hg : ContDiffOn ℝ n g J) {w : P → H}
    (hw : w ∈ finiteFamilies H n J) : (fun t => g t • w t) ∈ finiteFamilies H n J := by
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨a, v, ha, rfl⟩ := hw
    simpa only [smul_smul] using smul_mem_finiteFamilies (hg.mul ha) v
  | zero => simpa only [Pi.zero_apply, smul_zero, ← Pi.zero_def] using! zero_mem _
  | add x y _ _ hx hy => simpa only [Pi.add_apply, smul_add] using! add_mem hx hy
  | smul r x _ hx => simpa only [Pi.smul_apply, smul_comm _ r] using! smul_mem _ r hx

/-- A family of operators which moves every fixed vector in a family of finite type moves every
family of finite type in one. -/
theorem operator_mem_finiteFamilies {H' : Type*} [AddCommGroup H'] [Module ℂ H']
    {T : P → H →ₗ[ℂ] H'} (hT : ∀ v, (fun t => T t v) ∈ finiteFamilies H' n J) {w : P → H}
    (hw : w ∈ finiteFamilies H n J) : (fun t => T t (w t)) ∈ finiteFamilies H' n J := by
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨a, v, ha, rfl⟩ := hw
    simpa only [map_smul] using funSmul_mem_finiteFamilies ha (hT v)
  | zero => simpa only [Pi.zero_apply, map_zero, ← Pi.zero_def] using! zero_mem _
  | add x y _ _ hx hy => simpa only [Pi.add_apply, map_add] using! add_mem hx hy
  | smul r x _ hx => simpa only [Pi.smul_apply, map_smul] using! smul_mem _ r hx

/-- Linear maps with coefficients of class `C^n` take families of finite type to functions of
class `C^n`. -/
theorem contDiffOn_apply_family {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {φ : P → H →ₗ[ℂ] F} (hφ : ∀ v, ContDiffOn ℝ n (fun t => φ t v) J) {w : P → H}
    (hw : w ∈ finiteFamilies H n J) : ContDiffOn ℝ n (fun t => φ t (w t)) J := by
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨a, v, ha, rfl⟩ := hw
    simpa only [map_smul, Pi.smul_apply'] using! ha.smul (hφ v)
  | zero => simpa only [Pi.zero_apply, map_zero] using contDiffOn_const
  | add x y _ _ hx hy => simpa only [Pi.add_apply, map_add] using hx.add hy
  | smul r x _ hx => simpa only [Pi.smul_apply, map_smul] using hx.const_smul r

/-- The vector `v` is the derivative of the family `w` at `t` along `e`, through every linear
form. -/
def HasWeakLineDerivAt (w : P → H) (v : H) (t e : P) : Prop :=
  ∀ φ : Module.Dual ℂ H, HasLineDerivAt ℝ (fun s => φ (w s)) (φ v) t e

/-- Derivatives through the linear forms are unique. -/
theorem HasWeakLineDerivAt.unique {w : P → H} {v v' : H} {t e : P}
    (h : HasWeakLineDerivAt w v t e) (h' : HasWeakLineDerivAt w v' t e) : v = v' :=
  sub_eq_zero.1 <| (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
    rw [map_sub, sub_eq_zero]
    exact (h φ).lineDeriv.symm.trans (h' φ).lineDeriv

/-- Derivatives add. -/
theorem HasWeakLineDerivAt.add {w w' : P → H} {v v' : H} {t e : P}
    (h : HasWeakLineDerivAt w v t e) (h' : HasWeakLineDerivAt w' v' t e) :
    HasWeakLineDerivAt (w + w') (v + v') t e := fun φ => by
  simpa only [HasLineDerivAt, Pi.add_apply, map_add] using!
    HasDerivAt.add (h φ) (h' φ)

/-- Derivatives commute with scalars. -/
theorem HasWeakLineDerivAt.smul {w : P → H} {v : H} {t e : P}
    (h : HasWeakLineDerivAt w v t e) (r : ℂ) : HasWeakLineDerivAt (r • w) (r • v) t e := fun φ => by
  simpa only [HasLineDerivAt, Pi.smul_apply, map_smul, smul_eq_mul] using!
    HasDerivAt.const_mul r (h φ)

/-- Zero is the derivative of a constant family. -/
theorem hasWeakLineDerivAt_const (u : H) (t e : P) :
    HasWeakLineDerivAt (fun _ => u) 0 t e := fun φ => by
  simpa only [HasLineDerivAt, map_zero] using hasDerivAt_const (0 : ℝ) (φ u)

/-- **The derivative of a family of finite type is one.** -/
theorem exists_hasWeakLineDerivAt (hJ : IsOpen J) (hn : n + 1 ≤ n) (e : P) {w : P → H}
    (hw : w ∈ finiteFamilies H n J) :
    ∃ w' ∈ finiteFamilies H n J, ∀ t ∈ J, HasWeakLineDerivAt w (w' t) t e := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨a, v, ha, rfl⟩ := hw
    refine ⟨_, smul_mem_finiteFamilies
      ((ha.fderiv_of_isOpen hJ hn).clm_apply (contDiffOn_const (c := e))) v, fun t ht φ => ?_⟩
    have hd : HasDerivAt (fun s : ℝ => a (t + s • e)) (fderiv ℝ a t e) 0 :=
      ((ha.differentiableOn hn0).differentiableAt (hJ.mem_nhds ht)).hasFDerivAt.hasLineDerivAt e
    simpa only [HasLineDerivAt, map_smul, smul_eq_mul] using! hd.mul_const (φ v)
  | zero => exact ⟨0, zero_mem _, fun t _ => hasWeakLineDerivAt_const 0 t e⟩
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', hxd⟩ := hx
    obtain ⟨y', hy', hyd⟩ := hy
    exact ⟨x' + y', add_mem hx' hy', fun t ht => (hxd t ht).add (hyd t ht)⟩
  | smul r x _ hx =>
    obtain ⟨x', hx', hxd⟩ := hx
    exact ⟨r • x', smul_mem _ r hx', fun t ht => (hxd t ht).smul r⟩

/-- **The product rule**: a moving linear form applied to a family of finite type. -/
theorem hasLineDerivAt_apply_family {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (hJ : IsOpen J) (hn : n ≠ 0) {φ : P → H →ₗ[ℂ] F} {φ' : H → F} {t e : P} (ht : t ∈ J)
    (hφ : ∀ v, HasLineDerivAt ℝ (fun s => φ s v) (φ' v) t e) {w : P → H}
    (hw : w ∈ finiteFamilies H n J) {v : H} (hv : HasWeakLineDerivAt w v t e) :
    HasLineDerivAt ℝ (fun s => φ s (w s)) (φ' (w t) + φ t v) t e := by
  have huni : ∀ (a b : F) (f : P → F), HasLineDerivAt ℝ f a t e → HasLineDerivAt ℝ f b t e → a = b :=
    fun a b f h h' => h.lineDeriv.symm.trans h'.lineDeriv
  have hadd : ∀ x y, φ' (x + y) = φ' x + φ' y := fun x y => huni _ _ _ (hφ _) <| by
    simpa only [HasLineDerivAt, map_add] using! HasDerivAt.add (hφ x) (hφ y)
  have hsmul : ∀ (r : ℂ) x, φ' (r • x) = r • φ' x := fun r x => huni _ _ _ (hφ _) <| by
    simpa only [HasLineDerivAt, map_smul] using! HasDerivAt.const_smul r (hφ x)
  suffices h : ∃ v', HasWeakLineDerivAt w v' t e ∧
      HasLineDerivAt ℝ (fun s => φ s (w s)) (φ' (w t) + φ t v') t e by
    obtain ⟨v', hv', h⟩ := h
    rwa [hv.unique hv']
  clear hv v
  induction hw using span_induction with
  | mem w hw =>
    obtain ⟨a, u, ha, rfl⟩ := hw
    have hd : HasDerivAt (fun s : ℝ => a (t + s • e)) (fderiv ℝ a t e) 0 :=
      ((ha.differentiableOn hn).differentiableAt (hJ.mem_nhds ht)).hasFDerivAt.hasLineDerivAt e
    refine ⟨fderiv ℝ a t e • u, fun ψ => ?_, ?_⟩
    · simpa only [HasLineDerivAt, map_smul, smul_eq_mul] using! hd.mul_const (ψ u)
    · have h := hd.smul (hφ u)
      simp only [HasLineDerivAt, map_smul, hsmul, zero_smul, add_zero] at h ⊢
      exact h
  | zero =>
    refine ⟨0, hasWeakLineDerivAt_const 0 t e, ?_⟩
    have h0 : φ' 0 = 0 := by simpa using hsmul 0 0
    simpa [HasLineDerivAt, h0] using hasDerivAt_const (0 : ℝ) (0 : F)
  | add x y _ _ hx hy =>
    obtain ⟨x', hx', hxd⟩ := hx
    obtain ⟨y', hy', hyd⟩ := hy
    refine ⟨x' + y', hx'.add hy', ?_⟩
    simp only [HasLineDerivAt, Pi.add_apply, map_add, hadd] at hxd hyd ⊢
    exact (HasDerivAt.add hxd hyd).congr_deriv (by abel)
  | smul r x _ hx =>
    obtain ⟨x', hx', hxd⟩ := hx
    refine ⟨r • x', hx'.smul r, ?_⟩
    simp only [HasLineDerivAt, Pi.smul_apply, map_smul, hsmul, ← smul_add] at hxd ⊢
    exact hxd.const_smul r

/-- Along the real line the derivative along `1` is the derivative. -/
theorem hasLineDerivAt_one_iff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}
    {f' : F} {t : ℝ} : HasLineDerivAt ℝ f f' t 1 ↔ HasDerivAt f f' t := by
  simp only [HasLineDerivAt, smul_eq_mul, mul_one]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [Function.comp_def] using
      h.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  · simpa [Function.comp_def] using
      h.scomp_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add t) (add_zero t).symm

end FarTopology.ConformalBlocks

end

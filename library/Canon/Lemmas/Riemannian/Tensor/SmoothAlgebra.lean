/-
The algebra of smooth functions on a set with unique derivatives, and its directional derivations.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.RingTheory.Derivation.Basic

/-!
# Smooth functions as an algebra with derivations

For a set `S` in a real normed space with unique derivatives, for instance an interval of times
times an open set, the functions on `S` that are smooth within `S` form a subalgebra
`TensorCalc.smoothAlgebra S` of `S → ℝ`, and every vector `v` gives the derivation
`TensorCalc.dirDeriv hS v`, the derivative within `S` in the direction `v`.  When every point of
`S` is a limit of interior points these derivations commute.
-/

open Set
open scoped ContDiff

namespace TensorCalc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}

/-- A function on `S`, extended by zero. -/
noncomputable def extendZero (f : S → ℝ) : E → ℝ := Function.extend Subtype.val f 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem extendZero_coe (f : S → ℝ) (p : S) : extendZero f (p : E) = f p :=
  Subtype.val_injective.extend_apply f 0 p

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem extendZero_of_mem (f : S → ℝ) {p : E} (hp : p ∈ S) : extendZero f p = f ⟨p, hp⟩ :=
  extendZero_coe f ⟨p, hp⟩

/-- The functions on `S` that are smooth within `S`. -/
noncomputable def smoothAlgebra (S : Set E) : Subalgebra ℝ (S → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ (extendZero f) S}
  mul_mem' {f g} hf hg := (hf.mul hg).congr fun p hp => by simp [extendZero_of_mem _ hp]
  add_mem' {f g} hf hg := (hf.add hg).congr fun p hp => by simp [extendZero_of_mem _ hp]
  algebraMap_mem' c := (contDiffOn_const (c := c)).congr fun p hp => by
    simp [extendZero_of_mem _ hp, Algebra.algebraMap_eq_smul_one]

/-- A function that is smooth within `S`, as an element of the algebra. -/
noncomputable def smoothFun (F : E → ℝ) (hF : ContDiffOn ℝ ∞ F S) : smoothAlgebra S :=
  ⟨fun p => F p, hF.congr fun _ hp => extendZero_of_mem _ hp⟩

@[simp] theorem smoothFun_apply (F : E → ℝ) (hF : ContDiffOn ℝ ∞ F S) (p : S) :
    (smoothFun F hF).1 p = F p := rfl

/-- The value at a point. -/
noncomputable def evalAt (p : S) : smoothAlgebra S →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : S => ℝ) p).comp (smoothAlgebra S).val

@[simp] theorem evalAt_apply (p : S) (f : smoothAlgebra S) : evalAt p f = f.1 p := rfl

theorem smoothAlgebra_ext {f g : smoothAlgebra S} (h : ∀ p : S, evalAt p f = evalAt p g) : f = g :=
  Subtype.ext (funext h)

theorem contDiffOn_extendZero (f : smoothAlgebra S) : ContDiffOn ℝ ∞ (extendZero f.1) S := f.2

/-- The derivative within `S` in a direction, as a function on `S`. -/
noncomputable def dirDerivFun (f : smoothAlgebra S) (v : E) (hS : UniqueDiffOn ℝ S) :
    smoothAlgebra S :=
  smoothFun (fun p => fderivWithin ℝ (extendZero f.1) S p v)
    (((contDiffOn_extendZero f).fderivWithin hS (by simp)).clm_apply contDiffOn_const)

theorem evalAt_dirDerivFun (f : smoothAlgebra S) (v : E) (hS : UniqueDiffOn ℝ S) (p : S) :
    evalAt p (dirDerivFun f v hS) = fderivWithin ℝ (extendZero f.1) S p v := rfl

/-- The derivation of the algebra given by a direction. -/
noncomputable def dirDeriv (hS : UniqueDiffOn ℝ S) (v : E) :
    Derivation ℝ (smoothAlgebra S) (smoothAlgebra S) :=
  Derivation.mk'
    { toFun := fun f => dirDerivFun f v hS
      map_add' := fun f g => smoothAlgebra_ext fun p => by
        have hd := fun h : smoothAlgebra S =>
          (contDiffOn_extendZero h).differentiableOn (by simp) p p.2
        have e : fderivWithin ℝ (extendZero (f + g).1) S p =
            fderivWithin ℝ (fun q => extendZero f.1 q + extendZero g.1 q) S p :=
          fderivWithin_congr' (fun q hq => by simp [extendZero_of_mem _ hq]) p.2
        simp only [map_add, evalAt_dirDerivFun, e, fderivWithin_fun_add (hS p p.2) (hd f) (hd g)]
        rfl
      map_smul' := fun c f => smoothAlgebra_ext fun p => by
        have hd := (contDiffOn_extendZero f).differentiableOn (by simp) p p.2
        have e : fderivWithin ℝ (extendZero (c • f).1) S p =
            fderivWithin ℝ (fun q => c • extendZero f.1 q) S p :=
          fderivWithin_congr' (fun q hq => by simp [extendZero_of_mem _ hq]) p.2
        simp only [map_smul, RingHom.id_apply, evalAt_dirDerivFun, e,
          fderivWithin_fun_const_smul (hS p p.2) hd]
        rfl }
    fun f g => smoothAlgebra_ext fun p => by
      have hd := fun h : smoothAlgebra S =>
        (contDiffOn_extendZero h).differentiableOn (by simp) p p.2
      have e : fderivWithin ℝ (extendZero (f * g).1) S p =
          fderivWithin ℝ (fun q => extendZero f.1 q * extendZero g.1 q) S p :=
        fderivWithin_congr' (fun q hq => by simp [extendZero_of_mem _ hq]) p.2
      show fderivWithin ℝ (extendZero (f * g).1) S p v =
        f.1 p * fderivWithin ℝ (extendZero g.1) S p v + g.1 p * fderivWithin ℝ (extendZero f.1) S p v
      rw [e, fderivWithin_fun_mul (hS p p.2) (hd f) (hd g)]
      simp [extendZero_coe]

theorem evalAt_dirDeriv (hS : UniqueDiffOn ℝ S) (v : E) (f : smoothAlgebra S) (p : S) :
    evalAt p (dirDeriv hS v f) = fderivWithin ℝ (extendZero f.1) S p v := rfl

/-- Directional derivatives commute. -/
theorem dirDeriv_comm (hS : UniqueDiffOn ℝ S) (hcl : S ⊆ closure (interior S)) (v w : E)
    (f : smoothAlgebra S) :
    dirDeriv hS v (dirDeriv hS w f) = dirDeriv hS w (dirDeriv hS v f) := by
  refine smoothAlgebra_ext fun p => ?_
  have hsym : IsSymmSndFDerivWithinAt ℝ (extendZero f.1) S (p : E) :=
    ((contDiffOn_extendZero f) p p.2).isSymmSndFDerivWithinAt
      (by simpa using (WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞)) hS (hcl p.2) p.2
  have e : ∀ a b : E, evalAt p (dirDeriv hS a (dirDeriv hS b f)) =
      fderivWithin ℝ (fderivWithin ℝ (extendZero f.1) S) S p a b := fun a b => by
    have h1 : fderivWithin ℝ (extendZero (dirDeriv hS b f).1) S p =
        fderivWithin ℝ (fun q => fderivWithin ℝ (extendZero f.1) S q b) S p :=
      fderivWithin_congr' (fun q hq => extendZero_of_mem (dirDeriv hS b f).1 hq) p.2
    have hd : DifferentiableWithinAt ℝ (fderivWithin ℝ (extendZero f.1) S) S p :=
      ((contDiffOn_extendZero f).fderivWithin (m := ∞) hS (by simp)).differentiableOn (by simp) p
        p.2
    rw [evalAt_dirDeriv, h1, fderivWithin_clm_apply (hS p p.2) hd (differentiableWithinAt_const b)]
    simp
  rw [e, e, hsym.eq]

end TensorCalc

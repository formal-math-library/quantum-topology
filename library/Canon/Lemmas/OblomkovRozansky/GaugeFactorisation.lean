/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FrameMinors

/-!
# Factorisations on the gauge sections

A factorisation of the potential of `𝒳_2` pulls back to every gauge section `g₁ = g₂ = 1`, as a
constant extends to a map fixed by `G` by moving it with the first frame.  The restricted space of
the closure maps to the framed configurations onto the section with upper triangular `X`.

## Main definitions

* `OblomkovRozansky.gaugeObj X Su Sx`: the pullback to a gauge section.
* `OblomkovRozansky.closureFrame n`: the map of the restricted space.
* `OblomkovRozansky.closureCover n`, `OblomkovRozansky.diagonalCover n`: the covers of the restricted
  space and of the section `Y₁ = Y₂` by the minors of the second frame.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky

open FreeTriple (matrixPart)

variable {n : ℕ}

/-- A constant extends to a map fixed by `G` that takes its value wherever the first frame is the
identity. -/
theorem exists_frameLift {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) (w : W) :
    ∃ f ∈ regularMaps (configurationSpace n 2).ring W,
      (∀ g : GL (Fin n) ℂ, (configurationSpace n 2).mapRep ρ (g, 1, 1) f = f) ∧
        ∀ x : ConfigPoint n 2, x.g 0 = 1 → f x = w := by
  refine ⟨fun x : ConfigPoint n 2 => ρ (x.g 0, 1, 1) w,
    comp_mem_regularMaps (fun x : ConfigPoint n 2 => ((x.g 0, 1, 1) :
      EquivGroup (GL (Fin n) ℂ) n 2)) (fun a ha => ?_) (hρ w),
    fun g => funext fun x => ?_, fun x hx => by
      show ρ (x.g 0, 1, 1) w = w
      rw [hx, show ((1, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2) = 1 from rfl, map_one]
      rfl⟩
  · show (fun x : ConfigPoint n 2 => a (x.g 0, 1, 1)) ∈ configRing n 2
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with ((⟨c, hc, rfl⟩ | ⟨p, rfl⟩) | ⟨p, rfl⟩) | hy
      · induction hc using Algebra.adjoin_induction with
        | mem u hu =>
          rcases hu with ⟨p, rfl⟩ | rfl
          · exact g_mem_configRing 0 p.1 p.2
          · exact detInv_mem_configRing 0
        | algebraMap c => exact Subalgebra.algebraMap_mem _ c
        | add x y _ _ hx hy => exact add_mem hx hy
        | mul x y _ _ hx hy => exact mul_mem hx hy
      · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2.1 p.2.2)
      · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) p.2 p.2)⁻¹
      · rcases hy with rfl | rfl | rfl | rfl <;> simp [← Pi.one_def]
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · show ρ (g, 1, 1) (ρ ((((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 2)⁻¹ • x : ConfigPoint n 2).g 0,
      1, 1) w) = ρ (x.g 0, 1, 1) w
    rw [← Module.End.mul_apply, ← map_mul]
    congr 2
    refine Prod.ext ?_ (Prod.ext (funext fun _ => ?_) ?_)
    · show g * (g⁻¹ * x.g 0 * (1 : GL (Fin n) ℂ)⁻¹) = x.g 0
      simp
    all_goals simp

/-- The pullback of a factorisation of the potential to a gauge section. -/
def gaugeObj (X : MixedFactorization (configurationSpace n 2) (potential n))
    {Su Sx : Finset (Root n 1)} (hu : IsNarrowClosed Su) (hx : IsWideClosed Sx) :
    MixedFactorization (gaugeSpace Su Sx hu hx)
      fun z => potential n ((gaugeMap Su Sx hu hx).toFun z) :=
  (gaugeMap Su Sx hu hx).pullbackObj X fun w => by
    obtain ⟨f, hf, hG, hw⟩ := exists_frameLift X.rational w
    exact ⟨f, hf, fun r t => hG _, fun z => hw _ z.2.1⟩

theorem isNarrowClosed_univ : IsNarrowClosed (Finset.univ : Finset (Root n 1)) :=
  fun _ _ _ _ _ => Finset.mem_univ _

theorem isWideClosed_empty : IsWideClosed (∅ : Finset (Root n 1)) :=
  fun a ha => absurd ha (Finset.notMem_empty a)

/-- The section `g₁ = g₂ = 1`, `Y₁ = Y₂`, on which the potential vanishes. -/
abbrev diagonalGauge (n : ℕ) : BorelSpace Unit unitFunctions n 1 :=
  gaugeSpace Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty

/-- The restricted space among the framed configurations. -/
def closureFrame (n : ℕ) : CopyMap (restrictedSpace n) (framedSpace n 2) where
  toFun z := ⟨closurePoint z, z.triple.v⟩
  copies _ := 0
  groupPart := (MonoidHom.fst _ _).comp (closureHom n)
  groupPart_regular _ ha := comp_closureHom_mem
    (a := fun h : EquivGroup (GL (Fin n) ℂ) n 2 => _) (fst_mem_equivGroupRing ha)
  regular a ha := by
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with ⟨b, hb, rfl⟩ | ⟨i, rfl⟩
      · exact comp_closurePoint_mem hb
      · exact triple_mem_restrictedRing (FreeTriple.vecEntry i).2
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  map_smul h z := FramedPoint.ext (closurePoint_smul h z) (FreeTriple.v_smul h z.triple)

/-- The cover of the restricted space by the minors of the second frame, whose matrices are those
of the triple. -/
abbrev closureCover (n : ℕ) : (restrictedSpace n).CoverFamily (ChartIndex n) :=
  CoverFamily.pull (closureFrame n) (frameCover 1)

/-- The inclusion of the section `g₁ = g₂ = 1`, `Y₁ = Y₂`. -/
abbrev diagonalInclusion (n : ℕ) : CopyMap (diagonalGauge n) (framedSpace n 2) :=
  sectionMap (gaugeData Finset.univ ∅ isNarrowClosed_univ isWideClosed_empty)

/-- The cover of that section by the minors of the second frame. -/
abbrev diagonalCover (n : ℕ) : (diagonalGauge n).CoverFamily (ChartIndex n) :=
  CoverFamily.pull (diagonalInclusion n) (frameCover 1)

end OblomkovRozansky

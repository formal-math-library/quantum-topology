/-
A braid of a cable acts by the maps of its homotopy class.
-/
import Canon.Lemmas.StatementNotions.Lasagna.BraidClasses
import Canon.Models.StraightBraid
import Canon.FurtherNotions.BraidMap

/-!
# Braids act by the maps of their classes

The maps of a homotopy class of braids on the values of a cable are automorphisms, and every braid
acts by the maps of its class.

## Main results

* `FurtherNotions.bijective_classMap`: the maps of a class are bijective.
* `FurtherNotions.inTheory_iff_classMap`: a braid acts by the maps of its class.
-/

open scoped Manifold DirectSum
open Metric Lasagna Set Function

namespace FurtherNotions

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {k : (Fin m → ℕ) × (Fin m → ℕ)} {R : Type w} [CommRing R] {N : ℕ}
  {A : Theory.{v} R N}

/-- A class of braids, followed by the class run backwards, acts as the identity. -/
theorem exists_classMap_comp {σ : CablePerm k}
    (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) :
    ∃ q' : Path.Homotopic.Quotient (1 : CablePerm k).conf (σ⁻¹ : CablePerm k).conf, ∀ d,
      (A.classMap T q' d).comp (A.classMap T q d) = LinearMap.id := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
  let p' := (p.symm.map (confRelabel σ⁻¹).continuous).cast
    (by rw [confRelabel_conf, mul_inv_cancel]) (confRelabel_one_conf σ⁻¹)
  refine ⟨Path.Homotopic.Quotient.mk p', fun d => ?_⟩
  have gen : ∀ (τ : CablePerm k) (_ : τ = 1) (g : Path (1 : CablePerm k).conf τ.conf),
      (∀ u a, (g u).1 a = ((p.trans p.symm) u).1 a) →
      A.classMap T (Path.Homotopic.Quotient.mk g) d = LinearMap.id := by
    rintro τ rfl g hg
    rw [show g = p.trans p.symm from Path.ext (funext fun u => Subtype.ext (funext (hg u)))]
    exact (congrArg (fun x => A.classMap T x d)
      (Path.Homotopic.Quotient.trans_symm (Path.Homotopic.Quotient.mk p))).trans
        (Theory.classMap_refl d)
  rw [← Theory.classMap_trans]
  refine gen _ (inv_mul_cancel σ) (p.trans ((p'.map (confRelabel σ).continuous).cast
    (confRelabel_one_conf σ) (confRelabel_conf σ σ⁻¹).symm)) fun u a => ?_
  simp only [Path.trans_apply]
  split_ifs
  · rfl
  · show (p.symm _).1 (σ⁻¹.onStrands (σ.onStrands a)) = _
    rw [← CablePerm.onStrands_mul, inv_mul_cancel, CablePerm.onStrands_one]

/-- The maps of a class of braids are bijective. -/
theorem bijective_classMap {σ : CablePerm k}
    (q : Path.Homotopic.Quotient (1 : CablePerm k).conf σ.conf) (d : ℤ × ℤ) :
    Bijective (A.classMap T q d) := by
  obtain ⟨q', h⟩ := exists_classMap_comp (A := A) (T := T) q
  obtain ⟨q'', h'⟩ := exists_classMap_comp (A := A) (T := T) q'
  have i : LeftInverse (A.classMap T q' d) (A.classMap T q d) := LinearMap.congr_fun (h d)
  have i' : LeftInverse (A.classMap T q'' d) (A.classMap T q' d) := LinearMap.congr_fun (h' d)
  exact ⟨i.injective, fun y => ⟨A.classMap T q' d y, i'.injective (i _)⟩⟩

/-- A braid acts by the maps of its homotopy class. -/
theorem inTheory_iff_classMap {b : CableBraid k}
    {f : ∀ d : ℤ × ℤ, A.space (cable T k) d ≃ₗ[R] A.space (cable T k) d} :
    IsBraidMap.InTheory A T b f ↔
      ∀ d, (f d).toLinearMap =
        A.classMap T (Path.Homotopic.Quotient.mk b.isBraidPath.toPath) d := by
  constructor
  · rintro ⟨⟨E, hE⟩, h⟩ d
    exact LinearMap.ext fun v => DirectSum.of_injective (β := fun p => A.space (cable T k) p) d
      ((h E hE d v).symm.trans
        (Theory.diagramValue_eq_classMap b.isBraidPath rfl hE.isBraidDiagram d v))
  · exact fun h => ⟨exists_diagram_isBraid T b, fun E hE d v =>
      (Theory.diagramValue_eq_classMap b.isBraidPath rfl hE.isBraidDiagram d v).trans
        (congrArg _ (LinearMap.congr_fun (h d) v).symm)⟩

end FurtherNotions

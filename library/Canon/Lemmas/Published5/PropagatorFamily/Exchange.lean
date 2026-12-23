/-
Boundary values of antisymmetric families under the exchange of the two points.
-/
import Canon.Lemmas.Published5.PropagatorFamily.Directions

/-!
# Exchange of the two points

A family of forms on pairs of points may change sign under the exchange of the two points.  Then its
boundary values change sign where the points are exchanged, so that they are the solid angles of the
opposite directions.

## Main results

* `Manifold3.KKT.ExtendsAs.exchange`: the boundary value with the two points exchanged.
* `Manifold3.KKT.ExtendsAs.exchange_pullSolid`: the direction with the two points exchanged.
-/

open Set Manifold Manifold3.KKT
open Manifold.PropagatorSanity (pullSolid)
open scoped ContDiff

noncomputable section

namespace Published5

/-- Three-space. -/
private abbrev E : Type := EuclideanSpace ℝ (Fin 3)

/-- The solid angle of the opposite direction. -/
theorem pullSolid_neg {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (G : P → E) (q : P) :
    pullSolid (fun q => -G q) q = -pullSolid G q := by
  refine ContinuousAlternatingMap.ext_fin_two fun a b => ?_
  have h : ∀ (L : P →L[ℝ] E) (y : E), (solidAngleForm y).compContinuousLinearMap L ![a, b] =
      solidAngleForm y ![L a, L b] := fun L y => congrArg (solidAngleForm y) (funext fun i => by
    fin_cases i <;> rfl)
  rw [pullSolid, pullSolid, fderiv_fun_neg, h, ContinuousAlternatingMap.neg_apply, h]
  exact SolidAngle.apply_neg _ _ _

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {k : ℕ} {e : E → M}
  {Ω : (q : ℝ × M × M) → TangentSpace familyModel q [⋀^Fin 2]→L[ℝ] ℝ}
  {Q : P → M × M} {dom O : Set P} {depth : Fin k → P →L[ℝ] ℝ}

/-- The boundary value, with the two points exchanged, of a family that changes sign under the
exchange. -/
theorem _root_.Manifold3.KKT.ExtendsAs.exchange {B : ℝ × P → (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ}
    (h : ExtendsAs Ω Q dom depth B) (hQ : IsPolarMap e Q dom depth O)
    (hΩ : ∀ (t : ℝ) (x y : M), x ≠ y → x ≠ e 0 → y ≠ e 0 → ∀ (s s' : ℝ) (a b a' b' : E),
      Ω (t, y, x) ![(s, b, a), (s', b', a')] = -Ω (t, x, y) ![(s, a, b), (s', a', b')]) :
    ExtendsAs Ω (Prod.swap ∘ Q) dom depth fun q => -B q := by
  obtain ⟨F, hF, hin, hf⟩ := h
  refine ⟨fun q => -F q, hF.neg, fun q hq hpos => ?_, fun i q hq h0 a b ha hb =>
    congrArg Neg.neg (hf i q hq h0 a b ha hb)⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × P) ((𝓡 3).prod (𝓡 3)) (fun w : ℝ × P => Q w.2) q :=
    (hQ.mdifferentiableAt q.2 hq hpos).comp q
      (mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd)
  have ht : HasMFDerivAt 𝓘(ℝ, ℝ × P) 𝓘(ℝ, ℝ) (fun w : ℝ × P => w.1) q
      (ContinuousLinearMap.fst ℝ ℝ P) := hasFDerivAt_fst.hasMFDerivAt
  have h₁ := (ht.prodMk hd.hasMFDerivAt).mfderiv
  have h₂ := (ht.prodMk (((hasMFDerivAt_snd (Q q.2)).comp q hd.hasMFDerivAt).prodMk
    ((hasMFDerivAt_fst (Q q.2)).comp q hd.hasMFDerivAt))).mfderiv
  obtain ⟨hne, hx, hy⟩ := hQ.mapsTo q.2 ((hQ.mem_iff q.2).1 hq).1 hpos
  have hv : ∀ v w : ℝ × E × E, Ω (q.1, (Q q.2).swap) ![(v.1, v.2.2, v.2.1), (w.1, w.2.2, w.2.1)] =
      -Ω (q.1, Q q.2) ![v, w] := fun v w => hΩ q.1 _ _ hne hx hy v.1 w.1 v.2.1 v.2.2 w.2.1 w.2.2
  refine ContinuousAlternatingMap.ext_fin_two (E := ℝ × P) fun v w => ?_
  set D := mfderiv 𝓘(ℝ, ℝ × P) familyModel (fun w : ℝ × P => (w.1, Q w.2)) q
  have hD : ∀ u : ℝ × P, (mfderiv 𝓘(ℝ, ℝ × P) familyModel
      (fun w : ℝ × P => (w.1, (Q w.2).swap)) q u : ℝ × E × E) =
        ((D u : ℝ × E × E).1, (D u : ℝ × E × E).2.2, (D u : ℝ × E × E).2.1) := fun u =>
    (congrArg (fun L : ℝ × P →L[ℝ] ℝ × E × E => L u) h₂).trans
      (congrArg (fun L : ℝ × P →L[ℝ] ℝ × E × E => ((L u).1, (L u).2.2, (L u).2.1)) h₁.symm)
  refine (congrArg (fun α : (ℝ × P) [⋀^Fin 2]→L[ℝ] ℝ => -α ![v, w]) (hin q hq hpos)).trans
    (Eq.trans (congrArg (fun u => -Ω (q.1, Q q.2) u) (funext fun i => ?_))
      ((hv (D v) (D w)).symm.trans (congrArg (Ω (q.1, (Q q.2).swap)) (funext fun i => ?_))))
  · fin_cases i <;> rfl
  · fin_cases i
    · exact (hD v).symm
    · exact (hD w).symm

/-- The direction, with the two points exchanged, of a family that changes sign under the
exchange. -/
theorem _root_.Manifold3.KKT.ExtendsAs.exchange_pullSolid {G G' : ℝ × P → E}
    (h : ExtendsAs Ω Q dom depth (pullSolid G)) (hG : ∀ q, G' q = -G q)
    (hQ : IsPolarMap e Q dom depth O)
    (hΩ : ∀ (t : ℝ) (x y : M), x ≠ y → x ≠ e 0 → y ≠ e 0 → ∀ (s s' : ℝ) (a b a' b' : E),
      Ω (t, y, x) ![(s, b, a), (s', b', a')] = -Ω (t, x, y) ![(s, a, b), (s', a', b')]) :
    ExtendsAs Ω (Prod.swap ∘ Q) dom depth (pullSolid G') := by
  rw [funext hG, funext (pullSolid_neg G)]
  exact h.exchange hQ hΩ

end Published5

/-
A span over the part of the filling spans the covering of the interior of the trace.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Lift
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.PowerSpan
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceComplement

/-!
# Spans over the trace

Over an infinite cyclic covering of the interior of the trace on which some turns round the core
of the handle end one sheet higher, the square of `t - 1` moves all classes over the part of the
filling without the disc.  So a span of that part by some classes gives one of the covering.

## Main results

* `FarTopology.CG.liftPath_end_eq_one_vadd`: one sheet along a loop of value one.
* `FarTopology.CG.exists_translateSpan_trace`: the span.
-/

open CategoryTheory AlgebraicTopology SingularHomology CyclicCovering CassonGordon
open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing Polynomial
open scoped Manifold unitInterval Polynomial

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CassonGordon (IsCocycleCover)
open Knot.CappedTube (Sphere₃)

/-- A covering of a cocycle climbs one sheet along the loops on which it is one. -/
theorem liftPath_end_eq_one_vadd {W X EP : Type} [TopologicalSpace W] [TopologicalSpace X]
    [TopologicalSpace EP] [AddAction ℤ EP] {r : C(EP, W)} (hr : IsAddQuotientCoveringMap r ℤ)
    {a : singularCochain X ℤ 1} {j : C(W, X)} {b : EP → ℤ}
    (hb : IsCocycleCover (fun e => a (singularSimplexMap 1 j e)) r b)
    (hbt : ∀ (i : ℤ) (e : EP), b (i +ᵥ e) = i + b e) {w : W} (c : Path w w)
    (hc : a (SingularSimplex.ofPath (c.map j.continuous)) = 1) (γ : C(I, EP))
    (hγ : ∀ s, r (γ s) = c s) : γ 1 = (1 : ℤ) +ᵥ γ 0 := by
  let Γ : Path (γ 0) (γ 1) := ⟨γ, rfl, rfl⟩
  have h := hb.value_add Γ
  refine hb.eq_of_eq (((hγ 1).trans (c.target.trans c.source.symm)).trans
    ((hγ 0).symm.trans (hr.map_vadd 1).symm)) ?_
  rw [hbt, ← h, add_comm (1 : ℤ)]
  refine congrArg (b (γ 0) + ·) (Eq.trans ?_ hc)
  exact congrArg a (SingularSimplex.ext_toMap fun t => by
    rw [toMap_singularSimplexMap, ContinuousMap.comp_apply,
      SingularSimplex.toMap_ofPath, SingularSimplex.toMap_ofPath]
    exact congrArg j (hγ _))

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q} {k : Fin 1 × Circle → Sphere₃}

/-- **The span of the covering of the interior of the trace.** -/
theorem exists_translateSpan_trace (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' range k))
    (hk : ∀ i t, k (i, Circle.exp t) = L i t) {EP : Type} [TopologicalSpace EP] [AddAction ℤ EP]
    {r : C(EP, ↥(traceInterior T e D))} (hr : IsAddQuotientCoveringMap r ℤ)
    (p₀ : PuncturedHandle) (t₀ : ℤ)
    (hturn : ∀ γ : C(I, EP), (∀ s, (r (γ s) : Glued (e ∘ T.circleTubeMap) handleTorus) =
      inrMap _ _ (handleTurn t₀ (s, p₀)).1) → γ 1 = (1 : ℤ) +ᵥ γ 0)
    {F : ℤ[X]} (hF : F ≠ 0) {d : ℕ}
    {c : Fin d → ((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of EP)}
    (hc : ∀ v, overHom r (traceDiscPart T e D) 2
      (aeval (shiftOver hr (traceDiscPart T e D) 2) F v) ∈ translateSpan hr c) :
    ∃ G : ℤ[X], G ≠ 0 ∧ ∀ x, aeval (shiftHom (deck hr 1) 2) G x ∈ translateSpan hr c := by
  refine ⟨F * (X - 1) ^ 2, mul_ne_zero hF (pow_ne_zero 2 (X_sub_C_ne_zero 1)), fun x => ?_⟩
  obtain ⟨v, hv⟩ := exists_sub_one_sub_one_eq_trace hQ he heb hD hk (T := T) hr.isCoveringMap
    (deck hr 1) (fun u => hr.map_vadd 1) t₀ p₀ hturn 1 x
  let t : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of EP)) →+ _ := shiftHom (deck hr 1) 2
  have hsq : aeval (shiftHom (deck hr 1) 2) ((X - 1 : ℤ[X]) ^ 2) x =
      overHom r (traceDiscPart T e D) 2 v := by
    rw [hv, map_pow, map_sub, aeval_X, map_one, pow_two]
    show t (t x - x) - (t x - x) = _
    rfl
  rw [map_mul]
  show aeval (shiftHom (deck hr 1) 2) F (aeval (shiftHom (deck hr 1) 2) ((X - 1) ^ 2) x) ∈ _
  rw [hsq, ← map_aeval_apply (s := shiftOver hr (traceDiscPart T e D) 2)
    (overHom r (traceDiscPart T e D) 2)
    (overHom_shiftOver hr (traceDiscPart T e D) 2)]
  exact hc v

end FarTopology.CG

end

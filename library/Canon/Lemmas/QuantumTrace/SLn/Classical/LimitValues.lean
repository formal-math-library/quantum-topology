/-
The values of a quantum trace at q = 1 on vertically framed knots.
-/
import Canon.Lemmas.QuantumTrace.SLn.Classical.EndExchange
import Canon.Lemmas.QuantumTrace.SLn.Classical.FaceKnotValue
import Canon.Lemmas.QuantumTrace.SLn.Classical.TightParity
import Canon.Lemmas.QuantumTrace.SLn.Classical.TightRouteValue
import Canon.Lemmas.QuantumTrace.SLn.Classical.TurnArcValue
import Canon.Lemmas.Surface.NormalCurveCores

/-!
# The classical limit of a quantum trace

At `q = 1` a quantum trace takes on a vertically framed knot over a generic loop the trace of the
monodromy along a tight loop freely homotopic to it, and `n` over a contractible one, with the
signs of the self-crossings.

## Main statement

* `Skein.classicalLimit_of_splitting`: the three clauses, given splitting homomorphisms.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

universe u v t

noncomputable section

namespace Skein

open SnakePaths FockGoncharovTorus RiseArcs

/-- **The classical limit**, given splitting homomorphisms. -/
theorem classicalLimit_of_splitting {n : ℕ} (hn : 0 < n)
    (hsplit : ∀ (S S₀ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S]
      [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
      [IsManifold (𝓡∂ 2) ∞ S₀]
      (o : Manifold.Orientation (𝓡∂ 2) S) (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
      (a b : Set S₀) (pr : S₀ → S), IsPuncturedBordered o → IsEdgeGluing o₀ o a b pr →
      ∃! θ : StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] StatedSLnSkein n o₀ ℂ ((1 : ℂˣ) ^ n),
        StatedSLnSkein.IsSplittingHom a b pr θ)
    {F : Type v} [Fintype F]
    (Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
        (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
        lam.IsSmooth (𝓡∂ 2) o →
          (StatedSLnSkein n o ℂ ((1 : ℂˣ) ^ n) →ₐ[ℂ] FockGoncharovTorus ℂ (1 : ℂˣ) lam n))
    (hTr : IsSLnQuantumTrace n 1 Tr)
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S) {E : Type t}
    (lam : Surface.IdealTriangulation S F E) (h : lam.IsSmooth (𝓡∂ 2) o)
    {α : C(AddCircle (1 : ℝ), S)} (hα : IsGenericLoop (𝓡∂ 2) α) :
    (α.Nullhomotopic ∨ ∃ β : C(AddCircle (1 : ℝ), S), α.Homotopic β ∧
      IsGenericLoop (𝓡∂ 2) β ∧ ∃ l, lam.IsTightLoop β l) ∧
    ∀ (W : FramedWeb (𝓡∂ 2) S n) (x : lam.smallVertices n → ℂˣ), W.IsVerticalKnot α →
      (∀ (β : C(AddCircle (1 : ℝ), S)) (l : List (F × Fin 3 × Bool)),
        α.Homotopic β → IsGenericLoop (𝓡∂ 2) β → lam.IsTightLoop β l →
        eval x (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
          (-1) ^ ((n - 1) * ({p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}.ncard +
              {p | ∃ a b, a ≠ b ∧ β a = p ∧ β b = p}.ncard)) *
            (lam.monodromy n x (l.map fun s => (s.1, s.2.1, some s.2.2, 0))).trace) ∧
      (α.Nullhomotopic →
        eval x (Tr S o F E lam h (StatedSLnSkein.mk o ℂ ((1 : ℂˣ) ^ n) W)) =
          (-1) ^ ((n - 1) * ({p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}.ncard + 1)) * n) := by
  classical
  have := lam.t2Space
  refine ⟨h.nullhomotopic_or_exists_isTightLoop hα, fun W x hW => ?_⟩
  have hlocal : ∀ (D : Type u) [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
      [IsManifold (𝓡∂ 2) ∞ D] (oD : Manifold.Orientation (𝓡∂ 2) D) (E₀ : Type t)
      (τ : IdealTriangulation D F E₀), τ.IsSmooth (𝓡∂ 2) oD →
      Injective (fun p : F × Fin 3 => τ.side p.1 p.2) →
        HasEndExchange n oD ℂ ((1 : ℂˣ) ^ n) (IsTransverseArc (D := D)) ∧
          ∀ y : τ.smallVertices n → ℂˣ, HasTurnValue n oD ℂ τ y :=
    fun D _ _ _ oD E₀ τ hτ hsep => ⟨hasEndExchange_isTransverseArc hτ hsep,
      fun y => hasTurnValue_of_exchange hτ hsep y (hasEndExchange_isTransverseArc hτ hsep)⟩
  have hM : IsPairing lam.IsMate := ⟨IsMate.symm, fun hh => hh.1, IsMate.unique⟩
  obtain ⟨lab, hlab, hwords⟩ := lam.exists_isSideLabel_crossingWord
  -- the route of a tight loop
  have hne : ∀ {L : List (PlacedStep F)} {l : List (F × Fin 3 × Bool)},
      L.map Prod.fst = l.map (fun s => (s.1, s.2.1, exitSide s.2.1 s.2.2)) →
      ∀ s ∈ L, s.1.2.1 ≠ s.1.2.2 := by
    intro L l hL s hs
    obtain ⟨⟨g, a, left⟩, -, hga⟩ := List.mem_map.1 (hL ▸ List.mem_map_of_mem (f := Prod.fst) hs)
    rw [← hga]
    exact (by decide : ∀ (a : Fin 3) (left : Bool), a ≠ exitSide a left) a left
  by_cases hw : ∃ e, ¬ lam.IsBoundaryEdge e ∧ (lam.edgeSet e ∩
      connectedComponentIn ((𝓡∂ 2).interior S) (α ((0 : ℝ) : AddCircle (1 : ℝ)))).Nonempty
  · obtain ⟨yF, hy, γ, m, t, f, a, b, y, L, hlift, hhom, hLmap, hchain, hnd, hval⟩ :=
      exists_eval_mk_verticalKnot_eq_routeValue hn hsplit hlocal Tr hTr o lam h hα hW hw x
    have hL : L ≠ [] := fun hL => by
      rw [hL, List.map_nil, steps] at hLmap
      have := congrArg List.length hLmap
      simp only [List.length_nil, List.length_map, List.length_range] at this
      exact hlift.pos.ne this
    have hentry : entryWord lab L = (steps m f a b).map fun s => lab (entry s) := by
      rw [← hLmap, List.map_map]
      rfl
    refine ⟨fun β l hαβ hβ hl => ?_, fun hnull => ?_⟩
    · obtain ⟨L₁, t₁, f₁, a₁, b₁, y₁, hlift₁, -, hsteps₁, hchain₁, hnd₁, hentry₁, -, hval₁⟩ :=
        h.exists_tightRoute hβ hl x yF hy
      have hL₁ : L₁ ≠ [] := fun e => hl.1 (List.map_eq_nil_iff.1 (e ▸ hsteps₁).symm)
      have hconj := (hwords hlift).1 hlift₁
        (hhom.trans (AddCircle.loopHomotopic_of_homotopic hαβ))
      rw [hval, routeValue_eq_of_isConj yF hM hlab hL hchain hnd hL₁ hchain₁ hnd₁
        (hne hsteps₁) (by rw [hentry, hentry₁]; exact hconj), hval₁, signPow_natCast,
        ← mul_assoc, ← pow_add, mul_add]
    · obtain ⟨c, hc⟩ := hnull
      have h1 := (hwords hlift).2.1 c (hhom.trans (AddCircle.loopHomotopic_of_homotopic hc))
      rw [hval, routeValue_eq_of_word_eq_one yF hM hlab hL hchain hnd (by rwa [hentry]),
        ← mul_assoc, ← signPow_add, ← signPow_natCast, Nat.cast_add]
      simp
  · -- the curve lies in a face
    obtain ⟨-, -, hintα, -⟩ := hW.exists_heights
    have hoff : ∀ (s : ℝ) e, α (s : AddCircle (1 : ℝ)) ∉ lam.edgeSet e :=
      forall_notMem_edgeSet_of_component (γ := fun s : ℝ => α (s : AddCircle (1 : ℝ)))
        (α.continuous.comp (AddCircle.continuous_mk' 1)) hintα hw
    refine ⟨fun β l hαβ hβ hl => absurd ?_ (h.not_nullhomotopic_of_isTightLoop hβ hl), fun _ => ?_⟩
    · obtain ⟨z, hz⟩ := exists_nullHomotopy_of_forall_notMem_edgeSet (lam := lam)
        (γ := fun s : ℝ => α (s : AddCircle (1 : ℝ)))
        (α.continuous.comp (AddCircle.continuous_mk' 1)) (fun s => by simp) hoff
      exact ⟨z, hαβ.symm.trans
        (AddCircle.homotopic_of_loopHomotopic (β := ContinuousMap.const _ z) hz)⟩
    · rw [eval_mk_verticalKnot_of_forall_notMem_edgeSet hn hsplit hlocal Tr hTr o lam h hα hW
        hoff x, ← signPow_natCast, Nat.cast_add]
      simp

end Skein

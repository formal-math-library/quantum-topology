/-
Graph claspers with their annuli along the meridians of the top surface of an identity cobordism.
-/
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Exists
import Canon.Lemmas.Supplements.LMOFunctor.ProductCollar

/-!
# Top meridians count as bottom colours

In the product `F_g × [-1, 1]` the meridian `α_j` of the top surface can be pushed down to the bottom
surface. So a graph clasper with its annuli along meridians of the top surface is a topological
realisation of its diagram, but with the colours of the bottom handles.

## Main results

* `Supplements.exists_isTopologicalRealisation_topMeridian`
-/

open Set Clasper FiniteTypeFoundations FurtherTheory
open Supplements.ProductCollar

noncomputable section

namespace Supplements

/-- **Top meridians count as bottom colours**: in the identity cobordism of `g` a graph clasper that
realises a given diagram with the colours `k⁻` of bottom handles also has its annuli along the
meridians `α_k` of the top surface. -/
theorem exists_isTopologicalRealisation_topMeridian {g n m : ℕ}
    {D : Jacobi.Diagram (Fin n) (Fin m)} (hD : D.LegsOnVertices) (k : Fin m → Fin g) :
    ∃ (P : (Cobordism.identity g).InteriorPiece)
      (C : GraphClasper P.space.orientation (∅ : Set P.space.carrier)),
      IsTopologicalRealisation D (fun l => .inr (k l)) P C ∧
      IsThickening D (fun l t => modelTop g g ⟨meridianPoint (k l) t, meridianPoint_mem (k l) t⟩)
        P C := by
  have hD' := legsOnVertices_oppositeOrder hD
  obtain ⟨P, C, node, leaf, ends, χ, d, h0, hat, he, hdi, hd, hpush, htube⟩ :=
    exists_isThickening_of_collar (M := Cobordism.identity g) (isOpenEmbedding_productCollar g)
      (oppositeOrder D) (fun l => .inr (k l)) hD'
  obtain ⟨c, e, hc, hc0, hei, hem, hce⟩ := exists_collar_top_eq_bottom g hdi hd
  -- the same annuli in the second collar
  have hpush' : ∀ l, IsPushOff P c (e l)
      (fun t => modelTop g g ⟨meridianPoint (k l) (-t), meridianPoint_mem (k l) (-t)⟩)
      (χ (.inl (leaf l))) := fun l t => by
    refine ⟨(hpush l t).1.trans (hce l (k l) ⟨_, meridianPoint_mem (k l) (-t)⟩ ?_).symm,
      fun r hr => ?_⟩
    · have hn : ‖((1 / 16 : ℝ) : ℂ) * Complex.exp ((-t : ℝ) * Complex.I)‖ = 1 / 16 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real]
        norm_num
      show coreDistSq g (k l) (meridianPoint (k l) (-t)) = _
      rw [← Unfolding.bottomPoint_circle]
      exact Unfolding.coreDistSq_bottomPoint (by rw [hn]; norm_num) (by rw [hn]; norm_num)
    · obtain ⟨q, hq, h⟩ := htube l (k l) rfl t r hr
      exact ⟨(_, _), ⟨mem_univ _, mem_singleton _⟩, (hce l (k l) q hq).trans h.symm⟩
  refine ⟨P, C, ?_, ?_⟩
  · obtain ⟨-, h0, node, leaf, ends, χ, c, d, hat, he, hc, hc0, hdi, hd, hpush⟩ :=
      isThickening_oppositeOrder_iff.1 ⟨hD', h0, node, leaf, ends, χ, productCollar g, d, hat, he,
        isOpenEmbedding_productCollar g, productCollar_zero, hdi, hd, hpush⟩
    exact ⟨node, ends, χ, hD, h0, hat, leaf, c, d, he, hc, hc0, hdi, hd, by simpa using hpush⟩
  · have h := isThickening_oppositeOrder_iff.1
      ⟨hD', h0, node, leaf, ends, χ, c, e, hat, he, hc, hc0, hei, hem, hpush'⟩
    simpa using h

end Supplements

end

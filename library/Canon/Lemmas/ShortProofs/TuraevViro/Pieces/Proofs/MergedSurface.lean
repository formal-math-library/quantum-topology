/-
The bent surface of a merged disjoint union of triangulations with full ends.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.BendSum
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SumOfTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.EndPoints
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.Proofs.MergedSum

/-!
# The surface of a merged disjoint union

On the bent bordism, the key of a vertex that tells whether an incoming vertex comes up to it is
the key of the labels zero on the outgoing and one on the incoming circles.  So a triangulated
surface of the merged disjoint union is the disjoint union of surfaces of the parts, merged by
these keys.

## Main results

* `ShortProofs.TuraevViro.circleKey_endLabel`: the key on the bent bordism.
* `ShortProofs.TuraevViro.exists_mergedSum_surfaces`: the union of the surfaces.
-/

open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

open Set Function BordismB DefectTQFT
open _root_.TuraevViro SurfaceTriangulation

/-- The union of two triangulations in other names of the three. -/
theorem IsSumTriangulation.congr {X X₁ X₂ : Type*} [TopologicalSpace X] [TopologicalSpace X₁]
    [TopologicalSpace X₂] {T T' : TriangulationB X} {T₁ T₁' : TriangulationB X₁}
    {T₂ T₂' : TriangulationB X₂} {e : X₁ ⊕ X₂ ≃ₜ X}
    {f : Fin T₁.numVertices → Fin T.numVertices} {g : Fin T₂.numVertices → Fin T.numVertices}
    (h : IsSumTriangulation T T₁ T₂ e f g) (hT : T' = T) (h₁ : T₁' = T₁) (h₂ : T₂' = T₂) :
    IsSumTriangulation T' T₁' T₂' e
      (fun x => Fin.cast (congrArg TriangulationB.numVertices hT).symm
        (f (Fin.cast (congrArg TriangulationB.numVertices h₁) x)))
      (fun y => Fin.cast (congrArg TriangulationB.numVertices hT).symm
        (g (Fin.cast (congrArg TriangulationB.numVertices h₂) y))) := by
  subst hT h₁ h₂
  exact h

variable {M N : ClosedOrientedManifold 1} {W : BordismB M N} {T₀ : TriangulationB M.carrier}
  {T₁ : TriangulationB N.carrier} {reversed : Bool} {ι : Type}
  {p : ι → (N.sum M.reverse).carrier} {T : SurfaceTriangulation reversed W.bendIn p}
  {A : FullEndsTriangulation W T₀ T₁}

/-- **The key on a bent bordism**: whether an incoming vertex comes up to a vertex is the key of
the labels zero on the outgoing and one on the incoming circles. -/
theorem circleKey_endLabel (hT : T.triangulation = A.T) (x : Fin T.triangulation.numVertices) :
    circleKey T endLabel x =
      incomingKey A (Fin.cast (congrArg TriangulationB.numVertices hT) x) := by
  classical
  have hle : ∀ c, circleLabel T endLabel c ≤ 1 := fun c => by
    unfold circleLabel
    split_ifs with h
    · generalize h.choose = y
      rcases y with y | y <;> simp [endLabel]
    · exact Nat.zero_le _
  by_cases h : ∃ v, A.ι₀ v ≤ Fin.cast (congrArg TriangulationB.numVertices hT) x
  · rw [incomingKey, if_pos h]
    obtain ⟨v, hv⟩ := h
    obtain ⟨y, hy⟩ := exists_isCirclePoint_ι₀ hT v
    refine le_antisymm (Finset.sup_le fun c _ => hle c) ?_
    refine le_of_eq_of_le (circleLabel_of_isCirclePoint endLabel hy).symm
      (Finset.le_sup (f := circleLabel T endLabel) (Finset.mem_Iic.2 ?_))
    exact Fin.le_def.2 (Fin.le_def.1 hv)
  · rw [incomingKey, if_neg h]
    refine Nat.le_zero.1 (Finset.sup_le fun c hc => ?_)
    by_contra hne
    obtain ⟨y, hy⟩ :=
      exists_isCirclePoint_of_circleLabel_ne_zero (T := T) endLabel fun h0 => hne h0.le
    rcases y with y | y
    · exact hne (circleLabel_of_isCirclePoint endLabel hy).le
    · obtain ⟨v, hv⟩ := mem_range_of_isCirclePoint_incoming hT hy
      exact h ⟨v, hv.trans_le (Fin.le_def.2 (Fin.le_def.1 ((Finset.mem_Iic (a := x)).1 hc)))⟩

variable {M' N' : ClosedOrientedManifold 1} {W' : BordismB M' N'}
  {T₀' : TriangulationB M'.carrier} {T₁' : TriangulationB N'.carrier} {ι' ι'' : Type}
  {p' : ι' → (N'.sum M'.reverse).carrier}
  {p'' : ι'' → ((N.sum N').sum (M.sum M').reverse).carrier} {j₁ : ι → ι''} {j₂ : ι' → ι''}
  {T' : SurfaceTriangulation reversed W'.bendIn p'}
  {B : FullEndsTriangulation W' T₀' T₁'}

/-- **The surfaces of a merged disjoint union**: there is a merged disjoint union of two
triangulations with full ends whose every triangulated surface, with the markers of the parts, is
the disjoint union of their surfaces merged by the keys of the labels of the ends. -/
theorem exists_mergedSum_surfaces (hA : ∀ a b, A.ι₁ a < A.ι₀ b) (hB : ∀ a b, B.ι₁ a < B.ι₀ b)
    (hT : T.triangulation = A.T) (hT' : T'.triangulation = B.T)
    (hj : Bijective (Sum.elim j₁ j₂)) (hp₁ : ∀ a, p'' (j₁ a) = Sum.map Sum.inl Sum.inl (p a))
    (hp₂ : ∀ b, p'' (j₂ b) = Sum.map Sum.inr Sum.inr (p' b)) :
    ∃ C : FullEndsTriangulation (W.sum W') (T₀.sum T₀') (T₁.sum T₁'),
      (∀ a b, C.ι₁ a < C.ι₀ b) ∧
        ∀ U : SurfaceTriangulation reversed (W.sum W').bendIn p'', U.triangulation = C.T →
          ∃ (i₁ : Fin T.triangulation.numVertices → Fin U.triangulation.numVertices)
            (i₂ : Fin T'.triangulation.numVertices → Fin U.triangulation.numVertices),
            IsSumSurface U T T' (Diffeomorph.refl (𝓡∂ 2) (W.carrier ⊕ W'.carrier) ∞) i₁ i₂
              j₁ j₂ ∧
              ∀ x y, i₁ x < i₂ y ↔ circleKey T endLabel x ≤ circleKey T' endLabel y := by
  obtain ⟨C, f, g, h, -, -, -, -, hord, hC⟩ := exists_mergedSum A B hA hB
  refine ⟨C, hC, fun U hU => ?_⟩
  refine ⟨_, _, isSumSurface_of_isSumTriangulation (S := (W.sum W').bendIn) (S₁ := W.bendIn)
    (S₂ := W'.bendIn) (T := U) (T₁ := T) (T₂ := T')
    (q := Diffeomorph.refl (𝓡∂ 2) (W.carrier ⊕ W'.carrier) ∞) (h.congr hU hT hT')
    (fun x => Manifold.Orientation.preservesAt_id _ x) hj
    (fun a => ((congrArg (fun y => (W.sum W').bendIn.outCollar (⟨0, le_rfl⟩, y)) (hp₁ a)).trans
      (outCollar_bendIn_sum_left W W' _ (p a))).symm)
    (fun b => ((congrArg (fun y => (W.sum W').bendIn.outCollar (⟨0, le_rfl⟩, y)) (hp₂ b)).trans
      (outCollar_bendIn_sum_right W W' _ (p' b))).symm),
    fun x y => ?_⟩
  rw [circleKey_endLabel hT, circleKey_endLabel hT', ← hord]
  exact Iff.rfl

end ShortProofs.TuraevViro

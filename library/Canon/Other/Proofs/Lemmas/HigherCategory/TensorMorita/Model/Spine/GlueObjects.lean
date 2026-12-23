import Canon.Other.Proofs.HigherCategory.SegalSpace.Basic
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Spine.GlueMorita
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Spine.TailExists

/-!
# Diagrams glue along a point

Two diagrams of the Morita 3-category, one ending at the point where the other, on two points,
starts, are the restrictions of a diagram with one more point, on the nose. On simplices: a diagram
on `[a]` and an edge starting at its last vertex come from a diagram on `[a + 1]`.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2; Rezk, *A
model for the homotopy theory of homotopy theory*, Section 4.
-/

noncomputable section

open CategoryTheory Simplicial

namespace Canon

universe w

variable {k : Type w} [Field k] {I : Type} [Preorder I]

/-- A diagram ending at a point and one on two points starting there glue. -/
theorem Collage.exists_glue {B : Collage k (WithTop I)} (hB : B.IsMoritaDiagram)
    {K : Collage k (WithTop PUnit.{1})} (hK : K.IsMoritaDiagram)
    (h : K.restrict (OrderHom.const PUnit.{1} ((PUnit.unit : PUnit.{1}) : WithTop PUnit)) =
      B.lastPoint) :
    ∃ G : Collage k (WithTop (WithTop I)), G.IsMoritaDiagram ∧
      G.restrict (Tail.oldPoints I) = B ∧ G.restrict (Tail.lastPoints I) = K := by
  obtain ⟨D, hD⟩ : ∃ D : EndDatum B.lastPoint, HEq D (EndDatum.ofCollage K) := by
    rw [← h]
    exact ⟨_, HEq.rfl⟩
  obtain ⟨T⟩ := nonempty_tail (D := D) hB
  have e : T.glue.restrict (Tail.lastPoints I) = K :=
    EndDatum.ext_ofCollage h.symm ((heq_of_eq T.ofCollage_glue).trans hD)
  exact ⟨T.glue, T.isMoritaDiagram_glue hB (e.symm ▸ hK), T.glue_restrict_old, e⟩

/-- The vertices of `[n]`, the last one as a top element. -/
def topLast (n : ℕ) : Fin (n + 1) →o WithTop (Fin n) where
  toFun i := Fin.lastCases (⊤ : WithTop (Fin n)) (fun j ↦ (j : WithTop (Fin n))) i
  monotone' i j h := by
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact absurd h (not_le.2 (Fin.castSucc_lt_last j))
      | cast i => simpa using h

@[simp]
theorem topLast_last (n : ℕ) : topLast n (Fin.last n) = ⊤ :=
  Fin.lastCases_last (motive := fun _ ↦ WithTop (Fin n))

@[simp]
theorem topLast_castSucc (n : ℕ) (i : Fin n) :
    topLast n i.castSucc = ((i : Fin n) : WithTop (Fin n)) :=
  Fin.lastCases_castSucc (motive := fun _ ↦ WithTop (Fin n)) _

/-- The inverse renaming of the vertices. -/
def ofTopLast (n : ℕ) : WithTop (Fin n) →o Fin (n + 1) where
  toFun
    | none => Fin.last n
    | some i => i.castSucc
  monotone' i j h := match i, j, h with
    | _, none, _ => Fin.le_last _
    | some _, some _, h => Fin.castSucc_le_castSucc_iff.2 (WithTop.coe_le_coe.1 h)
    | none, some j, h => absurd h (WithTop.not_top_le_coe j)

theorem ofTopLast_topLast (n : ℕ) (i : Fin (n + 1)) : ofTopLast n (topLast n i) = i := by
  induction i using Fin.lastCases with
  | last => rw [topLast_last]; rfl
  | cast i => rw [topLast_castSucc]; rfl

/-- The two vertices of `[1]`, the last one as a top element. -/
def edgePoints : Fin 2 →o WithTop PUnit.{1} where
  toFun
    | 0 => ((PUnit.unit : PUnit.{1}) : WithTop PUnit)
    | 1 => ⊤
  monotone' i j h := by
    fin_cases i <;> fin_cases j
    exacts [le_rfl, le_top, absurd h (by decide), le_rfl]

/-- The inverse renaming of the two vertices. -/
def ofEdgePoints : WithTop PUnit.{1} →o Fin 2 where
  toFun
    | none => 1
    | some _ => 0
  monotone' i j h := match i, j, h with
    | _, none, _ => Fin.le_last _
    | some _, some _, _ => le_rfl
    | none, some j, h => absurd h (WithTop.not_top_le_coe j)

theorem ofEdgePoints_edgePoints (i : Fin 2) : ofEdgePoints (edgePoints i) = i := by
  fin_cases i <;> rfl

/-- A diagram on `[a]` and an edge starting at its last vertex come from a diagram on `[a + 1]`. -/
theorem CollageData.exists_glue {a : ℕ} {x : CollageData k ⦋a⦌} (hx : x.IsMoritaDiagram)
    {y : CollageData k ⦋1⦌} (hy : y.IsMoritaDiagram)
    (h : x.pullback (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)) =
      y.pullback (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) :
    ∃ z : CollageData k ⦋a + 1⦌, z.IsMoritaDiagram ∧
      z.pullback (SimplicialSpace.frontIncl a 1) = x ∧
        z.pullback (SimplicialSpace.backIncl a 1) = y := by
  let B : Collage k (WithTop (Fin a)) := x.restrict (ofTopLast a)
  let K : Collage k (WithTop PUnit.{1}) := y.restrict ofEdgePoints
  have h' : K.restrict (OrderHom.const PUnit.{1} ((PUnit.unit : PUnit.{1}) : WithTop PUnit)) =
      B.lastPoint :=
    (congrArg (fun B : CollageData k ⦋0⦌ ↦
      B.restrict (OrderHom.const PUnit.{1} (0 : Fin 1))) h).symm
  obtain ⟨G, hG, hGB, hGK⟩ := Collage.exists_glue (hx.restrict _ _) (hy.restrict _ _) h'
  let ψ : Fin (a + 2) →o WithTop (WithTop (Fin a)) :=
    (topLast a).withTopMap.comp (topLast (a + 1))
  refine ⟨G.restrict ψ, hG.restrict _ _, ?_, ?_⟩
  · have e : ψ.comp (SimplicialSpace.frontIncl a 1).toOrderHom =
        (Tail.oldPoints (Fin a)).comp (topLast a) := by
      ext i : 2
      change (topLast a).withTopMap (topLast (a + 1) i.castSucc) = _
      rw [topLast_castSucc]
      rfl
    refine (congrArg G.restrict e).trans ?_
    change (G.restrict (Tail.oldPoints (Fin a))).restrict (topLast a) = x
    rw [hGB]
    exact congrArg x.restrict (show (ofTopLast a).comp (topLast a) = OrderHom.id from
      OrderHom.ext _ _ (funext (ofTopLast_topLast a)))
  · have e : ψ.comp (SimplicialSpace.backIncl a 1).toOrderHom =
        (Tail.lastPoints (Fin a)).comp edgePoints := by
      ext i : 2
      fin_cases i
      · change (topLast a).withTopMap (topLast (a + 1) (Fin.last a).castSucc) = _
        rw [topLast_castSucc]
        exact congrArg WithTop.some (topLast_last a)
      · change (topLast a).withTopMap (topLast (a + 1) (Fin.last (a + 1))) = _
        rw [topLast_last]
        rfl
    refine (congrArg G.restrict e).trans ?_
    change (G.restrict (Tail.lastPoints (Fin a))).restrict edgePoints = y
    rw [hGK]
    exact congrArg y.restrict (show ofEdgePoints.comp edgePoints = OrderHom.id from
      OrderHom.ext _ _ (funext ofEdgePoints_edgePoints))

end Canon

end

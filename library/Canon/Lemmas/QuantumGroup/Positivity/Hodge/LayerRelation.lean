/-
The relation of the line layer modulo exact forms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.LayerFrame
import Canon.Lemmas.QuantumGroup.Positivity.Geometry.LayerLines
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.WordModel

/-!
# The relation of the line layer

On the projective bundle of the line layer the tautological line lies in the span of the orthogonal
lines of the layer, whose classes are the roots shifted by the classes of the levels `0` of the
targets.  So the product of `h - root` over all roots is exact.

* `HodgeRiemann.Configuration.IsValidWith.classMap_layerRelation_mem_exactIdeal`: the relation.
-/

open Finset
open scoped InnerProductSpace

noncomputable section

namespace HodgeRiemann.Configuration.IsValidWith

open ChartAtlas ChartAtlas.ProjectiveFrame

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] {c : Configuration X V} {k : ℕ}
  {arr : Fin k → c.Arrow}

/-- **The relation of the line layer is exact.** -/
theorem classMap_layerRelation_mem_exactIdeal [Nonempty c.PickIndex] (h : c.IsValidWith arr)
    (hn : c.IsNested) (ha : ∀ a, (arr a).IsNested) :
    classMap (layerClasses (h.layerFrame hn ha) arr (h.valid.nodeClasses hn))
        (layerClasses_mem (h.valid.nodeClasses_mem hn)) (c.layerRelation arr) ∈
      (h.layerFrame hn ha).step.exactIdeal := by
  classical
  set F := h.layerFrame hn ha
  set φ := classMap (layerClasses F arr (h.valid.nodeClasses hn))
    (layerClasses_mem (h.valid.nodeClasses_mem hn)) with hφ
  let e := rootNumbering c arr
  have hspan : ∀ (p : c.PickIndex × Fin (Fintype.card (c.Entry arr) + 1))
      (w : Fin (c.nodeDim + Fintype.card (c.Entry arr)) → ℂ),
      F.tautological.toLineField.vec p w ∈ Submodule.span ℂ
        (Set.range fun i => ((h.layerLine hn ha (e i)).pullback F).vec p w) := fun p w => by
    refine Submodule.span_mono ?_ (?_ : (F.tautological.toLineField.vec p w) ∈
      Submodule.span ℂ (Set.range fun o => (h.layerLine hn ha o).vec p.1 (baseProj _ _ w)))
    · rintro _ ⟨o, rfl⟩
      exact ⟨e.symm o, by simp [LineField.pullback]⟩
    · show WithLp.toLp 2 (F.combine p.1 (baseProj _ _ w) (pivotCoeff p.2 w)) ∈ _
      rw [combine_apply, WithLp.toLp_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [WithLp.toLp_smul]
      exact Submodule.smul_mem _ _ (h.layerVec_mem_span_layerLine hn ha p.1 _ (e i))
  obtain ⟨η, hη, hηd⟩ := F.tautological.toLineField.exists_isGlobal_extD_eq_prod_curvature_sub
    (fun i => (h.layerLine hn ha (e i)).pullback F)
    (fun p w i j hij => h.inner_layerLine_eq_zero hn ha (fun he => hij (e.injective he)) p.1 _)
    hspan
  have hfac : c.layerRelation arr = ∏ i, (MvPolynomial.X (Sum.inr (Sum.inr ())) -
      (e i).elim 0 (c.rootClass arr)) := by
    rw [e.prod_comp (fun o => MvPolynomial.X (Sum.inr (Sum.inr ())) -
      o.elim 0 (c.rootClass arr)), Fintype.prod_option, layerRelation, Option.elim_none, sub_zero]
    rfl
  rw [hfac, map_prod]
  refine prod_mem_exactIdeal ⟨η, hη, hηd.trans ?_⟩
  congr 2
  funext i
  have hw : ∀ o : Option (Fin c.numNodes), (φ (c.nodeClass o) : _ → _ → Form _) =
      pullbackBase c.nodeDim (Fintype.card (c.Entry arr))
        (o.elim 0 fun r => (h.valid.nodeLine hn r).curvature) := fun o => by
    rw [hφ, classMap_nodeClass]
    rcases o with _ | s
    · exact (map_zero _).symm
    · rfl
  rw [map_sub, Subalgebra.coe_sub, LineField.curvature_pullback,
    LineFamily.curvature_toLineField, curvature_tautological, h.curvature_layerLine hn ha]
  have hX : (φ (MvPolynomial.X (Sum.inr (Sum.inr ()))) : _ → _ → Form _) = F.lineClass -
      ∑ a, pullbackBase c.nodeDim (Fintype.card (c.Entry arr))
        (((arr a).tgt 0).elim 0 fun r => (h.valid.nodeLine hn r).curvature) := classMap_X _
  rw [hX, map_add, map_sum]
  rcases e i with _ | x
  · simp
  · simp only [Option.elim_some, rootClass, map_sub, Subalgebra.coe_sub, hw]
    abel

end HodgeRiemann.Configuration.IsValidWith

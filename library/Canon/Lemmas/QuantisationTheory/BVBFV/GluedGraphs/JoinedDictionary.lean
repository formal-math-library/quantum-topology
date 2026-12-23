/-
The forms of a joined graph are fibre integrals of those of the pieces.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingValues
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontPoints

/-!
# The factors of a joined graph over both pieces

For the forms made from those of the pieces, the product of the factors of a joined graph at
configurations in both pieces is that of the factors away from the seam with the fibre integrals
of the crossings; the factors of the pieces are these forms with the crossings open.

## Main results

* `QuantisationTheory.BVBFV.pieceHom_openedIndices`: the crossings open.
* `QuantisationTheory.BVBFV.crossValue_mul_wedgeValue_crossedHom`: **the crossings integrated.**
* `QuantisationTheory.BVBFV.degree_crossedHom`, `QuantisationTheory.BVBFV.degree_pieceHom`,
  `QuantisationTheory.BVBFV.crossDegree_eq`: the degrees.
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}
  {ι : Type} {V : Interaction n P.M ι} {V₁ : Interaction n P₁.M ι} {V₂ : Interaction n P₂.M ι}
  {K K₁ K₂ : ℕ} {τ : Fin K → V.Monomial}
  {l : List ((joinedData c₁ c₂ Gl chi chiDual eta).variables ι).Point}
  {τ₁ : Fin K₁ → V₁.Monomial} {a : List (c₁.gaugeData.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (c₂.gaugeData.variables ι).Point} {k : ℕ}
  {S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l τ₁ a τ₂ c}
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)
  {x₁ : Fin K₁ → P₁.M} {y₁ : Fin (boundaryCount c₁.gaugeData a) → P₁.N} {x₂ : Fin K₂ → P₂.M}
  {y₂ : Fin (boundaryCount c₂.gaugeData c) → P₂.N}

/-- The degrees of the forms of the joined graph. -/
theorem degree_crossedHom (x : Fin K → P.M)
    (z : Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → P.N)
    (i : GraphSlot V (joinedData c₁ c₂ Gl chi chiDual eta) τ l ⊕ Fin l.length) :
    ((crossedHom S D x z i).1 : ℤ) = (crossedFactor S D i).1.1 := by
  rcases i with z | p <;> rfl

/-- The degrees of the forms of the pieces. -/
theorem degree_pieceHom (s : Fin k → Gl.S) (i : JoinedItem D) :
    ((pieceHom Gl D x₁ y₁ x₂ y₂ s i).1 : ℤ) = (pieceFactor S D i).1.1 := by
  rcases i with z | z <;> rfl

/-- The degree of what replaces a crossing. -/
theorem crossDegree_eq (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree c₂.gaugeData (c.get j.1).1 +
        variableFormDegree c₁.gaugeData (a.get j'.1).1 = n) (r : Fin k) :
    (crossDegree D r : ℤ) =
      (seamCrossing S D r).first.1 + (seamCrossing S D r).second.1 - n := by
  have h₁ : graphFst D (seamInsertion false D.1.1 a τ₁ r) =
      behindJoin false D.1.1 a τ₁ (Sum.inl (D.end₁ r)) := by
    rw [graphFst, frontGraph_seam, D.apply_inr₁]
  have h₂ : graphSnd D (seamInsertion true D.1.1 c τ₂ r) =
      behindJoin true D.1.1 c τ₂ (Sum.inl (D.end₂ r)) := by
    rw [graphSnd, frontGraph_seam, D.apply_inr₂]
  have h₂' : ∀ h, D.end₂ r = Sum.inl h → graphSnd D (behindInsertion true D.1.1 c τ₂ h) =
      Sum.inl (seamInsertion true D.1.1 c τ₂ r) := fun h e => by
    rw [graphSnd, frontGraph_behind, ← e, seamPairings_apply_end₂]
    rfl
  rcases e₂ : D.end₂ r with h | j <;> rcases e₁ : D.end₁ r with g | j'
  all_goals
    simp only [seamCrossing, pieceFactor, crossSlotSnd, crossSlotFst, crossDegree, Sum.elim_inl,
      Sum.elim_inr, slotData, slotDegree, e₁, e₂, h₁]
  · rw [h₂' h e₂]
    simp [behindJoin, insertionDegree]
  · rw [h₂' h e₂]
    simp [behindJoin, insertionDegree, get_behindPosition, -List.get_eq_getElem]
  · rw [h₂, e₂]
    simp [behindJoin, insertionDegree, get_behindPosition, -List.get_eq_getElem]
  · rw [h₂, e₂]
    have := hLL r j j' e₂ e₁
    simp [behindJoin, insertionDegree, get_behindPosition, -List.get_eq_getElem]
    omega

/-- The forms of the first piece as forms at its configuration with the seam points in front. -/
theorem pieceHom_inl (s : Fin k → Gl.S)
    (w : GraphSlot V₁ c₁.gaugeData τ₁ (frontRef false D.1.1 a)) :
    pieceHom Gl D x₁ y₁ x₂ y₂ s (Sum.inl w) =
      (slotHom (graphFst D) x₁ (frontPoints false D.1.1 a Gl.seam₁ s y₁) w).comp
        (frontVector false D.1.1 a ((powerDeriv Gl.seam₁ s).comp (ContinuousLinearMap.snd ℝ _ _))
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) :=
  rfl

/-- The forms of the second piece as forms at its configuration with the seam points in front. -/
theorem pieceHom_inr (s : Fin k → Gl.S)
    (w : GraphSlot V₂ c₂.gaugeData τ₂ (frontRef true D.1.1 c)) :
    pieceHom Gl D x₁ y₁ x₂ y₂ s (Sum.inr w) =
      (slotHom (graphSnd D) x₂ (frontPoints true D.1.1 c Gl.seam₂ s y₂) w).comp
        (frontVector true D.1.1 c ((powerDeriv Gl.seam₂ s).comp (ContinuousLinearMap.snd ℝ _ _))
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) :=
  rfl

/-- The forms of the pieces at a seam point are those of the crossing. -/
theorem map_pieceHom_crossSlots (s : Fin k → Gl.S) (r : Fin k) :
    [pieceHom Gl D x₁ y₁ x₂ y₂ s (Sum.inr (crossSlotSnd D r)),
      pieceHom Gl D x₁ y₁ x₂ y₂ s (Sum.inl (crossSlotFst D r))] =
      (crossForms Gl D x₁ y₁ x₂ y₂ r (s r)).map
        (·.comp ((ContinuousLinearMap.id ℝ _).prodMap (ContinuousLinearMap.proj r))) := by
  have hb₁ : ∀ j : ResidualPosition a, CompositeIndex.block?
      ((frontRef false D.1.1 a).get (behindPosition false D.1.1 a j.1)).1 = none := fun j => by
    rw [get_behindPosition]; exact j.2
  have hb₂ : ∀ j : ResidualPosition c, CompositeIndex.block?
      ((frontRef true D.1.1 c).get (behindPosition true D.1.1 c j.1)).1 = none := fun j => by
    rw [get_behindPosition]; exact j.2
  refine congrArg₂ (fun A B => [A, B]) ?_ ?_
  · rw [pieceHom_inr]
    rcases e₂ : D.end₂ r with h | j <;>
      simp only [crossSlotSnd, e₂, Sum.elim_inl, Sum.elim_inr]
    · have hP : graphSnd D (behindInsertion true D.1.1 c τ₂ h) =
          Sum.inl (seamInsertion true D.1.1 c τ₂ r) := by
        rw [graphSnd, frontGraph_behind, ← e₂, seamPairings_apply_end₂]
        rfl
      rw [slotHom_edge hP, edgeForm_comp, point_behindInsertion, point_seamInsertion,
        pointDeriv_behindInsertion, pointDeriv_seamInsertion, seamTangentSnd_eq]
      rfl
    · have hP : graphSnd D (seamInsertion true D.1.1 c τ₂ r) =
          Sum.inr (behindPosition true D.1.1 c j.1) := by
        rw [graphSnd, frontGraph_seam, D.apply_inr₂, e₂]
        rfl
      rw [slotHom_leaf hP (hb₂ j), point_seamInsertion,
        residualForm_congr (get_behindPosition true D.1.1 c j.1)]
      rw [homForm_comp_comp, pointDeriv_seamInsertion, seamTangentSnd_eq]
      rfl
  · rw [pieceHom_inl]
    have hP : graphFst D (seamInsertion false D.1.1 a τ₁ r) =
        behindJoin false D.1.1 a τ₁ (Sum.inl (D.end₁ r)) := by
      rw [graphFst, frontGraph_seam, D.apply_inr₁]
    rcases e₁ : D.end₁ r with g | j <;> rw [e₁] at hP <;> simp only [crossSlotFst]
    · rw [slotHom_edge (h' := behindInsertion false D.1.1 a τ₁ g) hP, edgeForm_comp,
        point_behindInsertion, point_seamInsertion, pointDeriv_behindInsertion,
        pointDeriv_seamInsertion, seamTangentFst_eq]
      rfl
    · rw [slotHom_leaf (a := behindPosition false D.1.1 a j.1) hP (hb₁ j), point_seamInsertion,
        residualForm_congr (get_behindPosition false D.1.1 a j.1)]
      rw [homForm_comp_comp, pointDeriv_seamInsertion, seamTangentFst_eq]
      rfl

variable {Gl c₁ c₂}
  {z : Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → P.N}
  {T : ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
      ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c) →L[ℝ]
        ConfigurationVector n K (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l)}

/-- A factor of the first piece away from the seam is that of the joined graph. -/
theorem pieceHom_behind_fst (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hx₁ : ∀ v, x₁ v ∉ range (seamPointFst Gl)) (hy₁ : ∀ b, y₁ b ∉ range Gl.seam₁)
    (hz₁ : ∀ b, Gl.outer (z (S.boundary (Sum.inl b))) = Sum.inl (y₁ b))
    (hT : IsGluedTangent Gl S x₁ x₂ z T) (s : Fin k → Gl.S)
    (w : GraphSlot V₁ c₁.gaugeData τ₁ a)
    (hf : ∀ g, w = Sum.inr g →
      HalfEdge.hasFactor (graphFst D) (behindInsertion false D.1.1 a τ₁ g)) :
    pieceHom Gl D x₁ y₁ x₂ y₂ s (Sum.inl (behindSlot false D.1.1 a τ₁ w)) =
      ((crossedHom S D (splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j)))
          fun j => Gl.fold (Sum.inr (x₂ j))) z (Sum.inl (slotEquiv S (Sum.inl w)))).comp T).comp
        (ContinuousLinearMap.fst ℝ _ (PowerVector n k)) := by
  rw [pieceHom_inl]
  rcases w with (v | b) | g
  · refine Eq.trans ?_ (congrArg (fun p => ((HomForm.comp
      (⟨V.coeffDegree (τ (S.bulk (Sum.inl v))), V.coeff (τ (S.bulk (Sum.inl v))) p⟩ :
        HomForm (PointVector n)) (bulkProjection n (S.bulk (Sum.inl v)))).comp T).comp
          (ContinuousLinearMap.fst ℝ _ (PowerVector n k))) (splitFamily_inl S.bulk _ _ v)).symm
    have e : (bulkProjection n (S.bulk (Sum.inl v))).comp T = (foldTangentFst Gl (x₁ v)).comp
        ((bulkProjection n v).comp (ContinuousLinearMap.fst ℝ _ _)) :=
      ContinuousLinearMap.ext fun u => hT.bulk_fst u v
    rw [homForm_comp_comp _ _ T, e,
      show behindSlot false D.1.1 a τ₁ (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inl v) from rfl,
      slotHom_bulk]
    exact congrArg (fun f : HomForm (PointVector n) => f.comp ((bulkProjection n v).comp
      ((ContinuousLinearMap.fst ℝ (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
        (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))).comp
          (ContinuousLinearMap.fst ℝ _ (PowerVector n k)))))
        (h.coeff_fst v (x₁ v) (hx₁ v)).symm
  · rw [slotHom_behind_boundary]
    show _ = HomForm.comp (HomForm.comp
      (slotHom _ _ z (Sum.inl (Sum.inr (S.boundary (Sum.inl b))))) T) _
    rw [slotHom_boundary, h.field_fst b _ _ (hz₁ b), homForm_comp_comp, homForm_comp_comp]
    exact congrArg (HomForm.comp (boundaryForm ((boundaryPositions c₁.gaugeData a).get b) (y₁ b)))
      (show (boundaryProjection n b).comp ((ContinuousLinearMap.fst ℝ
          (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
          (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))).comp
            (ContinuousLinearMap.fst ℝ _ (PowerVector n k))) =
        (show SeamVector n →L[ℝ] SeamVector n from
          mfderiv (𝓡 n) (𝓡 n) Gl.outer (z (S.boundary (Sum.inl b)))).comp
            ((boundaryProjection n (S.boundary (Sum.inl b))).comp
              (T.comp (ContinuousLinearMap.fst ℝ _ (PowerVector n k)))) from
        ContinuousLinearMap.ext fun u => (hT.boundary_fst u.1 b).symm)
  · rcases e : D.1.2.1 (Sum.inl (Sum.inl g)) with x | r
    swap
    · have hF : g.field = Sum.inr (D.1.1 r) :=
        (congrArg endField (eq_end₁_of_apply D e)).trans (D.field_end₁ r)
      have := hf g rfl
      simp [HalfEdge.hasFactor, graphFst, frontGraph_behind, e, behindJoin,
        field_behindInsertion, hF] at this
    have hP : graphFst D (behindInsertion false D.1.1 a τ₁ g) =
        x.map (behindInsertion false D.1.1 a τ₁)
          (fun j => behindPosition false D.1.1 a j.1) := by
      rw [graphFst, frontGraph_behind, e]
      rfl
    have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inl g)) =
        x.map (fun g' => S.halfEdgeEquiv (Sum.inl g')) (fun j => S.posFst j.1) := by
      have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inl g))) = _ :=
        joinedPairing_fst S D (Sum.inl g)
      rw [pairingGraph, e', e]
      rcases x with x | x <;> rfl
    show HomForm.comp (slotHom _ _ _ (Sum.inr _)) _ =
      HomForm.comp (HomForm.comp (slotHom _ _ z (Sum.inr (S.halfEdgeEquiv (Sum.inl g)))) T) _
    rcases x with g' | j
    · rw [slotHom_edge hP, slotHom_edge hQ, edgeForm_comp, edgeForm_comp,
        point_behindInsertion, point_behindInsertion, pointDeriv_behindInsertion,
        pointDeriv_behindInsertion, point_halfEdgeEquiv_fst Gl c₁ c₂ hz₁,
        point_halfEdgeEquiv_fst Gl c₁ c₂ hz₁, pointDeriv_halfEdgeEquiv_fst Gl c₁ c₂ hT hz₁,
        pointDeriv_halfEdgeEquiv_fst Gl c₁ c₂ hT hz₁]
      exact (congrArg (fun f : HomForm (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
          ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c)) =>
          f.comp (ContinuousLinearMap.fst ℝ _ (PowerVector n k)))
        (propagatorAt_fold_fst hJ
          ((g.pointDeriv y₁).comp (ContinuousLinearMap.fst ℝ
            (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
            (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))))
          ((g'.pointDeriv y₁).comp (ContinuousLinearMap.fst ℝ
            (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
            (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))))
          (point_notMem_seam_fst Gl c₁ hx₁ hy₁ g)
          (point_notMem_seam_fst Gl c₁ hx₁ hy₁ g'))).symm
    · rw [slotHom_leaf (a := behindPosition false D.1.1 a j.1) hP
          (by rw [get_behindPosition]; exact j.2),
        slotHom_leaf (a := S.posFst j.1) hQ ((S.block_position (Sum.inl j.1)).trans j.2),
        point_behindInsertion, residualForm_congr (get_behindPosition false D.1.1 a j.1),
        point_halfEdgeEquiv_fst Gl c₁ c₂ hz₁]
      rw [homForm_comp_comp, homForm_comp_comp _ _ T, pointDeriv_behindInsertion,
        pointDeriv_halfEdgeEquiv_fst Gl c₁ c₂ hT hz₁,
        ← residualForm_posFst h hJ hfst j (point_notMem_seam_fst Gl c₁ hx₁ hy₁ g)]
      rfl

/-- A factor of the second piece away from the seam is that of the joined graph. -/
theorem pieceHom_behind_snd (h : IsGluedSplit Gl S) (hsnd : S.resSnd = Sum.inr)
    (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hx₂ : ∀ v, x₂ v ∉ range (seamPointSnd Gl)) (hy₂ : ∀ b, y₂ b ∉ range Gl.seam₂)
    (hz₂ : ∀ b, Gl.outer (z (S.boundary (Sum.inr b))) = Sum.inr (y₂ b))
    (hT : IsGluedTangent Gl S x₁ x₂ z T) (s : Fin k → Gl.S)
    (w : GraphSlot V₂ c₂.gaugeData τ₂ c)
    (hx : ∀ g, w = Sum.inr g → (D.1.2.2 (Sum.inl (Sum.inl g))).isLeft) :
    pieceHom Gl D x₁ y₁ x₂ y₂ s (Sum.inr (behindSlot true D.1.1 c τ₂ w)) =
      ((crossedHom S D (splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j)))
          fun j => Gl.fold (Sum.inr (x₂ j))) z (Sum.inl (slotEquiv S (Sum.inr w)))).comp T).comp
        (ContinuousLinearMap.fst ℝ _ (PowerVector n k)) := by
  rw [pieceHom_inr]
  rcases w with (v | b) | g
  · refine Eq.trans ?_ (congrArg (fun p => ((HomForm.comp
      (⟨V.coeffDegree (τ (S.bulk (Sum.inr v))), V.coeff (τ (S.bulk (Sum.inr v))) p⟩ :
        HomForm (PointVector n)) (bulkProjection n (S.bulk (Sum.inr v)))).comp T).comp
          (ContinuousLinearMap.fst ℝ _ (PowerVector n k))) (splitFamily_inr S.bulk _ _ v)).symm
    have e : (bulkProjection n (S.bulk (Sum.inr v))).comp T = (foldTangentSnd Gl (x₂ v)).comp
        ((bulkProjection n v).comp (ContinuousLinearMap.snd ℝ _ _)) :=
      ContinuousLinearMap.ext fun u => hT.bulk_snd u v
    rw [homForm_comp_comp _ _ T, e,
      show behindSlot true D.1.1 c τ₂ (Sum.inl (Sum.inl v)) = Sum.inl (Sum.inl v) from rfl,
      slotHom_bulk]
    exact congrArg (fun f : HomForm (PointVector n) => f.comp ((bulkProjection n v).comp
      ((ContinuousLinearMap.snd ℝ (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
        (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))).comp
          (ContinuousLinearMap.fst ℝ _ (PowerVector n k)))))
        (h.coeff_snd v (x₂ v) (hx₂ v)).symm
  · rw [slotHom_behind_boundary]
    show _ = HomForm.comp (HomForm.comp
      (slotHom _ _ z (Sum.inl (Sum.inr (S.boundary (Sum.inr b))))) T) _
    rw [slotHom_boundary, h.field_snd b _ _ (hz₂ b), homForm_comp_comp, homForm_comp_comp]
    exact congrArg (HomForm.comp (boundaryForm ((boundaryPositions c₂.gaugeData c).get b) (y₂ b)))
      (show (boundaryProjection n b).comp ((ContinuousLinearMap.snd ℝ
          (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
          (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))).comp
            (ContinuousLinearMap.fst ℝ _ (PowerVector n k))) =
        (show SeamVector n →L[ℝ] SeamVector n from
          mfderiv (𝓡 n) (𝓡 n) Gl.outer (z (S.boundary (Sum.inr b)))).comp
            ((boundaryProjection n (S.boundary (Sum.inr b))).comp
              (T.comp (ContinuousLinearMap.fst ℝ _ (PowerVector n k)))) from
        ContinuousLinearMap.ext fun u => (hT.boundary_snd u.1 b).symm)
  · rcases e : D.1.2.2 (Sum.inl (Sum.inl g)) with x | r
    swap
    · have := hx g rfl
      simp [e] at this
    have hP : graphSnd D (behindInsertion true D.1.1 c τ₂ g) =
        x.map (behindInsertion true D.1.1 c τ₂)
          (fun j => behindPosition true D.1.1 c j.1) := by
      rw [graphSnd, frontGraph_behind, e]
      rfl
    have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inr g)) =
        x.map (fun g' => S.halfEdgeEquiv (Sum.inr g')) (fun j => S.posSnd j.1) := by
      have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr g))) = _ :=
        joinedPairing_snd S D (Sum.inl g)
      rw [pairingGraph, e', e]
      rcases x with x | x <;> rfl
    show HomForm.comp (slotHom _ _ _ (Sum.inr _)) _ =
      HomForm.comp (HomForm.comp (slotHom _ _ z (Sum.inr (S.halfEdgeEquiv (Sum.inr g)))) T) _
    rcases x with g' | j
    · rw [slotHom_edge hP, slotHom_edge hQ, edgeForm_comp, edgeForm_comp,
        point_behindInsertion, point_behindInsertion, pointDeriv_behindInsertion,
        pointDeriv_behindInsertion, point_halfEdgeEquiv_snd Gl c₁ c₂ hz₂,
        point_halfEdgeEquiv_snd Gl c₁ c₂ hz₂, pointDeriv_halfEdgeEquiv_snd Gl c₁ c₂ hT hz₂,
        pointDeriv_halfEdgeEquiv_snd Gl c₁ c₂ hT hz₂]
      exact (congrArg (fun f : HomForm (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
          ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c)) =>
          f.comp (ContinuousLinearMap.fst ℝ _ (PowerVector n k)))
        (propagatorAt_fold_snd hJ
          ((g.pointDeriv y₂).comp (ContinuousLinearMap.snd ℝ
            (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
            (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))))
          ((g'.pointDeriv y₂).comp (ContinuousLinearMap.snd ℝ
            (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
            (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c))))
          (point_notMem_seam_snd Gl c₂ hx₂ hy₂ g)
          (point_notMem_seam_snd Gl c₂ hx₂ hy₂ g'))).symm
    · rw [slotHom_leaf (a := behindPosition true D.1.1 c j.1) hP
          (by rw [get_behindPosition]; exact j.2),
        slotHom_leaf (a := S.posSnd j.1) hQ ((S.block_position (Sum.inr j.1)).trans j.2),
        point_behindInsertion, residualForm_congr (get_behindPosition true D.1.1 c j.1),
        point_halfEdgeEquiv_snd Gl c₁ c₂ hz₂]
      rw [homForm_comp_comp, homForm_comp_comp _ _ T, pointDeriv_behindInsertion,
        pointDeriv_halfEdgeEquiv_snd Gl c₁ c₂ hT hz₂,
        ← residualForm_posSnd h hJ hsnd j (point_notMem_seam_snd Gl c₂ hx₂ hy₂ g)]
      rfl

/-- **The factors of the pieces with the crossings open.** -/
theorem pieceHom_openedIndices (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl)
    (hsnd : S.resSnd = Sum.inr) (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hx₁ : ∀ v, x₁ v ∉ range (seamPointFst Gl)) (hy₁ : ∀ b, y₁ b ∉ range Gl.seam₁)
    (hx₂ : ∀ v, x₂ v ∉ range (seamPointSnd Gl)) (hy₂ : ∀ b, y₂ b ∉ range Gl.seam₂)
    (hz₁ : ∀ b, Gl.outer (z (S.boundary (Sum.inl b))) = Sum.inl (y₁ b))
    (hz₂ : ∀ b, Gl.outer (z (S.boundary (Sum.inr b))) = Sum.inr (y₂ b))
    (hT : IsGluedTangent Gl S x₁ x₂ z T) (s : Fin k → Gl.S) :
    (openedIndices D).map (pieceHom Gl D x₁ y₁ x₂ y₂ s) =
      ((uncrossedIndices S D).map fun i => ((crossedHom S D
        (splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j)))
          fun j => Gl.fold (Sum.inr (x₂ j))) z i).comp T).comp
            (ContinuousLinearMap.fst ℝ _ (PowerVector n k))) ++
        crossingForms fun r => crossForms Gl D x₁ y₁ x₂ y₂ r (s r) := by
  simp only [openedIndices, uncrossedIndices, List.map_append, List.map_map, List.map_flatMap,
    crossingForms]
  refine congrArg₂ _ (congrArg₂ _ (List.map_congr_left fun w hw => ?_)
    (List.map_congr_left fun w hw => ?_)) (List.flatMap_congr fun r _ => ?_)
  · refine pieceHom_behind_fst D h hfst hJ hx₁ hy₁ hz₁ hT s w fun g e => ?_
    subst e
    simp [uncrossedFst, List.mem_filter] at hw
    exact hw.2
  · refine pieceHom_behind_snd D h hsnd hJ hx₂ hy₂ hz₂ hT s w fun g e => ?_
    subst e
    simp [uncrossedSnd, List.mem_filter] at hw
    exact hw.2.2
  · exact map_pieceHom_crossSlots Gl c₁ c₂ D s r

/-- Products equal step by step are equal. -/
theorem prod_mul_wedgeValue_flatMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α : Type*} (L : List α) (F : α → List (HomForm E)) (g : α → HomForm E) (u v : α → ℝ)
    (hstep : ∀ r ∈ L, ∀ (pre post : List (HomForm E)) (N : ℕ) (w : Fin N → E),
      u r * wedgeValue (pre ++ F r ++ post) w = v r * wedgeValue (pre ++ g r :: post) w) :
    ∀ (pre : List (HomForm E)) {N : ℕ} (w : Fin N → E),
      (L.map u).prod * wedgeValue (pre ++ L.flatMap F) w =
        (L.map v).prod * wedgeValue (pre ++ L.map g) w := by
  induction L with
  | nil => simp
  | cons r L ih =>
    intro pre N w
    have h₁ := ih (fun x hx => hstep x (List.mem_cons_of_mem r hx)) (pre ++ F r) w
    have h₂ := hstep r List.mem_cons_self pre (L.map g) N w
    simp only [List.map_cons, List.prod_cons, List.flatMap_cons, ← List.append_assoc]
    rw [mul_assoc, h₁, mul_left_comm, h₂]
    ring

/-- The constant form is the unit of the product. -/
theorem wedgeValue_unitForm_behind {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (post : List (HomForm E)) :
    ∀ (pre : List (HomForm E)) {N : ℕ} (w : Fin N → E),
      wedgeValue (pre ++ unitForm E :: post) w = wedgeValue (pre ++ post) w
  | [], N, w => by
    by_cases hN : degreeSum post = N
    · subst hN
      rw [List.nil_append, List.nil_append,
        wedgeValue_cons_wedgeForm (unitForm E) post rfl (Nat.zero_add _)]
      refine (Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _).trans ?_
      rw [wedgeForm_apply]
      exact one_mul _
    · rw [wedgeValue_of_degreeSum_ne (by simpa [degreeSum, unitForm] using hN),
        wedgeValue_of_degreeSum_ne (l := [] ++ post) hN]
  | b :: pre, N, w => by
    refine (wedgeValue_cons_congr b ?_ (c := 1) (fun M u => ?_) w).trans (one_mul _)
    · simp [degreeSum_append, degreeSum, unitForm]
    · rw [one_mul]
      exact wedgeValue_unitForm_behind post pre u

/-- **One crossing integrated.** -/
theorem crossValue_mul_wedgeValue_merged (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl)
    (hsnd : S.resSnd = Sum.inr) (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hx₁ : ∀ v, x₁ v ∉ range (seamPointFst Gl)) (hy₁ : ∀ b, y₁ b ∉ range Gl.seam₁)
    (hx₂ : ∀ v, x₂ v ∉ range (seamPointSnd Gl)) (hy₂ : ∀ b, y₂ b ∉ range Gl.seam₂)
    (hz₁ : ∀ b, Gl.outer (z (S.boundary (Sum.inl b))) = Sum.inl (y₁ b))
    (hz₂ : ∀ b, Gl.outer (z (S.boundary (Sum.inr b))) = Sum.inr (y₂ b))
    (hT : IsGluedTangent Gl S x₁ x₂ z T) (r : Fin k)
    (pre post : List (HomForm (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
      ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c)))) (N : ℕ) (w : Fin N → _) :
    crossValue Gl D r * wedgeValue (pre ++ (mergedIndices S D r).map (fun i => (crossedHom S D
        (splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j)))
          fun j => Gl.fold (Sum.inr (x₂ j))) z i).comp T) ++ post) w =
      crossSign D r * wedgeValue (pre ++
        (⟨crossDegree D r, seamFibre Gl.seamOrientation (crossDegree D r)
          fun s => crossForms Gl D x₁ y₁ x₂ y₂ r s⟩ : HomForm _) :: post) w := by
  rcases e₂ : D.end₂ r with g₂ | j <;> rcases e₁ : D.end₁ r with g | j'
  · have hx := point_notMem_seam_snd Gl c₂ hx₂ hy₂ g₂
    have hy := point_notMem_seam_fst Gl c₁ hx₁ hy₁ g
    have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inr g₂)) =
        Sum.inl (S.halfEdgeEquiv (Sum.inl g)) := by
      have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr g₂))) = _ :=
        joinedPairing_snd S D (Sum.inl g₂)
      rw [pairingGraph, e', ← e₂, seamPairings_apply_end₂, Sum.elim_inr, e₁]
      rfl
    rw [seamFibre_crossForms_edges Gl D e₂ e₁ hx hy]
    simp only [crossValue, crossSign, mergedIndices, e₂, e₁, one_mul, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append]
    refine congrArg (fun f => wedgeValue (pre ++ f :: post) w) ?_
    show HomForm.comp (slotHom _ _ z (Sum.inr _)) T = _
    rw [slotHom_edge hQ, edgeForm_comp, point_halfEdgeEquiv_fst Gl c₁ c₂ hz₁,
      point_halfEdgeEquiv_snd Gl c₁ c₂ hz₂,
      pointDeriv_halfEdgeEquiv_fst Gl c₁ c₂ hT hz₁, pointDeriv_halfEdgeEquiv_snd Gl c₁ c₂ hT hz₂]
    exact propagatorAt_fold_cross hJ _ _ hx hy
  · obtain ⟨i, r', v, hv⟩ := exists_get_end₁ D e₁
    have hx := point_notMem_seam_snd Gl c₂ hx₂ hy₂ g₂
    have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inr g₂)) =
        Sum.inr (S.posFst j'.1) := by
      have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr g₂))) = _ :=
        joinedPairing_snd S D (Sum.inl g₂)
      rw [pairingGraph, e', ← e₂, seamPairings_apply_end₂, Sum.elim_inr, e₁]
      rfl
    rw [seamFibre_crossForms_leafA Gl D e₂ e₁ hv hx]
    simp only [crossValue, crossSign, mergedIndices, e₂, e₁, one_mul, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append]
    rw [hv, show variableFormDegree c₁.gaugeData (Sum.inl (true, i, r') :
      CompositeIndex ι c₁.gaugeData.Res) = c₁.gaugeData.deg r' from rfl, ← wedgeValue_smul]
    refine congrArg (fun f => wedgeValue (pre ++ f :: post) w) ?_
    show HomForm.comp (slotHom _ _ z (Sum.inr _)) T = _
    rw [slotHom_leaf hQ ((S.block_position (Sum.inl j'.1)).trans j'.2),
      point_halfEdgeEquiv_snd Gl c₁ c₂ hz₂]
    rw [homForm_comp_comp, pointDeriv_halfEdgeEquiv_snd Gl c₁ c₂ hT hz₂, smul_comm]
    exact congrArg (fun f : HomForm (PointVector n) => f.comp ((g₂.pointDeriv y₂).comp
      (ContinuousLinearMap.snd ℝ (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
        (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c)))))
        (residualForm_posFst_cross h hJ hfst hv hx)
  · obtain ⟨i, r', v, hv⟩ := exists_get_end₂ D e₂
    have hy := point_notMem_seam_fst Gl c₁ hx₁ hy₁ g
    have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inl g)) =
        Sum.inr (S.posSnd j.1) := by
      have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inl g))) = _ :=
        joinedPairing_fst S D (Sum.inl g)
      rw [pairingGraph, e', ← e₁, seamPairings_apply_end₁, Sum.elim_inr, e₂]
      rfl
    rw [seamFibre_crossForms_leafB Gl D e₂ e₁ hv hy]
    simp only [crossValue, crossSign, mergedIndices, e₂, e₁, one_mul, List.map_cons, List.map_nil,
      List.append_assoc, List.singleton_append]
    refine congrArg (fun f => wedgeValue (pre ++ f :: post) w) ?_
    show HomForm.comp (slotHom _ _ z (Sum.inr _)) T = _
    rw [slotHom_leaf hQ ((S.block_position (Sum.inr j.1)).trans j.2),
      point_halfEdgeEquiv_fst Gl c₁ c₂ hz₁]
    rw [homForm_comp_comp, pointDeriv_halfEdgeEquiv_fst Gl c₁ c₂ hT hz₁]
    exact congrArg (fun f : HomForm (PointVector n) => f.comp ((g.pointDeriv y₁).comp
      (ContinuousLinearMap.fst ℝ (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a))
        (ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c)))))
        (residualForm_posSnd_cross h hJ hsnd hv hy)
  · rw [seamFibre_crossForms_residual Gl D e₂ e₁, wedgeValue_smul]
    simp only [crossSign, mergedIndices, e₂, e₁, one_mul, List.map_cons, List.map_nil]
    refine congrArg (crossValue Gl D r * ·) ?_
    rw [List.append_assoc, List.cons_append, List.cons_append, List.nil_append]
    show wedgeValue (pre ++ unitForm _ :: unitForm _ :: post) w =
      wedgeValue (pre ++ unitForm _ :: post) w
    rw [wedgeValue_unitForm_behind]

/-- **The crossings integrated.** -/
theorem crossValue_mul_wedgeValue_crossedHom (h : IsGluedSplit Gl S) (hfst : S.resFst = Sum.inl)
    (hsnd : S.resSnd = Sum.inr) (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)
    (hx₁ : ∀ v, x₁ v ∉ range (seamPointFst Gl)) (hy₁ : ∀ b, y₁ b ∉ range Gl.seam₁)
    (hx₂ : ∀ v, x₂ v ∉ range (seamPointSnd Gl)) (hy₂ : ∀ b, y₂ b ∉ range Gl.seam₂)
    (hz₁ : ∀ b, Gl.outer (z (S.boundary (Sum.inl b))) = Sum.inl (y₁ b))
    (hz₂ : ∀ b, Gl.outer (z (S.boundary (Sum.inr b))) = Sum.inr (y₂ b))
    (hT : IsGluedTangent Gl S x₁ x₂ z T) {N : ℕ}
    (w : Fin N → ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
      ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c)) :
    (∏ r, crossValue Gl D r) * wedgeValue ((joinedIndices S D).map fun i => (crossedHom S D
        (splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j)))
          fun j => Gl.fold (Sum.inr (x₂ j))) z i).comp T) w =
      (∏ r, crossSign D r) * wedgeValue
        (((uncrossedIndices S D).map fun i => (crossedHom S D
          (splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j)))
            fun j => Gl.fold (Sum.inr (x₂ j))) z i).comp T) ++
          List.ofFn fun r => (⟨crossDegree D r, seamFibre Gl.seamOrientation (crossDegree D r)
            fun s => crossForms Gl D x₁ y₁ x₂ y₂ r s⟩ :
              HomForm (ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
                ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c)))) w := by
  simp only [joinedIndices, List.map_append, List.map_flatMap, List.ofFn_eq_map,
    Fin.prod_univ_def]
  exact prod_mul_wedgeValue_flatMap (List.finRange k) _ _ _ _
    (fun r _ => crossValue_mul_wedgeValue_merged D h hfst hsnd hJ hx₁ hy₁ hx₂ hy₂ hz₁ hz₂ hT r) _ w

end QuantisationTheory.BVBFV

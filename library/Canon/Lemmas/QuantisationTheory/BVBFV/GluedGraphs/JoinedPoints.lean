/-
The points and residual forms of a joined graph over configurations in both pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Parametrix.BoundaryShift
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedForms

/-!
# Points of a joined graph in both pieces

Over configurations in both pieces an insertion of a joined graph lies over that of its piece, and
its vectors are those there, folded.  The forms of the residual variables there are those of the
pieces, and on the other piece the representatives carried across the seam.

## Main results

* `QuantisationTheory.BVBFV.pointDeriv_halfEdgeEquiv_fst`, `pointDeriv_halfEdgeEquiv_snd`
* `QuantisationTheory.BVBFV.residualForm_posFst`, `residualForm_posSnd`
* `QuantisationTheory.BVBFV.residualForm_posFst_cross`, `residualForm_posSnd_cross`
-/

open Function Set
open scoped Manifold ContDiff
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The form of an edge on other vectors. -/
theorem edgeForm_comp {n : ℕ} {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
    [IsManifold (𝓡 n) ∞ N] {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {K : ℕ}
    {τ : Fin K → V.Monomial} {l : List (G.variables ι).Point} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (h h' : HalfEdge V G τ l) (x : Fin K → M)
    (y : Fin (boundaryCount G l) → N)
    (L : E →L[ℝ] ConfigurationVector n K (boundaryCount G l)) :
    (h.edgeForm x y h').comp L = propagatorAt G.eta (h.point x y, h'.point x y)
      ((h.pointDeriv y).comp L) ((h'.pointDeriv y).comp L) :=
  rfl

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (Gl : BoundaryGluing P₁ P₂ P)

/-- The differential of the seam in the first piece through its boundary. -/
theorem seamTangentFst_eq (s : Gl.S) :
    seamTangentFst Gl s =
      (show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (Gl.seam₁ s)).comp
          (show SeamVector n →L[ℝ] SeamVector n from mfderiv (𝓡 n) (𝓡 n) Gl.seam₁ s) :=
  mfderiv_comp s (P₁.smooth_incl.mdifferentiableAt (by simp))
    (Gl.seam₁_spec.1.mdifferentiableAt (by simp))

/-- The differential of the seam in the second piece through its boundary. -/
theorem seamTangentSnd_eq (s : Gl.S) :
    seamTangentSnd Gl s =
      (show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (Gl.seam₂ s)).comp
          (show SeamVector n →L[ℝ] SeamVector n from mfderiv (𝓡 n) (𝓡 n) Gl.seam₂ s) :=
  mfderiv_comp s (P₂.smooth_incl.mdifferentiableAt (by simp))
    (Gl.seam₂_spec.1.mdifferentiableAt (by simp))

/-- The differential of the boundary inclusion over the boundary of the first piece. -/
theorem mfderiv_incl_of_outer_inl {z : P.N} {y : P₁.N} (h : Gl.outer z = Sum.inl y) :
    (show SeamVector n →L[ℝ] PointVector n from mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z) =
      (foldTangentFst Gl (P₁.incl y)).comp
        ((show SeamVector n →L[ℝ] PointVector n from mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl y).comp
          (show SeamVector n →L[ℝ] SeamVector n from mfderiv (𝓡 n) (𝓡 n) Gl.outer z)) := by
  have hm := Gl.contMDiff_fold.comp (P₁.smooth_incl.sumMap P₂.smooth_incl)
  have e₁ : mfderiv (𝓡 n) (𝓡∂ (n + 1)) ((Gl.fold ∘ Sum.inl) ∘ P₁.incl) y =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Gl.fold ∘ Sum.map P₁.incl P₂.incl) (Sum.inl y) := by
    rw [show (Gl.fold ∘ Sum.inl) ∘ P₁.incl = (Gl.fold ∘ Sum.map P₁.incl P₂.incl) ∘ Sum.inl from rfl,
      mfderiv_comp y (hm.mdifferentiableAt (by simp))
        ((ContMDiff.inl (I := 𝓡 n) (n := ∞)).mdifferentiableAt (by simp)),
      mfderiv_sumInl (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (p := Sum.inl y)]
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [mfderiv_comp y (Gl.contMDiff_fold_inl.mdifferentiableAt (by simp))
    (P₁.smooth_incl.mdifferentiableAt (by simp))] at e₁
  rw [show P.incl = (Gl.fold ∘ Sum.map P₁.incl P₂.incl) ∘ Gl.outer from
      funext Gl.outer_spec.2.2.2.1,
    mfderiv_comp z (hm.mdifferentiableAt (by simp)) (Gl.outer_spec.1.mdifferentiableAt (by simp)),
    h, ← e₁]
  rfl

/-- The differential of the boundary inclusion over the boundary of the second piece. -/
theorem mfderiv_incl_of_outer_inr {z : P.N} {y : P₂.N} (h : Gl.outer z = Sum.inr y) :
    (show SeamVector n →L[ℝ] PointVector n from mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z) =
      (foldTangentSnd Gl (P₂.incl y)).comp
        ((show SeamVector n →L[ℝ] PointVector n from mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl y).comp
          (show SeamVector n →L[ℝ] SeamVector n from mfderiv (𝓡 n) (𝓡 n) Gl.outer z)) := by
  have hm := Gl.contMDiff_fold.comp (P₁.smooth_incl.sumMap P₂.smooth_incl)
  have e₁ : mfderiv (𝓡 n) (𝓡∂ (n + 1)) ((Gl.fold ∘ Sum.inr) ∘ P₂.incl) y =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) (Gl.fold ∘ Sum.map P₁.incl P₂.incl) (Sum.inr y) := by
    rw [show (Gl.fold ∘ Sum.inr) ∘ P₂.incl = (Gl.fold ∘ Sum.map P₁.incl P₂.incl) ∘ Sum.inr from rfl,
      mfderiv_comp y (hm.mdifferentiableAt (by simp))
        ((ContMDiff.inr (I := 𝓡 n) (n := ∞)).mdifferentiableAt (by simp)),
      mfderiv_sumInr (I := 𝓡 n) (M := P₁.N) (M' := P₂.N) (q' := y)]
    exact ContinuousLinearMap.ext fun _ => rfl
  rw [mfderiv_comp y (Gl.contMDiff_fold_inr.mdifferentiableAt (by simp))
    (P₂.smooth_incl.mdifferentiableAt (by simp))] at e₁
  rw [show P.incl = (Gl.fold ∘ Sum.map P₁.incl P₂.incl) ∘ Gl.outer from
      funext Gl.outer_spec.2.2.2.1,
    mfderiv_comp z (hm.mdifferentiableAt (by simp)) (Gl.outer_spec.1.mdifferentiableAt (by simp)),
    h, ← e₁]
  rfl

variable {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁)
  (c₂ : ResidualBases gf₂)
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
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (c₂.gaugeData.variables ι).Point}
  {S : PartSplit (G := joinedData c₁ c₂ Gl chi chiDual eta) Sum.isRight τ l τ₁ a τ₂ c}
  {x₁ : Fin K₁ → P₁.M} {y₁ : Fin (boundaryCount c₁.gaugeData a) → P₁.N} {x₂ : Fin K₂ → P₂.M}
  {y₂ : Fin (boundaryCount c₂.gaugeData c) → P₂.N}
  {z : Fin (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l) → P.N}

/-- An insertion of the first piece lies off the seam. -/
theorem point_notMem_seam_fst (hx : ∀ v, x₁ v ∉ range (seamPointFst Gl))
    (hy : ∀ b, y₁ b ∉ range Gl.seam₁) (g : HalfEdge V₁ c₁.gaugeData τ₁ a) :
    g.point x₁ y₁ ∉ range (seamPointFst Gl) := by
  rcases g with g | g
  · exact hx g.1
  · exact fun ⟨s, hs⟩ => hy g.1 ⟨s, injective_incl P₁ hs⟩

/-- An insertion of the second piece lies off the seam. -/
theorem point_notMem_seam_snd (hx : ∀ v, x₂ v ∉ range (seamPointSnd Gl))
    (hy : ∀ b, y₂ b ∉ range Gl.seam₂) (g : HalfEdge V₂ c₂.gaugeData τ₂ c) :
    g.point x₂ y₂ ∉ range (seamPointSnd Gl) := by
  rcases g with g | g
  · exact hx g.1
  · exact fun ⟨s, hs⟩ => hy g.1 ⟨s, injective_incl P₂ hs⟩

/-- **An insertion of the first piece in the glued manifold.** -/
theorem point_halfEdgeEquiv_fst
    (hz₁ : ∀ b, Gl.outer (z (S.boundary (Sum.inl b))) = Sum.inl (y₁ b))
    (g : HalfEdge V₁ c₁.gaugeData τ₁ a) :
    (S.halfEdgeEquiv (Sum.inl g)).point
      (splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j))) fun j => Gl.fold (Sum.inr (x₂ j))) z =
      Gl.fold (Sum.inl (g.point x₁ y₁)) := by
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · exact splitFamily_inl S.bulk _ _ v
  · show P.incl (z (S.boundary (Sum.inl b))) = _
    rw [Gl.outer_spec.2.2.2.1, hz₁]
    rfl

/-- **An insertion of the second piece in the glued manifold.** -/
theorem point_halfEdgeEquiv_snd
    (hz₂ : ∀ b, Gl.outer (z (S.boundary (Sum.inr b))) = Sum.inr (y₂ b))
    (g : HalfEdge V₂ c₂.gaugeData τ₂ c) :
    (S.halfEdgeEquiv (Sum.inr g)).point
      (splitFamily S.bulk (fun j => Gl.fold (Sum.inl (x₁ j))) fun j => Gl.fold (Sum.inr (x₂ j))) z =
      Gl.fold (Sum.inr (g.point x₂ y₂)) := by
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · exact splitFamily_inr S.bulk _ _ v
  · show P.incl (z (S.boundary (Sum.inr b))) = _
    rw [Gl.outer_spec.2.2.2.1, hz₂]
    rfl

variable {T : ConfigurationVector n K₁ (boundaryCount c₁.gaugeData a) ×
    ConfigurationVector n K₂ (boundaryCount c₂.gaugeData c) →L[ℝ]
      ConfigurationVector n K (boundaryCount (joinedData c₁ c₂ Gl chi chiDual eta) l)}
  (hT : IsGluedTangent Gl S x₁ x₂ z T)

include hT

/-- **The vectors at an insertion of the first piece**, folded. -/
theorem pointDeriv_halfEdgeEquiv_fst
    (hz₁ : ∀ b, Gl.outer (z (S.boundary (Sum.inl b))) = Sum.inl (y₁ b))
    (g : HalfEdge V₁ c₁.gaugeData τ₁ a) :
    ((S.halfEdgeEquiv (Sum.inl g)).pointDeriv z).comp T =
      (foldTangentFst Gl (g.point x₁ y₁)).comp
        ((g.pointDeriv y₁).comp (ContinuousLinearMap.fst ℝ _ _)) := by
  refine ContinuousLinearMap.ext fun u => ?_
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · exact hT.bulk_fst u v
  · show (show SeamVector n →L[ℝ] PointVector n from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (z (S.boundary (Sum.inl b))))
        ((T u).2 (S.boundary (Sum.inl b))) = _
    rw [mfderiv_incl_of_outer_inl Gl (hz₁ b)]
    exact congrArg (fun w => foldTangentFst Gl (P₁.incl (y₁ b))
      ((show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₁.incl (y₁ b)) w)) (hT.boundary_fst u b)

/-- **The vectors at an insertion of the second piece**, folded. -/
theorem pointDeriv_halfEdgeEquiv_snd
    (hz₂ : ∀ b, Gl.outer (z (S.boundary (Sum.inr b))) = Sum.inr (y₂ b))
    (g : HalfEdge V₂ c₂.gaugeData τ₂ c) :
    ((S.halfEdgeEquiv (Sum.inr g)).pointDeriv z).comp T =
      (foldTangentSnd Gl (g.point x₂ y₂)).comp
        ((g.pointDeriv y₂).comp (ContinuousLinearMap.snd ℝ _ _)) := by
  refine ContinuousLinearMap.ext fun u => ?_
  rcases g with ⟨v, p⟩ | ⟨b, p⟩
  · exact hT.bulk_snd u v
  · show (show SeamVector n →L[ℝ] PointVector n from
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl (z (S.boundary (Sum.inr b))))
        ((T u).2 (S.boundary (Sum.inr b))) = _
    rw [mfderiv_incl_of_outer_inr Gl (hz₂ b)]
    exact congrArg (fun w => foldTangentSnd Gl (P₂.incl (y₂ b))
      ((show SeamVector n →L[ℝ] PointVector n from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) P₂.incl (y₂ b)) w)) (hT.boundary_snd u b)

omit hT

variable {Gl c₁ c₂} (h : IsGluedSplit Gl S) (hJ : IsJoinedForms Gl c₁ c₂ chi chiDual eta)

include h hJ

/-- **A residual variable of the first piece keeps its form there.** -/
theorem residualForm_posFst (hfst : S.resFst = Sum.inl) (j : ResidualPosition a) {x : P₁.M}
    (hx : x ∉ range (seamPointFst Gl)) :
    (residualForm (G := joinedData c₁ c₂ Gl chi chiDual eta) (S.posFst j.1)
      (Gl.fold (Sum.inl x))).comp (foldTangentFst Gl x) =
        residualForm (G := c₁.gaugeData) j.1 x := by
  obtain ⟨j, hj⟩ := j
  rcases e : a.get j with ⟨⟨inA, i, r⟩ | q, v⟩
  swap
  · rw [e] at hj
    simp [CompositeIndex.block?] at hj
  have el := h.residual_fst j inA i r v e
  simp only [residualForm, el, e]
  rw [hfst]
  cases inA
  · exact congrArg (fun w : PointVector n [⋀^Fin (n + 1 - c₁.gaugeData.deg r)]→L[ℝ] ℝ =>
      (⟨_, (show ℝ from v) • w⟩ : HomForm (PointVector n))) (hJ.chiDual_fst r x hx)
  · exact congrArg (fun w : PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ =>
      (⟨_, (show ℝ from v) • w⟩ : HomForm (PointVector n))) (hJ.chi_fst r x hx)

/-- **A residual variable of the second piece keeps its form there.** -/
theorem residualForm_posSnd (hsnd : S.resSnd = Sum.inr) (j : ResidualPosition c) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd Gl)) :
    (residualForm (G := joinedData c₁ c₂ Gl chi chiDual eta) (S.posSnd j.1)
      (Gl.fold (Sum.inr x))).comp (foldTangentSnd Gl x) =
        residualForm (G := c₂.gaugeData) j.1 x := by
  obtain ⟨j, hj⟩ := j
  rcases e : c.get j with ⟨⟨inA, i, r⟩ | q, v⟩
  swap
  · rw [e] at hj
    simp [CompositeIndex.block?] at hj
  have el := h.residual_snd j inA i r v e
  simp only [residualForm, el, e]
  rw [hsnd]
  cases inA
  · exact congrArg (fun w : PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ =>
      (⟨_, (show ℝ from v) • w⟩ : HomForm (PointVector n))) (hJ.chiDual_snd r x hx)
  · exact congrArg (fun w : PointVector n [⋀^Fin (c₂.gaugeData.deg r)]→L[ℝ] ℝ =>
      (⟨_, (show ℝ from v) • w⟩ : HomForm (PointVector n))) (hJ.chi_snd r x hx)

/-- **An `A`-variable of the first piece on the second**: carried across the seam. -/
theorem residualForm_posFst_cross (hfst : S.resFst = Sum.inl) {j : Fin a.length} {i : ι}
    {r : c₁.gaugeData.Res} {v : ℝ} (e : a.get j = ⟨Sum.inl (true, i, r), v⟩) {x : P₂.M}
    (hx : x ∉ range (seamPointSnd Gl)) :
    (residualForm (G := joinedData c₁ c₂ Gl chi chiDual eta) (S.posFst j)
      (Gl.fold (Sum.inr x))).comp (foldTangentSnd Gl x) =
        (⟨c₁.gaugeData.deg r, v • ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg r + 1))) •
          seamFibre Gl.seamOrientation (c₁.gaugeData.deg r) (crossLeafA Gl c₁ c₂ r x)⟩ :
          HomForm (PointVector n)) := by
  have el := h.residual_fst j true i r v e
  simp only [residualForm, el]
  rw [hfst]
  exact congrArg (fun w : PointVector n [⋀^Fin (c₁.gaugeData.deg r)]→L[ℝ] ℝ =>
    (⟨_, v • w⟩ : HomForm (PointVector n))) (hJ.chi_cross r x hx)

/-- **A `B`-variable of the second piece on the first**: carried across the seam. -/
theorem residualForm_posSnd_cross (hsnd : S.resSnd = Sum.inr) {j : Fin c.length} {i : ι}
    {r : c₂.gaugeData.Res} {v : ℝ} (e : c.get j = ⟨Sum.inl (false, i, r), v⟩) {x : P₁.M}
    (hx : x ∉ range (seamPointFst Gl)) :
    (residualForm (G := joinedData c₁ c₂ Gl chi chiDual eta) (S.posSnd j)
      (Gl.fold (Sum.inl x))).comp (foldTangentFst Gl x) =
        (⟨n + 1 - c₂.gaugeData.deg r, v •
          seamFibre Gl.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB Gl c₁ c₂ r x)⟩ :
          HomForm (PointVector n)) := by
  have el := h.residual_snd j false i r v e
  simp only [residualForm, el]
  rw [hsnd]
  exact congrArg (fun w : PointVector n [⋀^Fin (n + 1 - c₂.gaugeData.deg r)]→L[ℝ] ℝ =>
    (⟨_, v • w⟩ : HomForm (PointVector n))) (hJ.chiDual_cross r x hx)

omit h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A B : E →L[ℝ] PointVector n)

/-- **The propagator on the first piece**, folded. -/
theorem propagatorAt_fold_fst {x x' : P₁.M} (hx : x ∉ range (seamPointFst Gl))
    (hx' : x' ∉ range (seamPointFst Gl)) :
    propagatorAt eta (Gl.fold (Sum.inl x), Gl.fold (Sum.inl x')) ((foldTangentFst Gl x).comp A)
        ((foldTangentFst Gl x').comp B) =
      propagatorAt c₁.gaugeData.eta (x, x') A B :=
  congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
    (⟨n, f.compContinuousLinearMap (A.prod B)⟩ : HomForm E)) (hJ.eta_fst x x' hx hx')

/-- **The propagator on the second piece**, folded. -/
theorem propagatorAt_fold_snd {x x' : P₂.M} (hx : x ∉ range (seamPointSnd Gl))
    (hx' : x' ∉ range (seamPointSnd Gl)) :
    propagatorAt eta (Gl.fold (Sum.inr x), Gl.fold (Sum.inr x')) ((foldTangentSnd Gl x).comp A)
        ((foldTangentSnd Gl x').comp B) =
      propagatorAt c₂.gaugeData.eta (x, x') A B :=
  congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
    (⟨n, f.compContinuousLinearMap (A.prod B)⟩ : HomForm E)) (hJ.eta_snd x x' hx hx')

/-- **The propagator between the pieces**, folded. -/
theorem propagatorAt_fold_cross {x : P₂.M} {x' : P₁.M} (hx : x ∉ range (seamPointSnd Gl))
    (hx' : x' ∉ range (seamPointFst Gl)) :
    propagatorAt eta (Gl.fold (Sum.inr x), Gl.fold (Sum.inl x')) ((foldTangentSnd Gl x).comp A)
        ((foldTangentFst Gl x').comp B) =
      (⟨n, (seamFibre Gl.seamOrientation n
        (crossEdges Gl c₁ c₂ x x')).compContinuousLinearMap (A.prod B)⟩ : HomForm E) :=
  congrArg (fun f : (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ =>
    (⟨n, f.compContinuousLinearMap (A.prod B)⟩ : HomForm E)) (hJ.eta_cross x x' hx hx')

end QuantisationTheory.BVBFV

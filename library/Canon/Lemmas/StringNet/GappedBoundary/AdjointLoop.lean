/-
The adjoint of a loop in a plaquette of the Levin-Wen model with boundary.
-/
import Canon.Lemmas.StringNet.GappedBoundary.AdjointSite

/-!
# The adjoint of a loop in a plaquette

For the inner product of the space of the model the adjoint of a loop in a plaquette is
the loop of the dual colour. The summands of the two loops correspond: the adjoint of a summand is
the one with the old and new labels exchanged, and the adjoint morphisms at the edges resolve them.

* `StringNet.SurfaceLattice.plaquetteLoop_rightDual_eq_sum`: the loop of the dual colour, by the
  resolutions that carry the adjoint.
* `StringNet.SurfaceLattice.isAdjoint_plaquetteLoop`: the adjoint of a loop.
-/

universe v u v₂ u₂

noncomputable section

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary
open DaggerCategory
open PivotalCategoryB (scalarDim)
open scoped ComplexOrder

attribute [local instance] Classical.propDecidable

/-- The adjoint of a change of labels changes them back. -/
theorem isAdjoint_relabel {I : Type*} [Fintype I] (y y' : I) :
    (InnerProductSpace.Core.pi fun _ : I => .scalar ℂ).IsAdjoint (relabel ℂ y y')
      (relabel ℂ y' y) :=
  InnerProductSpace.Core.IsAdjoint.single_proj (𝕜 := ℂ) (V := fun _ : I => ℂ)
    (c := fun _ => .scalar ℂ) (i := y) (j := y') (f := LinearMap.id) (g := LinearMap.id)
    fun _ _ => rfl

section Away

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- Away from the loop the adjoint morphisms at a bulk edge are identities. -/
theorem isIdPair_adjPair [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]
    [DaggerCategory C] {Λ : ModuleTrace ℂ C C}
    (hΛ : ∀ i : SimpleClass C, 0 < Λ.tr i.out (𝟙 i.out)) (μ : ℂ) (s : C) {q : EdgeSides}
    (hq : q = .away) {y y' : SimpleClass C} (i : Fin (edgeResolution ℂ s y y' q).length) :
    IsIdPair (dimRatio Λ.tr y y' • adjPair μ q ((edgeResolution ℂ s y y' q).get i)) := by
  subst hq
  obtain ⟨rfl, h₁, h₂⟩ := edgeResolution_away i
  refine ⟨rfl, ?_⟩
  rw [dimRatio_self hΛ, one_smul]
  exact Prod.ext ((congrArg dagger h₁).trans (dagger_id _))
    ((congrArg dagger h₂).trans (dagger_id _))

/-- Away from the loop the adjoint morphisms at a boundary edge are identities. -/
theorem isIdPair_boundaryAdjPair {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
    [MonoidalLeftAction C M] [DaggerCategory M] [IsModuleCategory ℂ C M] [IsSemisimple M]
    {Θ : ModuleTrace ℂ C M} (hΘ : ∀ i : SimpleClass M, 0 < Θ.tr i.out (𝟙 i.out)) (s : C)
    {b : Bool} (hb : b = false) {y y' : SimpleClass M}
    (i : Fin (boundaryEdgeResolution ℂ s y y' b).length) :
    IsIdPair (dimRatio Θ.tr y y' •
      boundaryAdjPair b ((boundaryEdgeResolution ℂ s y y' b).get i)) := by
  subst hb
  obtain ⟨rfl, h₁, h₂⟩ := boundaryEdgeResolution_away i
  refine ⟨rfl, ?_⟩
  rw [dimRatio_self hΘ, one_smul]
  exact Prod.ext ((congrArg dagger h₁).trans (dagger_id _))
    ((congrArg dagger h₂).trans (dagger_id _))

end Away

section Sum

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [DaggerCategory M] [IsModuleCategory ℂ C M] [IsSemisimple M]
  (Λ : ModuleTrace ℂ C C) (Θ : ModuleTrace ℂ C M) {V W E : Type*} {L : SurfaceLattice V W E}
  (p : L.Plaquette) (s : C) (μ : ℂ)

/-- The morphisms at a bulk edge that carry the adjoint of a loop, for a choice of the loop. -/
def adjChoicePair {e : E} {y' : SimpleClass C}
    (t : Σ y, Fin (edgeResolution ℂ s y y' (L.edgePos p e)).length) :
    (t.1.out ⟶ pulled (L.edgePos p e) (sᘁ : C) y'.out) ×
      (pulled (L.edgePos p e) (sᘁ : C) y'.out ⟶ t.1.out) :=
  dimRatio Λ.tr t.1 y' •
    adjPair μ (L.edgePos p e) ((edgeResolution ℂ s t.1 y' (L.edgePos p e)).get t.2)

/-- The morphisms at a boundary edge that carry the adjoint of a loop, for a choice of the loop. -/
def adjBoundaryChoicePair {w : W} {m' : SimpleClass M}
    (t : Σ m, Fin (boundaryEdgeResolution ℂ s m m' (L.boundaryEdgePos p w)).length) :
    (t.1.out ⟶ boundaryPulled (L.boundaryEdgePos p w) (sᘁ : C) m'.out) ×
      (boundaryPulled (L.boundaryEdgePos p w) (sᘁ : C) m'.out ⟶ t.1.out) :=
  dimRatio Θ.tr t.1 m' • boundaryAdjPair (L.boundaryEdgePos p w)
    ((boundaryEdgeResolution ℂ s t.1 m' (L.boundaryEdgePos p w)).get t.2)

variable {Λ Θ μ} [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]
  (hΛ : ∀ i : SimpleClass C, 0 < Λ.tr i.out (𝟙 i.out))
  (hΘ : ∀ i : SimpleClass M, 0 < Θ.tr i.out (𝟙 i.out)) (hμ₀ : μ ≠ 0) (hr : IsRightTrace Λ)

/-- The resolution of a bulk edge with the dual loop that carries the adjoint of a loop. -/
def adjResolution (e : E) (y' : SimpleClass C) :
    Resolution (pulled (L.edgePos p e) (sᘁ : C) y'.out) where
  index := Fin (Fintype.card (Σ y, Fin (edgeResolution ℂ s y y' (L.edgePos p e)).length))
  idx t := ((Fintype.equivFin _).symm t).1
  ι t := (adjChoicePair Λ p s μ ((Fintype.equivFin _).symm t)).1
  π t := (adjChoicePair Λ p s μ ((Fintype.equivFin _).symm t)).2
  total := by
    refine Eq.trans ?_ (sum_adjPair hΛ hr hμ₀ s (L.edgePos p e) y')
    rw [← Fintype.sum_sigma']
    exact (Fintype.equivFin _).symm.sum_comp fun t : Σ y, Fin (edgeResolution ℂ s y y'
      (L.edgePos p e)).length => (adjChoicePair Λ p s μ t).2 ≫ (adjChoicePair Λ p s μ t).1

/-- The resolution of a boundary edge with the dual loop that carries the adjoint of a loop. -/
def adjBoundaryResolution (w : W) (m' : SimpleClass M) :
    Resolution (boundaryPulled (L.boundaryEdgePos p w) (sᘁ : C) m'.out) where
  index := Fin (Fintype.card
    (Σ m, Fin (boundaryEdgeResolution ℂ s m m' (L.boundaryEdgePos p w)).length))
  idx t := ((Fintype.equivFin _).symm t).1
  ι t := (adjBoundaryChoicePair Θ p s ((Fintype.equivFin _).symm t)).1
  π t := (adjBoundaryChoicePair Θ p s ((Fintype.equivFin _).symm t)).2
  total := by
    refine Eq.trans ?_ (sum_boundaryAdjPair hΘ s _ m')
    rw [← Fintype.sum_sigma']
    exact (Fintype.equivFin _).symm.sum_comp fun t : Σ m, Fin (boundaryEdgeResolution ℂ s m m'
      (L.boundaryEdgePos p w)).length =>
        (adjBoundaryChoicePair Θ p s t).2 ≫ (adjBoundaryChoicePair Θ p s t).1

/-- The choices of a loop at the edges, sorted by the labels after the loop. -/
def choiceEquiv : (Σ l : Labels C M (W := W) (E := E),
      (∀ e, (adjResolution p s hΛ hμ₀ hr e (l.1 e)).index) ×
        ∀ w, (adjBoundaryResolution p s hΘ w (l.2 w)).index) ≃
    (∀ e, EdgeChoice ℂ p s e) × ∀ w, BoundaryEdgeChoice ℂ M p s w where
  toFun x := (fun e => ⟨(((Fintype.equivFin _).symm (x.2.1 e)).1, x.1.1 e),
      ((Fintype.equivFin _).symm (x.2.1 e)).2⟩,
    fun w => ⟨(((Fintype.equivFin _).symm (x.2.2 w)).1, x.1.2 w),
      ((Fintype.equivFin _).symm (x.2.2 w)).2⟩)
  invFun y := ⟨(fun e => (y.1 e).1.2, fun w => (y.2 w).1.2),
    (fun e => Fintype.equivFin _ ⟨(y.1 e).1.1, (y.1 e).2⟩,
      fun w => Fintype.equivFin _ ⟨(y.2 w).1.1, (y.2 w).2⟩)⟩
  left_inv _ := Sigma.ext rfl (heq_of_eq (Prod.ext
    (funext fun _ => Equiv.apply_symm_apply _ _) (funext fun _ => Equiv.apply_symm_apply _ _)))
  right_inv y := Prod.ext
    (funext fun e => congrArg (fun t : Σ z, Fin (edgeResolution ℂ s z (y.1 e).1.2
      (L.edgePos p e)).length => (⟨(t.1, (y.1 e).1.2), t.2⟩ : EdgeChoice ℂ p s e))
        (Equiv.symm_apply_apply _ _))
    (funext fun w => congrArg (fun t : Σ z, Fin (boundaryEdgeResolution ℂ s z (y.2 w).1.2
      (L.boundaryEdgePos p w)).length =>
        (⟨(t.1, (y.2 w).1.2), t.2⟩ : BoundaryEdgeChoice ℂ M p s w)) (Equiv.symm_apply_apply _ _))

variable [Fintype W] [Fintype E]

include hΛ hΘ hμ₀ hr in
/-- The loop of the dual colour as a sum over the choices of a loop. -/
theorem plaquetteLoop_rightDual_eq_sum :
    L.plaquetteLoop ℂ C M p (sᘁ : C) =
      ∑ c : ∀ e, EdgeChoice ℂ p s e, ∑ d : ∀ w, BoundaryEdgeChoice ℂ M p s w,
        L.siteMap ℂ C M (fun e => relabel ℂ (c e).1.2 (c e).1.1)
          (fun w => relabel ℂ (d w).1.2 (d w).1.1)
          (pairSite (sᘁ : C) p (l := (fun e => (c e).1.2, fun w => (d w).1.2))
            (l' := (fun e => (c e).1.1, fun w => (d w).1.1))
            fun e => adjChoicePair Λ p s μ ⟨(c e).1.1, (c e).2⟩)
          (pairBoundarySite (sᘁ : C) p (l := (fun e => (c e).1.2, fun w => (d w).1.2))
            (l' := (fun e => (c e).1.1, fun w => (d w).1.1))
            (fun e => adjChoicePair Λ p s μ ⟨(c e).1.1, (c e).2⟩)
            fun w => adjBoundaryChoicePair Θ p s ⟨(d w).1.1, (d w).2⟩) := by
  rw [plaquetteLoop_eq_sum_resolution (sᘁ : C) p (adjResolution p s hΛ hμ₀ hr)
    (adjBoundaryResolution p s hΘ) (fun e y he t => isIdPair_adjPair hΛ μ s he _)
    (fun w m hw t => isIdPair_boundaryAdjPair hΘ s hw _)]
  simp only [← Fintype.sum_prod_type']
  rw [← Fintype.sum_sigma']
  exact Fintype.sum_equiv (choiceEquiv p s hΛ hΘ hμ₀ hr) _ _ fun _ => rfl

end Sum

section Adjoint

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M]
  [IsCStarModuleCategory C M] [Fintype (SimpleClass C)] [Fintype (SimpleClass M)]
  {Λ : ModuleTrace ℂ C C} {Θ : ModuleTrace ℂ C M} {V W E : Type*} {L : SurfaceLattice V W E}
  (p : L.Plaquette) (s : C) {μ : ℂ}
  (hΛ : ∀ i : SimpleClass C, Λ.tr i.out (𝟙 i.out) = (‖scalarDim ℂ i.out‖ : ℂ))
  (hΘ : ∃ r : ℝ, 0 < r ∧
    ∀ i : SimpleClass M, Θ.tr i.out (𝟙 i.out) = ((r * boundaryDim C i.out : ℝ) : ℂ))
  (hμ₀ : μ ≠ 0) (hr : IsRightTrace Λ)
  (hμ : dagger (pivotalCoevaluation s) = μ • ε_ s (sᘁ : C))
  (hμ' : dagger (ε_ s (sᘁ : C)) = μ⁻¹ • pivotalCoevaluation s)

include hΛ hμ₀ hr hμ hμ' in
/-- The adjoint of the operator of a loop on the spins at a bulk vertex. -/
theorem isAdjoint_single_bulkLoopMap (split : Bool) {q₀ q₁ q₂ : EdgeSides}
    (hq : IsBulkCorner q₀ q₁ q₂) (t t' : Fin 3 → SimpleClass C)
    (r₀ : ((t' 0).out ⟶ pulled q₀ s (t 0).out) × (pulled q₀ s (t 0).out ⟶ (t' 0).out))
    (r₁ : ((t' 1).out ⟶ pulled q₁ s (t 1).out) × (pulled q₁ s (t 1).out ⟶ (t' 1).out))
    (r₂ : ((t' 2).out ⟶ pulled q₂ s (t 2).out) × (pulled q₂ s (t 2).out ⟶ (t' 2).out)) :
    (InnerProductSpace.Core.pi fun t : Fin 3 → SimpleClass C =>
      bulkSpinInner split (t 0).out (t 1).out (t 2).out).IsAdjoint
      (LinearMap.single ℂ (fun t : Fin 3 → SimpleClass C =>
          bulkSpin ℂ split (t 0).out (t 1).out (t 2).out) t' ∘ₗ
        bulkLoopMap ℂ split s q₀ q₁ q₂ r₀ r₁ r₂ ∘ₗ LinearMap.proj t)
      (LinearMap.single ℂ (fun t : Fin 3 → SimpleClass C =>
          bulkSpin ℂ split (t 0).out (t 1).out (t 2).out) t ∘ₗ
        bulkLoopMap ℂ split (sᘁ : C) q₀ q₁ q₂ (dimRatio Λ.tr (t 0) (t' 0) • adjPair μ q₀ r₀)
          (dimRatio Λ.tr (t 1) (t' 1) • adjPair μ q₁ r₁)
          (dimRatio Λ.tr (t 2) (t' 2) • adjPair μ q₂ r₂) ∘ₗ LinearMap.proj t') :=
  .single_proj fun ξ η => bulkSpinInner_bulkLoopMap hΛ hμ₀ hμ hμ' hr split hq r₀ r₁ r₂ ξ η

include hΛ hΘ hμ hμ' in
omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The adjoint of the operator of a loop on the spins at a boundary vertex. -/
theorem isAdjoint_single_boundaryLoopMap (split : Bool) {q : EdgeSides} {b₁ b₂ : Bool}
    (hq : IsBoundaryCorner split q b₁ b₂) (t t' : SimpleClass C × SimpleClass M × SimpleClass M)
    (r : (t'.1.out ⟶ pulled q s t.1.out) × (pulled q s t.1.out ⟶ t'.1.out))
    (r₁ : (t'.2.1.out ⟶ boundaryPulled b₁ s t.2.1.out) ×
      (boundaryPulled b₁ s t.2.1.out ⟶ t'.2.1.out))
    (r₂ : (t'.2.2.out ⟶ boundaryPulled b₂ s t.2.2.out) ×
      (boundaryPulled b₂ s t.2.2.out ⟶ t'.2.2.out)) :
    (InnerProductSpace.Core.pi fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
      boundarySpinInner split t.1.out t.2.1.out t.2.2.out).IsAdjoint
      (LinearMap.single ℂ (fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
          boundarySpin ℂ split t.1.out t.2.1.out t.2.2.out) t' ∘ₗ
        boundaryLoopMap ℂ split s q b₁ b₂ r r₁ r₂ ∘ₗ LinearMap.proj t)
      (LinearMap.single ℂ (fun t : SimpleClass C × SimpleClass M × SimpleClass M =>
          boundarySpin ℂ split t.1.out t.2.1.out t.2.2.out) t ∘ₗ
        boundaryLoopMap ℂ split (sᘁ : C) q b₁ b₂ (dimRatio Λ.tr t.1 t'.1 • adjPair μ q r)
          (dimRatio Θ.tr t.2.1 t'.2.1 • boundaryAdjPair b₁ r₁)
          (dimRatio Θ.tr t.2.2 t'.2.2 • boundaryAdjPair b₂ r₂) ∘ₗ LinearMap.proj t') :=
  .single_proj fun ξ η => boundarySpinInner_boundaryLoopMap hΛ hΘ hμ hμ' split hq r r₁ r₂ ξ η

include hΛ hΘ hμ₀ hr hμ hμ' in
/-- **The adjoint of a loop in a plaquette** is the loop of the dual colour. -/
theorem isAdjoint_plaquetteLoop [IsSemisimple M] :
    (L.spaceInner (C := C) (M := M)).IsAdjoint (L.plaquetteLoop ℂ C M p s)
      (L.plaquetteLoop ℂ C M p (sᘁ : C)) := by
  have := L.finite_boundaryVertex
  have := L.finite_edge
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite E
  rw [plaquetteLoop_rightDual_eq_sum p s (bulkTrace_pos hΛ) (boundaryTrace_pos hΘ) hμ₀ hr,
    plaquetteLoop_eq_sum]
  refine .sum _ fun c _ => .sum _ fun d _ => L.isAdjoint_siteMap
    (fun e => isAdjoint_relabel _ _) (fun w => isAdjoint_relabel _ _) (fun v => ?_) fun w => ?_
  · unfold loopSite pairSite
    split_ifs with hv
    · exact isAdjoint_single_bulkLoopMap s hΛ hμ₀ hr hμ hμ' (L.split v) (isBulkCorner_edgePos p v)
        (fun i => (c (L.leg v i)).1.1) (fun i => (c (L.leg v i)).1.2) _ _ _
    · exact .one
  · unfold loopBoundarySite pairBoundarySite
    split_ifs with hw
    · exact isAdjoint_single_boundaryLoopMap s hΛ hΘ hμ hμ' (L.boundarySplit w)
        (isBoundaryCorner_edgePos p w)
        ((c (L.boundaryLeg w)).1.1, (d (L.next.symm w)).1.1, (d w).1.1)
        ((c (L.boundaryLeg w)).1.2, (d (L.next.symm w)).1.2, (d w).1.2) _ _ _
    · exact .one

end Adjoint

end StringNet.SurfaceLattice

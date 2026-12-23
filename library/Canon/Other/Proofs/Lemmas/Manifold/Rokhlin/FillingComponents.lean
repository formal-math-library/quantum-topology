import Canon.Other.Proofs.Lemmas.Manifold.ClopenSignature
import Canon.Other.Proofs.Lemmas.Manifold.ComponentInduction
import Canon.Other.Proofs.Lemmas.TQFT.Colouring.Basic
import Canon.Other.Proofs.Manifold.BordismSignature
import Canon.Other.Proofs.Manifold.Rokhlin.SpinExtension

/-!
# The components of a spin filling

A filling of a connected manifold is the component meeting the manifold together with closed
components. A spin structure restricts to each of them, still extending the given one on the
boundary, and the signature is the sum of theirs. So a congruence for the signature of every
connected spin filling and every connected closed spin manifold gives one for all spin fillings.

## Main definitions

* `Canon.PositiveFrames.fromOpens`, `Canon.ManifoldSpinStructure.restrict`;
* `Canon.Bordism.part`, `Canon.Bordism.closedPart`.

## Main results

* `Canon.Bordism.exists_hasSignature_closed_of_components`;
* `Canon.Bordism.exists_hasSignature_of_components`.
-/

noncomputable section

open Module Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Canon

section Frames

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {o : ManifoldOrientation I X} (U : Opens X) {n : ℕ} [NeZero n]

omit [FiniteDimensional ℝ E] [IsManifold I 1 X] in
theorem tangentMap_val_snd (v : TangentBundle I U) :
    ((tangentMap I I (Subtype.val : U → X) v).2 : E) = v.2 := by
  show mfderiv I I (Subtype.val : U → X) v.proj v.2 = v.2
  rw [mfderiv_subtypeVal_opens]
  rfl

omit [NeZero n] in
theorem isPositiveTangentFrame_fromOpens {e : Fin n → TangentBundle I U}
    (he : IsPositiveTangentFrame (o.restrict U) e) :
    IsPositiveTangentFrame o fun i ↦ tangentMap I I (Subtype.val : U → X) (e i) := by
  obtain ⟨x, h, hx, hp⟩ := he
  refine ⟨x.1, h, fun i ↦ congrArg Subtype.val (hx i), ?_⟩
  rw [o.orient_restrict U x] at hp
  simpa only [tangentMap_val_snd] using hp

/-- The frames of an open part, as frames of the whole. -/
def PositiveFrames.fromOpens : C(PositiveFrames (o.restrict U) n, PositiveFrames o n) :=
  ⟨fun e ↦ ⟨_, isPositiveTangentFrame_fromOpens U e.2⟩, Continuous.subtype_mk (continuous_pi
    fun i ↦ ((contMDiff_subtype_val (n := 1)).continuous_tangentMap le_rfl).comp
      ((continuous_apply i).comp continuous_subtype_val)) _⟩

/-- A spin structure restricted to an open part. -/
def ManifoldSpinStructure.restrict (τ : ManifoldSpinStructure o n) :
    ManifoldSpinStructure (o.restrict U) n where
  finrank_eq := τ.finrank_eq
  monodromy := τ.monodromy.comp (singularHomologyMap 1 (PositiveFrames.fromOpens U))
  monodromy_planeTurn γ hγ := by
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass]
    obtain ⟨e, he⟩ := hγ
    refine τ.monodromy_planeTurn _ ⟨PositiveFrames.fromOpens U e, fun t i ↦
      ⟨congrArg Subtype.val (he t i).1, ?_⟩⟩
    intro v
    refine (tangentMap_val_snd U _).trans ((he t i).2.trans ?_)
    simp only [v, PositiveFrames.fromOpens, ContinuousMap.coe_mk, tangentMap_val_snd]
    rfl

end Frames

/-- A form has signature zero on the zero subspace. -/
theorem formSignature_bot {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    (B : LinearMap.BilinForm ℝ Z) : formSignature B ⊥ = 0 := by
  have hp := sigPos_le_finrank ((LinearMap.BilinMap.toQuadraticMap B).restrict ⊥)
  have hn := sigPos_le_finrank (-(LinearMap.BilinMap.toQuadraticMap B).restrict ⊥)
  rw [finrank_bot] at hp hn
  rw [sigPos_neg] at hn
  rw [formSignature]
  omega

namespace Bordism

variable {M : ClosedOrientedManifold 3} (W : Bordism M (ClosedOrientedManifold.empty 3))
  {U : Opens W.carrier}

theorem isBoundaryPoint_opens_iff (u : U) :
    u ∈ (collarModel 3).boundary U ↔ (u : W.carrier) ∈ W.inBoundary := by
  show (collarModel 3).IsBoundaryPoint u ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
    ModelWithCorners.isInteriorPoint_iff_isInteriorPoint_val,
    ← ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  show (u : W.carrier) ∈ (collarModel 3).boundary W.carrier ↔ _
  rw [W.boundary_eq]
  constructor
  · rintro (⟨⟨m, t⟩, ht, e⟩ | ⟨p, -⟩)
    · exact ⟨m, (congrArg (fun s ↦ W.inCollar (m, s)) (show t = 0 from ht)).symm.trans e⟩
    · exact isEmptyElim p.1
  · rintro ⟨m, e⟩
    exact Or.inl ⟨(m, 0), rfl, e⟩

/-- The clopen part of a filling holding the collar. -/
def part (hU : IsClosed (U : Set W.carrier)) (hin : range W.inCollar ⊆ U) :
    Bordism M (ClosedOrientedManifold.empty 3) :=
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  { carrier := U
    orientation := W.orientation.restrict U
    inCollar := fun p ↦ ⟨W.inCollar p, hin (mem_range_self p)⟩
    outCollar := isEmptyElim
    isOpenEmbedding_inCollar :=
      (IsOpenEmbedding.of_comp_iff _ U.2.isOpenEmbedding_subtypeVal).1 W.isOpenEmbedding_inCollar
    isOpenEmbedding_outCollar :=
      ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
    isLocalDiffeomorph_inCollar := fun p ↦ (U.isLocalDiffeomorph_val _).of_comp
      (W.isOpenEmbedding_inCollar.continuous.subtype_mk _).continuousAt
      (W.isLocalDiffeomorph_inCollar p)
    isLocalDiffeomorph_outCollar := isEmptyElim
    isOrientationPreserving_inCollar := fun p ↦ by
      have hl : IsLocalDiffeomorphAt (collarModel 3) (collarModel 3) ∞
          (fun p ↦ (⟨W.inCollar p, hin (mem_range_self p)⟩ : U)) p :=
        (U.isLocalDiffeomorph_val _).of_comp
          (W.isOpenEmbedding_inCollar.continuous.subtype_mk _).continuousAt
          (W.isLocalDiffeomorph_inCollar p)
      exact PreservesOrientationAt.of_comp_left (g := (Subtype.val : U → W.carrier))
        (W.orientation.isOrientationPreserving_restrict U _)
        (W.isOrientationPreserving_inCollar p)
        ((U.isLocalDiffeomorph_val (n := ∞) _).mdifferentiableAt (by simp))
        (hl.mdifferentiableAt (by simp))
    isOrientationReversing_outCollar := isEmptyElim
    disjoint_collars := by simp [range_eq_empty]
    boundary_eq := by
      ext u
      rw [W.isBoundaryPoint_opens_iff]
      constructor
      · rintro ⟨m, e⟩
        exact Or.inl ⟨(m, 0), rfl, Subtype.ext e⟩
      · rintro (⟨⟨m, t⟩, ht, rfl⟩ | ⟨p, -⟩)
        · exact ⟨m, (congrArg (fun s ↦ W.inCollar (m, s)) (show t = 0 from ht)).symm⟩
        · exact isEmptyElim p.1 }

/-- A clopen part of a filling away from the collar, as a closed manifold. -/
def closedPart (hU : IsClosed (U : Set W.carrier))
    (hout : Disjoint (U : Set W.carrier) (range W.inCollar)) :
    Bordism (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3) :=
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  { carrier := U
    orientation := W.orientation.restrict U
    inCollar := isEmptyElim
    outCollar := isEmptyElim
    isOpenEmbedding_inCollar :=
      ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
    isOpenEmbedding_outCollar :=
      ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
    isLocalDiffeomorph_inCollar := isEmptyElim
    isLocalDiffeomorph_outCollar := isEmptyElim
    isOrientationPreserving_inCollar := isEmptyElim
    isOrientationReversing_outCollar := isEmptyElim
    disjoint_collars := by simp [range_eq_empty]
    boundary_eq := by
      ext u
      rw [W.isBoundaryPoint_opens_iff]
      constructor
      · rintro ⟨m, e⟩
        exact (disjoint_left.1 hout u.2 ⟨_, e⟩).elim
      · rintro (⟨p, -⟩ | ⟨p, -⟩) <;> exact isEmptyElim p.1 }

/-- The restriction of an extension is an extension. -/
theorem IsSpinExtension.part {τ : ManifoldSpinStructure W.orientation 4}
    {s : ManifoldSpinStructure M.orientation 3} (h : W.IsSpinExtension τ s)
    (hU : IsClosed (U : Set W.carrier)) (hin : range W.inCollar ⊆ U) :
    (W.part hU hin).IsSpinExtension (τ.restrict U) s := by
  have hframe : (PositiveFrames.fromOpens U).comp (W.part hU hin).boundaryFrame =
      W.boundaryFrame := by
    refine ContinuousMap.ext fun e ↦ Subtype.ext (funext fun i ↦ ?_)
    have hd : MDifferentiable (collarModel 3) (collarModel 3) (W.part hU hin).inCollar :=
      (W.part hU hin).isLocalDiffeomorph_inCollar.mdifferentiable (by simp)
    have hv : MDifferentiable (collarModel 3) (collarModel 3) (Subtype.val : U → W.carrier) :=
      U.isLocalDiffeomorph_val.mdifferentiable (n := ∞) (by simp)
    have hc : ∀ v, tangentMap (collarModel 3) (collarModel 3) W.inCollar v =
        tangentMap (collarModel 3) (collarModel 3) (Subtype.val : U → W.carrier)
          (tangentMap (collarModel 3) (collarModel 3) (W.part hU hin).inCollar v) := fun v ↦
      tangentMap_comp_at v (hv _) (hd _)
    show _ = W.boundaryTuple e.1 i
    induction i using Fin.lastCases with
    | last =>
      refine Eq.trans ?_ (Fin.snoc_last (α := fun _ ↦ TangentBundle (collarModel 3) W.carrier)
        (W.collarTangent ⟨(e.1 0).proj, 0⟩ 1) fun i ↦ W.collarTangent (e.1 i) 0).symm
      refine Eq.trans ?_ (hc _).symm
      exact congrArg (tangentMap _ _ _)
        (Fin.snoc_last (α := fun _ ↦ TangentBundle (collarModel 3) (W.part hU hin).carrier)
          ((W.part hU hin).collarTangent ⟨(e.1 0).proj, 0⟩ 1)
          (fun i ↦ (W.part hU hin).collarTangent (e.1 i) 0))
    | cast j =>
      refine Eq.trans ?_ (Fin.snoc_castSucc (α := fun _ ↦ TangentBundle (collarModel 3) W.carrier)
        (W.collarTangent ⟨(e.1 0).proj, 0⟩ 1) (fun i ↦ W.collarTangent (e.1 i) 0) j).symm
      refine Eq.trans ?_ (hc _).symm
      exact congrArg (tangentMap _ _ _)
        (Fin.snoc_castSucc (α := fun _ ↦ TangentBundle (collarModel 3) (W.part hU hin).carrier)
          ((W.part hU hin).collarTangent ⟨(e.1 0).proj, 0⟩ 1)
          (fun i ↦ (W.part hU hin).collarTangent (e.1 i) 0) j)
  unfold IsSpinExtension at h ⊢
  show (τ.monodromy.comp (singularHomologyMap 1 (PositiveFrames.fromOpens U))).comp
    (singularHomologyMap 1 (W.part hU hin).boundaryFrame) = _
  rw [← h, ← hframe]
  ext x
  exact congrArg τ.monodromy (singularHomologyMap_comp _ _ x).symm

/-- An empty manifold has signature zero. -/
theorem hasSignature_zero_of_isEmpty [IsEmpty W.carrier] : HasSignature W.orientation 0 := by
  have hz : ∀ c : singularChains W.carrier 4, c = 0 := fun c ↦
    DFunLike.congr_fun (singularChains_addHom_ext
      (f := AddMonoidHom.id (singularChains W.carrier 4))
      (g := 0) fun σ ↦ isEmptyElim (σ (stdSimplex.vertex 0))) c
  refine ⟨0, ⟨?_, fun x ↦ isEmptyElim x⟩, ⊥, inferInstance,
    fun a ↦ ⟨0, rfl, fun b ↦ ?_⟩, ?_⟩
  · rw [map_zero]
    exact zero_mem _
  · exact ⟨map_zero (evalChain (cupTwoTwo (a - 0).1 b.1)),
      map_zero (evalChain (cupTwoTwo b.1 (a - 0).1))⟩
  · exact (formSignature_bot _).symm

/-- If every connected closed spin manifold has a signature congruent to zero, so has every closed
spin manifold. -/
theorem exists_hasSignature_closed_of_components {R : Type*} [AddGroupWithOne R]
    (hclosed : ∀ (W' : Bordism (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)),
      ConnectedSpace W'.carrier → ManifoldSpinStructure W'.orientation 4 →
        ∃ k : ℤ, HasSignature W'.orientation k ∧ (k : R) = 0)
    (W : Bordism (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3))
    (τ : ManifoldSpinStructure W.orientation 4) :
    ∃ k : ℤ, HasSignature W.orientation k ∧ (k : R) = 0 := by
  induction hn : Nat.card (ConnectedComponents W.carrier) using Nat.strong_induction_on
    generalizing W with
  | _ n ih =>
  rcases isEmpty_or_nonempty W.carrier with hW | ⟨⟨x⟩⟩
  · exact ⟨0, W.hasSignature_zero_of_isEmpty, Int.cast_zero⟩
  have : LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 3) × EuclideanHalfSpace 1))
  have := ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1)) W.carrier
  have := finite_connectedComponents W.carrier
  let C : Opens W.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let D : Opens W.carrier := ⟨(connectedComponent x)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hC : IsClosed (C : Set W.carrier) := isClosed_connectedComponent
  have hD : IsClosed (D : Set W.carrier) := isOpen_connectedComponent.isClosed_compl
  have hout : ∀ V : Set W.carrier, Disjoint V (range W.inCollar) := fun V ↦ by
    simp [range_eq_empty]
  obtain ⟨k, hk, hk0⟩ := hclosed (W.closedPart hC (hout _))
    (isConnected_iff_connectedSpace.1 isConnected_connectedComponent) (τ.restrict C)
  obtain ⟨l, hl, hl0⟩ := ih _ (hn ▸ natCard_connectedComponents_compl_lt x)
    (W.closedPart hD (hout _)) (τ.restrict D) rfl
  exact ⟨k + l, HasSignature.add_of_isCompl (U := C) (V := D) isCompl_compl hk hl,
    by rw [Int.cast_add, hk0, hl0, add_zero]⟩

/-- If every connected spin filling of a connected spin manifold has a signature congruent to `m`,
and every connected closed spin manifold one congruent to zero, then every spin filling has a
signature congruent to `m`. -/
theorem exists_hasSignature_of_components [ConnectedSpace M.carrier] {R : Type*} [AddGroupWithOne R]
    {s : ManifoldSpinStructure M.orientation 3} {m : R}
    (hmain : ∀ (W₀ : Bordism M (ClosedOrientedManifold.empty 3))
      (τ₀ : ManifoldSpinStructure W₀.orientation 4), ConnectedSpace W₀.carrier →
        W₀.IsSpinExtension τ₀ s → ∃ k : ℤ, HasSignature W₀.orientation k ∧ (k : R) = m)
    (hclosed : ∀ (W' : Bordism (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)),
      ConnectedSpace W'.carrier → ManifoldSpinStructure W'.orientation 4 →
        ∃ k : ℤ, HasSignature W'.orientation k ∧ (k : R) = 0)
    {τ : ManifoldSpinStructure W.orientation 4} (h : W.IsSpinExtension τ s) :
    ∃ k : ℤ, HasSignature W.orientation k ∧ (k : R) = m := by
  have : LocallyConnectedSpace (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin 3) × EuclideanHalfSpace 1))
  have := ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanSpace ℝ (Fin 3)) (EuclideanHalfSpace 1)) W.carrier
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M.carrier)
  let x := W.inCollar (x₀, 0)
  let C : Opens W.carrier := ⟨connectedComponent x, isOpen_connectedComponent⟩
  let D : Opens W.carrier := ⟨(connectedComponent x)ᶜ, isClosed_connectedComponent.isOpen_compl⟩
  have hC : IsClosed (C : Set W.carrier) := isClosed_connectedComponent
  have hD : IsClosed (D : Set W.carrier) := isOpen_connectedComponent.isClosed_compl
  have hin : range W.inCollar ⊆ connectedComponent x := by
    have hs : Surjective (Prod.map (id : M.carrier → M.carrier) Manifold.halfLineMk) :=
      surjective_id.prodMap fun t ↦ ⟨_, Manifold.halfLineMk_coord t⟩
    refine IsPreconnected.subset_connectedComponent ?_ (mem_range_self _)
    rw [← hs.range_comp W.inCollar]
    exact isPreconnected_range (W.isOpenEmbedding_inCollar.continuous.comp
      (continuous_id.prodMap Manifold.continuous_halfLineMk))
  obtain ⟨k, hk, hkm⟩ := hmain (W.part hC hin) (τ.restrict C)
    (isConnected_iff_connectedSpace.1 isConnected_connectedComponent) (h.part W hC hin)
  obtain ⟨l, hl, hl0⟩ := exists_hasSignature_closed_of_components hclosed
    (W.closedPart hD (disjoint_compl_left.mono_right hin)) (τ.restrict D)
  exact ⟨k + l, HasSignature.add_of_isCompl (U := C) (V := D) isCompl_compl hk hl,
    by rw [Int.cast_add, hkm, hl0, add_zero]⟩

end Bordism

end Canon

end

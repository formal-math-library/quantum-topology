/-
A silent piece inside a branched cover.
-/
import Canon.Lemmas.CassonGordon.Twisted.CoverPullback
import Canon.Lemmas.TopologicalTheories.CG.Seam.BranchedCover
import Canon.Lemmas.TopologicalTheories.CG.Seam.SilentPiece
import Canon.Lemmas.TopManifold.SubmanifoldBasic

/-!
# A silent piece inside a branched cover

The part of a branched cover over an open copy of a silent piece is not seen by the weight.

## Main results

* `FarTopology.CG.IsSilentPiece.signatureOn_weighted_copy`.
-/

open Set Function Topology AlgebraicTopology SingularSimplex TopManifold
open Knot.CassonGordon
open scoped Pointwise

noncomputable section

namespace FarTopology.CG

attribute [local instance] BranchedCover.topY BranchedCover.t2Y BranchedCover.compactY
  BranchedCover.actY BranchedCover.contY BranchedCover.topE BranchedCover.t2E BranchedCover.actE
  BranchedCover.contE

variable {X N P A : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace N] [TopologicalSpace P]
  [AddCommGroup A] [Fintype A] {L : ℕ} [NeZero L] {OX : singularChain X 4 → X → Prop}
  {T : Set X} {aX : singularCochain X A 1} {dX : singularCochain ↥Tᶜ (ZMod L) 1}
  {i : C(N, P)} {S : Set P} {aA : singularCochain P A 1}
  {dP : singularCochain ↥Sᶜ (ZMod L) 1}
  {OP : singularChain ↥(range i ∪ S)ᶜ 4 → ↥(range i ∪ S)ᶜ → Prop}
  {χc : Multiplicative (A × ZMod L) →* Circle}

/-- **A silent piece in a branched cover.** -/
theorem IsSilentPiece.signatureOn_weighted_copy (hP : IsSilentPiece i S aA dP OP χc)
    (Y : BranchedCover OX T aX dX) {e : C(↥(range i)ᶜ, X)} (he : IsOpenEmbedding e)
    (hpre : ∀ w, e w ∈ T ↔ (w : P) ∈ S) {e' : C(↥(range i ∪ S)ᶜ, ↥Tᶜ)}
    (he' : IsOpenEmbedding e')
    (hee' : ∀ w : ↥(range i ∪ S)ᶜ, (e' w : X) = e ⟨w, fun h => w.2 (Or.inl h)⟩)
    (hO : MapsOrientation e' OP (pullbackOrientation (subsetInclusion Tᶜ) OX))
    (κA : ↥(range i)ᶜ → A)
    (hA : ∀ σ, aX (singularSimplexMap 1 e σ) = aA (singularSimplexMap 1 (subsetInclusion _) σ) +
      (κA (toMap σ (stdSimplex.vertex 1)) - κA (toMap σ (stdSimplex.vertex 0))))
    (κd : ↥(range i ∪ S)ᶜ → ZMod L)
    (hd : ∀ σ, dX (singularSimplexMap 1 e' σ) = dP (singularSimplexMap 1 (offInclusion i S) σ) +
      (κd (toMap σ (stdSimplex.vertex 1)) - κd (toMap σ (stdSimplex.vertex 0))))
    {w : MonoidAlgebra ℚ (Multiplicative (A × ZMod L))} (hw : w.mapDomain (·⁻¹) = w)
    (hwχ : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (C : LinearMap.BilinForm ℝ V) (τ : Representation ℝ (Multiplicative (A × ZMod L)) V),
      C.IsSymm → (∀ c x y, C (τ c x) (τ c y) = C x y) →
        LinearMap.BilinForm.signatureOn (C.compl₂ (τ.asAlgebraHom
            (MonoidAlgebra.mapRingHom (Multiplicative (A × ZMod L)) (Rat.castHom ℝ) w))) ⊤ =
          C.signatureOn ⊤ - 2 * C.signatureOn (LinearMap.BilinForm.eigenPart χc τ 1)) :
    let B := Oriented.selfPairing Y.isOrientation (k := 2) rfl
    (B.weighted (cohomologyRep (Multiplicative (A × ZMod L)) Y.Y 2) w).signatureOn
        (classesIn (Y.proj ⁻¹' range e) 2) =
      B.signatureOn (classesIn (Y.proj ⁻¹' range e) 2) := by
  intro B
  set U := Y.proj ⁻¹' range e with hUdef
  have hUo : IsOpen U := he.isOpen_range.preimage Y.proj.continuous
  have hUi : ∀ c : Multiplicative (A × ZMod L), c • U = U := fun c => by
    ext y
    rw [mem_smul_set_iff_inv_smul_mem, hUdef, mem_preimage, mem_preimage, Y.proj_smul]
  -- the projection to the piece
  let π : C(↥U, P) := (subsetInclusion (range i)ᶜ).comp
    ((he.isEmbedding.toHomeomorph.symm : C(range e, ↥(range i)ᶜ)).comp
      ⟨fun y => ⟨Y.proj y, y.2⟩, (Y.proj.continuous.comp continuous_subtype_val).subtype_mk _⟩)
  have hπ : ∀ (y : ↥U) (h : π y ∉ range i), e ⟨π y, h⟩ = Y.proj y := fun y h =>
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨Y.proj y, y.2⟩)
  have hπi : ∀ y, π y ∉ range i := fun y =>
    (he.isEmbedding.toHomeomorph.symm ⟨Y.proj y, y.2⟩).2
  have hπS : ∀ y, π y ∈ S ↔ Y.proj (y : Y.Y) ∈ T := fun y => by
    rw [← hπ y (hπi y), hpre]
  have hπeq : ∀ y y' : ↥U, π y = π y' ↔ Y.proj (y : Y.Y) = Y.proj y' := fun y y' =>
    ⟨fun h => by rw [← hπ y (hπi y), ← hπ y' (hπi y')]; exact congrArg e (Subtype.ext h),
      fun h => congrArg (fun x => ((he.isEmbedding.toHomeomorph.symm x : ↥(range i)ᶜ) : P))
        (Subtype.ext h : (⟨Y.proj y, y.2⟩ : range e) = ⟨Y.proj y', y'.2⟩)⟩
  -- the cover over the open part
  let E : Set Y.E := Y.q ⁻¹' range e'
  let _ : MulAction (Multiplicative (A × ZMod L)) E :=
    { smul := fun c y => ⟨c • (y : Y.E), by
        show Y.q (c • (y : Y.E)) ∈ range e'
        rw [Y.q_smul]
        exact y.2⟩
      one_smul := fun y => Subtype.ext (one_smul _ (y : Y.E))
      mul_smul := fun c c' y => Subtype.ext (mul_smul c c' (y : Y.E)) }
  have : ContinuousConstSMul (Multiplicative (A × ZMod L)) E :=
    ⟨fun c => ((continuous_const_smul c).comp continuous_subtype_val).subtype_mk _⟩
  set q : C(E, ↥(range i ∪ S)ᶜ) := pullbackProj Y.q he'.isEmbedding
  have hq : ∀ y : E, e' (q y) = Y.q y := apply_pullbackProj Y.q he'.isEmbedding
  have hqt : ∀ (c : Multiplicative (A × ZMod L)) (y : E), q (c • y) = q y := fun c y =>
    he'.injective (((hq _).trans (Y.q_smul c y)).trans (hq y).symm)
  let μ : ↥(range i ∪ S)ᶜ → A × ZMod L :=
    fun v => (-κA ⟨v, fun h => v.2 (Or.inl h)⟩, -κd v)
  have hcover := (Y.isCocycleCover.comap he'.isEmbedding).shift
    (a' := fun σ => (aA (singularSimplexMap 1 (subsetInclusion (range i ∪ S)ᶜ) σ),
      dP (singularSimplexMap 1 (offInclusion i S) σ))) μ fun σ => by
    let inc : C(↥(range i ∪ S)ᶜ, ↥(range i)ᶜ) :=
      ⟨fun v => ⟨v, fun h => v.2 (Or.inl h)⟩, by fun_prop⟩
    have h1 : singularSimplexMap 1 (subsetInclusion Tᶜ) (singularSimplexMap 1 e' σ) =
        singularSimplexMap 1 e (singularSimplexMap 1 inc σ) := ext_toMap fun t => by
      simp only [toMap_singularSimplexMap, ContinuousMap.comp_apply]
      exact hee' _
    have h2 : singularSimplexMap 1 (subsetInclusion (range i)ᶜ) (singularSimplexMap 1 inc σ) =
        singularSimplexMap 1 (subsetInclusion (range i ∪ S)ᶜ) σ := ext_toMap fun t => rfl
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.fst_sub, h1, hA, h2, μ, toMap_singularSimplexMap,
        ContinuousMap.comp_apply, inc, ContinuousMap.coe_mk]
      abel
    · simp only [Prod.snd_add, Prod.snd_sub, hd, μ]
      abel
  let ι : C(E, Y.Y) := Y.incl.comp (subsetInclusion E)
  have hιU : ∀ y : E, ι y ∈ U := fun y => by
    show Y.proj (Y.incl (y : Y.E)) ∈ range e
    rw [Y.proj_incl, ← hq, hee']
    exact mem_range_self _
  have hEo : IsOpen E := he'.isOpen_range.preimage Y.q.continuous
  have hincl : MapsOrientation (subsetInclusion E) (pullbackOrientation q OP)
      (pullbackOrientation Y.q (pullbackOrientation (subsetInclusion Tᶜ) OX)) := by
    have hcomp : Y.q.comp (subsetInclusion E) = e'.comp q :=
      ContinuousMap.ext fun y => (hq y).symm
    refine mapsOrientation_pullbackOrientation_of_forall Subtype.val_injective
      hEo.isOpenEmbedding_subtypeVal.isOpenMap
      (fun y y' h => he'.injective ((hq y).trans (h.trans (hq y').symm))) fun z y h => ?_
    have h' := hO _ _ h
    rw [hq, ← singularChainPush_comp, ← hcomp, singularChainPush_comp] at h'
    exact h'
  refine hP Y.Y Y.O Y.isOrientation Y.mapsOrientation_smul U hUo hUi π hπi
    (fun c y h => (hπeq _ y).2 (Y.proj_smul c y))
    (fun y y' h => Y.exists_smul_eq _ _ ((hπeq y y').1 h)) (fun K hK hKi => ?_)
    (fun c y => by rw [Y.smul_eq_self_iff, hπS]) (fun y hy => ?_) E q
    (fun y => Y.b y + μ (q y)) hcover (isCoveringMap_pullbackProj Y.isCoveringMap he'.isEmbedding)
    hqt (fun c y => ?_) ι (Y.isOpenEmbedding_incl.comp hEo.isOpenEmbedding_subtypeVal)
    (fun c y => Y.incl_smul c y) ?_ ?_ (fun y h => ?_) w hw hwχ
  · have hK' : IsCompact ((↑) ⁻¹' K : Set ↥(range i)ᶜ) :=
      IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hK (by rwa [Subtype.range_coe])
    have hC : IsCompact (Y.proj ⁻¹' (e '' ((↑) ⁻¹' K))) :=
      ((hK'.image e.continuous).isClosed.preimage Y.proj.continuous).isCompact
    rw [IsEmbedding.subtypeVal.isCompact_iff]
    convert hC using 1
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨π y, hπi y⟩, hy, hπ y (hπi y)⟩
    · rintro ⟨v, hv, hvy⟩
      refine ⟨⟨y, v, hvy⟩, ?_, rfl⟩
      have hev : e ⟨π ⟨y, v, hvy⟩, hπi _⟩ = e v := (hπ _ (hπi _)).trans hvy.symm
      show π ⟨y, v, hvy⟩ ∈ K
      rwa [show π ⟨y, v, hvy⟩ = v from congrArg Subtype.val (he.injective hev)]
  · have hset : Subtype.val '' (π ⁻¹' S) = Y.proj ⁻¹' T ∩ U := by
      ext v
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨(hπS v).1 hv, v.2⟩
      · rintro ⟨hv, hvU⟩
        exact ⟨⟨v, hvU⟩, (hπS _).2 hv, rfl⟩
    rw [hset]
    exact (Y.hasFlatChartAt _ ((hπS y).1 hy)).inter_isOpen hUo y.2
  · show Y.b (c • (y : Y.E)) + μ (q (c • y)) = _ + (Y.b y + μ (q y))
    rw [Y.b_smul, hqt, add_assoc]
  · intro z y hz
    rw [singularChainPush_comp]
    exact Y.mapsOrientation_incl _ _ (hincl z y hz)
  · ext v
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨⟨ι y, hιU y⟩, fun h => ?_, rfl⟩
      have := (hπS ⟨ι y, hιU y⟩).1 h
      rw [show Y.proj (ι y) = Y.q (y : Y.E) from Y.proj_incl _] at this
      exact (Y.q (y : Y.E)).2 this
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy⟩ := Y.range_incl.symm.subset (fun h => hv ((hπS v).2 h) :
        (v : Y.Y) ∈ Y.proj ⁻¹' Tᶜ)
      refine ⟨⟨y, ⟨π v, fun h => h.elim (hπi v) hv⟩, Subtype.ext ?_⟩, hy⟩
      rw [hee']
      exact (hπ v (hπi v)).trans ((congrArg Y.proj hy.symm).trans (Y.proj_incl y))
  · have h1 := hπ ⟨ι y, h⟩ (hπi _)
    have h2 : Y.proj (ι y) = e ⟨q y, fun h' => (q y).2 (Or.inl h')⟩ := by
      rw [show Y.proj (ι y) = Y.q (y : Y.E) from Y.proj_incl _, ← hq, hee']
    exact congrArg Subtype.val (he.injective (h1.trans h2))

end FarTopology.CG

end

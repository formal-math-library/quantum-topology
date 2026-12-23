/-
The functional of a band passes through the map of a merge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MergeMap

/-!
# A band and a merge inside it

Three triangles at a vertex off the spine of a band become one triangle.  The band passes to the
merged surface with the same shape, and with the factor `D⁻¹` for each vertex its functional
after the map of the tetrahedron of the merge is the functional of the old band.

## Main results

* `IsBandIn.exists_merge`: the band and its functional after a merge.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StateSum StringNet
open PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure RelativeComplex)
open _root_.TuraevViro.Excision (IsReplacement)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''} [Fintype ι'']
  {n₁ n₂ nB mM : ℕ} {ι ι' : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  {KS : PreAbstractSimplicialComplex (Fin 4)} {PS : Set (Fin 3 → Fin 4)} {vS : ι' → Fin 4}
  {KS' : PreAbstractSimplicialComplex (Fin nB)} {PS' : Set (Fin 3 → Fin nB)}
  {vS' : ι' → Fin nB} {T : DiscClosure K₁ P₁ v₁} {T' : DiscClosure K₂ P₂ v₂}
  {S : DiscClosure KS PS vS} {S' : DiscClosure KS' PS' vS'}
  {LW : PreAbstractSimplicialComplex (Fin 4)} {QW : Set (Fin 4 → Fin 4)}
  {M : PreAbstractSimplicialComplex (Fin mM)} {W : RelativeComplex S S' LW QW}
  {e : Fin 4 → Fin n₁} {e' : Fin nB → Fin n₂} {q : Fin n₁ → Fin mM} {q' : Fin n₂ → Fin mM}
  {g : Fin 4 → Fin mM} {π : Equiv.Perm (Fin 4)}
  {D₀ V₀ E₀ F₀ D₁ V₁ E₁ F₁ : Type} [Finite D₀] [Finite D₁]
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {o₀ : StringNet.Orientation M₀} {ι₁ : D₀ → K₁.Dart} {dT : K₁.Dart}
  {b₁ : {b : K₁.OrdTriangle ⊕ ι → K₁.Dart // ∀ f, T.toMap.face (b f) = f}}
  {b₀ : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}}
  {ιv : D₁ → D₀} {dv : D₀} {κ : K₂.Dart → D₁} {x : D₁}

open Classical in
/-- **A band and its functional after a merge off the spine**: the places `1`, `3`, `2`, `0` are
at the vertex that leaves and at the corners of the merged triangle. -/
theorem IsBandIn.exists_merge (h : IsReplacement W T T' M e e' q q' g)
    (hK : IsMergeSource π KS)
    (hK' : ∀ s : Finset (Fin nB),
      s ∈ KS'.faces ↔ s.Nonempty ∧ s.image W.target ⊆ {π 0, π 2, π 3})
    (hp : π 1 ∉ Set.range W.target) (hL : (Finset.univ : Finset (Fin 4)) ∈ LW.faces)
    (hQ : (id : Fin 4 → Fin 4) ∈ QW ↔ Equiv.Perm.sign π = 1)
    (hdT : dT.1 = (e (π 1), e (π 3)))
    (hdTu : ((T.rot⁻¹ * Dart.flip K₁) dT).1 = (e (π 3), e (π 2)))
    (hdTw : ((T.rot⁻¹ * Dart.flip K₁) (T.toMap.flip dT)).1 = (e (π 1), e (π 0)))
    (hc₁ : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
    (hb₁ : ∀ j : ι, T.base.1 (Sum.inr j) = b₁.1 (Sum.inr j))
    (he : M₀.IsVertexErasure M₁ ιv dv) (hE : M₁.IsEdgeErasure T'.toMap κ x)
    (hx : (ι₁ (ιv x)).1 = (e (π 2), e (π 1)))
    (hx' : (ι₁ (ιv (M₁.flip x))).1 = (e (π 0), e (π 1)))
    (hι : ∀ y, q (ι₁ (ιv (κ y))).1.1 = q' y.1.1 ∧ q (ι₁ (ιv (κ y))).1.2 = q' y.1.2)
    (Y : ι → Center C) (Y₀ : F₀ → Option (Center C))
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc₁.1.faceMap f))
    (hnone₁ : Y₀ (hc₁.1.faceMap (T.toMap.face dT)) = none)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D})
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {Γ : Set K₁.OrdEdge} {j : Rm → K₁.Dart} {σ : ι'' → ι}
    (hband : IsBandIn Sh T.toMap T.orientation T.base (T.colours Y) Γ j fun i => Sum.inr (σ i))
    (hs : hband.cutRim.IsCutSphere k C T.orientation T.base)
    (hG : ∀ z : K₁.Dart, z.1.1 = e (π 1) → T.toMap.edge z ∉ Γ) :
    ∃ (j' : Rm → K₂.Dart)
      (h' : IsBandIn Sh T'.toMap T'.orientation T'.base (T'.colours Y)
        {a : K₂.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2} j'
        fun i => Sum.inr (σ i))
      (hs' : h'.cutRim.IsCutSphere k C T'.orientation T'.base),
      (∀ b, q (j b).1.1 = q' (j' b).1.1 ∧ q (j b).1.2 = q' (j' b).1.2) ∧
        ∀ (gr : ∀ lam q, 𝟙_ C ⟶ Sh.rootObj lam q)
          (θ : ∀ lam i, (𝟙_ C ⟶ Sh.discObj lam i) →ₗ[k] k),
          (h'.bandFunctional hs' gr θ r.1 D.1⁻¹).comp (h.partialMap k Y r D) =
            hband.bandFunctional hs gr θ r.1 D.1⁻¹ := by
  have hq := h.source_pushout.strictMono_inl
  have hq' := h.target_pushout.strictMono_inl
  have hu : q (e (π 1)) ∉ Set.range q' := by
    rintro ⟨z, hz⟩
    obtain ⟨z', -, hz'⟩ := h.target_pushout.exists_eq_of_vertex
      (hz.trans (h.source_pushout.comp_eq (π 1)) : q' z = g (W.source (π 1)))
    refine hp ⟨z', hz'.trans ?_⟩
    exact congrFun (funext fun i => le_antisymm (W.source_strictMono.le_id i)
      (W.source_strictMono.id_le i) : W.source = id) _
  obtain ⟨hn, -⟩ := colours_merged_eq_none T T' h.disc_sides hc₁ hx hx' hu hY₁
  obtain ⟨⟨t₀, hft₀⟩, hnewf, hne, -⟩ :=
    exists_mergeWalks_of_replacement h hK hdT hdTu hdTw hc₁ he hE hx hx' Y hY₁ hnone₁
  obtain ⟨b₀', b₂, hy, hz, hb₀'o, hb₂b, hb₂ne, hb₂d⟩ :=
    exists_mergeBases T T' hq hq' h.disc_sides hc₁ he hE hι hx hx' hu hb₁ hY₁ hnone₁
  have hm := isMerged_mergeVertex T hc₁ he hx hx'
  -- first sides below, with the triangle `0 1 2` read from the merged edge
  let new := M₀.face (ιv x)
  let c₀ := ι₁ (ιv (M₁.flip x))
  let b₁' : {b : K₁.OrdTriangle ⊕ ι → K₁.Dart // ∀ f, T.toMap.face (b f) = f} :=
    ⟨Function.update b₁.1 (T.toMap.face c₀) c₀, fun f => by
      rcases eq_or_ne f (T.toMap.face c₀) with rfl | hf
      · rw [Function.update_self]
      · rw [Function.update_of_ne hf, b₁.2]⟩
  obtain ⟨b₀'', hb₀new, hb₀ne, hb₀oth⟩ : ∃ b : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f},
      b.1 new = b₀.1 new ∧ (∀ f, f ≠ new → b.1 f = b₀'.1 f) ∧
      ∀ f, f ≠ M₀.face (ιv (M₁.flip x)) → b.1 f = b₀.1 f := by
    have hb : ∀ f, M₀.face (Function.update b₀'.1 new (b₀.1 new) f) = f := fun f => by
      rcases eq_or_ne f new with rfl | hf
      · rw [Function.update_self, b₀.2]
      · rw [Function.update_of_ne hf, b₀'.2]
    refine ⟨⟨Function.update b₀'.1 new (b₀.1 new), hb⟩,
      Function.update_self new (b₀.1 new) b₀'.1,
      fun f hf => Function.update_of_ne hf (b₀.1 new) b₀'.1, fun f hf => ?_⟩
    rcases eq_or_ne f new with rfl | hf'
    · exact Function.update_self new (b₀.1 new) b₀'.1
    · exact (Function.update_of_ne hf' (b₀.1 new) b₀'.1).trans (hb₀'o f hf' hf)
  have hfc : T.toMap.face c₀ ≠ T.toMap.face dT ∧
      T.toMap.face c₀ ≠ T.toMap.face (T.toMap.flip dT) := by
    refine ⟨fun h' => hne ?_, fun h' => hne ?_⟩ <;> rw [hnewf, ← hc₁.1.faceMap_face]
    · exact congrArg hc₁.1.faceMap h'
    · exact (congrArg hc₁.1.faceMap h').trans hc₁.faceMap_face_flip
  have hc : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁'.1 b₀''.1 := by
    refine ⟨hc₁.1, hc₁.2.1, ?_, ?_, b₀''.2, fun f => ?_⟩
    · exact (Function.update_of_ne hfc.1.symm _ _).trans hc₁.2.2.1
    · exact (Function.update_of_ne hfc.2.symm _ _).trans hc₁.2.2.2.1
    rcases eq_or_ne f (M₀.face (ιv (M₁.flip x))) with rfl | hf
    · refine Or.inr ?_
      rw [hb₀ne _ hne, hz]
      exact Function.update_self _ _ _
    · rw [hb₀oth f hf]
      refine (hc₁.2.2.2.2.2 f).imp_right fun hold => ?_
      refine (Function.update_of_ne (fun hfe => hf ?_) _ _).trans hold
      rw [← b₀.2 f, ← hc₁.1.faceMap_face, hfe, hc₁.1.faceMap_face]
  have hb₁' : ∀ j : ι, T.base.1 (Sum.inr j) = b₁'.1 (Sum.inr j) := fun j => by
    refine (hb₁ j).trans (Function.update_of_ne ?_ _ _).symm
    show Sum.inr j ≠ T.face c₀
    rw [hft₀]
    exact Sum.inr_ne_inl
  -- the band
  have h₁ := hband.toErasure hc hb₁' hY₁
  have hΓ : T.toMap.edge dT ∉ Γ := hG dT (by rw [hdT])
  have hb := base_eq_of_colours_ne_none T Y hb₁'
  have hs₁ := (hband.rebase hb).isCutSphere_of_colours_eq h₁ hY₁
    (hband.cutRim.isCutSphere_rebase (base' := b₁') hs)
  obtain ⟨j₀, hj₀, h₀⟩ := h₁.exists_erase (base' := b₀'') hc hnone₁ hΓ
    (Γ' := hc.1.edgeMap ⁻¹' Γ) (fun _ => Iff.rfl)
  have hs₀ := (h₁.cutRim.isCutSphere_erase_iff h₀.cutRim hc
    (IsBandIn.keepsSpine hc hnone₁ hΓ fun _ => Iff.rfl) hj₀).1 hs₁
  have hb' : ∀ f, Y₀ f ≠ none → b₀''.1 f = b₀'.1 f := fun f hf =>
    hb₀ne f fun hfn => hf (hfn ▸ hn)
  have h₀' := h₀.rebase hb'
  have hs₀' := h₀.cutRim.isCutSphere_rebase (base' := b₀') hs₀
  obtain ⟨A₁, Γ₁, j₁, j', hk₁, hk₂, h₁c, h', hj₁, hj'⟩ :=
    hband.exists_mergeVertex T T' hq hq' h.disc_sides hc₁ he hE hι hx hx' hu hY₁ hG
      (Γ₀ := hc.1.edgeMap ⁻¹' Γ) (fun _ => Iff.rfl) hj₀ h₀'.cutRim
  have hbT : ∀ f, T'.colours Y f ≠ none → T'.base.1 f = b₂.1 f := by
    rintro (t | i) hf
    exacts [absurd rfl hf, (hb₂d i).symm]
  have h₂ := h'.rebase (base₂ := b₂) hbT
  have ho'' := orientation_mergeVertex T T' hq hq' hc₁ hι
  have hs₂ := (h₀'.cutRim.isCutSphere_mergeVertex_iff h₁c h₂.cutRim hk₁ hk₂ hj₁ hj' hm ho'' hy hz
    hb₂b hdim).1 hs₀'
  have hs' := h₂.cutRim.isCutSphere_rebase (base' := T'.base) hs₂
  refine ⟨j', h', hs', fun b => ?_, fun gr θ => ?_⟩
  · rw [← hj₀ b, ← hj₁ b, ← hj' b]
    exact hι _
  rw [← h'.bandFunctional_rebaseState h₂ hs' hs₂ gr θ hbT (r := ⟨r.1, r.2.1⟩),
    ← IsBandIn.bandFunctional_eraseCut hc hb₁' hY₁ hnone₁ hband hΓ (fun _ => Iff.rfl) h₀ hj₀ hs
      hs₀ ⟨r.1, r.2.1⟩ D.1⁻¹ gr θ,
    ← h₀.bandFunctional_rebaseState h₀' hs₀ hs₀' gr θ hb' (r := ⟨r.1, r.2.1⟩)]
  refine bandFunctional_comp_partialMap_merge h hK hK' hp hL hQ hdT hdTu hdTw hc hb₁' he hE hx hx'
    hι Y hY₁ hnone₁ r D hdim hy hz hb₀ne hb₂b hb₂ne hb' hbT h₀' h₁c h₂ hk₁ hk₂ hj₁ hj'
    (fun y => ?_) ?_ ?_ hs₀' hs₂ gr θ
  · rw [Set.mem_preimage, hc.1.edgeMap_edge]
    exact edge_mem_merged_iff T T' hq hq' hι Γ y
  · rw [Set.mem_preimage, hc.1.edgeMap_edge, ← T.toMap.edge_flip_eq]
    exact hG _ (congrArg Prod.snd hx)
  · rw [Set.mem_preimage, hc.1.edgeMap_edge, ← T.toMap.edge_flip_eq]
    exact hG _ (congrArg Prod.snd hx')

end ShortProofs.TuraevViroExtended

/-
A band before a merge from one after it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergeBand

/-!
# A band and a split inside it

A band on the merged surface comes from a band on the surface before the merge, whose spine
avoids the merged vertex and has the same edges.

## Main results

* `IsBandIn.exists_of_mergeVertex`: the band before the merge, with a sphere value.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StringNet PreAbstractSimplicialComplex
open _root_.TuraevViro (DiscClosure)

variable {n₁ n₂ mM : ℕ} {ι : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι → Fin n₂}
  (T : DiscClosure K₁ P₁ v₁) (T' : DiscClosure K₂ P₂ v₂) {q : Fin n₁ → Fin mM}
  {q' : Fin n₂ → Fin mM} (hq : StrictMono q) (hq' : StrictMono q')
  (hdisc : ∀ j : ι, (walk T.toMap (T.base.1 (Sum.inr j))).map (fun d => (q d.1.1, q d.1.2)) =
    (walk T'.toMap (T'.base.1 (Sum.inr j))).map fun d => (q' d.1.1, q' d.1.2))
  {D₀ V₀ E₀ F₀ D₁ V₁ E₁ F₁ : Type} [Finite D₀] [Finite D₁]
  {M₀ : CombinatorialMapB D₀ V₀ E₀ F₀} {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {o₀ : StringNet.Orientation M₀} {ι₁ : D₀ → K₁.Dart} {dT : K₁.Dart}
  {b₁ : {b : K₁.OrdTriangle ⊕ ι → K₁.Dart // ∀ f, T.toMap.face (b f) = f}}
  {b₀ : {b : F₀ → D₀ // ∀ f, M₀.face (b f) = f}}
  (hc₁ : EraseCompatible T.toMap M₀ ι₁ dT T.orientation o₀ b₁.1 b₀.1)
  {ιv : D₁ → D₀} {dv : D₀} (he : M₀.IsVertexErasure M₁ ιv dv) {κ : K₂.Dart → D₁} {x : D₁}
  (hE : M₁.IsEdgeErasure T'.toMap κ x)
  (hι : ∀ y, q (ι₁ (ιv (κ y))).1.1 = q' y.1.1 ∧ q (ι₁ (ιv (κ y))).1.2 = q' y.1.2)
  {u₀ u₁ u₂ : Fin n₁} (hdT : dT.1.1 = u₁) (hx : (ι₁ (ιv x)).1 = (u₂, u₁))
  (hx' : (ι₁ (ιv (M₁.flip x))).1 = (u₀, u₁)) (hu : q u₁ ∉ Set.range q')

include hq hq' hdisc hι hdT hx hx' hu he hE

/-- **The band before a merge**, with a sphere value. -/
theorem IsBandIn.exists_of_mergeVertex {k : Type w} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hb₁ : ∀ j : ι, T.base.1 (Sum.inr j) = b₁.1 (Sum.inr j))
    {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''}
    {σ : ι'' → ι} {Y : ι → Center C} {Y₀ : F₀ → Option (Center C)}
    (hY₁ : ∀ f, T.colours Y f = Y₀ (hc₁.1.faceMap f))
    (hnone₁ : Y₀ (hc₁.1.faceMap (T.toMap.face dT)) = none) {Γ : Set K₁.OrdEdge}
    (hG : ∀ z : K₁.Dart, z.1.1 = u₁ → T.toMap.edge z ∉ Γ) {j' : Rm → K₂.Dart}
    (h' : IsBandIn Sh T'.toMap T'.orientation T'.base (T'.colours Y)
      {a : K₂.OrdEdge | ∃ b ∈ Γ, q' a.1.1 = q b.1.1 ∧ q' a.1.2 = q b.1.2} j'
      fun i => Sum.inr (σ i))
    (hs' : h'.cutRim.IsCutSphere k C T'.orientation T'.base) :
    ∃ h : IsBandIn Sh T.toMap T.orientation T.base (T.colours Y) Γ
        (fun b => ι₁ (ιv (κ (j' b)))) fun i => Sum.inr (σ i),
      h.cutRim.IsCutSphere k C T.orientation T.base := by
  have hΓ : T.toMap.edge dT ∉ Γ := hG _ hdT
  obtain ⟨A₁, Γ₁, hk₁, hk₂⟩ := exists_keepsSpine_mergeVertex T T' hq hq' hdisc hc₁ he hE hι hx
    hx' hu hY₁ hG (Γ₀ := hc₁.1.edgeMap ⁻¹' Γ) fun _ => Iff.rfl
  obtain ⟨b₀', b₂, hy, hz, -, hb, -, hb₂⟩ :=
    exists_mergeBases T T' hq hq' hdisc hc₁ he hE hι hx hx' hu hb₁ hY₁ hnone₁
  have hk₀ := IsBandIn.keepsSpine hc₁ hnone₁ hΓ (Γ' := hc₁.1.edgeMap ⁻¹' Γ) fun _ => Iff.rfl
  have h₁ := h'.cutRim.of_erase hk₂
  have h₀ := h₁.of_eraseVertex hk₁
  have hcut := h₀.of_erase hk₀
  have hsphere : hcut.IsCutSphere k C T.orientation T.base :=
    hcut.isCutSphere_rebase (base := b₁) ((hcut.isCutSphere_erase_iff h₀ hc₁ hk₀ fun _ => rfl).2
      (h₀.isCutSphere_rebase (base := b₀') ((h₀.isCutSphere_mergeVertex_iff h₁ h'.cutRim hk₁ hk₂
        (fun _ => rfl) (fun _ => rfl) (isMerged_mergeVertex T hc₁ he hx hx')
        (orientation_mergeVertex T T' hq hq' hc₁ hι) hy hz hb hdim).2
        (h'.cutRim.isCutSphere_rebase (base' := b₂) hs'))))
  revert hcut
  simp only [← hY₁]
  intro hcut hsphere
  refine ⟨⟨hcut, fun b => ?_, fun _ _ e => h'.disc_injective (congrArg Sum.inr (Sum.inr.inj e)),
    fun i => h'.colour_eq i, fun f hf => ?_, fun i => ?_⟩, hsphere⟩
  · rw [← h'.sign_eq b, T'.orientation.2, T.orientation.2,
      orientation_mergeVertex T T' hq hq' hc₁ hι, hc₁.2.1]
  · rcases f with t | i
    · exact absurd rfl hf
    · exact h'.exists_disc (Sum.inr i) hf |>.imp fun _ e => congrArg Sum.inr (Sum.inr.inj e)
  · have hinj : Function.Injective fun d : K₁.Dart => (q d.1.1, q d.1.2) := fun d d' e =>
      Subtype.ext (Prod.ext (hq.injective (Prod.ext_iff.1 e).1)
        (hq.injective (Prod.ext_iff.1 e).2))
    refine List.map_injective_iff.2 hinj ?_
    rw [hdisc, ← h'.side_eq i, List.map_map, List.map_map]
    exact List.map_congr_left fun b _ =>
      (Prod.ext (hι (j' b)).2 (hι (j' b)).1 : (_, _) = (_, _))

end ShortProofs.TuraevViroExtended

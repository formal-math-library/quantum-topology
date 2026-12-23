/-
A band before a merge of a triangulated surface.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandSplit
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.FlipRealised
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Proofs.MergeErasure

/-!
# A band and a split of a triangle inside it

A band on the surface after a merge whose spine has the edges `Γ`, renamed, comes from a band
with the spine `Γ` on the surface before it.

## Main results

* `IsBistellar.exists_band_split`: the band before a merge.
-/

open CategoryTheory MonoidalCategory TensorCat StringNet PreAbstractSimplicialComplex TuraevViro

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {n n' : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {K' : PreAbstractSimplicialComplex (Fin n')}
  {P' : Set (Fin 3 → Fin n')} {v' : ι → Fin n'} {S : DiscClosure K P v}
  {S' : DiscClosure K' P' v'} {a b c x : Fin n} {φ : Fin n' → Fin n}
  {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {Rm : Type} [Finite Rm] {ι'' : Type*} {Sh : BandShape C Rm ι''}

open Classical in
/-- **A band before a merge**: with the three edges at the merged vertex `x` off the spine. -/
theorem IsBistellar.exists_band_split (h : IsBistellar K K' {a, b, c} {x} φ)
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    (hpos : ∀ t : Fin 3 → Fin n', StrictMono t → Finset.univ.image (φ ∘ t) ∈ K.faces →
      (t ∈ P' ↔ φ ∘ t ∈ P))
    (hdisc : ∀ j, (walk S'.toMap (S'.base.1 (Sum.inr j))).map (fun y => (φ y.1.1, φ y.1.2)) =
      (walk S.toMap (S.base.1 (Sum.inr j))).map fun y => (y.1.1, y.1.2))
    (Y : ι → Center C) {Γ : Set K.OrdEdge} {j' : Rm → K'.Dart} {σ : ι'' → ι}
    (hΓ : ∀ y : K.Dart, y.1.1 = x → S.toMap.edge y ∉ Γ)
    (h' : IsBandIn Sh S'.toMap S'.orientation S'.base (S'.colours Y) (renamedEdges K' φ Γ) j'
      fun i => Sum.inr (σ i))
    (hs' : h'.cutRim.IsCutSphere k C S'.orientation S'.base) :
    ∃ (j : Rm → K.Dart)
      (hband : IsBandIn Sh S.toMap S.orientation S.base (S.colours Y) Γ j
        fun i => Sum.inr (σ i)),
      hband.cutRim.IsCutSphere k C S.orientation S.base ∧
      ∀ b, φ (j' b).1.1 = (j b).1.1 ∧ φ (j' b).1.2 = (j b).1.2 := by
  obtain ⟨dT, tc, htc, hc, hdT⟩ := h.exists_dart_face_merge (S := S)
  wlog hdT' : dT.1 = (x, a) generalizing a b
  · simp only [Finset.insert_comm a b, Finset.pair_comm a b] at h hc ⊢
    exact this h hc hdT.symm (hdT.resolve_left hdT')
  obtain ⟨D₀, V₀, E₀, F₀, _, M₀, o₀, ι₁, b₁, b₀, hc₁, D₁, V₁, E₁, F₁, _, M₁, ιv, dv, ιe, xe,
    ⟨hV, hE⟩, -, ⟨hx₁, hx₂⟩, hι, hb₁, hcol⟩ := h.exists_mergeErasure hpos hdisc hdT' htc hc
  obtain ⟨Y₀, hY₁, hnone₁⟩ := hcol Y
  obtain ⟨hband, hs⟩ := IsBandIn.exists_of_mergeVertex S S' (q := id) strictMono_id
    h.strictMono (fun j => (hdisc j).symm) hc₁ hV hE (fun y => ⟨(hι y).1.symm, (hι y).2.symm⟩)
    (congrArg Prod.fst hdT') hx₁ hx₂ (h.merge_notMem_range (S' := S')) hdim hb₁ hY₁ hnone₁ hΓ
    h' hs'
  exact ⟨_, hband, hs, fun b => hι (j' b)⟩

end ShortProofs.TuraevViroExtended

/-
Going back along the erasure of an edge.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergedBands

/-!
# The inverse of an erasure passes bands

The erasure of an edge between two ordinary 2-cells is an isomorphism of coloured graphs.  Its
inverse keeps fixed graphs, and a band below has above it the same band.  The darts above are read
below by a retraction that sends the erased edge off the spine.

## Main results

* `passesBands_eraseEdge_symm`: the statement.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours leftDualColours_faceMap_face eraseEdgeNetEquiv
  eraseEdgeNetEquiv_comp_loops)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D} {o : Orientation M}
  {o' : Orientation M'} {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}} {Y' : F' → Option (Center C)}

omit [IsSpherical C] in
/-- **Adding an edge back passes bands.** -/
theorem passesBands_eraseEdge_symm (hc : EraseCompatible M M' ι d o o' base.1 base'.1)
    (hd : Y' (hc.1.faceMap (M.face d)) = none) {Γ' : Set E'} {r : D → D'}
    (hr : ∀ y, r (ι y) = y) (hrd : M'.edge (r d) ∉ Γ') (hrd' : M'.edge (r (M.flip d)) ∉ Γ') :
    PassesBands k C M' o' base' Y' Γ' M o base (fun f => Y' (hc.1.faceMap f)) r 0
      (eraseEdgeNetEquiv k hc (leftDualColours_faceMap_face hc Y' hd)).symm.toLinearMap := by
  refine ⟨fun z hz => ?_, fun {Rm} _ {κ} _ {S Γ₀ j disc} h hsub hs => ?_⟩
  · rw [← map_fixedNets_of_equiv k
      (eraseEdgeNetEquiv k hc (leftDualColours_faceMap_face hc Y' hd)) hc.1.vertEquiv
      fun p X => ?_] at hz
    · obtain ⟨y, hy, rfl⟩ := hz
      simpa using hy
    · refine (eraseEdgeNetEquiv_comp_loops k hc _ (loopAt (hc.1.vertEquiv p) X)).trans ?_
      congr 2
      funext v
      by_cases hv : v = p
      · subst hv
        rw [loopAt_of_eq rfl, loopAt_of_eq rfl]
      · rw [loopAt_of_ne (fun h => hv (hc.1.vertEquiv.injective h)), loopAt_of_ne hv]
  have hdisc : ∀ i, ι (base'.1 (disc i)) ≠ (M.rot⁻¹ * M.flip) d := fun i e => by
    have h₁ : Y' (disc i) = none := by rw [hc.eq_faceMap_of_new _ e, hd]
    exact Option.some_ne_none _ ((h.colour_eq i).symm.trans h₁)
  set disc₀ : κ → F := fun i => M.face (ι (base'.1 (disc i))) with hdisc₀
  have hfm : (fun i => hc.1.faceMap (disc₀ i)) = disc :=
    funext fun i => hc.faceMap_face_base' (disc i)
  have hd₀ : M.edge d ∉ hc.1.edgeMap '' Γ₀ := by
    rintro ⟨e, -, he⟩
    exact (hc.1.range_edgeMap ▸ (⟨e, rfl⟩ : hc.1.edgeMap e ∈ Set.range hc.1.edgeMap) :
      hc.1.edgeMap e ∈ ({M.edge d}ᶜ : Set E)) he
  have hΓ₀ : ∀ e, e ∈ Γ₀ ↔ hc.1.edgeMap e ∈ hc.1.edgeMap '' Γ₀ :=
    fun e => (hc.1.edgeMap_injective.mem_set_image).symm
  have h₁ : IsBandIn S M' o' base' Y' Γ₀ j fun i => hc.1.faceMap (disc₀ i) := by
    rw [hfm]
    exact h
  have h₂ := h₁.of_erase hc hd hd₀ hΓ₀
  have hs₂ : h₂.cutRim.IsCutSphere k C o base :=
    (h₂.cutRim.isCutSphere_erase_iff h₁.cutRim hc (IsBandIn.keepsSpine hc hd hd₀ hΓ₀)
      fun _ => rfl).2 hs
  refine ⟨_, _, disc₀, h₂, hs₂, fun y => ?_, fun b => hr _, fun i => ?_,
    fun g θ q w _ z => ?_⟩
  · by_cases hy : y ∈ Set.range ι
    · obtain ⟨x, rfl⟩ := hy
      rw [hr, ← hc.1.edgeMap_edge, ← hΓ₀]
    · rcases hc.1.mem_of_notMem_range hy with rfl | rfl
      · exact iff_of_false hd₀ fun e => hrd (hsub e)
      · rw [M.edge_flip_eq]
        exact iff_of_false hd₀ fun e => hrd' (hsub e)
  · rw [hdisc₀, hc.base_old _ (hdisc i), hr]
  rw [pow_zero, one_mul]
  have same : ∀ (disc' : κ → F') (_ : disc' = disc) (h' : IsBandIn S M' o' base' Y' Γ₀ j disc')
      (hs' : h'.cutRim.IsCutSphere k C o' base'),
      h'.bandNet hs' g θ q w z = h.bandNet hs g θ q w z := by
    rintro _ rfl h' hs'
    rfl
  refine Eq.trans ?_ (h₂.bandNet_eraseEdge hc hd rfl h₁ hd₀ hΓ₀ (fun _ => rfl) hs₂ hs g θ q w _)
  refine (same _ hfm h₁ hs).symm.trans (congrArg (h₁.bandNet hs g θ q w) ?_)
  refine Eq.trans ?_ (congrArg _ (LinearMap.congr_fun extendedPrecomp_id _).symm)
  exact ((eraseEdgeNetEquiv k hc _).apply_symm_apply z).symm

end ShortProofs.TuraevViroExtended

/-
A band above the erasure of a vertex of valency two.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandVertexErase

/-!
# A band above the erasure of a vertex

A band on the map with a vertex of valency two erased, whose spine avoids the merged edge, is the
band after the erasure of one on the old map.

## Main results

* `IsBandIn.of_eraseVertex`: the band above.
-/

universe v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {Rm : Type t} {κ : Type*} {S : BandShape C Rm κ}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {ι : D' → D} {d : D}
  {o : Orientation M} {o' : Orientation M'}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}
  {base' : {b : F' → D' // ∀ f, M'.face (b f) = f}}
  {Y : F → Option (Center C)} {Γ : Set E} {Γ' : Set E'} {j' : Rm → D'} {disc' : κ → F'}

/-- **The band above the erasure of a vertex of valency two inside it.** -/
theorem IsBandIn.of_eraseVertex (he : M.IsVertexErasure M' ι d)
    (ho : ∀ x, o'.1 x = o.1 (ι x))
    (hbase : ∀ f, base.1 (M.face (ι (base'.1 f))) = ι (base'.1 f))
    (h : IsBandIn S M' o' base' (fun f => Y (M.face (ι (base'.1 f)))) Γ' j' disc')
    (hk : KeepsSpineVertex he {f | Y f = none} Γ
      {f | Y (M.face (ι (base'.1 f))) = none} Γ') :
    IsBandIn S M o base Y Γ (fun b => ι (j' b)) fun i => M.face (ι (base'.1 (disc' i))) := by
  have hψ : ∀ f, ∃ f', M.face (ι (base'.1 f')) = f := fun f =>
    ⟨he.faceEquiv.symm f, by rw [← he.faceEquiv_face, base'.2, Equiv.apply_symm_apply]⟩
  have hflip : ∀ b, M.flip (ι (j' b)) = ι (M'.flip (j' b)) := fun b =>
    (hk.flip_apply_of_mem ((hk.edge_mem_iff _).1 (h.cutRim.edge_rim b))).symm
  refine ⟨h.cutRim.of_eraseVertex hk, fun b => ?_, fun a b e => ?_, fun i => h.colour_eq i,
    fun f hf => ?_, fun i => ?_⟩
  · rw [hflip, ← ho, h.sign_eq]
  · refine h.disc_injective ?_
    rw [← base'.2 (disc' a), ← base'.2 (disc' b), he.face_eq_iff]
    exact e
  · obtain ⟨f', rfl⟩ := hψ f
    obtain ⟨i, hi⟩ := h.exists_disc f' hf
    exact ⟨i, congrArg (fun g => M.face (ι (base'.1 g))) hi⟩
  · have hw : ∀ x ∈ walk M' (base'.1 (disc' i)), sides M (isMerged M ι d x) (ι x) = [ι x] :=
      fun x hx => by
        have hne : Y (M.face (ι (base'.1 (M'.face x)))) ≠ none := by
          rw [((mem_walk_iff M' _ _).1 hx).trans (base'.2 _), h.colour_eq i]
          exact Option.some_ne_none _
        have hxΓ : M'.edge x ∈ Γ' := by_contra fun e => hne (h.cutRim.face_mem x e)
        rw [hk.isMerged_eq_false ((hk.edge_mem_iff x).1 hxΓ)]
        rfl
    have hwalk : walk M (base.1 (M.face (ι (base'.1 (disc' i))))) =
        (walk M' (base'.1 (disc' i))).map ι := by
      rw [hbase, walk_eq_flatMap_sides he, List.flatMap_congr hw]
      exact List.flatMap_pure_eq_map _ _
    rw [hwalk, ← h.side_eq i, List.map_map]
    exact List.map_congr_left fun b _ => hflip b

end ShortProofs.TuraevViroExtended

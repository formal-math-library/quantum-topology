/-
Two 2-cells merged along a loop.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorErasures
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandVertexLift
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LoopMergeValue
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.LoopSubdivision

/-!
# Two 2-cells merged along a loop

A loop off the spine between two ordinary 2-cells cannot be erased, as its ends are one vertex.
It is cut by a vertex; its first half is erased and the other half is an edge with a free end,
which is removed.  The composite contracts the two vertices along the loop, keeps fixed graphs
and keeps the functionals of bands.

## Main results

* `exists_loopMerge`: the merged decomposition and the map of coloured graphs.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet Equiv
open TuraevViro.Excision (leftDualColours leftDualColours_faceMap_face
  base_eq_of_leftDualColours_ne_none)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}

open Classical in
/-- **Two 2-cells merged along a loop off the spine.** -/
theorem exists_loopMerge
    (hdim : PivotalCategoryB.categoryDim k (fun i : SimpleClass C => i.out) ≠ 0)
    {d : D} (hloop : M.vert (M.flip d) = M.vert d) (hne : M.face d ≠ M.face (M.flip d))
    (hY₁ : Y (M.face d) = none) (hY₂ : Y (M.face (M.flip d)) = none)
    (hb₁ : base.1 (M.face d) = d) (hb₂ : base.1 (M.face (M.flip d)) = M.flip d)
    (hd : M.edge d ∉ Γ)
    {K₁ K₂ : List D} (hw₁ : walk M d = d :: K₁) (hw₂ : walk M (M.flip d) = M.flip d :: K₂)
    (hK : ∃ x ∈ K₁ ++ K₂, M.vert x ≠ M.vert d) :
    ∃ (D' V' E' F' : Type t) (_ : Finite D') (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
      (Y' : F' → Option (Center C)) (ι : D' → D) (em : E' → E) (g : F')
      (hM : HasMergedCell M M' ι o o' base.1 base'.1 em g (K₁ ++ K₂))
      (hg : leftDualColours Y' g = none)
      (hY' : ∀ f, f ≠ g →
        leftDualColours Y (M.face (ι (base'.1 f))) = leftDualColours Y' f)
      (L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M' o' base'.1 (leftDualColours Y')),
      Set.range ι = {d, M.flip d}ᶜ ∧
      (∀ f, f ≠ g → M.face (ι (base'.1 f)) ≠ M.face d ∧
        M.face (ι (base'.1 f)) ≠ M.face (M.flip d)) ∧
      (∀ (X : E → C) (ψ : ∀ f, discSource (leftDualColours Y f) ⟶ boundaryWord M o base.1 X f)
        (p₁ : boundaryWord M o base.1 X (M.face d) = listObj (leg M o X) (d :: K₁))
        (p₂ : boundaryWord M o base.1 X (M.face (M.flip d)) =
          listObj (leg M o X) (M.flip d :: K₂)),
        L (extendedMk k M o base.1 (leftDualColours Y) X ψ) =
          extendedMk k M' o' base'.1 (leftDualColours Y') (fun e => X (em e))
            (hM.vertices hg hY' X
              ((hollowVertex (leftDualColours Y) ψ (M.face (M.flip d)) ≫ eqToHom p₂) ≫
                contractLeg (legPairing o X d)
                    (hollowVertex (leftDualColours Y) ψ (M.face d) ≫ eqToHom p₁) ▷
                  listObj (leg M o X) K₂ ≫ (appIso (leg M o X) K₁ K₂).inv) ψ)) ∧
      PassesBands k C M o base Y Γ M' o' base' Y' ι 0 L := by
  -- the loop cut by a vertex
  obtain ⟨V₁, E₁, F₁, M₁, o₁, base₁, he, ho, hbase, hflip, hfalse, hrot, hmerged, hv, hf, hv₁,
    hv₂⟩ := exists_subdivided o base hne hw₁ hw₂
  obtain ⟨Y₁, rfl⟩ : ∃ Y₁ : F₁ → Option (Center C),
      Y = fun f => Y₁ (M₁.face (Sum.inl (base.1 f))) :=
    ⟨fun f => Y (he.faceEquiv.symm f), funext fun f => congrArg Y (by
      rw [← he.faceEquiv_face, base.2, Equiv.symm_apply_apply])⟩
  have hm : isMerged M₁ Sum.inl (Sum.inr false) d = true := (hmerged d).2 (Or.inl rfl)
  have hz : (Sum.inl (M.flip d) : D ⊕ Bool) = M₁.flip (Sum.inr false) := hfalse.symm
  have hv₂' : walk M₁ (M₁.flip (Sum.inr false)) =
      M₁.flip (Sum.inr false) :: M₁.flip (Sum.inl d) :: K₂.map Sum.inl := by
    rw [hfalse, hflip]
    exact hv₂
  have hab : (M₁.rot⁻¹ * M₁.flip) (Sum.inl d) = Sum.inr false := by
    rw [Perm.mul_apply, hflip, Perm.inv_eq_iff_eq, hrot]
  have hba : (M₁.rot⁻¹ * M₁.flip) (M₁.flip (Sum.inr false)) = M₁.flip (Sum.inl d) := by
    rw [Perm.mul_apply, M₁.flip_flip, hflip, Perm.inv_eq_iff_eq, ← hrot, he.rot_rot]
  have hK' : ∀ y, y ∈ K₁ ∨ y ∈ K₂ → y ≠ d ∧ y ≠ M.flip d := fun y hy => by
    rcases hy with hy | hy
    · exact ne_of_mem_word hne hw₁ hy
    · have := ne_of_mem_word (by rw [M.flip_flip]; exact hne.symm) hw₂ hy
      rw [M.flip_flip] at this
      exact this.symm
  have hKm : ∀ y, y ∈ K₁ ∨ y ∈ K₂ → isMerged M₁ Sum.inl (Sum.inr false) y = false := fun y hy =>
    Bool.eq_false_iff.2 fun h => ((hmerged y).1 h).elim (hK' y hy).1 (hK' y hy).2
  have hba₁ : base₁.1 (M₁.face (Sum.inl d)) = Sum.inl d := by
    simpa only [hb₁] using hbase (M.face d)
  have hfb : M₁.face (M₁.flip (Sum.inl d)) = M₁.face (Sum.inl (base.1 (M.face (M.flip d)))) := by
    rw [hb₂, ← hba, hz]
    exact ((M₁.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
  have hne₁ : M₁.face (Sum.inl d) ≠ M₁.face (M₁.flip (Sum.inl d)) := by rwa [hflip]
  have hn₁ : Y₁ (M₁.face (Sum.inl d)) = none := by simpa only [hb₁] using hY₁
  have hn₂ : Y₁ (M₁.face (M₁.flip (Sum.inl d))) = none := by
    rw [hfb]
    exact hY₂
  -- its first half erased
  let b₁ : F₁ → D ⊕ Bool :=
    Function.update base₁.1 (M₁.face (M₁.flip (Sum.inl d))) (M₁.flip (Sum.inl d))
  have hb₁f : ∀ f, M₁.face (b₁ f) = f := fun f => by
    by_cases e : f = M₁.face (M₁.flip (Sum.inl d))
    · simp [b₁, e]
    · simp [b₁, e, base₁.2]
  have hoff : ∀ f, f ≠ M₁.face (M₁.flip (Sum.inl d)) → base₁.1 f = b₁ f := fun f e => by
    simp [b₁, e]
  have hdisc : ∀ f, Y₁ f ≠ none → base₁.1 f = b₁ f := fun f e => hoff f fun e' => e (e' ▸ hn₂)
  obtain ⟨D₂, V₂, E₂, F₂, _, M₂, ι₂, hee⟩ :=
    M₁.exists_isEdgeErasure (d := Sum.inl d) (by rwa [hflip]) hne₁
  obtain ⟨b₂, hc⟩ := exists_eraseCompatible hee o₁ hb₁f
    ((hoff _ hne₁).symm.trans hba₁) (by simp [b₁])
  obtain ⟨Y₂, hY₁₂⟩ := exists_colour_faceMap hc.1 Y₁ hn₁ hn₂
  have hd₂ : Y₂ (hc.1.faceMap (M₁.face (Sum.inl d))) = none := (hY₁₂ _).trans hn₁
  -- the spines
  have hspine : ∀ Γ₀ ⊆ Γ,
      (∀ x, M₁.edge (Sum.inl x) ∈ {e | ∃ y, M₁.edge (Sum.inl y) = e ∧ M.edge y ∈ Γ₀} ↔
          M.edge x ∈ Γ₀) ∧
        M₁.edge (Sum.inr false) ∉ {e | ∃ y, M₁.edge (Sum.inl y) = e ∧ M.edge y ∈ Γ₀} ∧
        M₁.edge (Sum.inr true) ∉ {e | ∃ y, M₁.edge (Sum.inl y) = e ∧ M.edge y ∈ Γ₀} := by
    intro Γ₀ hsub
    refine ⟨fun x => ⟨fun ⟨y, e, hy⟩ => ?_, fun hx => ⟨x, rfl, hx⟩⟩, fun ⟨y, e, hy⟩ => ?_,
      fun ⟨y, e, hy⟩ => ?_⟩
    · rcases (M₁.edge_eq_iff _ _).1 e with e | e
      · rwa [Sum.inl_injective e]
      · by_cases hy' : isMerged M₁ Sum.inl (Sum.inr false) y = true
        · rcases (hmerged y).1 hy' with rfl | rfl
          · rw [hflip] at e
            exact absurd e Sum.inl_ne_inr
          · exact absurd hy fun h => hd (hsub (by rwa [M.edge_flip_eq] at h))
        · rw [← he.flip_apply y (fun e' => hy' ((hmerged y).2 (Or.inr
              (Sum.inl_injective (e'.trans hfalse))))) fun e' => hy' ((hmerged y).2 (Or.inl
                (Sum.inl_injective (e'.trans (by rw [hrot, ← hflip, M₁.flip_flip])))))] at e
          rwa [Sum.inl_injective e, M.edge_flip_eq]
    · rcases (M₁.edge_eq_iff _ _).1 e.symm with e | e
      · exact Sum.inl_ne_inr e
      · rw [hfalse] at e
        exact hd (hsub (by rwa [Sum.inl_injective e, M.edge_flip_eq] at hy))
    · rcases (M₁.edge_eq_iff _ _).1 e.symm with e | e
      · exact Sum.inl_ne_inr e
      · rw [← hflip, M₁.flip_flip] at e
        exact hd (hsub (Sum.inl_injective e ▸ hy))
  obtain ⟨hΓ₁, hΓfalse, hΓtrue⟩ := hspine Γ subset_rfl
  -- the second half, an edge with a free end
  obtain ⟨u, hu⟩ : ∃ u, ι₂ u = Sum.inr false :=
    hc.1.exists_eq Sum.inr_ne_inl (by rw [hflip]; simp)
  have hflipu : ι₂ (M₂.flip u) = M₁.flip (Sum.inr false) := by rw [hc.1.flip_apply, hu]
  have hnew : ι₂ (b₂ (M₂.face u)) = (M₁.rot⁻¹ * M₁.flip) (Sum.inl d) := by
    refine (hc.new_iff _).1 ?_
    rcases (hc.1.face_eq_iff _ _).1 (hc.2.2.2.2.1 (M₂.face u)) with e | ⟨e, -⟩
    · refine Or.inl (e.trans ?_)
      rw [hu, ← hab]
      exact ((M₁.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
    · exact e.imp Eq.symm Eq.symm
  have hbu : b₂ (M₂.face u) = u := hc.1.injective (hnew.trans (hab.trans hu.symm))
  obtain ⟨W, hwu, hW⟩ : ∃ W, walk M₂ u = u :: W ++ [M₂.flip u] ∧
      W.map ι₂ = K₁.map Sum.inl ++ K₂.map Sum.inl := by
    have h := hc.map_walk_new _ hnew
    rw [hbu, hv₁, walk_of_eq_append (L₁ := [M₁.flip (Sum.inr false)]) hv₂'] at h
    have h' : (walk M₂ u).map ι₂ = ι₂ u :: ((K₁.map Sum.inl ++ K₂.map Sum.inl) ++
        [ι₂ (M₂.flip u)]) := by
      rw [h, hu, hflipu]
      simp
    obtain ⟨x, R, hxR, hx, hR⟩ := List.map_eq_cons_iff.1 h'
    obtain ⟨W, T, rfl, hW, hT⟩ := List.map_eq_append_iff.1 hR
    obtain ⟨y, S, rfl, hy, hS⟩ := List.map_eq_cons_iff.1 hT
    obtain rfl := List.map_eq_nil_iff.1 hS
    exact ⟨W, by rw [hxR, hc.1.injective hx, hc.1.injective hy]; rfl, hW⟩
  have hnu : Y₂ (M₂.face u) = none := by rw [hc.eq_faceMap_of_new _ hnew, hd₂]
  have hWv : ∃ x ∈ W, M₂.vert x ≠ M₂.vert (M₂.flip u) := by
    obtain ⟨x, hx, hxv⟩ := hK
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ W, ι₂ y = Sum.inl x := by
      rw [← List.mem_map, hW, ← List.map_append]
      exact List.mem_map.2 ⟨x, hx, rfl⟩
    refine ⟨y, hy, fun e => hxv ?_⟩
    rw [hc.1.vert_eq_iff, hyx, hflipu, ← hz, ← he.vert_eq_iff] at e
    exact e.trans hloop
  -- the moves
  have hR := (BandMoves.rebase (k := k) o₁ {e | ∃ y, M₁.edge (Sum.inl y) = e ∧ M.edge y ∈ Γ}
    (base₂ := ⟨b₁, hb₁f⟩) hdisc).trans
      (BandMoves.eraseEdge (k := k) (base := ⟨b₁, hb₁f⟩) (base' := ⟨b₂, hc.2.2.2.2.1⟩) hc
        (fun f => (hY₁₂ f).symm) hd₂ (fun h => hd ((hΓ₁ d).1 h))
        (Γ' := {e | hc.1.edgeMap e ∈ {e | ∃ y, M₁.edge (Sum.inl y) = e ∧ M.edge y ∈ Γ}})
        fun _ => Iff.rfl)
  have hu₂ : M₂.edge u ∉
      {e | hc.1.edgeMap e ∈ {e | ∃ y, M₁.edge (Sum.inl y) = e ∧ M.edge y ∈ Γ}} := fun h => by
    rw [Set.mem_ofPred_eq, hc.1.edgeMap_edge, hu] at h
    exact hΓfalse h
  obtain ⟨D', V', E', F', _, M', o', base', Y', ι', em', g, hM₂, hg, hY₂', P, hrange, hne₂, hP,
    hPB⟩ := exists_pendantRemoval k (base := ⟨b₂, hc.2.2.2.2.1⟩) (o := restrictOrientation hee o₁)
      (Y := Y₂) hdim hnu hbu hwu hu₂ hWv
  have hQ := (hR.passesBands hdim).trans (fun x => hR.mem_spine x) hPB
  -- the darts left
  have hout : ∀ y, ∃ x, Sum.inl x = ι₂ (ι' y) ∧ x ≠ d ∧ x ≠ M.flip d := by
    intro y
    have hy : ι' y ∉ ({u, M₂.flip u} : Set D₂) := fun h => by
      have : ι' y ∈ Set.range ι' := ⟨y, rfl⟩
      rw [hrange] at this
      exact this h
    rcases hx : ι₂ (ι' y) with x | s
    · refine ⟨x, rfl, fun e => hc.1.ne_left _ (by rw [hx, e]), fun e => hy (Or.inr ?_)⟩
      exact hc.1.injective (by rw [hx, e, hflipu, hz])
    · cases s
      · exact absurd (Or.inl (hc.1.injective (hx.trans hu.symm))) hy
      · exact absurd (hx.trans hflip.symm) (hc.1.ne_right _)
  choose ιt hιt hιd hιd' using hout
  have hnm : ∀ y, isMerged M₁ Sum.inl (Sum.inr false) (ιt y) = false := fun y =>
    Bool.eq_false_iff.2 fun h => ((hmerged _).1 h).elim (hιd y) (hιd' y)
  have hflipt : ∀ y, ιt (M'.flip y) = M.flip (ιt y) := fun y => Sum.inl_injective (by
    rw [hιt, hM₂.flip_apply, hc.1.flip_apply, ← hιt, ← he.flip_apply _
      (fun e => hιd' y (Sum.inl_injective (e.trans hfalse)))
      fun e => hιd y (Sum.inl_injective (e.trans (by rw [hrot, ← hflip, M₁.flip_flip])))])
  have hold₂ : ∀ f, f ≠ g → b₂ (M₂.face (ι' (base'.1 f))) = ι' (base'.1 f) :=
    fun f hf => hM₂.base_old f hf
  have hcell : ∀ f, f ≠ g → b₁ (M₁.face (Sum.inl (ιt (base'.1 f)))) = Sum.inl (ιt (base'.1 f)) ∧
      M₁.face (Sum.inl (ιt (base'.1 f))) ≠ M₁.face (Sum.inl d) ∧
      M₁.face (Sum.inl (ιt (base'.1 f))) ≠ M₁.face (M₁.flip (Sum.inl d)) := by
    intro f hf
    have hold : ι₂ (b₂ (M₂.face (ι' (base'.1 f)))) ≠ (M₁.rot⁻¹ * M₁.flip) (Sum.inl d) :=
      fun e => by
        have e' : b₂ (M₂.face (ι' (base'.1 f))) = u :=
          hc.1.injective (e.trans (hab.trans hu.symm))
        exact hne₂ f hf (by rw [← e', hc.2.2.2.2.1])
    have hb := hc.base_old _ hold
    have hn := (hc.new_iff _).not.2 hold
    rw [hold₂ f hf, ← hιt] at hb hn
    exact ⟨hb, not_or.1 hn⟩
  have hb₀ : ∀ f, f ≠ g → base.1 (M.face (ιt (base'.1 f))) = ιt (base'.1 f) := fun f hf => by
    obtain ⟨h₁, h₂, h₃⟩ := hcell f hf
    rw [← hoff _ h₃] at h₁
    have h := hbase (M.face (ιt (base'.1 f)))
    rw [(he.face_eq_iff _ _).1 (base.2 _), h₁] at h
    exact Sum.inl_injective h.symm
  have hfaces : ∀ f, f ≠ g → M.face (ιt (base'.1 f)) ≠ M.face d ∧
      M.face (ιt (base'.1 f)) ≠ M.face (M.flip d) := fun f hf => by
    obtain ⟨-, h₂, h₃⟩ := hcell f hf
    refine ⟨fun e => h₂ ((he.face_eq_iff _ _).1 e), fun e => h₃ ?_⟩
    rw [hfb, hb₂]
    exact (he.face_eq_iff _ _).1 e
  have hM : HasMergedCell M M' ιt o o' base.1 base'.1
      (fun e => M.edge (ιt (Function.surjInv M'.edge_surjective e))) g (K₁ ++ K₂) := by
    refine ⟨fun x y e => hM₂.injective (hc.1.injective (by rw [← hιt, ← hιt, e])), hflipt,
      fun y => ?_, fun y => ?_, base'.2, ?_, hb₀, fun f hf => ?_, fun x hx => ?_⟩
    · rw [hM₂.orientation_eq, hc.2.1, ← hιt, ho]
    · rcases (M'.edge_eq_iff y _).1
        (Function.surjInv_eq M'.edge_surjective (M'.edge y)).symm with e | e
      · rw [e]
      · rw [e, hflipt, M.edge_flip_eq]
    · refine List.map_injective_iff.2 (Sum.inl_injective (β := Bool)) ?_
      rw [List.map_map, show Sum.inl ∘ ιt = ι₂ ∘ ι' from funext hιt, ← List.map_map,
        hM₂.walk_new, hW, List.map_append]
    · refine List.map_injective_iff.2 (Sum.inl_injective (β := Bool)) ?_
      obtain ⟨h₁, h₂, h₃⟩ := hcell f hf
      have hold : ι₂ (b₂ (M₂.face (ι' (base'.1 f)))) ≠ (M₁.rot⁻¹ * M₁.flip) (Sum.inl d) :=
        fun e => (not_or.2 ⟨h₂, h₃⟩) (by
          rw [hιt, ← hold₂ f hf]
          exact (hc.new_iff _).2 e)
      rw [List.map_map, show Sum.inl ∘ ιt = ι₂ ∘ ι' from funext hιt, ← List.map_map,
        hM₂.walk_old f hf, hc.map_walk_old _ hold, hold₂ f hf, ← hιt, h₁,
        walk_eq_flatMap_sides he, hb₀ f hf, List.map_eq_flatMap]
      refine List.flatMap_congr fun y hy => ?_
      have hy' : M.face y = M.face (ιt (base'.1 f)) := (mem_walk_iff M _ y).1 hy
      rw [Bool.eq_false_iff.2 fun h => ((hmerged y).1 h).elim
        (fun e => (hfaces f hf).1 (by rw [← hy', e]))
        fun e => (hfaces f hf).2 (by rw [← hy', e])]
      rfl
    · obtain ⟨-, h₂, h₃⟩ := hcell _ hx
      refine (he.face_eq_iff _ _).2 ?_
      rw [hιt] at h₂ h₃
      rw [hιt, hιt]
      exact ((hc.1.face_eq_iff _ _).1 (hM₂.face_old x hx)).resolve_right
        fun h => h.1.elim (fun e => h₂ e.symm) fun e => h₃ e.symm
  have hY' : ∀ f, f ≠ g →
      leftDualColours (fun f => Y₁ (M₁.face (Sum.inl (base.1 f)))) (M.face (ιt (base'.1 f))) =
        leftDualColours Y' f := fun f hf => by
    refine Eq.trans ?_ (hY₂' f hf)
    have e : Y₁ (M₁.face (Sum.inl (base.1 (M.face (ιt (base'.1 f)))))) =
        Y₂ (M₂.face (ι' (base'.1 f))) := by
      rw [hb₀ f hf, ← hc.1.faceMap_face, hY₁₂, ← hιt]
    exact congrArg (fun y : Option (Center C) =>
      (show Option (DrinfeldCenter C) from y).map fun Z => (ᘁZ : DrinfeldCenter C)) e
  -- the value on the cut loop
  have hw₁' : walk M (base.1 (M.face d)) = d :: K₁ := by rw [hb₁]; exact hw₁
  have hw₂' : walk M (base.1 (M.face (M.flip d))) = M.flip d :: K₂ := by rw [hb₂]; exact hw₂
  let Q := P ∘ₗ (extendedEraseEdgeNet k hc (leftDualColours_faceMap_face hc Y₂ hd₂) ∘ₗ
      extendedPrecomp (fun f => eqToHom (congrArg discSource
        (congrArg (fun Z => leftDualColours Z f) (funext fun f => (hY₁₂ f).symm)).symm))) ∘ₗ
    (extendedRebase k o₁ (fun f => (base₁.2 f).trans (hb₁f f).symm)
      (base_eq_of_leftDualColours_ne_none (base' := ⟨b₁, hb₁f⟩) Y₁ hdisc)).toLinearMap
  let U := extendedUnbundleNet k
    (Y := leftDualColours Y₁)
    (Y' := leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f))))
    he ho hbase base.2 fun _ => rfl
  have hval : ∀ (X : E₁ → C)
      (ψ : ∀ f, discSource (leftDualColours Y₁ f) ⟶ boundaryWord M₁ o₁ base₁.1 X f)
      (p₁ : boundaryWord M o base.1 (eraseVertexColour M₁ Sum.inl (Sum.inr false) o X) (M.face d) =
        listObj (leg M o (eraseVertexColour M₁ Sum.inl (Sum.inr false) o X)) (d :: K₁))
      (p₂ : boundaryWord M o base.1 (eraseVertexColour M₁ Sum.inl (Sum.inr false) o X)
          (M.face (M.flip d)) =
        listObj (leg M o (eraseVertexColour M₁ Sum.inl (Sum.inr false) o X))
          (M.flip d :: K₂)), _ :=
    fun X ψ p₁ p₂ => loopMerge_value (k := k) he ho hbase
      (Y := leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f))))
      (Y₁ := leftDualColours Y₁) (fun _ => rfl) (z := d) (a := Sum.inl d) (b := Sum.inr false)
      hm rfl hz hab hba hw₁' hw₂' hb₁ hb₂ (fun y hy => hKm y (Or.inl hy))
      (fun y hy => hKm y (Or.inr hy)) hv₁ hv₂' hc (fun f => (base₁.2 f).trans (hb₁f f).symm)
      hoff (base_eq_of_leftDualColours_ne_none (base' := ⟨b₁, hb₁f⟩) Y₁ hdisc)
      (fun f => congrArg (fun Z => leftDualColours Z f) (funext fun f => (hY₁₂ f).symm))
      (leftDualColours_faceMap_face hc Y₂ hd₂) hu hbu hW hM₂ hM hg hY₂' hY' hιt hnm hne₂ X ψ
      (congrArg (listObj _) ((congrArg (walk M₂) hbu).trans hwu)) p₁ p₂
  have hQmk : ∀ X ψ, Q (extendedMk k M₁ o₁ base₁.1 (leftDualColours Y₁) X ψ) = _ := fun X ψ =>
    (congrArg P ((congrArg _ ((congrArg _ (extendedRebase_mk k o₁ _ _ X ψ)).trans
      (extendedPrecomp_mk _ X _))).trans (extendedEraseEdgeNet_mk k hc _ X _))).trans
      ((hP _ _ (congrArg (listObj _) ((congrArg (walk M₂) hbu).trans hwu))).trans
        (hval X ψ (congrArg (listObj _) hw₁') (congrArg (listObj _) hw₂')))
  -- the value on the loop
  have hLmk : ∀ (X : E → C)
      (ψ : ∀ f, discSource (leftDualColours (fun f => Y₁ (M₁.face (Sum.inl (base.1 f)))) f) ⟶
        boundaryWord M o base.1 X f)
      (p₁ : boundaryWord M o base.1 X (M.face d) = listObj (leg M o X) (d :: K₁))
      (p₂ : boundaryWord M o base.1 X (M.face (M.flip d)) =
        listObj (leg M o X) (M.flip d :: K₂)),
      (Q ∘ₗ U) (extendedMk k M o base.1 _ X ψ) =
        extendedMk k M' o' base'.1 (leftDualColours Y')
          (fun e => X (M.edge (ιt (Function.surjInv M'.edge_surjective e))))
          (hM.vertices hg hY' X
            ((hollowVertex (leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f)))) ψ
                (M.face (M.flip d)) ≫ eqToHom p₂) ≫
              contractLeg (legPairing o X d)
                  (hollowVertex (leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f)))) ψ
                    (M.face d) ≫ eqToHom p₁) ▷
                listObj (leg M o X) K₂ ≫ (appIso (leg M o X) K₁ K₂).inv) ψ) := by
    intro X ψ p₁ p₂
    refine (congrArg Q (extendedUnbundleNet_mk k he ho hbase base.2 _ X ψ)).trans
      ((hQmk _ _).trans ?_)
    have hφ : (fun f => restrictVertices (Y := leftDualColours Y₁)
          (Y' := leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f)))) (fun _ => rfl)
          (extendedUnbundleVertex he ho hbase base.2 (fun _ => rfl) X ψ) f ≫
            (wordIso he ho hbase (unbundleColour he o X) f).hom) =
        fun f => ψ f ≫ listMap (fun x => signedMap (o.1 x) (unbundleIso he o X (M.edge x)).inv
          (unbundleIso he o X (M.edge x)).hom) (walk M (base.1 f)) := funext fun f => by
      refine (congrArg (· ≫ _) (congrFun (restrictVertices_extendVertices he base.2
        (fun _ => rfl) _) f)).trans ?_
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine Eq.trans (congrArg (fun φ => extendedMk k M' o' base'.1 (leftDualColours Y') _
      (hM.vertices hg hY' (eraseVertexColour M₁ Sum.inl (Sum.inr false) o (unbundleColour he o X))
        ((hollowVertex (leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f)))) φ
            (M.face (M.flip d)) ≫ eqToHom (congrArg (listObj _) hw₂')) ≫
          contractLeg (legPairing o _ d)
              (hollowVertex (leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f)))) φ
                (M.face d) ≫ eqToHom (congrArg (listObj _) hw₁')) ▷ listObj _ K₂ ≫
            (appIso _ K₁ K₂).inv) φ)) hφ) ?_
    exact extendedMk_mergedVertices_signedMap (k := k) hM hg hY' hw₁' hw₂'
      (fun e => (unbundleIso he o X e).symm) ψ p₁ p₂ _ _
  have hcomm : ∀ z, (Q ∘ₗ U) (extendedEraseVertexNet k
      (Y' := leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f))))
      he ho hbase base.2 (fun _ => rfl) z) = Q z := by
    intro z
    refine LinearMap.congr_fun (g := Q) (f := (Q ∘ₗ U) ∘ₗ extendedEraseVertexNet k
      (Y' := leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f))))
      he ho hbase base.2 (fun _ => rfl)) (extendedHom_ext fun X ψ => ?_) z
    exact (congrArg (Q ∘ₗ U) (extendedEraseVertexNet_mk k he ho hbase base.2 _ X ψ)).trans
      ((hLmk _ _ _ _).trans (hQmk X ψ).symm)
  refine ⟨D', V', E', F', _, M', o', base', Y', ιt, _, g, hM, hg, hY', Q ∘ₗ U, ?_, hfaces, hLmk,
    fun x hx => ?_, fun {Rm} _ {κ} _ {S Γ₀ j disc} h hsub hs => ?_⟩
  · ext x
    refine ⟨fun ⟨y, e⟩ h => ?_, fun hx => ?_⟩
    · subst e
      exact h.elim (hιd y) (hιd' y)
    · obtain ⟨y, hy⟩ := hc.1.exists_eq (y := Sum.inl x)
        (fun e => hx (Or.inl (Sum.inl_injective e))) (by rw [hflip]; simp)
      have hy' : y ∉ ({u, M₂.flip u} : Set D₂) := by
        rintro (e | e)
        · rw [e, hu] at hy
          exact Sum.inr_ne_inl hy
        · rw [e, hflipu, ← hz] at hy
          exact hx (Or.inr (Sum.inl_injective hy).symm)
      obtain ⟨y', rfl⟩ : y ∈ Set.range ι' := by rwa [hrange]
      exact ⟨y', Sum.inl_injective ((hιt y').trans hy)⟩
  · obtain ⟨T, hT, -⟩ := exists_eraseVertex_fixedNets k (C := C) he ho hbase base.2 hdim base₁.2
    obtain ⟨z, hz⟩ := (T (leftDualColours Y₁)).surjective ⟨x, hx⟩
    have hzx : extendedEraseVertexNet k
        (Y' := leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f))))
        he ho hbase base.2 (fun _ => rfl) z.1 = x :=
      (hT _ z).symm.trans (congrArg Subtype.val hz)
    rw [← hzx, hcomm]
    exact hQ.1 _ z.2
  · obtain ⟨hΓ₀, hfalse₀, htrue₀⟩ := hspine Γ₀ hsub
    have hk : KeepsSpineVertex he {f | Y₁ f = none}
        {e | ∃ y, M₁.edge (Sum.inl y) = e ∧ M.edge y ∈ Γ₀}
        {f | Y₁ (M₁.face (Sum.inl (base.1 f))) = none} Γ₀ := by
      refine ⟨hfalse₀, by rwa [hrot], ?_, ?_, fun x => ?_, fun x => (hΓ₀ x).symm⟩
      · show Y₁ _ = none
        rw [← hab, ← hn₁]
        exact congrArg Y₁ ((M₁.face_eq_iff _ _).2 ⟨1, by rw [zpow_one]⟩).symm
      · show Y₁ _ = none
        rw [hrot, ← hflip, hn₂]
      · simp only [Set.mem_ofPred_eq, IsBandIn.face_below (base' := base) he x]
    have h₁ := IsBandIn.of_eraseVertex (Y := Y₁) he ho hbase h hk
    have hs₁ := (h₁.cutRim.isCutSphere_eraseVertex_iff h.cutRim hk (fun _ => rfl) ho hbase hdim
      IsFusion.unit_end).2 hs
    obtain ⟨Γ', j', disc', h', hs', hm', hj', hd', hv'⟩ := hQ.2 h₁ (fun e he' => by
      obtain ⟨y, rfl, hy⟩ := he'
      exact ⟨y, rfl, hsub hy⟩) hs₁
    refine ⟨Γ', j', disc', h', hs', fun x => ?_, fun b => Sum.inl_injective ((hιt _).trans (hj' b)),
      fun i => Sum.inl_injective ((hιt _).trans ((hd' i).trans (hbase _))),
      fun g θ r w hw x => ?_⟩
    · rw [← hΓ₀, hιt]
      exact hm' x
    · have e₁ := IsBandIn.bandNet_eraseVertex r he h₁ h ho hbase hfalse₀
        (show M₁.edge (M₁.rot (Sum.inr false)) ∉ _ by rwa [hrot]) (fun x => (hΓ₀ x).symm)
        (fun _ => rfl) (fun _ => rfl) hs₁ hs g θ (w := w) (U x)
      have hEU := LinearMap.congr_fun (extendedEraseVertexNet_comp_extendedUnbundleNet k
        (C := C) (Y := leftDualColours Y₁)
        (Y' := leftDualColours fun f => Y₁ (M₁.face (Sum.inl (base.1 f))))
        he ho hbase base.2 fun _ => rfl) x
      rw [hv' g θ r w hw] at e₁
      refine mul_left_cancel₀ hw
        (((congrArg (fun y => w * h.bandNet hs g θ r w y) hEU).symm.trans e₁.symm).trans ?_)
      simp only [pow_zero, one_mul, Nat.zero_add, pow_one]
      rfl

end ShortProofs.TuraevViroExtended

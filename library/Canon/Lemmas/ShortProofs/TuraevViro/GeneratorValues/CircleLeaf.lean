/-
The loop that is left of the circle of one disc of a band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CircleChain
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainRebase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.MergedVertices

/-!
# The loop left of a circle

A chain that erases the vertices of a band down to its tree keeps, of the circle of a disc whose
sides are erased but one, a loop: it runs around the disc, which has one side, and bounds the one
2-cell without a colour on its other side.

## Main results

* `VertexChain.apply_flip_iff`: a property of edges that passes the erased vertices.
* `IsOneCellBand.colour_flip_eq_none`: one side of an edge is the cell of the band.
* `IsTreePathShape.exists_circleLeaf`: **the loop.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C]

section Invariant

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M} {o' : Orientation M'} {base : F → D}
  {base' : F' → D'} {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D}
  {l : List D} {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- A property of edges that the erased vertices pass holds for both ends of an edge below. -/
theorem VertexChain.apply_flip_iff (P : VertexChain k M o base Z M' o' base' Z' ι l T)
    {Φ : D → Prop} (hΦ : ∀ x, Φ (M.flip x) ↔ Φ x) (hl : ∀ v ∈ l, Φ (M.rot v) ↔ Φ v) (x : D') :
    Φ (ι (M'.flip x)) ↔ Φ (ι x) := by
  induction P with
  | refl => exact hΦ x
  | step h ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ v ι l T
    refine ih (Φ := fun y => Φ (κ y)) (fun y => ?_) (fun u hu => ?_) x
    · by_cases e₁ : κ y = M.flip v
      · rw [h.flip_apply_flip y e₁, e₁, hΦ, hΦ]
        exact hl v List.mem_cons_self
      by_cases e₂ : κ y = M.flip (M.rot v)
      · rw [h.flip_apply_flip_rot y e₂, e₂, hΦ, hΦ]
        exact (hl v List.mem_cons_self).symm
      rw [h.flip_apply y e₁ e₂, hΦ]
    · rw [h.rot_apply]
      exact hl _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hu))

end Invariant

variable [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  {Rm κ : Type t} [Finite Rm] {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}
  {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {o q : Orientation M} {o' : Orientation M'}
  {baseR base : {b : F → D // ∀ f, M.face (b f) = f}} {base' : F' → D'}
  {Y : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D} {Γ : Set E}
  {j : Rm → D} {disc : κ → F}

/-- One side of an edge is the cell of the band. -/
theorem IsOneCellBand.colour_flip_eq_none (h : IsOneCellBand k S pair b₀ M o baseR Y Γ j disc)
    {x : D} (hx : Y (M.face x) ≠ none) : Y (M.face (M.flip x)) = none := by
  obtain ⟨b | c, rfl⟩ := h.bijective_darts.2 x
  · exact absurd (h.band.cutRim.face_rim b) hx
  · show Y (M.face (M.flip (M.flip (j c.1)))) = none
    rw [M.flip_flip]
    exact h.band.cutRim.face_rim c.1

variable {U K V₀ : List Rm} {T : TreeShape} {σ p : Rm → Rm} {d : Rm → κ} {i : κ} {a : Rm}
  {L : extendedSpace k C M q base.1 (leftDualColours Y) →ₗ[k]
    extendedSpace k C M' o' base' Z'}

open Classical in
/-- **The loop left of the circle of a disc.** -/
theorem IsTreePathShape.exists_circleLeaf
    (hS : IsTreePathShape S pair (U ++ K ++ V₀) b₀ T σ p d)
    (h : IsOneCellBand k S pair b₀ M o baseR Y Γ j disc)
    (hb : ∀ f, Y f ≠ none → base.1 f = baseR.1 f) (ha : a ∈ T.leaves σ b₀)
    (hbase : base.1 (M.face (j a)) = j a) (hside : ∀ b, b ∈ S.side i ↔ b = a ∨ b ∈ K)
    (hK : ∀ b ∈ K, S.next b ∈ S.side i)
    (hoff : ∀ b ∈ U ++ V₀, b ∉ S.side i ∧ S.next b ∉ S.side i)
    (P : VertexChain k M q base.1 (leftDualColours Y) M' o' base' Z' ι
      ((U ++ K ++ V₀).map j) L) :
    ∃ (x : D') (c : F'), ι x = j a ∧ ι (base' c) = base.1 (disc i) ∧ M'.face x ≠ c ∧
      M'.face (M'.flip x) = c ∧ base' c = M'.flip x ∧ base' (M'.face x) = x ∧
      M'.vert (M'.flip x) = M'.vert x ∧ Z' (M'.face x) = none ∧
      (∀ y, Z' (M'.face y) = none → M'.face y = M'.face x) ∧
      ∀ y, M.face (ι y) = disc i ∨ M.face (M.flip (ι y)) = disc i → y = x ∨ y = M'.flip x := by
  have hbP := P.face_base' k base.2
  have hinj := P.injective k
  have hrim : ∀ b, Y (M.face (j b)) = none := fun b => h.band.cutRim.face_rim b
  have hdisc : Y (disc i) ≠ none := by
    rw [h.band.colour_eq]
    exact Option.some_ne_none _
  have hcol : ∀ y, Z' (M'.face y) = none ↔ Y (M.face (ι y)) = none := fun y => by
    rw [← P.colour_eq k base.2, (P.face_eq_iff k _ _).1 (hbP (M'.face y))]
    exact Option.map_eq_none_iff
  -- the tree sphere
  have hck : ∀ f, baseR.1 f ∈ Set.range ι := fun f => by
    by_cases hf : Y f = none
    · obtain rfl := h.eq_of_none f _ hf (hrim b₀)
      rw [h.base_root]
      exact (P.mem_range_iff k _).2 ((h.isKeptSide_iff b₀).1 hS.root_kept)
    · rw [← hb f hf]
      exact P.base_mem_range base.2 f
  obtain ⟨bT, LT, hbT, hbTY, PT, -⟩ := P.exists_rebase baseR.2
    (fun f => (base.2 f).trans (baseR.2 f).symm)
    (TuraevViro.Excision.base_eq_of_leftDualColours_ne_none Y hb) hck
  obtain ⟨f₀, hT, hword, -, -⟩ := hS.isTreeSphere_of_chain h PT
  have hmem : a ∈ List.iterate σ b₀ (T.len 0) := T.mem_word_of_mem_leaves _ _ ha
  obtain ⟨m, hm, rfl⟩ := List.mem_iterate.1 hmem
  set s := ⇑(M'.rot⁻¹ * M'.flip)
  set x := s^[m] (bT f₀)
  have hx : ι x = j (σ^[m] b₀) := hword m hm
  have : Nonempty D' := ⟨x⟩
  have hleaf : x ∈ T.leaves s (bT f₀) := by
    rw [← TreeShape.map_leaves σ s (Function.invFun ι ∘ j) T 0 (i := b₀) fun n hn => ?_]
    · refine List.mem_map.2 ⟨_, ha, ?_⟩
      rw [Function.comp_apply, ← hx]
      exact Function.leftInverse_invFun hinj x
    · rw [Function.comp_apply, ← hword n hn]
      exact Function.leftInverse_invFun hinj _
  have hx₀ : Z' (M'.face x) = none := (hcol x).2 (hx ▸ hrim _)
  have hone : ∀ y, Z' (M'.face y) = none → M'.face y = M'.face x := fun y hy =>
    (P.face_eq_iff k _ _).2 (h.eq_of_none _ _ ((hcol y).1 hy) (hx ▸ hrim _))
  have hflipY : Y (M.face (ι (M'.flip x))) ≠ none := fun e => by
    have hf₀ : M'.face x = f₀ := ((mem_walk_iff M' _ _).1
      (hT.word_eq ▸ T.mem_word_of_mem_leaves _ _ hleaf)).trans (hT.face_base f₀)
    exact hT.face_flip_ne hleaf ((hone _ ((hcol _).2 e)).trans hf₀)
  -- the far side of the loop
  have hfar : M.face (ι (M'.flip x)) = disc i := by
    have hΦ := P.apply_flip_iff (Φ := fun y => M.face y = disc i ∨ M.face (M.flip y) = disc i)
      (fun y => by rw [M.flip_flip, or_comm]) (fun v hv => ?_) x
    · refine ((hΦ.2 ?_).resolve_right fun e => hdisc (e ▸ h.colour_flip_eq_none hflipY))
      rw [hx]
      exact (h.onDisc_iff _ i).2 ((hside _).2 (Or.inl rfl))
    · obtain ⟨b, hb', rfl⟩ := List.mem_map.1 hv
      rw [h.rot_rim, M.flip_flip, or_comm (a := M.face (M.flip (j (S.next b))) = disc i),
        h.onDisc_iff, h.onDisc_iff]
      simp only [List.mem_append] at hb'
      rcases hb' with (hb' | hb') | hb'
      · exact iff_of_false (hoff b (List.mem_append_left _ hb')).2
          (hoff b (List.mem_append_left _ hb')).1
      · exact iff_of_true (hK b hb') ((hside b).2 (Or.inr hb'))
      · exact iff_of_false (hoff b (List.mem_append_right _ hb')).2
          (hoff b (List.mem_append_right _ hb')).1
  set c := M'.face (M'.flip x)
  have hcbase : ι (base' c) = base.1 (disc i) := by
    rw [← P.base_eq k base.2, (P.face_eq_iff k _ _).1 (hbP c), hfar]
  have hcY : Z' c ≠ none := fun e => hflipY ((hcol _).1 e)
  have hwalk : walk M' (base' c) = [M'.flip x] := by
    rw [hbTY c hcY]
    exact hT.disc x hleaf
  have hbc : base' c = M'.flip x := by
    have := (mem_walk_iff M' (base' c) (base' c)).2 rfl
    rwa [hwalk, List.mem_singleton] at this
  refine ⟨x, c, hx, hcbase, fun e => hcY (e ▸ hx₀), rfl, hbc, ?_, ?_, hx₀, hone, fun y hy => ?_⟩
  · refine P.base'_face_eq base.2 ?_
    rw [hx]
    exact hbase
  · rw [hbc] at hwalk
    have hfix : (M'.rot⁻¹ * M'.flip) (M'.flip x) = M'.flip x := by
      have hm' := (mem_walk_iff M' (M'.flip x) ((M'.rot⁻¹ * M'.flip) (M'.flip x))).2
        ((M'.face_eq_iff _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _)))
      rwa [hwalk, List.mem_singleton] at hm'
    conv_lhs => rw [← hfix]
    rw [vert_faceStep, M'.flip_flip]
  · by_cases hy' : Y (M.face (ι y)) = none
    · obtain ⟨b | b, hb'⟩ := h.bijective_darts.2 (ι y)
      · simp only [Sum.elim_inl] at hb'
        rw [← hb', h.onDisc_iff, hside] at hy
        rcases hy with rfl | hbK
        · exact Or.inl (hinj (hb'.symm.trans hx.symm))
        · exact absurd hb'.symm ((P.mem_range_iff k _).1 ⟨y, rfl⟩ (j b)
            (List.mem_map_of_mem (by simp [hbK]))).1
      · exact absurd (by rw [hb']; exact hy' :
          Y (M.face (Sum.elim j (fun b : {b // pair b = b} => M.flip (j b.1)) (Sum.inr b))) = none)
          (h.flip_self b.1 b.2)
    · right
      have hf := hy.resolve_right fun e => hdisc (e ▸ h.colour_flip_eq_none hy')
      have hm' := (mem_walk_iff M' (base' c) y).2
        (((P.face_eq_iff k _ _).2 (hf.trans hfar.symm)).trans (hbP c).symm)
      rwa [hwalk, List.mem_singleton] at hm'

end ShortProofs.TuraevViroExtended

end

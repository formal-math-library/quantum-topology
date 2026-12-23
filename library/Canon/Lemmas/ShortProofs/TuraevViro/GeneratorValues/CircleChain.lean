/-
A chain of erasures along the circle of one disc of a band.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreePaths
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainBase
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainExists

/-!
# The circle of one disc

In a chain that leaves the tree of one cell around a band, the erased vertices on the circle of
one disc may be erased first: they have valency two, and their edges run along that circle, so
they are no neighbours of the other erased vertices.

## Main results

* `VertexChain.valency`: the vertices that a chain erases.
* `IsOneCellBand.onDisc_iff`: the sides along a disc.
* `IsTreePathShape.exists_circleChain`, `IsOneCellBand.sep_circle`: **the circle of a disc.**
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C]

section Valency

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {M : CombinatorialMapB D V E F}
  {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M} {o' : Orientation M'} {base : F → D}
  {base' : F' → D'} {Z : F → Option (Center C)} {Z' : F' → Option (Center C)} {ι : D' → D}
  {l : List D} {T : extendedSpace k C M o base Z →ₗ[k] extendedSpace k C M' o' base' Z'}

/-- An erased vertex has valency two and the orientation runs through it. -/
theorem VertexChain.valency (P : VertexChain k M o base Z M' o' base' Z' ι l T) {u : D}
    (hu : u ∈ l) : M.rot (M.rot u) = u ∧ M.rot u ≠ u ∧ o.1 (M.rot u) = !o.1 u := by
  induction P with
  | refl => exact absurd hu List.not_mem_nil
  | step h ho hbase hbase₁ hY P ih =>
    rename_i D V E F D₁ V₁ E₁ F₁ D' V' E' F' _ _ _ M M₁ M' o o₁ o' base base₁ base' Z Z₁ Z'
      κ v ι l T
    rcases List.mem_cons.1 hu with rfl | hu
    · refine ⟨h.rot_rot, h.rot_ne, ?_⟩
      obtain ⟨x, hx⟩ : M.flip u ∈ Set.range κ := by
        rw [h.range_eq]
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨M.flip_ne u, fun e => h.rot_ne_flip e.symm⟩
      have e := o₁.2 x
      rw [ho, ho, h.flip_apply_flip x hx, hx, o.2, o.2] at e
      simpa using e
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hu
      obtain ⟨a, b, c⟩ := ih hy
      refine ⟨?_, fun e => b (h.injective ?_), ?_⟩
      · rw [← h.rot_apply, ← h.rot_apply, a]
      · rw [h.rot_apply, e]
      · rw [← h.rot_apply, ← ho, ← ho, c]

end Valency

variable [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C]
  {Rm κ : Type t} [Finite Rm] {S : BandShape C Rm κ} {pair : Rm → Rm} {b₀ : Rm}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o q : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : Rm → D} {disc : κ → F}

/-- A side is along a disc exactly when one of its two darts is in the disc. -/
theorem IsOneCellBand.onDisc_iff (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) (a : Rm)
    (i : κ) : (M.face (j a) = disc i ∨ M.face (M.flip (j a)) = disc i) ↔ a ∈ S.side i := by
  refine ⟨fun e => ?_, fun ha => Or.inr (h.face_flip_side ha)⟩
  have e' := e.resolve_left fun e' => Option.some_ne_none _
    ((h.band.colour_eq i).symm.trans (e' ▸ h.band.cutRim.face_rim a))
  have hm : M.flip (j a) ∈ walk M (base.1 (disc i)) :=
    (mem_walk_iff M _ _).2 (e'.trans (base.2 _).symm)
  rw [← h.band.side_eq, List.mem_map] at hm
  obtain ⟨x, hx, ex⟩ := hm
  exact h.band.cutRim.injective (M.flip.injective ex) ▸ hx

variable {U K V₀ : List Rm} {T : TreeShape} {σ p : Rm → Rm} {d : Rm → κ} {i : κ}
  (hS : IsTreePathShape S pair (U ++ K ++ V₀) b₀ T σ p d)
  (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc)
  (hK : ∀ a ∈ K, a ∈ S.side i ∧ S.next a ∈ S.side i)
  (hoff : ∀ a ∈ U ++ V₀, a ∉ S.side i ∧ S.next a ∉ S.side i)

include h hK hoff in
/-- The vertices on the circle are apart from the others. -/
theorem IsOneCellBand.sep_circle : ∀ v ∈ K.map j, ∀ u ∈ U.map j,
    ∀ x ∈ [v, M.flip v, M.flip (M.rot v)], x ≠ u ∧ x ≠ M.rot u := by
  intro v hv u hu
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hu
  obtain ⟨hai, hai'⟩ := hK a ha
  obtain ⟨hbi, hbi'⟩ := hoff b (List.mem_append_left _ hb)
  have hon := fun c => (h.onDisc_iff c i).2
  have hn : ∀ c c', c ∈ S.side i → c' ∉ S.side i → M.flip (j c) ≠ M.flip (j c') ∧
      M.flip (j c) ≠ j c' ∧ j c ≠ M.flip (j c') ∧ j c ≠ j c' := fun c c' hc hc' => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> refine hc' ((h.onDisc_iff c' i).1 ?_)
    · rw [← e, ← M.flip.injective e]
      exact hon c hc
    · rw [← e, M.flip_flip]
      exact (hon c hc).symm
    · rw [show j c' = M.flip (j c) by rw [e, M.flip_flip]]
      exact Or.inl (h.face_flip_side hc)
    · rw [← e]
      exact hon c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false, h.rot_rim, forall_eq_or_imp, forall_eq,
    M.flip_flip]
  exact ⟨⟨(hn a b hai hbi).2.2.2, (hn a _ hai hbi').2.2.1⟩,
    ⟨(hn a b hai hbi).2.1, (hn a _ hai hbi').1⟩,
    (hn _ b hai' hbi).2.2.2, (hn _ _ hai' hbi').2.2.1⟩

include hS h hK hoff in
/-- **The vertices on the circle can be erased first.** -/
theorem IsTreePathShape.exists_circleChain {c : {c : F → D // ∀ f, M.face (c f) = f}}
    {Z : F → Option (Center C)}
    {D' V' E' F' : Type t} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}
    {o' : Orientation M'} {base' : F' → D'} {Z' : F' → Option (Center C)} {ι : D' → D}
    {L : extendedSpace k C M q c.1 Z →ₗ[k] extendedSpace k C M' o' base' Z'}
    (P : VertexChain k M q c.1 Z M' o' base' Z' ι ((U ++ K ++ V₀).map j) L) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (o₁ : Orientation M₁) (base₁ : F₁ → D₁) (Z₁ : F₁ → Option (Center C)) (μ : D₁ → D)
      (A : extendedSpace k C M q c.1 Z →ₗ[k] extendedSpace k C M₁ o₁ base₁ Z₁),
      VertexChain k M q c.1 Z M₁ o₁ base₁ Z₁ μ (K.map j) A := by
  have hKl : ∀ a ∈ K, a ∈ U ++ K ++ V₀ := fun a ha => by simp [ha]
  have hinj := h.band.cutRim.injective
  refine exists_vertexChain k M q c.1 c.2 Z _
    (fun v hv => P.valency ?_) ?_ (fun f v hv => ?_) (fun a v b e => ?_)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    exact List.mem_map_of_mem (hKl a ha)
  · have hn : K.Nodup := (List.nodup_append'.1 (List.nodup_append'.1 hS.nodup.1).1).2.1
    rw [List.map_map]
    refine (List.nodup_map_iff_inj_on hn).2 fun a ha a' ha' e => ?_
    obtain ⟨m, hm⟩ := ((M.vert_eq_iff (j a) (j a')).1 e).exists_nat_pow_eq
    rw [← Equiv.Perm.iterate_eq_pow] at hm
    have hr := (P.valency (List.mem_map_of_mem (hKl a ha))).1
    have hpow : ∀ m, (⇑M.rot)^[m] (j a) = j a ∨ (⇑M.rot)^[m] (j a) = M.rot (j a) := by
      intro m
      induction m with
      | zero => exact Or.inl rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with e | e <;> rw [e]
        exacts [Or.inr rfl, Or.inl hr]
    rcases hpow m with e' | e' <;> rw [hm] at e'
    · exact hinj e'.symm
    · rw [h.rot_rim] at e'
      exact absurd (e' ▸ h.band.cutRim.face_rim a') (by
        rw [h.face_flip_side (hK a ha).2, Set.mem_ofPred_eq, h.band.colour_eq]
        exact Option.some_ne_none _)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    exact ((P.mem_range_iff k _).1 (by
      obtain ⟨y, hy⟩ := P.base_mem_range c.2 f
      exact ⟨y, hy⟩)) _ (List.mem_map_of_mem (hKl a ha))
  · obtain ⟨A, B', eK, hA, hB⟩ := List.map_eq_append_iff.1 e
    obtain ⟨x, B, rfl, hx, hB⟩ := List.map_eq_cons_iff.1 hB
    subst hA hB hx eK
    have hxK : x ∈ A ++ x :: B := by simp
    obtain ⟨hxi, -⟩ := hK x hxK
    have hnj : ∀ w, M.flip (j x) ≠ j w := fun w e => by
      exact absurd (e ▸ h.band.cutRim.face_rim w) (by
        rw [h.face_flip_side hxi, Set.mem_ofPred_eq, h.band.colour_eq]
        exact Option.some_ne_none _)
    have hrot : ∀ w, M.flip (j x) = M.rot (j w) → x = S.next w := fun w e => by
      rw [h.rot_rim] at e
      exact hinj (M.flip.injective e)
    rcases hS.path (U ++ A) x (B ++ V₀) (by simp [List.append_assoc]) with ⟨w, hw, hn⟩ | ⟨hn, -⟩
    · rcases List.mem_append.1 hw with hw | hw
      · exact absurd hxi (hn ▸ (hoff w (List.mem_append_left _ hw)).2)
      · exact Or.inr ⟨j w, List.mem_map_of_mem hw, by rw [h.rot_rim, hn]⟩
    · refine Or.inl fun u hu => ?_
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      exact ⟨hnj _, fun e => hn _ (hKl _ hw) (hrot _ e).symm⟩

end ShortProofs.TuraevViroExtended

end

/-
Every graph on the sphere can be contracted.
-/
import Canon.Lemmas.StringNet.Planar.Forest

/-!
# Planar contractions exist

The graph dual to a cell decomposition of the sphere can be contracted to nothing: the strands that
do not cross a spanning tree of the edges form a spanning tree of the faces.

## Main results

* `StringNet.exists_contraction`: such a contraction that begins at a given leg of a vertex.
* `StringNet.Contraction.exists_of_hasGenus_zero`: first sides for which there is one that begins
  at a given face.
-/

universe t

namespace StringNet

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- In a connected map a set of faces that is closed under passing edges contains all faces. -/
theorem mem_of_forall_face_flip (hM : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d')
    {S : Set F} (hS : ∀ x, M.face x ∈ S → M.face (M.flip x) ∈ S) {f : F} (hf : f ∈ S) (g : F) :
    g ∈ S := by
  obtain ⟨x, rfl⟩ := M.face_surjective f
  obtain ⟨y, rfl⟩ := M.face_surjective g
  obtain ⟨s, hs, rfl⟩ := hM x y
  have hflip : ∀ d, M.face (M.flip d) ∈ S ↔ M.face d ∈ S :=
    fun d => ⟨fun h => M.flip_flip d ▸ hS _ h, hS d⟩
  have h := CombinatorialMapB.apply_closure_eq (f := fun d => M.face d ∈ S) (S := {M.rot, M.flip})
    (by
      rintro g (rfl | rfl) d
      · rw [← hflip (M.rot d), M.face_flip_eq, M.rot.symm_apply_apply]
      · exact propext (hflip d)) hs x
  exact h.mpr hf

/-- **Every graph on the sphere can be contracted**, beginning at any vertex and any leg of it. The
first sides of the other faces are determined on the way. -/
theorem exists_contraction (hM : M.HasGenus 0) (d : D) :
    ∃ (l : List F) (q : F → D), (M.face d :: l).Nodup ∧ (∀ f, f ∈ M.face d :: l) ∧
      (∀ f ∈ l, M.face (q f) = f) ∧ ∀ base : F → D, (∀ f ∈ l, base f = q f) →
        ∃ s : Contraction M base (walk M d) [], s.faces = l := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  obtain ⟨p, r, hf⟩ := CombinatorialMapB.exists_isForest hM.2.1 (Set.singleton_nonempty (M.vert d))
  have hE := M.card_darts
  have hχ := hM.2.2
  have hV := Set.ncard_add_ncard_compl {M.vert d}
  rw [Set.ncard_singleton] at hV
  obtain ⟨l, q, b, h1, h2, h3, -, h4, -, h5⟩ := exists_contraction_forest (K := ∅) hf
    (fun x hx => hx.elim) (fun S hS f hf _ g _ => mem_of_forall_face_flip hM.2.1
      (fun x => hS x id id) hf g)
    (by
      simp only [Set.mem_empty_iff_false, not_false_eq_true, Set.ofPred_true, Set.ncard_univ,
        Set.ofPred_false, Set.ncard_empty]
      omega) (Set.notMem_empty _) rfl
  obtain rfl : b = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => (h4 x).1 hx
  exact ⟨l, q, h1, fun f => (h2 f).2 (Set.notMem_empty f), h3, h5⟩

/-- **Every cell decomposition of the sphere has a planar contraction** that begins with a given
face and uses every other face once. -/
theorem Contraction.exists_of_hasGenus_zero (hM : M.HasGenus 0) (f₀ : F) :
    ∃ (base : {b : F → D // ∀ f, M.face (b f) = f})
      (s : Contraction M base.1 (walk M (base.1 f₀)) []),
      (f₀ :: s.faces).Nodup ∧ ∀ f, f ∈ f₀ :: s.faces := by
  obtain ⟨d, rfl⟩ := M.face_surjective f₀
  classical
  obtain ⟨l, q, h1, h2, h3, h4⟩ := exists_contraction hM d
  have hd : M.face d ∉ l := (List.nodup_cons.1 h1).1
  let base (f : F) : D := if f ∈ l then q f else d
  have hb : base (M.face d) = d := if_neg hd
  have key : ∃ s : Contraction M base (walk M (base (M.face d))) [],
      (M.face d :: s.faces).Nodup ∧ ∀ f, f ∈ M.face d :: s.faces := by
    obtain ⟨s, hs⟩ := h4 base fun f hf => if_pos hf
    rw [hb]
    exact ⟨s, hs ▸ h1, hs ▸ h2⟩
  refine ⟨⟨base, fun f => ?_⟩, key⟩
  by_cases hf : f ∈ l
  · rw [show base f = q f from if_pos hf, h3 f hf]
  · rw [(List.mem_cons.1 (h2 f)).resolve_right hf, hb]

end StringNet

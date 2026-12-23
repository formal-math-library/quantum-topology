/-
Contracting the vertices of a graph on a surface along a forest.
-/
import Canon.Lemmas.CombinatorialMap.SpanningForest
import Canon.Lemmas.StringNet.GraphBimodule
import Canon.Lemmas.StringNet.Planar.Contraction

/-!
# Contractions along a forest

A forest of edges of a cell decomposition leaves room for a tree of strands of the dual graph: the
vertices of the dual graph are joined one after the other along strands that do not cross the
forest.  Then the strands that cross the forest are closed, beginning at the leaves.

## Main definitions

* `StringNet.IsJoinedWord`: the word of free ends when some vertices have been joined.

## Main results

* `StringNet.exists_contraction_forest`: such a contraction for all vertices outside a set of
  faces, when the numbers of cells are those of a part of the sphere.
-/

universe t

namespace StringNet

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- Paths are put together and taken apart. -/
theorem isPath_append {γ γ' : List D} {u v : V} :
    M.IsPath (γ ++ γ') u v ↔ ∃ x, M.IsPath γ u x ∧ M.IsPath γ' x v := by
  induction γ generalizing u with
  | nil => simp [CombinatorialMapB.IsPath]
  | cons d γ ih => simp [CombinatorialMapB.IsPath, ih, and_assoc]

variable (M) in
/-- The walk around a face is a closed path. -/
theorem exists_walk_eq_cons (d : D) :
    ∃ w, walk M d = d :: w ∧ M.IsPath w (M.vert (M.flip d)) (M.vert d) := by
  have hφ (x : D) : M.vert ((M.rot⁻¹ * M.flip) x) = M.vert (M.flip x) := by
    rw [← M.vert_rot_eq, ← Equiv.Perm.mul_apply, mul_inv_cancel_left]
  have h (n : ℕ) (x : D) : M.IsPath (List.iterate (M.rot⁻¹ * M.flip) x n) (M.vert x)
      (M.vert ((⇑(M.rot⁻¹ * M.flip))^[n] x)) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => exact ⟨rfl, hφ x ▸ ih _⟩
  have hd := (mem_walk_iff M d d).2 rfl
  have hp := h (Function.minimalPeriod (M.rot⁻¹ * M.flip) d) d
  rw [Function.iterate_minimalPeriod] at hp
  rw [walk] at hd ⊢
  cases hn : Function.minimalPeriod (M.rot⁻¹ * M.flip) d with
  | zero =>
    rw [hn] at hd
    exact absurd hd List.not_mem_nil
  | succ n =>
    rw [hn] at hp
    exact ⟨_, rfl, hp.2⟩

/-- A contraction may be done behind several other ends. -/
theorem Contraction.exists_behind {base : F → D} {a b : List D} (s : Contraction M base a b)
    (l : List D) :
    ∃ s' : Contraction M base (l ++ a) (l ++ b), s'.faces = s.faces := by
  induction l with
  | nil => exact ⟨s, rfl⟩
  | cons d l ih => exact ⟨.cons d ih.choose, ih.choose_spec⟩

section Join

variable {K : Set F} {U : Set V} {p : V → D} {r : V → ℕ}

/-- From a set of faces an edge outside the forest leads to a further face. -/
theorem exists_next_face (hf : M.IsForest U p r) (hK : ∀ x, M.face x ∈ K → M.vert x ∈ U)
    (hconn : ∀ S : Set F, (∀ x, M.face x ∉ K → M.face (M.flip x) ∉ K → M.face x ∈ S →
      M.face (M.flip x) ∈ S) → ∀ f ∈ S, f ∉ K → ∀ g ∉ K, g ∈ S)
    {S : Set F} {f g : F} (hfS : f ∈ S) (hfK : f ∉ K) (hgS : g ∉ S) (hgK : g ∉ K) :
    ∃ x, M.face x ∈ S ∧ M.face (M.flip x) ∉ S ∧ M.face (M.flip x) ∉ K ∧
      ¬ M.IsForestDart U p x := by
  by_contra hno
  push Not at hno
  have hS : ∀ x, M.face x ∉ K → M.face (M.flip x) ∉ K → ¬ M.IsForestDart U p x →
      M.face x ∈ S → M.face (M.flip x) ∈ S :=
    fun x _ h2 h3 h4 => by_contra fun h5 => h3 (hno x h4 h5 h2)
  refine hgS (hconn S (fun x h1 h2 h3 => ?_) f hfS hfK g hgK)
  by_cases hx : M.IsForestDart U p x
  · obtain ⟨v, hv, rfl | rfl⟩ := hx
    · exact (hf.mem_iff_of_step hK hS v hv).2 h3
    · rw [M.flip_flip]
      exact (hf.mem_iff_of_step hK hS v hv).1 h3
  · exact hS x h1 h2 hx h3

variable (M U p) in
/-- The word `w` of free ends after the vertex in the face `f₀` has been joined to those in the
faces `l` across edges outside a forest. -/
structure IsJoinedWord (f₀ : F) (v₀ : V) (l : List F) (w : List D) : Prop where
  nodup_faces : (f₀ :: l).Nodup
  nodup : w.Nodup
  face_mem : ∀ x ∈ w, M.face x ∈ f₀ :: l
  mem : ∀ x, M.face x ∈ f₀ :: l → M.face (M.flip x) ∉ f₀ :: l ∨ M.IsForestDart U p x → x ∈ w
  isPath : M.IsPath w v₀ v₀
  length_add : w.length + 2 * l.length = {x | M.face x ∈ f₀ :: l}.ncard

/-- The number of sides of a face. -/
theorem ncard_face (d : D) : {x | M.face x = M.face d}.ncard = (walk M d).length := by
  classical
  rw [← List.toFinset_card_of_nodup (nodup_walk M d), ← Set.ncard_coe_finset]
  congr 1
  ext x
  rw [Finset.mem_coe, List.mem_toFinset, mem_walk_iff]
  rfl

/-- One vertex is joined. -/
theorem IsJoinedWord.join {f₀ : F} {v₀ : V} {l : List F} {u v w' : List D} {d : D}
    (h : IsJoinedWord M U p f₀ v₀ l (u ++ M.flip d :: v)) (hd : M.face d ∉ f₀ :: l)
    (hf : ¬ M.IsForestDart U p (M.flip d)) (hw : walk M d = d :: w') :
    IsJoinedWord M U p f₀ v₀ (l ++ [M.face d]) (u ++ (w' ++ v)) := by
  have hold : (u ++ M.flip d :: v).Perm (M.flip d :: (u ++ v)) := List.perm_middle
  have hnew : (u ++ (w' ++ v)).Perm ((u ++ v) ++ w') := by
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have hwn := nodup_walk M d
  rw [hw, List.nodup_cons] at hwn
  have hwm : ∀ x, x = d ∨ x ∈ w' ↔ M.face x = M.face d := fun x => by
    rw [← mem_walk_iff, hw, List.mem_cons]
  have hn := hold.nodup_iff.1 h.nodup
  rw [List.nodup_cons] at hn
  have hcons : ∀ f, f ∈ f₀ :: (l ++ [M.face d]) ↔ f ∈ f₀ :: l ∨ f = M.face d := fun f => by
    simp [or_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (f₀ :: (l ++ [M.face d])).Perm (M.face d :: (f₀ :: l)) := by
      rw [← List.cons_append]
      exact List.perm_append_singleton _ _
    rw [this.nodup_iff, List.nodup_cons]
    exact ⟨hd, h.nodup_faces⟩
  · rw [hnew.nodup_iff, List.nodup_append']
    refine ⟨hn.2, hwn.2, fun x hx hx' => hd ?_⟩
    rw [← (hwm x).1 (Or.inr hx')]
    exact h.face_mem x (hold.mem_iff.2 (List.mem_cons_of_mem _ hx))
  · intro x hx
    rw [hnew.mem_iff, List.mem_append] at hx
    rw [hcons]
    rcases hx with hx | hx
    · exact Or.inl (h.face_mem x (hold.mem_iff.2 (List.mem_cons_of_mem _ hx)))
    · exact Or.inr ((hwm x).1 (Or.inr hx))
  · intro x hx hx'
    rw [hcons] at hx hx'
    rw [hnew.mem_iff, List.mem_append]
    by_cases hxd : M.face x = M.face d
    · refine Or.inr (((hwm x).2 hxd).resolve_left ?_)
      rintro rfl
      refine hx'.elim (fun h' => h' (Or.inl ?_)) fun h' =>
        hf (CombinatorialMapB.isForestDart_flip_iff.2 h')
      exact h.face_mem _ (hold.mem_iff.2 List.mem_cons_self)
    · have h1 := hx.resolve_right hxd
      have h2 : x ∈ u ++ M.flip d :: v := h.mem x h1 (hx'.imp_left fun h' h'' => h' (Or.inl h''))
      refine Or.inl (List.mem_of_ne_of_mem ?_ (hold.mem_iff.1 h2))
      rintro rfl
      rw [M.flip_flip] at hx'
      exact hx'.elim (fun h' => h' (Or.inr rfl)) hf
  · obtain ⟨m, h1, h2, h3⟩ := isPath_append.1 h.isPath
    obtain ⟨w, hw', h4⟩ := exists_walk_eq_cons M d
    obtain rfl : w' = w := (List.cons.inj (hw.symm.trans hw')).2
    rw [M.flip_flip] at h3
    exact isPath_append.2 ⟨m, h1, isPath_append.2 ⟨M.vert d, h2 ▸ h4, h3⟩⟩
  · have h1 : {x | M.face x ∈ f₀ :: (l ++ [M.face d])} =
        {x | M.face x ∈ f₀ :: l} ∪ {x | M.face x = M.face d} := Set.ext fun x => hcons _
    rw [h1, Set.ncard_union_eq, ← h.length_add, ncard_face, hw, hnew.length_eq, hold.length_eq]
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · rw [Set.disjoint_left]
      intro x hx hx'
      exact hd (hx' ▸ hx)

/-- Before anything is joined the free ends are the sides of the first face. -/
theorem isJoinedWord_walk (d : D) : IsJoinedWord M U p (M.face d) (M.vert d) [] (walk M d) where
  nodup_faces := List.nodup_singleton _
  nodup := nodup_walk M d
  face_mem x hx := List.mem_singleton.2 ((mem_walk_iff M d x).1 hx)
  mem x hx _ := (mem_walk_iff M d x).2 (List.mem_singleton.1 hx)
  isPath := by
    obtain ⟨w, hw, h⟩ := exists_walk_eq_cons M d
    exact hw ▸ ⟨rfl, h⟩
  length_add := by
    rw [← ncard_face]
    simp

/-- **The vertices can be joined one after the other**, across edges outside a forest. -/
theorem exists_joins (hf : M.IsForest U p r) (hK : ∀ x, M.face x ∈ K → M.vert x ∈ U)
    (hconn : ∀ S : Set F, (∀ x, M.face x ∉ K → M.face (M.flip x) ∉ K → M.face x ∈ S →
      M.face (M.flip x) ∈ S) → ∀ f ∈ S, f ∉ K → ∀ g ∉ K, g ∈ S)
    {d₀ : D} (hd₀ : M.face d₀ ∉ K) {n : ℕ} (hn : n < {f | f ∉ K}.ncard) :
    ∃ (l : List F) (q : F → D) (a : List D), l.length = n ∧
      (∀ f ∈ l, f ∉ K ∧ M.face (q f) = f) ∧
      IsJoinedWord M U p (M.face d₀) (M.vert d₀) l a ∧
      ∀ base : F → D, (∀ f ∈ l, base f = q f) →
        ∃ s : Contraction M base (walk M d₀) a, s.faces = l := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  induction n with
  | zero =>
    exact ⟨[], fun f => (M.face_surjective f).choose, walk M d₀, rfl, by simp,
      isJoinedWord_walk d₀, fun base _ => ⟨.refl _, rfl⟩⟩
  | succ n ih =>
    obtain ⟨l, q, a, rfl, hl, h, hs⟩ := ih (by omega)
    obtain ⟨g, hgK, hg⟩ : ∃ g ∉ K, g ∉ M.face d₀ :: l := by
      by_contra hno
      push Not at hno
      have h1 : {f | f ∉ K}.ncard ≤ ((M.face d₀ :: l).toFinset : Set F).ncard :=
        Set.ncard_le_ncard fun f hf => by
          rw [Finset.mem_coe, List.mem_toFinset]
          exact hno f hf
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup h.nodup_faces, List.length_cons] at h1
      omega
    obtain ⟨x, hx, hx', hxK, hxf⟩ := exists_next_face hf hK hconn (S := {f | f ∈ M.face d₀ :: l})
      List.mem_cons_self hd₀ hg hgK
    obtain ⟨d, rfl⟩ := M.flip.surjective x
    rw [M.flip_flip] at hx' hxK
    obtain ⟨u, v, rfl⟩ := List.append_of_mem (h.mem _ hx (Or.inl (by rwa [M.flip_flip])))
    obtain ⟨w', hw', -⟩ := exists_walk_eq_cons M d
    refine ⟨l ++ [M.face d], Function.update q (M.face d) d, u ++ (w' ++ v), by simp, ?_, ?_, ?_⟩
    · intro f hf
      rcases List.mem_append.1 hf with hf | hf
      · have hne : f ≠ M.face d := fun h' => hx' (h' ▸ List.mem_cons_of_mem _ hf)
        rw [Function.update_of_ne hne]
        exact hl f hf
      · obtain rfl := List.mem_singleton.1 hf
        rw [Function.update_self]
        exact ⟨hxK, rfl⟩
    · exact h.join hx' hxf hw'
    · intro base hbase
      have hb : base (M.face d) = d := by
        rw [hbase _ (by simp), Function.update_self]
      obtain ⟨s, hs'⟩ := hs base fun f hf => by
        have hne : f ≠ M.face d := fun h' => hx' (h' ▸ List.mem_cons_of_mem _ hf)
        rw [hbase f (List.mem_append_left _ hf), Function.update_of_ne hne]
      obtain ⟨s', h'⟩ := Contraction.exists_behind
        (.join (M.face d) d w' v (by rw [hb, hw']) : Contraction M base _ _) u
      refine ⟨s.trans s', ?_⟩
      rw [Contraction.faces, h', hs']
      rfl

/-- **The strands of a forest can be closed one after the other.** -/
theorem exists_caps (hf : M.IsForest U p r) {v₀ : V} (hv₀ : v₀ ∈ U) {Z : Set D}
    (hZ : ∀ x ∈ Z, M.vert x ∈ U ∧ M.vert (M.flip x) ∈ U)
    (W : Finset V) (hW : ∀ v ∈ W, v ∉ U) (a : List D) (ha : a.Nodup)
    (hmem : ∀ x, x ∈ a ↔ x ∈ Z ∨ ∃ v ∈ W, x = p v ∨ x = M.flip (p v)) (hpath : M.IsPath a v₀ v₀) :
    ∃ b : List D, b.Nodup ∧ (∀ x, x ∈ b ↔ x ∈ Z) ∧ M.IsPath b v₀ v₀ ∧
      ∀ base : F → D, ∃ s : Contraction M base a b, s.faces = [] := by
  classical
  induction hn : W.card generalizing W a with
  | zero =>
    obtain rfl := Finset.card_eq_zero.1 hn
    exact ⟨a, ha, by simpa using hmem, hpath, fun base => ⟨.refl a, rfl⟩⟩
  | succ n ih =>
    obtain ⟨v, hv, hmax⟩ := W.exists_max_image r (Finset.card_pos.1 (by omega))
    have hvU := hW v hv
    have hZ1 : p v ∉ Z := fun h => hvU (hf.vert_eq v hvU ▸ (hZ _ h).1)
    have hZ2 : M.flip (p v) ∉ Z := fun h => hvU (by
      have := (hZ _ h).2
      rwa [M.flip_flip, hf.vert_eq v hvU] at this)
    obtain ⟨u, t, rfl⟩ := List.append_of_mem ((hmem _).2 (Or.inr ⟨v, hv, Or.inr rfl⟩))
    obtain ⟨m, h1, h2, h3⟩ := isPath_append.1 hpath
    rw [M.flip_flip, hf.vert_eq v hvU] at h3
    obtain _ | ⟨y, t⟩ := t
    · exact absurd (h3 : v = v₀) fun h => hvU (h ▸ hv₀)
    obtain ⟨hy, h4⟩ := h3
    obtain rfl : y = p v := by
      rcases (hmem y).1 (by simp) with h | ⟨v', hv', rfl | rfl⟩
      · exact absurd (hy ▸ (hZ y h).1) hvU
      · rw [← hy, hf.vert_eq v' (hW v' hv')]
      · have h5 := hf.rank_lt v' (hW v' hv')
        have h6 := hmax v' hv'
        rw [hy] at h5
        omega
    have hperm : (u ++ M.flip (p v) :: p v :: t).Perm (M.flip (p v) :: p v :: (u ++ t)) :=
      List.perm_middle.trans (List.Perm.cons _ List.perm_middle)
    have hnd := hperm.nodup_iff.1 ha
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    have hmem' : ∀ x, x ∈ u ++ t ↔
        x ∈ Z ∨ ∃ v' ∈ W.erase v, x = p v' ∨ x = M.flip (p v') := by
      intro x
      have h5 := (hperm.mem_iff (a := x)).symm.trans (hmem x)
      simp only [List.mem_cons] at h5
      constructor
      · intro hx
        refine (h5.1 (Or.inr (Or.inr hx))).imp_right ?_
        rintro ⟨v', hv', h6⟩
        refine ⟨v', Finset.mem_erase.2 ⟨?_, hv'⟩, h6⟩
        rintro rfl
        rcases h6 with rfl | rfl
        · exact hnd.2.1 hx
        · exact hnd.1.2 hx
      · intro hx
        refine ((h5.2 (hx.imp_right fun ⟨v', hv', h6⟩ =>
          ⟨v', Finset.mem_of_mem_erase hv', h6⟩)).resolve_left ?_).resolve_left ?_
        · rintro rfl
          obtain ⟨v', hv', h6⟩ := hx.resolve_left hZ2
          refine Finset.ne_of_mem_erase hv' (hf.eq_of_edge hvU (hW v' (Finset.mem_of_mem_erase hv'))
            ?_).symm
          rcases h6 with h6 | h6
          · exact Or.inr (by rw [← h6, M.flip_flip])
          · exact Or.inl (M.flip.injective h6)
        · rintro rfl
          obtain ⟨v', hv', h6⟩ := hx.resolve_left hZ1
          exact Finset.ne_of_mem_erase hv'
            (hf.eq_of_edge hvU (hW v' (Finset.mem_of_mem_erase hv')) h6).symm
    have hpath' : M.IsPath (u ++ t) v₀ v₀ :=
      isPath_append.2 ⟨m, h1, by rwa [← h2]⟩
    obtain ⟨b, hb1, hb2, hb3, hb4⟩ := ih (W.erase v) (fun v' h => hW v' (Finset.mem_of_mem_erase h))
      (u ++ t) hnd.2.2 hmem' hpath' (by rw [Finset.card_erase_of_mem hv, hn]; rfl)
    refine ⟨b, hb1, hb2, hb3, fun base => ?_⟩
    obtain ⟨s, hs⟩ := hb4 base
    obtain ⟨s', hs'⟩ := Contraction.exists_behind (.cap (p v) t : Contraction M base _ _) u
    refine ⟨s'.trans s, ?_⟩
    rw [Contraction.faces, hs', hs]
    rfl

/-- All vertices but those in the faces `K` are contracted along a forest. -/
theorem exists_contraction_forest (hf : M.IsForest U p r)
    (hK : ∀ x, M.face x ∈ K → M.vert x ∈ U ∧ M.face (M.flip x) ∉ K)
    (hconn : ∀ S : Set F, (∀ x, M.face x ∉ K → M.face (M.flip x) ∉ K → M.face x ∈ S →
      M.face (M.flip x) ∈ S) → ∀ f ∈ S, f ∉ K → ∀ g ∉ K, g ∈ S)
    (hcard : {x | M.face x ∉ K}.ncard + 2 = 2 * {f | f ∉ K}.ncard + 2 * Uᶜ.ncard +
      {x | M.face (M.flip x) ∈ K}.ncard)
    {d₀ : D} (hd₀ : M.face d₀ ∉ K) (hv₀ : M.vert d₀ ∈ U) :
    ∃ (l : List F) (q : F → D) (b : List D), (M.face d₀ :: l).Nodup ∧
      (∀ f, f ∈ M.face d₀ :: l ↔ f ∉ K) ∧ (∀ f ∈ l, M.face (q f) = f) ∧
      b.Nodup ∧ (∀ x, x ∈ b ↔ M.face (M.flip x) ∈ K) ∧
      M.IsPath b (M.vert d₀) (M.vert d₀) ∧
      ∀ base : F → D, (∀ f ∈ l, base f = q f) →
        ∃ s : Contraction M base (walk M d₀) b, s.faces = l := by
  classical
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hvert : ∀ x, M.vert (M.flip x) = M.vert ((M.rot⁻¹ * M.flip) x) := fun x => by
    conv_lhs => rw [← M.rot.apply_symm_apply (M.flip x)]
    exact M.vert_rot_eq _
  have hface : ∀ x, M.face ((M.rot⁻¹ * M.flip) x) = M.face x := fun x =>
    (M.face_eq_iff _ _).2 ⟨-1, by simp⟩
  have hK' : ∀ x, M.face x ∈ K → M.vert (M.flip x) ∈ U := fun x hx => by
    rw [hvert]
    exact (hK _ (by rwa [hface])).1
  have hZ : ∀ x ∈ {x | M.face (M.flip x) ∈ K}, M.vert x ∈ U ∧ M.vert (M.flip x) ∈ U := fun x hx =>
    ⟨by simpa only [M.flip_flip] using hK' _ hx, (hK _ hx).1⟩
  have hpos : 0 < {f | f ∉ K}.ncard := (Set.ncard_pos (Set.toFinite _)).2 ⟨_, hd₀⟩
  obtain ⟨l, q, a, hl, hq, h, hs⟩ := exists_joins hf (fun x hx => (hK x hx).1) hconn hd₀
    (n := {f | f ∉ K}.ncard - 1) (by omega)
  have hall : ∀ f, f ∈ M.face d₀ :: l ↔ f ∉ K := by
    have h1 : ((M.face d₀ :: l).toFinset : Set F) = {f | f ∉ K} := by
      refine Set.eq_of_subset_of_ncard_le (fun f hf => ?_) ?_
      · rw [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hf
        rcases hf with rfl | hf
        · exact hd₀
        · exact (hq f hf).1
      · rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup h.nodup_faces, List.length_cons]
        omega
    intro f
    rw [← List.mem_toFinset, ← Finset.mem_coe, h1]
    rfl
  have hfK : ∀ x, M.IsForestDart U p x → M.face x ∉ K ∧ M.face (M.flip x) ∉ K := by
    rintro x ⟨v, hv, rfl | rfl⟩
    · refine ⟨fun h' => hv (hf.vert_eq v hv ▸ (hK _ h').1), fun h' => hv ?_⟩
      have := hK' _ h'
      rwa [M.flip_flip, hf.vert_eq v hv] at this
    · rw [M.flip_flip]
      refine ⟨fun h' => hv ?_, fun h' => hv (hf.vert_eq v hv ▸ (hK _ h').1)⟩
      have := hK' _ h'
      rwa [M.flip_flip, hf.vert_eq v hv] at this
  have hmem : ∀ x, x ∈ a ↔ M.face (M.flip x) ∈ K ∨ M.IsForestDart U p x := by
    have h1 : {x | M.face (M.flip x) ∈ K} ∪ {x | M.IsForestDart U p x} =
        (a.toFinset : Set D) := by
      refine Set.eq_of_subset_of_ncard_le (fun x hx => ?_) ?_
      · rw [Finset.mem_coe, List.mem_toFinset]
        rcases hx with hx | hx
        · refine h.mem x ((hall _).2 fun h' => (hK x h').2 hx) (Or.inl fun h' => (hall _).1 h' hx)
        · exact h.mem x ((hall _).2 (hfK x hx).1) (Or.inr hx)
      · rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup h.nodup, Set.ncard_union_eq,
          hf.ncard_isForestDart]
        · have h2 := h.length_add
          simp only [hall] at h2
          omega
        · rw [Set.disjoint_left]
          exact fun x hx hx' => (hfK x hx').2 hx
    intro x
    rw [← List.mem_toFinset, ← Finset.mem_coe, ← h1]
    rfl
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_caps hf hv₀ hZ (Uᶜ.toFinite.toFinset)
    (fun v hv => by simpa using hv) a h.nodup
    (fun x => by simpa [CombinatorialMapB.IsForestDart] using hmem x) h.isPath
  refine ⟨l, q, b, h.nodup_faces, hall, fun f hf => (hq f hf).2, hb1, hb2, hb3,
    fun base hbase => ?_⟩
  obtain ⟨s, hs⟩ := hs base hbase
  obtain ⟨s', hs'⟩ := hb4 base
  exact ⟨s.trans s', by rw [Contraction.faces, hs, hs', List.append_nil]⟩

end Join

end StringNet

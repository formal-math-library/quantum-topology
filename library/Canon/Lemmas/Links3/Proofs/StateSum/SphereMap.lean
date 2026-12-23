/-
Triangulated spheres by incidences and combinatorial maps of genus zero.
-/
import Canon.CombinatorialMap.Basic
import Canon.Lemmas.Links3.Proofs.StateSum.SphereOrientation

/-!
# Triangulated spheres as combinatorial maps

A `SpineCalculus.LinkSphere` records the incidences of the triangles, edges and vertices of a
triangulated sphere.  These are exactly the incidences of the combinatorial maps of genus zero whose
faces are triangles, whose edges have two ends, and in which two edges of a triangle and two
triangles at an edge are different.

## Main definitions

* `Published3.Links.SphereMaps.IsSphereOf`: a triangulated sphere with the incidences of a
  combinatorial map.

## Main results

* `Published3.Links.SphereMaps.hasGenus_of_equiv`: isomorphic maps have one genus.
* `Published3.Links.SphereMaps.exists_isSphereOf_iff`: there is one when the map has genus zero.
* `Published3.Links.SphereMaps.exists_map`: every triangulated sphere is that of a map.
* `Published3.Links.SphereMaps.exists_linkSphere_iff`: the incidences of triangulated spheres are
  those of maps of genus zero.
-/

open Finset SpineCalculus

noncomputable section

namespace Published3.Links.SphereMaps

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F} {d d' d'' : D}

/-- What is the same on following elements of a cycle is the same on the cycle. -/
theorem eq_of_sameCycle {A B : Type*} {σ : Equiv.Perm A} {F : A → B} (hF : ∀ a, F (σ a) = F a)
    {a b : A} (h : σ.SameCycle a b) : F a = F b := by
  obtain ⟨n, rfl⟩ := h
  induction n with
  | zero => rfl
  | succ n ih => rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply, hF, ih]
  | pred n ih =>
    rw [ih, ← hF ((σ ^ (-(n : ℤ) - 1)) a), ← Equiv.Perm.mul_apply, ← zpow_one_add]
    congr 3
    ring

/-- Two darts that `rot` and `flip` carry to each other. -/
def Joined (M : CombinatorialMapB D V E F) (d d' : D) : Prop :=
  ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d'

/-- Darts joined to one dart are joined. -/
theorem Joined.trans (h : Joined M d d') (h' : Joined M d' d'') : Joined M d d'' := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨s', hs', rfl⟩ := h'
  exact ⟨s' * s, mul_mem hs' hs, rfl⟩

/-- The darts of a face are joined. -/
theorem joined_of_face_eq (h : M.face d = M.face d') : Joined M d d' := by
  obtain ⟨n, rfl⟩ := (M.face_eq_iff d d').1 h
  exact ⟨_, zpow_mem (mul_mem (inv_mem (Subgroup.subset_closure (.inl rfl)))
    (Subgroup.subset_closure (.inr rfl))) n, rfl⟩

/-- The darts of an edge are joined. -/
theorem joined_of_edge_eq (h : M.edge d = M.edge d') : Joined M d d' := by
  rcases (M.edge_eq_iff d d').1 h with rfl | rfl
  exacts [⟨1, one_mem _, rfl⟩, ⟨M.flip, Subgroup.subset_closure (.inr rfl), rfl⟩]

/-- The faces are triangles, the edges have two ends, and two edges of a triangle and two triangles
at an edge are different. -/
structure IsTriangulation (M : CombinatorialMapB D V E F) : Prop where
  /-- The faces are triangles. -/
  next_pow : (M.rot⁻¹ * M.flip) ^ 3 = 1
  /-- The ends of an edge are different. -/
  vert_flip_ne : ∀ d, M.vert (M.flip d) ≠ M.vert d
  /-- The sides of a triangle are different. -/
  edge_next_ne : ∀ d, M.edge ((M.rot⁻¹ * M.flip) d) ≠ M.edge d
  /-- The triangles at an edge are different. -/
  face_flip_ne : ∀ d, M.face (M.flip d) ≠ M.face d

/-- The next dart of a face begins where the dart ends. -/
theorem vert_next (d : D) : M.vert ((M.rot⁻¹ * M.flip) d) = M.vert (M.flip d) :=
  (M.vert_eq_iff _ _).2 ⟨1, by simp⟩

/-- The next dart of a face is on it. -/
theorem face_next (d : D) : M.face ((M.rot⁻¹ * M.flip) d) = M.face d :=
  (M.face_eq_iff _ _).2 ⟨-1, by simp⟩

/-- The darts of a triangle are three. -/
theorem IsTriangulation.face_eq_iff (h : IsTriangulation M) : M.face d' = M.face d ↔
    d' = d ∨ d' = (M.rot⁻¹ * M.flip) d ∨ d' = (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) d) := by
  constructor
  · intro hd
    obtain ⟨n, rfl⟩ := (M.face_eq_iff d d').1 hd.symm
    have h3 : (M.rot⁻¹ * M.flip) ^ n = (M.rot⁻¹ * M.flip) ^ (n % 3) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv n 3, zpow_add, zpow_mul]
      have := h.next_pow
      norm_cast at *
      simp [this]
    rw [h3]
    have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
    rcases this with h | h | h <;> rw [h]
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    exacts [rfl, face_next _, (face_next _).trans (face_next _)]

section Congr

variable {D' V' E' F' : Type*} [Finite D'] {M' : CombinatorialMapB D' V' E' F'}

/-- Cells of two maps with corresponding darts are as many. -/
theorem card_eq_of_equiv {X X' A A' : Type*} (e : X ≃ X') {p : X → A} {p' : X' → A'}
    (hp : Function.Surjective p) (hp' : Function.Surjective p')
    (h : ∀ x y, p x = p y ↔ p' (e x) = p' (e y)) : Nat.card A = Nat.card A' := by
  refine Nat.card_congr (Equiv.ofBijective (fun a => p' (e (Function.surjInv hp a)))
    ⟨fun a b hab => ?_, fun a => ?_⟩)
  · rw [← Function.surjInv_eq hp a, ← Function.surjInv_eq hp b]
    exact (h _ _).2 hab
  · obtain ⟨x, rfl⟩ := hp' a
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨p x, (h _ _).1 (Function.surjInv_eq hp (p x))⟩

/-- Isomorphic combinatorial maps have one genus. -/
theorem hasGenus_of_equiv (e : D ≃ D') (hr : e.permCongr M.rot = M'.rot)
    (hf : e.permCongr M.flip = M'.flip) {g : ℕ} (h : M.HasGenus g) : M'.HasGenus g := by
  have hc : ∀ (s : Equiv.Perm D) d d', s.SameCycle d d' ↔
      (e.permCongr s).SameCycle (e d) (e d') := fun s d d' => by
    refine exists_congr fun n => ?_
    have : (e.permCongr s) ^ n = e.permCongr (s ^ n) := (map_zpow e.permCongrHom s n).symm
    rw [this, Equiv.permCongr_apply, e.symm_apply_apply, e.apply_eq_iff_eq]
  have hn : e.permCongr (M.rot⁻¹ * M.flip) = M'.rot⁻¹ * M'.flip := by
    rw [← hr, ← hf]
    exact map_mul e.permCongrHom M.rot⁻¹ M.flip
  obtain ⟨⟨d₀⟩, ht, hχ⟩ := h
  refine ⟨⟨e d₀⟩, fun d d' => ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := e.surjective d
    obtain ⟨d', rfl⟩ := e.surjective d'
    obtain ⟨s, hs, rfl⟩ := ht d d'
    refine ⟨e.permCongr s, ?_, by simp⟩
    have := Subgroup.mem_map_of_mem e.permCongrHom.toMonoidHom hs
    rw [MonoidHom.map_closure, Set.image_pair] at this
    rw [← hr, ← hf]
    exact this
  · rw [← card_eq_of_equiv e M.vert_surjective M'.vert_surjective fun d d' => by
        rw [M.vert_eq_iff, M'.vert_eq_iff, ← hr, ← hc],
      ← card_eq_of_equiv e M.edge_surjective M'.edge_surjective fun d d' => by
        rw [M.edge_eq_iff, M'.edge_eq_iff, ← hf]; simp,
      ← card_eq_of_equiv e M.face_surjective M'.face_surjective fun d d' => by
        rw [M.face_eq_iff, M'.face_eq_iff, ← hn, ← hc]]
    exact hχ

end Congr

variable [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq E] [DecidableEq F]

/-- The triangulated sphere `S` has the incidences of the combinatorial map `M`. -/
structure IsSphereOf (M : CombinatorialMapB D V E F) (S : LinkSphere F E V) : Prop where
  /-- The sides of a triangle. -/
  mem_sides : ∀ t e, e ∈ S.sides t ↔ ∃ d, M.face d = t ∧ M.edge d = e
  /-- The ends of an edge. -/
  mem_ends : ∀ e v, v ∈ S.ends e ↔ ∃ d, M.edge d = e ∧ M.vert d = v

/-- A combinatorial map with the incidences of a triangulated sphere has genus zero. -/
theorem IsSphereOf.hasGenus {S : LinkSphere F E V} (h : IsSphereOf M S) : M.HasGenus 0 := by
  classical
  refine ⟨?_, fun d d' => ?_, ?_⟩
  · by_contra hD
    rw [not_nonempty_iff] at hD
    have hV : IsEmpty V := M.vert_surjective.isEmpty
    have hE : IsEmpty E := M.edge_surjective.isEmpty
    have hF : IsEmpty F := M.face_surjective.isEmpty
    simpa using S.euler
  · have hC : ∀ t, ∃ d', M.face d' = t ∧ Joined M d d' := by
      by_contra! hC
      obtain ⟨t, ht⟩ := hC
      obtain ⟨a, ha, b, hb, e, hea, heb⟩ := S.linked
        (univ.filter fun t => ∃ d', M.face d' = t ∧ Joined M d d') (subset_univ _)
        ⟨M.face d, mem_filter.2 ⟨mem_univ _, d, rfl, 1, one_mem _, rfl⟩⟩
        ⟨t, mem_sdiff.2 ⟨mem_univ _, fun h => by
          obtain ⟨d', h1, h2⟩ := (mem_filter.1 h).2
          exact ht d' h1 h2⟩⟩
      obtain ⟨x, rfl, hx⟩ := (mem_filter.1 ha).2
      obtain ⟨y, hy, rfl⟩ := (h.mem_sides _ _).1 hea
      obtain ⟨z, rfl, hz⟩ := (h.mem_sides _ _).1 heb
      exact (mem_sdiff.1 hb).2 (mem_filter.2 ⟨mem_univ _, z, rfl,
        (hx.trans (joined_of_face_eq hy.symm)).trans (joined_of_edge_eq hz.symm)⟩)
    obtain ⟨x, hx, hj⟩ := hC (M.face d')
    exact hj.trans (joined_of_face_eq hx)
  · have := S.euler
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    push_cast
    omega

/-- A triangulated surface of genus zero is a triangulated sphere. -/
theorem exists_isSphereOf (h : IsTriangulation M) (hM : M.HasGenus 0) :
    ∃ S : LinkSphere F E V, IsSphereOf M S := by
  classical
  let n := M.rot⁻¹ * M.flip
  have hn : ∀ d, n (n (n d)) = d := fun d => by
    have := DFunLike.congr_fun h.next_pow d
    rw [pow_succ, pow_two] at this
    exact this
  let s : F → Finset E := fun t => univ.filter fun e => ∃ d, M.face d = t ∧ M.edge d = e
  let p : E → Finset V := fun e => univ.filter fun v => ∃ d, M.edge d = e ∧ M.vert d = v
  have hs : ∀ d, s (M.face d) = {M.edge d, M.edge (n d), M.edge (n (n d))} := fun d => by
    ext e
    simp only [s, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, h.face_eq_iff]
    constructor
    · rintro ⟨d', rfl | rfl | rfl, rfl⟩
      exacts [.inl rfl, .inr (.inl rfl), .inr (.inr rfl)]
    · rintro (rfl | rfl | rfl)
      exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr (.inl rfl), rfl⟩, ⟨_, .inr (.inr rfl), rfl⟩]
  have hp : ∀ d, p (M.edge d) = {M.vert d, M.vert (n d)} := fun d => by
    ext v
    simp only [p, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, n, vert_next,
      eq_comm (b := M.edge d), M.edge_eq_iff]
    constructor
    · rintro ⟨d', rfl | rfl, rfl⟩
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨_, .inl rfl, rfl⟩, ⟨_, .inr rfl, rfl⟩]
  have hv : ∀ d, M.vert (n d) ≠ M.vert d := fun d => (vert_next d).trans_ne (h.vert_flip_ne d)
  have he : ∀ d, M.edge (n d) ≠ M.edge d := h.edge_next_ne
  have he' : ∀ d, M.edge (n (n d)) ≠ M.edge d := fun d => by
    have := he (n (n d))
    rw [hn] at this
    exact this.symm
  have hv' : ∀ d, M.vert (n (n d)) ≠ M.vert d := fun d => by
    have := hv (n (n d))
    rw [hn] at this
    exact this.symm
  have hmem : ∀ {d v}, v ∈ p (M.edge d) ↔ v = M.vert d ∨ v = M.vert (n d) := fun {d v} => by
    rw [hp, mem_insert, mem_singleton]
  have hd : ∀ t v, (∃ e ∈ s t, v ∈ p e) ↔ ∃ d, M.face d = t ∧ M.vert d = v := fun t v => by
    constructor
    · rintro ⟨e, he, hv⟩
      obtain ⟨d, rfl, rfl⟩ := (mem_filter.1 he).2
      rcases hmem.1 hv with rfl | rfl
      exacts [⟨d, rfl, rfl⟩, ⟨n d, face_next d, rfl⟩]
    · rintro ⟨d, rfl, rfl⟩
      exact ⟨M.edge d, by simp [hs], by simp [hp]⟩
  have hf : ∀ d, M.face (M.flip (M.rot d)) = M.face d := fun d => by
    rw [← face_next]
    simp [M.flip_flip]
  have hsf : ∀ d, M.edge d ∈ s (M.face d) ∧ M.edge d ∈ s (M.face (M.flip d)) := fun d =>
    ⟨mem_filter.2 ⟨mem_univ _, d, rfl, rfl⟩,
      mem_filter.2 ⟨mem_univ _, M.flip d, rfl, ((M.edge_eq_iff _ _).2 (.inr rfl)).symm⟩⟩
  refine ⟨{
    sides := s
    ends := p
    card_ends := fun e => ?_
    card_sides := fun t => ?_
    sides_at := fun t v => ?_
    two_triangles := fun e => ?_
    linked := fun C _ hC hC' => ?_
    ring := fun v C hCv hC hC' => ?_
    exists_edge := fun v => ?_
    euler := ?_ }, fun t e => by simp [s], fun e v => by simp [p]⟩
  · obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [hp, card_pair (hv d).symm]
  · obtain ⟨d, rfl⟩ := M.face_surjective t
    rw [hs, card_eq_three]
    exact ⟨_, _, _, (he d).symm, (he' d).symm, (he (n d)).symm, rfl⟩
  · by_cases hv0 : ∃ d, M.face d = t ∧ M.vert d = v
    · obtain ⟨d, rfl, rfl⟩ := hv0
      right
      rw [hs, filter_insert, filter_insert, filter_singleton, if_pos (hmem.2 (.inl rfl)),
        if_neg (fun h => (hmem.1 h).elim (hv d).symm (hv' d).symm),
        if_pos (hmem.2 (.inr (by rw [hn]))), card_pair (he' d).symm]
    · left
      rw [card_eq_zero, filter_eq_empty_iff]
      exact fun e he hv => hv0 ((hd t v).1 ⟨e, he, hv⟩)
  · obtain ⟨d, rfl⟩ := M.edge_surjective e
    rw [card_eq_two]
    refine ⟨M.face d, M.face (M.flip d), (h.face_flip_ne d).symm, ?_⟩
    ext t
    simp only [s, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      eq_comm (b := M.edge d), M.edge_eq_iff]
    constructor
    · rintro ⟨d', rfl, rfl | rfl⟩
      exacts [.inl rfl, .inr rfl]
    · rintro (rfl | rfl)
      exacts [⟨_, rfl, .inl rfl⟩, ⟨_, rfl, .inr rfl⟩]
  · by_contra! hcon
    have hC1 : ∀ d, M.face d ∈ C → M.face (M.flip d) ∈ C := fun d hd => by
      by_contra hd'
      exact hcon _ hd _ (mem_sdiff.2 ⟨mem_univ _, hd'⟩) _ (hsf d).1 (hsf d).2
    have hC2 : ∀ d, M.face d ∈ C ↔ M.face (M.flip d) ∈ C := fun d =>
      ⟨hC1 d, fun h => M.flip_flip d ▸ hC1 _ h⟩
    have hC3 : ∀ σ ∈ Subgroup.closure {M.rot, M.flip}, ∀ d, M.face d ∈ C ↔ M.face (σ d) ∈ C := by
      intro σ hσ
      induction hσ using Subgroup.closure_induction with
      | mem σ hσ =>
        rcases hσ with rfl | rfl
        · exact fun d => by rw [hC2 (M.rot d), hf]
        · exact hC2
      | one => exact fun _ => Iff.rfl
      | mul σ σ' _ _ h h' => exact fun d => (h' d).trans (h (σ' d))
      | inv σ _ h => exact fun d => by simpa using (h (σ⁻¹ d)).symm
    obtain ⟨t, ht⟩ := hC
    obtain ⟨t', ht'⟩ := hC'
    obtain ⟨d, rfl⟩ := M.face_surjective t
    obtain ⟨d', rfl⟩ := M.face_surjective t'
    obtain ⟨σ, hσ, rfl⟩ := hM.2.1 d d'
    exact (mem_sdiff.1 ht').2 ((hC3 σ hσ d).1 ht)
  · by_contra! hcon
    obtain ⟨t, ht⟩ := hC
    obtain ⟨t', ht'⟩ := hC'
    obtain ⟨d, rfl, rfl⟩ := (hd t v).1 (mem_filter.1 (hCv ht)).2
    obtain ⟨d', rfl, hd'⟩ := (hd t' _).1 (mem_filter.1 (mem_sdiff.1 ht').1).2
    have hC1 : ∀ x, M.vert x = M.vert d ∨ M.vert (M.flip x) = M.vert d →
        M.face x ∈ C → M.face (M.flip x) ∈ C := fun x hx hxC => by
      have hxv : M.vert d ∈ p (M.edge x) := hmem.2 (hx.imp Eq.symm fun h => by
        rw [← h, vert_next])
      by_contra hx'
      exact hcon _ hxC _ (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, _, (hsf x).2, hxv⟩, hx'⟩) _
        (hsf x).1 (hsf x).2 hxv
    have hrot : ∀ x, M.vert (M.rot x) = M.vert x := fun x => (M.vert_eq_iff _ _).2 ⟨-1, by simp⟩
    refine (mem_sdiff.1 ht').2 ((eq_of_sameCycle (σ := M.rot)
      (F := fun x => M.vert x = M.vert d → M.face x ∈ C) (fun x => ?_)
      ((M.vert_eq_iff _ _).1 hd'.symm)).mp (fun _ => ht) hd')
    rw [hrot]
    refine propext (forall_congr' fun hx => ⟨fun h => ?_, fun h => ?_⟩)
    · rw [← hf]
      exact hC1 _ (.inl ((hrot x).trans hx)) h
    · rw [← hf] at h
      rw [← M.flip_flip (M.rot x)]
      exact hC1 _ (.inr (by rw [M.flip_flip, hrot, hx])) h
  · obtain ⟨d, rfl⟩ := M.vert_surjective v
    exact ⟨M.edge d, by simp [hp]⟩
  · have := hM.2.2
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at this
    push_cast at this
    omega

/-- **The triangulated spheres** are the triangulated surfaces of genus zero. -/
theorem exists_isSphereOf_iff (h : IsTriangulation M) :
    (∃ S : LinkSphere F E V, IsSphereOf M S) ↔ M.HasGenus 0 :=
  ⟨fun ⟨_, h⟩ => h.hasGenus, exists_isSphereOf h⟩

/-! ### The map of a sphere -/

/-- The next side of the same triangle. -/
def nextSide : Equiv.Perm (F × Fin 3) := Equiv.prodCongrRight fun _ => Equiv.addRight 1

omit [Fintype F] [DecidableEq F] in
@[simp]
theorem nextSide_apply (s : F × Fin 3) : nextSide s = (s.1, s.2 + 1) := rfl

namespace Numbering

variable {S : LinkSphere F E V} (N : Numbering S)

/-- The next side begins where a side ends. -/
theorem start_nextSide (s : F × Fin 3) : N.start (nextSide s) = N.stop s := by
  rw [start, stop, nextSide_apply, add_assoc]; rfl

/-- The next side that begins at the same vertex. -/
def rot : Equiv.Perm (F × Fin 3) := N.partner * nextSide⁻¹

/-- The next side at a vertex begins there. -/
theorem start_rot (hN : ∀ s, N.start (N.partner s) = N.stop s) (s : F × Fin 3) :
    N.start (N.rot s) = N.start s := by
  rw [rot, Equiv.Perm.mul_apply, hN, ← N.start_nextSide]
  exact congrArg N.start (nextSide.apply_symm_apply s)

/-- Some side begins at each vertex. -/
theorem start_surjective : Function.Surjective N.start := fun v => by
  obtain ⟨e, he⟩ := S.exists_edge v
  obtain ⟨s, rfl⟩ := N.side_surjective e
  rcases N.mem_ends.1 he with h | h
  · exact ⟨s, h.symm⟩
  · exact ⟨nextSide s, (N.start_nextSide s).trans h.symm⟩

/-- The sides that begin at a vertex follow each other round it. -/
theorem sameCycle_of_start_eq (hN : ∀ s, N.start (N.partner s) = N.stop s) {s s' : F × Fin 3}
    (h : N.start s = N.start s') : N.rot.SameCycle s s' := by
  classical
  have hat : ∀ s, s.1 ∈ univ.filter fun t => ∃ e ∈ S.sides t, N.start s ∈ S.ends e := fun s =>
    mem_filter.2 ⟨mem_univ _, N.side s, (N.mem_sides _ _).2 ⟨_, rfl⟩, N.mem_ends.2 (.inl rfl)⟩
  by_contra hs
  obtain ⟨t, ht, t', ht', e, he, he', hv⟩ := S.ring (N.start s)
    ((univ.filter fun t => ∃ e ∈ S.sides t, N.start s ∈ S.ends e).filter fun t =>
      ∃ i, N.start (t, i) = N.start s ∧ N.rot.SameCycle s (t, i))
    (filter_subset _ _) ⟨s.1, mem_filter.2 ⟨hat s, s.2, rfl, .refl _ _⟩⟩
    ⟨s'.1, mem_sdiff.2 ⟨h ▸ hat s', fun hs' => by
      obtain ⟨-, i, hi, hc⟩ := mem_filter.1 hs'
      have : i = s'.2 := by
        have := N.corner_injective s'.1 (hi.trans h)
        simpa using this
      rw [this] at hc
      exact hs hc⟩⟩
  obtain ⟨-, i, hi, hc⟩ := mem_filter.1 ht
  obtain ⟨ht', hn⟩ := mem_sdiff.1 ht'
  -- The side in the other triangle that begins at the vertex follows the side in the first one, or
  -- comes before it.
  obtain ⟨j, rfl⟩ := (N.mem_sides _ _).1 he
  obtain ⟨j', hj⟩ := (N.mem_sides _ _).1 he'
  have key : ∀ x : F × Fin 3, x.1 = t' → N.start x = N.start s →
      ¬ N.rot.SameCycle s x := fun x hx hx' hxc =>
    hn (mem_filter.2 ⟨ht', x.2, by rw [← hx]; exact hx', by rw [← hx]; exact hxc⟩)
  rcases (N.side_eq_iff _ _).1 hj.symm with hp | hp
  · exact key (t, i) (congrArg Prod.fst hp).symm hi hc
  rcases N.mem_ends.1 hv with h1 | h1
  · -- the common side begins at the vertex in the first triangle
    obtain rfl : i = j := by simpa using N.corner_injective t (hi.trans h1)
    refine key (nextSide (N.partner (t, i))) (congrArg Prod.fst hp).symm ?_ ?_
    · rw [N.start_nextSide, ← hN, N.partner_partner, hi]
    · refine hc.trans ⟨-1, ?_⟩
      rw [zpow_neg_one, rot, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply]
      congr 1
      rw [Equiv.Perm.inv_eq_iff_eq, N.partner_partner]
  · refine key (N.partner (t, j)) (congrArg Prod.fst hp).symm ((hN _).trans h1.symm) ?_
    refine hc.trans ⟨1, ?_⟩
    rw [zpow_one, rot, Equiv.Perm.mul_apply]
    congr 1
    rw [Equiv.Perm.inv_eq_iff_eq]
    refine Prod.ext rfl ?_
    have := hi.trans h1
    rw [← N.start_nextSide] at this
    simpa using N.corner_injective t this

/-- Round a triangle the sides follow each other in their order. -/
theorem rot_inv_mul_partner : N.rot⁻¹ * N.partner = nextSide := by
  rw [rot]; group

/-- The combinatorial map of an oriented triangulated sphere. -/
def toMap (hN : ∀ s, N.start (N.partner s) = N.stop s) : CombinatorialMapB (F × Fin 3) V E F where
  rot := N.rot
  flip := N.partner
  vert := N.start
  edge := N.side
  face := Prod.fst
  flip_flip := N.partner_partner
  flip_ne s h := N.ne_partner s h.symm
  vert_surjective := N.start_surjective
  edge_surjective := N.side_surjective
  face_surjective t := ⟨(t, 0), rfl⟩
  vert_eq_iff s s' := ⟨N.sameCycle_of_start_eq hN, eq_of_sameCycle (N.start_rot hN)⟩
  edge_eq_iff := N.side_eq_iff
  face_eq_iff s s' := by
    rw [N.rot_inv_mul_partner]
    refine ⟨fun h => ?_, eq_of_sameCycle fun _ => rfl⟩
    rcases (by decide : ∀ i j : Fin 3, i = j ∨ i + 1 = j ∨ i + 1 + 1 = j) s.2 s'.2 with h' | h' | h'
    exacts [⟨0, Prod.ext h h'⟩, ⟨1, Prod.ext h h'⟩, ⟨2, Prod.ext h h'⟩]

/-- The walk round the faces of the map is the order of the sides. -/
theorem rot_inv_mul_flip (hN : ∀ s, N.start (N.partner s) = N.stop s) :
    (N.toMap hN).rot⁻¹ * (N.toMap hN).flip = nextSide := N.rot_inv_mul_partner

/-- The map of a sphere is a triangulation. -/
theorem isTriangulation_toMap (hN : ∀ s, N.start (N.partner s) = N.stop s) :
    IsTriangulation (N.toMap hN) where
  next_pow := by
    rw [N.rot_inv_mul_flip]
    ext s : 1
    refine Prod.ext rfl ?_
    exact (by decide : ∀ i : Fin 3, i + 1 + 1 + 1 = i) s.2
  vert_flip_ne s := (hN s).trans_ne (N.start_ne_stop s).symm
  edge_next_ne s h := by
    rw [N.rot_inv_mul_flip] at h
    simpa using N.side_injective s.1 h
  face_flip_ne := N.partner_ne

/-- The map of a sphere has its incidences. -/
theorem isSphereOf_toMap (hN : ∀ s, N.start (N.partner s) = N.stop s) :
    IsSphereOf (N.toMap hN) S where
  mem_sides t e := by
    rw [N.mem_sides]
    exact ⟨fun ⟨i, h⟩ => ⟨(t, i), rfl, h⟩, fun ⟨s, h, h'⟩ => ⟨s.2, by rw [← h]; exact h'⟩⟩
  mem_ends e v := by
    constructor
    · obtain ⟨s, rfl⟩ := N.side_surjective e
      rw [N.mem_ends]
      rintro (rfl | rfl)
      exacts [⟨s, rfl, rfl⟩, ⟨N.partner s, N.side_partner s, hN s⟩]
    · rintro ⟨s, rfl, rfl⟩
      exact N.mem_ends.2 (.inl rfl)

end Numbering

/-- **Every triangulated sphere of the proofs comes from a combinatorial map**, a triangulation of
genus zero. -/
theorem exists_map (S : LinkSphere F E V) :
    ∃ M : CombinatorialMapB (F × Fin 3) V E F,
      IsTriangulation M ∧ M.HasGenus 0 ∧ IsSphereOf M S := by
  obtain ⟨N, hN⟩ := exists_oriented S
  exact ⟨N.toMap hN, N.isTriangulation_toMap hN, (N.isSphereOf_toMap hN).hasGenus,
    N.isSphereOf_toMap hN⟩

/-- **The triangulated spheres of the proofs are the triangulations of genus zero**: sides of
triangles and ends of edges are those of a sphere exactly when they are the incidences of a
combinatorial map of genus zero that is a triangulation. -/
theorem exists_linkSphere_iff (sides : F → Finset E) (ends : E → Finset V) :
    (∃ S : LinkSphere F E V, S.sides = sides ∧ S.ends = ends) ↔
      ∃ M : CombinatorialMapB (F × Fin 3) V E F, IsTriangulation M ∧ M.HasGenus 0 ∧
        (∀ t e, e ∈ sides t ↔ ∃ d, M.face d = t ∧ M.edge d = e) ∧
        ∀ e v, v ∈ ends e ↔ ∃ d, M.edge d = e ∧ M.vert d = v := by
  constructor
  · rintro ⟨S, rfl, rfl⟩
    obtain ⟨M, h, hM, hS⟩ := exists_map S
    exact ⟨M, h, hM, hS.mem_sides, hS.mem_ends⟩
  · rintro ⟨M, h, hM, h1, h2⟩
    obtain ⟨S, hS⟩ := exists_isSphereOf h hM
    exact ⟨S, funext fun t => ext fun e => (hS.mem_sides t e).trans (h1 t e).symm,
      funext fun e => ext fun v => (hS.mem_ends e v).trans (h2 e v).symm⟩

end Published3.Links.SphereMaps

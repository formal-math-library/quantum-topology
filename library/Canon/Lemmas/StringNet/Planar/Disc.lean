/-
Contracting all vertices of a graph on the sphere but one.
-/
import Canon.Lemmas.StringNet.Planar.Exists

/-!
# Contractions of the complement of a face

A face with an embedded boundary is the outside of a disc.  The vertices in the other faces are
contracted to one vertex, whose legs are the other ends of the legs of the vertex that is left out,
in the opposite order.

## Main results

* `StringNet.exists_contraction_disc`: such a contraction, beginning at the last leg.
-/

universe t

namespace StringNet

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

/-- A path read backwards, along the other darts of its edges. -/
theorem isPath_reverse_map_flip {γ : List D} {u w : V} (h : M.IsPath γ u w) :
    M.IsPath (γ.reverse.map M.flip) w u := by
  induction γ generalizing u with
  | nil => exact Eq.symm h
  | cons d γ ih =>
    rw [List.reverse_cons, List.map_append]
    exact isPath_append.2 ⟨_, ih h.2, rfl, by rw [M.flip_flip]; exact h.1⟩

/-- A path in a set of darts with different starts is determined by its start and its length. -/
theorem eq_of_isPath {Z : Set D} (hZ : Set.InjOn M.vert Z) {l l' : List D} {u w w' : V}
    (h : M.IsPath l u w) (h' : M.IsPath l' u w') (hl : ∀ x ∈ l, x ∈ Z) (hl' : ∀ x ∈ l', x ∈ Z)
    (hlen : l.length = l'.length) : l = l' := by
  induction l generalizing l' u with
  | nil => exact (List.length_eq_zero_iff.1 hlen.symm).symm
  | cons d l ih =>
    obtain _ | ⟨d', l'⟩ := l'
    · exact absurd hlen (by simp)
    obtain rfl : d = d' := hZ (hl d List.mem_cons_self) (hl' d' List.mem_cons_self)
      (h.1.trans h'.1.symm)
    rw [ih h.2 h'.2 (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => hl' x (List.mem_cons_of_mem _ hx)) (by simpa using hlen)]

variable {c : D} (hinj : Set.InjOn M.vert {x | M.face x = M.face c})
  (hrim : ∀ x, M.face x = M.face c → M.face (M.flip x) ≠ M.face c)
include hinj hrim

/-- The faces next to a face with embedded boundary lie together in a set of faces that is closed
under passing the other edges. -/
theorem face_flip_step_mem_iff {S : Set F}
    (hS : ∀ x, M.face x ≠ M.face c → M.face (M.flip x) ≠ M.face c → M.face x ∈ S →
      M.face (M.flip x) ∈ S) {y : D} (hy : M.face y = M.face c) :
    M.face (M.flip ((M.rot⁻¹ * M.flip) y)) ∈ S ↔ M.face (M.flip y) ∈ S := by
  classical
  set z := (M.rot⁻¹ * M.flip) y with hz
  have hzc : M.face z = M.face c := by
    rw [← hy]
    exact (M.face_eq_iff _ _).2 ⟨-1, by simp [hz]⟩
  have hzv : M.vert z = M.vert (M.flip y) := by
    conv_rhs => rw [← M.rot.apply_symm_apply (M.flip y)]
    exact (M.vert_rot_eq _).symm
  have hr : ∀ x, M.face (M.rot⁻¹ x) = M.face (M.flip x) := fun x => (M.face_flip_eq x).symm
  let φ : D → Prop := fun x => if x = z then M.face (M.flip y) ∈ S else M.face x ∈ S
  have hne : M.rot⁻¹ z ≠ z := fun h => by
    refine hrim z hzc ?_
    rw [← hr, h, hzc]
  have h := CombinatorialMapB.iff_of_forall_ne (σ := M.rot⁻¹) (φ := φ) (x := z) fun x hx hxz => by
    have hxv : M.vert x = M.vert z := ((M.vert_eq_iff _ _).2 (Equiv.Perm.sameCycle_inv.1 hx)).symm
    have hx1 : M.face x ≠ M.face c := fun h' => hxz (hinj h' hzc hxv)
    by_cases hx2 : M.face (M.flip x) = M.face c
    · have h1 : M.rot⁻¹ x = z := by
        refine hinj ((hr x).trans hx2) hzc ?_
        rw [← hxv]
        conv_rhs => rw [← M.rot.apply_symm_apply x]
        exact (M.vert_rot_eq _).symm
      have h2 : x = M.flip y := M.rot⁻¹.injective (h1.trans hz)
      simp only [φ, h1, if_true, if_neg hxz]
      rw [h2]
    · have h1 : M.rot⁻¹ x ≠ z := fun h' => hx2 (by rw [← hr, h', hzc])
      simp only [φ, if_neg h1, if_neg hxz]
      rw [hr]
      refine ⟨fun h' => ?_, hS x hx1 hx2⟩
      have := hS (M.flip x) hx2 (by rwa [M.flip_flip]) h'
      rwa [M.flip_flip] at this
  simp only [φ, if_neg hne, if_true] at h
  rwa [hr] at h

/-- The faces besides a face with embedded boundary are joined across the other edges. -/
theorem mem_of_forall_ne (hM : ∀ d d' : D, ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d = d')
    {S : Set F} (hS : ∀ x, M.face x ≠ M.face c → M.face (M.flip x) ≠ M.face c → M.face x ∈ S →
      M.face (M.flip x) ∈ S) {f : F} (hf : f ∈ S) (hfc : f ≠ M.face c) {g : F}
    (hg : g ≠ M.face c) : g ∈ S := by
  have hall : ∀ y, M.face y = M.face c → (M.face (M.flip y) ∈ S ↔ M.face (M.flip c) ∈ S) := by
    intro y hy
    obtain ⟨i, rfl⟩ := ((M.face_eq_iff _ _).1 hy.symm).exists_nat_pow_eq
    induction i with
    | zero => rfl
    | succ i ih =>
      have h1 : M.face (((M.rot⁻¹ * M.flip) ^ i) c) = M.face c :=
        ((M.face_eq_iff _ _).2 ⟨i, by rw [zpow_natCast]⟩).symm
      rw [pow_succ', Equiv.Perm.mul_apply, face_flip_step_mem_iff hinj hrim hS h1, ih h1]
  by_cases hc : M.face (M.flip c) ∈ S
  · refine (mem_of_forall_face_flip hM (S := S ∪ {M.face c}) (fun x hx => ?_)
      (Or.inl hf) g).resolve_right hg
    by_cases hx1 : M.face x = M.face c
    · exact Or.inl ((hall x hx1).2 hc)
    · by_cases hx2 : M.face (M.flip x) = M.face c
      · exact Or.inr hx2
      · exact Or.inl (hS x hx1 hx2 (hx.resolve_right hx1))
  · refine (mem_of_forall_face_flip hM (S := S \ {M.face c}) (fun x hx => ?_) ⟨hf, hfc⟩ g).1
    have hx2 : M.face (M.flip x) ≠ M.face c := fun h => hc (by
      rw [← hall _ h, M.flip_flip]
      exact hx.1)
    exact ⟨hS x hx.2 hx2 hx.1, hx2⟩

/-- **All vertices but one of a graph on the sphere can be contracted** to the word of free ends
around that vertex, if its face `M.face c` has an embedded boundary.  One begins at the other side
`d` of the last side of this face, and the strand at `d` is left alone. -/
theorem exists_contraction_disc (hM : M.HasGenus 0) {d : D} {b : List D}
    (hd : (walk M c).reverse.map M.flip = d :: b) :
    ∃ (l : List F) (q : F → D), (M.face d :: l).Nodup ∧ (∀ f, f ∈ M.face d :: l ↔ f ≠ M.face c) ∧
      (∀ f ∈ l, M.face (q f) = f) ∧ ∀ base : F → D, (∀ f ∈ l, base f = q f) →
        ∃ s : Contraction M base (walk M d) (d :: b), s.faces = l := by
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  have hvert : ∀ x, M.vert ((M.rot⁻¹ * M.flip) x) = M.vert (M.flip x) := fun x => by
    conv_rhs => rw [← M.rot.apply_symm_apply (M.flip x)]
    exact (M.vert_rot_eq _).symm
  have hface : ∀ x, M.face ((M.rot⁻¹ * M.flip) x) = M.face x := fun x =>
    (M.face_eq_iff _ _).2 ⟨-1, by simp⟩
  have hrimw : ∀ x, x ∈ d :: b ↔ M.face (M.flip x) = M.face c := fun x => by
    rw [← hd, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [M.flip_flip]
      exact (mem_walk_iff M c y).1 (List.mem_reverse.1 hy)
    · exact fun h => ⟨M.flip x, List.mem_reverse.2 ((mem_walk_iff M c _).2 h), M.flip_flip x⟩
  have hdc : M.face (M.flip d) = M.face c := (hrimw d).1 List.mem_cons_self
  have hdc' : M.face d ≠ M.face c := fun h => hrim _ hdc (by rwa [M.flip_flip])
  set U : Set V := M.vert '' {x | M.face x = M.face c} with hU
  have hZinj : Set.InjOn M.vert {x | M.face (M.flip x) = M.face c} := fun x hx y hy h => by
    refine M.flip.injective ((M.rot⁻¹ * M.flip).injective
      (hinj ((hface _).trans hx) ((hface _).trans hy) ?_))
    rw [hvert, hvert, M.flip_flip, M.flip_flip, h]
  obtain ⟨p, r, hf⟩ := CombinatorialMapB.exists_isForest hM.2.1 (U := U) ⟨_, c, rfl, rfl⟩
  have hcard : {x | M.face x ∉ ({M.face c} : Set F)}.ncard + 2 =
      2 * {f | f ∉ ({M.face c} : Set F)}.ncard + 2 * Uᶜ.ncard +
        {x | M.face (M.flip x) ∈ ({M.face c} : Set F)}.ncard := by
    have h1 : {x | M.face x ∉ ({M.face c} : Set F)} = {x | M.face x = M.face c}ᶜ := rfl
    have h2 : {f | f ∉ ({M.face c} : Set F)} = ({M.face c} : Set F)ᶜ := rfl
    have h3 : {x | M.face (M.flip x) ∈ ({M.face c} : Set F)} =
        M.flip '' {x | M.face x = M.face c} := by
      ext x
      constructor
      · exact fun h => ⟨M.flip x, h, M.flip_flip x⟩
      · rintro ⟨y, hy, rfl⟩
        change M.face (M.flip (M.flip y)) = _
        rwa [M.flip_flip]
    have h4 := Set.ncard_add_ncard_compl {x | M.face x = M.face c}
    have h5 := Set.ncard_add_ncard_compl ({M.face c} : Set F)
    have h6 := Set.ncard_add_ncard_compl U
    have h7 : U.ncard = {x | M.face x = M.face c}.ncard := hinj.ncard_image
    have hE := M.card_darts
    have hχ := hM.2.2
    rw [Set.ncard_singleton] at h5
    rw [h1, h2, h3, Set.ncard_image_of_injective _ M.flip.injective]
    omega
  obtain ⟨l, q, b', h1, h2, h3, h4, h5, h6, h7⟩ := exists_contraction_forest (K := {M.face c}) hf
    (fun x hx => ⟨⟨x, hx, rfl⟩, hrim x hx⟩)
    (fun S hS f hf hfc g hg => mem_of_forall_ne hinj hrim hM.2.1 hS hf hfc hg) hcard (d₀ := d) hdc'
    ⟨_, (hface _).trans hdc, by rw [hvert, M.flip_flip]⟩
  obtain ⟨w, hw, hpath⟩ := exists_walk_eq_cons M c
  replace hpath := isPath_reverse_map_flip
    (show M.IsPath (walk M c) (M.vert c) (M.vert c) from hw ▸ ⟨rfl, hpath⟩)
  rw [hd] at hpath
  obtain rfl : b' = d :: b := by
    refine eq_of_isPath hZinj h6 (hpath.1 ▸ hpath) (fun x hx => (h5 x).1 hx)
      (fun x hx => (hrimw x).1 hx) (List.Perm.length_eq ((List.perm_ext_iff_of_nodup h4 ?_).2
        fun x => (h5 x).trans (hrimw x).symm))
    rw [← hd]
    exact (List.nodup_reverse.2 (nodup_walk M c)).map M.flip.injective
  exact ⟨l, q, h1, h2, h3, h7⟩

end StringNet

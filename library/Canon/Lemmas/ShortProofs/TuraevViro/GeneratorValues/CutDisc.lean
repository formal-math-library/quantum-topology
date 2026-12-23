/-
A triangulated sphere cut along a full spine is a triangulated disc.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Collar
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Euler
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.CutSphere

/-!
# The disc of a full spine

The kept cells are triangles with different corners, an edge is known by its ends, the spine
contains every edge between two of its vertices, no triangle has all corners on it, and it has no
free end.  Then the kept triangles, their corners lifted to the vertices of the cut decomposition,
form a disc whose rim runs through the root sides, and the projection is immersed.

## Main definitions

* `IsFullSpine M A Γ`: the conditions.
* `IsCutRim.cutBelow`, `IsCutRim.cutTriangles`, `IsCutRim.cutRimList`: the projection, the lifted
  triangles and the rim.

## Main results

* `IsCutRim.disc_cut`: the disc.
* `IsCutRim.isImmersed_cut`, `IsCutRim.image_cutTriangles`, `IsCutRim.rimImage_cut`: its projection.
-/

universe t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open Equiv CombinatorialMapB DiscMoves
open scoped Classical

variable {D V E F Rm : Type t} [Finite D] {M : CombinatorialMapB D V E F} {A : Set F} {Γ : Set E}

/-- The corners of the cell at a dart, for a triangle: the two ends of the dart and the end of
the next one round its vertex. -/
def corners (M : CombinatorialMapB D V E F) (d : D) : Finset V :=
  {M.vert d, M.vert (M.flip d), M.vert (M.flip (M.rot d))}

/-- The cells in `A` are triangles known by their corners, the edges are known by their ends, and
the spine is a full subcomplex without free ends and without triangles. -/
structure IsFullSpine (M : CombinatorialMapB D V E F) (A : Set F) (Γ : Set E) : Prop where
  vert_flip_ne : ∀ d, M.vert (M.flip d) ≠ M.vert d
  eq_of_ends : ∀ d d', M.vert d = M.vert d' → M.vert (M.flip d) = M.vert (M.flip d') → d = d'
  next_three : ∀ d, M.face d ∈ A →
    (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) d)) = d
  eq_of_corners : ∀ d d', M.face d ∈ A → M.face d' ∈ A → corners M d = corners M d' →
    M.face d = M.face d'
  mem_of_onSpine : ∀ d, OnSpine M Γ (M.vert d) → OnSpine M Γ (M.vert (M.flip d)) → M.edge d ∈ Γ
  exists_off : ∀ d, M.face d ∈ A → ∃ v ∈ corners M d, ¬OnSpine M Γ v
  exists_ne : ∀ d, M.edge d ∈ Γ → ∃ d', d' ≠ d ∧ M.vert d' = M.vert d ∧ M.edge d' ∈ Γ
  face_or : ∀ d, M.edge d ∈ Γ → M.face d ∈ A ∨ M.face (M.flip d) ∈ A

theorem vert_next (M : CombinatorialMapB D V E F) (d : D) :
    M.vert ((M.rot⁻¹ * M.flip) d) = M.vert (M.flip d) :=
  (M.vert_eq_iff _ _).2 ⟨1, by simp [Perm.mul_apply]⟩

theorem next_flip_rot (M : CombinatorialMapB D V E F) (d : D) :
    (M.rot⁻¹ * M.flip) (M.flip (M.rot d)) = d := by
  rw [Perm.mul_apply, M.flip_flip, Perm.inv_def, Equiv.symm_apply_apply]

namespace IsFullSpine

variable (hf : IsFullSpine M A Γ)

include hf

theorem next_next {d : D} (hd : M.face d ∈ A) :
    (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) d) = M.flip (M.rot d) :=
  (M.rot⁻¹ * M.flip).injective ((hf.next_three d hd).trans (next_flip_rot M d).symm)

theorem eq_or_of_face_eq {d e : D} (hd : M.face d ∈ A) (he : M.face d = M.face e) :
    e = d ∨ e = (M.rot⁻¹ * M.flip) d ∨ e = M.flip (M.rot d) := by
  obtain ⟨k, hk⟩ := ((M.face_eq_iff d e).1 he).exists_nat_pow_eq
  subst hk
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have hk : M.face d = M.face (((M.rot⁻¹ * M.flip) ^ k) d) :=
      (M.face_eq_iff _ _).2 ⟨k, by rw [zpow_natCast]⟩
    rw [pow_succ', Perm.mul_apply]
    rcases ih hk with e | e | e <;> rw [e]
    exacts [Or.inr (Or.inl rfl), Or.inr (Or.inr (hf.next_next hd)),
      Or.inl (next_flip_rot M d)]

/-- No vertex has one dart. -/
theorem rot_ne {d : D} (hd : M.face d ∈ A) : M.rot d ≠ d := fun e => by
  have h1 := hf.next_next hd
  rw [e] at h1
  refine hf.vert_flip_ne ((M.rot⁻¹ * M.flip) d) ?_
  rw [← vert_next M ((M.rot⁻¹ * M.flip) d), h1, vert_next]

/-- No vertex off the spine has two darts. -/
theorem rot_rot_ne {d : D} (hd : M.face d ∈ A) (hd' : M.face (M.rot d) ∈ A) :
    M.rot (M.rot d) ≠ d := fun e => by
  have hc : corners M d = corners M (M.rot d) := by
    simp only [corners, e, vert_rot_eq]
    exact congrArg (insert _) (Finset.pair_comm _ _)
  rcases hf.eq_or_of_face_eq hd (hf.eq_of_corners d _ hd hd' hc) with h | h | h
  · exact hf.rot_ne hd h
  · refine hf.vert_flip_ne d ?_
    rw [← vert_next M d, ← h, vert_rot_eq]
  · refine hf.vert_flip_ne (M.rot d) ?_
    rw [← h]

theorem corners_three {d : D} (hd : M.face d ∈ A) :
    M.vert d ≠ M.vert (M.flip d) ∧ M.vert d ≠ M.vert (M.flip (M.rot d)) ∧
      M.vert (M.flip d) ≠ M.vert (M.flip (M.rot d)) :=
  ⟨(hf.vert_flip_ne d).symm, fun e => hf.vert_flip_ne (M.rot d) (e.symm.trans (vert_rot_eq M d).symm),
    fun e => hf.rot_ne hd (hf.eq_of_ends _ _ (vert_rot_eq M d).symm e).symm⟩

end IsFullSpine

namespace IsCutRim

variable {j : Rm → D} {ν : Perm Rm} (h : IsCutRim M A Γ j ν) [Finite Rm]

include h

/-- The vertex under a vertex of the cut decomposition. -/
def cutBelow (q : Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹))) : V :=
  Quotient.lift (fun x => M.vert (cutProj M A j x))
    (fun _ _ e => h.vert_cutProj_eq (Quotient.sound e)) q

@[simp]
theorem cutBelow_vert (x : CutDart M A Rm) :
    h.cutBelow (h.cutMap.vert x) = M.vert (cutProj M A j x) :=
  rfl

theorem cutBelow_end (x : CutDart M A Rm) :
    h.cutBelow (h.cutMap.vert (h.cutMap.flip x)) = M.vert (M.flip (cutProj M A j x)) := by
  rw [cutBelow_vert]
  exact congrArg M.vert (h.cutProj_cutFlip x)

/-- A kept triangle lifted to the cut decomposition. -/
def cutTriangle (d : {d : D // M.face d ∈ A}) :
    Finset (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹))) :=
  {h.cutMap.vert (.inl d), h.cutMap.vert (h.cutMap.flip (.inl d)),
    h.cutMap.vert (h.cutMap.flip (h.cutMap.rot (.inl d)))}

/-- The lifted triangles. -/
def cutTriangles :
    Finset (Finset (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹)))) :=
  (Set.toFinite (Set.range h.cutTriangle)).toFinset

theorem mem_cutTriangles {t} : t ∈ h.cutTriangles ↔ ∃ d, h.cutTriangle d = t :=
  (Set.toFinite (Set.range h.cutTriangle)).mem_toFinset.trans Set.mem_range

theorem image_cutTriangle [DecidableEq V] (d : {d : D // M.face d ∈ A}) :
    (h.cutTriangle d).image h.cutBelow = {M.vert d.1, M.vert (M.flip d.1),
      M.vert (M.flip (M.rot d.1))} := by
  simp only [cutTriangle, Finset.image_insert, Finset.image_singleton, h.cutBelow_end,
    h.cutProj_rot_inl, cutBelow_vert, cutProj_inl]

theorem flip_rot_inl (d : {d : D // M.face d ∈ A}) :
    ∃ hm, h.cutMap.flip (h.cutMap.rot (.inl d)) = .inl ⟨M.flip (M.rot d.1), hm⟩ := by
  obtain ⟨hm, e⟩ := h.rot_inl d
  refine ⟨hm, ?_⟩
  rw [e]
  exact h.cutMap.flip_flip _

theorem vert_next_inl (d : {d : D // M.face d ∈ A}) :
    h.cutMap.vert (.inl ⟨(M.rot⁻¹ * M.flip) d.1, by rw [face_next]; exact d.2⟩) =
      h.cutMap.vert (h.cutMap.flip (.inl d)) := by
  refine (congrArg h.cutMap.vert ?_).trans (vert_next h.cutMap (.inl d))
  rw [h.cutMap_next, cutStep_inl]

variable (hf : IsFullSpine M A Γ)

include hf

/-- A lifted triangle is read the same from each of its corners. -/
theorem cutTriangle_prev (d : {d : D // M.face d ∈ A}) (hm : M.face (M.flip (M.rot d.1)) ∈ A) :
    h.cutTriangle ⟨M.flip (M.rot d.1), hm⟩ = h.cutTriangle d := by
  obtain ⟨hm', e⟩ := h.flip_rot_inl d
  obtain ⟨hm₂, e₂⟩ := h.flip_rot_inl ⟨M.flip (M.rot d.1), hm⟩
  have h3 : M.flip (M.rot (M.flip (M.rot d.1))) = (M.rot⁻¹ * M.flip) d.1 := by
    rw [← hf.next_next hm, next_flip_rot]
  have v3 : h.cutMap.vert (h.cutMap.flip (h.cutMap.rot (.inl ⟨M.flip (M.rot d.1), hm⟩))) =
      h.cutMap.vert (h.cutMap.flip (.inl d)) := by
    rw [e₂, ← h.vert_next_inl d]
    exact congrArg (fun x => h.cutMap.vert (.inl x)) (Subtype.ext h3)
  have v2 : h.cutMap.vert (h.cutMap.flip (.inl ⟨M.flip (M.rot d.1), hm⟩)) =
      h.cutMap.vert (.inl d) := by
    rw [show (Sum.inl ⟨M.flip (M.rot d.1), hm⟩ : CutDart M A Rm) = _ from e.symm,
      h.cutMap.flip_flip, vert_rot_eq]
  rw [cutTriangle, v2, v3, cutTriangle, e]
  ext
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- The corners of a lifted triangle. -/
theorem exists_corner {d : {d : D // M.face d ∈ A}} {q} (hq : q ∈ h.cutTriangle d) :
    ∃ d', h.cutMap.vert (.inl d') = q ∧ h.cutTriangle d' = h.cutTriangle d := by
  obtain ⟨hm, e⟩ := h.flip_rot_inl d
  simp only [cutTriangle, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨d, rfl, rfl⟩
  · let d' : {d : D // M.face d ∈ A} :=
      ⟨(M.rot⁻¹ * M.flip) d.1, by rw [face_next]; exact d.2⟩
    refine ⟨d', h.vert_next_inl d, ?_⟩
    have hp : M.flip (M.rot d'.1) = d.1 := by
      show M.flip (M.rot ((M.rot⁻¹ * M.flip) d.1)) = d.1
      rw [Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, M.flip_flip]
    rw [← h.cutTriangle_prev hf d' (by rw [hp]; exact d.2)]
    exact congrArg h.cutTriangle (Subtype.ext hp)
  · exact ⟨⟨_, hm⟩, by rw [e], h.cutTriangle_prev hf d hm⟩

/-- Different darts at a vertex of the cut decomposition lie over different darts. -/
theorem eq_of_vert_eq_of_cutProj_eq {x y : CutDart M A Rm}
    (e : h.cutMap.vert x = h.cutMap.vert y) (e' : cutProj M A j x = cutProj M A j y) : x = y := by
  have key : ∀ (d : {d : D // M.face d ∈ A}) (b : Rm),
      h.cutMap.vert (.inl d) = h.cutMap.vert (.inr b) → M.flip (j b) ≠ d.1 := by
    intro d b hv hp
    have hd : M.edge d.1 ∈ Γ := by
      rw [← hp, M.edge_flip_eq]
      exact h.edge_rim b
    obtain ⟨n, b', hb', hflip, hmin⟩ := h.exists_rot_iterate_eq_inr d ⟨d.1, rfl, hd⟩
    obtain rfl : b' = b := h.vert_inr_injective (by
      show h.cutMap.vert (.inr b') = h.cutMap.vert (.inr b)
      rw [← hv, ← hb', vert_iterate_rot])
    rw [hp] at hflip
    obtain ⟨d', hd', hdv, hdΓ⟩ := hf.exists_ne d.1 hd
    obtain ⟨k, hk⟩ := ((M.vert_eq_iff d.1 d').1 hdv.symm).exists_nat_pow_eq
    rw [← Perm.iterate_eq_pow] at hk
    have hper : Function.IsPeriodicPt M.rot (n + 1) d.1 := hflip.symm
    rw [← hper.iterate_mod_apply] at hk
    obtain hr | hr := Nat.eq_zero_or_pos (k % (n + 1))
    · rw [hr] at hk
      exact hd' hk.symm
    · refine hmin (k % (n + 1) - 1) (by have := Nat.mod_lt k (show n + 1 > 0 by omega); omega) ?_
      rw [Nat.sub_add_cancel hr, hk]
      exact hdΓ
  rcases x with x | a <;> rcases y with y | b
  · exact congrArg Sum.inl (Subtype.ext e')
  · exact absurd e'.symm (key x b e)
  · exact absurd e' (key y a e.symm)
  · exact congrArg Sum.inr (h.injective (M.flip.injective e'))

/-- A dart of the cut decomposition is known by its vertex and the vertex under its end. -/
theorem eq_of_vert_eq {x y : CutDart M A Rm} (e : h.cutMap.vert x = h.cutMap.vert y)
    (e' : h.cutBelow (h.cutMap.vert (h.cutMap.flip x)) =
      h.cutBelow (h.cutMap.vert (h.cutMap.flip y))) : x = y := by
  rw [h.cutBelow_end, h.cutBelow_end] at e'
  exact h.eq_of_vert_eq_of_cutProj_eq hf e (hf.eq_of_ends _ _ (h.vert_cutProj_eq e) e')

theorem vert_flip_ne_vert (x : CutDart M A Rm) :
    h.cutMap.vert (h.cutMap.flip x) ≠ h.cutMap.vert x := fun e =>
  hf.vert_flip_ne (cutProj M A j x) (by
    rw [← h.cutBelow_end, e, cutBelow_vert])

theorem card_cutTriangle (d : {d : D // M.face d ∈ A}) : (h.cutTriangle d).card = 3 := by
  obtain ⟨h1, h2, h3⟩ := hf.corners_three d.2
  have key : ((h.cutTriangle d).image h.cutBelow).card = 3 := by
    rw [h.image_cutTriangle, Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]
  exact le_antisymm Finset.card_le_three (key ▸ Finset.card_image_le)

/-- Equal lifted triangles lie over one cell. -/
theorem eq_of_cutTriangle_eq {d d' : {d : D // M.face d ∈ A}}
    (e : h.cutTriangle d = h.cutTriangle d') : M.face d.1 = M.face d'.1 := by
  have := congrArg (Finset.image h.cutBelow) e
  rw [h.image_cutTriangle, h.image_cutTriangle] at this
  exact hf.eq_of_corners _ _ d.2 d'.2 (by simpa [corners] using this)

/-- The triangles round a vertex are read from its darts. -/
theorem filter_cutTriangles (q : Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹)))
    {t} : t ∈ h.cutTriangles.filter (q ∈ ·) ↔
      ∃ d, h.cutMap.vert (.inl d) = q ∧ h.cutTriangle d = t := by
  rw [Finset.mem_filter, h.mem_cutTriangles]
  constructor
  · rintro ⟨⟨d, rfl⟩, hq⟩
    exact h.exists_corner hf hq
  · rintro ⟨d, rfl, rfl⟩
    exact ⟨⟨d, rfl⟩, Finset.mem_insert_self _ _⟩

omit h hf [Finite Rm] [Finite D] in
/-- The pairs of a list of values on an initial segment. -/
theorem mem_pairs_map_range {U : Type*} (f : ℕ → U) {p : U × U} :
    ∀ {k : ℕ}, p ∈ pairs ((List.range (k + 1)).map f) ↔ ∃ i < k, p = (f i, f (i + 1))
  | 0 => by simp [List.range_succ, pairs_singleton]
  | k + 1 => by
    rw [List.range_succ, List.range_succ, List.map_append, List.map_append, List.append_assoc,
      List.map_singleton, List.map_singleton, List.singleton_append, pairs_append_cons,
      ← List.map_singleton, ← List.map_append, ← List.range_succ, List.mem_append,
      mem_pairs_map_range f]
    simp only [pairs_cons_cons, pairs_singleton, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      exacts [⟨i, by omega, rfl⟩, ⟨k, by omega, rfl⟩]
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      exacts [Or.inl ⟨i, hi, rfl⟩, Or.inr rfl]

omit h hf [Finite Rm] [Finite D] in
theorem mem_sides_map_range {U : Type*} (f : ℕ → U) {p : U × U} {k : ℕ} (hk : 0 < k)
    (hper : f k = f 0) : p ∈ sides ((List.range k).map f) ↔ ∃ i < k, p = (f i, f (i + 1)) := by
  have e : (List.range k).map f ++ ((List.range k).map f).take 1 = (List.range (k + 1)).map f := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [List.range_succ (n := k + 1), List.map_append, List.range_succ_eq_map]
    simp [hper]
  rw [sides, e, mem_pairs_map_range]

omit h hf [Finite Rm] [Finite D] in
theorem mem_fan_map_range {U : Type*} [DecidableEq U] (q : U) (f : ℕ → U) {t : Finset U} {k : ℕ} :
    t ∈ fan q ((List.range (k + 1)).map f) ↔ ∃ i < k, t = {q, f i, f (i + 1)} := by
  simp only [fan, Finset.mem_image, List.mem_toFinset, mem_pairs_map_range]
  exact ⟨fun ⟨p, ⟨i, hi, e⟩, ht⟩ => ⟨i, hi, by rw [← ht, e]⟩,
    fun ⟨i, hi, e⟩ => ⟨_, ⟨i, hi, rfl⟩, e.symm⟩⟩

/-- The neighbour along the turns from a dart. -/
def link (x : CutDart M A Rm) (i : ℕ) :
    Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹)) :=
  h.cutMap.vert (h.cutMap.flip (h.cutMap.rot^[i] x))

omit hf in
theorem cutTriangle_link {x : CutDart M A Rm} {i : ℕ} {d} (e : h.cutMap.rot^[i] x = .inl d) :
    h.cutTriangle d = {h.cutMap.vert x, h.link x i, h.link x (i + 1)} := by
  rw [link, link, Function.iterate_succ_apply', e, cutTriangle, ← e, vert_iterate_rot]

theorem nodup_link {x : CutDart M A Rm} {k : ℕ}
    (hk : k ≤ Function.minimalPeriod h.cutMap.rot x) :
    (h.cutMap.vert x :: (List.range k).map (h.link x)).Nodup := by
  refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_range.map_on fun i hi i' hi' e => ?_⟩
  · obtain ⟨i, -, e⟩ := List.mem_map.1 hm
    exact h.vert_flip_ne_vert hf (h.cutMap.rot^[i] x) (e.trans (vert_iterate_rot h.cutMap x i).symm)
  · rw [List.mem_range] at hi hi'
    exact Function.iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.2 (by omega))
      (Set.mem_Iio.2 (by omega)) (h.eq_of_vert_eq hf
        (by rw [vert_iterate_rot, vert_iterate_rot]) (congrArg h.cutBelow e))

/-- The vertices of the root sides, in the order of the rim. -/
def cutRimList (b₀ : Rm) :
    List (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹))) :=
  (List.range (Function.minimalPeriod (⇑ν⁻¹) b₀)).map
    fun i => h.cutMap.vert (.inr ((⇑ν⁻¹)^[i] b₀))

omit h hf [Finite D] in
theorem minimalPeriod_rim_pos (b₀ : Rm) : 0 < Function.minimalPeriod (⇑ν⁻¹) b₀ :=
  Function.minimalPeriod_pos_of_mem_periodicPts (ν⁻¹.injective.mem_periodicPts b₀)

variable (hs : IsSphereSpine M A Γ)

include hs

omit hf in
theorem exists_iterate_eq (b₀ b : Rm) :
    ∃ i < Function.minimalPeriod (⇑ν⁻¹) b₀, (⇑ν⁻¹)^[i] b₀ = b := by
  obtain ⟨k, hk⟩ := (Perm.sameCycle_inv.2 (h.sameCycle_rim hs b₀ b)).exists_nat_pow_eq
  refine ⟨k % Function.minimalPeriod (⇑ν⁻¹) b₀, Nat.mod_lt _ (minimalPeriod_rim_pos (ν := ν) b₀), ?_⟩
  rw [Function.iterate_mod_minimalPeriod_eq, Perm.iterate_eq_pow, hk]

omit hf in
theorem mem_cutRimList {b₀ : Rm} {q} :
    q ∈ h.cutRimList b₀ ↔ ∃ b, h.cutMap.vert (.inr b) = q := by
  simp only [cutRimList, List.mem_map, List.mem_range]
  refine ⟨fun ⟨i, _, e⟩ => ⟨_, e⟩, fun ⟨b, e⟩ => ?_⟩
  obtain ⟨i, hi, rfl⟩ := h.exists_iterate_eq hs b₀ b
  exact ⟨i, hi, e⟩

omit hf in
theorem mem_cutRimList_iff {b₀ : Rm} {q} :
    q ∈ h.cutRimList b₀ ↔ OnSpine M Γ (h.cutBelow q) := by
  rw [h.mem_cutRimList hs]
  refine ⟨fun ⟨b, e⟩ => e ▸ h.onSpine_cutProj_inr b, fun hq => ?_⟩
  obtain ⟨x, rfl⟩ := h.cutMap.vert_surjective q
  rcases x with d | b
  · obtain ⟨b, hb⟩ := h.exists_vert_inr d hq
    exact ⟨b, hb.symm⟩
  · exact ⟨b, rfl⟩

omit hf in
theorem mem_sides_cutRimList {b₀ : Rm} {p} : p ∈ sides (h.cutRimList b₀) ↔
    ∃ b, p = (h.cutMap.vert (.inr (ν b)), h.cutMap.vert (.inr b)) := by
  rw [cutRimList, mem_sides_map_range _ (minimalPeriod_rim_pos (ν := ν) b₀)
    (by rw [Function.iterate_minimalPeriod]; rfl)]
  constructor
  · rintro ⟨i, -, rfl⟩
    refine ⟨(⇑ν⁻¹)^[i + 1] b₀, ?_⟩
    have e1 : ν (ν⁻¹ ((⇑ν⁻¹)^[i] b₀)) = (⇑ν⁻¹)^[i] b₀ := ν.apply_symm_apply _
    rw [Function.iterate_succ_apply', e1]
  · rintro ⟨b, rfl⟩
    obtain ⟨i, hi, e⟩ := h.exists_iterate_eq hs b₀ (ν b)
    refine ⟨i, hi, ?_⟩
    have e1 : ν⁻¹ (ν b) = b := ν.symm_apply_apply b
    rw [Function.iterate_succ_apply', e, e1]

omit hf hs in
theorem nodup_cutRimList (b₀ : Rm) : (h.cutRimList b₀).Nodup :=
  List.nodup_range.map_on fun _ hi _ hi' e =>
    Function.iterate_injOn_Iio_minimalPeriod (List.mem_range.1 hi) (List.mem_range.1 hi')
      (h.vert_inr_injective e)

omit hs in
theorem three_le_length_cutRimList (b₀ : Rm) : 3 ≤ (h.cutRimList b₀).length := by
  rw [cutRimList, List.length_map, List.length_range]
  have hpos := minimalPeriod_rim_pos (ν := ν) b₀
  by_contra hlt
  have hp := Function.isPeriodicPt_minimalPeriod (⇑ν⁻¹) b₀
  have hne : ∀ c, ν c ≠ c := fun c e => h.vert_flip_ne_vert hf (.inr c) (by
    show h.cutMap.vert (h.cutFlip (.inr c)) = _
    rw [cutFlip_inr, h.vert_inl_rim, e])
  obtain h1 | h2 : Function.minimalPeriod (⇑ν⁻¹) b₀ = 1 ∨
      Function.minimalPeriod (⇑ν⁻¹) b₀ = 2 := by omega
  · rw [h1] at hp
    have e : ν⁻¹ b₀ = b₀ := hp
    exact hne b₀ (by conv_lhs => rw [← e]; rw [Perm.inv_def, Equiv.apply_symm_apply])
  · rw [h2] at hp
    have hν : ν (ν b₀) = b₀ := by
      conv_lhs => rw [← (show ν⁻¹ (ν⁻¹ b₀) = b₀ from hp)]
      simp
    -- two root sides with the same ends
    have hx : h.cutMap.vert (.inr b₀) =
        h.cutMap.vert (.inl ⟨j (ν b₀), h.face_rim _⟩) := by rw [h.vert_inl_rim, hν]
    refine Sum.inr_ne_inl (h.eq_of_vert_eq hf hx ?_)
    have e1 : h.cutMap.flip (.inr b₀) = .inl ⟨j b₀, h.face_rim _⟩ := rfl
    have e2 : h.cutMap.flip (.inl ⟨j (ν b₀), h.face_rim _⟩) = .inr (ν b₀) :=
      h.cutFlip_inl_rim rfl
    rw [e1, e2, h.vert_inl_rim]

/-- **The lifted triangles have fans at the rim and cycles elsewhere.** -/
theorem isStarred_cut (b₀ : Rm) : IsStarred (h.cutRimList b₀) h.cutTriangles := by
  refine ⟨h.nodup_cutRimList b₀, h.three_le_length_cutRimList hf b₀, fun t ht => ?_,
    ?_, ?_⟩
  · obtain ⟨d, rfl⟩ := h.mem_cutTriangles.1 ht
    exact h.card_cutTriangle hf d
  · intro h' v j' hh hj
    obtain ⟨b, hb⟩ := (h.mem_sides_cutRimList hs).1 hh
    obtain ⟨c, hc⟩ := (h.mem_sides_cutRimList hs).1 hj
    simp only [Prod.mk.injEq] at hb hc
    obtain ⟨rfl, rfl⟩ := hb
    obtain ⟨hbc, rfl⟩ := hc
    obtain rfl : b = ν c := h.vert_inr_injective hbc
    obtain ⟨n, hn, -, hin⟩ := h.rot_iterate_inr (ν c)
    set x := h.cutMap.rot (.inr (ν c)) with hx
    have hxi : ∀ m ≤ n, ∃ d, h.cutMap.rot^[m] x = .inl d := fun m hm => by
      obtain ⟨hm', e⟩ := hin m hm
      exact ⟨_, by rw [hx, ← Function.iterate_succ_apply, e]⟩
    have hlast : h.cutMap.rot^[n + 1] x = .inr (ν c) := by
      rw [hx, ← Function.iterate_succ_apply, hn]
    have hv : h.cutMap.vert x = h.cutMap.vert (.inr (ν c)) := vert_rot_eq _ _
    have hper : n + 2 ≤ Function.minimalPeriod h.cutMap.rot x := by
      by_contra hlt
      have hpos := Function.minimalPeriod_pos_of_mem_periodicPts
        (h.cutMap.rot.injective.mem_periodicPts x)
      have hp := Function.isPeriodicPt_minimalPeriod h.cutMap.rot x
      have hp' : h.cutMap.rot^[Function.minimalPeriod h.cutMap.rot x] (.inr (ν c)) = .inr (ν c) :=
        h.cutMap.rot.injective (by
          rw [← Function.iterate_succ_apply' h.cutMap.rot, Function.iterate_succ_apply]
          exact hp)
      obtain ⟨hm, e⟩ := hin (Function.minimalPeriod h.cutMap.rot x - 1) (by omega)
      rw [Nat.sub_add_cancel hpos, hp'] at e
      exact Sum.inr_ne_inl e
    refine ⟨((List.range (n + 2)).map (h.link x)).reverse, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_reverse, List.range_succ, List.map_append, List.map_singleton,
        List.getLast?_concat, link, hlast]
      exact congrArg some (h.vert_inl_rim (ν c))
    · rw [List.getLast?_reverse, List.range_succ_eq_map, List.map_cons, List.head?_cons, link,
        Function.iterate_zero_apply, hx, h.rot_inr]
      have e : h.cutMap.flip (.inl ⟨j (ν⁻¹ (ν c)), h.face_rim _⟩) = .inr (ν⁻¹ (ν c)) :=
        h.cutFlip_inl_rim rfl
      rw [e, show ν⁻¹ (ν c) = c from ν.symm_apply_apply c]
    · have := h.nodup_link hf hper
      rw [hv] at this
      exact ((List.reverse_perm _).cons _).nodup_iff.2 this
    · simp
    · rw [fan_reverse]
      ext t
      rw [h.filter_cutTriangles hf, mem_fan_map_range]
      constructor
      · rintro ⟨d, hd, rfl⟩
        obtain ⟨k, hk⟩ := ((h.cutMap.vert_eq_iff x (.inl d)).1 (hv.trans hd.symm)).exists_nat_pow_eq
        rw [← Perm.iterate_eq_pow] at hk
        have hp : Function.IsPeriodicPt h.cutMap.rot (n + 2) x := by
          show h.cutMap.rot^[n + 2] x = x
          rw [Function.iterate_succ_apply', hlast, hx]
        rw [← hp.iterate_mod_apply] at hk
        have hlt : k % (n + 2) < n + 1 := by
          have := Nat.mod_lt k (show n + 2 > 0 by omega)
          by_contra hge
          rw [show k % (n + 2) = n + 1 by omega, hlast] at hk
          exact Sum.inr_ne_inl hk
        exact ⟨_, hlt, by rw [h.cutTriangle_link hk, hv]⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨d, hd⟩ := hxi i (by omega)
        exact ⟨d, by rw [← hd, vert_iterate_rot, hv], by rw [h.cutTriangle_link hd, hv]⟩
  · intro t q ht hq hqw
    obtain ⟨d₀, rfl⟩ := h.mem_cutTriangles.1 ht
    obtain ⟨d, rfl, -⟩ := h.exists_corner hf hq
    have hoff : ¬OnSpine M Γ (M.vert d.1) := fun e =>
      hqw ((h.mem_cutRimList_iff hs).2 e)
    set x : CutDart M A Rm := .inl d with hx
    have hall : ∀ i, ∃ d', h.cutMap.rot^[i] x = .inl d' := fun i => by
      obtain ⟨hm, e⟩ := h.rot_iterate_inl d (n := i) fun m _ hm =>
        hoff ⟨_, vert_iterate_rot M d.1 (m + 1), hm⟩
      exact ⟨_, e⟩
    set p := Function.minimalPeriod h.cutMap.rot x
    have hpos : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
      (h.cutMap.rot.injective.mem_periodicPts x)
    have hp : h.cutMap.rot^[p] x = x := Function.isPeriodicPt_minimalPeriod h.cutMap.rot x
    have h3 : 3 ≤ p := by
      have key : ∀ i, (∀ m < i, M.edge (M.rot^[m + 1] d.1) ∉ Γ) → h.cutMap.rot^[i] x = x →
          M.rot^[i] d.1 = d.1 := fun i hi e => by
        obtain ⟨hm, e'⟩ := h.rot_iterate_inl d hi
        rw [hx] at e
        rw [e] at e'
        exact (congrArg Subtype.val (Sum.inl.inj e')).symm
      have hnΓ : ∀ i, ∀ m < i, M.edge (M.rot^[m + 1] d.1) ∉ Γ := fun i m _ hm =>
        hoff ⟨_, vert_iterate_rot M d.1 (m + 1), hm⟩
      have hd1 : M.face (M.rot d.1) ∈ A := h.face_mem _ (hnΓ 1 0 (by omega))
      by_contra hlt
      obtain h1 | h2 : p = 1 ∨ p = 2 := by omega
      · exact hf.rot_ne d.2 (key 1 (hnΓ 1) (h1 ▸ hp))
      · exact hf.rot_rot_ne d.2 hd1 (key 2 (hnΓ 2) (h2 ▸ hp))
    refine ⟨(List.range p).map (h.link x), h.nodup_link hf le_rfl, by simp; omega, ?_⟩
    have hcl : h.link x p = h.link x 0 := by rw [link, link, hp, Function.iterate_zero_apply]
    ext t
    rw [h.filter_cutTriangles hf, cone, Finset.mem_image]
    simp only [List.mem_toFinset, mem_sides_map_range _ hpos hcl]
    constructor
    · rintro ⟨d', hd', rfl⟩
      obtain ⟨k, hk⟩ := ((h.cutMap.vert_eq_iff x (.inl d')).1 hd'.symm).exists_nat_pow_eq
      rw [← Perm.iterate_eq_pow, ← Function.iterate_mod_minimalPeriod_eq] at hk
      exact ⟨_, ⟨_, Nat.mod_lt k hpos, rfl⟩, (h.cutTriangle_link hk).symm⟩
    · rintro ⟨_, ⟨i, -, rfl⟩, rfl⟩
      obtain ⟨d', hd'⟩ := hall i
      exact ⟨d', by rw [← hd', vert_iterate_rot], h.cutTriangle_link hd'⟩

/-- **The lifted triangles are joined across their sides.** -/
theorem isEdgeConnected_cut : IsEdgeConnected h.cutTriangles := by
  intro t ht t' ht'
  let R := Relation.ReflTransGen fun a b =>
    a ∈ h.cutTriangles ∧ b ∈ h.cutTriangles ∧ (a ∩ b).card = 2
  have hmem : ∀ d, h.cutTriangle d ∈ h.cutTriangles := fun d => h.mem_cutTriangles.2 ⟨d, rfl⟩
  have hsymm : ∀ a b, R a b → R b a := fun a b hab =>
    Relation.reflTransGen_swap.1 (Relation.ReflTransGen.mono
      (fun x y e => ⟨e.2.1, e.1, by rw [Finset.inter_comm]; exact e.2.2⟩) _ _ hab)
  have hadj : ∀ d d' q r, q ≠ r → q ∈ h.cutTriangle d → r ∈ h.cutTriangle d →
      q ∈ h.cutTriangle d' → r ∈ h.cutTriangle d' → R (h.cutTriangle d) (h.cutTriangle d') := by
    intro d d' q r hqr h1 h2 h3 h4
    by_cases e : h.cutTriangle d = h.cutTriangle d'
    · rw [e]
    · refine Relation.ReflTransGen.single ⟨hmem d, hmem d', le_antisymm ?_ ?_⟩
      · by_contra hlt
        have hle : (h.cutTriangle d ∩ h.cutTriangle d').card ≤ (h.cutTriangle d).card :=
          Finset.card_le_card Finset.inter_subset_left
        have hd := h.card_cutTriangle hf d
        have hd' := h.card_cutTriangle hf d'
        have e1 := Finset.eq_of_subset_of_card_le
          (Finset.inter_subset_left (s₁ := h.cutTriangle d) (s₂ := h.cutTriangle d')) (by omega)
        exact e (Finset.eq_of_subset_of_card_le (e1 ▸ Finset.inter_subset_right) (by omega))
      · rw [← Finset.card_pair hqr]
        exact Finset.card_le_card (by
          simp [Finset.insert_subset_iff, h1, h2, h3, h4])
  -- a class of triangles at every dart
  let g : CutDart M A Rm → Prop :=
    Sum.elim (fun d => R t (h.cutTriangle d)) fun b => R t (h.cutTriangle ⟨j b, h.face_rim b⟩)
  have hstep : ∀ d d', R (h.cutTriangle d) (h.cutTriangle d') →
      (R t (h.cutTriangle d') = R t (h.cutTriangle d)) := fun d d' e =>
    propext ⟨fun e' => e'.trans (hsymm _ _ e), fun e' => e'.trans e⟩
  have hrot : ∀ d : {d : D // M.face d ∈ A}, g (h.cutMap.rot (.inl d)) = g (.inl d) := by
    intro d
    obtain ⟨hm, e⟩ := h.flip_rot_inl d
    rcases hr : h.cutMap.rot (.inl d) with y | b
    · refine hstep d y (hadj d y (h.cutMap.vert (.inl d))
        (h.cutMap.vert (h.cutMap.flip (.inl y))) ?_ ?_ ?_ ?_ ?_)
      · intro e'
        refine h.vert_flip_ne_vert hf (.inl y) (e'.symm.trans ?_)
        rw [← hr, vert_rot_eq]
      · simp [cutTriangle]
      · simp [cutTriangle, hr]
      · rw [← vert_rot_eq h.cutMap (.inl d), hr]
        simp [cutTriangle]
      · simp [cutTriangle]
    · rw [hr] at e
      have e' : (⟨j b, h.face_rim b⟩ : {d : D // M.face d ∈ A}) = ⟨_, hm⟩ := Sum.inl.inj e
      show R t (h.cutTriangle ⟨j b, h.face_rim b⟩) = R t (h.cutTriangle d)
      rw [e', h.cutTriangle_prev hf d hm]
  have hrot' : ∀ x, g (h.cutMap.rot x) = g x := by
    rintro (d | b)
    · exact hrot d
    · obtain ⟨n, hn, -, hin⟩ := h.rot_iterate_inr b
      have key : ∀ m ≤ n + 1, g (h.cutMap.rot^[m + 1] (.inr b)) = g (h.cutMap.rot (.inr b)) := by
        intro m
        induction m with
        | zero => exact fun _ => rfl
        | succ m ih =>
          intro hm
          obtain ⟨hm', e⟩ := hin m (by omega)
          rw [Function.iterate_succ_apply' _ (m + 1), ← ih (by omega), e, hrot]
      rw [← key (n + 1) le_rfl, hn]
  have hflip : ∀ x, g (h.cutMap.flip x) = g x := by
    rintro (d | b)
    · by_cases e : M.edge d.1 ∈ Γ
      · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨d.2, e⟩
        rw [show h.cutMap.flip (.inl d) = .inr b from h.cutFlip_inl_rim hb]
        show R t (h.cutTriangle ⟨j b, h.face_rim b⟩) = R t (h.cutTriangle d)
        rw [show (⟨j b, h.face_rim b⟩ : {d : D // M.face d ∈ A}) = d from Subtype.ext hb]
      · obtain ⟨d', hd'⟩ : ∃ d', h.cutMap.flip (.inl d) = .inl d' :=
          ⟨_, h.cutFlip_inl_inner e⟩
        rw [hd']
        refine hstep d d' (hadj d d' (h.cutMap.vert (.inl d))
          (h.cutMap.vert (h.cutMap.flip (.inl d))) (h.vert_flip_ne_vert hf _).symm
          (by simp [cutTriangle]) (by simp [cutTriangle]) ?_ ?_)
        · rw [← h.cutMap.flip_flip (.inl d), hd']
          simp [cutTriangle]
        · rw [hd']
          simp [cutTriangle]
    · rfl
  obtain ⟨d, rfl⟩ := h.mem_cutTriangles.1 ht
  obtain ⟨d', rfl⟩ := h.mem_cutTriangles.1 ht'
  have := eq_of_component_eq g hrot' hflip (h.component_cutMap_eq hs (.inl d) (.inl d'))
  exact (this ▸ Relation.ReflTransGen.refl : g (.inl d'))

/-- **A sphere cut along a full spine is a disc.** -/
theorem disc_cut (b₀ : Rm) : Disc (h.cutRimList b₀) h.cutTriangles := by
  refine disc_of_isStarred_euler (h.isStarred_cut hf hs b₀) (h.isEdgeConnected_cut hf hs) ?_
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have hmem : ∀ d, h.cutTriangle d ∈ h.cutTriangles := fun d => h.mem_cutTriangles.2 ⟨d, rfl⟩
  have hat : ∀ x : CutDart M A Rm, ∃ d, h.cutMap.vert (.inl d) = h.cutMap.vert x := by
    rintro (d | b)
    · exact ⟨d, rfl⟩
    · exact ⟨⟨j (ν⁻¹ b), h.face_rim _⟩, by
        rw [h.vert_inl_rim, show ν (ν⁻¹ b) = b from ν.apply_symm_apply b]⟩
  have hV : Nat.card (Quotient (Perm.SameCycle.setoid (h.cutFlip * (cutStep M A ν)⁻¹))) =
      (h.cutTriangles.biUnion id).card := by
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr (Equiv.subtypeUnivEquiv fun q => ?_).symm
    obtain ⟨x, rfl⟩ := h.cutMap.vert_surjective q
    obtain ⟨d, hd⟩ := hat x
    exact Finset.mem_biUnion.2 ⟨_, hmem d, by rw [← hd]; simp [cutTriangle]⟩
  have hF : Nat.card {f // f ∈ A} = h.cutTriangles.card := by
    rw [← Nat.card_eq_finsetCard]
    have hr : ∀ f : {f // f ∈ A}, ∃ d : {d : D // M.face d ∈ A}, M.face d.1 = f.1 := fun f => by
      obtain ⟨d, hd⟩ := M.face_surjective f.1
      exact ⟨⟨d, by rw [hd]; exact f.2⟩, hd⟩
    choose r hr using hr
    refine Nat.card_congr (Equiv.ofBijective (fun f => ⟨h.cutTriangle (r f), hmem _⟩) ⟨?_, ?_⟩)
    · intro f f' e
      have := h.eq_of_cutTriangle_eq hf (congrArg Subtype.val e)
      rw [hr, hr] at this
      exact Subtype.ext this
    · rintro ⟨t, ht⟩
      obtain ⟨d, rfl⟩ := h.mem_cutTriangles.1 ht
      refine ⟨⟨M.face d.1, d.2⟩, Subtype.ext ?_⟩
      have hm : M.face (M.flip (M.rot d.1)) ∈ A := by rw [face_flip_rot]; exact d.2
      rcases hf.eq_or_of_face_eq d.2 (hr ⟨M.face d.1, d.2⟩).symm with e | e | e
      · exact congrArg h.cutTriangle (Subtype.ext e)
      · have hp : M.flip (M.rot (r ⟨M.face d.1, d.2⟩).1) = d.1 := by
          rw [e, Perm.mul_apply, Perm.inv_def, Equiv.apply_symm_apply, M.flip_flip]
        show h.cutTriangle (r _) = _
        rw [← h.cutTriangle_prev hf (r _) (by rw [hp]; exact d.2)]
        exact congrArg h.cutTriangle (Subtype.ext hp)
      · exact (congrArg h.cutTriangle (Subtype.ext e)).trans (h.cutTriangle_prev hf d hm)
  have hE : Nat.card (Quotient (Perm.SameCycle.setoid h.cutFlip)) =
      (edges h.cutTriangles).card := by
    rw [← Nat.card_eq_finsetCard]
    have hside : ∀ x : CutDart M A Rm,
        ({h.cutMap.vert x, h.cutMap.vert (h.cutMap.flip x)} : Finset _) ∈
          edges h.cutTriangles := fun x => by
      refine (mem_edges_pair (h.vert_flip_ne_vert hf x).symm).2 ?_
      rcases x with d | b
      · exact ⟨_, hmem d, by simp [cutTriangle], by simp [cutTriangle]⟩
      · refine ⟨_, hmem ⟨j b, h.face_rim b⟩, ?_, ?_⟩
        · have e : h.cutMap.flip (.inl ⟨j b, h.face_rim b⟩) = .inr b := h.cutFlip_inl_rim rfl
          simp [cutTriangle, e]
        · have e : h.cutMap.flip (.inr b) = .inl ⟨j b, h.face_rim b⟩ := rfl
          simp [cutTriangle, e]
    have hinj : ∀ x y : CutDart M A Rm,
        ({h.cutMap.vert x, h.cutMap.vert (h.cutMap.flip x)} : Finset _) =
          {h.cutMap.vert y, h.cutMap.vert (h.cutMap.flip y)} →
        h.cutMap.edge x = h.cutMap.edge y := by
      intro x y e
      have e₁ : h.cutMap.vert x ∈
          ({h.cutMap.vert y, h.cutMap.vert (h.cutMap.flip y)} : Finset _) := e ▸ by simp
      have e₂ : h.cutMap.vert (h.cutMap.flip x) ∈
          ({h.cutMap.vert y, h.cutMap.vert (h.cutMap.flip y)} : Finset _) := e ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at e₁ e₂
      have hne := h.vert_flip_ne_vert hf x
      rcases e₁ with e₁ | e₁
      · rw [h.eq_of_vert_eq hf e₁
          (congrArg h.cutBelow (e₂.resolve_left fun e => hne (e.trans e₁.symm)))]
      · rw [h.eq_of_vert_eq hf (x := x) (y := h.cutMap.flip y) e₁ (by
          rw [h.cutMap.flip_flip]
          exact congrArg h.cutBelow (e₂.resolve_right fun e => hne (e.trans e₁.symm)))]
        exact edge_flip_eq h.cutMap y
    refine Nat.card_congr (Equiv.ofBijective
      (fun q => ⟨{h.cutMap.vert q.out, h.cutMap.vert (h.cutMap.flip q.out)}, hside _⟩) ⟨?_, ?_⟩)
    · intro q q' e
      rw [← Quotient.out_eq q, ← Quotient.out_eq q']
      exact hinj _ _ (congrArg Subtype.val e)
    · rintro ⟨e, he⟩
      obtain ⟨a, c, hac, rfl⟩ := exists_of_mem_edges he
      obtain ⟨t, ht, hat', hct⟩ := (mem_edges_pair hac).1 he
      obtain ⟨d₀, rfl⟩ := h.mem_cutTriangles.1 ht
      obtain ⟨d, rfl, hd⟩ := h.exists_corner hf hat'
      rw [← hd] at hct
      simp only [cutTriangle, Finset.mem_insert, Finset.mem_singleton] at hct
      obtain ⟨x, hxa, rfl⟩ : ∃ x, h.cutMap.vert x = h.cutMap.vert (.inl d) ∧
          h.cutMap.vert (h.cutMap.flip x) = c := by
        rcases hct with e | e | e
        exacts [absurd e.symm hac, ⟨_, rfl, e.symm⟩, ⟨_, vert_rot_eq _ _, e.symm⟩]
      refine ⟨h.cutMap.edge x, Subtype.ext ?_⟩
      rcases (h.cutMap.edge_eq_iff (h.cutMap.edge x).out x).1 (Quotient.out_eq _) with e | e
      · show ({h.cutMap.vert (h.cutMap.edge x).out,
            h.cutMap.vert (h.cutMap.flip (h.cutMap.edge x).out)} : Finset _) =
          {h.cutMap.vert (.inl d), h.cutMap.vert (h.cutMap.flip x)}
        generalize (h.cutMap.edge x).out = o at e ⊢
        subst e
        rw [hxa]
      · show ({h.cutMap.vert (h.cutMap.edge x).out,
            h.cutMap.vert (h.cutMap.flip (h.cutMap.edge x).out)} : Finset _) =
          {h.cutMap.vert (.inl d), h.cutMap.vert (h.cutMap.flip x)}
        generalize (h.cutMap.edge x).out = o at e ⊢
        subst e
        rw [h.cutMap.flip_flip, ← hxa]
        exact Finset.pair_comm (h.cutMap.vert o) (h.cutMap.vert (h.cutMap.flip o))
  obtain ⟨d₀, -⟩ := hs.nonempty
  have hχ := h.componentEulerChar_cutMap hs (.inr b₀)
  have huniv : {y | h.cutMap.component y = h.cutMap.component (.inr b₀)} = Set.univ :=
    Set.eq_univ_of_forall fun y => h.component_cutMap_eq hs y _
  rw [componentEulerChar, huniv, Set.image_univ, Set.image_univ, Set.image_univ,
    h.cutMap.vert_surjective.range_eq, h.cutMap.edge_surjective.range_eq,
    h.cutMap.face_surjective.range_eq, Set.ncard_univ, Set.ncard_univ, Set.ncard_univ,
    Nat.card_sum, h.natCard_rim_cycles_of_spine hs, hV, hE, hF] at hχ
  omega

/-- **The projection of the disc is immersed.** -/
theorem isImmersed_cut (b₀ : Rm) :
    IsImmersed h.cutBelow (h.cutRimList b₀) h.cutTriangles := by
  have hoff : ∀ {q}, q ∉ h.cutRimList b₀ → ¬OnSpine M Γ (h.cutBelow q) := fun hq e =>
    hq ((h.mem_cutRimList_iff hs).2 e)
  have hdart : ∀ t ∈ h.cutTriangles, ∀ y ∈ t, ∀ i ∈ t, i ≠ y →
      ∃ x, h.cutMap.vert x = y ∧ h.cutMap.vert (h.cutMap.flip x) = i := by
    intro t ht y hy i hi hiy
    obtain ⟨d₀, rfl⟩ := h.mem_cutTriangles.1 ht
    obtain ⟨d, rfl, hd⟩ := h.exists_corner hf hy
    rw [← hd] at hi
    simp only [cutTriangle, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with e | e | e
    exacts [absurd e hiy, ⟨_, rfl, e.symm⟩, ⟨_, vert_rot_eq _ _, e.symm⟩]
  refine ⟨?_, fun p hp => ?_, ?_, fun t ht => ?_, ?_⟩
  · intro t _ y _ s _ z _ hyw e
    have hz : ¬OnSpine M Γ (h.cutBelow z) := e ▸ hoff hyw
    obtain ⟨x, rfl⟩ := h.cutMap.vert_surjective y
    obtain ⟨x', rfl⟩ := h.cutMap.vert_surjective z
    rcases x with d | b
    · rcases x' with d' | b'
      · exact h.vert_inl_eq_of_not_onSpine d d' e (hoff hyw)
      · exact absurd (h.onSpine_cutProj_inr b') hz
    · exact absurd (h.onSpine_cutProj_inr b) (hoff hyw)
  · obtain ⟨b, rfl⟩ := (h.mem_sides_cutRimList hs).1 hp
    intro e
    refine hf.vert_flip_ne (cutProj M A j (.inr b)) ?_
    rw [← h.cutBelow_end, ← cutBelow_vert, show h.cutMap.flip (.inr b) = .inl ⟨j b, h.face_rim b⟩
      from rfl, h.vert_inl_rim]
    exact e
  · intro t ht i hi k hk hiw hkw hik
    obtain ⟨x, rfl, rfl⟩ := hdart t ht i hi k hk hik.symm
    have hΓ : M.edge (cutProj M A j x) ∈ Γ := hf.mem_of_onSpine _
      ((h.mem_cutRimList_iff hs).1 hiw) (by
        have := (h.mem_cutRimList_iff hs).1 hkw
        rwa [h.cutBelow_end] at this)
    rcases x with d | b
    · obtain ⟨b, hb⟩ := h.mem_range.2 ⟨d.2, hΓ⟩
      refine Or.inl ((h.mem_sides_cutRimList hs).2 ⟨b, ?_⟩)
      rw [show h.cutMap.flip (.inl d) = .inr b from h.cutFlip_inl_rim hb,
        ← h.vert_inl_rim b, show (⟨j b, h.face_rim b⟩ : {d : D // M.face d ∈ A}) = d from
          Subtype.ext hb]
    · refine Or.inr ((h.mem_sides_cutRimList hs).2 ⟨b, ?_⟩)
      rw [show h.cutMap.flip (.inr b) = .inl ⟨j b, h.face_rim b⟩ from rfl, h.vert_inl_rim]
  · obtain ⟨d, rfl⟩ := h.mem_cutTriangles.1 ht
    obtain ⟨v, hv, hvoff⟩ := hf.exists_off d.1 d.2
    have : v ∈ (h.cutTriangle d).image h.cutBelow := by
      rw [h.image_cutTriangle]
      simpa [corners] using hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 this
    exact ⟨y, hy, fun e => hvoff ((h.mem_cutRimList_iff hs).1 e)⟩
  · intro t ht s hs' y hyt hys hyw i hi i' hi' hiw hiw' e
    obtain ⟨x, rfl, rfl⟩ := hdart t ht _ hyt i hi fun e' => hyw (e' ▸ hiw)
    obtain ⟨x', hx', rfl⟩ := hdart s hs' _ hys i' hi' fun e' => hyw (e' ▸ hiw')
    rw [h.eq_of_vert_eq hf hx'.symm e]

omit hs hf in
/-- The disc projects onto the kept triangles. -/
theorem image_cutTriangles [DecidableEq V] {t : Finset V} :
    t ∈ h.cutTriangles.image (Finset.image h.cutBelow) ↔ ∃ d, M.face d ∈ A ∧
      t = {M.vert d, M.vert (M.flip d), M.vert (M.flip (M.rot d))} := by
  simp only [Finset.mem_image, h.mem_cutTriangles]
  constructor
  · rintro ⟨_, ⟨d, rfl⟩, rfl⟩
    exact ⟨d.1, d.2, h.image_cutTriangle d⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨_, ⟨⟨d, hd⟩, rfl⟩, h.image_cutTriangle ⟨d, hd⟩⟩

omit hs hf in
/-- The rim projects onto the walk along the spine. -/
theorem map_cutRimList (b₀ : Rm) : (h.cutRimList b₀).map h.cutBelow =
    (List.range (Function.minimalPeriod (⇑ν⁻¹) b₀)).map
      fun i => M.vert (M.flip (j ((⇑ν⁻¹)^[i] b₀))) := by
  rw [cutRimList, List.map_map]
  rfl

/-- The image of the rim is the set of vertices on the spine. -/
theorem rimImage_cut (b₀ : Rm) :
    rimImage h.cutBelow (h.cutRimList b₀) = {v | OnSpine M Γ v} := by
  ext v
  refine ⟨fun hv => ?_, fun hv => List.mem_map.2 ?_⟩
  · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hv
    exact (h.mem_cutRimList_iff hs).1 hq
  · obtain ⟨d, rfl, hd⟩ := hv
    by_cases hA : M.face d ∈ A
    · exact ⟨h.cutMap.vert (.inl ⟨d, hA⟩),
        (h.mem_cutRimList_iff hs).2 ⟨d, rfl, hd⟩, rfl⟩
    · have hA' : M.face (M.flip (M.rot d)) ∉ A := by rwa [face_flip_rot]
      have he : M.edge (M.rot d) ∈ Γ := by
        rw [← M.edge_flip_eq]
        exact h.edge_mem_of_face_notMem hA'
      exact ⟨h.cutMap.vert (.inl ⟨M.rot d, (hf.face_or _ he).resolve_right hA'⟩),
        (h.mem_cutRimList_iff hs).2 ⟨_, rfl, he⟩, vert_rot_eq M d⟩

end IsCutRim

end ShortProofs.TuraevViroExtended

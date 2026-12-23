import Canon.Lemmas.Links3.Proofs.NormalSurface.TriangulationGluing
import Canon.NormalSurfaces.Counting
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Admissible

/-!
# The matching equations of a listed complex

A certificate that a knot is trivial lists the tetrahedra of a complex and the values of a vector of
normal coordinates at their disc types, and `Canon.Complexity.NormalDisc.isMatching` tests the
matching equations on these lists. The official equations `NormalSurfaces.SatisfiesMatching` belong
to a gluing of numbered tetrahedra. The listed tetrahedra, glued along their common triangles, are
such a gluing, and the two notions agree.

## Main definitions and results

* `coordinateList`: the list of the values of a vector of coordinates, and
  `exists_eq_coordinateList`: all lists of values that are not negative are of this form.
* `exists_isGluingOf_label`: the gluing of the listed tetrahedra.
* `isMatching_iff_satisfiesMatching`: the matching equations agree.
-/

open Function NormalSurfaces NormalSurfaces.IsPairingOf

namespace Published3.Links.ListedMatching

open Canon Canon.Complexity.NormalDisc TriangulationGluing

section Lists

variable {V : Type} (l : List (Tet V))

/-- The corners of a listed tetrahedron, in the order of the list. -/
def corner (i : Fin l.length) : Fin 4 → V :=
  ![(l.get i).1, (l.get i).2.1, (l.get i).2.2.1, (l.get i).2.2.2]

/-- The corners on the marked side of each disc type, in increasing order. -/
def sideList : Fin 7 → List (Fin 4) :=
  ![[0], [1], [2], [3], [0, 1], [0, 2], [0, 3]]

/-- The list of the disc types of a listed complex with the values `x`. -/
def coordinateList (x : Fin l.length × Fin 7 → ℕ) : List (DiscType V × ℤ) :=
  (List.finRange l.length).flatMap fun i =>
    (List.finRange 7).map fun k => ((l.get i, (sideList k).map (corner l i)), (x (i, k) : ℤ))

/-- The seven parts of a listed tetrahedron. -/
theorem parts_get (i : Fin l.length) :
    parts (l.get i) = (List.finRange 7).map fun k => (sideList k).map (corner l i) :=
  rfl

/-- The faces of a listed tetrahedron. -/
theorem faces_get (i : Fin l.length) :
    faces (l.get i) =
      [3, 2, 1, 0].map fun a => ((List.finRange 4).filter (· ≠ a)).map (corner l i) :=
  rfl

variable [DecidableEq V]

/-- Whether a part leaves an arc round a corner does not depend on the names of the vertices. -/
theorem leavesArc_map {c : Fin 4 → V} (hc : Injective c) (U F : List (Fin 4)) (a : Fin 4) :
    leavesArc (U.map c) (F.map c) (c a) = leavesArc U F a := by
  have h : ∀ x, isIn (U.map c) (c x) = isIn U x := fun x => by
    rw [Bool.eq_iff_iff]
    simp [isIn, hc.eq_iff]
  rw [Bool.eq_iff_iff]
  simp [leavesArc, h, hc.eq_iff]

/-- Whether a part leaves an arc on a face does not depend on the order of its vertices. -/
theorem leavesArc_congr {U F F' : List V} (h : ∀ v, v ∈ F ↔ v ∈ F') (a : V) :
    leavesArc U F a = leavesArc U F' a := by
  rw [Bool.eq_iff_iff]
  simp only [leavesArc, Bool.or_eq_true, List.all_eq_true, h]

/-- The disc types that leave an arc round the corner `b` of the face opposite to `a`: the triangle
at `b` and the squares that separate `a` and `b` from the other corners. -/
theorem leavesArc_sideList : ∀ (k : Fin 7) (a b : Fin 4), b ≠ a →
    leavesArc (sideList k) ((List.finRange 4).filter (· ≠ a)) b =
      decide (k = b.castLE (by norm_num) ∨ (4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k))) := by
  decide

/-- The arcs that listed coordinates leave on a face round a corner are the official ones. -/
theorem arcsIn_coordinateList {l : List (Tet V)} (hl : l.Nodup) (x : Fin l.length × Fin 7 → ℕ)
    {i : Fin l.length} (hc : Injective (corner l i)) {a b : Fin 4} (hab : b ≠ a) {F : List V}
    (hF : ∀ v, v ∈ F ↔ ∃ c, c ≠ a ∧ corner l i c = v) :
    arcsIn (coordinateList l x) (l.get i) F (corner l i b) = arcsAt x i a b := by
  have hk : ∀ k, leavesArc ((sideList k).map (corner l i)) F (corner l i b) =
      decide (k = b.castLE (by norm_num) ∨ (4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k))) := by
    intro k
    rw [← leavesArc_sideList k a b hab, ← leavesArc_map hc]
    exact leavesArc_congr (fun v => by simp [hF]) _
  have hsum : arcsIn (coordinateList l x) (l.get i) F (corner l i b) =
      ∑ j, ∑ k, if decide (l.get j = l.get i) &&
        leavesArc ((sideList k).map (corner l j)) F (corner l i b) then (x (j, k) : ℤ) else 0 := by
    simp only [arcsIn, sumWhere, coordinateList, List.flatMap, List.map_flatten, List.sum_flatten,
      List.map_map, Fin.sum_univ_def, Bool.cond_eq_ite]
    rfl
  rw [hsum, Finset.sum_eq_single i]
  · simp only [decide_true, Bool.true_and, hk, decide_eq_true_eq, ← Finset.sum_filter]
    have hd : Disjoint ({b.castLE (by norm_num)} : Finset (Fin 7))
        (Finset.univ.filter fun k : Fin 7 => 4 ≤ k.val ∧ (a ∈ discSide k ↔ b ∈ discSide k)) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]
      exact fun h => absurd b.isLt (not_lt.2 h.2.1)
    rw [Finset.filter_or, Finset.filter_eq', if_pos (Finset.mem_univ _), Finset.sum_union hd,
      Finset.sum_singleton, arcsAt]
    push_cast
    rfl
  · intro j _ hj
    have hne : l.get j ≠ l.get i := fun h => hj (List.nodup_iff_injective_get.1 hl h)
    exact Finset.sum_eq_zero fun k _ => if_neg fun h =>
      hne (of_decide_eq_true (Bool.and_eq_true_iff.1 h).1)
  · simp

/-- The corners of the listed tetrahedra, numbered by their first places in the list. -/
def label (i : Fin l.length) (a : Fin 4) : Fin ((l.flatMap vertices).length + 1) :=
  ⟨(l.flatMap vertices).idxOf (corner l i a), Nat.lt_succ_of_le List.idxOf_le_length⟩

/-- Corners have the same number exactly when they are the same vertex. -/
theorem label_eq_iff {i j : Fin l.length} {a b : Fin 4} :
    label l i a = label l j b ↔ corner l i a = corner l j b := by
  have hmem : corner l i a ∈ l.flatMap vertices := by
    refine List.mem_flatMap.2 ⟨l.get i, l.get_mem i, ?_⟩
    fin_cases a <;> simp [corner, vertices]
  exact Fin.ext_iff.trans (List.idxOf_inj hmem)

omit [DecidableEq V] in
/-- A list of vertices has the vertices of the face opposite to `a` when it is that face. -/
theorem mem_face_iff {i : Fin l.length} {a : Fin 4} {v : V} :
    v ∈ ((List.finRange 4).filter (· ≠ a)).map (corner l i) ↔ ∃ c, c ≠ a ∧ corner l i c = v := by
  simp

end Lists

variable {V : Type} [LinearOrder V] {K : TetraComplex V} {l : List (Tet V)}

/-- The corners of a listed tetrahedron are different. -/
theorem corner_injective (h : Lists K l) (i : Fin l.length) : Injective (corner l i) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.increasing _ (l.get_mem i)
  have : StrictMono (corner l i) := Fin.strictMono_iff_lt_succ.2 fun a => by
    fin_cases a
    exacts [h₁, h₂, h₃]
  exact this.injective

/-- The vertices of a listed tetrahedron are its corners. -/
theorem mem_tetSet {i : Fin l.length} {v : V} : v ∈ tetSet (l.get i) ↔ ∃ a, corner l i a = v := by
  simp [tetSet, vertices, corner, Fin.exists_fin_succ, eq_comm]

/-- No face is in more than two of the tetrahedra. -/
theorem eq_of_subset (h : Lists K l) (hK : K.IsPseudoManifold) (i : Fin l.length) (a : Fin 4)
    (j k : Fin l.length) (hj : j ≠ i) (hk : k ≠ i)
    (hFj : triangleSet (label l) i a ⊆ tetraSet (label l) j)
    (hFk : triangleSet (label l) i a ⊆ tetraSet (label l) k) : j = k := by
  by_contra hjk
  let F := (Finset.univ.erase a).image (corner l i)
  have hsub : ∀ {j}, triangleSet (label l) i a ⊆ tetraSet (label l) j → F ⊆ tetSet (l.get j) := by
    intro j hj v hv
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨d, hd⟩ := (mem_tetraSet _).1 (hj ((mem_triangleSet _).2
      ⟨c, (Finset.mem_erase.1 hc).1, rfl⟩))
    exact mem_tetSet.2 ⟨d, (label_eq_iff l).1 hd⟩
  have hinj : Injective fun i => tetSet (l.get i) := fun i j e =>
    List.nodup_iff_injective_get.1 h.nodup (h.tetSet_injOn (l.get_mem i) (l.get_mem j) e)
  have hmem : ∀ i, tetSet (l.get i) ∈ K.tets := fun i => (h.mem_tets _).2 ⟨_, l.get_mem i, rfl⟩
  have hFi := hsub (triangleSet_subset i a)
  have hle := hK.card_tetsAt_le F ((TetraComplex.mem_triangles _).2 ⟨_, hmem i, hFi, by
    rw [Finset.card_image_of_injective _ (corner_injective h i)]
    simp⟩)
  have h3 := (Finset.card_le_card (show ({i, j, k} : Finset (Fin l.length)).image
    (fun i => tetSet (l.get i)) ⊆ K.tetsAt F from fun s hs => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hs
      refine Finset.mem_filter.2 ⟨hmem m, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      exacts [hFi, hsub hFj, hsub hFk])).trans hle
  rw [Finset.card_image_of_injective _ hinj, Finset.card_insert_of_notMem (by
    simp [hj.symm, hk.symm]), Finset.card_pair hjk] at h3
  omega

/-- The tetrahedra of a listed complex can be glued along their common triangles. -/
theorem exists_isGluingOf_label (h : Lists K l) (hK : K.IsPseudoManifold) :
    ∃ G : PartialGluing l.length, IsGluingOf (label l) G :=
  exists_isGluingOf (fun i _ _ e => corner_injective h i ((label_eq_iff l).1 e))
    (eq_of_subset h hK)

/-- **The matching equations agree.** Values at the disc types of a listed complex satisfy the
matching equations of the list exactly when they satisfy those of the gluing of its tetrahedra along
their common triangles. -/
theorem isMatching_iff_satisfiesMatching (h : Lists K l) (hK : K.IsPseudoManifold)
    {G : PartialGluing l.length} (hG : IsGluingOf (label l) G) (x : Fin l.length × Fin 7 → ℕ) :
    isMatching l (coordinateList l x) = true ↔ SatisfiesMatching G x := by
  have hc := corner_injective h
  -- the equation at a corner of two glued faces, in the two readings
  have key : ∀ i a j d σ b, G.pairing (i, a) = some ((j, d), σ) → b ≠ a → ∀ F : List V,
      (∀ v, v ∈ F ↔ ∃ c, c ≠ a ∧ corner l i c = v) →
      (arcsIn (coordinateList l x) (l.get i) F (corner l i b) =
        arcsIn (coordinateList l x) (l.get j) F (corner l i b) ↔
          arcsAt x i a b = arcsAt x j d (σ b)) := by
    intro i a j d σ b hpair hb F hF
    have hσ : ∀ c, c ≠ a → corner l j (σ c) = corner l i c := fun c hc =>
      (label_eq_iff l).1 ((hG.glued i a j d σ hpair).2 c hc)
    have hd : σ a = d := G.pairing_opposite _ _ _ hpair
    rw [arcsIn_coordinateList h.nodup x (hc i) hb hF, ← hσ b hb,
      arcsIn_coordinateList h.nodup x (hc j) (a := d) (fun e => hb (σ.injective (e.trans hd.symm)))
        fun v => (hF v).trans ⟨?_, ?_⟩]
    · exact Nat.cast_inj
    · rintro ⟨c, hc, rfl⟩
      exact ⟨σ c, fun e => hc (σ.injective (e.trans hd.symm)), hσ c hc⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨c, rfl⟩ := σ.surjective c
      have hca : c ≠ a := fun e => hc (e ▸ hd)
      exact ⟨c, hca, (hσ c hca).symm⟩
  simp only [isMatching, List.all_eq_true, decide_eq_true_eq]
  constructor
  · rintro hm i a ⟨j, d⟩ σ hpair b hb
    refine (key i a j d σ b hpair hb _ fun v => mem_face_iff l).1 (hm ((l.get i, l.get j), _, _)
      (mem_equations.2 ⟨l.get_mem i, l.get_mem j, ?_, fun v hv => ?_, (mem_face_iff l).2
        ⟨b, hb, rfl⟩⟩))
    · rw [faces_get]
      exact List.mem_map_of_mem (by fin_cases a <;> simp)
    · obtain ⟨c, hc, rfl⟩ := (mem_face_iff l).1 (List.mem_toFinset.1 hv)
      exact mem_tetSet.2 ⟨σ c, (label_eq_iff l).1 ((hG.glued i a j d σ hpair).2 c hc)⟩
  · rintro hm ⟨⟨q, r⟩, F, v⟩ hr
    obtain ⟨hq, hr, hF, hsub, hv⟩ := mem_equations.1 hr
    obtain ⟨i, rfl⟩ := List.get_of_mem hq
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    rcases eq_or_ne j i with rfl | hji
    · rfl
    rw [faces_get] at hF
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hF
    obtain ⟨b, hb, rfl⟩ := (mem_face_iff l).1 hv
    obtain ⟨d, σ, hpair⟩ := hG.exists_pairing_eq (eq_of_subset h hK) hji (a := a) fun w hw => by
      obtain ⟨c, hc, rfl⟩ := (mem_triangleSet _).1 hw
      obtain ⟨e, he⟩ := mem_tetSet.1 (hsub (List.mem_toFinset.2 ((mem_face_iff l).2 ⟨c, hc, rfl⟩)))
      exact (mem_tetraSet _).2 ⟨e, (label_eq_iff l).2 he⟩
    exact (key i a j d σ b hpair hb _ fun v => mem_face_iff l).2 (hm i a _ σ hpair b hb)

/-- Every list of values at the disc types that is not negative is the list of some coordinates. -/
theorem exists_eq_coordinateList (h : Lists K l) {E : List (DiscType V × ℤ)}
    (hE : E.map Prod.fst = discTypes l) (hpos : ∀ y ∈ E, 0 ≤ y.2) :
    ∃ x, E = coordinateList l x := by
  have hget : ∀ {β : Type} (f : Tet V → List β),
      l.flatMap f = (List.finRange l.length).flatMap fun i => f (l.get i) := fun f => by
    conv_lhs => rw [← List.map_get_finRange l]
    exact List.flatMap_map ..
  let y : DiscType V → ℤ := fun t => coordsOf E (typeSet t).1 (typeSet t).2
  have hE' : E = (discTypes l).map fun t => (t, y t) := h.eq_map_coordsOf hE
  have hy : ∀ t ∈ discTypes l, y t = (y t).toNat := fun t ht =>
    (Int.toNat_of_nonneg (hpos (t, y t) (hE' ▸ List.mem_map_of_mem ht))).symm
  refine ⟨fun p => (y (l.get p.1, (sideList p.2).map (corner l p.1))).toNat, hE'.trans ?_⟩
  refine (List.map_congr_left (g := fun t => (t, ((y t).toNat : ℤ)))
    fun t ht => congrArg (Prod.mk t) (hy t ht)).trans ?_
  rw [discTypes, hget, coordinateList, List.map_flatMap]
  rfl

end Published3.Links.ListedMatching

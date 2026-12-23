/-
Codes of finite graphs of finitely presented groups and their presentations.
-/
import Canon.Lemmas.LowDimensionalTopology.Presentation.Basic

/-!
# Codes of graphs of groups

A code lists the presentations of the groups at the vertices and, for every edge, its two ends and
pairs of words: generators of its group in the first vertex group with their images in the
second.  The first edges form the spanning tree, edge `k` ending at vertex `k + 1` and starting
below.  The presentation of a code has the generators of the vertices, shifted, and one letter for
each edge; the letters of the tree are trivial.

## Main definitions

* `LowDimensionalTopology.GraphCode`, `LowDimensionalTopology.GraphCode.isWellFormed`.
* `LowDimensionalTopology.GraphCode.presentation`, `LowDimensionalTopology.GraphCode.incl`.

## Main results

* `LowDimensionalTopology.GraphCode.exists_hom`, `LowDimensionalTopology.GraphCode.hom_ext`: the universal property.
* `LowDimensionalTopology.GraphCode.primrec_presentation`, `LowDimensionalTopology.GraphCode.primrec_isWellFormed`.
-/

open NormalSurfaces.Conjugacy (GenWord relatorSet)

namespace LowDimensionalTopology

/-- An edge of a code: its two ends and the pairs of glued words. -/
abbrev EdgeCode : Type := (ℕ × ℕ) × List (GenWord × GenWord)

/-- The presentations at the vertices and the edges. -/
abbrev GraphCode : Type := List Presentation × List EdgeCode

namespace GraphCode

variable (c : GraphCode)

/-- The number of vertices. -/
def numVertices : ℕ := c.1.length

/-- The number of edges. -/
def numEdges : ℕ := c.2.length

/-- The presentation at a vertex. -/
def vertex (v : ℕ) : Presentation := c.1.getD v (0, [])

/-- An edge. -/
def edge (k : ℕ) : EdgeCode := c.2.getD k ((0, 0), [])

/-- The number of the generators of the vertices below one. -/
def offset (v : ℕ) : ℕ := ((c.1.take v).map Prod.fst).sum

/-- The letter of an edge. -/
def edgeLetter (k : ℕ) : ℕ := c.offset c.numVertices + k

/-- A word at a vertex in the letters of the code. -/
def vertexWord (v : ℕ) (w : GenWord) : GenWord :=
  (trim (c.vertex v).1 w).map fun p => (p.1 + c.offset v, p.2)

/-- The relators of the vertices. -/
def vertexRelators : List GenWord :=
  (List.range c.numVertices).flatMap fun v => (c.vertex v).2.map (c.vertexWord v)

/-- The relators of an edge. -/
def edgeRelators (k : ℕ) : List GenWord :=
  (c.edge k).2.map (fun q => c.vertexWord (c.edge k).1.1 q.1 ++ [(c.edgeLetter k, true)] ++
      FreeGroup.invRev ([(c.edgeLetter k, true)] ++ c.vertexWord (c.edge k).1.2 q.2)) ++
    bif decide (k + 1 < c.numVertices) then [[(c.edgeLetter k, true)]] else []

/-- **The presentation of a code.** -/
def presentation : Presentation :=
  (c.offset c.numVertices + c.numEdges,
    c.vertexRelators ++ (List.range c.numEdges).flatMap c.edgeRelators)

/-- The ends of all edges are vertices, and the first edges form a tree rooted at `0`. -/
def isWellFormed : Bool :=
  decide (0 < c.numVertices) && decide (c.numVertices ≤ c.numEdges + 1) &&
    (List.range c.numEdges).all fun k =>
      decide ((c.edge k).1.1 < c.numVertices) && decide ((c.edge k).1.2 < c.numVertices) &&
        (!decide (k + 1 < c.numVertices) ||
          decide ((c.edge k).1.1 ≤ k) && decide ((c.edge k).1.2 = k + 1))

variable {c}

/-- The conditions of a well formed code. -/
theorem isWellFormed_iff : c.isWellFormed = true ↔
    0 < c.numVertices ∧ c.numVertices ≤ c.numEdges + 1 ∧
      ∀ k < c.numEdges, (c.edge k).1.1 < c.numVertices ∧ (c.edge k).1.2 < c.numVertices ∧
        (k + 1 < c.numVertices → (c.edge k).1.1 ≤ k ∧ (c.edge k).1.2 = k + 1) := by
  simp only [isWellFormed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun k _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  tauto

/-- The offsets grow by the numbers of generators. -/
theorem offset_succ {v : ℕ} (hv : v < c.numVertices) :
    c.offset (v + 1) = c.offset v + (c.vertex v).1 := by
  simp [offset, vertex, List.take_add_one, List.getElem?_eq_getElem hv]

/-- The offsets are monotone. -/
theorem offset_mono : Monotone c.offset := monotone_nat_of_le_succ fun v => by
  rcases lt_or_ge v c.numVertices with hv | hv
  · rw [offset_succ hv]
    exact Nat.le_add_right _ _
  · simp only [numVertices] at hv
    simp [offset, List.take_of_length_le hv, List.take_of_length_le (hv.trans (Nat.le_succ v))]

/-- A letter of a vertex is below the letters of the edges. -/
theorem offset_add_lt {v i : ℕ} (hv : v < c.numVertices) (hi : i < (c.vertex v).1) :
    c.offset v + i < c.offset c.numVertices :=
  lt_of_lt_of_le (by rw [offset_succ hv]; omega) (offset_mono (Nat.succ_le_of_lt hv))

/-- The vertex of a letter is unique. -/
theorem eq_of_offset_add_eq {v w i j : ℕ} (hv : v < c.numVertices) (hw : w < c.numVertices)
    (hi : i < (c.vertex v).1) (hj : j < (c.vertex w).1) (h : c.offset v + i = c.offset w + j) :
    v = w ∧ i = j := by
  have hvw : ∀ {a b x y}, a < b → a < c.numVertices → x < (c.vertex a).1 →
      c.offset a + x ≠ c.offset b + y := fun {a b x y} hab ha hx hxy => by
    have := offset_mono (c := c) (Nat.succ_le_of_lt hab)
    rw [offset_succ ha] at this
    omega
  rcases lt_trichotomy v w with hlt | rfl | hgt
  · exact absurd h (hvw hlt hv hi)
  · exact ⟨rfl, by omega⟩
  · exact absurd h.symm (hvw hgt hw hj)

/-- A letter below those of the edges is one of a vertex. -/
theorem exists_offset_add_eq {k : ℕ} (hk : k < c.offset c.numVertices) :
    ∃ v i, v < c.numVertices ∧ i < (c.vertex v).1 ∧ k = c.offset v + i := by
  have key : ∀ V ≤ c.numVertices, k < c.offset V →
      ∃ v i, v < c.numVertices ∧ i < (c.vertex v).1 ∧ k = c.offset v + i := by
    intro V
    induction V with
    | zero => simp [offset]
    | succ V ih =>
      intro hV h
      rw [offset_succ (Nat.lt_of_succ_le hV)] at h
      rcases lt_or_ge k (c.offset V) with h' | h'
      · exact ih (Nat.le_of_succ_le hV) h'
      · exact ⟨V, k - c.offset V, Nat.lt_of_succ_le hV, by omega, by omega⟩
  exact key _ le_rfl hk

/-- The relators of a vertex hold in the code. -/
theorem listedVal_vertexWord_relator {v : ℕ} (hv : v < c.numVertices) {r : GenWord}
    (hr : r ∈ (c.vertex v).2) : listedVal c.presentation (c.vertexWord v r) = 1 :=
  listedVal_relator (List.mem_append_left _ (List.mem_flatMap.2
    ⟨v, List.mem_range.2 hv, List.mem_map_of_mem hr⟩))

/-- A shifted word is the product of the shifted letters. -/
theorem map_mk_vertexWord {G : Type*} [Group G] (g : ℕ → G) (v : ℕ) (w : GenWord) :
    FreeGroup.lift g (FreeGroup.mk (c.vertexWord v w)) =
      FreeGroup.lift (fun i => if i < (c.vertex v).1 then g (c.offset v + i) else 1)
        (FreeGroup.mk w) := by
  induction w with
  | nil => simp [vertexWord, trim]
  | cons p t ih =>
    obtain ⟨i, b⟩ := p
    have hw : c.vertexWord v ((i, b) :: t) =
        (if i < (c.vertex v).1 then [(c.offset v + i, b)] else []) ++ c.vertexWord v t := by
      by_cases hi : i < (c.vertex v).1 <;> simp [vertexWord, trim, hi, add_comm i]
    rw [hw, ← FreeGroup.mul_mk, map_mul, ih,
      show FreeGroup.mk ((i, b) :: t) = FreeGroup.mk [(i, b)] * FreeGroup.mk t from
        (FreeGroup.mul_mk (L₁ := [(i, b)]) (L₂ := t)).symm, map_mul]
    congr 1
    by_cases hi : i < (c.vertex v).1 <;> cases b <;> simp [FreeGroup.lift_mk, hi]

variable (c) in
/-- **The inclusion of the group of a vertex.** -/
def incl (v : Fin c.numVertices) : listedGroup (c.vertex v) →* listedGroup c.presentation :=
  PresentedGroup.toGroup (f := fun i =>
      if i < (c.vertex v).1 then PresentedGroup.of (c.offset v + i) else 1) <| by
    rintro _ (hm | ⟨i, hi, rfl⟩)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      rw [← map_mk_vertexWord, ← listedVal_vertexWord_relator v.2 hr, listedVal]
      exact DFunLike.congr_fun (show FreeGroup.lift PresentedGroup.of =
        PresentedGroup.mk (relations c.presentation) from
          FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of) _
    · simp [Nat.not_lt.2 hi]

/-- The inclusion shifts words. -/
theorem incl_listedVal (v : Fin c.numVertices) (w : GenWord) :
    c.incl v (listedVal (c.vertex v) w) = listedVal c.presentation (c.vertexWord v w) := by
  refine Eq.trans ?_ ((map_mk_vertexWord PresentedGroup.of v w).symm.trans
    (DFunLike.congr_fun (show FreeGroup.lift PresentedGroup.of =
      PresentedGroup.mk (relations c.presentation) from
        FreeGroup.ext_hom _ _ fun _ => FreeGroup.lift_apply_of) _))
  exact DFunLike.congr_fun (show (c.incl v).comp (PresentedGroup.mk _) = FreeGroup.lift _ from
    FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      exact PresentedGroup.toGroup.of _) (FreeGroup.mk w)

variable (c) in
/-- The value of the letter of an edge. -/
def edgeVal (k : ℕ) : listedGroup c.presentation :=
  listedVal c.presentation [(c.edgeLetter k, true)]

/-- An edge of the tree is trivial. -/
theorem edgeVal_eq_one {k : ℕ} (hk : k < c.numEdges) (ht : k + 1 < c.numVertices) :
    c.edgeVal k = 1 :=
  listedVal_relator (List.mem_append_right _ (List.mem_flatMap.2
    ⟨k, List.mem_range.2 hk, List.mem_append_right _ (by simp [ht])⟩))

/-- **The relation of an edge.** -/
theorem incl_mul_edgeVal {k : ℕ} (hk : k < c.numEdges) {u v : Fin c.numVertices}
    (hu : (c.edge k).1.1 = u) (hv : (c.edge k).1.2 = v) {q : GenWord × GenWord}
    (hq : q ∈ (c.edge k).2) :
    c.incl u (listedVal (c.vertex u) q.1) * c.edgeVal k =
      c.edgeVal k * c.incl v (listedVal (c.vertex v) q.2) := by
  have h := listedVal_relator (P := c.presentation) (List.mem_append_right _ (List.mem_flatMap.2
    ⟨k, List.mem_range.2 hk, List.mem_append_left _ (List.mem_map_of_mem hq)⟩))
  rw [hu, hv, listedVal_append, listedVal_append, listedVal_invRev, mul_inv_eq_one,
    listedVal_append] at h
  rwa [incl_listedVal, incl_listedVal]

/-- **The universal property**: homomorphisms of the vertices and elements for the edges that
satisfy the relations give a homomorphism. -/
theorem exists_hom {G : Type*} [Group G]
    (h : ∀ v : Fin c.numVertices, listedGroup (c.vertex v) →* G)
    (t : ℕ → G) (htree : ∀ k < c.numEdges, k + 1 < c.numVertices → t k = 1)
    (hwf : c.isWellFormed = true)
    (hedge : ∀ k < c.numEdges, ∀ u v : Fin c.numVertices, (c.edge k).1.1 = u → (c.edge k).1.2 = v →
      ∀ q ∈ (c.edge k).2, h u (listedVal (c.vertex u) q.1) * t k =
        t k * h v (listedVal (c.vertex v) q.2)) :
    ∃ F : listedGroup c.presentation →* G, (∀ v, F.comp (c.incl v) = h v) ∧
      ∀ k < c.numEdges, F (c.edgeVal k) = t k := by
  classical
  let N := c.offset c.numVertices
  let g : ℕ → G := fun k =>
    if hv : ∃ v : Fin c.numVertices, c.offset v ≤ k ∧ k < c.offset v + (c.vertex v).1 then
      h hv.choose (listedVal (c.vertex hv.choose) [(k - c.offset hv.choose, true)])
    else if N ≤ k ∧ k < N + c.numEdges then t (k - N) else 1
  have hgv : ∀ (v : Fin c.numVertices) (i : ℕ), i < (c.vertex v).1 →
      g (c.offset v + i) = h v (listedVal (c.vertex v) [(i, true)]) := fun v i hi => by
    have hex : ∃ w : Fin c.numVertices, c.offset w ≤ c.offset v + i ∧
        c.offset v + i < c.offset w + (c.vertex w).1 := ⟨v, by omega, by omega⟩
    obtain ⟨h1, h2⟩ := hex.choose_spec
    have hw : hex.choose = v := Fin.ext (eq_of_offset_add_eq (c := c) hex.choose.2 v.2
      (i := c.offset v + i - c.offset hex.choose) (by omega) hi (by omega)).1
    simp only [g, dif_pos hex]
    rw [hw, Nat.add_sub_cancel_left]
  have hge : ∀ k < c.numEdges, g (c.edgeLetter k) = t k := fun k hk => by
    have hno : ¬ ∃ v : Fin c.numVertices, c.offset v ≤ c.edgeLetter k ∧
        c.edgeLetter k < c.offset v + (c.vertex v).1 := fun ⟨v, h1, h2⟩ => by
      have := offset_add_lt v.2 (i := c.edgeLetter k - c.offset v) (by omega)
      simp only [edgeLetter] at *
      omega
    simp only [g, dif_neg hno]
    rw [if_pos ⟨Nat.le_add_right _ _, by simp only [N, edgeLetter]; omega⟩]
    congr 1
    simp [N, edgeLetter]
  have hword : ∀ (v : Fin c.numVertices) (w : GenWord),
      FreeGroup.lift g (FreeGroup.mk (c.vertexWord v w)) = h v (listedVal (c.vertex v) w) := by
    intro v w
    rw [map_mk_vertexWord]
    refine DFunLike.congr_fun (show _ = (h v).comp (PresentedGroup.mk _) from
      FreeGroup.ext_hom _ _ fun i => ?_) (FreeGroup.mk w)
    rw [FreeGroup.lift_apply_of, MonoidHom.comp_apply]
    split_ifs with hi
    · exact hgv v i hi
    · exact ((congrArg (h v) (listedVal_of_le (not_lt.1 hi))).trans (map_one _)).symm
  obtain ⟨-, -, hends⟩ := isWellFormed_iff.1 hwf
  have hrel : ∀ r ∈ relations c.presentation, FreeGroup.lift g r = 1 := by
    rintro _ (hm | ⟨k, hk, rfl⟩)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hm
      rcases List.mem_append.1 hr with hr | hr
      · obtain ⟨v, hv, hr⟩ := List.mem_flatMap.1 hr
        obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
        rw [hword ⟨v, List.mem_range.1 hv⟩, listedVal_relator hr', map_one]
      · obtain ⟨k, hk, hr⟩ := List.mem_flatMap.1 hr
        rw [List.mem_range] at hk
        rcases List.mem_append.1 hr with hr | hr
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hr
          obtain ⟨hu, hv, -⟩ := hends k hk
          have he := hedge k hk ⟨_, hu⟩ ⟨_, hv⟩ rfl rfl q hq
          simp only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_inv, hword ⟨_, hu⟩,
            hword ⟨_, hv⟩]
          rw [show FreeGroup.mk [(c.edgeLetter k, true)] = FreeGroup.of (c.edgeLetter k) from rfl,
            FreeGroup.lift_apply_of, hge k hk, he, mul_inv_cancel]
        · by_cases ht : k + 1 < c.numVertices
          · simp only [ht, decide_true, cond_true, List.mem_singleton] at hr
            rw [hr, show FreeGroup.mk [(c.edgeLetter k, true)] = FreeGroup.of (c.edgeLetter k)
              from rfl, FreeGroup.lift_apply_of, hge k hk, htree k hk ht]
          · simp [ht] at hr
    · simp only [presentation] at hk
      rw [FreeGroup.lift_apply_of]
      simp only [g]
      rw [dif_neg fun ⟨v, h1, h2⟩ => by
          have := offset_add_lt v.2 (i := k - c.offset v) (by omega)
          omega,
        if_neg (by simp only [N]; omega)]
  refine ⟨PresentedGroup.toGroup hrel, fun v => PresentedGroup.ext fun i => ?_, fun k hk => ?_⟩
  · change PresentedGroup.toGroup hrel (c.incl v (listedVal _ [(i, true)])) =
      h v (listedVal _ [(i, true)])
    rw [incl_listedVal]
    exact hword v [(i, true)]
  · exact (PresentedGroup.toGroup.of _).trans (hge k hk)

/-- A homomorphism is known on the vertices and the edges. -/
theorem hom_ext {G : Type*} [Group G] {F F' : listedGroup c.presentation →* G}
    (hincl : ∀ v, F.comp (c.incl v) = F'.comp (c.incl v))
    (hedge : ∀ k < c.numEdges, F (c.edgeVal k) = F' (c.edgeVal k)) : F = F' := by
  refine PresentedGroup.ext fun k => ?_
  change F (listedVal _ [(k, true)]) = F' (listedVal _ [(k, true)])
  rcases lt_or_ge k (c.offset c.numVertices) with hk | hk
  · obtain ⟨v, i, hv, hi, rfl⟩ := exists_offset_add_eq hk
    have hw : c.vertexWord v [(i, true)] = [(c.offset v + i, true)] := by
      simp [vertexWord, trim, hi, add_comm i]
    rw [← hw, ← incl_listedVal ⟨v, hv⟩]
    exact DFunLike.congr_fun (hincl ⟨v, hv⟩) _
  · rcases lt_or_ge (k - c.offset c.numVertices) c.numEdges with he | he
    · have hkk : c.edgeLetter (k - c.offset c.numVertices) = k := by
        simp only [edgeLetter]
        omega
      simpa only [edgeVal, hkk] using hedge _ he
    · rw [listedVal_of_le (show c.presentation.1 ≤ k by simp only [presentation]; omega),
        map_one, map_one]

section Computability

open Primrec

/-- The vertices of a code are found primitive recursively. -/
theorem primrec_vertex : Primrec₂ vertex :=
  ((list_getD (0, [])).comp (fst.comp fst) snd).to₂

/-- The edges of a code are found primitive recursively. -/
theorem primrec_edge : Primrec₂ edge :=
  ((list_getD ((0, 0), [])).comp (snd.comp fst) snd).to₂

/-- The numbers of vertices and edges. -/
theorem primrec_numVertices : Primrec numVertices := list_length.comp fst

/-- The number of edges. -/
theorem primrec_numEdges : Primrec numEdges := list_length.comp snd

/-- The offsets are primitive recursive. -/
theorem primrec_offset : Primrec₂ offset := by
  have h : Primrec fun p : GraphCode × ℕ =>
      (List.range p.2).foldl (fun s v => s + (p.1.vertex v).1) 0 :=
    list_foldl (list_range.comp snd) (const 0)
      ((nat_add.comp (fst.comp snd)
        (fst.comp (primrec_vertex.comp (fst.comp fst) (snd.comp snd)))).to₂)
  refine (h.of_eq (g := fun p => offset p.1 p.2) fun p => ?_).to₂
  induction p.2 with
  | zero => simp [offset]
  | succ v ih =>
    rw [List.range_succ, List.foldl_append, ih, List.foldl_cons, List.foldl_nil]
    rcases lt_or_ge v p.1.numVertices with hv | hv
    · exact (offset_succ hv).symm
    · simp only [numVertices] at hv
      simp [vertex, List.getElem?_eq_none hv, offset, List.take_of_length_le hv,
        List.take_of_length_le (hv.trans (Nat.le_succ v))]

/-- Shifting words is primitive recursive. -/
theorem primrec_vertexWord :
    Primrec fun p : GraphCode × ℕ × GenWord => p.1.vertexWord p.2.1 p.2.2 :=
  list_map (primrec_trim.comp (fst.comp (primrec_vertex.comp fst (fst.comp snd))) (snd.comp snd))
    (((nat_add.comp (fst.comp snd)
      (primrec_offset.comp (fst.comp fst) (fst.comp (snd.comp fst)))).pair (snd.comp snd)).to₂)

/-- **The presentation of a code is primitive recursive.** -/
theorem primrec_presentation : Primrec presentation := by
  have hletter : Primrec₂ edgeLetter :=
    (nat_add.comp (primrec_offset.comp fst (primrec_numVertices.comp fst)) snd).to₂
  have hv : Primrec vertexRelators := by
    refine list_flatMap (list_range.comp primrec_numVertices) ?_
    exact (list_map (snd.comp (primrec_vertex.comp fst snd)) (primrec_vertexWord.comp
      ((fst.comp fst).pair ((snd.comp fst).pair snd))).to₂).to₂
  have hq : Primrec fun p : (GraphCode × ℕ) × (GenWord × GenWord) =>
      p.1.1.vertexWord (p.1.1.edge p.1.2).1.1 p.2.1 ++ [(p.1.1.edgeLetter p.1.2, true)] ++
        FreeGroup.invRev ([(p.1.1.edgeLetter p.1.2, true)] ++
          p.1.1.vertexWord (p.1.1.edge p.1.2).1.2 p.2.2) := by
    have hl : Primrec fun p : (GraphCode × ℕ) × (GenWord × GenWord) =>
        [(p.1.1.edgeLetter p.1.2, true)] :=
      list_cons.comp ((hletter.comp (fst.comp fst) (snd.comp fst)).pair (const true)) (const [])
    have he : Primrec fun p : (GraphCode × ℕ) × (GenWord × GenWord) => (p.1.1.edge p.1.2).1 :=
      fst.comp (primrec_edge.comp (fst.comp fst) (snd.comp fst))
    exact list_append.comp (list_append.comp (primrec_vertexWord.comp ((fst.comp fst).pair
        ((fst.comp he).pair (fst.comp snd)))) hl)
      (NormalSurfaces.Conjugacy.primrec_invRev.comp (list_append.comp hl
        (primrec_vertexWord.comp ((fst.comp fst).pair ((snd.comp he).pair (snd.comp snd))))))
  have he : Primrec₂ edgeRelators :=
    (list_append.comp (list_map (snd.comp (primrec_edge.comp fst snd)) hq.to₂)
      (Primrec.cond (Primrec.nat_lt.comp (succ.comp snd) (primrec_numVertices.comp fst)).decide
        (list_cons.comp (list_cons.comp ((hletter.comp fst snd).pair (const true)) (const []))
          (const [])) (const []))).to₂
  exact (nat_add.comp (primrec_offset.comp Primrec.id primrec_numVertices) primrec_numEdges).pair
    (list_append.comp hv (list_flatMap (list_range.comp primrec_numEdges) he))

/-- **The test of codes is primitive recursive.** -/
theorem primrec_isWellFormed : Primrec isWellFormed := by
  refine Primrec.and.comp (Primrec.and.comp
    (Primrec.nat_lt.comp (const 0) primrec_numVertices).decide
    (Primrec.nat_le.comp primrec_numVertices (succ.comp primrec_numEdges)).decide)
    (NormalSurfaces.Conjugacy.primrec_all_range primrec_numEdges ?_)
  have he : Primrec fun p : GraphCode × ℕ => (p.1.edge p.2).1 :=
    fst.comp (primrec_edge.comp fst snd)
  have hV : Primrec fun p : GraphCode × ℕ => p.1.numVertices := primrec_numVertices.comp fst
  exact (Primrec.and.comp
    (Primrec.and.comp (Primrec.nat_lt.comp (fst.comp he) hV).decide
      (Primrec.nat_lt.comp (snd.comp he) hV).decide)
    (Primrec.or.comp (Primrec.not.comp (Primrec.nat_lt.comp (succ.comp snd) hV).decide)
      (Primrec.and.comp (Primrec.nat_le.comp (fst.comp he) snd).decide
        (Primrec.eq.comp (snd.comp he) (succ.comp snd)).decide))).to₂

end Computability

end GraphCode

end LowDimensionalTopology

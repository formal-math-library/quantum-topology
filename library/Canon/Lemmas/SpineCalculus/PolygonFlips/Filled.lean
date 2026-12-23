/-
Complexes of cells filled with tetrahedra and layered bridges.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Segments
import Mathlib.Data.List.Nodup

/-!
# Cells filled with tetrahedra and bridges

Each cell is triangulated by solid tetrahedra and each common face of two cells carries one list of
flat tetrahedra, laid from the first cell to the second.  Such a complex is determined by the sets
of vertices of the solid tetrahedra and of the members of the lists: the correspondence of
tetrahedra with the same vertices respects all the gluings.

## Main definitions

* `SpineCalculus.PolygonFlips.CellShape`, `IsShape`: cells and their common faces.
* `SpineCalculus.PolygonFlips.IsFilledBy`: a filling of the cells.

## Main results

* `SpineCalculus.PolygonFlips.IsFilledBy.related_of_isMatched`: so along a face, when the lists
  are matched.
* `SpineCalculus.PolygonFlips.IsFilledBy.related_nb`: related tetrahedra have related neighbours
  when this holds along every face.
* `SpineCalculus.PolygonFlips.IsFilledBy.exists_equiv`: fillings with the same vertex sets are
  isomorphic.
-/

open Finset Function

namespace SpineCalculus.PolygonFlips

/-- Cells, given by their vertices, and an indexed family of pairs of cells with common faces. -/
structure CellShape (ι κ : Type*) where
  /-- The cells. -/
  cells : Set (Finset ι)
  /-- The cell on the lower side of a face. -/
  fst : κ → Finset ι
  /-- The cell on the upper side of a face. -/
  snd : κ → Finset ι

variable {Λ Λ' ι κ : Type*} [DecidableEq ι]

/-- The vertices of a face. -/
def CellShape.face (K : CellShape ι κ) (i : κ) : Finset ι :=
  K.fst i ∩ K.snd i

/-- The pairs of cells are all the pairs with a common triangle, once each. -/
structure IsShape (K : CellShape ι κ) : Prop where
  fst_mem : ∀ i, K.fst i ∈ K.cells
  snd_mem : ∀ i, K.snd i ∈ K.cells
  fst_ne_snd : ∀ i, K.fst i ≠ K.snd i
  eq_fst_or_snd : ∀ i, ∀ P ∈ K.cells, ∀ t, #(t) = 3 → t ⊆ K.face i → t ⊆ P →
    P = K.fst i ∨ P = K.snd i
  index_unique : ∀ i j t, #(t) = 3 → t ⊆ K.face i → t ⊆ K.face j → i = j
  exists_index : ∀ P ∈ K.cells, ∀ Q ∈ K.cells, ∀ t, P ≠ Q → #(t) = 3 → t ⊆ P → t ⊆ Q →
    ∃ i, t ⊆ K.face i

/-- The sides of the tetrahedra in `B` with all three vertices in `F`. -/
def sidesOn (vert : Λ → Fin 4 → ι) (B : Set Λ) (F : Finset ι) : Set (Λ × Fin 4) :=
  {s | s.1 ∈ B ∧ sideVerts vert s ⊆ F}

/-- The cells are filled by solid tetrahedra and by the lists laid on the faces. -/
structure IsFilledBy (K : CellShape ι κ) (vert : Λ → Fin 4 → ι) (nb : Λ × Fin 4 → Λ × Fin 4)
    (solid : Finset ι → Set Λ) (list : κ → List Λ) : Prop where
  pairing : IsPairing vert nb
  solid_subset : ∀ P, ∀ L ∈ solid P, P ∈ K.cells ∧ tetVerts vert L ⊆ P
  solid_unique : ∀ P Q L, L ∈ solid P → L ∈ solid Q → P = Q
  solid_injOn : ∀ P, Set.InjOn (tetVerts vert) (solid P)
  two_sided : ∀ P, ∀ s s' s'' : Λ × Fin 4, s.1 ∈ solid P → s'.1 ∈ solid P → s''.1 ∈ solid P →
    s ≠ s' → sideVerts vert s = sideVerts vert s' → sideVerts vert s = sideVerts vert s'' →
      s'' = s ∨ s'' = s'
  fronts : ∀ i, ∃ (e : ℕ → ι) (n : ℕ) (t u : PolygonTree), Set.InjOn e (Set.Iic n) ∧
    t.leaves = n ∧ u.leaves = n ∧
      IsFront vert nb (K.face i) (solid (K.fst i)) (sidesOn vert (solid (K.fst i)) (K.face i))
        (t.tris e 0) ∧
      IsFront vert nb (K.face i) (solid (K.snd i)) (sidesOn vert (solid (K.snd i)) (K.face i))
        (u.tris e 0)
  laid : ∀ i, ∃ Y, IsLaid vert nb (K.face i) (sidesOn vert (solid (K.fst i)) (K.face i))
    (list i) Y ∧ ∀ y ∈ Y, (nb y).1 ∈ solid (K.snd i)
  list_not_solid : ∀ i, ∀ L ∈ list i, ∀ P, L ∉ solid P
  cover : ∀ L, (∃ P, L ∈ solid P) ∨ ∃ i, L ∈ list i

/-- The trees of a polygon have one triangle fewer than sides other than the bottom one. -/
theorem card_tris {e : ℕ → ι} {n : ℕ} (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {a : ℕ}
    (ht : a + t.leaves ≤ n) : #(t.tris e a) + 1 = t.leaves := by
  induction t generalizing a with
  | side => simp [PolygonTree.tris, PolygonTree.leaves]
  | join l r ihl ihr =>
    simp only [PolygonTree.leaves, ← add_assoc] at ht ⊢
    have dl := disjoint_tris_left he ht
    have dr := disjoint_tris_right he ht
    rw [tris_join_union, card_union_of_disjoint dl, card_union_of_disjoint ?_, card_singleton]
    · have := ihl (a := a) (by omega)
      have := ihr ht
      omega
    · rw [disjoint_union_right] at dr
      exact dr.2.symm

/-- The members of a layering lie on the polygon. -/
theorem IsLaid.tetVerts_subset {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4} {F : Finset ι}
    {X Y : Set (Λ × Fin 4)} {l : List Λ} (hl : IsLaid vert nb F X l Y) :
    ∀ L ∈ l, tetVerts vert L ⊆ F := by
  induction hl with
  | nil => simp
  | cons _ _ _ hLF _ ih =>
    intro M hM
    obtain rfl | hM := List.mem_cons.1 hM
    exacts [hLF, ih M hM]

/-- Between two fronts of one polygon every side of the upper one is glued to a side exposed last,
when the sides exposed last are glued to the upper one. -/
theorem IsLaid.exists_finish {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4} {F : Finset ι}
    {B B' : Set Λ} {Y : Set (Λ × Fin 4)} {l : List Λ} (hP : IsPairing vert nb)
    (hl : IsLaid vert nb F (sidesOn vert B F) l Y) {e : ℕ → ι} {n : ℕ}
    (he : Set.InjOn e (Set.Iic n)) {t u : PolygonTree} (ht : t.leaves = n) (hu : u.leaves = n)
    (hX : IsFront vert nb F B (sidesOn vert B F) (t.tris e 0))
    (hU : IsFront vert nb F B' (sidesOn vert B' F) (u.tris e 0))
    (hcap : ∀ y ∈ Y, (nb y).1 ∈ B') : ∀ s ∈ sidesOn vert B' F, nb s ∈ Y := by
  intro s hs
  obtain ⟨-, -, -, w, hw, -, hY⟩ := hl.exists_front hP he (by omega : 0 + t.leaves ≤ n) hX
  have hYF : ∀ y ∈ Y, sideVerts vert y ⊆ F := fun y hy => by
    obtain hy' | hy' := hl.mem_start_or_mem y hy
    exacts [hy'.2, (image_subset_image (erase_subset _ _)).trans (hl.tetVerts_subset _ hy')]
  have hmem : ∀ y ∈ Y, nb y ∈ sidesOn vert B' F := fun y hy =>
    ⟨hcap y hy, (hP.verts_nb y).trans_subset (hYF y hy)⟩
  have hsub : (w.tris e 0 : Finset (Finset ι)) ⊆ u.tris e 0 := by
    intro T hT
    rw [← mem_coe, ← hY.image_eq] at hT
    obtain ⟨y, hy, rfl⟩ := hT
    rw [← mem_coe, ← hU.image_eq]
    exact ⟨nb y, hmem y hy, hP.verts_nb y⟩
  have heq : (w.tris e 0 : Finset (Finset ι)) = u.tris e 0 := by
    refine eq_of_subset_of_card_le hsub ?_
    have := card_tris he (t := w) (a := 0) (by omega)
    have := card_tris he (t := u) (a := 0) (by omega)
    omega
  have hs' : sideVerts vert s ∈ u.tris e 0 := by
    rw [← mem_coe, ← hU.image_eq]
    exact ⟨s, hs, rfl⟩
  rw [← heq, ← mem_coe, ← hY.image_eq] at hs'
  obtain ⟨y, hy, hys⟩ := hs'
  have : s = nb y := hU.injOn hs (hmem y hy) (by rw [hP.verts_nb, hys])
  rwa [this, hP.nb_nb]

/-- Two tetrahedra with the same vertices have sides with the same triangles. -/
theorem exists_sideVerts_eq {vert : Λ → Fin 4 → ι} {vert' : Λ' → Fin 4 → ι} {L : Λ} {L' : Λ'}
    (hL : Injective (vert L)) (hL' : Injective (vert' L'))
    (h : tetVerts vert L = tetVerts vert' L') (a : Fin 4) :
    ∃ b, sideVerts vert' (L', b) = sideVerts vert (L, a) :=
  (mem_powersetCard_tetVerts hL').1 (h ▸ (mem_powersetCard_tetVerts hL).2 ⟨a, rfl⟩)

namespace IsFilledBy

variable {K : CellShape ι κ} {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4}
  {solid : Finset ι → Set Λ} {list : κ → List Λ} {vert' : Λ' → Fin 4 → ι}
  {nb' : Λ' × Fin 4 → Λ' × Fin 4} {solid' : Finset ι → Set Λ'} {list' : κ → List Λ'}
  (hK : IsShape K) (h : IsFilledBy K vert nb solid list)

include h

/-- A member of a list lies in its face. -/
theorem tetVerts_subset_face {i : κ} {L : Λ} (hL : L ∈ list i) : tetVerts vert L ⊆ K.face i := by
  obtain ⟨Y, hl, -⟩ := h.laid i
  exact hl.tetVerts_subset L hL

include hK in
/-- A tetrahedron is in one list only. -/
theorem index_eq {i j : κ} {L : Λ} (hi : L ∈ list i) (hj : L ∈ list j) : i = j :=
  hK.index_unique i j _ (card_sideVerts (s := (L, 0)) (h.pairing.injective L))
    ((image_subset_image (erase_subset _ _)).trans (h.tetVerts_subset_face hi))
    ((image_subset_image (erase_subset _ _)).trans (h.tetVerts_subset_face hj))

/-- Each member of a list stands there once. -/
theorem nodup (i : κ) : (list i).Nodup := by
  obtain ⟨e, n, t, u, he, ht, -, hX, -⟩ := h.fronts i
  obtain ⟨Y, hl, -⟩ := h.laid i
  exact (hl.exists_front h.pairing he (by omega) hX).1

include hK in
/-- Across a side off all faces a solid tetrahedron has a solid neighbour of the same cell. -/
theorem nb_mem_solid {P : Finset ι} {s : Λ × Fin 4} (hs : s.1 ∈ solid P)
    (hno : ∀ i, ¬ sideVerts vert s ⊆ K.face i) : (nb s).1 ∈ solid P := by
  have h3 := card_sideVerts (s := s) (h.pairing.injective s.1)
  have hsub : sideVerts vert s ⊆ tetVerts vert (nb s).1 := by
    rw [← h.pairing.verts_nb]
    exact image_subset_image (erase_subset _ _)
  have hsP : sideVerts vert s ⊆ P :=
    (image_subset_image (erase_subset _ _)).trans (h.solid_subset P _ hs).2
  obtain ⟨Q, hQ⟩ | ⟨i, hi⟩ := h.cover (nb s).1
  · by_contra hne
    obtain ⟨i, hi⟩ := hK.exists_index P (h.solid_subset P _ hs).1 Q (h.solid_subset Q _ hQ).1 _
      (fun e => hne (e ▸ hQ)) h3 hsP (hsub.trans (h.solid_subset Q _ hQ).2)
    exact hno i hi
  · exact absurd (hsub.trans (h.tetVerts_subset_face hi)) (hno i)

/-- Every side of the upper cell on a face is glued to a side exposed last. -/
theorem exists_finish (i : κ) : ∃ Y, IsLaid vert nb (K.face i)
      (sidesOn vert (solid (K.fst i)) (K.face i)) (list i) Y ∧
    (∀ y ∈ Y, (nb y).1 ∈ solid (K.snd i)) ∧
      ∀ s ∈ sidesOn vert (solid (K.snd i)) (K.face i), nb s ∈ Y := by
  obtain ⟨e, n, t, u, he, ht, hu, hX, hU⟩ := h.fronts i
  obtain ⟨Y, hl, hcap⟩ := h.laid i
  exact ⟨Y, hl, hcap, hl.exists_finish h.pairing he ht hu hX hU hcap⟩

variable (h' : IsFilledBy K vert' nb' solid' list')
  (hsolid : ∀ P, tetVerts vert '' solid P = tetVerts vert' '' solid' P)

include h' hsolid

/-- Solid tetrahedra on the same triangle of a face have the same vertices. -/
theorem tetVerts_eq_of_front {P F : Finset ι} {A' : Triangles ι}
    (hX' : IsFront vert' nb' F (solid' P) (sidesOn vert' (solid' P) F) A') {s : Λ × Fin 4}
    {s' : Λ' × Fin 4} (hs : s ∈ sidesOn vert (solid P) F)
    (hs' : s' ∈ sidesOn vert' (solid' P) F) (he : sideVerts vert s = sideVerts vert' s') :
    tetVerts vert s.1 = tetVerts vert' s'.1 := by
  obtain ⟨M, hM, hMv⟩ : tetVerts vert s.1 ∈ tetVerts vert' '' solid' P :=
    hsolid P ▸ Set.mem_image_of_mem _ hs.1
  obtain ⟨b, hb⟩ := exists_sideVerts_eq (h.pairing.injective s.1) (h'.pairing.injective M) hMv.symm
    s.2
  rw [Prod.mk.eta] at hb
  have := hX'.injOn ⟨hM, (hb.trans_le le_rfl).trans hs.2⟩ hs' (hb.trans he)
  rw [← this, hMv]

/-- The cells on both sides of a face cut the same triangulations in both fillings. -/
theorem exists_fronts (i : κ) : ∃ (e : ℕ → ι) (n : ℕ) (t u : PolygonTree),
    Set.InjOn e (Set.Iic n) ∧ t.leaves = n ∧ u.leaves = n ∧
      IsFront vert nb (K.face i) (solid (K.fst i)) (sidesOn vert (solid (K.fst i)) (K.face i))
        (t.tris e 0) ∧
      IsFront vert nb (K.face i) (solid (K.snd i)) (sidesOn vert (solid (K.snd i)) (K.face i))
        (u.tris e 0) ∧
      IsFront vert' nb' (K.face i) (solid' (K.fst i)) (sidesOn vert' (solid' (K.fst i)) (K.face i))
        (t.tris e 0) ∧
      IsFront vert' nb' (K.face i) (solid' (K.snd i)) (sidesOn vert' (solid' (K.snd i)) (K.face i))
        (u.tris e 0) := by
  obtain ⟨e, n, t, u, he, ht, hu, hX, hU⟩ := h.fronts i
  obtain ⟨e', n', t', u', -, -, -, hX', hU'⟩ := h'.fronts i
  have key : ∀ P, sideVerts vert '' sidesOn vert (solid P) (K.face i) =
      sideVerts vert' '' sidesOn vert' (solid' P) (K.face i) := by
    intro P
    ext T
    constructor
    all_goals
      rintro ⟨⟨L, a⟩, ⟨hL, hF⟩, rfl⟩
    · obtain ⟨M, hM, hMv⟩ : tetVerts vert L ∈ tetVerts vert' '' solid' P :=
        hsolid _ ▸ Set.mem_image_of_mem _ hL
      obtain ⟨b, hb⟩ :=
        exists_sideVerts_eq (h.pairing.injective L) (h'.pairing.injective M) hMv.symm a
      exact ⟨(M, b), ⟨hM, hb.trans_subset hF⟩, hb⟩
    · obtain ⟨M, hM, hMv⟩ : tetVerts vert' L ∈ tetVerts vert '' solid P :=
        (hsolid _).symm ▸ Set.mem_image_of_mem _ hL
      obtain ⟨b, hb⟩ :=
        exists_sideVerts_eq (h'.pairing.injective L) (h.pairing.injective M) hMv.symm a
      exact ⟨(M, b), ⟨hM, hb.trans_subset hF⟩, hb⟩
  have ht' : t.tris e 0 = t'.tris e' 0 := by
    rw [← coe_inj, ← hX.image_eq, ← hX'.image_eq, key]
  have hu' : u.tris e 0 = u'.tris e' 0 := by
    rw [← coe_inj, ← hU.image_eq, ← hU'.image_eq, key]
  exact ⟨e, n, t, u, he, ht, hu, hX, hU, ht' ▸ hX', hu' ▸ hU'⟩

omit hsolid in
/-- **Along a matched face related tetrahedra have related neighbours.** -/
theorem related_of_isMatched (hsolid : ∀ P, tetVerts vert '' solid P = tetVerts vert' '' solid' P)
    (i : κ) {Y : Set (Λ × Fin 4)} {Y' : Set (Λ' × Fin 4)}
    (hcap : ∀ y ∈ Y, (nb y).1 ∈ solid (K.snd i) ∧ sideVerts vert y ⊆ K.face i)
    (hcap' : ∀ y ∈ Y', (nb' y).1 ∈ solid' (K.snd i))
    (hfin : ∀ s ∈ sidesOn vert (solid (K.snd i)) (K.face i), nb s ∈ Y)
    (hfin' : ∀ s ∈ sidesOn vert' (solid' (K.snd i)) (K.face i), nb' s ∈ Y')
    {R Q : Λ → Λ' → Prop}
    (hR : ∀ P, ∀ L ∈ solid P, ∀ L' ∈ solid' P, tetVerts vert L = tetVerts vert' L' → R L L')
    (hmat : IsMatched vert nb vert' nb' R Q (sidesOn vert (solid (K.fst i)) (K.face i)) Y
      (sidesOn vert' (solid' (K.fst i)) (K.face i)) Y') :
    (∀ s ∈ sidesOn vert (solid (K.fst i)) (K.face i),
      ∀ s' ∈ sidesOn vert' (solid' (K.fst i)) (K.face i),
        sideVerts vert s = sideVerts vert' s' → R (nb s).1 (nb' s').1) ∧
    (∀ s ∈ sidesOn vert (solid (K.snd i)) (K.face i),
      ∀ s' ∈ sidesOn vert' (solid' (K.snd i)) (K.face i),
        sideVerts vert s = sideVerts vert' s' → R (nb s).1 (nb' s').1) ∧
    ∀ L L', Q L L' → ∀ b b', sideVerts vert (L, b) = sideVerts vert' (L', b') →
      R (nb (L, b)).1 (nb' (L', b')).1 := by
  obtain ⟨e, n, t, u, -, -, -, -, -, -, hU'⟩ := h.exists_fronts h' hsolid i
  have cap : ∀ y ∈ Y, ∀ y' ∈ Y', sideVerts vert y = sideVerts vert' y' →
      R (nb y).1 (nb' y').1 := by
    intro y hy y' hy' heq
    refine hR _ _ (hcap y hy).1 _ (hcap' y' hy') (h.tetVerts_eq_of_front h' hsolid hU'
      ⟨(hcap y hy).1, ?_⟩ ⟨hcap' y' hy', ?_⟩ ?_)
    · rw [h.pairing.verts_nb]
      exact (hcap y hy).2
    · rw [h'.pairing.verts_nb, ← heq]
      exact (hcap y hy).2
    · rw [h.pairing.verts_nb, h'.pairing.verts_nb, heq]
  refine ⟨fun s hs s' hs' heq => ?_, fun s hs s' hs' heq => ?_, fun L L' hQ b b' heq => ?_⟩
  · obtain hr | ⟨hy, hy'⟩ := hmat.exposed s hs s' hs' heq
    exacts [hr, cap s hy s' hy' heq]
  · exact hmat.last _ (hfin s hs) _ (hfin' s' hs')
      (by rw [h.pairing.verts_nb, h'.pairing.verts_nb, heq])
  · obtain hr | ⟨hy, hy'⟩ := hmat.member L L' hQ b b' heq
    exacts [hr, cap _ hy _ hy' heq]

/-- Where the lists have the same vertices, tetrahedra on a face are glued alike. -/
theorem matched_face (i : κ) (hsame : (list i).map (tetVerts vert) = (list' i).map (tetVerts vert'))
    (R : Λ → Λ' → Prop)
    (hR : ∀ P, ∀ L ∈ solid P, ∀ L' ∈ solid' P, tetVerts vert L = tetVerts vert' L' → R L L')
    (hzip : ∀ p ∈ (list i).zip (list' i), R p.1 p.2) :
    (∀ s ∈ sidesOn vert (solid (K.fst i)) (K.face i),
      ∀ s' ∈ sidesOn vert' (solid' (K.fst i)) (K.face i),
        sideVerts vert s = sideVerts vert' s' → R (nb s).1 (nb' s').1) ∧
    (∀ s ∈ sidesOn vert (solid (K.snd i)) (K.face i),
      ∀ s' ∈ sidesOn vert' (solid' (K.snd i)) (K.face i),
        sideVerts vert s = sideVerts vert' s' → R (nb s).1 (nb' s').1) ∧
    ∀ L L', (L, L') ∈ (list i).zip (list' i) → ∀ b b',
      sideVerts vert (L, b) = sideVerts vert' (L', b') → R (nb (L, b)).1 (nb' (L', b')).1 := by
  obtain ⟨Y, hl, hcap, hfin⟩ := h.exists_finish i
  obtain ⟨Y', hl', hcap', hfin'⟩ := h'.exists_finish i
  obtain ⟨e, n, t, u, he, ht, -, hX, -, hX', hU'⟩ := h.exists_fronts h' hsolid i
  have hYF : ∀ y ∈ Y, sideVerts vert y ⊆ K.face i := fun y hy => by
    obtain hy' | hy' := hl.mem_start_or_mem y hy
    exacts [hy'.2, (image_subset_image (erase_subset _ _)).trans (h.tetVerts_subset_face hy')]
  exact h.related_of_isMatched h' hsolid i (fun y hy => ⟨hcap y hy, hYF y hy⟩) hcap' hfin hfin' hR
    (hl.isMatched h.pairing h'.pairing hl' he (by omega : 0 + t.leaves ≤ n) hX hX'
      (fun s hs s' hs' heq => hR _ _ hs.1 _ hs'.1
        (h.tetVerts_eq_of_front h' hsolid hX' hs hs' heq)) hsame hzip)

include hK

/-- **Related tetrahedra have related neighbours.** It is enough that this holds at the sides on
the faces: there the two fillings may differ. -/
theorem related_nb (R : Λ → Λ' → Prop)
    (hR : ∀ P, ∀ L ∈ solid P, ∀ L' ∈ solid' P, tetVerts vert L = tetVerts vert' L' → R L L')
    (hfst : ∀ i, ∀ s ∈ sidesOn vert (solid (K.fst i)) (K.face i),
      ∀ s' ∈ sidesOn vert' (solid' (K.fst i)) (K.face i),
        sideVerts vert s = sideVerts vert' s' → R (nb s).1 (nb' s').1)
    (hsnd : ∀ i, ∀ s ∈ sidesOn vert (solid (K.snd i)) (K.face i),
      ∀ s' ∈ sidesOn vert' (solid' (K.snd i)) (K.face i),
        sideVerts vert s = sideVerts vert' s' → R (nb s).1 (nb' s').1)
    {P : Finset ι} {s : Λ × Fin 4} {s' : Λ' × Fin 4} (hs : s.1 ∈ solid P) (hs' : s'.1 ∈ solid' P)
    (hv : tetVerts vert s.1 = tetVerts vert' s'.1)
    (he : sideVerts vert s = sideVerts vert' s') : R (nb s).1 (nb' s').1 := by
  have hsP : sideVerts vert s ⊆ P :=
    (image_subset_image (erase_subset _ _)).trans (h.solid_subset P _ hs).2
  by_cases hi : ∃ i, sideVerts vert s ⊆ K.face i
  · obtain ⟨i, hi⟩ := hi
    obtain rfl | rfl := hK.eq_fst_or_snd i P (h.solid_subset P _ hs).1 _
      (card_sideVerts (h.pairing.injective s.1)) hi hsP
    exacts [hfst i s ⟨hs, hi⟩ s' ⟨hs', he ▸ hi⟩ he, hsnd i s ⟨hs, hi⟩ s' ⟨hs', he ▸ hi⟩ he]
  · rw [not_exists] at hi
    have hn := h.nb_mem_solid hK hs hi
    have hn' := h'.nb_mem_solid hK hs' fun i => he ▸ hi i
    refine hR P _ hn _ hn' ?_
    obtain ⟨M, hM, hMv⟩ : tetVerts vert (nb s).1 ∈ tetVerts vert' '' solid' P :=
      hsolid P ▸ Set.mem_image_of_mem _ hn
    obtain ⟨b, hb⟩ := exists_sideVerts_eq (h.pairing.injective (nb s).1) (h'.pairing.injective M)
      hMv.symm (nb s).2
    rw [Prod.mk.eta, h.pairing.verts_nb, he] at hb
    obtain hcase | hcase := h'.two_sided P s' (nb' s') (M, b) hs' hn' hM
      (h'.pairing.nb_ne s').symm (h'.pairing.verts_nb s').symm hb.symm
    · -- the neighbour would have the vertices of the tetrahedron
      have hMs : M = s'.1 := congrArg Prod.fst hcase
      have hnbs : (nb s).1 = s.1 := h.solid_injOn P hn hs (by rw [← hMv, hMs, hv])
      have h2 := h.pairing.verts_nb s
      rw [show nb s = (s.1, (nb s).2) from Prod.ext hnbs rfl] at h2
      exact absurd (Prod.ext hnbs (sideVerts_injective (h.pairing.injective s.1) h2))
        (h.pairing.nb_ne s)
    · rw [← hMv, ← congrArg Prod.fst hcase]

/-- **Fillings with the same vertex sets are isomorphic**, by the one map that keeps cells and
positions. -/
theorem exists_equiv (hsame : ∀ i, (list i).map (tetVerts vert) = (list' i).map (tetVerts vert')) :
    ∃ Φ : Λ ≃ Λ', (∀ L, tetVerts vert' (Φ L) = tetVerts vert L) ∧
      (∀ s s', Φ s.1 = s'.1 → sideVerts vert s = sideVerts vert' s' →
        Φ (nb s).1 = (nb' s').1) ∧
      ∀ L L', ((∃ P, L ∈ solid P ∧ L' ∈ solid' P ∧ tetVerts vert L = tetVerts vert' L') ∨
        ∃ i, (L, L') ∈ (list i).zip (list' i)) ↔ Φ L = L' := by
  classical
  have hlen : ∀ i, (list i).length = (list' i).length := fun i => by
    simpa using congrArg List.length (hsame i)
  let R : Λ → Λ' → Prop := fun L L' =>
    (∃ P, L ∈ solid P ∧ L' ∈ solid' P ∧ tetVerts vert L = tetVerts vert' L') ∨
      ∃ i, (L, L') ∈ (list i).zip (list' i)
  have hverts : ∀ L L', R L L' → tetVerts vert L = tetVerts vert' L' := by
    rintro L L' (⟨P, -, -, hv⟩ | ⟨i, hi⟩)
    · exact hv
    · obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hi
      rw [List.getElem_zip, Prod.mk.injEq] at hke
      obtain ⟨rfl, rfl⟩ := hke
      have := List.getElem_of_eq (hsame i) (i := k) (by simp at hk ⊢; exact hk.1)
      simpa using this
  have hex : ∀ L, ∃ L', R L L' := by
    intro L
    obtain ⟨P, hP⟩ | ⟨i, hi⟩ := h.cover L
    · obtain ⟨M, hM, hMv⟩ : tetVerts vert L ∈ tetVerts vert' '' solid' P :=
        hsolid P ▸ Set.mem_image_of_mem _ hP
      exact ⟨M, .inl ⟨P, hP, hM, hMv.symm⟩⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      refine ⟨(list' i)[k]'(hlen i ▸ hk), .inr ⟨i, List.mem_iff_getElem.2 ⟨k, ?_, ?_⟩⟩⟩
      · simp [hk, ← hlen i]
      · simp
  have hex' : ∀ L', ∃ L, R L L' := by
    intro L'
    obtain ⟨P, hP⟩ | ⟨i, hi⟩ := h'.cover L'
    · obtain ⟨M, hM, hMv⟩ : tetVerts vert' L' ∈ tetVerts vert '' solid P :=
        (hsolid P).symm ▸ Set.mem_image_of_mem _ hP
      exact ⟨M, .inl ⟨P, hM, hP, hMv⟩⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      refine ⟨(list i)[k]'((hlen i).symm ▸ hk), .inr ⟨i, List.mem_iff_getElem.2 ⟨k, ?_, ?_⟩⟩⟩
      · simp [hk, hlen i]
      · simp
  have huniq : ∀ L L₁ L₂, R L L₁ → R L L₂ → L₁ = L₂ := by
    rintro L L₁ L₂ (⟨P, hP, h1, hv1⟩ | ⟨i, hi⟩) (⟨Q, hQ, h2, hv2⟩ | ⟨j, hj⟩)
    · obtain rfl := h.solid_unique P Q L hP hQ
      exact h'.solid_injOn P h1 h2 (hv1.symm.trans hv2)
    · exact absurd hP (h.list_not_solid j L (List.of_mem_zip hj).1 P)
    · exact absurd hQ (h.list_not_solid i L (List.of_mem_zip hi).1 Q)
    · obtain rfl := h.index_eq hK (List.of_mem_zip hi).1 (List.of_mem_zip hj).1
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hi
      obtain ⟨m, hm, hme⟩ := List.getElem_of_mem hj
      rw [List.getElem_zip, Prod.mk.injEq] at hke hme
      have := (h.nodup i).getElem_inj_iff.1 (hke.1.trans hme.1.symm)
      subst this
      exact hke.2.symm.trans hme.2
  have huniq' : ∀ L₁ L₂ L', R L₁ L' → R L₂ L' → L₁ = L₂ := by
    rintro L₁ L₂ L' (⟨P, hP, h1, hv1⟩ | ⟨i, hi⟩) (⟨Q, hQ, h2, hv2⟩ | ⟨j, hj⟩)
    · obtain rfl := h'.solid_unique P Q L' h1 h2
      exact h.solid_injOn P hP hQ (hv1.trans hv2.symm)
    · exact absurd h1 (h'.list_not_solid j L' (List.of_mem_zip hj).2 P)
    · exact absurd h2 (h'.list_not_solid i L' (List.of_mem_zip hi).2 Q)
    · obtain rfl := h'.index_eq hK (List.of_mem_zip hi).2 (List.of_mem_zip hj).2
      obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hi
      obtain ⟨m, hm, hme⟩ := List.getElem_of_mem hj
      rw [List.getElem_zip, Prod.mk.injEq] at hke hme
      have := (h'.nodup i).getElem_inj_iff.1 (hke.2.trans hme.2.symm)
      subst this
      exact hke.1.symm.trans hme.1
  let Φ : Λ ≃ Λ' :=
    { toFun := fun L => (hex L).choose
      invFun := fun L' => (hex' L').choose
      left_inv := fun L => huniq' _ _ _ (hex' _).choose_spec (hex L).choose_spec
      right_inv := fun L' => huniq _ _ _ (hex _).choose_spec (hex' L').choose_spec }
  have hΦ : ∀ L, R L (Φ L) := fun L => (hex L).choose_spec
  refine ⟨Φ, fun L => (hverts _ _ (hΦ L)).symm, ?_, fun L L' => ⟨fun hr => huniq _ _ _ (hΦ L) hr,
    fun e => e ▸ hΦ L⟩⟩
  intro s s' hs heq
  refine huniq _ _ _ (hΦ _) ?_
  have hr : R s.1 s'.1 := hs ▸ hΦ s.1
  obtain ⟨P, hP, hP', hv⟩ | ⟨i, hi⟩ := hr
  · refine h.related_nb hK h' hsolid R (fun Q L hL L' hL' hv => .inl ⟨Q, hL, hL', hv⟩) ?_ ?_
      hP hP' hv heq
    · exact fun j => (h.matched_face h' hsolid j (hsame j) R
        (fun Q L hL L' hL' hv => .inl ⟨Q, hL, hL', hv⟩) (fun p hp => .inr ⟨j, hp⟩)).1
    · exact fun j => (h.matched_face h' hsolid j (hsame j) R
        (fun Q L hL L' hL' hv => .inl ⟨Q, hL, hL', hv⟩) (fun p hp => .inr ⟨j, hp⟩)).2.1
  · exact (h.matched_face h' hsolid i (hsame i) R
      (fun Q L hL L' hL' hv => .inl ⟨Q, hL, hL', hv⟩) (fun p hp => .inr ⟨i, hp⟩)).2.2
        s.1 s'.1 hi s.2 s'.2 heq

end IsFilledBy

end SpineCalculus.PolygonFlips

/-
Fronts of layered tetrahedra over a triangulated polygon.
-/
import Canon.Lemmas.SpineCalculus.PolygonFlips.Trees
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic

/-!
# Fronts of layerings

Tetrahedra with named vertices, glued in pairs of sides, are laid one after another on a polygon.
A front records the sides exposed at a moment: their triangles triangulate the polygon, and what
lies beyond them has not been laid.  Laying a tetrahedron on two exposed sides is then a flip, the
tetrahedron is new, and both facts depend on nothing but the sets of vertices.

## Main definitions

* `SpineCalculus.PolygonFlips.IsPairing`, `IsFront`, `IsLaid`.
* `SpineCalculus.PolygonFlips.flipAcross`, `layerSeq`: the triangulations under the layers.

## Main results

* `SpineCalculus.PolygonFlips.IsFront.step`: one layer is one flip.
* `SpineCalculus.PolygonFlips.IsLaid.exists_front`: a layering is a sequence of flips.
* `SpineCalculus.PolygonFlips.IsLaid.matched`: layerings with the same vertex sets are glued alike.
-/

open Finset Function

namespace SpineCalculus.PolygonFlips

variable {Λ Λ' ι : Type*} [DecidableEq ι]

/-- The vertices of the side opposite to a vertex of a tetrahedron. -/
def sideVerts (vert : Λ → Fin 4 → ι) (s : Λ × Fin 4) : Finset ι :=
  (univ.erase s.2).image (vert s.1)

/-- The vertices of a tetrahedron. -/
def tetVerts (vert : Λ → Fin 4 → ι) (L : Λ) : Finset ι :=
  univ.image (vert L)

/-- The sides of nondegenerate tetrahedra are glued in pairs along equal triangles. -/
structure IsPairing (vert : Λ → Fin 4 → ι) (nb : Λ × Fin 4 → Λ × Fin 4) : Prop where
  injective : ∀ L, Injective (vert L)
  nb_nb : ∀ s, nb (nb s) = s
  nb_ne : ∀ s, nb s ≠ s
  verts_nb : ∀ s, sideVerts vert (nb s) = sideVerts vert s

/-- The sides `X` are exposed over the polygon with vertices `F` when the tetrahedra `B` are laid,
and their triangles are `A`. -/
structure IsFront (vert : Λ → Fin 4 → ι) (nb : Λ × Fin 4 → Λ × Fin 4) (F : Finset ι) (B : Set Λ)
    (X : Set (Λ × Fin 4)) (A : Triangles ι) : Prop where
  fst_mem : ∀ s ∈ X, s.1 ∈ B
  nb_notMem : ∀ s ∈ X, (nb s).1 ∉ B
  image_eq : sideVerts vert '' X = A
  injOn : Set.InjOn (sideVerts vert) X
  closed : ∀ L ∈ B, ∀ a, sideVerts vert (L, a) ⊆ F → (nb (L, a)).1 ∈ B ∨ (L, a) ∈ X

/-- The exposed sides after `L` is laid by its sides opposite to `a` and `a'`. -/
def nextSides (nb : Λ × Fin 4 → Λ × Fin 4) (X : Set (Λ × Fin 4)) (L : Λ) (a a' : Fin 4) :
    Set (Λ × Fin 4) :=
  (X \ {nb (L, a), nb (L, a')}) ∪ {x | x.1 = L ∧ x.2 ≠ a ∧ x.2 ≠ a'}

/-- The triangulation with the triangles among four points exchanged. -/
def flipAcross (A : Triangles ι) (Q : Finset ι) : Triangles ι :=
  A \ Q.powersetCard 3 ∪ Q.powersetCard 3 \ A

/-- The triangulations before, between and after the layers with the given vertex sets. -/
def layerSeq : Triangles ι → List (Finset ι) → List (Triangles ι)
  | A, [] => [A]
  | A, Q :: l => A :: layerSeq (flipAcross A Q) l

/-- The list of tetrahedra is laid on the exposed sides, each by two of its sides. -/
inductive IsLaid (vert : Λ → Fin 4 → ι) (nb : Λ × Fin 4 → Λ × Fin 4) (F : Finset ι) :
    Set (Λ × Fin 4) → List Λ → Set (Λ × Fin 4) → Prop
  /-- Nothing is laid. -/
  | nil (X : Set (Λ × Fin 4)) : IsLaid vert nb F X [] X
  /-- One more tetrahedron is laid first. -/
  | cons {X Y : Set (Λ × Fin 4)} {L : Λ} {l : List Λ} {a a' : Fin 4} :
      nb (L, a) ∈ X → nb (L, a') ∈ X → a ≠ a' → tetVerts vert L ⊆ F →
      IsLaid vert nb F (nextSides nb X L a a') l Y → IsLaid vert nb F X (L :: l) Y

variable {vert : Λ → Fin 4 → ι} {nb : Λ × Fin 4 → Λ × Fin 4} {vert' : Λ' → Fin 4 → ι}
  {nb' : Λ' × Fin 4 → Λ' × Fin 4} {F : Finset ι} {B : Set Λ} {B' : Set Λ'}
  {X Y : Set (Λ × Fin 4)} {X' Y' : Set (Λ' × Fin 4)} {A : Triangles ι}

/-- A side leaves out one vertex. -/
theorem sideVerts_eq_erase {L : Λ} (hL : Injective (vert L)) (a : Fin 4) :
    sideVerts vert (L, a) = (tetVerts vert L).erase (vert L a) :=
  image_erase hL univ a

/-- Different sides of a tetrahedron have different triangles. -/
theorem sideVerts_injective {L : Λ} (hL : Injective (vert L)) :
    Injective fun a => sideVerts vert (L, a) := by
  intro a b h
  simp only [sideVerts] at h
  exact erase_injOn (s := univ) (mem_univ a) (mem_univ b) (image_injective hL h)

/-- A side has three vertices. -/
theorem card_sideVerts {s : Λ × Fin 4} (h : Injective (vert s.1)) : #(sideVerts vert s) = 3 := by
  rw [sideVerts, card_image_of_injective _ h, card_erase_of_mem (mem_univ _)]
  rfl

/-- The triangles among the vertices of a tetrahedron are its sides. -/
theorem mem_powersetCard_tetVerts {L : Λ} (hL : Injective (vert L)) {t : Finset ι} :
    t ∈ (tetVerts vert L).powersetCard 3 ↔ ∃ b, sideVerts vert (L, b) = t := by
  rw [mem_powersetCard]
  constructor
  · rintro ⟨hsub, hc⟩
    have h1 : #(tetVerts vert L \ t) = 1 := by
      rw [card_sdiff_of_subset hsub, hc, tetVerts, card_image_of_injective _ hL]
      rfl
    obtain ⟨x, hx⟩ := card_eq_one.1 h1
    have hxm : x ∈ tetVerts vert L \ t := hx ▸ mem_singleton_self x
    obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_sdiff.1 hxm).1
    refine ⟨b, ?_⟩
    rw [sideVerts_eq_erase hL, erase_eq, ← hx, sdiff_sdiff_self_left, inter_eq_right.2 hsub]
  · rintro ⟨b, rfl⟩
    exact ⟨image_subset_image (erase_subset _ _), card_sideVerts hL⟩

/-- A flip keeps the number of triangles. -/
theorem IsFlip.card_eq {A A' : Triangles ι} (h : IsFlip A A') : #(A) = #(A') := by
  obtain ⟨a, b, c, d, X, hn, hX, rfl, rfl⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true] at hn
  simp only [disjoint_insert_right, disjoint_singleton_right] at hX
  obtain ⟨h1, h2, h3, h4⟩ := hX
  have n1 : ({a, b, c} : Finset ι) ≠ {a, c, d} := fun e => by
    have : b ∈ ({a, c, d} : Finset ι) := e ▸ by simp
    simp at this
    grind
  have n2 : ({a, b, d} : Finset ι) ≠ {b, c, d} := fun e => by
    have : a ∈ ({b, c, d} : Finset ι) := e ▸ by simp
    simp at this
    grind
  rw [card_union_of_disjoint (by simp [disjoint_insert_left, h1, h2]),
    card_union_of_disjoint (by simp [disjoint_insert_left, h3, h4]), card_pair n1, card_pair n2]

variable (hP : IsPairing vert nb) (hX : IsFront vert nb F B X A)
include hP hX

/-- The triangle of an exposed side is in the triangulation. -/
theorem IsFront.mem_of_nb_mem {L : Λ} {a : Fin 4} (hs : nb (L, a) ∈ X) :
    sideVerts vert (L, a) ∈ A := by
  rw [← hP.verts_nb, ← mem_coe, ← hX.image_eq]
  exact Set.mem_image_of_mem _ hs

/-- **One layer is one flip.** The tetrahedron is new, its two other triangles are new, and the
exposed sides form a front again. -/
theorem IsFront.step {L : Λ} {a a' : Fin 4} (haa : a ≠ a') (hs : nb (L, a) ∈ X)
    (hs' : nb (L, a') ∈ X) (hLF : tetVerts vert L ⊆ F)
    (hflip : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → 2 ≤ #(s ∩ t) → IsFlip A (flipPair A s t)) :
    L ∉ B ∧ (∀ b, b ≠ a → b ≠ a' → sideVerts vert (L, b) ∉ A) ∧
      IsFlip A (flipAcross A (tetVerts vert L)) ∧
      IsFront vert nb F (insert L B) (nextSides nb X L a a')
        (flipAcross A (tetVerts vert L)) := by
  have hL := hP.injective L
  have hLB : L ∉ B := by
    have := hX.nb_notMem _ hs
    rwa [hP.nb_nb] at this
  set f : Fin 4 → Finset ι := fun b => sideVerts vert (L, b) with hf
  have hfi : Injective f := sideVerts_injective hL
  have hfa : f a ∈ A := hX.mem_of_nb_mem hP hs
  have hfa' : f a' ∈ A := hX.mem_of_nb_mem hP hs'
  have hinter : f a ∩ f a' = ((univ.erase a).erase a').image (vert L) := by
    simp only [hf, sideVerts, ← image_inter _ _ hL]
    congr 1
    ext x
    simp [and_comm]
  have hunion : f a ∪ f a' = tetVerts vert L := by
    simp only [hf, sideVerts, tetVerts, ← image_union]
    congr 1
    ext x
    simp only [mem_union, mem_erase, mem_univ, and_true, iff_true]
    by_cases h : x = a
    · exact .inr (h ▸ haa)
    · exact .inl h
  have hc2 : 2 ≤ #(f a ∩ f a') := by
    rw [hinter, card_image_of_injective _ hL, card_erase_of_mem (by simp [haa.symm]),
      card_erase_of_mem (mem_univ _)]
    decide
  have hfl := hflip _ hfa _ hfa' (hfi.ne haa) hc2
  have hnewimg : (f a ∩ f a').image (fun x => (f a ∪ f a').erase x) =
      ((univ.erase a).erase a').image f := by
    rw [hinter, hunion, image_image]
    exact image_congr fun b _ => (sideVerts_eq_erase hL b).symm
  have hnew : ∀ b, b ≠ a → b ≠ a' → f b ∉ A := by
    have hc : #(((univ.erase a).erase a').image f ∪ A \ {f a, f a'}) = #(A) := by
      rw [hfl.card_eq, flipPair, hnewimg]
    have h1 : #(A \ {f a, f a'}) = #(A) - 2 := by
      rw [card_sdiff_of_subset (by simp [insert_subset_iff, hfa, hfa']), card_pair (hfi.ne haa)]
    have h2 : #(((univ.erase a).erase a').image f) = 2 := by
      rw [card_image_of_injective _ hfi, card_erase_of_mem (by simp [haa.symm]),
        card_erase_of_mem (mem_univ _)]
      rfl
    have h3 : 2 ≤ #(A) := by
      refine le_trans ?_
        (card_le_card (show {f a, f a'} ⊆ A by simp [insert_subset_iff, hfa, hfa']))
      rw [card_pair (hfi.ne haa)]
    have hd : Disjoint (((univ.erase a).erase a').image f) (A \ {f a, f a'}) := by
      rw [← card_union_eq_card_add_card]
      omega
    intro b hb hb' hbA
    exact disjoint_left.1 hd (mem_image_of_mem f (by simp [hb, hb']))
      (mem_sdiff.2 ⟨hbA, by simp [hfi.eq_iff, hb, hb']⟩)
  have hA' : flipAcross A (tetVerts vert L) = flipPair A (f a) (f a') := by
    ext t
    simp only [flipAcross, flipPair, hnewimg, mem_union, mem_sdiff, mem_powersetCard_tetVerts hL,
      mem_image, mem_erase, mem_univ, and_true, mem_insert, mem_singleton, not_or, not_exists]
    constructor
    · rintro (⟨htA, ht⟩ | ⟨⟨b, rfl⟩, htA⟩)
      · exact .inr ⟨htA, fun e => ht a e.symm, fun e => ht a' e.symm⟩
      · refine .inl ⟨b, ⟨?_, ?_⟩, rfl⟩ <;> rintro rfl <;> exact htA ‹_›
    · rintro (⟨b, ⟨hb', hb⟩, rfl⟩ | ⟨htA, hta, hta'⟩)
      · exact .inr ⟨⟨b, rfl⟩, hnew b hb hb'⟩
      · refine .inl ⟨htA, fun b hb => ?_⟩
        subst hb
        by_cases h : b = a
        · exact hta (by rw [h])
        · by_cases h' : b = a'
          · exact hta' (by rw [h'])
          · exact hnew b h h' htA
  refine ⟨hLB, hnew, hA' ▸ hfl, ?_⟩
  constructor
  · rintro s (⟨hs, -⟩ | ⟨hs, -⟩)
    exacts [Or.inr (hX.fst_mem s hs), Or.inl hs]
  · rintro ⟨M, b⟩ (⟨hsX, hrem⟩ | ⟨rfl, hb, hb'⟩) (hn | hn)
    · have hn' : nb (M, b) = (L, (nb (M, b)).2) := Prod.ext hn rfl
      set c := (nb (M, b)).2
      have hback : nb (L, c) = (M, b) := by rw [← hn', hP.nb_nb]
      by_cases hc : c = a
      · exact hrem (.inl (hc ▸ hback.symm))
      by_cases hc' : c = a'
      · exact hrem (.inr (hc' ▸ hback.symm))
      exact hnew c hc hc' (hX.mem_of_nb_mem hP (hback ▸ hsX))
    · exact hX.nb_notMem _ hsX hn
    · have hn' : nb (M, b) = (M, (nb (M, b)).2) := Prod.ext hn rfl
      have hv := hP.verts_nb (M, b)
      rw [hn'] at hv
      have : (nb (M, b)).2 = b := sideVerts_injective hL hv
      exact hP.nb_ne (M, b) (by rw [hn', this])
    · have hsub : sideVerts vert ((nb (M, b)).1, (nb (M, b)).2) ⊆ F := by
        rw [Prod.mk.eta, hP.verts_nb]
        exact (image_subset_image (erase_subset _ _)).trans hLF
      obtain h | h := hX.closed _ hn _ hsub
      · rw [Prod.mk.eta, hP.nb_nb] at h
        exact hLB h
      · refine hnew b hb hb' ?_
        rw [← mem_coe, ← hX.image_eq]
        exact ⟨_, h, by rw [Prod.mk.eta, hP.verts_nb]⟩
  · ext t
    simp only [Set.mem_image, mem_coe, hA', flipPair, hnewimg, mem_union, mem_image, mem_sdiff,
      mem_erase, mem_univ, and_true, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨M, b⟩, ⟨hsX, hrem⟩ | ⟨rfl, hb, hb'⟩, rfl⟩
      · refine .inr ⟨?_, ?_⟩
        · rw [← mem_coe, ← hX.image_eq]
          exact ⟨_, hsX, rfl⟩
        · rintro (h | h) <;> rw [hf] at h <;> simp only [← hP.verts_nb (L, _)] at h
          exacts [hrem (.inl (hX.injOn hsX hs h)), hrem (.inr (hX.injOn hsX hs' h))]
      · exact .inl ⟨b, ⟨hb', hb⟩, rfl⟩
    · rintro (⟨b, ⟨hb', hb⟩, rfl⟩ | ⟨htA, ht⟩)
      · exact ⟨(L, b), .inr ⟨rfl, hb, hb'⟩, rfl⟩
      · rw [← mem_coe, ← hX.image_eq] at htA
        obtain ⟨x, hx, rfl⟩ := htA
        refine ⟨x, .inl ⟨hx, fun h => ht ?_⟩, rfl⟩
        rcases h with rfl | rfl
        exacts [.inl (hP.verts_nb _), .inr (hP.verts_nb _)]
  · rintro ⟨M, b⟩ hM ⟨N, c⟩ hN he
    have key : ∀ x : Λ × Fin 4, x ∈ X → ∀ d, d ≠ a → d ≠ a' → sideVerts vert x ≠ f d := by
      intro x hx d hd hd' e
      refine hnew d hd hd' ?_
      rw [← mem_coe, ← hX.image_eq]
      exact ⟨x, hx, e⟩
    obtain ⟨hM, -⟩ | ⟨rfl, hb, hb'⟩ := hM <;> obtain ⟨hN, -⟩ | ⟨rfl, hc, hc'⟩ := hN
    · exact hX.injOn hM hN he
    · exact absurd he (key _ hM c hc hc')
    · exact absurd he.symm (key _ hN b hb hb')
    · exact Prod.ext rfl (sideVerts_injective hL he)
  · rintro M (rfl | hM) b hsub
    · by_cases hb : b = a
      · exact .inl (.inr (hb ▸ hX.fst_mem _ hs))
      by_cases hb' : b = a'
      · exact .inl (.inr (hb' ▸ hX.fst_mem _ hs'))
      exact .inr (.inr ⟨rfl, hb, hb'⟩)
    · obtain h | h := hX.closed M hM b hsub
      · exact .inl (.inr h)
      · by_cases hr : (M, b) ∈ ({nb (L, a), nb (L, a')} : Set (Λ × Fin 4))
        · refine .inl (.inl ?_)
          rcases hr with hr | hr <;> rw [hr, hP.nb_nb]
        · exact .inr (.inl ⟨h, hr⟩)

omit hX in
/-- A layering on a front over a triangulated polygon is a sequence of flips of triangulated
polygons by tetrahedra that are laid once each. -/
theorem IsLaid.exists_front {l : List Λ} (hl : IsLaid vert nb F X l Y) {e : ℕ → ι} {n : ℕ}
    (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {o : ℕ} (ht : o + t.leaves ≤ n)
    (hX : IsFront vert nb F B X (t.tris e o)) :
    l.Nodup ∧ (∀ L ∈ l, L ∉ B) ∧
      List.IsChain IsFlip (layerSeq (t.tris e o) (l.map (tetVerts vert))) ∧
      ∃ u : PolygonTree, u.leaves = t.leaves ∧
        (layerSeq (t.tris e o) (l.map (tetVerts vert))).getLast? = some (u.tris e o) ∧
        IsFront vert nb F (B ∪ {L | L ∈ l}) Y (u.tris e o) := by
  induction hl generalizing B t with
  | nil X =>
    exact ⟨List.nodup_nil, by simp, List.isChain_singleton _, t, rfl, rfl, by simpa using hX⟩
  | @cons X Y L l a a' hs hs' haa hLF _ ih =>
    obtain ⟨hLB, -, hfl, hX'⟩ := hX.step hP haa hs hs' hLF fun s hs u hu hne hc => by
      obtain ⟨t', hr, htt⟩ := exists_rot_of_flipPair he ht hs hu hne hc
      exact htt ▸ hr.isFlip he ht
    obtain ⟨t', hr, htt⟩ := exists_rot_of_isFlip he ht hfl
    rw [← htt] at hX' hfl
    obtain ⟨hnd, hnB, hch, u, hu, hlast, hY⟩ := ih (hr.leaves_eq ▸ ht) hX'
    refine ⟨List.nodup_cons.2 ⟨fun h => hnB L h (.inl rfl), hnd⟩, ?_, ?_, u,
      hu.trans hr.leaves_eq.symm, ?_, ?_⟩
    · rintro M (_ | ⟨_, hM⟩)
      exacts [hLB, fun h => hnB M hM (.inr h)]
    · obtain ⟨r, hr'⟩ : ∃ r, layerSeq (t'.tris e o) (l.map (tetVerts vert)) = t'.tris e o :: r := by
        cases l <;> exact ⟨_, rfl⟩
      rw [List.map_cons, layerSeq, ← htt, hr', List.isChain_cons_cons]
      exact ⟨hfl, hr' ▸ hch⟩
    · obtain ⟨r, hr'⟩ : ∃ r, layerSeq (t'.tris e o) (l.map (tetVerts vert)) = t'.tris e o :: r := by
        cases l <;> exact ⟨_, rfl⟩
      rw [List.map_cons, layerSeq, ← htt, hr', List.getLast?_cons_cons, ← hr']
      exact hlast
    · convert hY using 1
      ext M
      simp only [List.mem_cons, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff]
      tauto

/-- An exposed triangle among the vertices of a new layer is one of the two under it. -/
theorem IsFront.eq_or_eq {L : Λ} {a a' : Fin 4} (haa : a ≠ a') (hs : nb (L, a) ∈ X)
    (hs' : nb (L, a') ∈ X) (hLF : tetVerts vert L ⊆ F)
    (hflip : ∀ s ∈ A, ∀ t ∈ A, s ≠ t → 2 ≤ #(s ∩ t) → IsFlip A (flipPair A s t))
    {b : Fin 4} (hb : sideVerts vert (L, b) ∈ A) : b = a ∨ b = a' := by
  obtain ⟨-, hnew, -⟩ := hX.step hP haa hs hs' hLF hflip
  by_contra h
  rw [not_or] at h
  exact hnew b h.1 h.2 hb

omit hX in
/-- **Layerings with the same vertex sets are glued alike.** Given a relation of lifts that holds
between the owners of exposed sides of the same triangle and between lifts laid at the same time,
the neighbours across sides of the same triangle of two lifts laid at the same time are related, or
both sides stay exposed; exposed sides of the same triangle at the end have related owners. -/
theorem IsLaid.matched (hP' : IsPairing vert' nb') (R : Λ → Λ' → Prop) {l : List Λ}
    (hl : IsLaid vert nb F X l Y) {l' : List Λ'} (hl' : IsLaid vert' nb' F X' l' Y')
    {e : ℕ → ι} {n : ℕ} (he : Set.InjOn e (Set.Iic n)) {t : PolygonTree} {o : ℕ}
    (ht : o + t.leaves ≤ n) (hX : IsFront vert nb F B X (t.tris e o))
    (hX' : IsFront vert' nb' F B' X' (t.tris e o))
    (hsame : l.map (tetVerts vert) = l'.map (tetVerts vert'))
    (hstart : ∀ s ∈ X, ∀ s' ∈ X', sideVerts vert s = sideVerts vert' s' → R s.1 s'.1)
    (hR : ∀ p ∈ l.zip l', R p.1 p.2) :
    (∀ p ∈ l.zip l', ∀ b b', sideVerts vert (p.1, b) = sideVerts vert' (p.2, b') →
      R (nb (p.1, b)).1 (nb' (p.2, b')).1 ∨ ((p.1, b) ∈ Y ∧ (p.2, b') ∈ Y')) ∧
    (∀ s ∈ X, ∀ s' ∈ X', sideVerts vert s = sideVerts vert' s' →
      R (nb s).1 (nb' s').1 ∨ (s ∈ Y ∧ s' ∈ Y')) ∧
    (∀ s ∈ Y, ∀ s' ∈ Y', sideVerts vert s = sideVerts vert' s' → R s.1 s'.1) := by
  induction hl generalizing B B' t l' X' with
  | nil X =>
    cases hl' with
    | nil => exact ⟨by simp, fun s hs s' hs' _ => .inr ⟨hs, hs'⟩, hstart⟩
    | cons _ _ _ _ _ => simp at hsame
  | @cons X Y L l a a' hs hs' haa hLF hrest ih =>
    cases hl' with
    | nil => simp at hsame
    | @cons _ _ L' l' c c' hc hc' hcc hL'F hrest' =>
      simp only [List.map_cons, List.cons.injEq] at hsame
      have hflip : ∀ s ∈ t.tris e o, ∀ u ∈ t.tris e o, s ≠ u → 2 ≤ #(s ∩ u) →
          IsFlip (t.tris e o) (flipPair (t.tris e o) s u) := fun s hs u hu hne hc => by
        obtain ⟨t', hr, htt⟩ := exists_rot_of_flipPair he ht hs hu hne hc
        exact htt ▸ hr.isFlip he ht
      obtain ⟨hLB, hnew, hfl, hY⟩ := hX.step hP haa hs hs' hLF hflip
      obtain ⟨hLB', -, hfl', hY'⟩ := hX'.step hP' hcc hc hc' hL'F hflip
      obtain ⟨t', hr, htt⟩ := exists_rot_of_isFlip he ht hfl
      rw [← htt] at hY
      rw [← hsame.1, ← htt] at hY'
      simp only [List.zip_cons_cons, List.mem_cons, forall_eq_or_imp] at hR ⊢
      have hmid : ∀ s ∈ nextSides nb X L a a', ∀ s' ∈ nextSides nb' X' L' c c',
          sideVerts vert s = sideVerts vert' s' → R s.1 s'.1 := by
        rintro s (⟨hsX, hrem⟩ | ⟨rfl, hb, hb'⟩) s' (⟨hsX', -⟩ | ⟨rfl, hd, hd'⟩) heq
        · exact hstart s hsX s' hsX' heq
        · have hmem : sideVerts vert s ∈ t.tris e o := by
            rw [← mem_coe, ← hX.image_eq]
            exact Set.mem_image_of_mem _ hsX
          rw [heq] at hmem
          obtain h | h := hX'.eq_or_eq hP' hcc hc hc' hL'F hflip (b := s'.2) hmem
          exacts [absurd h hd, absurd h hd']
        · refine absurd ?_ (hnew s.2 hb hb')
          show sideVerts vert (s.1, s.2) ∈ t.tris e o
          rw [Prod.mk.eta, heq, ← mem_coe, ← hX'.image_eq]
          exact Set.mem_image_of_mem _ hsX'
        · exact hR.1
      obtain ⟨hlater, hexposed, hend⟩ :=
        ih hrest' (hr.leaves_eq ▸ ht) hY hY' hsame.2 hmid hR.2
      refine ⟨⟨fun b b' heq => ?_, hlater⟩, fun s hsX s' hsX' heq => ?_, hend⟩
      by_cases hb : nb (L, b) ∈ X
      · refine .inl (hstart _ hb _ ?_ (by rw [hP.verts_nb, hP'.verts_nb]; exact heq))
        have hmem : sideVerts vert' (L', b') ∈ t.tris e o := heq ▸ hX.mem_of_nb_mem hP hb
        obtain rfl | rfl := hX'.eq_or_eq hP' hcc hc hc' hL'F hflip hmem <;> assumption
      · have hne : b ≠ a ∧ b ≠ a' := ⟨fun h => hb (h ▸ hs), fun h => hb (h ▸ hs')⟩
        have hb'X : (L', b') ∈ nextSides nb' X' L' c c' := by
          refine .inr ⟨rfl, ?_, ?_⟩ <;> rintro rfl <;>
            exact hnew b hne.1 hne.2 (heq ▸ hX'.mem_of_nb_mem hP' ‹_›)
        have hbX : (L, b) ∈ nextSides nb X L a a' := .inr ⟨rfl, hne⟩
        exact hexposed _ hbX _ hb'X heq
      · have hA : sideVerts vert s ∈ t.tris e o := by
          rw [← mem_coe, ← hX.image_eq]
          exact Set.mem_image_of_mem _ hsX
        by_cases hsub : sideVerts vert s ⊆ tetVerts vert L
        · -- both sides lie under the lifts laid now
          have h3 := card_sideVerts (s := s) (hP.injective s.1)
          obtain ⟨d, hd⟩ := (mem_powersetCard_tetVerts (hP.injective L)).1
            (mem_powersetCard.2 ⟨hsub, h3⟩)
          obtain ⟨d', hd'⟩ := (mem_powersetCard_tetVerts (hP'.injective L')).1
            (mem_powersetCard.2 ⟨hsame.1 ▸ hsub, h3⟩)
          have hs₁ : s = nb (L, d) := by
            obtain rfl | rfl := hX.eq_or_eq hP haa hs hs' hLF hflip (b := d) (hd ▸ hA)
            · exact hX.injOn hsX hs (by rw [hP.verts_nb, hd])
            · exact hX.injOn hsX hs' (by rw [hP.verts_nb, hd])
          have hs₂ : s' = nb' (L', d') := by
            obtain rfl | rfl := hX'.eq_or_eq hP' hcc hc hc' hL'F hflip (b := d') (hd' ▸ hA)
            · exact hX'.injOn hsX' hc (by rw [hP'.verts_nb, hd', heq])
            · exact hX'.injOn hsX' hc' (by rw [hP'.verts_nb, hd', heq])
          exact .inl (by rw [hs₁, hs₂, hP.nb_nb, hP'.nb_nb]; exact hR.1)
        · have key : ∀ d, sideVerts vert (L, d) ≠ sideVerts vert s := fun d hd =>
            hsub (hd ▸ image_subset_image (erase_subset _ _))
          have key' : ∀ d, sideVerts vert' (L', d) ≠ sideVerts vert s := fun d hd =>
            hsub (hsame.1 ▸ hd ▸ image_subset_image (erase_subset _ _))
          refine hexposed s (.inl ⟨hsX, ?_⟩) s' (.inl ⟨hsX', ?_⟩) heq
          · rintro (rfl | rfl)
            exacts [key a (hP.verts_nb _).symm, key a' (hP.verts_nb _).symm]
          · rintro (rfl | rfl)
            exacts [key' c ((hP'.verts_nb _).symm.trans heq.symm),
              key' c' ((hP'.verts_nb _).symm.trans heq.symm)]

end SpineCalculus.PolygonFlips

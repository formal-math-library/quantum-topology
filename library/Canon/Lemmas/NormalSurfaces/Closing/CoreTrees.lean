/-
The classes of tetrahedra in a closed growth and the trees of their cores.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Bodies
import Mathlib.Data.Finset.Card

/-!
# Classes of tetrahedra and trees of cores

When all edges are in the set, the corners of a tetrahedron are at one class of vertices, and so
are glued tetrahedra.  Each class fills a piece of the space that is open and closed.  If the
faces left uncut join each class and are only `2 (n - c)` slots for `n` tetrahedra in `c` classes,
the tetrahedra can be listed so that each meets the earlier ones at most in one such face.

## Main definitions and results

* `NormalSurfaces.tetClass`, `NormalSurfaces.classPiece`: the classes and their pieces.
* `NormalSurfaces.induction_of_coreTrees`: induction along such a list.

This file contains lemmas and auxiliary definitions only.
-/

open Set TetrahedralGluing

namespace NormalSurfaces

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (K : Set g.EndPair)

/-- The class of vertices of a tetrahedron, read at its first corner. -/
def tetClass (t : Fin n) : Quotient (connectSetoid g K) :=
  Quotient.mk _ ⟨g.endPair (t, 0, 0), rfl⟩

/-- The part of the space filled by the tetrahedra of a class. -/
def classPiece (c : Quotient (connectSetoid g K)) : Set g.space :=
  glueImage g {q | tetClass g K q.1 = c}

variable {g K}

/-- All corners of a tetrahedron are at its class. -/
theorem mk_corner_eq_tetClass (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K) (t : Fin n)
    (a : Fin 4) :
    Quotient.mk (connectSetoid g K) ⟨g.endPair (t, a, a), rfl⟩ = tetClass g K t := by
  refine Quotient.sound ?_
  rcases eq_or_ne a 0 with rfl | h
  · exact .refl _
  · exact .rel _ _ ⟨_, hK t a 0 h, rfl, rfl⟩

/-- Glued tetrahedra are in one class. -/
theorem tetClass_partner (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K) (f : Fin n × Fin 4) :
    tetClass g K (g.partner f).1 = tetClass g K f.1 := by
  obtain ⟨b, hb⟩ := exists_ne f.2
  rw [← mk_corner_eq_tetClass hK f.1 b, ← mk_corner_eq_tetClass hK _ (g.vertexMap f b)]
  exact congrArg _ (Subtype.ext (g.endPair_map (t := f.1) (a := f.2) hb.symm hb.symm))

/-- Every class has a tetrahedron. -/
theorem surjective_tetClass (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K) :
    Function.Surjective (tetClass g K) := fun c => by
  induction c using Quotient.inductionOn with
  | h v =>
    obtain ⟨⟨t, i, j⟩, hx⟩ := g.exists_endPair v.1
    refine ⟨t, (mk_corner_eq_tetClass hK t i).symm.trans (congrArg _ (Subtype.ext ?_))⟩
    show g.tail (g.endPair (t, i, j)) = v.1
    rw [hx]
    exact v.2

/-- Glued points share the pieces. -/
theorem mk_mem_classPiece_iff (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K)
    {c : Quotient (connectSetoid g K)} {q : Σ _ : Fin n, stdSimplex ℝ (Fin 4)} :
    Quot.mk g.Glued q ∈ classPiece g K c ↔ tetClass g K q.1 = c := by
  refine mk_mem_glueImage_iff g fun p hp q h => ?_
  obtain ⟨a, -, hq, -, -⟩ := exists_face_of_glued g h
  show tetClass g K q.1 = c
  rw [← hq, tetClass_partner hK]
  exact hp

/-- A piece is closed. -/
theorem isClosed_classPiece (c : Quotient (connectSetoid g K)) : IsClosed (classPiece g K c) :=
  isClosed_glueImage g (isClosed_sigma_iff.2 fun t => isClosed_const (p := tetClass g K t = c))

/-- A piece is open. -/
theorem isOpen_classPiece (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K)
    (c : Quotient (connectSetoid g K)) : IsOpen (classPiece g K c) := by
  have h : classPiece g K c = (⋃ d : {d // d ≠ c}, classPiece g K d.1)ᶜ := by
    ext z
    obtain ⟨q, rfl⟩ := Quot.exists_rep z
    simp only [mem_compl_iff, mem_iUnion, mk_mem_classPiece_iff hK, Subtype.exists, exists_prop,
      not_exists, not_and]
    exact ⟨fun h d hd e => hd (e.symm.trans h), fun h => by_contra fun e => h _ e rfl⟩
  rw [h]
  exact (isClosed_iUnion_of_finite fun d : {d // d ≠ c} => isClosed_classPiece d.1).isOpen_compl

variable (g) in
/-- The uncut slots inside a set of tetrahedra. -/
def innerSlots (F : Finset (Fin n × Fin 4)) (S : Finset (Fin n)) : Finset (Fin n × Fin 4) :=
  Finset.univ.filter fun f => f ∉ F ∧ f.1 ∈ S ∧ (g.partner f).1 ∈ S

/-- Membership in the inner slots. -/
theorem mem_innerSlots {F : Finset (Fin n × Fin 4)} {S : Finset (Fin n)} {f : Fin n × Fin 4} :
    f ∈ innerSlots g F S ↔ f ∉ F ∧ f.1 ∈ S ∧ (g.partner f).1 ∈ S := by
  simp [innerSlots]

variable {F : Finset (Fin n × Fin 4)}

/-- Uncut slots towards a new tetrahedron are new inner slots, two a face. -/
theorem card_innerSlots_insert (hF : ∀ f ∈ F, g.partner f ∈ F) {S : Finset (Fin n)} {t : Fin n}
    (ht : t ∉ S) (A : Finset (Fin 4))
    (hA : ∀ a ∈ A, (t, a) ∉ F ∧ (g.partner (t, a)).1 ∈ S) :
    (innerSlots g F S).card + 2 * A.card ≤ (innerSlots g F (insert t S)).card := by
  classical
  have hT : ((A.map ⟨fun a => (t, a), Prod.mk_right_injective t⟩) ∪
      (A.map ⟨fun a => (t, a), Prod.mk_right_injective t⟩).image g.partner) ∪ innerSlots g F S ⊆
      innerSlots g F (insert t S) := by
    intro f hf
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk,
      mem_innerSlots] at hf
    rw [mem_innerSlots, Finset.mem_insert, Finset.mem_insert]
    rcases hf with (⟨a, ha, rfl⟩ | ⟨_, ⟨a, ha, rfl⟩, rfl⟩) | ⟨h1, h2, h3⟩
    · exact ⟨(hA a ha).1, .inl rfl, .inr (hA a ha).2⟩
    · refine ⟨fun h => (hA a ha).1 (g.partner_partner (t, a) ▸ hF _ h), .inr (hA a ha).2, ?_⟩
      rw [g.partner_partner]
      exact .inl rfl
    · exact ⟨h1, .inr h2, .inr h3⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hT)
  have hinv : Function.Injective g.partner := fun f f' e => by
    rw [← g.partner_partner f, e, g.partner_partner]
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_image_of_injective _ hinv, Finset.card_map]
  · omega
  · refine Finset.disjoint_left.2 fun f hf hf' => ?_
    simp only [Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk] at hf hf'
    obtain ⟨a, -, rfl⟩ := hf
    obtain ⟨_, ⟨b, hb, rfl⟩, e⟩ := hf'
    exact ht (by rw [← show (g.partner (t, b)).1 = t from congrArg Prod.fst e]; exact (hA b hb).2)
  · refine Finset.disjoint_left.2 fun f hf hf' => ?_
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_image, Function.Embedding.coeFn_mk]
      at hf
    obtain ⟨-, h2, h3⟩ := mem_innerSlots.1 hf'
    rcases hf with ⟨a, -, rfl⟩ | ⟨_, ⟨a, -, rfl⟩, rfl⟩
    · exact ht h2
    · rw [g.partner_partner] at h3
      exact ht h3

open scoped Classical in
/-- The inner slots of a set and twice its classes. -/
noncomputable def coreWeight (g : TetrahedralGluing (Fin n)) (K : Set g.EndPair)
    (F : Finset (Fin n × Fin 4)) (S : Finset (Fin n)) : ℕ :=
  (innerSlots g F S).card + 2 * (S.image (tetClass g K)).card

/-- **Induction along the trees of cores.** -/
theorem induction_of_coreTrees (hK : ∀ t i j, i ≠ j → g.endPair (t, i, j) ∈ K)
    (hF : ∀ f ∈ F, g.partner f ∈ F) (hcount : F.card = 2 * n + 2 * vertexClassCount g K)
    (hconn : ∀ D : Set (Fin n), (∀ f : Fin n × Fin 4, f.1 ∈ D → f ∉ F → (g.partner f).1 ∈ D) →
      ∀ t ∈ D, ∀ u, tetClass g K u = tetClass g K t → u ∈ D)
    {P : Finset (Fin n) → Prop} (h0 : P ∅)
    (hstep : ∀ S t, t ∉ S → (∀ a, (t, a) ∉ F → (g.partner (t, a)).1 ≠ t) →
      (∀ a b, (t, a) ∉ F → (g.partner (t, a)).1 ∈ S → (t, b) ∉ F → (g.partner (t, b)).1 ∈ S →
        a = b) → P S → P (insert t S)) :
    P Finset.univ := by
  classical
  -- a tetrahedron can always be added at the price of two
  have grow : ∀ S : Finset (Fin n), S ≠ Finset.univ →
      ∃ t ∉ S, coreWeight g K F S + 2 ≤ coreWeight g K F (insert t S) := by
    intro S hS
    by_cases h : ∀ f : Fin n × Fin 4, f.1 ∈ S → f ∉ F → (g.partner f).1 ∈ S
    · obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
        by_contra hall
        push Not at hall
        exact hS (Finset.eq_univ_of_forall hall)
      refine ⟨t, ht, ?_⟩
      have hnew : tetClass g K t ∉ S.image (tetClass g K) := fun hm => by
        obtain ⟨u, hu, e⟩ := Finset.mem_image.1 hm
        exact ht (hconn (S : Set (Fin n)) h u hu t e.symm)
      have hle := card_innerSlots_insert (g := g) hF ht ∅ (by simp)
      rw [coreWeight, coreWeight, Finset.image_insert, Finset.card_insert_of_notMem hnew]
      simp only [Finset.card_empty] at hle
      omega
    · push Not at h
      obtain ⟨f, hfS, hfF, hf⟩ := h
      refine ⟨_, hf, ?_⟩
      have hle := card_innerSlots_insert (g := g) hF hf {(g.partner f).2} (fun a ha => by
        rw [Finset.mem_singleton.1 ha, Prod.mk.eta, g.partner_partner]
        exact ⟨fun h => hfF (g.partner_partner f ▸ hF _ h), hfS⟩)
      have himg := Finset.card_le_card (Finset.image_subset_image (f := tetClass g K)
        (Finset.subset_insert (g.partner f).1 S))
      rw [Finset.card_singleton] at hle
      rw [coreWeight, coreWeight]
      omega
  -- so no set weighs more than twice its size
  have hall : coreWeight g K F Finset.univ = 2 * n := by
    have h1 : innerSlots g F Finset.univ = Fᶜ := by
      ext f
      simp [mem_innerSlots]
    have : Fintype (Quotient (connectSetoid g K)) := Fintype.ofFinite _
    rw [coreWeight, h1, Finset.card_compl, Finset.image_univ_of_surjective (surjective_tetClass hK),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcount,
      vertexClassCount, Nat.card_eq_fintype_card]
    have hle : F.card ≤ n * 4 := by
      simpa [Fintype.card_prod] using Finset.card_le_univ F
    rw [hcount, vertexClassCount, Nat.card_eq_fintype_card] at hle
    omega
  have upper : ∀ k, ∀ S : Finset (Fin n), n - S.card = k → coreWeight g K F S ≤ 2 * S.card := by
    intro k
    induction k with
    | zero =>
      intro S hS
      have hn : S.card ≤ n := by simpa using Finset.card_le_univ S
      obtain rfl : S = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
      rw [hall, Finset.card_univ, Fintype.card_fin]
    | succ k ih =>
      intro S hS
      obtain ⟨t, ht, hw⟩ := grow S fun e => by simp [e] at hS
      have := ih (insert t S) (by rw [Finset.card_insert_of_notMem ht]; omega)
      rw [Finset.card_insert_of_notMem ht] at this
      omega
  -- so there are no loops and no circles
  suffices key : ∀ k, ∀ S : Finset (Fin n), n - S.card = k →
      2 * S.card ≤ coreWeight g K F S → P S → P Finset.univ from key n ∅ (by simp) (by simp) h0
  intro k
  induction k with
  | zero =>
    intro S hS _ hP
    have hn : S.card ≤ n := by simpa using Finset.card_le_univ S
    obtain rfl : S = Finset.univ := Finset.eq_univ_of_card _ (by simp; omega)
    exact hP
  | succ k ih =>
    intro S hS hw hP
    obtain ⟨t, ht, hw'⟩ := grow S fun e => by simp [e] at hS
    have hup := upper _ (insert t S) rfl
    rw [Finset.card_insert_of_notMem ht] at hup
    refine ih (insert t S) (by rw [Finset.card_insert_of_notMem ht]; omega)
      (by rw [Finset.card_insert_of_notMem ht]; omega) (hstep S t ht (fun a ha e => ?_) ?_ hP)
    · have h1 := upper _ {t} rfl
      rw [coreWeight, Finset.image_singleton, Finset.card_singleton, Finset.card_singleton] at h1
      have h2 : (t, a) ∈ innerSlots g F {t} := mem_innerSlots.2 ⟨ha, by simp, by simp [e]⟩
      have := Finset.card_pos.2 ⟨_, h2⟩
      omega
    · intro a b ha haS hb hbS
      by_contra hab
      have hle := card_innerSlots_insert (g := g) hF ht {a, b} (fun c hc => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        exacts [⟨ha, haS⟩, ⟨hb, hbS⟩])
      have himg := Finset.card_le_card (Finset.image_subset_image (f := tetClass g K)
        (Finset.subset_insert t S))
      rw [Finset.card_pair hab] at hle
      have hw2 := upper _ S rfl
      rw [coreWeight] at hw hw2 hup
      omega

end NormalSurfaces

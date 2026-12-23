import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebRing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses

/-!
# Flags in the strands of a web

An index is split off the strands of a web until all of them have the colour one. Every step is a
map of webs. This file contains these maps, and the combinatorics of the exponents of the monomials
in the classes of the indices that are split off.

## Main definitions

* `WebsterWilliamson.Web.Hom.IsFlag`: maps from a web in which all strands have the colour one.
* `WebsterWilliamson.Web.Hom.IsSplit`: maps of webs that split off one index.
* `WebsterWilliamson.Web.splitOff W x p`: the web in which the index `p` is split off.

## Main results

* `WebsterWilliamson.Web.sum_exponents`: the exponents for the two webs.
-/

open MvPolynomial

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ}

section SplitBlocks

variable (b : Fin N → Fin N) (p : Fin N)

/-- The blocks of a partition, one of which loses the index `p`. -/
def splitSetoid : Setoid (Fin N) where
  r i j := i = j ∨ i ≠ p ∧ j ≠ p ∧ b i = b j
  iseqv :=
    { refl _ := .inl rfl
      symm := by
        rintro i j (rfl | ⟨hi, hj, h⟩)
        exacts [.inl rfl, .inr ⟨hj, hi, h.symm⟩]
      trans := by
        rintro i j l (rfl | ⟨hi, hj, h⟩) (rfl | ⟨_, hl, h'⟩)
        exacts [.inl rfl, .inr ⟨‹_›, hl, h'⟩, .inr ⟨hi, hj, h⟩, .inr ⟨hi, hl, h.trans h'⟩] }

/-- The partition in which the index `p` is split off its block. -/
def splitBlocks (i : Fin N) : Fin N :=
  (Quotient.mk (splitSetoid b p) i).out

theorem splitBlocks_eq_iff {i j : Fin N} :
    splitBlocks b p i = splitBlocks b p j ↔ i = j ∨ i ≠ p ∧ j ≠ p ∧ b i = b j :=
  Quotient.out_inj.trans Quotient.eq

end SplitBlocks

/-- Partitions with the same blocks have the same block diagonal matrices. -/
theorem blockSubgroup.bijective_inclusion {b c : Fin N → Fin N} {A : Type*} [CommRing A]
    (h : ∀ p q, b p = b q → c p = c q) (h' : ∀ p q, c p = c q → b p = b q) :
    Function.Bijective (inclusion A h) :=
  ⟨Subgroup.inclusion_injective _,
    fun g ↦ ⟨⟨g.1, fun p q hpq ↦ g.2 p q fun hc ↦ hpq (h' p q hc)⟩, rfl⟩⟩

namespace Web

/-- A map to a web with the same vertices, edges and partitions is an equivalence. -/
theorem Hom.isEquivalence_map_of_bijective {W W' : Web N} (k : Type) [CommRing k] (f : W'.Hom W)
    (hv : Function.Bijective f.vertex) (he : Function.Bijective f.edge)
    (hv' : ∀ a i j, W.vertex a i = W.vertex a j →
      W'.vertex (f.vertex a) i = W'.vertex (f.vertex a) j)
    (he' : ∀ x i j, W.edge x i = W.edge x j → W'.edge (f.edge x) i = W'.edge (f.edge x) j) :
    (f.map k).IsEquivalence := by
  have key {κ κ' : Type} {f : κ → κ'} (hf : Function.Bijective f) {b : κ' → Fin N → Fin N}
      {c : κ → Fin N → Fin N} (h : ∀ a p q, b (f a) p = b (f a) q → c a p = c a q)
      (h' : ∀ a p q, c a p = c a q → b (f a) p = b (f a) q) (A : Type) [CommRing A] :
      Function.Bijective fun (g : ∀ a, blockSubgroup (b a) A) a ↦
        blockSubgroup.inclusion A (h a) (g (f a)) := by
    refine ⟨fun g g' hg ↦ funext fun a ↦ ?_, fun g ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := hf.2 a
      exact (blockSubgroup.bijective_inclusion (h a) (h' a)).1 (congrFun hg a)
    · choose g' hg' using fun a ↦ (blockSubgroup.bijective_inclusion (h a) (h' a)).2 (g a)
      refine ⟨Equiv.piCongrLeft (fun a ↦ blockSubgroup (b a) A) (.ofBijective f hf) g',
        funext fun a ↦ .trans (congrArg _ ?_) (hg' a)⟩
      exact Equiv.piCongrLeft_apply_apply (fun a ↦ blockSubgroup (b a) A) (.ofBijective f hf) g' a
  exact .of_bijective (fun A _ _ ↦ key hv f.vertex_eq hv' A) fun A _ _ ↦ key he f.edge_eq he' A

variable {k : Type} [CommRing k] {W W' W'' : Web N}

/-- The composite of two maps of webs. -/
def Hom.comp (g : W'.Hom W'') (f : W.Hom W') : W.Hom W'' where
  vertex a := f.vertex (g.vertex a)
  edge x := f.edge (g.edge x)
  left_vertex a := (f.left_vertex _).trans (congrArg f.edge (g.left_vertex a))
  right_vertex a := (f.right_vertex _).trans (congrArg f.edge (g.right_vertex a))
  vertex_eq a i j h := g.vertex_eq a i j (f.vertex_eq _ i j h)
  edge_eq x i j h := g.edge_eq x i j (f.edge_eq _ i j h)

theorem Hom.map_comp (g : W'.Hom W'') (f : W.Hom W') :
    (g.map k).comp (f.map k) = (g.comp f).map k := rfl

/-- A map from a web with the same vertices and edges in which all strands have the colour one. -/
structure Hom.IsFlag (f : W'.Hom W) : Prop where
  bijective_vertex : Function.Bijective f.vertex
  bijective_edge : Function.Bijective f.edge
  vertex_eq (a : W.Vertex) (i j : Fin N) :
    W.vertex a i = W.vertex a j → W'.vertex (f.vertex a) i = W'.vertex (f.vertex a) j
  injective_edge (x : W.Edge) : Function.Injective (W'.edge (f.edge x))

namespace Hom.IsFlag

variable {f : W'.Hom W} (hf : f.IsFlag)

include hf

theorem isSmooth : (f.map k).IsSmooth :=
  f.isSmooth_map k hf.bijective_vertex.1 hf.vertex_eq

/-- The characters of the strands. -/
def coordinate (s : W.Edge × Fin N) : QuotientStack.Character (W'.stack k) :=
  W'.strandCharacter k (f.edge s.1) s.2 fun _ h ↦ hf.injective_edge _ h

end Hom.IsFlag

/-- A map of webs splits the index `p` off its strand on the edge `x`, if the webs have the same
vertices and the same edges, and the same partitions otherwise. -/
structure Hom.IsSplit (f : W'.Hom W) (x : W.Edge) (p : Fin N) : Prop where
  bijective_vertex : Function.Bijective f.vertex
  bijective_edge : Function.Bijective f.edge
  vertex_eq (a : W.Vertex) (i j : Fin N) :
    W.vertex a i = W.vertex a j → W'.vertex (f.vertex a) i = W'.vertex (f.vertex a) j
  edge_eq {y : W.Edge} (hy : y ≠ x) (i j : Fin N) :
    W.edge y i = W.edge y j → W'.edge (f.edge y) i = W'.edge (f.edge y) j
  edge_eq_iff (i j : Fin N) : W'.edge (f.edge x) i = W'.edge (f.edge x) j ↔
    i = j ∨ i ≠ p ∧ j ≠ p ∧ W.edge x i = W.edge x j

theorem Hom.IsSplit.isSmooth {f : W'.Hom W} {x : W.Edge} {p : Fin N}
    (h : f.IsSplit x p) : (f.map k).IsSmooth :=
  f.isSmooth_map k h.bijective_vertex.1 h.vertex_eq

/-- The character of the index that is split off. -/
def Hom.IsSplit.character {f : W'.Hom W} {x : W.Edge} {p : Fin N}
    (h : f.IsSplit x p) : QuotientStack.Character (W'.stack k) :=
  W'.strandCharacter k (f.edge x) p fun i hi ↦
    ((h.edge_eq_iff i p).1 hi).resolve_right fun h' ↦ h'.2.1 rfl

section SplitOff

variable (W) (x : W.Edge) (p : Fin N)

open scoped Classical in
/-- The partitions of the edges after the index `p` is split off its strand on the edge `x`. -/
def splitEdge : W.Edge → Fin N → Fin N :=
  Function.update W.edge x (splitBlocks (W.edge x) p)

theorem splitEdge_self_eq_iff {i j : Fin N} : W.splitEdge x p x i = W.splitEdge x p x j ↔
    i = j ∨ i ≠ p ∧ j ≠ p ∧ W.edge x i = W.edge x j := by
  classical
  rw [splitEdge, Function.update_self, splitBlocks_eq_iff]

theorem splitEdge_of_ne {y : W.Edge} (hy : y ≠ x) : W.splitEdge x p y = W.edge y := by
  classical
  rw [splitEdge, Function.update_of_ne hy]

theorem edge_eq_of_splitEdge {y : W.Edge} {i j : Fin N}
    (h : W.splitEdge x p y i = W.splitEdge x p y j) : W.edge y i = W.edge y j := by
  obtain rfl | hy := eq_or_ne y x
  · obtain rfl | h := (W.splitEdge_self_eq_iff _ p).1 h
    exacts [rfl, h.2.2]
  · rwa [W.splitEdge_of_ne x p hy] at h

/-- The index `p` is split off its strand on the edge `x`. -/
def splitOff : Web N where
  Vertex := W.Vertex
  Edge := W.Edge
  left := W.left
  right := W.right
  vertex := W.vertex
  edge := W.splitEdge x p
  vertex_eq_of_left a i j h := W.vertex_eq_of_left a i j (W.edge_eq_of_splitEdge x p h)
  vertex_eq_of_right a i j h := W.vertex_eq_of_right a i j (W.edge_eq_of_splitEdge x p h)

instance [h : Finite W.Vertex] : Finite (W.splitOff x p).Vertex := h

instance [h : Fintype W.Edge] : Fintype (W.splitOff x p).Edge := h

/-- The map from the web in which an index is split off. -/
def fromSplitOff : (W.splitOff x p).Hom W where
  vertex := id
  edge := id
  left_vertex _ := rfl
  right_vertex _ := rfl
  vertex_eq _ _ _ := id
  edge_eq _ _ _ := W.edge_eq_of_splitEdge x p

theorem isSplit_fromSplitOff : (W.fromSplitOff x p).IsSplit x p where
  bijective_vertex := Function.bijective_id
  bijective_edge := Function.bijective_id
  vertex_eq _ _ _ := id
  edge_eq hy _ _ h :=
    congr($(W.splitEdge_of_ne x p hy) _).trans (h.trans congr($(W.splitEdge_of_ne x p hy) _).symm)
  edge_eq_iff _ _ := W.splitEdge_self_eq_iff x p

variable {W} in
/-- A web in which all strands have the colour one maps to the web in which an index is split
off. -/
def Hom.toSplitOff {f : W'.Hom W} (hf : f.IsFlag) : W'.Hom (W.splitOff x p) where
  vertex := f.vertex
  edge := f.edge
  left_vertex := f.left_vertex
  right_vertex := f.right_vertex
  vertex_eq := f.vertex_eq
  edge_eq y _ _ h := congrArg (W.splitEdge x p y) (hf.injective_edge y h)

variable {W} in
theorem Hom.fromSplitOff_comp_toSplitOff {f : W'.Hom W} (hf : f.IsFlag) :
    (W.fromSplitOff x p).comp (Hom.toSplitOff x p hf) = f := rfl

variable {W} in
theorem Hom.IsFlag.splitOff {f : W'.Hom W} (hf : f.IsFlag) : (Hom.toSplitOff x p hf).IsFlag where
  bijective_vertex := hf.bijective_vertex
  bijective_edge := hf.bijective_edge
  vertex_eq := hf.vertex_eq
  injective_edge := hf.injective_edge

variable {W x p} (hp : ∀ i, W.edge x i = W.edge x p → i ≤ p)

include hp

theorem card_strand :
    (Finset.univ.filter fun i ↦ W.edge x i = W.edge x p).card = W.earlier (x, p) + 1 := by
  rw [earlier, ← Finset.card_insert_of_notMem (a := p) (by simp)]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  refine ⟨fun h ↦ (hp i h).eq_or_lt.imp_right fun h' ↦ ⟨h', h⟩, ?_⟩
  rintro (rfl | h)
  exacts [rfl, h.2]

theorem earlier_splitOff [DecidableEq W.Edge] :
    (W.splitOff x p).earlier = Function.update W.earlier (x, p) 0 := by
  refine funext fun (s : W.Edge × Fin N) ↦ ?_
  obtain ⟨y, i⟩ := s
  obtain h | h := eq_or_ne (y, i) (x, p)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rw [Function.update_self]
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun j _ hj ↦ ?_)
    obtain h' | h' := (W.splitEdge_self_eq_iff _ _).1 hj.2
    exacts [hj.1.ne h', h'.2.1 rfl]
  · rw [Function.update_of_ne h]
    refine congrArg Finset.card (Finset.filter_congr fun j _ ↦ and_congr_right fun hj ↦
      ⟨W.edge_eq_of_splitEdge x p, fun hij ↦ ?_⟩)
    obtain rfl | hy := eq_or_ne y x
    · have hi : i ≠ p := fun hi ↦ h (Prod.ext rfl hi)
      refine (W.splitEdge_self_eq_iff _ _).2 (.inr ⟨?_, hi, hij⟩)
      rintro rfl
      exact hj.not_ge (hp i hij.symm)
    · exact congr($(W.splitEdge_of_ne x p hy) j).trans
        (hij.trans congr($(W.splitEdge_of_ne x p hy) i).symm)

variable [Fintype W.Edge] [DecidableEq W.Edge]

theorem mem_exponents_splitOff {e : W.Edge × Fin N → ℕ} :
    e ∈ (W.splitOff x p).exponents ↔ e ≤ Function.update W.earlier (x, p) 0 := by
  rw [← earlier_splitOff hp]
  exact (W.splitOff x p).mem_exponents

theorem apply_eq_zero {e : W.Edge × Fin N → ℕ} (he : e ∈ (W.splitOff x p).exponents) :
    e (x, p) = 0 :=
  Nat.eq_zero_of_le_zero (((mem_exponents_splitOff hp).1 he _).trans_eq (Function.update_self ..))

theorem update_mem_exponents {e : W.Edge × Fin N → ℕ} (he : e ∈ W.exponents) :
    Function.update e (x, p) 0 ∈ (W.splitOff x p).exponents :=
  (mem_exponents_splitOff hp).2 (update_le_update_iff.2
    ⟨le_rfl, fun _ _ ↦ W.mem_exponents.1 he _⟩)

theorem sum_exponents {M : Type*} [AddCommMonoid M] (f : (W.Edge × Fin N → ℕ) → M) :
    ∑ e ∈ W.exponents, f e = ∑ e ∈ (W.splitOff x p).exponents,
      ∑ i ∈ Finset.range (W.earlier (x, p) + 1), f (Function.update e (x, p) i) := by
  rw [← Finset.sum_product']
  let F (e : W.Edge × Fin N → ℕ) : (W.Edge × Fin N → ℕ) × ℕ :=
    (Function.update e (x, p) 0, e (x, p))
  let F' (q : (W.Edge × Fin N → ℕ) × ℕ) : W.Edge × Fin N → ℕ := Function.update q.1 (x, p) q.2
  refine Finset.sum_nbij' F F' (fun e he ↦ ?_) (fun q hq ↦ ?_) (fun e _ ↦ ?_) (fun q hq ↦ ?_)
    fun e _ ↦ ?_
  · exact Finset.mem_product.2 ⟨update_mem_exponents hp he,
      Finset.mem_range_succ_iff.2 (W.mem_exponents.1 he _)⟩
  · obtain ⟨h₁, h₂⟩ := Finset.mem_product.1 hq
    rw [Web.mem_exponents, ← Function.update_eq_self (x, p) W.earlier]
    exact update_le_update_iff.2 ⟨Finset.mem_range_succ_iff.1 h₂, fun s hs ↦
      ((mem_exponents_splitOff hp).1 h₁ s).trans_eq (Function.update_of_ne hs ..)⟩
  · exact (Function.update_idem ..).trans (Function.update_eq_self _ _)
  · refine Prod.ext ?_ (Function.update_self ..)
    exact (Function.update_idem ..).trans (Function.update_eq_self_iff.2
      (apply_eq_zero hp (Finset.mem_product.1 hq).1).symm)
  · exact congrArg f ((Function.update_idem ..).trans (Function.update_eq_self _ _)).symm

end SplitOff

end Web

end WebsterWilliamson

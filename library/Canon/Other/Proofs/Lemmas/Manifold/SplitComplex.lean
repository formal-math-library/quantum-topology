import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Parts of an oriented singular manifold

If every face lies inside or outside a set of vertices, then the faces inside form an oriented
singular manifold, and the simplices are those of the part and of its complement.

## Main definitions

* `OrientedSingularManifold.part`: the part on the image of an embedding of vertices.

## Main results

* `OrderedSimplicialComplex.mapSimplex_sum_bijective`: the simplices of two complementary parts
  are those of the whole.
-/

open Set

namespace Canon

universe u u'

variable {V : Type u} [DecidableEq V] {W : Type u'} [DecidableEq W]

namespace OrderedSimplicialComplex

/-- A set of vertices splits a complex when every face that meets it lies inside it. -/
def IsSplitBy (K : OrderedSimplicialComplex V) (A : Set V) : Prop :=
  ∀ s ∈ K.faces, ∀ a ∈ s, ∀ b ∈ s, a ∈ A → b ∈ A

variable {K : OrderedSimplicialComplex V}

theorem IsSplitBy.compl {A : Set V} (h : K.IsSplitBy A) : K.IsSplitBy Aᶜ :=
  fun s hs a ha b hb hna hbA => hna (h s hs b hb a ha hbA)

variable (K) in
/-- The faces with all vertices in the image of an embedding, on the source of the embedding. -/
def pullback (e : W ↪ V) : OrderedSimplicialComplex W where
  faces := {s | s.map e ∈ K.faces}
  isRelLowerSet_faces := fun s hs => by
    refine ⟨Finset.map_nonempty.1 (K.isRelLowerSet_faces hs).1, fun t ht hne => ?_⟩
    exact (K.isRelLowerSet_faces hs).2 (Finset.map_subset_map.2 ht) (hne.map)
  singleton_mem w := by simpa using K.singleton_mem (e w)
  rel a b := K.rel (e a) (e b)
  mem_of_rel {a b} h := by simpa [Finset.map_insert] using K.mem_of_rel h
  rel_irrefl _ := K.rel_irrefl _
  rel_trans {s} hs u hu v hv w hw := K.rel_trans hs (e u) (Finset.mem_map_of_mem e hu) (e v)
    (Finset.mem_map_of_mem e hv) (e w) (Finset.mem_map_of_mem e hw)
  rel_or_rel {s} hs v hv w hw hne := K.rel_or_rel hs (e v) (Finset.mem_map_of_mem e hv) (e w)
    (Finset.mem_map_of_mem e hw) fun h => hne (e.injective h)

theorem map_image (e : W ↪ V) {n : ℕ} (g : Fin (n + 1) → W) :
    (Finset.univ.image g).map e = Finset.univ.image (e ∘ g) := by
  rw [Finset.map_eq_image, Finset.image_image]

/-- A simplex of the part as one of the whole. -/
def mapSimplex (e : W ↪ V) {n : ℕ} (t : (K.pullback e).Simplex n) : K.Simplex n :=
  ⟨e ∘ t.1, t.2.1, map_image e t.1 ▸ t.2.2⟩

theorem mapSimplex_face (e : W ↪ V) {n : ℕ} (t : (K.pullback e).Simplex (n + 1))
    (i : Fin (n + 2)) : mapSimplex e (t.face i) = (mapSimplex e t).face i :=
  rfl

theorem mapSimplex_injective (e : W ↪ V) (n : ℕ) :
    Function.Injective (mapSimplex (K := K) e (n := n)) := fun _ _ h =>
  Subtype.ext (e.injective.comp_left (congrArg Subtype.val h))

theorem exists_mapSimplex_eq {e : W ↪ V} (h : K.IsSplitBy (range e)) {n : ℕ} (s : K.Simplex n)
    (h0 : s.1 0 ∈ range e) : ∃ t, mapSimplex e t = s := by
  choose g hg using fun i => h _ s.2.2 (s.1 0) (Finset.mem_image_of_mem _ (Finset.mem_univ 0))
    (s.1 i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) h0
  have he : e ∘ g = s.1 := funext hg
  refine ⟨⟨g, fun i j hij => ?_, ?_⟩, Subtype.ext he⟩
  · show K.rel (e (g i)) (e (g j))
    rw [hg, hg]
    exact s.2.1 i j hij
  · show (Finset.univ.image g).map e ∈ K.faces
    rw [map_image, he]
    exact s.2.2

/-- The simplices of two complementary parts are those of the whole. -/
theorem mapSimplex_sum_bijective {W' : Type*} [DecidableEq W'] {e : W ↪ V} {e' : W' ↪ V}
    (h : K.IsSplitBy (range e)) (hc : range e' = (range e)ᶜ) (n : ℕ) :
    Function.Bijective (Sum.elim (mapSimplex (K := K) e (n := n)) (mapSimplex (K := K) e')) := by
  refine ⟨(mapSimplex_injective e n).sumElim (mapSimplex_injective e' n) fun t t' heq => ?_,
    fun s => ?_⟩
  · exact hc.le ⟨t'.1 0, rfl⟩ ⟨t.1 0, congrFun (congrArg Subtype.val heq) 0⟩
  · by_cases h0 : s.1 0 ∈ range e
    · obtain ⟨t, ht⟩ := exists_mapSimplex_eq h s h0
      exact ⟨.inl t, ht⟩
    · obtain ⟨t, ht⟩ := exists_mapSimplex_eq (hc ▸ h.compl) s (hc.ge h0)
      exact ⟨.inr t, ht⟩

end OrderedSimplicialComplex

namespace OrientedSingularManifold

open OrderedSimplicialComplex SimplicialComplex

variable [Finite V] [Finite W] (T : OrientedSingularManifold V) (e : W ↪ V)

omit [Finite W] in
private theorem linkVertices_eq (he : T.IsSplitBy (range e)) {s : Finset W} (hs : s.Nonempty) :
    e '' linkVertices (T.toOrderedSimplicialComplex.pullback e).toAbstractSimplicialComplex s =
      linkVertices T.toAbstractSimplicialComplex (s.map e) := by
  ext v
  constructor
  · rintro ⟨w, ⟨hw, hws⟩, rfl⟩
    have hws : (insert w s).map e ∈ T.faces := hws
    exact ⟨fun h => hw (by simpa using h), by rwa [← Finset.map_insert]⟩
  · rintro ⟨hv, hvs⟩
    obtain ⟨a, ha⟩ := hs
    obtain ⟨w, rfl⟩ := he _ hvs (e a) (by simp [ha]) v (Finset.mem_insert_self _ _) ⟨a, rfl⟩
    exact ⟨w, ⟨fun h => hv (Finset.mem_map_of_mem e h),
      show (insert w s).map e ∈ T.faces by rwa [Finset.map_insert]⟩, rfl⟩

/-- The part of an oriented singular manifold on the image of an embedding of vertices. -/
def part (he : T.IsSplitBy (range e)) : OrientedSingularManifold W where
  toOrderedSimplicialComplex := T.toOrderedSimplicialComplex.pullback e
  sign t := T.sign (mapSimplex e t)
  sign_coherent t t' i j hne h := T.sign_coherent _ _ i j
    (fun heq => hne (mapSimplex_injective e 3 heq)) (congrArg (mapSimplex e) h)
  isSingularManifold := by
    set K := (T.toOrderedSimplicialComplex.pullback e).toAbstractSimplicialComplex
    have hne : ∀ s ∈ K.faces, s.Nonempty := fun s hs => (K.isRelLowerSet_faces hs).1
    have hφ : ∀ s ∈ K.faces, ∃ φ : linkGraph K s ≃g linkGraph T.toAbstractSimplicialComplex
      (s.map e),
        ∀ v, (φ v).1 = e v.1 := fun s hs => by
      have hlink := linkVertices_eq T e he (hne s hs)
      let f : linkVertices K s → linkVertices T.toAbstractSimplicialComplex (s.map e) :=
        fun v => ⟨e v.1, hlink.le (mem_image_of_mem e v.2)⟩
      have hf : Function.Bijective f := by
        refine ⟨fun v v' h => Subtype.ext (e.injective (congrArg Subtype.val h)), fun v => ?_⟩
        obtain ⟨w, hw, hwv⟩ := hlink.ge v.2
        exact ⟨⟨w, hw⟩, Subtype.ext hwv⟩
      have hmem : ∀ v w : W, insert (e v) (insert (e w) (s.map e)) ∈ T.faces ↔
          insert v (insert w s) ∈ K.faces := fun v w => by
        rw [← Finset.map_insert, ← Finset.map_insert]
        rfl
      refine ⟨⟨Equiv.ofBijective f hf, fun {v w} => ?_⟩, fun v => rfl⟩
      simp only [linkGraph, SimpleGraph.fromRel_adj, Equiv.ofBijective_apply, hf.injective.ne_iff]
      exact and_congr_right fun _ => or_congr (hmem _ _) (hmem _ _)
    refine ⟨fun s hs => ?_, fun s hs h2 => ?_, fun s hs h2 v => ?_, fun s hs h3 => ?_⟩
    · exact (Finset.card_map e).symm.trans_le (T.isSingularManifold.card_le _ hs)
    · obtain ⟨φ, -⟩ := hφ s hs
      exact φ.connected_iff.2
        (T.isSingularManifold.edge_link_connected _ hs ((Finset.card_map e).trans h2))
    · obtain ⟨φ, -⟩ := hφ s hs
      rw [← Nat.card_coe_set_eq, Nat.card_congr (φ.mapNeighborSet v), Nat.card_coe_set_eq]
      exact T.isSingularManifold.edge_link_degree _ hs ((Finset.card_map e).trans h2) _
    · rw [← Set.ncard_image_of_injective _ e.injective, linkVertices_eq T e he (hne s hs)]
      exact T.isSingularManifold.triangle_link _ hs ((Finset.card_map e).trans h3)

@[simp]
theorem sign_part (he : T.IsSplitBy (range e)) (t : (T.part e he).Simplex 3) :
    (T.part e he).sign t = T.sign (mapSimplex e t) :=
  rfl

end OrientedSingularManifold

end Canon

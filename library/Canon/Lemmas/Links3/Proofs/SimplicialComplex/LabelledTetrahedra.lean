import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatFlags
import Canon.Lemmas.Links2.Pseudomanifold.DualGraph
import Canon.Lemmas.Links2.Pseudomanifold.Generated

/-!
# Tetrahedra with labelled corners as a simplicial complex

Tetrahedra whose corners carry labels, different ones at the corners of a tetrahedron and other sets
for other tetrahedra, make a simplicial complex.  Its triangles lie in two tetrahedra at most
exactly if it is a pseudomanifold with boundary, and the tetrahedra around its edges are joined
through triangles exactly if the stars of the edges are strongly connected.

## Main results

* `Published3.Links.LabelledTetrahedra.isTriangleAtMostTwo_iff`
* `Published3.Links.LabelledTetrahedra.isEdgeLinked_iff`
-/

open Function LowDimensionalTopology.Tower Published2.Pseudomanifold Published2.PureComplex
  Published2.SimplicialComplex

namespace Published3.Links.LabelledTetrahedra

variable {τ : Type} {N : ℕ} {V : τ → Fin 4 → Fin N}

/-- The set of labels of a tetrahedron. -/
def facet (V : τ → Fin 4 → Fin N) (t : τ) : Finset (Fin N) :=
  Finset.univ.image (V t)

/-- The elements of the set of labels. -/
theorem mem_facet {t : τ} {p : Fin N} : p ∈ facet V t ↔ ∃ a, V t a = p := by
  simp [facet]

variable (hV : ∀ t, Injective (V t)) (hV' : ∀ t u, Set.range (V t) = Set.range (V u) → t = u)

include hV in
/-- A tetrahedron has four labels. -/
theorem card_facet (t : τ) : (facet V t).card = 4 := by
  rw [facet, Finset.card_image_of_injective _ (hV t), Finset.card_univ, Fintype.card_fin]

include hV' in
/-- A tetrahedron is known from its set of labels. -/
theorem facet_injective : Injective (facet V) := fun t u h => hV' t u <| by
  simpa [facet] using congrArg (fun s : Finset (Fin N) => (s : Set (Fin N))) h

include hV in
/-- A set of three labels of a tetrahedron omits one corner. -/
theorem exists_corner {t : τ} {r : Finset (Fin N)} (hr : r.card = 3) (h : r ⊆ facet V t) :
    ∃ a, V t a ∉ r ∧ ∀ b, b ≠ a → V t b ∈ r := by
  have h1 : (facet V t \ r).card = 1 := by
    rw [Finset.card_sdiff_of_subset h, card_facet hV, hr]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.1 h1
  obtain ⟨h2, h3⟩ := Finset.mem_sdiff.1 (hp ▸ Finset.mem_singleton_self p)
  obtain ⟨a, rfl⟩ := mem_facet.1 h2
  refine ⟨a, h3, fun b hb => by_contra fun hbr => hb (hV t ?_)⟩
  exact Finset.mem_singleton.1 (hp ▸ Finset.mem_sdiff.2 ⟨mem_facet.2 ⟨b, rfl⟩, hbr⟩)

include hV in
/-- The labels of the corners of a triangle. -/
theorem card_triangle (t : τ) (a : Fin 4) : ((Finset.univ.erase a).image (V t)).card = 3 := by
  rw [Finset.card_image_of_injective _ (hV t), Finset.card_erase_of_mem (Finset.mem_univ a),
    Finset.card_univ, Fintype.card_fin]

/-- The simplicial complex that the tetrahedra generate. -/
abbrev complex (V : τ → Fin 4 → Fin N) : PreAbstractSimplicialComplex (Fin N) :=
  generatedBy (Set.range (facet V))

include hV in
/-- The tetrahedra of the star of a face are those that contain it. -/
theorem mem_facets_simplexStar (e : (complex V).faces) {s : Finset (Fin N)} :
    s ∈ facets ((complex V).simplexStar e) 3 ↔ (∃ t, facet V t = s) ∧ e.1 ⊆ s := by
  have h4 : ∀ s ∈ Set.range (facet V), s.card = 3 + 1 := Set.forall_mem_range.2 (card_facet hV)
  rw [(isPure_generatedBy h4).mem_facets_simplexStar, facets_generatedBy h4]
  rfl

include hV hV' in
/-- **Pseudomanifolds.**  Every triangle lies in two tetrahedra at most exactly if the tetrahedra
make a pseudomanifold with boundary. -/
theorem isTriangleAtMostTwo_iff :
    IsTriangleAtMostTwo V ↔ IsPseudomanifoldWithBoundary (complex V) 3 := by
  rw [isPseudomanifoldWithBoundary_generatedBy_iff (Set.forall_mem_range.2 (card_facet hV))]
  constructor
  · intro h r hr
    by_cases hS : ∃ t u, t ≠ u ∧ r ⊆ facet V t ∧ r ⊆ facet V u
    · obtain ⟨t, u, htu, ht, hu⟩ := hS
      obtain ⟨a, -, ha⟩ := exists_corner hV hr ht
      refine (Set.encard_le_encard (t := {facet V t, facet V u}) ?_).trans
        ((Set.encard_insert_le _ _).trans (by rw [Set.encard_singleton]; norm_num))
      rintro _ ⟨⟨w, rfl⟩, hw⟩
      by_cases hwt : w = t
      · exact Or.inl (congrArg _ hwt)
      · exact Or.inr (congrArg _ (h t w u a hwt htu.symm
          (fun b hb => by simpa using mem_facet.1 (hw (ha b hb)))
          (fun b hb => by simpa using mem_facet.1 (hu (ha b hb)))))
    · push Not at hS
      refine (Set.encard_le_one_iff.2 ?_).trans (by norm_num)
      rintro _ _ ⟨⟨t, rfl⟩, ht⟩ ⟨⟨u, rfl⟩, hu⟩
      by_contra htu
      exact hS t u (fun e => htu (congrArg _ e)) ht hu
  · intro h t u u' a hu hu' hsub hsub'
    by_contra hne
    have hinj := facet_injective hV'
    have h3 : ({facet V t, facet V u, facet V u'} : Set (Finset (Fin N))).encard = 3 := by
      rw [Set.encard_eq_three]
      exact ⟨_, _, _, hinj.ne hu.symm, hinj.ne hu'.symm, hinj.ne hne, rfl⟩
    have hle := (Set.encard_le_encard (?_ : ({facet V t, facet V u, facet V u'} :
      Set (Finset (Fin N))) ⊆ _)).trans (h _ (card_triangle hV t a))
    · rw [h3] at hle
      exact absurd hle (by norm_num)
    · rintro _ (rfl | rfl | rfl)
      · exact ⟨⟨t, rfl⟩, Finset.image_subset_image (Finset.erase_subset _ _)⟩
      · refine ⟨⟨u, rfl⟩, Finset.image_subset_iff.2 fun b hb => ?_⟩
        exact mem_facet.2 (hsub b (Finset.ne_of_mem_erase hb))
      · refine ⟨⟨u', rfl⟩, Finset.image_subset_iff.2 fun b hb => ?_⟩
        exact mem_facet.2 (hsub' b (Finset.ne_of_mem_erase hb))

include hV hV' in
/-- **Stars of edges.**  The tetrahedra around every edge are joined through triangles that contain
the edge exactly if the stars of the edges are strongly connected. -/
theorem isEdgeLinked_iff : IsEdgeLinked V ↔ ∀ e : (complex V).faces, e.1.card = 2 →
    IsStronglyConnected ((complex V).simplexStar e) 3 := by
  have hstar (e : (complex V).faces) {s} := mem_facets_simplexStar hV e (s := s)
  constructor
  · intro h e he
    obtain ⟨⟨-, _, ⟨t, rfl⟩, het⟩, p, q, hpq, hpq'⟩ := And.intro e.2 (Finset.card_eq_two.1 he)
    have hsub {s : Finset (Fin N)} : e.1 ⊆ s ↔ p ∈ s ∧ q ∈ s := by
      rw [hpq', Finset.insert_subset_iff, Finset.singleton_subset_iff]
    refine { preconnected := ?_, nonempty := ⟨_, (hstar e).2 ⟨⟨t, rfl⟩, het⟩⟩ }
    clear het t
    rintro ⟨s, hs⟩ ⟨s', hs'⟩
    obtain ⟨⟨t, rfl⟩, ht⟩ := (hstar e).1 hs
    obtain ⟨⟨u, rfl⟩, hu⟩ := (hstar e).1 hs'
    obtain ⟨hp, hq⟩ := hsub.1 ht
    obtain ⟨hp', hq'⟩ := hsub.1 hu
    obtain ⟨b, rfl⟩ := mem_facet.1 hp
    obtain ⟨c, rfl⟩ := mem_facet.1 hq
    obtain ⟨b', hb'⟩ := mem_facet.1 hp'
    obtain ⟨c', hc'⟩ := mem_facet.1 hq'
    have hr := h t u b c b' c' (fun e => hpq (congrArg _ e)) hb'.symm hc'.symm
    clear hb' hc' b' c' hp' hq' hu
    induction hr with
    | refl => exact .refl _
    | @tail w w' _ hw ih =>
      obtain ⟨a, i, j, -, hia, hja, hi, hj, hne, hww'⟩ := hw
      have hew := hsub.2 ⟨mem_facet.2 ⟨i, hi⟩, mem_facet.2 ⟨j, hj⟩⟩
      have hw := (hstar e).2 ⟨⟨w, rfl⟩, hew⟩
      refine (ih hw).trans (SimpleGraph.Adj.reachable ⟨fun h => hne (facet_injective hV'
        (congrArg Subtype.val h)), (Finset.univ.erase a).image (V w), ⟨⟨_, hw, ?_⟩,
          card_triangle hV w a⟩, ?_, Finset.image_subset_iff.2 fun d hd =>
            mem_facet.2 (hww' d (Finset.ne_of_mem_erase hd))⟩)
      all_goals exact Finset.image_subset_image (Finset.erase_subset _ _)
  · intro h t u b c b' c' hbc hb hc
    have he : {V t b, V t c} ∈ (complex V).faces := ⟨Finset.insert_nonempty _ _, _, ⟨t, rfl⟩,
      Finset.insert_subset (mem_facet.2 ⟨b, rfl⟩)
        (Finset.singleton_subset_iff.2 (mem_facet.2 ⟨c, rfl⟩))⟩
    have hsub {s : Finset (Fin N)} : {V t b, V t c} ⊆ s ↔ V t b ∈ s ∧ V t c ∈ s := by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have ht := (hstar ⟨_, he⟩).2 ⟨⟨t, rfl⟩, hsub.2 ⟨mem_facet.2 ⟨b, rfl⟩, mem_facet.2 ⟨c, rfl⟩⟩⟩
    have hu := (hstar ⟨_, he⟩).2
      ⟨⟨u, rfl⟩, hsub.2 ⟨mem_facet.2 ⟨b', hb.symm⟩, mem_facet.2 ⟨c', hc.symm⟩⟩⟩
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1
      ((h ⟨_, he⟩ (Finset.card_pair ((hV t).ne hbc))).preconnected ⟨_, ht⟩ ⟨_, hu⟩)
    generalize hz : (⟨facet V u, hu⟩ : facets ((complex V).simplexStar ⟨_, he⟩) 3) = z at hr
    replace hz := congrArg Subtype.val hz
    dsimp only at hz
    clear hu hb hc
    induction hr generalizing u with
    | refl =>
      rw [facet_injective hV' hz]
    | @tail y z _ hyz ih =>
      obtain ⟨⟨w, hw⟩, hy⟩ := (hstar _).1 y.2
      obtain ⟨hp, hq⟩ := hsub.1 hy
      obtain ⟨hp', hq'⟩ := hsub.1 ((hstar _).1 z.2).2
      refine (ih w hw).tail ?_
      rw [dualGraph_adj_iff, ← hw, ← hz] at hyz
      rw [← hw] at hp hq
      rw [← hz] at hp' hq'
      obtain ⟨a, ha, hsub⟩ := exists_corner hV hyz Finset.inter_subset_left
      obtain ⟨i, hi⟩ := mem_facet.1 hp
      obtain ⟨j, hj⟩ := mem_facet.1 hq
      refine ⟨a, i, j, ?_, ?_, ?_, hi, hj, ?_, fun d hd =>
        mem_facet.1 (Finset.inter_subset_right (hsub d hd))⟩
      · rintro rfl
        exact hbc (hV t (hi.symm.trans hj))
      · rintro rfl
        exact ha (hi ▸ Finset.mem_inter.2 ⟨hp, hp'⟩)
      · rintro rfl
        exact ha (hj ▸ Finset.mem_inter.2 ⟨hq, hq'⟩)
      · rintro rfl
        rw [Finset.inter_self, card_facet hV] at hyz
        exact absurd hyz (by norm_num)

end Published3.Links.LabelledTetrahedra

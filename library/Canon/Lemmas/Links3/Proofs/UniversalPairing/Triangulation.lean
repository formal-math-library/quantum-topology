import Canon.Lemmas.Links2.Pseudomanifold.Generated
import Canon.Lemmas.FurtherProofs.UniversalPairing.CirclePattern.Walls

/-!
# Triangulations from coloured patterns

The proofs describe a triangulated surface by the graph in which a triangle is adjacent to its three
vertices.  This graph is that of a triangulation exactly if the triangles, as sets of three
vertices, form a pseudomanifold of dimension two.

## Main results

* `Published3.Links.Triangulation.isTriangulation_iff`
-/

open Set Manifold3 UniversalPairing Published2.Pseudomanifold Published2.SimplicialComplex

namespace Published3.Links.Triangulation

variable {F : Type} {D : SimpleGraph F} {κ : F → Bool}

/-- The triangles of a graph of triangles and vertices, as sets of vertices. -/
def triangles (D : SimpleGraph F) (κ : F → Bool) : Set (Finset F) :=
  {s | ∃ v, κ v = true ∧ (s : Set F) = D.neighborSet v}

/-- A set has two elements exactly if there is precisely one further element besides a given one. -/
theorem encard_eq_two_iff {S : Set F} {v : F} (hv : v ∈ S) :
    S.encard = 2 ↔ ∃! w, w ≠ v ∧ w ∈ S := by
  rw [← encard_sdiff_singleton_add_one hv, ← one_add_one_eq_two,
    (ENat.add_left_injective_of_ne_top ENat.one_ne_top).eq_iff, encard_eq_one]
  refine exists_congr fun w => ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : w ∈ S \ {v} := h ▸ mem_singleton w
    exact ⟨⟨h1.2, h1.1⟩, fun y hy => mem_singleton_iff.1 (h ▸ ⟨hy.2, hy.1⟩)⟩
  · exact Subset.antisymm (fun y hy => h.2 y ⟨hy.2, hy.1⟩)
      (singleton_subset_iff.2 ⟨h.1.2, h.1.1⟩)

variable {X : Type} [Group X] [MulAction X F]

/-- A triangle has three vertices. -/
theorem card_of_mem_triangles (h : IsMedialGraph X D κ) {t : Finset F} (ht : t ∈ triangles D κ) :
    t.card = 3 := by
  obtain ⟨v, hv, htv⟩ := ht
  rw [← ncard_coe_finset, htv]
  exact h.ncard_neighbours v hv

/-- The triangles that contain given vertices. -/
theorem encard_triangles (h : IsMedialGraph X D κ)
    (hinj : InjOn D.neighborSet {v | κ v = true}) (r : Finset F) :
    {t ∈ triangles D κ | r ⊆ t}.encard =
      {v | κ v = true ∧ ∀ a ∈ r, D.Adj v a}.encard := by
  rw [← Finset.coe_injective.encard_image, ← (hinj.mono fun v hv => hv.1).encard_image]
  congr 1
  ext S
  constructor
  · rintro ⟨t, ⟨⟨v, hv, ht⟩, hr⟩, rfl⟩
    exact ⟨v, ⟨hv, fun a ha => ht.subset (hr ha)⟩, ht.symm⟩
  · rintro ⟨v, ⟨hv, hr⟩, rfl⟩
    have hf : (D.neighborSet v).Finite :=
      finite_of_ncard_ne_zero ((h.ncard_neighbours v hv).trans_ne (by decide))
    exact ⟨hf.toFinset, ⟨⟨v, hv, hf.coe_toFinset⟩, fun a ha => hf.mem_toFinset.2 (hr a ha)⟩,
      hf.coe_toFinset⟩

open Classical in
/-- Two triangles contain a side exactly if there is precisely one triangle across it. -/
theorem encard_triangles_eq_two_iff (h : IsMedialGraph X D κ)
    (hinj : InjOn D.neighborSet {v | κ v = true}) {v a b : F} (hv : κ v = true) (ha : D.Adj v a)
    (hb : D.Adj v b) :
    {t ∈ triangles D κ | {a, b} ⊆ t}.encard = 2 ↔
      ∃! w, w ≠ v ∧ D.Adj w a ∧ D.Adj w b := by
  have h1 : {w | κ w = true ∧ ∀ c ∈ ({a, b} : Finset F), D.Adj w c} =
      {w | D.Adj w a ∧ D.Adj w b} := by
    ext w
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, mem_ofPred_eq,
      and_iff_right_iff_imp]
    intro hw
    have h2 := h.colour_ne v a ha
    have h3 := h.colour_ne w a hw.1
    rw [hv] at h2
    simpa [Bool.eq_false_of_not_eq_true (Ne.symm h2)] using h3
  rw [encard_triangles h hinj, h1]
  exact encard_eq_two_iff (S := {w | D.Adj w a ∧ D.Adj w b}) ⟨ha, hb⟩

/-- **Triangulations.**  A graph of triangles and vertices is that of a triangulated surface exactly
if the triangles are determined by their vertices, they form a pseudomanifold of dimension two, and
there are finitely many of them up to the group. -/
theorem isTriangulation_iff : IsTriangulation X D κ ↔
    IsMedialGraph X D κ ∧ InjOn D.neighborSet {v | κ v = true} ∧
      IsPseudomanifold (generatedBy (triangles D κ)) 2 ∧
        ∃ E : Set F, E.Finite ∧ ∀ u, ∃ g : X, g • u ∈ E := by
  classical
  have key (h : IsMedialGraph X D κ) :=
    isPseudomanifold_generatedBy_iff (n := 2) fun t ht => card_of_mem_triangles h ht
  constructor
  · intro h
    have hinj : InjOn D.neighborSet {v | κ v = true} := fun v hv w hw hvw => by
      by_contra hne
      have h2 := h.encard_common hne hv hw
      have h3 : {a | D.Adj v a ∧ D.Adj w a} = {a | D.Adj v a} :=
        inter_eq_left.2 hvw.subset
      rw [h3, ← (finite_of_ncard_ne_zero (s := {a | D.Adj v a})
        ((h.ncard_neighbours v hv).trans_ne (by decide))).cast_ncard_eq,
        h.ncard_neighbours v hv] at h2
      exact absurd h2 (by decide)
    refine ⟨h.toIsMedialGraph, hinj, (key h.toIsMedialGraph).2 fun r hr hs => ?_, h.finite⟩
    obtain ⟨s, ⟨v, hv, hsv⟩, hrs⟩ := hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hr
    have ha : D.Adj v a := hsv.subset (hrs (by simp))
    have hb : D.Adj v b := hsv.subset (hrs (by simp))
    exact (encard_triangles_eq_two_iff h.toIsMedialGraph hinj hv ha hb).2
      (h.existsUnique_opposite hv ha hb hab)
  · rintro ⟨h, hinj, hK, hE⟩
    have hf : ∀ {v}, κ v = true → (D.neighborSet v).Finite := fun hv =>
      finite_of_ncard_ne_zero ((h.ncard_neighbours _ hv).trans_ne (by decide))
    refine ⟨h, fun {v a b} hv ha hb hab => ?_, fun {v w} hvw hv hw => ?_, hE⟩
    · refine (encard_triangles_eq_two_iff h hinj hv ha hb).1 ((key h).1 hK _
        (Finset.card_pair hab) ⟨(hf hv).toFinset, ⟨v, hv, (hf hv).coe_toFinset⟩,
          Finset.insert_subset ((hf hv).mem_toFinset.2 ha)
            (Finset.singleton_subset_iff.2 ((hf hv).mem_toFinset.2 hb))⟩)
    · by_contra hlt
      have h3 : ∀ {u}, κ u = true → D.neighborSet v ∩ D.neighborSet w ⊆ D.neighborSet u →
          D.neighborSet v ∩ D.neighborSet w = D.neighborSet u := fun {u} hu hsub => by
        refine ((hf hu).subset hsub).eq_of_subset_of_encard_le hsub ?_
        rw [← (hf hu).cast_ncard_eq, show (D.neighborSet u).ncard = 3 from h.ncard_neighbours u hu]
        exact Order.add_one_le_of_lt (not_le.1 hlt)
      exact hvw (hinj hv hw ((h3 hv inter_subset_left).symm.trans (h3 hw inter_subset_right)))

end Published3.Links.Triangulation

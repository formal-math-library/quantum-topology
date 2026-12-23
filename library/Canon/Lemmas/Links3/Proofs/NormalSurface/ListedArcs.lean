import Canon.Bridge.Proofs.NormalSurface.DiscTypes
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Admissible

/-!
# The arcs of listed normal coordinates

A certificate lists the tetrahedra of a complex and the values of normal coordinates at their disc
types.  These values are an integral vector in the sense of `NormalSurface.hakenCone`, whose disc
types have the numbers `0, …, 6`.  The arcs that listed coordinates leave on a face are those of
this vector, and it lies in the cone exactly when no listed value is negative and the arcs in any
two tetrahedra with a common face agree.

## Main definitions and results

* `coordinates E`: the vector of the values in the list `E`.
* `sum_discParts`: a sum over the parts that discs cut off is a sum over the seven disc types.
* `arcsIn_eq_arcCount`: the arcs agree.
* `mem_hakenCone_iff`: the cone in terms of the listed arcs.
-/

namespace Published3.Links.ListedArcs

open Canon Canon.Complexity.NormalDisc NormalSurface

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {T : TetraComplex (Fin n)}
  {l : List (Tet (Fin n))} {E : List (DiscType (Fin n) × ℤ)}

/-- The vector of the listed values at the disc types. -/
def coordinates (K : AbstractSimplicialComplex (Fin n)) (E : List (DiscType (Fin n) × ℤ))
    (i : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4} × Fin 7) : ℤ :=
  coordsOf E i.1.1 (discCut i.1.1 i.2)

/-- The parts that discs cut off from a tetrahedron are the marked sides of the seven disc types. -/
theorem sum_discParts {s : Finset (Fin n)} (hs : s.card = 4) (f : Finset (Fin n) → ℤ) :
    ∑ U ∈ TetraComplex.discParts s, f U = ∑ k, f (discCut s k) := by
  refine (Finset.sum_bij (fun k _ => discCut s k) (fun k _ => ?_)
    (fun k _ k' _ e => discCut_injective hs e) (fun U hU => ?_) fun _ _ => rfl).symm
  · simp only [TetraComplex.discParts, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨discCut_subset s k, discCut_card_cases hs k⟩
  · simp only [TetraComplex.discParts, Finset.mem_filter, Finset.mem_powerset] at hU
    obtain ⟨h1, h2⟩ := hU
    obtain ⟨k, hk⟩ := exists_discCut_eq hs h1 h2
    exact ⟨k, Finset.mem_univ k, hk⟩

/-- The arcs round a corner of a face, as a sum over parts and as a sum over disc types. -/
theorem arcTotal_eq_arcCount (s : {s : Finset (Fin n) // s ∈ K ∧ s.card = 4})
    {F : Finset (Fin n)} {a : Fin n} (ha : a ∈ F) :
    TetraComplex.arcTotal (coordsOf E) s F a = arcCount K (coordinates K E) s F a := by
  rw [TetraComplex.arcTotal, Finset.sum_filter, sum_discParts s.2.2]
  refine Finset.sum_congr rfl fun k _ =>
    if_congr (or_congr_right ⟨fun h => ?_, fun h => ?_⟩) rfl rfl
  · rw [← Finset.sdiff_inter_self_left, Finset.inter_comm, h, Finset.sdiff_erase_self ha]
  · rw [Finset.inter_comm, ← Finset.sdiff_sdiff_self_left, h, Finset.sdiff_singleton_eq_erase]

/-- **The arcs agree**: the arcs that listed coordinates leave on a face of a tetrahedron round one
of its corners are those that their vector leaves there. -/
theorem arcsIn_eq_arcCount (h : Lists T l) (hT : ∀ s, s ∈ T.tets ↔ s ∈ K ∧ s.card = 4)
    (hE : E.map Prod.fst = discTypes l) {q : Tet (Fin n)} (hq : q ∈ l) {F : List (Fin n)}
    {a : Fin n} (ha : a ∈ F) : arcsIn E q F a =
      arcCount K (coordinates K E) ⟨tetSet q, (hT _).1 ((h.mem_tets _).2 ⟨q, hq, rfl⟩)⟩
        F.toFinset a := by
  rw [h.arcsIn_eq hE hq ha, ← arcTotal_eq_arcCount _ (List.mem_toFinset.2 ha)]

/-- The coordinates are the listed values. -/
theorem forall_coordinates_nonneg_iff (h : Lists T l) (hT : ∀ s, s ∈ T.tets ↔ s ∈ K ∧ s.card = 4)
    (hE : E.map Prod.fst = discTypes l) :
    (∀ i, 0 ≤ coordinates K E i) ↔ ∀ y ∈ E, 0 ≤ y.2 := by
  rw [h.eq_map_coordsOf hE, List.forall_mem_map, ← h.eq_map_coordsOf hE]
  constructor
  · intro hi t ht
    obtain ⟨h1, h2⟩ := h.typeSet_mem ht
    simp only [TetraComplex.discParts, Finset.mem_filter, Finset.mem_powerset] at h2
    obtain ⟨k, hk⟩ := exists_discCut_eq ((hT _).1 h1).2 h2.1 h2.2
    have := hi (⟨_, (hT _).1 h1⟩, k)
    rwa [coordinates, hk] at this
  · rintro hE' ⟨s, k⟩
    obtain ⟨t, ht, e⟩ := h.exists_typeSet ((hT _).2 s.2) (U := discCut s k) (by
      simp only [TetraComplex.discParts, Finset.mem_filter, Finset.mem_powerset]
      exact ⟨discCut_subset _ k, discCut_card_cases s.2.2 k⟩)
    have := hE' t ht
    rwa [e] at this

/-- **The cone in terms of the listed arcs**: the vector of listed coordinates lies in Haken's
normal cone if and only if no coordinate is negative and the arcs in any two tetrahedra with a
common face agree. -/
theorem mem_hakenCone_iff (h : Lists T l) (hT : ∀ s, s ∈ T.tets ↔ s ∈ K ∧ s.card = 4)
    (hE : E.map Prod.fst = discTypes l) :
    (fun i => (coordinates K E i : ℝ)) ∈ hakenCone K ↔ (∀ y ∈ E, 0 ≤ y.2) ∧
      ∀ r ∈ equations l, arcsIn E r.1.1 r.2.1 r.2.2 = arcsIn E r.1.2 r.2.1 r.2.2 := by
  have hc (s F u) : arcCount K (fun i => (coordinates K E i : ℝ)) s F u =
      arcCount K (coordinates K E) s F u := by
    simp only [arcCount]
    push_cast
    rfl
  have hm := h.isMatching_iff hE
  simp only [isMatching, List.all_eq_true, decide_eq_true_eq] at hm
  rw [hm, ← forall_coordinates_nonneg_iff h hT hE]
  refine and_congr (forall_congr' fun i => Int.cast_nonneg_iff)
    ⟨fun H s hs t ht F hF hFs hFt a ha => ?_, fun H s t F hF hFs hFt a ha => ?_⟩
  · have := H ⟨s, (hT s).1 hs⟩ ⟨t, (hT t).1 ht⟩ F hF hFs hFt a ha
    rw [hc, hc, Int.cast_inj] at this
    exact (arcTotal_eq_arcCount ⟨s, (hT s).1 hs⟩ ha).trans
      (this.trans (arcTotal_eq_arcCount ⟨t, (hT t).1 ht⟩ ha).symm)
  · rw [hc, hc, ← arcTotal_eq_arcCount s ha, ← arcTotal_eq_arcCount t ha,
      H s ((hT _).2 s.2) t ((hT _).2 t.2) F hF hFs hFt a ha]

end Published3.Links.ListedArcs

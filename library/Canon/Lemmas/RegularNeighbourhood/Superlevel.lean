/-
Derived neighbourhoods as superlevel sets.
-/
import Canon.Lemmas.RegularNeighbourhood.Centres

/-!
# Derived neighbourhoods as superlevel sets

The derived neighbourhood of a full subpolyhedron `X` consists of the closed simplices of a derived
subdivision that meet `X`.  For suitable centres it is the set of the points with weight at least
`ε`, and all others are isotopic to it by moving the centres.

## Main results

* `ComparisonTheorems.RegularNeighbourhood.mem_iUnion_derived_iff`: the points of the neighbourhood.
* `ComparisonTheorems.RegularNeighbourhood.iUnion_derived_eq_superlevel`: suitable centres.
* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.isotopic_derived`: all centres.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Published2.DerivedSubdivision Set Filter Topology

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {X : Set E} {x : E} {c d : Finset E → E}

/-- The centres near a point of weight one have weight one. -/
theorem weight_eq_one_of_mem_support (hc : IsCentreMap K c) (hx : x ∈ K.space)
    (hw : weight K X x = 1) :
    ∀ p ∈ (coord (derivedSubdivision K c hc) x).support, weight K X p = 1 := by
  have h1 := (coord_spec ((space_derivedSubdivision hc).superset hx)).2.1
  have h2 := weight_eq_linearCombination (X := X) hc hx
  rw [hw, ← h1, coordSum, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, eq_comm, Finset.sum_eq_sum_iff_of_le fun p _ =>
      smul_le_smul_of_nonneg_left (weight_le_one K X p) (coord_nonneg _ _ _)] at h2
  exact fun p hp => smul_right_injective ℝ (Finsupp.mem_support_iff.1 hp) (h2 p hp)

/-- A point lies in a simplex of the derived subdivision that meets `X` when the simplices of all
centres near it have a vertex in `X`. -/
theorem mem_iUnion_derived_iff (hc : IsCentreMap K c)
    (hX : ∀ x, weight K X x = 1 ↔ x ∈ X) :
    (x ∈ ⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces | (convexHull ℝ (s : Set E) ∩ X).Nonempty},
        convexHull ℝ (s : Set E)) ↔
      x ∈ K.space ∧ ∀ p ∈ (coord (derivedSubdivision K c hc) x).support, weight K X p ≠ 0 := by
  classical
  set K' := derivedSubdivision K c hc
  have hsp : K'.space = K.space := space_derivedSubdivision hc
  constructor
  · intro hx
    obtain ⟨r, ⟨hr, y, hyr, hyX⟩, hxr⟩ := mem_iUnion₂.1 hx
    have hxK := K'.convexHull_subset_space hr hxr
    have hyK := K'.convexHull_subset_space hr hyr
    refine ⟨hsp ▸ hxK, fun p hp => ?_⟩
    obtain ⟨q, hq⟩ := K'.nonempty_of_mem_faces (coord_spec hyK).1
    have hwq := weight_eq_one_of_mem_support hc (hsp ▸ hyK) ((hX y).2 hyX) q hq
    have hpr := support_coord_subset hr hxr hp
    have hqr := support_coord_subset hr hyr hq
    obtain ⟨C, -, hC, hch, hCr⟩ := hr
    obtain ⟨s, hs, rfl⟩ := hCr.subset hpr
    obtain ⟨t, ht, rfl⟩ := hCr.subset hqr
    rw [weight_centre_eq_one_iff hc (hC ht)] at hwq
    rw [Ne, weight_centre_eq_zero_iff hc (hC hs)]
    intro h0
    rcases hch.total hs ht with h | h
    · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hC hs)
      exact h0 v hv (hwq v (h hv))
    · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hC ht)
      exact h0 v (h hv) (hwq v hv)
  · rintro ⟨hx, hp⟩
    obtain ⟨⟨C, hne, hC, hch, hCx⟩, -, -⟩ := coord_spec (hsp.symm ▸ hx : x ∈ K'.space)
    obtain ⟨s, hs, hmin⟩ := C.exists_min_image Finset.card hne
    have hle : ∀ r ∈ C, s ⊆ r := fun r hr => (hch.total hs hr).elim id fun h =>
      (Finset.eq_of_subset_of_card_le h (hmin r hr)).ge
    have hps := hp (c s) (hCx.superset (mem_image_of_mem c hs))
    rw [Ne, weight_centre_eq_zero_iff hc (hC hs)] at hps
    push Not at hps
    obtain ⟨v, hv, hvX⟩ := hps
    have hvK : {v} ∈ K.faces :=
      K.down_closed (hC hs) (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    have hcv : c {v} = v := by simpa using (hc _ hvK).1
    have hface : insert v (coord K' x).support ∈ K'.faces := by
      refine ⟨insert {v} C, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
      · rw [Finset.coe_insert]
        exact insert_subset hvK hC
      · rw [Finset.coe_insert]
        exact hch.insert fun r hr _ => .inl (Finset.singleton_subset_iff.2 (hle r hr hv))
      · rw [Finset.coe_insert, Finset.coe_insert, image_insert_eq, hcv, hCx]
    refine mem_biUnion (x := insert v (coord K' x).support) ⟨hface, v, ?_, hvX⟩ ?_
    · exact subset_convexHull ℝ _ (by simp)
    · exact convexHull_mono (by simp) (mem_convexHull_support_coord (hsp.symm ▸ hx))

/-- Moving the centres carries the derived neighbourhood into the other one. -/
theorem moveSpace_mem_iUnion_derived (hc : IsCentreMap K c) (hd : IsCentreMap K d)
    (hX : ∀ x, weight K X x = 1 ↔ x ∈ X)
    (hx : x ∈ ⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces |
      (convexHull ℝ (s : Set E) ∩ X).Nonempty}, convexHull ℝ (s : Set E)) :
    moveSpace hc d x ∈ ⋃ s ∈ {s ∈ (derivedSubdivision K d hd).faces |
      (convexHull ℝ (s : Set E) ∩ X).Nonempty}, convexHull ℝ (s : Set E) := by
  classical
  obtain ⟨hxK, hp⟩ := (mem_iUnion_derived_iff hc hX).1 hx
  obtain ⟨h1, h2⟩ := coord_moveCentres hc hd hxK
  refine (mem_iUnion_derived_iff hd hX).2 ?_
  rw [moveSpace, if_pos hxK, h2]
  refine ⟨h1, fun q hq => ?_⟩
  obtain ⟨p, hpx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hq)
  obtain ⟨⟨C, -, hC, -, hCx⟩, -, -⟩ := coord_spec ((space_derivedSubdivision hc).superset hxK)
  obtain ⟨s, hs, rfl⟩ := hCx.subset hpx
  rw [centreMap_apply hc (hC hs), Ne, weight_centre_eq_zero_iff hd (hC hs),
    ← weight_centre_eq_zero_iff hc (hC hs)]
  exact hp _ hpx

/-- If the centres of the simplices between `X` and the opposite simplices have weight `ε`, then the
derived neighbourhood consists of the points with weight at least `ε`. -/
theorem iUnion_derived_eq_superlevel (hd : IsCentreMap K d) (hX : ∀ x, weight K X x = 1 ↔ x ∈ X)
    {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hdε : ∀ s ∈ K.faces, weight K X (d s) = 0 ∨ weight K X (d s) = ε ∨ weight K X (d s) = 1) :
    ⋃ s ∈ {s ∈ (derivedSubdivision K d hd).faces | (convexHull ℝ (s : Set E) ∩ X).Nonempty},
      convexHull ℝ (s : Set E) = {x | ε ≤ weight K X x} := by
  ext x
  rw [mem_iUnion_derived_iff hd hX, mem_ofPred_eq]
  by_cases hx : x ∈ K.space
  swap
  · rw [weight_of_notMem hx]
    exact iff_of_false (fun h => hx h.1) (not_le.2 hε.1)
  obtain ⟨⟨C, -, hC, hch, hCx⟩, h1, -⟩ := coord_spec ((space_derivedSubdivision hd).superset hx)
  have hε1 : ε = ∑ p ∈ (coord (derivedSubdivision K d hd) x).support,
      coord (derivedSubdivision K d hd) x p * ε := by
    rw [← Finset.sum_mul, ← coordSum_eq_sum fun v hv => Finsupp.notMem_support_iff.1 hv, h1,
      one_mul]
  rw [weight_eq_linearCombination hd hx, Finsupp.linearCombination_apply, Finsupp.sum]
  constructor
  · rintro ⟨-, hp⟩
    conv_lhs => rw [hε1]
    refine Finset.sum_le_sum fun p hpx => mul_le_mul_of_nonneg_left ?_ (coord_nonneg _ _ _)
    have hp0 := hp p hpx
    obtain ⟨s, hs, rfl⟩ := hCx.subset hpx
    rcases hdε s (hC hs) with h | h | h
    · exact absurd h hp0
    · exact h.ge
    · exact h ▸ hε.2.le
  · refine fun hle => ⟨hx, fun p hpx hp0 => hle.not_gt ?_⟩
    conv_rhs => rw [hε1]
    have hpos : ∀ q ∈ (coord (derivedSubdivision K d hd) x).support,
        0 < coord (derivedSubdivision K d hd) x q := fun q hq =>
      (coord_nonneg _ _ _).lt_of_ne' (Finsupp.mem_support_iff.1 hq)
    refine Finset.sum_lt_sum (fun q hqx => mul_le_mul_of_nonneg_left ?_ (hpos q hqx).le)
      ⟨p, hpx, mul_lt_mul_of_pos_left (hp0 ▸ hε.1) (hpos p hpx)⟩
    obtain ⟨s, hs, rfl⟩ := hCx.subset hpx
    obtain ⟨r, hr, rfl⟩ := hCx.subset hqx
    rw [weight_centre_eq_zero_iff hd (hC hs)] at hp0
    rcases hdε r (hC hr) with h | h | h
    · exact h ▸ hε.1.le
    · exact h.le
    · rw [weight_centre_eq_one_iff hd (hC hr)] at h
      exfalso
      rcases hch.total hs hr with hsr | hrs
      · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hC hs)
        exact hp0 v hv (h v (hsr hv))
      · obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hC hr)
        exact hp0 v (hrs hv) (h v hv)

/-- There are centres for which the simplices between `X` and the opposite simplices have a given
weight. -/
theorem exists_isCentreMap_weight (hc : IsCentreMap K c) (X : Set E) {ε : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) : ∃ d, IsCentreMap K d ∧
      (∀ s ∈ K.faces, (∀ v ∈ s, v ∉ X) → d s = c s) ∧
      ∀ s ∈ K.faces, weight K X (d s) = 0 ∨ weight K X (d s) = ε ∨ weight K X (d s) = 1 := by
  classical
  have hr : 0 < ε⁻¹ - 1 := sub_pos.2 ((one_lt_inv₀ hε.1).2 hε.2)
  refine ⟨fun s => if weight K X (c s) ∈ Ioo (0 : ℝ) 1 then linePoint K X (ε⁻¹ - 1) (c s) else c s,
    fun s hs => ?_, fun s hs hv => ?_, fun s hs => ?_⟩
  · obtain ⟨h1, h2⟩ := (mem_simplexInterior_iff hs).1 (hc s hs)
    dsimp only
    split_ifs with h
    · obtain ⟨h3, h4⟩ := support_coord_slide (X := X) (factor_pos h hr) h1
      exact (mem_simplexInterior_iff hs).2 ⟨h3, h4.trans h2⟩
    · exact hc s hs
  · have h0 := (weight_centre_eq_zero_iff hc hs).2 hv
    simp [h0]
  · dsimp only
    split_ifs with h
    · refine .inr (.inl ?_)
      rw [weight_linePoint h hr, add_sub_cancel, inv_inv]
    · rcases (weight_nonneg K X (c s)).eq_or_lt with h0 | h0
      · exact .inl h0.symm
      · exact .inr (.inr ((weight_le_one K X (c s)).eq_of_not_lt fun h1 => h ⟨h0, h1⟩))

/-- **Derived neighbourhoods are superlevel sets.**  For all centres the derived neighbourhood of
`X` is isotopic to the set of the points with weight at least `ε`, for any `ε` between zero and
one. -/
theorem IsFullNeighbourhood.isotopic_derived [FiniteDimensional ℝ E] (h : IsFullNeighbourhood K X)
    (hc : IsCentreMap K c) {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    Surface.IsotopicWithCompactSupport
      (⋃ s ∈ {s ∈ (derivedSubdivision K c hc).faces | (convexHull ℝ (s : Set E) ∩ X).Nonempty},
        convexHull ℝ (s : Set E)) {x | ε ≤ weight K X x} := by
  have hX : ∀ x, weight K X x = 1 ↔ x ∈ X := fun x => h.weight_eq_one_iff
  obtain ⟨d, hd, hcd, hdε⟩ := exists_isCentreMap_weight hc X hε
  obtain ⟨H, hH, hH0, hS, hH1⟩ := h.exists_isotopy_moveSpace hc hd hcd
  refine ⟨H, hH, hH0, hS, ?_⟩
  rw [← iUnion_derived_eq_superlevel hd hX hε hdε]
  refine Subset.antisymm ?_ fun y hy => ⟨moveSpace hd c y, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [hH1]
    exact moveSpace_mem_iUnion_derived hc hd hX hx
  · exact moveSpace_mem_iUnion_derived hd hc hX hy
  · rw [hH1, moveSpace_moveSpace hd hc]

end ComparisonTheorems.RegularNeighbourhood

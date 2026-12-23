/-
Moving the centres of a derived subdivision.
-/
import Canon.Lemmas.RegularNeighbourhood.Derived
import Canon.Lemmas.RegularNeighbourhood.StarShaped

/-!
# Moving the centres of a derived subdivision

Two choices of centres of the simplices of a complex give derived subdivisions that differ by a
homeomorphism, affine on the simplices of the first.  If the centres differ at most for the
simplices with a vertex in `X`, where `X` has the polyhedron as a neighbourhood, then the
homeomorphism extends by the identity, and the straight movement of the centres is an isotopy of the
whole space.

## Main definitions and result

* `ComparisonTheorems.RegularNeighbourhood.moveCentres hc d`: the homeomorphism of the polyhedron.
* `ComparisonTheorems.RegularNeighbourhood.moveSpace hc d`: its extension by the identity.
* `ComparisonTheorems.RegularNeighbourhood.IsFullNeighbourhood.exists_isotopy_moveSpace`: the isotopy.
-/

noncomputable section

open Geometry Geometry.SimplicialComplex Published2.DerivedSubdivision Set Filter Topology

namespace ComparisonTheorems.RegularNeighbourhood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}
  {X : Set E} {x : E} {c d : Finset E → E}

/-- A map that takes the centres `c` of the simplices to the centres `d`. -/
def centreMap (K : SimplicialComplex ℝ E) (c d : Finset E → E) (p : E) : E :=
  d (Function.invFunOn c K.faces p)

/-- The centre `c s` goes to the centre `d s`. -/
theorem centreMap_apply (hc : IsCentreMap K c) {s : Finset E} (hs : s ∈ K.faces) :
    centreMap K c d (c s) = d s := by
  rw [centreMap, (injOn_centre hc).leftInvOn_invFunOn hs]

/-- The map of the polyhedron that takes the centres `c` to the centres `d` and is affine on the
simplices of the derived subdivision at the centres `c`. -/
def moveCentres (hc : IsCentreMap K c) (d : Finset E → E) (x : E) : E :=
  Finsupp.linearCombination ℝ (centreMap K c d) (coord (derivedSubdivision K c hc) x)

/-- Moving the centres keeps the coordinates with respect to the centres. -/
theorem coord_moveCentres (hc : IsCentreMap K c) (hd : IsCentreMap K d)
    (hx : x ∈ K.space) : moveCentres hc d x ∈ K.space ∧
      coord (derivedSubdivision K d hd) (moveCentres hc d x) =
        (coord (derivedSubdivision K c hc) x).mapDomain (centreMap K c d) := by
  classical
  rw [← space_derivedSubdivision hc] at hx
  obtain ⟨⟨C, hne, hC, hch, hCx⟩, h1, h2⟩ := coord_spec hx
  set t := coord (derivedSubdivision K c hc) x
  set f := centreMap K c d
  have hsum : coordSum E (t.mapDomain f) = 1 := by
    rw [coordSum, Finsupp.linearCombination_mapDomain]
    exact h1
  have hsupp : (t.mapDomain f).support ∈ (derivedSubdivision K d hd).faces := by
    have himg : (t.support.image f : Set E) = d '' C := by
      rw [Finset.coe_image, hCx, image_image]
      exact image_congr fun s hs => centreMap_apply hc (hC hs)
    have hface : t.support.image f ∈ (derivedSubdivision K d hd).faces := ⟨C, hne, hC, hch, himg⟩
    refine (derivedSubdivision K d hd).down_closed hface Finsupp.mapDomain_support ?_
    rw [Finset.nonempty_iff_ne_empty, Ne, Finsupp.support_eq_empty]
    intro h0
    rw [h0, map_zero] at hsum
    exact zero_ne_one hsum
  have hpos : ∀ v, 0 ≤ t.mapDomain f v :=
    Finsupp.mapDomain_nonneg (coord_nonneg (derivedSubdivision K c hc) x)
  have h := coord_weightedSum hsupp hpos hsum
  have he : weightedSum E (t.mapDomain f) = moveCentres hc d x := by
    rw [weightedSum, Finsupp.linearCombination_mapDomain]
    rfl
  rw [he] at h
  refine ⟨?_, h⟩
  rw [← space_derivedSubdivision hd]
  by_contra hn
  rw [coord_of_notMem hn] at h
  rw [← h, map_zero] at hsum
  exact zero_ne_one hsum

/-- Moving the centres back undoes the move. -/
theorem moveCentres_moveCentres (hc : IsCentreMap K c) (hd : IsCentreMap K d) (hx : x ∈ K.space) :
    moveCentres hd c (moveCentres hc d x) = x := by
  rw [moveCentres, (coord_moveCentres hc hd hx).2, Finsupp.linearCombination_mapDomain]
  rw [← space_derivedSubdivision hc] at hx
  obtain ⟨⟨C, -, hC, -, hCx⟩, -, h2⟩ := coord_spec hx
  conv_rhs => rw [← h2, weightedSum]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun p hp => ?_
  obtain ⟨s, hs, rfl⟩ := hCx.subset hp
  rw [Function.comp_apply, centreMap_apply hc (hC hs), centreMap_apply hd (hC hs), id]

/-- The weight of a point is the mean of the weights of the centres. -/
theorem weight_eq_linearCombination (hc : IsCentreMap K c) (hx : x ∈ K.space) :
    weight K X x = Finsupp.linearCombination ℝ (weight K X)
      (coord (derivedSubdivision K c hc) x) := by
  have hx' := hx
  rw [← space_derivedSubdivision hc] at hx'
  obtain ⟨⟨C, hne, hC, hch, hCx⟩, h1, h2⟩ := coord_spec hx'
  obtain ⟨s, hs, hle⟩ := exists_top hne hch
  have h := (coord_weightedSum_of_forall_mem (hC hs)
    (coord_nonneg (derivedSubdivision K c hc) x) h1 fun p hp => by
      obtain ⟨r, hr, rfl⟩ := hCx.subset hp
      exact (centre_mem_convexHull_iff hc (hC hr) (hC hs)).2 (hle r hr)).2
  rw [h2] at h
  rw [weight, h, Finsupp.apply_linearCombination]
  rfl

/-- The weight of a centre is positive when the simplex has a vertex in `X`. -/
theorem weight_centre_eq_zero_iff (hc : IsCentreMap K c) {s : Finset E} (hs : s ∈ K.faces) :
    weight K X (c s) = 0 ↔ ∀ v ∈ s, v ∉ X := by
  rw [weight_eq_zero_iff, ((mem_simplexInterior_iff hs).1 (hc s hs)).2]

/-- The weight of a centre is one when all vertices of the simplex lie in `X`. -/
theorem weight_centre_eq_one_iff (hc : IsCentreMap K c) {s : Finset E} (hs : s ∈ K.faces) :
    weight K X (c s) = 1 ↔ ∀ v ∈ s, v ∈ X := by
  obtain ⟨h1, h2⟩ := (mem_simplexInterior_iff hs).1 (hc s hs)
  rw [weight_eq_one_iff, h2]
  exact and_iff_right h1

open Classical in
/-- The map of the whole space that moves the centres `c` to the centres `d` and is the identity off
the polyhedron. -/
def moveSpace (hc : IsCentreMap K c) (d : Finset E → E) (x : E) : E :=
  if x ∈ K.space then moveCentres hc d x else x

/-- A point all of whose centres stay where they are stays itself. -/
theorem moveCentres_eq_self (hc : IsCentreMap K c)
    (hd : ∀ s ∈ K.faces, (∀ v ∈ s, v ∉ X) → d s = c s) (hx : x ∈ K.space)
    (hw : weight K X x = 0) : moveCentres hc d x = x := by
  have h := weight_eq_linearCombination (X := X) hc hx
  rw [← space_derivedSubdivision hc] at hx
  obtain ⟨⟨C, -, hC, -, hCx⟩, -, h2⟩ := coord_spec hx
  rw [hw, Finsupp.linearCombination_apply, Finsupp.sum, eq_comm, Finset.sum_eq_zero_iff_of_nonneg
    fun p _ => smul_nonneg (coord_nonneg _ _ _) (weight_nonneg K X p)] at h
  conv_rhs => rw [← h2, weightedSum]
  rw [moveCentres, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun p hp => ?_
  obtain ⟨s, hs, rfl⟩ := hCx.subset hp
  rw [centreMap_apply hc (hC hs), id, hd s (hC hs)]
  exact (weight_centre_eq_zero_iff hc (hC hs)).1
    ((smul_eq_zero.1 (h _ hp)).resolve_left (Finsupp.mem_support_iff.1 hp))

/-- Moving centres back undoes the move of the whole space. -/
theorem moveSpace_moveSpace (hc : IsCentreMap K c) (hd : IsCentreMap K d) (x : E) :
    moveSpace hd c (moveSpace hc d x) = x := by
  by_cases hx : x ∈ K.space
  · rw [moveSpace, moveSpace, if_pos hx, if_pos (coord_moveCentres hc hd hx).1,
      moveCentres_moveCentres hc hd hx]
  · rw [moveSpace, moveSpace, if_neg hx, if_neg hx]

variable [FiniteDimensional ℝ E]

/-- Moving the centres of the simplices that meet `X` is continuous on the whole space. -/
theorem IsFullNeighbourhood.continuous_moveSpace (h : IsFullNeighbourhood K X)
    (hc : IsCentreMap K c) (hd : ∀ s ∈ K.faces, (∀ v ∈ s, v ∉ X) → d s = c s) :
    Continuous (moveSpace hc d) := by
  have h1 : ContinuousOn (moveSpace hc d) K.space := by
    have := continuousOn_coord (finite_derivedSubdivision h.finite hc) (centreMap K c d)
    rw [space_derivedSubdivision hc] at this
    exact this.congr fun x hx => if_pos hx
  have h2 : ContinuousOn (moveSpace hc d) (interior K.space)ᶜ := by
    refine continuousOn_id.congr fun x hx => ?_
    by_cases hxK : x ∈ K.space
    · rw [moveSpace, if_pos hxK, id]
      exact moveCentres_eq_self hc hd hxK (not_not.1 fun hw => hx (h.mem_interior hw))
    · exact if_neg hxK
  have hcl : IsClosed K.space :=
    h.finite.isClosed_biUnion fun s _ => s.finite_toSet.isClosed_convexHull ℝ
  have h3 := h1.union_of_isClosed h2 hcl isOpen_interior.isClosed_compl
  rwa [show K.space ∪ (interior K.space)ᶜ = univ from eq_univ_of_forall fun x =>
    or_iff_not_imp_left.2 fun hx hx' => hx (interior_subset hx'), continuousOn_univ] at h3

open unitInterval in
/-- **Moving centres is an isotopy.**  The centres of the simplices that meet `X` can be moved to
any others by an isotopy with compact support. -/
theorem IsFullNeighbourhood.exists_isotopy_moveSpace (h : IsFullNeighbourhood K X)
    (hc : IsCentreMap K c) (hd : IsCentreMap K d)
    (hcd : ∀ s ∈ K.faces, (∀ v ∈ s, v ∉ X) → d s = c s) :
    ∃ H : I → E ≃ₜ E, Continuous (fun p : I × E => H p.1 p.2) ∧ H 0 = Homeomorph.refl E ∧
      (∃ S : Set E, IsCompact S ∧ ∀ t, ∀ x ∉ S, H t x = x) ∧ ∀ x, H 1 x = moveSpace hc d x := by
  set e : I → Finset E → E := fun t s => (1 - (t : ℝ)) • c s + (t : ℝ) • d s with he
  have hec : ∀ t, IsCentreMap K (e t) := fun t s hs => by
    obtain ⟨h1, h2⟩ := (mem_simplexInterior_iff hs).1 (hc s hs)
    obtain ⟨h3, h4⟩ := (mem_simplexInterior_iff hs).1 (hd s hs)
    have h5 := (hc s hs).1
    have h6 := (hd s hs).1
    have ht0 := t.2.1
    have ht1 := sub_nonneg.2 t.2.2
    refine (mem_simplexInterior_iff hs).2 ⟨K.convexHull_subset_space hs
      (convex_convexHull ℝ _ h5 h6 ht1 ht0 (by ring)), ?_⟩
    rw [coord_combo hs h5 h6 ht1 ht0 (by ring)]
    ext v
    have h7 := coord_nonneg K (c s) v
    have h8 := coord_nonneg K (d s) v
    have h9 : coord K (c s) v ≠ 0 ↔ v ∈ s := by rw [← Finsupp.mem_support_iff, h2]
    have h10 : coord K (d s) v ≠ 0 ↔ v ∈ s := by rw [← Finsupp.mem_support_iff, h4]
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul, ← h9]
    constructor
    · intro hne h0
      rw [h0, not_not.1 (mt h10.1 fun hv => h9.2 hv h0)] at hne
      simp at hne
    · intro hne
      have h11 := h7.lt_of_ne' hne
      have h12 := h8.lt_of_ne' (h10.2 (h9.1 hne))
      rcases ht0.eq_or_lt with h0 | h0
      · rw [← h0]
        simpa using hne
      · exact (add_pos_of_nonneg_of_pos (mul_nonneg ht1 h7) (mul_pos h0 h12)).ne'
  have hformula : ∀ t x, moveSpace hc (e t) x = (1 - (t : ℝ)) • x + (t : ℝ) • moveSpace hc d x := by
    intro t x
    by_cases hx : x ∈ K.space
    · simp only [moveSpace, if_pos hx]
      rw [← space_derivedSubdivision hc] at hx
      obtain ⟨⟨C, -, hC, -, hCx⟩, -, h2⟩ := coord_spec hx
      nth_rewrite 2 [← h2]
      rw [moveCentres, moveCentres, weightedSum, Finsupp.linearCombination_apply,
        Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
        Finsupp.sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨s, hs, rfl⟩ := hCx.subset hp
      rw [centreMap_apply hc (hC hs), centreMap_apply hc (hC hs), id]
      simp only [he]
      module
    · simp only [moveSpace, if_neg hx]
      module
  have hcont := h.continuous_moveSpace hc hcd
  have hee : ∀ t, ∀ s ∈ K.faces, (∀ v ∈ s, v ∉ X) → e t s = c s := fun t s hs hv => by
    simp only [he, hcd s hs hv]
    module
  let H : I → E ≃ₜ E := fun t =>
    { toFun := moveSpace hc (e t)
      invFun := moveSpace (hec t) c
      left_inv := moveSpace_moveSpace hc (hec t)
      right_inv := moveSpace_moveSpace (hec t) hc
      continuous_toFun := h.continuous_moveSpace hc (hee t)
      continuous_invFun := h.continuous_moveSpace (hec t) fun s hs hv => (hee t s hs hv).symm }
  have hH : ∀ t x, H t x = (1 - (t : ℝ)) • x + (t : ℝ) • moveSpace hc d x := hformula
  refine ⟨H, ?_, ?_, ⟨K.space, ?_, fun t x hx => if_neg hx⟩, fun x => ?_⟩
  · simp only [hH]
    fun_prop
  · ext x
    simp [hH]
  · exact h.finite.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ
  · simp [hH]

end ComparisonTheorems.RegularNeighbourhood

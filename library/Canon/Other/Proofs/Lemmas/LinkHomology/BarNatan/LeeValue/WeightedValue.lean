import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.LeeValue.Composition

/-!
# Values from weighted canonical colourings

With a weight on the canonical colourings of the source at the states of height zero, a chain map
has a value at a colouring of the target: the weighted sum of its values. It is additive, depends
on the map up to homotopy only, and that of a composite is the sum over the canonical colourings
in the middle.

## Main definitions

* `Canon.LinkHomology.CanonicalWeight`, `Canon.LinkHomology.weightedValue`;
* `Canon.LinkHomology.pointWeight`: the weight of one colouring.

## Main results

* `Canon.LinkHomology.weightedValue_comp`, `Canon.LinkHomology.weightedValue_eq_of_homotopy`;
* `Canon.LinkHomology.weightedValue_restrict`: a weight may be restricted to a support of the map.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory
open VirtualTangleDiagram (ofLinkDiagram)

/-- A weight on colourings of the states of height zero. -/
abbrev CanonicalWeight (D : LinkDiagram) : Type :=
  (ofLinkDiagram D).Layer 0 → PointColouring D → GaussianInt

variable {D D' D'' : LinkDiagram} {hD : (ofLinkDiagram D).IsPlanar}
  {hD' : (ofLinkDiagram D').IsPlanar} {hD'' : (ofLinkDiagram D'').IsPlanar}

open scoped Classical in
/-- The weighted sum of the values of a map from canonical colourings at a colouring of the
target. -/
def weightedValue (w : CanonicalWeight D) (B' : (ofLinkDiagram D').Layer 0)
    (k' : PointColouring D') :
    ((ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') →+ GaussianInt :=
  AddMonoidHom.mk' (fun φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD' =>
    ∑ C : (ofLinkDiagram D).Layer 0,
      ∑ z ∈ Finset.univ.filter (IsCanonicalColour D C.1),
        w C z * colourEntry z k' (chainEntry ℤ hD hD' φ 0 C B')) fun φ ψ => by
    refine (Finset.sum_congr rfl fun C _ => ?_).trans Finset.sum_add_distrib
    refine (Finset.sum_congr rfl fun z _ => ?_).trans Finset.sum_add_distrib
    refine (congrArg (w C z * ·) ?_).trans (mul_add _ _ _)
    exact (congrArg (colourEntry z k') (Mat_.add_apply (φ.f 0) (ψ.f 0) C B')).trans
      (map_add _ _ _)

variable {w : CanonicalWeight D} {B' : (ofLinkDiagram D').Layer 0} {k' : PointColouring D'}
  {φ φ' : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD'}

open scoped Classical in
theorem weightedValue_apply
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') :
    weightedValue w B' k' φ = ∑ C : (ofLinkDiagram D).Layer 0,
      ∑ z ∈ Finset.univ.filter (IsCanonicalColour D C.1),
        w C z * colourEntry z k' (chainEntry ℤ hD hD' φ 0 C B') :=
  rfl

/-- A value that is not zero comes from a colouring with a weight. -/
theorem exists_of_weightedValue_ne_zero (h : weightedValue w B' k' φ ≠ 0) :
    ∃ (C : (ofLinkDiagram D).Layer 0) (z : PointColouring D), IsCanonicalColour D C.1 z ∧
      w C z ≠ 0 ∧ colourEntry z k' (chainEntry ℤ hD hD' φ 0 C B') ≠ 0 := by
  classical
  rw [weightedValue_apply] at h
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨z, hz, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  exact ⟨C, z, (Finset.mem_filter.1 hz).2, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

/-- It depends on the map up to homotopy only. -/
theorem weightedValue_eq_of_homotopy (h : Homotopy φ φ') (hk' : IsCanonicalColour D' B'.1 k') :
    weightedValue w B' k' φ = weightedValue w B' k' φ' := by
  classical
  rw [weightedValue_apply, weightedValue_apply]
  exact Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun z hz => by
    rw [IsCanonicalColour.colourEntry_eq_of_homotopy h (Finset.mem_filter.1 hz).2 hk']

open scoped Classical in
/-- The value of a composite is the sum over the canonical colourings in the middle. -/
theorem weightedValue_comp
    (ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D'').bracket ℤ hD'')
    {B'' : (ofLinkDiagram D'').Layer 0} {k'' : PointColouring D''}
    (hk'' : IsCanonicalColour D'' B''.1 k'') :
    weightedValue w B'' k'' (φ ≫ ψ) = ∑ C : (ofLinkDiagram D').Layer 0,
      ∑ l ∈ Finset.univ.filter (IsCanonicalColour D' C.1),
        weightedValue w C l φ * colourEntry l k'' (chainEntry ℤ hD' hD'' ψ 0 C B'') := by
  simp only [weightedValue_apply, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun z hz => by
    rw [colourEntry_comp_eq_sum_canonical φ ψ (Finset.mem_filter.1 hz).2 hk'', Finset.mul_sum,
      Finset.sum_congr rfl fun C' _ => Finset.mul_sum _ _ _]).trans ?_
  refine (Finset.sum_congr rfl fun C _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun C' _ => ?_
  refine (Finset.sum_congr rfl fun C _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun C _ =>
    Finset.sum_congr rfl fun z _ => (mul_assoc _ _ _).symm

/-- Values multiply where one colouring of the middle alone has both. -/
theorem weightedValue_comp_eq_mul
    (ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D'').bracket ℤ hD'')
    {B'' : (ofLinkDiagram D'').Layer 0} {k'' : PointColouring D''}
    (hk' : IsCanonicalColour D' B'.1 k') (hk'' : IsCanonicalColour D'' B''.1 k'')
    (h : ∀ (C : (ofLinkDiagram D').Layer 0) (l : PointColouring D'), IsCanonicalColour D' C.1 l →
      weightedValue w C l φ ≠ 0 →
        colourEntry l k'' (chainEntry ℤ hD' hD'' ψ 0 C B'') ≠ 0 → l = k') :
    weightedValue w B'' k'' (φ ≫ ψ) = weightedValue w B' k' φ *
      colourEntry k' k'' (chainEntry ℤ hD' hD'' ψ 0 B' B'') := by
  classical
  rw [weightedValue_comp ψ hk'', Finset.sum_eq_single_of_mem B' (Finset.mem_univ _)]
  · refine Finset.sum_eq_single_of_mem k' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk'⟩)
      fun l hl hne => ?_
    by_contra h0
    exact hne (h B' l (Finset.mem_filter.1 hl).2 (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0))
  · intro C _ hne
    refine Finset.sum_eq_zero fun l hl => ?_
    by_contra h0
    have hl := (Finset.mem_filter.1 hl).2
    obtain rfl := h C l hl (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0)
    exact hne (Subtype.ext (hk'.eq_of_isColoured hl.toIsColoured))

/-- A value that is not zero of a composite passes one colouring with both. -/
theorem exists_of_weightedValue_comp_ne_zero
    (ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D'').bracket ℤ hD'')
    {B'' : (ofLinkDiagram D'').Layer 0} {k'' : PointColouring D''}
    (hk'' : IsCanonicalColour D'' B''.1 k'') (h : weightedValue w B'' k'' (φ ≫ ψ) ≠ 0) :
    ∃ (C : (ofLinkDiagram D').Layer 0) (l : PointColouring D'), IsCanonicalColour D' C.1 l ∧
      weightedValue w C l φ ≠ 0 ∧ colourEntry l k'' (chainEntry ℤ hD' hD'' ψ 0 C B'') ≠ 0 := by
  classical
  rw [weightedValue_comp ψ hk''] at h
  obtain ⟨C, -, hC⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  exact ⟨C, l, (Finset.mem_filter.1 hl).2, left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩

variable {p : (ofLinkDiagram D').Layer 0 → PointColouring D' → Prop}

open scoped Classical in
/-- A weight restricted to a property. -/
def restrictWeight (p : (ofLinkDiagram D).Layer 0 → PointColouring D → Prop)
    (w : CanonicalWeight D) : CanonicalWeight D :=
  fun C z => if p C z then w C z else 0

/-- **A weight may be restricted to a support**: the values of a composite are those of the second
map from the values of the first, taken only where the second can have a value. -/
theorem weightedValue_restrict
    (ψ : (ofLinkDiagram D').bracket ℤ hD' ⟶ (ofLinkDiagram D'').bracket ℤ hD'')
    {B'' : (ofLinkDiagram D'').Layer 0} {k'' : PointColouring D''}
    (hk'' : IsCanonicalColour D'' B''.1 k'')
    (hp : ∀ C z, IsCanonicalColour D' C.1 z →
      colourEntry z k'' (chainEntry ℤ hD' hD'' ψ 0 C B'') ≠ 0 → p C z) :
    weightedValue (restrictWeight p fun C z => weightedValue w C z φ) B'' k'' ψ =
      weightedValue w B'' k'' (φ ≫ ψ) := by
  classical
  rw [weightedValue_comp ψ hk'', weightedValue_apply]
  refine Finset.sum_congr rfl fun C _ => Finset.sum_congr rfl fun z hz => ?_
  by_cases h : p C z
  · rw [restrictWeight, if_pos h]
  · rw [restrictWeight, if_neg h, zero_mul, not_not.1 (mt (hp C z (Finset.mem_filter.1 hz).2) h),
      mul_zero]

theorem of_restrictWeight_ne_zero {w : CanonicalWeight D'} {C : (ofLinkDiagram D').Layer 0}
    {z : PointColouring D'} (h : restrictWeight p w C z ≠ 0) : p C z := by
  classical
  by_contra hp
  exact h (if_neg hp)

open scoped Classical in
/-- The weight one at one colouring of one state. -/
def pointWeight (B : (ofLinkDiagram D).Layer 0) (k : PointColouring D) : CanonicalWeight D :=
  fun C z => if C = B ∧ z = k then 1 else 0

variable {B : (ofLinkDiagram D).Layer 0} {k : PointColouring D}

theorem eq_of_pointWeight_ne_zero {C : (ofLinkDiagram D).Layer 0} {z : PointColouring D}
    (h : pointWeight B k C z ≠ 0) : C = B ∧ z = k := by
  classical
  by_contra hne
  exact h (if_neg hne)

/-- From one canonical colouring the value is its value. -/
theorem weightedValue_pointWeight (hk : IsCanonicalColour D B.1 k) :
    weightedValue (pointWeight B k) B' k' φ = colourEntry k k' (chainEntry ℤ hD hD' φ 0 B B') := by
  classical
  rw [weightedValue_apply, Finset.sum_eq_single_of_mem B (Finset.mem_univ _) fun C _ hC =>
      Finset.sum_eq_zero fun z _ => by simp [pointWeight, hC],
    Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩) fun z _ hz => by
      simp [pointWeight, hz]]
  simp [pointWeight]

end Canon.LinkHomology

end

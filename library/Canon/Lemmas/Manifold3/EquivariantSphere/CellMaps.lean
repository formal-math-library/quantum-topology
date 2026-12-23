/-
Maps of a polyhedron built simplex by simplex.
-/
import Canon.Lemmas.Manifold3.EquivariantSphere.CellCone
import Canon.Lemmas.Topology.CellwiseHomeomorph

/-!
# Maps which keep every simplex

A map of barycentric coordinates is built on the simplices of growing dimension: given on those
with at most `k` vertices, it is continued over each simplex with one vertex more by any map of
that simplex with the given values on its boundary, for instance by the cone.  Two inverse maps
built in this way give a homeomorphism of the polyhedron of any locally finite set of simplices.

## Main definitions

* `EquivariantSphere.IsCellMap`: a map keeping the small simplices and continuous on each.
* `EquivariantSphere.extendStep`: the continuation by one dimension.

## Main results

* `EquivariantSphere.IsCellMap.extendStep`: the continuation keeps simplices.
* `EquivariantSphere.exists_homeomorph_polyhedron`: the homeomorphism of the polyhedron.
-/

open Set Filter Topology

noncomputable section

namespace EquivariantSphere

variable {V : Type*}

/-- A map which takes each simplex with at most `k` vertices into itself, continuously. -/
def IsCellMap (k : ℕ) (h : (V → ℝ) → (V → ℝ)) : Prop :=
  ∀ s : Finset V, s.card ≤ k → MapsTo h (cell s) (cell s) ∧ ContinuousOn h (cell s)

/-- The support of a point of a simplex. -/
def carrier (w : V → ℝ) : Finset V :=
  letI := Classical.propDecidable
  if h : (Function.support w).Finite then h.toFinset else ∅

/-- The map `h`, replaced by `φ s` on the points with support `s` of `k` vertices. -/
def extendStep (k : ℕ) (h : (V → ℝ) → (V → ℝ)) (φ : Finset V → (V → ℝ) → (V → ℝ))
    (w : V → ℝ) : V → ℝ :=
  if (carrier w).card = k then φ (carrier w) w else h w

variable {k : ℕ} {h h' : (V → ℝ) → (V → ℝ)} {φ φ' : Finset V → (V → ℝ) → (V → ℝ)}
  {s : Finset V} {w : V → ℝ}

/-- The support of a point lies in every simplex containing it. -/
theorem carrier_subset (hw : w ∈ cell s) : carrier w ⊆ s := by
  classical
  have hsub : Function.support w ⊆ (s : Set V) := fun v hv => by
    by_contra hs
    exact hv (hw.1 v fun h => hs (Finset.mem_coe.2 h))
  rw [carrier, dif_pos (s.finite_toSet.subset hsub)]
  exact fun v hv => Finset.mem_coe.1 (hsub ((Set.Finite.mem_toFinset _).1 hv))

/-- A coordinate off the support vanishes. -/
theorem eq_zero_of_notMem_carrier (hw : w ∈ cell s) {v : V} (hv : v ∉ carrier w) : w v = 0 := by
  classical
  by_contra h
  have hsub : Function.support w ⊆ (s : Set V) := fun u hu => by
    by_contra hs
    exact hu (hw.1 u fun h => hs (Finset.mem_coe.2 h))
  rw [carrier, dif_pos (s.finite_toSet.subset hsub)] at hv
  exact hv ((Set.Finite.mem_toFinset _).2 h)

/-- A point lies in the simplex on its support. -/
theorem mem_cell_carrier (hw : w ∈ cell s) : w ∈ cell (carrier w) :=
  mem_cell_of_subset hw (carrier_subset hw) fun _ hv => eq_zero_of_notMem_carrier hw hv

/-- Off the boundary the support is the whole simplex. -/
theorem carrier_eq_of_notMem_rim (hw : w ∈ cell s) (hr : w ∉ rim s) : carrier w = s :=
  (carrier_subset hw).antisymm fun v hv => by
    by_contra h
    exact hr ⟨hw, v, hv, eq_zero_of_notMem_carrier hw h⟩

/-- On the boundary the support is smaller. -/
theorem card_carrier_lt (hw : w ∈ rim s) : (carrier w).card < s.card := by
  classical
  refine Finset.card_lt_card ((carrier_subset hw.1).ssubset_of_ne fun he => ?_)
  obtain ⟨v, hv, h0⟩ := hw.2
  have hsub : Function.support w ⊆ (s : Set V) := fun u hu => by
    by_contra hs
    exact hu (hw.1.1 u fun h => hs (Finset.mem_coe.2 h))
  rw [← he, carrier, dif_pos (s.finite_toSet.subset hsub), Set.Finite.mem_toFinset] at hv
  exact hv h0

/-- A map keeping the small simplices keeps the boundary of a simplex with one vertex more. -/
theorem IsCellMap.mapsTo_rim (hh : IsCellMap k h) (hs : s.card ≤ k + 1) :
    MapsTo h (rim s) (rim s) := by
  classical
  rintro w ⟨hw, v, hv, h0⟩
  have hcard : (s.erase v).card ≤ k := by
    rw [Finset.card_erase_of_mem hv]
    omega
  have hwv : w ∈ cell (s.erase v) := mem_cell_of_subset hw (Finset.erase_subset v s) fun u hu => by
    by_cases huv : u = v
    · rw [huv, h0]
    · exact hw.1 u fun hus => hu (Finset.mem_erase.2 ⟨huv, hus⟩)
  have := (hh _ hcard).1 hwv
  exact ⟨cell_mono (Finset.erase_subset v s) this, v, hv, this.1 v (Finset.notMem_erase v s)⟩

/-- A map continuous on the small simplices is continuous on the boundary of one vertex more. -/
theorem IsCellMap.continuousOn_rim (hh : IsCellMap k h) (hs : s.card ≤ k + 1) :
    ContinuousOn h (rim s) := by
  classical
  have hsub : rim s ⊆ ⋃ v : s, cell (s.erase v) := fun w hw => by
    obtain ⟨hc, v, hv, h0⟩ := hw
    refine mem_iUnion.2 ⟨⟨v, hv⟩, mem_cell_of_subset hc (Finset.erase_subset v s) fun u hu => ?_⟩
    by_cases huv : u = v
    · rw [huv, h0]
    · exact hc.1 u fun hus => hu (Finset.mem_erase.2 ⟨huv, hus⟩)
  refine ((locallyFinite_of_finite _).continuousOn_iUnion (fun v => isClosed_cell _)
    fun v => (hh _ ?_).2).mono hsub
  rw [Finset.card_erase_of_mem v.2]
  omega

/-- On the small simplices the continuation is the map. -/
theorem extendStep_of_card_le (hw : w ∈ cell s) (hs : s.card ≤ k) :
    extendStep (k + 1) h φ w = h w :=
  if_neg (by have := Finset.card_le_card (carrier_subset hw); omega)

/-- On a simplex with `k + 1` vertices the continuation is the chosen map. -/
theorem extendStep_of_card_eq (heq : EqOn (φ s) h (rim s)) (hw : w ∈ cell s)
    (hs : s.card = k + 1) : extendStep (k + 1) h φ w = φ s w := by
  by_cases hr : w ∈ rim s
  · rw [heq hr, extendStep, if_neg]
    have := card_carrier_lt hr
    omega
  · rw [extendStep, carrier_eq_of_notMem_rim hw hr, if_pos hs]

/-- The continuation keeps the simplices with one vertex more. -/
theorem IsCellMap.extendStep (hh : IsCellMap k h)
    (hφ : ∀ s : Finset V, s.card = k + 1 → MapsTo (φ s) (cell s) (cell s) ∧
      ContinuousOn (φ s) (cell s) ∧ EqOn (φ s) h (rim s)) :
    IsCellMap (k + 1) (EquivariantSphere.extendStep (k + 1) h φ) := by
  intro s hs
  rcases hs.lt_or_eq with hs | hs
  · have hs' : s.card ≤ k := Nat.lt_succ_iff.1 hs
    exact ⟨fun w hw => by
      rw [extendStep_of_card_le hw hs']
      exact (hh s hs').1 hw, (hh s hs').2.congr fun w hw => extendStep_of_card_le hw hs'⟩
  · obtain ⟨hm, hc, he⟩ := hφ s hs
    exact ⟨fun w hw => by
      rw [extendStep_of_card_eq he hw hs]
      exact hm hw, hc.congr fun w hw => extendStep_of_card_eq he hw hs⟩

/-- The cone continues a map of the boundary. -/
theorem IsCellMap.coneMap (hh : IsCellMap k h) (hs : s.card ≤ k + 1) :
    MapsTo (EquivariantSphere.coneMap s h) (cell s) (cell s) ∧
      ContinuousOn (EquivariantSphere.coneMap s h) (cell s) ∧
      EqOn (EquivariantSphere.coneMap s h) h (rim s) :=
  ⟨mapsTo_coneMap (hh.mapsTo_rim hs), continuousOn_coneMap (hh.continuousOn_rim hs)
    (hh.mapsTo_rim hs), fun _ hw => coneMap_of_mem_rim hw⟩

/-- In the polyhedron of a locally finite set of simplices the simplices are a locally finite
family. -/
theorem locallyFinite_cell {T : Set (Finset V)} (hfin : ∀ v, {t ∈ T | v ∈ t}.Finite) :
    LocallyFinite fun t : T => (Subtype.val ⁻¹' cell (t : Finset V) : Set (polyhedron T)) := by
  intro w
  obtain ⟨t, -, hw⟩ := mem_iUnion₂.1 w.2
  obtain ⟨v, -, hv⟩ : ∃ v ∈ t, (w : V → ℝ) v ≠ 0 :=
    Finset.exists_ne_zero_of_sum_ne_zero (by rw [hw.2.2]; exact one_ne_zero)
  refine ⟨{u | (u : V → ℝ) v ≠ 0},
    (isOpen_ne_fun ((continuous_apply v).comp continuous_subtype_val) continuous_const).mem_nhds hv,
    ((hfin v).preimage Subtype.val_injective.injOn).subset ?_⟩
  rintro ⟨t, ht⟩ ⟨u, hut, hu⟩
  refine ⟨ht, ?_⟩
  by_contra hvt
  exact hu (hut.1 v hvt)

/-- Two inverse maps which keep every simplex are a homeomorphism of the polyhedron. -/
theorem exists_homeomorph_polyhedron {T : Set (Finset V)} (hfin : ∀ v, {t ∈ T | v ∈ t}.Finite)
    (hcard : ∀ t ∈ T, t.card ≤ k) (hh : IsCellMap k h) (hh' : IsCellMap k h')
    (hl : ∀ s : Finset V, s.card ≤ k → LeftInvOn h' h (cell s))
    (hr : ∀ s : Finset V, s.card ≤ k → LeftInvOn h h' (cell s)) :
    ∃ H : polyhedron T ≃ₜ polyhedron T,
      ∀ w, (H w : V → ℝ) = h w ∧ (H.symm w : V → ℝ) = h' w := by
  let e : ∀ t : T, (Subtype.val ⁻¹' cell (t : Finset V) : Set (polyhedron T)) ≃ₜ
      (Subtype.val ⁻¹' cell (t : Finset V) : Set (polyhedron T)) := fun t =>
    { toFun := fun w => ⟨⟨h w.1, mem_iUnion₂.2 ⟨t, t.2, (hh _ (hcard t t.2)).1 w.2⟩⟩,
        (hh _ (hcard t t.2)).1 w.2⟩
      invFun := fun w => ⟨⟨h' w.1, mem_iUnion₂.2 ⟨t, t.2, (hh' _ (hcard t t.2)).1 w.2⟩⟩,
        (hh' _ (hcard t t.2)).1 w.2⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (hl _ (hcard t t.2) w.2))
      right_inv := fun w => Subtype.ext (Subtype.ext (hr _ (hcard t t.2) w.2))
      continuous_toFun := (((hh _ (hcard t t.2)).2.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun w => w.2).subtype_mk _).subtype_mk _
      continuous_invFun := (((hh' _ (hcard t t.2)).2.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun w => w.2).subtype_mk _).subtype_mk _ }
  have hcov : ∀ w : polyhedron T, ∃ t : T, w ∈ (Subtype.val ⁻¹' cell (t : Finset V) : Set _) :=
    fun w => by
      obtain ⟨t, ht, hw⟩ := mem_iUnion₂.1 w.2
      exact ⟨⟨t, ht⟩, hw⟩
  obtain ⟨H, hH⟩ := Homeomorph.exists_homeomorph_of_locallyFinite (locallyFinite_cell hfin)
    (fun t => (isClosed_cell _).preimage continuous_subtype_val) hcov e
    (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
  refine ⟨H, fun w => ?_⟩
  obtain ⟨t, ht⟩ := hcov w
  exact ⟨congrArg Subtype.val (hH t ⟨w, ht⟩).1, congrArg Subtype.val (hH t ⟨w, ht⟩).2⟩

end EquivariantSphere

import Canon.Topology.Knot.Clasper.Move
import Canon.Lemmas.Topology.Knot.Clasper.EmptyClasper

/-!
# Surgery on the clasper without constituents

The clasper without constituents is tame in the empty union of handlebodies, surgery on it changes
nothing, and the regular neighbourhoods of its surface are empty.
-/

noncomputable section

namespace Clasper

open Set
open scoped Manifold ContDiff

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓜 : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold 𝓜 ∞ M] {P : LinkPattern 𝓜 M}

/-- A regular neighbourhood of the empty set is empty. -/
theorem eq_empty_of_isRegularNbhd_empty {X : Type*} [TopologicalSpace X] {V : Set X}
    (h : IsRegularNbhd V ∅) : V = ∅ := by
  obtain ⟨hV, -, e, -⟩ := h
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  rw [← sdiff_empty (s := V)] at hV
  have : CompactSpace ↥(V \ ∅) := isCompact_iff_compactSpace.1 hV
  have hsurj : range (fun q => ((e.symm q).2 : ℝ)) = Ico (0 : ℝ) 1 := by
    refine Subset.antisymm (range_subset_iff.2 fun q => (e.symm q).2.2) fun r hr => ?_
    exact ⟨e ((e.symm ⟨x, by simpa using hx⟩).1, ⟨r, hr⟩), by simp⟩
  have hc : IsCompact (Ico (0 : ℝ) 1) := hsurj ▸ isCompact_range (by fun_prop)
  have h1 : (1 : ℝ) ∈ Ico (0 : ℝ) 1 := by
    rw [← hc.isClosed.closure_eq, closure_Ico zero_ne_one]
    exact right_mem_Icc.2 zero_le_one
  exact lt_irrefl _ h1.2

variable [FiniteDimensional ℝ E] [SecondCountableTopology M]
  [Fact (Module.finrank ℝ E = 3)] (o : ManifoldOrientation 𝓜 M)

/-- In a regular neighbourhood of its surface, surgery on the clasper without constituents gives
back the link. -/
theorem emptyClasper_result_eq {γ : P.Link} {V : HandlebodyUnion 𝓜 M}
    (T : (emptyClasper γ).TameIn o V) (hV : IsRegularNbhd V.carrier (emptyClasper γ).surface) :
    T.result = γ.toFun := by
  rw [emptyClasper_surface] at hV
  have hV0 := eq_empty_of_isRegularNbhd_empty hV
  ext x
  obtain ⟨h, hh⟩ := T.homeo_eq (γ.toFun x) (by simp [hV0])
  show T.homeo.symm (Quot.mk _ (.inl ⟨γ.toFun x, T.link_mem x⟩)) = γ.toFun x
  rw [← hh, Homeomorph.symm_apply_apply]

/-- The clasper without constituents is tame in a regular neighbourhood of its surface. -/
theorem exists_emptyClasper_tameIn (γ : P.Link) :
    ∃ (V : HandlebodyUnion 𝓜 M) (_ : (emptyClasper γ).TameIn o V),
      IsRegularNbhd V.carrier (emptyClasper γ).surface := by
  let V : HandlebodyUnion 𝓜 M :=
    { ι := Empty
      genus := Empty.elim
      toFun := fun i => i.elim
      injective := fun x => x.1.elim
      mem_interior := fun i => i.elim }
  let T : (emptyClasper γ).TameIn o V :=
    { repl := emptyReplacement o γ
      nbhd_subset := empty_subset _
      link_mem := fun x => mem_tubeExterior_emptyReplacement o γ _
      homeo := emptySurgeryHomeo o γ
      homeo_eq := fun x _ => ⟨mem_tubeExterior_emptyReplacement o γ x, rfl⟩ }
  refine ⟨V, T, ?_⟩
  have hc : V.carrier = ∅ := by simp [V, HandlebodyUnion.carrier]
  rw [hc, emptyClasper_surface]
  have : IsEmpty (frontier (∅ : Set M)) := by simp
  have : IsEmpty ↥((∅ : Set M) \ ∅) := by simp
  exact ⟨isCompact_empty, empty_subset _, Homeomorph.empty, fun x => isEmptyElim x⟩

end Clasper

end

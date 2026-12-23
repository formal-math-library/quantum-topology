/-
The operator space of a manifold whose dimension is not two, and a mapping class of a disjoint
union that no operator space of this kind detects.
-/
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Surface.MappingClassGroup

/-!
# Operator spaces in other dimensions

`QuantumRep.OperatorSpace` is defined for an oriented manifold `S` of any dimension.  Its radical
is cut out by the orientation-preserving smooth injective maps of `S × ℝ` into `ℝ³`; such a map
has invertible differential, so when `S` is non-empty and its dimension is not two there is none,
the radical is the whole skein module and the operator space is zero.

The file also gives a mapping class that is not trivial on a manifold of any dimension: the
exchange of the two copies in the disjoint union `M ⊕ M` of a non-empty manifold with itself.

## Main results

* `QuantumRep.radical_eq_top_of_finrank_ne_three`: the radical of a non-empty manifold whose
  dimension is not three is the whole skein module.
* `QuantumRep.OperatorSpace.subsingleton_of_finrank_ne_two`: the operator space of a non-empty
  manifold whose dimension is not two is zero.
* `Surface.sumSwap`, `Surface.mk_sumSwap_ne_one`: the exchange of the two summands of `M ⊕ M` is
  an orientation-preserving diffeomorphism whose mapping class is not trivial.
-/

open scoped Manifold ContDiff

namespace QuantumRep

section Radical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The radical of the skein module of a non-empty oriented manifold whose dimension is not three
is the whole skein module: no map of the manifold into `ℝ³` has invertible differential. -/
theorem radical_eq_top_of_finrank_ne_three [Nonempty M] (o : Manifold.Orientation I M) (A : ℂˣ)
    (h : Module.finrank ℝ E ≠ 3) : radical o A = ⊤ := by
  refine radical_eq_top fun j _ _ ho => h ?_
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨B, -, -⟩ := ho x
  have h3 : Module.finrank ℝ E = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := B.finrank_eq
  rw [h3, finrank_euclideanSpace_fin]

end Radical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- The operator space of a manifold whose dimension is not two, and whose set of marked points
is not dense, is zero. -/
theorem OperatorSpace.subsingleton_of_finrank_ne_two (o : Manifold.Orientation I S) (P : Set S)
    (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) [Nonempty (punctured P)]
    (h : Module.finrank ℝ E ≠ 2) : Subsingleton (OperatorSpace o P A c d) := by
  have h3 : Module.finrank ℝ (E × ℝ) ≠ 3 := by
    rw [Module.finrank_prod, Module.finrank_self]
    omega
  have htop : relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d = ⊤ :=
    eq_top_iff.mpr ((radical_eq_top_of_finrank_ne_three _ A h3).symm.le.trans le_sup_left)
  exact Submodule.Quotient.subsingleton_iff.mpr htop

end QuantumRep

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The exchange of the two summands of the disjoint union `M ⊕ M` of a manifold without boundary
with itself, as an orientation-preserving diffeomorphism for the orientation that is `o` on both
summands. -/
def sumSwap [BoundarylessManifold I M] (o : Manifold.Orientation I M) :
    diffeoGroup (o.sum o) (∅ : Set (M ⊕ M)) :=
  ⟨Homeomorph.sumComm M M, by
    refine ⟨⟨⟨ContMDiff.swap, ContMDiff.swap, Manifold.Orientation.preserves_sumSwap o o⟩,
      fun x hx => ?_⟩, Set.image_empty _⟩
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact absurd hx (Set.notMem_empty x)⟩

/-- The exchange of the two summands maps a point of the left summand to the same point of the
right summand. -/
theorem sumSwap_apply_inl [BoundarylessManifold I M] (o : Manifold.Orientation I M) (x : M) :
    (sumSwap o : M ⊕ M ≃ₜ M ⊕ M) (Sum.inl x) = Sum.inr x :=
  rfl

/-- The mapping class of the exchange of the two summands of `M ⊕ M` is not trivial when `M` is
not empty: an isotopy cannot move a point from one summand to the other. -/
theorem mk_sumSwap_ne_one [BoundarylessManifold I M] [Nonempty M] (o : Manifold.Orientation I M) :
    (QuotientGroup.mk (sumSwap o) : Mod (o.sum o) (∅ : Set (M ⊕ M))) ≠ 1 := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  obtain ⟨F, -, hs, h0, h1⟩ := mem_smoothIsotopicToOne.mp ((QuotientGroup.eq_one_iff _).mp h)
  have hc : Continuous fun t : ℝ => F t (Sum.inl x) :=
    hs.continuous.comp (continuous_id.prodMk continuous_const)
  have hsub := (isPreconnected_range hc).subset_isClopen
    (⟨isClosed_range_inl, isOpen_range_inl⟩ : IsClopen (Set.range (Sum.inl : M → M ⊕ M)))
    ⟨F 1 (Sum.inl x), Set.mem_range_self 1, by rw [h1]; exact ⟨x, rfl⟩⟩
  obtain ⟨y, hy⟩ := hsub (Set.mem_range_self 0)
  rw [h0, sumSwap_apply_inl] at hy
  exact Sum.inl_ne_inr hy

end Surface

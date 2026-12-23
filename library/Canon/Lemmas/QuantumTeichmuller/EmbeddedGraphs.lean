/-
Lemmas on the combinatorial types of the fat graphs of a surface and on its embedded marked
graphs.
-/
import Canon.QuantumTeichmuller.EmbeddedGraphs
import Canon.Lemmas.QuantumTeichmuller.TriangulationTypes
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-!
# Combinatorial types and embedded marked graphs: lemmas

The first part describes the combinatorial type of an ideal triangulation: two triangulations
have the same type exactly when a symmetry of the Farey set carries the first to a re-indexing
of the second, and the type is unchanged by the symmetries and by re-indexing.  The second part
is on the set of embedded marked graphs given by a choice of markings: it is stable under the
symmetries, every triangulation has a re-indexing in it, and two of its elements have the same
type exactly when a symmetry carries one to the other.  The last part shows that there are
finitely many types when there are finitely many indices, and treats the examples.

## Main results

* `FareySet.IdealTriangulation.graphType_eq_iff_exists_reindex`: the types, through
  re-indexing.
* `FareySet.exists_embeddedGraphs_eq_iff`: the sets of triangulations that are sets of embedded
  marked graphs.
* `FareySet.exists_orbitQuotient_equiv_graphType`: the orbits of the symmetries on the embedded
  marked graphs are the types.
* `FareySet.finite_graphType`: there are finitely many combinatorial types.
-/

namespace FareySet

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*}

namespace IdealTriangulation

variable {T T' : IdealTriangulation G p cusp ι}

/-! ### The combinatorial type of a triangulation -/

/-- Two triangulations have the same combinatorial type exactly when a symmetry of the Farey set
carries the lifted edges of the first onto the lifted edges of the second. -/
theorem graphType_eq_iff :
    T.graphType = T'.graphType ↔
      ∃ φ : orderNormalizer G C, ∀ s : Sym2 C, (φ • T).IsEdge s ↔ T'.IsEdge s :=
  Quotient.eq (r := graphSetoid G p cusp ι)

/-- Two triangulations have the same combinatorial type exactly when a symmetry of the Farey set
carries the first to the second with its edges indexed otherwise. -/
theorem graphType_eq_iff_exists_reindex :
    T.graphType = T'.graphType ↔
      ∃ (φ : orderNormalizer G C) (π : Equiv.Perm ι), φ • T = T'.reindex π := by
  rw [graphType_eq_iff]
  constructor
  · rintro ⟨φ, h⟩
    obtain ⟨π, hπ⟩ := exists_reindex_of_isEdge_iff h
    exact ⟨φ, π, hπ⟩
  · rintro ⟨φ, π, h⟩
    exact ⟨φ, fun s => by rw [h, isEdge_reindex_iff]⟩

/-- The image of a triangulation under a symmetry of the Farey set has the same combinatorial
type. -/
theorem graphType_smul (φ : orderNormalizer G C) (T : IdealTriangulation G p cusp ι) :
    (φ • T).graphType = T.graphType :=
  graphType_eq_iff.mpr ⟨φ⁻¹, fun s => by rw [inv_smul_smul]⟩

/-- A triangulation with its edges indexed otherwise has the same combinatorial type. -/
theorem graphType_reindex (T : IdealTriangulation G p cusp ι) (π : Equiv.Perm ι) :
    (T.reindex π).graphType = T.graphType :=
  graphType_eq_iff.mpr ⟨1, fun s => by rw [one_smul, isEdge_reindex_iff]⟩

/-- Two triangulations with the same class in the modular groupoid have the same combinatorial
type: a marked graph has an underlying graph. -/
theorem graphType_eq_of_modularClass_eq (h : T.modularClass = T'.modularClass) :
    T.graphType = T'.graphType := by
  obtain ⟨φ, rfl⟩ := modularClass_eq_iff.mp h
  exact (graphType_smul φ T).symm

end IdealTriangulation

open IdealTriangulation

/-- Every combinatorial type is the type of a triangulation. -/
theorem exists_graphType_eq (t : GraphType G p cusp ι) :
    ∃ T : IdealTriangulation G p cusp ι, T.graphType = t :=
  Quotient.exists_rep t

/-! ### Embedded marked graphs -/

section Embedded

variable {T T' : IdealTriangulation G p cusp ι} {m : ∀ t : GraphType G p cusp ι, t.Marking}

/-- A triangulation is an embedded marked graph for the choice `m` exactly when its class in the
modular groupoid is the marking chosen for its combinatorial type. -/
theorem mem_embeddedGraphs_iff :
    T ∈ embeddedGraphs m ↔ T.modularClass = (m T.graphType).1 :=
  Iff.rfl

/-- The symmetries of the Farey set map the set of embedded marked graphs to itself. -/
theorem smul_mem_embeddedGraphs_iff (φ : orderNormalizer G C) :
    φ • T ∈ embeddedGraphs m ↔ T ∈ embeddedGraphs m := by
  rw [mem_embeddedGraphs_iff, mem_embeddedGraphs_iff, modularClass_smul, graphType_smul]

/-- Every combinatorial type is the type of an embedded marked graph. -/
theorem exists_mem_embeddedGraphs_graphType_eq (m : ∀ t : GraphType G p cusp ι, t.Marking)
    (t : GraphType G p cusp ι) : ∃ T ∈ embeddedGraphs m, T.graphType = t := by
  obtain ⟨T, hT, hTa⟩ := (m t).2
  refine ⟨T, ?_, hT⟩
  rw [mem_embeddedGraphs_iff, hT, hTa]

/-- Two embedded marked graphs of the same combinatorial type differ by a symmetry of the Farey
set. -/
theorem exists_smul_eq_of_mem_embeddedGraphs (hT : T ∈ embeddedGraphs m)
    (hT' : T' ∈ embeddedGraphs m) (h : T.graphType = T'.graphType) :
    ∃ φ : orderNormalizer G C, φ • T = T' := by
  apply modularClass_eq_iff.mp
  rw [mem_embeddedGraphs_iff] at hT hT'
  rw [hT, hT', h]

/-- Two embedded marked graphs have the same combinatorial type exactly when a symmetry of the
Farey set carries the first to the second. -/
theorem graphType_eq_iff_of_mem_embeddedGraphs (hT : T ∈ embeddedGraphs m)
    (hT' : T' ∈ embeddedGraphs m) :
    T.graphType = T'.graphType ↔ ∃ φ : orderNormalizer G C, φ • T = T' :=
  ⟨exists_smul_eq_of_mem_embeddedGraphs hT hT', fun ⟨φ, h⟩ => by rw [← h, graphType_smul]⟩

/-- An embedded marked graph with its edges indexed otherwise is an embedded marked graph exactly
when a symmetry of the graph moves the indices in this way. -/
theorem reindex_mem_embeddedGraphs_iff (hT : T ∈ embeddedGraphs m) (π : Equiv.Perm ι) :
    T.reindex π ∈ embeddedGraphs m ↔ ∃ φ : orderNormalizer G C, φ • T = T.reindex π := by
  constructor
  · intro h
    exact exists_smul_eq_of_mem_embeddedGraphs hT h (graphType_reindex T π).symm
  · rintro ⟨φ, h⟩
    rw [← h, smul_mem_embeddedGraphs_iff]
    exact hT

/-- Every triangulation becomes an embedded marked graph when its edges are indexed suitably. -/
theorem exists_reindex_mem_embeddedGraphs (m : ∀ t : GraphType G p cusp ι, t.Marking)
    (T : IdealTriangulation G p cusp ι) : ∃ π : Equiv.Perm ι, T.reindex π ∈ embeddedGraphs m := by
  obtain ⟨T', hT', ht⟩ := exists_mem_embeddedGraphs_graphType_eq m T.graphType
  obtain ⟨φ, π, h⟩ := graphType_eq_iff_exists_reindex.mp ht
  exact ⟨π, by rw [← h, smul_mem_embeddedGraphs_iff]; exact hT'⟩

/-- Every triangulation is an embedded marked graph for some choice of markings. -/
theorem exists_mem_embeddedGraphs (T : IdealTriangulation G p cusp ι) :
    ∃ m : ∀ t : GraphType G p cusp ι, t.Marking, T ∈ embeddedGraphs m := by
  classical
  refine ⟨fun t => if h : T.graphType = t then ⟨T.modularClass, T, h, rfl⟩
    else ⟨(Quotient.out t).modularClass, Quotient.out t, Quotient.out_eq t, rfl⟩, ?_⟩
  rw [mem_embeddedGraphs_iff, dif_pos rfl]

/-- The sets of embedded marked graphs, for all the choices of markings, are the sets of
triangulations that are stable under the symmetries of the Farey set, contain a triangulation
of every combinatorial type, and in which two triangulations of the same type differ by a
symmetry. -/
theorem exists_embeddedGraphs_eq_iff (Γ : Set (IdealTriangulation G p cusp ι)) :
    (∃ m : ∀ t : GraphType G p cusp ι, t.Marking, embeddedGraphs m = Γ) ↔
      (∀ φ : orderNormalizer G C, ∀ T ∈ Γ, φ • T ∈ Γ) ∧
      (∀ t : GraphType G p cusp ι, ∃ T ∈ Γ, T.graphType = t) ∧
      ∀ T ∈ Γ, ∀ T' ∈ Γ, T.graphType = T'.graphType →
        ∃ φ : orderNormalizer G C, φ • T = T' := by
  constructor
  · rintro ⟨m, rfl⟩
    exact ⟨fun φ T hT => (smul_mem_embeddedGraphs_iff φ).mpr hT,
      exists_mem_embeddedGraphs_graphType_eq m,
      fun T hT T' hT' h => exists_smul_eq_of_mem_embeddedGraphs hT hT' h⟩
  · rintro ⟨h1, h2, h3⟩
    choose r hr hrt using h2
    refine ⟨fun t => ⟨(r t).modularClass, r t, hrt t, rfl⟩, ?_⟩
    ext T
    rw [mem_embeddedGraphs_iff]
    change T.modularClass = (r T.graphType).modularClass ↔ _
    rw [modularClass_eq_iff]
    constructor
    · rintro ⟨φ, hφ⟩
      have h4 := h1 φ⁻¹ _ (hr T.graphType)
      rwa [← hφ, inv_smul_smul] at h4
    · intro hT
      exact h3 T hT _ (hr T.graphType) (hrt T.graphType).symm

/-- **The orbits of the mapping classes on the embedded marked graphs are the combinatorial
types.**  The set of embedded marked graphs is stable under the symmetries of the Farey set,
and the combinatorial type gives a bijection of the set of its orbits onto the set of the
types. -/
theorem exists_orbitQuotient_equiv_graphType (m : ∀ t : GraphType G p cusp ι, t.Marking) :
    ∃ Γ : SubMulAction (orderNormalizer G C) (IdealTriangulation G p cusp ι),
      (Γ : Set (IdealTriangulation G p cusp ι)) = embeddedGraphs m ∧
      ∃ e : MulAction.orbitRel.Quotient (orderNormalizer G C) Γ ≃ GraphType G p cusp ι,
        ∀ T : Γ, e (Quotient.mk'' T) = (T : IdealTriangulation G p cusp ι).graphType := by
  let Γ : SubMulAction (orderNormalizer G C) (IdealTriangulation G p cusp ι) :=
    { carrier := embeddedGraphs m
      smul_mem' := fun φ T hT => (smul_mem_embeddedGraphs_iff φ).mpr hT }
  have hwd : ∀ a b : Γ, (MulAction.orbitRel (orderNormalizer G C) Γ) a b →
      (a : IdealTriangulation G p cusp ι).graphType =
        (b : IdealTriangulation G p cusp ι).graphType := by
    rintro a b ⟨φ, rfl⟩
    exact graphType_smul φ _
  refine ⟨Γ, rfl, Equiv.ofBijective (Quotient.lift
    (fun T : Γ => (T : IdealTriangulation G p cusp ι).graphType) hwd) ⟨?_, ?_⟩, fun T => rfl⟩
  · intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro h
        obtain ⟨φ, hφ⟩ := exists_smul_eq_of_mem_embeddedGraphs a.2 b.2 h
        exact Quotient.sound ⟨φ⁻¹, Subtype.ext (by
          change φ⁻¹ • (b : IdealTriangulation G p cusp ι) = a
          rw [← hφ, inv_smul_smul])⟩
  · intro t
    obtain ⟨T, hT, rfl⟩ := exists_mem_embeddedGraphs_graphType_eq m t
    exact ⟨Quotient.mk'' ⟨T, hT⟩, rfl⟩

/-- The markings of the combinatorial type of a triangulation are the classes, in the modular
groupoid, of the triangulation with its edges indexed in all ways. -/
theorem exists_marking_eq_iff (T : IdealTriangulation G p cusp ι)
    (a : modularGroupoid G p cusp ι) :
    (∃ b : T.graphType.Marking, b.1 = a) ↔
      ∃ π : Equiv.Perm ι, a = (T.reindex π).modularClass := by
  constructor
  · rintro ⟨⟨_, T', hT', rfl⟩, rfl⟩
    obtain ⟨φ, π, h⟩ := graphType_eq_iff_exists_reindex.mp hT'
    exact ⟨π, by rw [← h, modularClass_smul]⟩
  · rintro ⟨π, rfl⟩
    exact ⟨⟨_, T.reindex π, graphType_reindex T π, rfl⟩, rfl⟩

/-- **The choice of the markings is harmless.**  For two choices of markings there is, for
every combinatorial type, a permutation of the indices such that re-indexing by it maps the
embedded marked graphs of this type for the first choice onto those for the second. -/
theorem exists_perm_forall_mem_embeddedGraphs_iff (m m' : ∀ t : GraphType G p cusp ι, t.Marking) :
    ∃ π : GraphType G p cusp ι → Equiv.Perm ι, ∀ T : IdealTriangulation G p cusp ι,
      T ∈ embeddedGraphs m ↔ T.reindex (π T.graphType) ∈ embeddedGraphs m' := by
  choose r hr hrt using exists_mem_embeddedGraphs_graphType_eq m
  choose π hπ using fun t => exists_reindex_mem_embeddedGraphs m' (r t)
  refine ⟨π, fun T => ?_⟩
  constructor
  · intro hT
    obtain ⟨φ, hφ⟩ := exists_smul_eq_of_mem_embeddedGraphs (hr T.graphType) hT (hrt T.graphType)
    have h3 : T.reindex (π T.graphType) = φ • (r T.graphType).reindex (π T.graphType) := by
      rw [smul_reindex, hφ]
    rw [h3, smul_mem_embeddedGraphs_iff]
    exact hπ _
  · intro hT
    have h1 : ((r T.graphType).reindex (π T.graphType)).graphType =
        (T.reindex (π T.graphType)).graphType := by
      rw [graphType_reindex, graphType_reindex, hrt]
    obtain ⟨φ, hφ⟩ := exists_smul_eq_of_mem_embeddedGraphs (hπ T.graphType) hT h1
    rw [smul_reindex] at hφ
    have h2 := reindex_injective _ hφ
    rw [← h2, smul_mem_embeddedGraphs_iff]
    exact hr _

end Embedded

/-! ### Finiteness -/

/-- **There are finitely many combinatorial types.**  A surface whose ideal triangulations have
finitely many edges has finitely many combinatorial types of three-valent fat graphs. -/
theorem finite_graphType [Finite ι] : Finite (GraphType G p cusp ι) :=
  finite_quotient_of_forall_smul (graphSetoid G p cusp ι) fun φ T =>
    Quotient.exact (graphType_smul φ T)

/-- The modular groupoid of a surface whose ideal triangulations have finitely many edges has
finitely many objects. -/
theorem finite_modularGroupoid [Finite ι] : Finite (modularGroupoid G p cusp ι) :=
  finite_quotient_of_forall_smul (modularSetoid G p cusp ι) fun φ T =>
    Quotient.exact (modularClass_smul φ T)

/-! ### The triangle -/

namespace Polygon

/-- The triangle has one combinatorial type: every ideal triangulation of the triangle has the
type of the triangle. -/
theorem graphType_eq_triangle
    (T : ModelTriangulation (⊥ : Subgroup (Equiv.Perm (Fin 3))) (Fin 3) (Fin 3)) :
    T.graphType = triangle.graphType := by
  obtain ⟨α, rfl⟩ := exists_eq_triangle_reindex T
  exact graphType_reindex triangle α

/-- If the triangle with its sides indexed through `π` is an embedded marked graph, then the
triangle with its sides indexed through `σ` is one exactly when `σ` and `π` have the same
sign. -/
theorem reindex_triangle_mem_embeddedGraphs_iff {m : ∀ t : GraphType _ _ _ (Fin 3), t.Marking}
    {π : Equiv.Perm (Fin 3)} (hπ : triangle.reindex π ∈ embeddedGraphs m)
    (σ : Equiv.Perm (Fin 3)) :
    triangle.reindex σ ∈ embeddedGraphs m ↔ Equiv.Perm.sign σ = Equiv.Perm.sign π := by
  have h1 : triangle.reindex σ = (triangle.reindex π).reindex (π⁻¹ * σ) := by
    rw [reindex_reindex, mul_inv_cancel_left]
  rw [h1, reindex_mem_embeddedGraphs_iff hπ, ← h1]
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨ρ, hρ⟩ := exists_eq_triangle_reindex (φ • triangle)
    have h2 := (exists_smul_triangle_eq_reindex_iff ρ).mp ⟨φ, hρ⟩
    rw [smul_reindex, hρ, reindex_reindex] at hφ
    rw [← (reindex_eq_reindex_iff triangle _ _).mp hφ, Equiv.Perm.sign_mul, h2, one_mul]
  · intro h
    have h2 : Equiv.Perm.sign (σ * π⁻¹) = 1 := by
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, h, Int.units_mul_self]
    obtain ⟨φ, hφ⟩ := (exists_smul_triangle_eq_reindex_iff _).mpr h2
    exact ⟨φ, by rw [smul_reindex, hφ, reindex_reindex, inv_mul_cancel_right]⟩

end Polygon

end FareySet

/-
Morphisms between two vertices pulled back along smooth maps of parameters.
-/
import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.SimplexSquash
import Canon.Lemmas.CobordismProgram.StructuredFamily.Support
import Canon.Lemmas.StableMappingClass.Classifying.Proofs.Parametrisations

/-!
# Squashing families of morphisms

The families of bordisms between two constant families pull back along all smooth maps of extended
simplices, and so along the squashes, whose full form has relatively compact image.  A family
pulled back along such a map uses finitely many coordinates over all parameters, and the squashes
fix the vertices.

## Main results

* `StableMappingClass.Classifying.IsHomGraph.reparam`
* `StableMappingClass.Classifying.IsHomGraph.exists_support_of_isCompact`
* `StableMappingClass.Classifying.squashGraph_map`
-/

open CategoryTheory Bundle Set Filter Topology HigherBord CobordismProgram
open CobordismProgram.CutsResolution
open StableMappingClass.PositiveBoundary (slice mem_slice_iff slice_preimage_reparam)
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Classifying

variable {X : Type} {F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] {d l m : ℕ} {A B : CobObj F E d 0}
  {G : Set (GraphInf F E 1 l)}

/-- A constant family is the same at every parameter. -/
theorem mem_constObj_reparam (P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ)
    (hP : ∀ x, ∑ j, P x j = ∑ i, x i) (A : CobObj F E d 0) (z : GraphInf F E 1 m) :
    reparamGraph P hP z ∈ (constObj A l).cylinder ↔ z ∈ (constObj A m).cylinder :=
  Iff.of_eq (congrArg (· ∈ A.cylinder)
    (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl :
      GraphInf.map (fun _ => (0 : Fin 1)) (reparamGraph P hP z) =
        GraphInf.map (fun _ => (0 : Fin 1)) z))

/-- **Families of morphisms pull back along smooth maps of parameters.** -/
theorem IsHomGraph.reparam (h : IsHomGraph A B l G) {P : (Fin (m + 1) → ℝ) → Fin (l + 1) → ℝ}
    (hPs : ContDiff ℝ ∞ P) (hP : ∀ x, ∑ j, P x j = ∑ i, x i) :
    IsHomGraph A B m (reparamGraph P hP ⁻¹' G) := by
  obtain ⟨W, rfl⟩ := h
  have hA : ∀ s : ExtSimplex m,
      (constObj A l).time (ExtSimplex.reparam P hP s) = (constObj A m).time s := fun s => by
    rw [constObj_time, constObj_time]
  have hB : ∀ s : ExtSimplex m,
      (constObj B l).time (ExtSimplex.reparam P hP s) = (constObj B m).time s := fun s => by
    rw [constObj_time, constObj_time]
  have hc : Continuous (ExtSimplex.reparam P hP) :=
    Continuous.subtype_mk (hPs.continuous.comp continuous_subtype_val) _
  refine ⟨{
    graph := reparamGraph P hP ⁻¹' W.graph
    time_lt := fun s => hA s ▸ hB s ▸ W.time_lt _
    time_le_graphTime := fun z hz => (hA _).symm.trans_le (W.time_le_graphTime _ hz)
    graphTime_le_time := fun z hz => (W.graphTime_le_time _ hz).trans_eq (hB _)
    collar_left := ?_
    collar_right := ?_
    isFamily := ?_ }, rfl⟩
  · obtain ⟨ε, hε, hpos, h⟩ := W.collar_left
    exact ⟨_, hε.comp hc, fun s => hpos _, fun z h₁ h₂ =>
      (h (reparamGraph P hP z) ((hA _).trans_le h₁)
        (lt_of_lt_of_eq h₂ (by rw [← hA]; rfl))).trans (mem_constObj_reparam P hP A z)⟩
  · obtain ⟨ε, hε, hpos, h⟩ := W.collar_right
    exact ⟨_, hε.comp hc, fun s => hpos _, fun z h₁ h₂ =>
      (h (reparamGraph P hP z) (h₁.trans_eq (hB _).symm)
        (lt_of_eq_of_lt (by rw [← hB]; rfl) h₂)).trans (mem_constObj_reparam P hP B z)⟩
  · have e : {q : (Fin 1 → ℝ) × ExtSimplex m | (q.1, ExtSimplex.reparam P hP q.2) ∈
        timeSlab (constObj A l).time (constObj B l).time} =
        timeSlab (constObj A m).time (constObj B m).time := by
      ext q
      show ((constObj A l).time _ < q.1 0 ∧ q.1 0 < (constObj B l).time _) ↔ _
      rw [hA, hB]
      rfl
    convert W.isFamily.reparam hPs hP using 1
    · exact e.symm
    · rw [preimage_inter]
      exact congrArg (reparamGraph P hP ⁻¹' W.graph ∩ ·)
        (ext fun z => (Set.ext_iff.1 e z.1.1.2).symm)

/-- **A family of morphisms is supported below some index over a compact set of parameters.** -/
theorem IsHomGraph.exists_support_of_isCompact (h : IsHomGraph A B l G) {K : Set (ExtSimplex l)}
    (hK : IsCompact K) : ∃ n, IsSupportedBelow n (G ∩ {z | z.1.1.2.2 ∈ K}) := by
  obtain ⟨W, rfl⟩ := h
  obtain ⟨n₁, h₁⟩ := W.isFamily.exists_support_of_isCompact
    (isOpen_timeSlab (constObj A l).continuous_time (constObj B l).continuous_time) hK
  obtain ⟨n₂, h₂⟩ := (constObj A l).isFamily.exists_support_of_isCompact isOpen_univ hK
  obtain ⟨n₃, h₃⟩ := (constObj B l).isFamily.exists_support_of_isCompact isOpen_univ hK
  refine ⟨_, ((h₁.union h₂).union h₃).mono le_rfl fun z hz => ?_⟩
  rcases (W.time_le_graphTime z hz.1).eq_or_lt with ha | ha
  · obtain ⟨ε, -, hε, hc⟩ := W.collar_left
    exact .inl (.inr ⟨(hc z ha.le (by linarith [hε (graphParam z)])).1 hz.1, hz.2⟩)
  rcases (W.graphTime_le_time z hz.1).eq_or_lt with hb | hb
  · obtain ⟨ε, -, hε, hc⟩ := W.collar_right
    exact .inr ⟨(hc z hb.le (by linarith [hε (graphParam z)])).1 hz.1, hz.2⟩
  exact .inl (.inl ⟨⟨hz.1, ha, hb⟩, hz.2⟩)

/-- A family of morphisms over the point is supported below some index. -/
theorem IsHomGraph.exists_support_zero {G : Set (GraphInf F E 1 0)} (h : IsHomGraph A B 0 G) :
    ∃ n, IsSupportedBelow n G := by
  obtain ⟨n, hn⟩ := h.exists_support_of_isCompact (K := univ) isCompact_univ
  exact ⟨n, by simpa using hn⟩

/-- The graph pulled back along the squash with the values `τ` at the vertices. -/
def squashGraph (τ : Fin (l + 1) → ℝ) (G : Set (GraphInf F E 1 l)) : Set (GraphInf F E 1 l) :=
  reparamGraph (squashMap τ) (sum_squashMap τ) ⁻¹' G

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- Without values the squash changes nothing. -/
theorem squashGraph_zero (G : Set (GraphInf F E 1 l)) : squashGraph (fun _ => 0) G = G := by
  ext z
  exact Iff.of_eq (congrArg (· ∈ G)
    (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (ExtSimplex.ext (squashMap_zero _)))) rfl) rfl :
      reparamGraph (squashMap fun _ => 0) (sum_squashMap _) z = z))

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- The squash commutes with monotone maps of vertices. -/
theorem squashGraph_map {f : Fin (m + 1) → Fin (l + 1)} (hf : Monotone f) (τ : Fin (l + 1) → ℝ)
    (G : Set (GraphInf F E 1 l)) :
    GraphInf.map f ⁻¹' squashGraph τ G = squashGraph (τ ∘ f) (GraphInf.map f ⁻¹' G) := by
  ext z
  exact Iff.of_eq (congrArg (· ∈ G)
    (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (map_squash hf τ z.1.1.2.2).symm)) rfl) rfl :
      reparamGraph (squashMap τ) (sum_squashMap τ) (GraphInf.map f z) =
        GraphInf.map f (reparamGraph (squashMap (τ ∘ f)) (sum_squashMap (τ ∘ f)) z)))

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- The squash keeps the members at the vertices. -/
theorem squashGraph_vertex (τ : Fin (l + 1) → ℝ) (G : Set (GraphInf F E 1 l)) (v : Fin (l + 1)) :
    GraphInf.map (fun _ : Fin 1 => v) ⁻¹' squashGraph τ G =
      GraphInf.map (fun _ : Fin 1 => v) ⁻¹' G := by
  rw [squashGraph_map monotone_const]
  ext z
  exact Iff.of_eq (congrArg (· ∈ GraphInf.map (fun _ : Fin 1 => v) ⁻¹' G)
    (Prod.ext (Prod.ext (Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))) rfl) rfl :
      reparamGraph (squashMap (τ ∘ fun _ : Fin 1 => v)) (sum_squashMap _) z = z))

omit [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] in
/-- The slices of a squash. -/
theorem slice_squashGraph (τ : Fin (l + 1) → ℝ) (G : Set (GraphInf F E 1 l)) (s : ExtSimplex l) :
    slice (squashGraph τ G) s = slice G (squash τ s) :=
  slice_preimage_reparam _ _ G s

/-- A squash of a family of morphisms is one. -/
theorem IsHomGraph.squashed (h : IsHomGraph A B l G) (τ : Fin (l + 1) → ℝ) :
    IsHomGraph A B l (squashGraph τ G) :=
  h.reparam (contDiff_squashMap τ) (sum_squashMap τ)

/-- The full squash of a family of morphisms is supported below some index. -/
theorem IsHomGraph.exists_support_squashed (h : IsHomGraph A B l G) :
    ∃ n, IsSupportedBelow n (squashGraph (fun _ => 1) G) := by
  obtain ⟨K, hK, hKs⟩ := exists_isCompact_range_squash_one l
  obtain ⟨n, hn⟩ := h.exists_support_of_isCompact hK
  exact ⟨n, fun z hz i hi =>
    hn (reparamGraph (squashMap fun _ => 1) (sum_squashMap _) z) ⟨hz, hKs z.1.1.2.2⟩ i hi⟩

end StableMappingClass.Classifying

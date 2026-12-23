/-
Curves, parallel vectors and homology bases on the theta graph times the circle.
-/
import Canon.Lemmas.Triangulation.ThetaCircleHomology

/-!
# Torsion data on the theta graph times the circle

For the representation onto the four group followed by a homomorphism with the values of the
adjoint representation on the half turns: loops along the circuits, parallel vectors over the
tori, signs of fundamental cycles and homology bases, in the form in which they enter the torsion with
respect to curves on the tori.

* `ThetaCircle.exists_torsionData`: the data.
-/

noncomputable section

open CategoryTheory Matrix Set
open scoped MatrixGroups unitInterval

namespace ThetaCircle

/-- The axis over each torus, with the signs that make it parallel. -/
def parallelVector (φ : Fin 12 → Fin 3 → ℂˣ) (c : Fin 3) (v : Fin 12) : Fin 3 → ℂ :=
  ((φ v c : ℂ) * sectionSign c v) • axis c

theorem parallelVector_ne_zero (φ : Fin 12 → Fin 3 → ℂˣ) (c : Fin 3) (v : Fin 12) :
    parallelVector φ c v ≠ 0 := by
  refine smul_ne_zero (mul_ne_zero (Units.ne_zero _) ?_) ?_
  · unfold sectionSign
    split_ifs <;> simp
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    fin_cases c <;> simp [axis] at h0 h1

/-- Loops, parallel vectors, fundamental cycles and homology bases for the three tori. -/
theorem exists_torsionData
    (f : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ →* Matrix.GeneralLinearGroup (Fin 3) ℂ)
    (hf₁ : f (halfTurn false : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      spectral.toHomUnits firstSigns)
    (hf₂ : f (halfTurn true : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
      spectral.toHomUnits secondSigns) :
    ∃ (γ : ∀ x, Path.Homotopic.Quotient base x) (N : ℕ → ℕ)
      (_ : ∀ k, triangulation.Simplex k × Fin 3 ≃ Fin (N k))
      (h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then 3 else 0)) ℂ
        ((triangulation.twistedChainComplex (f.comp fourGroupHom) γ).homology k))
      (u : Fin 3 → Fin 12 → Fin 3 → ℂ)
      (c : Fin 3 → C(Circle, Space)) (ε : Fin 3 → triangulation.Simplex 2 → ℤ)
      (z₁ : Fin 3 → (triangulation.twistedChainComplex (f.comp fourGroupHom) γ).cycles 1)
      (z₂ : Fin 3 → (triangulation.twistedChainComplex (f.comp fourGroupHom) γ).cycles 2),
      (∀ i, ∀ x ∈ surface i, ∃ s ∈ triangulation.faces,
        triangulation.toHomeomorph ''
            {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s} ⊆ surface i ∧
          x ∈ triangulation.toHomeomorph ''
            {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s}) ∧
      (∀ i x, triangulation.vertex x ∈ surface i → u i x ≠ 0) ∧
      (∀ i x y, {x, y} ∈ triangulation.faces → triangulation.toHomeomorph ''
            {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace {x, y}} ⊆ surface i →
        ((f (fourGroupHom (triangulation.edgeLoop γ x y)) : Matrix (Fin 3) (Fin 3) ℂ)) *ᵥ u i x =
          u i y) ∧
      (∀ i, (∀ k : Fin (circuitLength i + 1), {circuit i k, circuit i (k + 1)} ∈ triangulation.faces ∧
          triangulation.toHomeomorph ''
            {p | (p : Fin 12 → ℝ) ∈
              AbstractSimplicialComplex.closedFace {circuit i k, circuit i (k + 1)}} ⊆ surface i ∧
          c i (Circle.exp (2 * Real.pi * ((k : ℝ) / (circuitLength i + 1)))) = triangulation.vertex (circuit i k) ∧
          ∀ s : I, c i (Circle.exp (2 * Real.pi * (((k : ℝ) + s) / (circuitLength i + 1)))) ∈
            triangulation.toHomeomorph ''
              {p | (p : Fin 12 → ℝ) ∈
                AbstractSimplicialComplex.closedFace {circuit i k, circuit i (k + 1)}}) ∧
        (∀ θ, ∃ k, (c i θ : Fin 12 → ℝ) ∈
          AbstractSimplicialComplex.closedFace {circuit i k, circuit i (k + 1)}) ∧
        ∀ s, (triangulation.toHomeomorph ''
            {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1} ⊆ surface i →
              ε i s = 1 ∨ ε i s = -1) ∧
          (¬triangulation.toHomeomorph ''
            {p | (p : Fin 12 → ℝ) ∈ AbstractSimplicialComplex.closedFace s.1} ⊆ surface i →
              ε i s = 0)) ∧
      ∀ i, ((triangulation.twistedChainComplex (f.comp fourGroupHom) γ).iCycles 1).hom (z₁ i) =
          (fun q => ∑ k, if q.1.1 = {circuit i k, circuit i (k + 1)} then
            (if circuit i k < circuit i (k + 1) then 1 else -1) * u i (q.1.vertex 0) q.2 else 0) ∧
        ((triangulation.twistedChainComplex (f.comp fourGroupHom) γ).homologyπ 1).hom (z₁ i) =
          h 1 (Fin.cast (by simp) i) ∧
        ((triangulation.twistedChainComplex (f.comp fourGroupHom) γ).iCycles 2).hom (z₂ i) =
          (fun q => (ε i q.1 : ℂ) * u i (q.1.vertex 0) q.2) ∧
        ((triangulation.twistedChainComplex (f.comp fourGroupHom) γ).homologyπ 2).hom (z₂ i) =
          h 2 (Fin.cast (by simp) i) := by
  let γ : ∀ x, Path.Homotopic.Quotient base x := fun x =>
    Path.Homotopic.Quotient.mk (joined_base x).somePath
  obtain ⟨φ, hφ, hρ⟩ := exists_phases f hf₁ hf₂ γ
  obtain ⟨z₁, h₁, hz₁⟩ := exists_basis_one (f.comp fourGroupHom) γ hφ hρ
  obtain ⟨z₂, h₂, hz₂⟩ := exists_basis_two (f.comp fourGroupHom) γ hφ hρ
  have h0 := subsingleton_homology_zero (f.comp fourGroupHom) γ hφ hρ
  have h3 := fun n => subsingleton_homology_of_three_le (f.comp fourGroupHom) γ (n := n + 3)
    (Nat.le_add_left 3 n)
  let h : ∀ k, Module.Basis (Fin (if k = 1 ∨ k = 2 then 3 else 0)) ℂ
      ((triangulation.twistedChainComplex (f.comp fourGroupHom) γ).homology k) := fun k =>
    match k with
    | 0 => (Module.Basis.empty _ : Module.Basis (Fin 0) ℂ _).reindex (finCongr (by simp))
    | 1 => h₁.reindex (finCongr (by simp))
    | 2 => h₂.reindex (finCongr (by simp))
    | n + 3 =>
      haveI := h3 n
      (Module.Basis.empty _ : Module.Basis (Fin 0) ℂ _).reindex (finCongr (by simp))
  choose l hl hl' using exists_circuitLoop
  let ε : Fin 3 → triangulation.Simplex 2 → ℤ := fun c s =>
    cycleSign c ((Equiv.ofBijective triangleCell bijective_triangleCell).symm s)
  have hε : ∀ c j, ε c (triangleCell j) = cycleSign c j := fun c j =>
    congrArg (cycleSign c) (Equiv.ofBijective_symm_apply_apply _ bijective_triangleCell j)
  refine ⟨γ, fun k => Nat.card (triangulation.Simplex k × Fin 3),
    fun k => Finite.equivFin _, h, parallelVector φ, l, ε, z₁, z₂,
    fun i x hx => ?_, fun i x _ => parallelVector_ne_zero φ i x, fun i x y hxy hA => ?_,
    fun i => ⟨fun k => ⟨(circuit_edge i k).1,
      (carrier_subset_iff i (circuit_edge i k).1).2 (circuit_edge i k).2, ?_, fun s => ?_⟩,
      hl' i, fun s => ?_⟩, fun i => ⟨?_, ?_, ?_, ?_⟩⟩
  · obtain ⟨s, hs, hsA, hxs⟩ := exists_face_subset_surface i hx
    exact ⟨s, hs, (carrier_subset_iff i hs).2 hsA, ⟨x, hxs, rfl⟩⟩
  · obtain ⟨s, hs, hsc⟩ := hρ x y hxy
    change (f.comp fourGroupHom (triangulation.edgeLoop γ x y) : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ _ = _
    rw [hs, parallelVector, Matrix.mulVec_smul, spectral_axis, smul_smul, hsc, parallelVector]
    congr 1
    have hsign : (Certificate.edgeSign i x y : ℂ) * sectionSign i x = sectionSign i y := by
      exact_mod_cast sectionSign_parallel y x i hxy ((carrier_subset_iff i hxy).1 hA)
    have hu : (φ x i : ℂ) * φ x i = 1 := by
      rw [← Units.val_mul, show φ x i * φ x i = 1 from congrFun (hφ x) i, Units.val_one]
    linear_combination (φ y i : ℂ) * hsign +
      ((φ y i : ℂ) * Certificate.edgeSign i x y * sectionSign i x) * hu
  · have e := hl i k 0
    rw [Path.source] at e
    simpa using e
  · rw [hl i k s]
    refine ⟨triangulation.edgePath (circuit_edge i k).1 s, ?_, rfl⟩
    show (1 - (s : ℝ)) • (complex.vertex (circuit i k) : Fin 12 → ℝ) +
      (s : ℝ) • (complex.vertex (circuit i (k + 1)) : Fin 12 → ℝ) ∈
        AbstractSimplicialComplex.closedFace {circuit i k, circuit i (k + 1)}
    rw [AbstractSimplicialComplex.coe_vertex, AbstractSimplicialComplex.coe_vertex]
    exact AbstractSimplicialComplex.convex_closedFace _
      (AbstractSimplicialComplex.single_mem_closedFace (Finset.mem_insert_self _ _))
      (AbstractSimplicialComplex.single_mem_closedFace
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
  · obtain ⟨j, rfl⟩ := bijective_triangleCell.2 s
    rw [hε]
    exact ⟨fun hA => (cycleSign_support j i).1 ((carrier_subset_iff i (triangleCell j).2.1).1 hA),
      fun hA => (cycleSign_support j i).2 fun h => hA ((carrier_subset_iff i
        (triangleCell j).2.1).2 h)⟩
  · rw [(hz₁ i).1]
    funext ⟨s, a⟩
    obtain ⟨j, rfl⟩ := bijective_edgeCell.2 s
    show chainOf φ edgeCell _ (edgeCell j, a) = _
    rw [chainOf, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun b _ hb =>
      if_neg fun e => hb (bijective_edgeCell.1 e), if_pos rfl,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun d _ hd => by simp [hd], if_pos rfl,
      loopCycle_eq, Int.cast_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hv : (edgeCell j).vertex 0 = Certificate.least (Certificate.edges j) := vertex_zero _
    show _ = if Certificate.edges j = _ then
      (if circuit i k < circuit i (k + 1) then 1 else -1) *
        parallelVector φ i ((edgeCell j).vertex 0) a else 0
    rw [hv]
    split_ifs with hk <;> simp [parallelVector, mul_assoc]
  · rw [(hz₁ i).2]
    show h₁ i = (h₁.reindex _) _
    rw [Module.Basis.reindex_apply]
    exact congrArg h₁ (Fin.ext rfl)
  · rw [(hz₂ i).1]
    funext ⟨s, a⟩
    obtain ⟨j, rfl⟩ := bijective_triangleCell.2 s
    show chainOf φ triangleCell _ (triangleCell j, a) = _
    rw [chainOf, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) fun b _ hb =>
      if_neg fun e => hb (bijective_triangleCell.1 e), if_pos rfl,
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun d _ hd => by simp [hd], if_pos rfl]
    have hv : (triangleCell j).vertex 0 = Certificate.least (Certificate.triangles j) :=
      vertex_zero _
    show _ = (ε i (triangleCell j) : ℂ) * parallelVector φ i ((triangleCell j).vertex 0) a
    simp only [hε, hv, cycleSign, Int.cast_mul, parallelVector, Pi.smul_apply, smul_eq_mul]
    have hs : (sectionSign i (Certificate.least (Certificate.triangles j)) : ℂ) *
        sectionSign i (Certificate.least (Certificate.triangles j)) = 1 := by
      exact_mod_cast sectionSign_mul i (Certificate.least (Certificate.triangles j))
    linear_combination -((φ (Certificate.least (Certificate.triangles j)) i : ℂ) *
      Certificate.torusCycle i j * axis i a) * hs
  · rw [(hz₂ i).2]
    show h₂ i = (h₂.reindex _) _
    rw [Module.Basis.reindex_apply]
    exact congrArg h₂ (Fin.ext rfl)

end ThetaCircle

end

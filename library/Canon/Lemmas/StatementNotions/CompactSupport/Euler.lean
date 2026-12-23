/-
Spaces covered by complex affine pieces: the two Euler characteristics.
-/
import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexChi
import Canon.Lemmas.StatementNotions.CompactSupport.PointLimit

/-!
# The two Euler characteristics of spaces covered by complex affine algebraic sets

A complex affine algebraic set has as Euler characteristic the one with compact supports.  By
inclusion and exclusion on both sides the same holds for a Hausdorff space covered by finitely
many open pieces from a family which is closed under intersections and whose members are
homeomorphic to complex affine algebraic sets, in particular for the points of a complex variety.

## Main results

* `StatementNotions.exists_euler_biUnion_of_affinePieces`.
* `StatementNotions.nonempty_compactSupportCohomology_equiv_supported`.
* `StatementNotions.hasEulerCharacteristic_compactSupportCohomology_of_affinePieces`.
* `StatementNotions.nonempty_compactSupportCohomology_equiv_of_compactSpace`.
-/

open TopologicalSpace Module Set Topology

namespace StatementNotions

open AlgebraicTopology

/-- The cohomology with compact supports is the cohomology with supports in all compact
subsets. -/
theorem nonempty_compactSupportCohomology_equiv_supported (K : Type) [Field K] (M : Type)
    [AddCommGroup M] [Module K M] (X : Type) [TopologicalSpace X] (n : ℕ) :
    Nonempty (supportedCohomology K M (univ : Set X) n ≃ₗ[K]
      compactSupportCohomology K X M n) := by
  classical
  obtain ⟨E, -⟩ := exists_directLimit_equiv_of_cofinal
    (fA := fun (K₁ K₂ : Compacts X) h =>
      relativeCohomology.complRestrict K M n (SetLike.coe_subset_coe.2 h))
    (fun L : CompactsIn (univ : Set X) => L.1) (fun _ _ h => h)
    (fun L => ⟨⟨L, subset_univ _⟩, le_rfl⟩)
    (fG := fun _ _ h => restrictAbs K M n (antitone_compl_compactsIn (univ : Set X) h))
    (fun _ => LinearMap.id) (fun _ => Function.bijective_id) fun _ _ _ _ => rfl
  exact ⟨E⟩

/-- A union of finitely many open pieces homeomorphic to complex affine algebraic sets, from a
family closed under intersections, has equal Euler characteristics of both kinds. -/
theorem exists_euler_biUnion_of_affinePieces {X : Type} [TopologicalSpace X] [T2Space X]
    {C : Set X → Prop} (hopen : ∀ U, C U → IsOpen U)
    (hinter : ∀ U V, C U → C V → C (U ∩ V))
    (haff : ∀ U, C U → ∃ (n : ℕ) (S : Set (Fin n × Bool → ℝ)),
      SkeinStructure.Constructible.IsComplexAlgebraic S ∧ Nonempty (↥U ≃ₜ ↥S)) :
    ∀ l : List (Set X), (∀ U ∈ l, C U) →
      (∃ N, IsHomologyFinite ↥(⋃ U ∈ l, U) N) ∧
        HasEulerCharacteristic ℚ (supportedCohomology ℚ ℚ (⋃ U ∈ l, U))
          (eulerCharacteristic ↥(⋃ U ∈ l, U)) := by
  intro l
  induction hl : l.length generalizing l with
  | zero =>
    intro _
    have h0 : (⋃ U ∈ l, U) = (∅ : Set X) := by simp [List.length_eq_zero_iff.1 hl]
    rw [h0]
    refine ⟨⟨0, isHomologyFinite_of_isEmpty⟩, ?_⟩
    have hsub : ∀ n, Subsingleton (supportedCohomology ℚ ℚ (∅ : Set X) n) := fun n => by
      classical
      refine Module.DirectLimit.subsingleton_of_forall_subsingleton fun L => ?_
      have hL : ((L.1 : Set X))ᶜ = univ := by simp [subset_empty_iff.1 L.2]
      refine relativeCohomology.subsingleton_of_forall fun χ hχ => ?_
      have h1 : χ = 0 := by
        funext σ
        exact mem_relativeCochains_iff_forall.1 hχ.1 σ fun s => hL.symm.subset (mem_univ _)
      rw [h1]
      exact Submodule.zero_mem _
    refine ⟨fun n => have := hsub n; inferInstance, 0, fun n _ => hsub n, ?_⟩
    rw [eulerCharacteristic_of_isEmpty]
    simp
  | succ k ih =>
    intro hC
    obtain ⟨U, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hl
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    have hCU := hC U List.mem_cons_self
    have hCl : ∀ V ∈ l', C V := fun V hV => hC V (List.mem_cons_of_mem _ hV)
    obtain ⟨n, S, hS, ⟨e⟩⟩ := haff U hCU
    obtain ⟨⟨NA, hNA⟩, hχA⟩ := hS.eulerCharacteristic_eq_chi
    let ι : C(↥S, X) := ⟨fun s => (e.symm s : X), by fun_prop⟩
    have hιo : IsOpenEmbedding ι :=
      (hopen U hCU).isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
    have hrange : range ι = U := by
      ext x
      exact ⟨fun ⟨s, hs⟩ => hs ▸ (e.symm s).2, fun hx => ⟨e ⟨x, hx⟩, by simp [ι]⟩⟩
    have hcA := hasEulerCharacteristic_supported_range_of_isAlgebraic hS.isAlgebraic ι hιo
    rw [hrange, ← hχA, ← eulerCharacteristic_eq_of_homeomorph e] at hcA
    obtain ⟨⟨NB, hNB⟩, hcB⟩ := ih l' hl hCl
    obtain ⟨⟨NI, hNI⟩, hcI⟩ := ih (l'.map (U ∩ ·)) (by simp [hl]) fun V hV => by
      obtain ⟨W, hW, rfl⟩ := List.mem_map.1 hV
      exact hinter U W hCU (hCl W hW)
    have hI : (⋃ V ∈ l'.map (U ∩ ·), V) = U ∩ ⋃ V ∈ l', V := by
      ext x
      simp
    rw [hI] at hNI hcI
    set B := ⋃ V ∈ l', V with hB
    have hBo : IsOpen B := isOpen_biUnion fun V hV => hopen V (hCl V hV)
    have huni : (⋃ V ∈ U :: l', V) = U ∪ B := by
      ext x
      simp [hB]
    rw [huni]
    obtain ⟨M, hMA, hMB, hMI⟩ : ∃ M, NA ≤ M ∧ NB ≤ M ∧ NI ≤ M :=
      ⟨max NA (max NB NI), le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _)⟩
    obtain ⟨h1, h2⟩ := IsHomologyFinite.union_of_isOpen (hopen U hCU) hBo
      ((hNA.mono hMA).of_homeomorph e.symm) (hNB.mono hMB) (hNI.mono hMI)
    refine ⟨⟨M + 1, h1⟩, ?_⟩
    rw [h2, add_sub_assoc]
    exact hasEulerCharacteristic_supported_union ℚ ℚ (hopen U hCU) hBo hcA hcB hcI

/-- **The two Euler characteristics.**  A Hausdorff space covered by finitely many such pieces
has homology of finite type and compactly supported cohomology of finite type with alternating
sum its Euler characteristic. -/
theorem hasEulerCharacteristic_compactSupportCohomology_of_affinePieces {X : Type}
    [TopologicalSpace X] [T2Space X] {C : Set X → Prop} (hopen : ∀ U, C U → IsOpen U)
    (hinter : ∀ U V, C U → C V → C (U ∩ V))
    (haff : ∀ U, C U → ∃ (n : ℕ) (S : Set (Fin n × Bool → ℝ)),
      SkeinStructure.Constructible.IsComplexAlgebraic S ∧ Nonempty (↥U ≃ₜ ↥S))
    (hcov : ∃ s : Set (Set X), s.Finite ∧ (∀ U ∈ s, C U) ∧ ⋃ U ∈ s, U = univ) :
    (∃ N, IsHomologyFinite X N) ∧
      HasEulerCharacteristic ℚ (fun i => compactSupportCohomology ℚ X ℚ i)
        (eulerCharacteristic X) := by
  obtain ⟨s, hs, hC, hu⟩ := hcov
  obtain ⟨⟨N, hN⟩, hc⟩ := exists_euler_biUnion_of_affinePieces hopen hinter haff
    hs.toFinset.toList fun U hU => hC U (hs.mem_toFinset.1 (Finset.mem_toList.1 hU))
  have hl : (⋃ U ∈ hs.toFinset.toList, U) = (univ : Set X) := by
    rw [← hu]
    simp
  rw [hl] at hN hc
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)] at hc
  exact ⟨⟨N, hN.of_homeomorph (Homeomorph.Set.univ X)⟩,
    hc.congr fun n => nonempty_compactSupportCohomology_equiv_supported ℚ ℚ X n⟩

/-- On a compact space the cohomology with compact supports is the cohomology. -/
theorem nonempty_compactSupportCohomology_equiv_of_compactSpace (K : Type) [Field K] (M : Type)
    [AddCommGroup M] [Module K M] (X : Type) [TopologicalSpace X] [CompactSpace X] (n : ℕ) :
    Nonempty (singularCohomologyB K X M n ≃ₗ[K] compactSupportCohomology K X M n) := by
  obtain ⟨e⟩ := nonempty_supported_univ_equiv_of_compactSpace K (X := X) M n
  obtain ⟨f⟩ := nonempty_compactSupportCohomology_equiv_supported K M X n
  exact ⟨(LinearEquiv.ofBijective _
    (relativeCohomology.forget_empty_bijective K M (X := X) rfl n)).symm.trans (e.trans f)⟩

end StatementNotions

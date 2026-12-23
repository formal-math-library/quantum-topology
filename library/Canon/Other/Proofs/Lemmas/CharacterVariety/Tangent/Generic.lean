import Canon.Other.Proofs.Lemmas.CharacterVariety.Tangent.Nondegenerate

/-!
# Generic position of handles

A surface group of genus at least two maps onto a pair of integer matrices in one handle and a
compensating pair in any other one, all other handles going to one. These representations show
that the letters of two handles are in general position.

## Main results

* `exists_hom_of_pair`: the representations;
* `commutator_firstPair_mul`: the two pairs of matrices.
-/

open Matrix
open scoped MatrixGroups commutatorElement

namespace Canon.CharacterVariety.Tangent

universe u

variable {π : Type u} [Group π] {g : ℕ} {a b : Fin g → π}

/-- Matrices with opposite commutators in two handles extend to a representation that is one on
the other handles. -/
theorem exists_hom_of_pair (h : IsStandardSurfaceGenerators a b) {G : Type*} [Group G]
    {m j : Fin g} (hmj : m ≠ j) {A B P Q : G} (hAB : ⁅A, B⁆ * ⁅P, Q⁆ = 1) :
    ∃ φ : π →* G, φ (a m) = A ∧ φ (b m) = B ∧ φ (a j) = P ∧ φ (b j) = Q ∧
      ∀ i, i ≠ m → i ≠ j → φ (a i) = 1 ∧ φ (b i) = 1 := by
  let va : Fin g → G := fun i => if i = m then A else if i = j then P else 1
  let vb : Fin g → G := fun i => if i = m then B else if i = j then Q else 1
  set F : FreeGroup (Fin g × Fin 2) →* G := FreeGroup.lift fun q => ![va q.1, vb q.1] q.2
  set C := ⁅A, B⁆
  let e : Fin g → ℤ := fun i => (if i = m then 1 else 0) - if i = j then 1 else 0
  have he : ∀ i, ⁅va i, vb i⁆ = C ^ e i := fun i => by
    by_cases hm : i = m
    · simp [va, vb, e, hm, hmj, C]
    · by_cases hj : i = j
      · simp [va, vb, e, hj, hmj.symm, C, eq_inv_of_mul_eq_one_right hAB]
      · simp [va, vb, e, hm, hj]
  have hF : F (SurfaceWord.orientableWord g) = 1 := by
    have hw : F (SurfaceWord.orientableWord g) = (List.ofFn fun i => C ^ e i).prod := by
      rw [SurfaceWord.orientableWord, map_list_prod, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
      simp [F, map_commutatorElement, he]
    have hz : (List.ofFn fun i => C ^ e i).prod = C ^ (∑ i, e i) := by
      have := map_list_prod (zpowersHom G C) (List.ofFn fun i => Multiplicative.ofAdd (e i))
      rw [List.map_ofFn, List.prod_ofFn] at this
      simpa [Function.comp_def, ← ofAdd_sum] using this.symm
    rw [hw, hz]
    simp [e, Finset.sum_sub_distrib]
  have hker : (generatorMap a b).ker ≤ F.ker := fun z hz => by
    have hz' : z ∈ Subgroup.normalClosure {SurfaceWord.orientableWord g} := h.ker_eq ▸ hz
    exact Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hF) hz'
  let φ := MonoidHom.liftOfSurjective _ h.surjective_generatorMap ⟨F, hker⟩
  have hφ : ∀ z, φ (generatorMap a b z) = F z := fun z =>
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ z
  have hφa : ∀ i, φ (a i) = va i := fun i => by
    simpa [generatorMap, F] using hφ (FreeGroup.of (i, 0))
  have hφb : ∀ i, φ (b i) = vb i := fun i => by
    simpa [generatorMap, F] using hφ (FreeGroup.of (i, 1))
  refine ⟨φ, ?_, ?_, ?_, ?_, fun i hm hj => ⟨?_, ?_⟩⟩ <;>
    simp_all [va, vb, hmj.symm]

/-- The integer matrices in the first handle. -/
def firstPair : SL(2, ℤ) × SL(2, ℤ) :=
  (⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩, ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩)

/-- The compensating integer matrices. -/
def secondPair : SL(2, ℤ) × SL(2, ℤ) :=
  (⟨!![1, 2; 1, 3], by simp [Matrix.det_fin_two]⟩,
    ⟨!![7, 19; 4, 11], by simp [Matrix.det_fin_two]⟩)

theorem commutator_firstPair_mul :
    ⁅firstPair.1, firstPair.2⁆ * ⁅secondPair.1, secondPair.2⁆ = 1 := by
  decide

theorem trace_commutator_secondPair :
    (⁅secondPair.1, secondPair.2⁆ : SL(2, ℤ)).1.trace ≠ 2 := by
  decide

/-- Integer matrices with a commutator of trace other than two give complex ones. -/
theorem trace_map_commutator_ne_two {X Y : SL(2, ℤ)} (h : (⁅X, Y⁆ : SL(2, ℤ)).1.trace ≠ 2) :
    let i := SpecialLinearGroup.map (n := Fin 2) (Int.castRingHom ℂ)
    (⁅i X, i Y⁆ : SL(2, ℂ)).1.trace ≠ 2 := fun hc => h <| by
  rw [← map_commutatorElement] at hc
  simp only [trace_fin_two, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply, Int.coe_castRingHom] at hc ⊢
  exact_mod_cast hc

end Canon.CharacterVariety.Tangent

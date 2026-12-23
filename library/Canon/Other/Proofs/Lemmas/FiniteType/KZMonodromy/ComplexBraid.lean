import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ChordAction
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ComplexOperator
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.HalfTurn
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Order.Interval.Finset.Fin

/-!
# The braid operators of the associator at a complex parameter

For a symmetric invariant tensor `t` the block sums of chords commute as the infinitesimal braid
relations prescribe. Away from the parameters at which one of them is resonant, a connected set of
`ℏ` holding zero and every `ℏ` outside `πiℚ` when the spectra are rational, the exchange of two
neighbours after `exp (ℏt/2)`, conjugated by the associator of the bracketing of a block to their
left, is defined, invertible and holomorphic.

## Main definitions

* `Canon.FiniteType.KZ.blockSum`: the sum of the chords between two blocks.
* `Canon.FiniteType.KZ.braidDomain`: the parameters at which no block sum is resonant.
* `Canon.FiniteType.KZ.assocBraidFrom`, `Canon.FiniteType.KZ.assocBraid`: the braid operators.
-/

open scoped TensorProduct
open Set Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

noncomputable section

namespace Canon.FiniteType.KZ

open LinearExpansion (mat)

open SimplePole

universe u

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] {V : Type u} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {n : ℕ}

variable (V) in
/-- The sum of the chords between two blocks of places. -/
def blockSum (t : g ⊗[ℂ] g) (S T : Finset (Fin n)) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  ∑ a ∈ S, ∑ b ∈ T, chord V t a b

variable (V) in
/-- The sum of the chords inside a block of places. -/
def innerSum (t : g ⊗[ℂ] g) (S : Finset (Fin n)) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  ∑ a ∈ S, ∑ b ∈ S with a < b, chord V t a b

section Relations

variable {t : g ⊗[ℂ] g} {S T : Finset (Fin n)}

/-- A union of blocks splits the sum. -/
theorem blockSum_union_left {S' : Finset (Fin n)} (h : Disjoint S S') :
    blockSum V t (S ∪ S') T = blockSum V t S T + blockSum V t S' T :=
  Finset.sum_union h

/-- A union of blocks splits the sum. -/
theorem blockSum_union_right {T' : Finset (Fin n)} (h : Disjoint T T') :
    blockSum V t S (T ∪ T') = blockSum V t S T + blockSum V t S T' := by
  simp only [blockSum, Finset.sum_union h, Finset.sum_add_distrib]

/-- The sum between two blocks does not depend on their order. -/
theorem blockSum_comm (ht : IsQuasitriangularTensor t) (S T : Finset (Fin n)) :
    blockSum V t S T = blockSum V t T S := by
  rw [blockSum, blockSum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
    (isInfinitesimalBraidFamily_chord ht).symm a b

/-- The sum between two single places. -/
theorem blockSum_singleton (a b : Fin n) : blockSum V t {a} {b} = chord V t a b := by
  simp [blockSum]

/-- A chord inside a block commutes with the sum between the block and another one. -/
theorem commute_chord_blockSum (ht : IsQuasitriangularTensor t) {a b : Fin n} (ha : a ∈ S)
    (hb : b ∈ S) (hd : Disjoint S T) : Commute (chord V t a b) (blockSum V t S T) := by
  have hT := isInfinitesimalBraidFamily_chord (V := V) (n := n) ht
  rcases eq_or_ne a b with rfl | hab
  · rw [hT.diag]; exact Commute.zero_left _
  rw [blockSum, Finset.sum_comm]
  refine Commute.sum_right _ _ _ fun d hd' => ?_
  have hne : ∀ {c : Fin n}, c ∈ S → c ≠ d := fun hc e =>
    Finset.disjoint_left.1 hd hc (e ▸ hd')
  rw [← Finset.sum_sdiff (show ({a, b} : Finset (Fin n)) ⊆ S by simp [Finset.insert_subset_iff,
    ha, hb]), Finset.sum_pair hab]
  refine Commute.add_right (Commute.sum_right _ _ _ fun c hc => ?_)
    (hT.fourTerm hab (hne ha) (hne hb))
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  exact hT.disjoint hab (hne hc.1) (Ne.symm hc.2.1) (hne ha) (Ne.symm hc.2.2) (hne hb)

/-- A sum inside a block commutes with the sum between the block and another one. -/
theorem commute_blockSum (ht : IsQuasitriangularTensor t) {S₁ S₂ : Finset (Fin n)} (h₁ : S₁ ⊆ S)
    (h₂ : S₂ ⊆ S) (hd : Disjoint S T) :
    Commute (blockSum V t S₁ S₂) (blockSum V t S T) :=
  Commute.sum_left _ _ _ fun _ ha => Commute.sum_left _ _ _ fun _ hb =>
    commute_chord_blockSum ht (h₁ ha) (h₂ hb) hd

/-- Sums over separated blocks commute. -/
theorem commute_blockSum_of_disjoint (ht : IsQuasitriangularTensor t)
    {S₁ S₂ T₁ T₂ : Finset (Fin n)} (h₁ : Disjoint (S₁ ∪ S₂) (T₁ ∪ T₂)) :
    Commute (blockSum V t S₁ S₂) (blockSum V t T₁ T₂) := by
  have hT := isInfinitesimalBraidFamily_chord (V := V) (n := n) ht
  refine Commute.sum_left _ _ _ fun a ha => Commute.sum_left _ _ _ fun b hb =>
    Commute.sum_right _ _ _ fun c hc => Commute.sum_right _ _ _ fun d hd => ?_
  rcases eq_or_ne a b with rfl | hab
  · rw [hT.diag]; exact Commute.zero_left _
  rcases eq_or_ne c d with rfl | hcd
  · rw [hT.diag]; exact Commute.zero_right _
  have hne : ∀ {x y : Fin n}, x ∈ S₁ ∪ S₂ → y ∈ T₁ ∪ T₂ → x ≠ y := fun hx hy e =>
    Finset.disjoint_left.1 h₁ hx (e ▸ hy)
  refine hT.disjoint hab hcd (hne ?_ ?_) (hne ?_ ?_) (hne ?_ ?_) (hne ?_ ?_) <;> simp [*]

/-- Disjoint blocks form an infinitesimal braid family. -/
theorem isInfinitesimalBraidFamily_blockSum (ht : IsQuasitriangularTensor t) {k : ℕ}
    (P : Fin k → Finset (Fin n)) (hP : Pairwise fun a b => Disjoint (P a) (P b)) :
    IsInfinitesimalBraidFamily fun a b => if a = b then 0 else blockSum V t (P a) (P b) where
  symm a b := by
    rcases eq_or_ne a b with rfl | h
    · rfl
    · simp only [if_neg h, if_neg h.symm, blockSum_comm ht]
  diag a := if_pos rfl
  disjoint {a b c d} h₁ h₂ h₃ h₄ h₅ h₆ := by
    simp only [if_neg h₁, if_neg h₂]
    refine commute_blockSum_of_disjoint ht ?_
    simp only [Finset.disjoint_union_left, Finset.disjoint_union_right]
    exact ⟨⟨hP h₃, hP h₅⟩, hP h₄, hP h₆⟩
  fourTerm {a b c} h₁ h₂ h₃ := by
    simp only [if_neg h₁, if_neg h₂, if_neg h₃]
    rw [← blockSum_union_left (hP h₁)]
    exact commute_blockSum ht Finset.subset_union_left Finset.subset_union_right
      (Finset.disjoint_union_left.2 ⟨hP h₂, hP h₃⟩)

/-- The exchange relabels the blocks. -/
theorem exchange_mul_blockSum (i : Fin (n - 1)) (S T : Finset (Fin n)) :
    exchange V i * blockSum V t S T =
      blockSum V t (S.map (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding)
        (T.map (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding) *
        exchange V i := by
  simp [blockSum, Finset.mul_sum, Finset.sum_mul, exchange_mul_chord]

/-- The exchange commutes with sums between blocks that do not separate its two places. -/
theorem commute_exchange_blockSum (i : Fin (n - 1))
    (hS : BraidGroup.left i ∈ S ↔ BraidGroup.right i ∈ S)
    (hT : BraidGroup.left i ∈ T ↔ BraidGroup.right i ∈ T) :
    Commute (exchange V i) (blockSum V t S T) := by
  have h : ∀ U : Finset (Fin n), (BraidGroup.left i ∈ U ↔ BraidGroup.right i ∈ U) →
      U.map (Equiv.swap (BraidGroup.left i) (BraidGroup.right i)).toEmbedding = U := by
    intro U hU
    ext a
    rw [Finset.mem_map_equiv, Equiv.symm_swap]
    rcases eq_or_ne a (BraidGroup.left i) with rfl | hl
    · rw [Equiv.swap_apply_left]; exact hU.symm
    rcases eq_or_ne a (BraidGroup.right i) with rfl | hr
    · rw [Equiv.swap_apply_right]; exact hU
    rw [Equiv.swap_apply_of_ne_of_ne hl hr]
  rw [Commute, SemiconjBy, exchange_mul_blockSum, h S hS, h T hT]

/-- The exchange commutes with the chord between its two places. -/
theorem commute_exchange_chord (ht : IsQuasitriangularTensor t) (i : Fin (n - 1)) :
    Commute (exchange V i) (chord V t (BraidGroup.left i) (BraidGroup.right i)) := by
  rw [Commute, SemiconjBy, exchange_mul_chord, Equiv.swap_apply_left, Equiv.swap_apply_right,
    (isInfinitesimalBraidFamily_chord ht).symm]

end Relations

section Domain

variable [FiniteDimensional ℂ V]

variable (V) in
/-- The operators whose resonances are excluded: sums between disjoint blocks and inside
blocks. -/
def domainOperator (t : g ⊗[ℂ] g) :
    {p : Finset (Fin n) × Finset (Fin n) // Disjoint p.1 p.2} ⊕ Finset (Fin n) →
      Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  Sum.elim (fun p => blockSum V t p.1.1 p.1.2) (innerSum V t)

variable (V n) in
/-- The parameters `ℏ` at which no sum of chords between disjoint blocks or inside a block is
resonant in the equation with parameter `ℏ/2πi`. -/
def braidDomain (t : g ⊗[ℂ] g) : Set ℂ :=
  (fun ℏ => ℏ / (2 * Real.pi * Complex.I)) ⁻¹'
    ⋂ p, endNonResonant (domainOperator (n := n) V t p)

variable {t : g ⊗[ℂ] g} {ℏ : ℂ}

/-- The domain is open. -/
theorem isOpen_braidDomain : IsOpen (braidDomain V n t) :=
  (isOpen_iInter_of_finite fun _ => isOpen_endNonResonant _).preimage (by fun_prop)

/-- Zero lies in the domain. -/
theorem zero_mem_braidDomain : (0 : ℂ) ∈ braidDomain V n t := by
  simp only [braidDomain, mem_preimage, zero_div, mem_iInter]
  exact fun _ => zero_mem_endNonResonant _

/-- The domain is connected. -/
theorem isPreconnected_braidDomain : IsPreconnected (braidDomain V n t) := by
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have he : braidDomain V n t = (fun z => z * (2 * Real.pi * Complex.I)) ''
      ⋂ p, endNonResonant (domainOperator (n := n) V t p) := by
    ext ℏ
    refine ⟨fun h => ⟨_, h, div_mul_cancel₀ ℏ hc⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    simpa only [braidDomain, mem_preimage, mul_div_cancel_right₀ _ hc] using hz
  rw [he]
  exact (isPreconnected_iInter_endNonResonant _).image _ (by fun_prop)

/-- With rational spectra every parameter outside `πiℚ` lies in the domain. -/
theorem mem_braidDomain_of_spectrum
    (hrat : ∀ p, spectrum ℂ (domainOperator (n := n) V t p) ⊆ range ((↑) : ℚ → ℂ))
    (hℏ : ∀ r : ℚ, ℏ ≠ Real.pi * Complex.I * r) : ℏ ∈ braidDomain V n t := by
  simp only [braidDomain, mem_preimage, mem_iInter]
  refine fun p => mem_endNonResonant (hrat p) ?_
  rintro ⟨q, hq⟩
  refine hℏ (2 * q) ?_
  rw [eq_div_iff Complex.two_pi_I_ne_zero] at hq
  rw [← hq]
  push_cast
  ring

/-- In the domain the sums between disjoint blocks are non-resonant. -/
theorem mem_endNonResonant_blockSum (hℏ : ℏ ∈ braidDomain V n t) {S T : Finset (Fin n)}
    (h : Disjoint S T) :
    ℏ / (2 * Real.pi * Complex.I) ∈ endNonResonant (blockSum V t S T) :=
  mem_iInter.1 hℏ (Sum.inl ⟨(S, T), h⟩)

/-- In the domain the chord of two places is non-resonant. -/
theorem mem_endNonResonant_chord (hℏ : ℏ ∈ braidDomain V n t) {a b : Fin n} (h : a ≠ b) :
    ℏ / (2 * Real.pi * Complex.I) ∈ endNonResonant (chord V t a b) := by
  rw [← blockSum_singleton]
  exact mem_endNonResonant_blockSum hℏ (by simpa using h)

end Domain

section Braid

variable [FiniteDimensional ℂ V]

variable (V) in
/-- The braid operator of the places `i`, `i + 1` with the block `S` bracketed to their left: the
exchange after `exp (ℏt/2)`, conjugated by the associator. -/
def assocBraidFrom (t : g ⊗[ℂ] g) (S : Finset (Fin n)) (i : Fin (n - 1)) (ℏ : ℂ) :
    Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  endPhi ((ℏ / (2 * Real.pi * Complex.I)) • chord V t (BraidGroup.left i) (BraidGroup.right i))
      ((ℏ / (2 * Real.pi * Complex.I)) • blockSum V t S {BraidGroup.left i}) *
    (exchange V i * endExp ((ℏ / 2) • chord V t (BraidGroup.left i) (BraidGroup.right i))) *
  endPhi ((ℏ / (2 * Real.pi * Complex.I)) • blockSum V t S {BraidGroup.left i})
    ((ℏ / (2 * Real.pi * Complex.I)) • chord V t (BraidGroup.left i) (BraidGroup.right i))

variable (V) in
/-- The braid operator of the left-bracketed tensor power: all places before `i` form the block. -/
def assocBraid (t : g ⊗[ℂ] g) (i : Fin (n - 1)) (ℏ : ℂ) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  assocBraidFrom V t (Finset.Iio (BraidGroup.left i)) i ℏ

variable {t : g ⊗[ℂ] g} {ℏ : ℂ} {S : Finset (Fin n)} {i : Fin (n - 1)}

/-- The two places of a generator are distinct. -/
theorem left_ne_right (i : Fin (n - 1)) : BraidGroup.left i ≠ BraidGroup.right i := by
  simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]

/-- An operator commuting with the exchange, the block sum and the chord commutes with the braid
operator. -/
theorem commute_assocBraidFrom (hℏ : ℏ ∈ braidDomain V n t) (hS : BraidGroup.left i ∉ S)
    {X : Module.End ℂ (⨂[ℂ] _ : Fin n, V)} (hX : Commute X (exchange V i))
    (hA : Commute X (blockSum V t S {BraidGroup.left i}))
    (hB : Commute X (chord V t (BraidGroup.left i) (BraidGroup.right i))) :
    Commute X (assocBraidFrom V t S i ℏ) := by
  have hA' := mem_endNonResonant_blockSum (t := t) hℏ (S := S) (T := {BraidGroup.left i})
    (Finset.disjoint_singleton_right.2 hS)
  have hB' := mem_endNonResonant_chord (t := t) hℏ (left_ne_right i)
  exact (Commute.mul_right (endPhi_intertwine hB.eq hA.eq hB' hA' hB' hA')
    (hX.mul_right (endExp_intertwine (hB.smul_right _).eq))).mul_right
      (endPhi_intertwine hA.eq hB.eq hA' hB' hA' hB')

omit [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V] in
/-- The exponential of half the multiples of an element is entire. -/
theorem differentiable_exp_half_smul {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] (X : 𝔸) : Differentiable ℂ fun z : ℂ => NormedSpace.exp ((z / 2) • X) := by
  have h : (fun z : ℂ => NormedSpace.exp ((z / 2) • X)) =
      fun z : ℂ => NormedSpace.exp (z • ((2 : ℂ)⁻¹ • X)) :=
    funext fun z => by rw [smul_smul, div_eq_mul_inv]
  rw [h]
  exact differentiable_exp_smul _

/-- The braid operators in matrices are holomorphic on the domain. -/
theorem differentiableOn_assocBraidFrom (hS : BraidGroup.left i ∉ S) :
    DifferentiableOn ℂ (fun ℏ => mat _ (assocBraidFrom V t S i ℏ)) (braidDomain V n t) := by
  have hz : DifferentiableOn ℂ (fun ℏ : ℂ => ℏ / (2 * Real.pi * Complex.I)) univ :=
    differentiableOn_id.div_const _
  have hΦ : ∀ A B : Module.End ℂ (⨂[ℂ] _ : Fin n, V),
      MapsTo (fun ℏ : ℂ => ℏ / (2 * Real.pi * Complex.I)) (braidDomain V n t)
        (endNonResonant A ∩ endNonResonant B) →
      DifferentiableOn ℂ (fun ℏ => mat _
        (endPhi ((ℏ / (2 * Real.pi * Complex.I)) • A) ((ℏ / (2 * Real.pi * Complex.I)) • B)))
        (braidDomain V n t) := fun A B h => by
    simp only [endPhi, AlgEquiv.apply_symm_apply, map_smul]
    exact (differentiableOn_complexPhi_smul _ _).comp (hz.mono (subset_univ _)) h
  have hA : ∀ {z}, z ∈ braidDomain V n t → z / (2 * Real.pi * Complex.I) ∈
      endNonResonant (blockSum V t S {BraidGroup.left i}) := fun h =>
    mem_endNonResonant_blockSum h (Finset.disjoint_singleton_right.2 hS)
  have hB : ∀ {z}, z ∈ braidDomain V n t → z / (2 * Real.pi * Complex.I) ∈
      endNonResonant (chord V t (BraidGroup.left i) (BraidGroup.right i)) := fun h =>
    mem_endNonResonant_chord h (left_ne_right i)
  have hE : DifferentiableOn ℂ (fun ℏ : ℂ => mat _
      (endExp ((ℏ / 2) • chord V t (BraidGroup.left i) (BraidGroup.right i))))
      (braidDomain V n t) := by
    simp only [endExp, AlgEquiv.apply_symm_apply, map_smul]
    exact (differentiable_exp_half_smul _).differentiableOn
  simp only [assocBraidFrom, map_mul]
  exact ((hΦ _ _ fun z h => ⟨hB h, hA h⟩).mul (hE.const_mul _)).mul
    (hΦ _ _ fun z h => ⟨hA h, hB h⟩)

end Braid

end Canon.FiniteType.KZ

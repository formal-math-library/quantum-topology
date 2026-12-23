import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.CanonicalComparison
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalExistence
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Induction

/-!
# The canonical basis is the global basis

For a labelling of `B(∞)` compatible with every `V(λ)`, the family of global elements is the
canonical basis of `f`. When the labels are the elements of `B(∞)` and the triples are balanced,
it follows that every element of `B(∞)` and of `B(λ)` has exactly one global element, and that
those of `B(λ)` are the non-zero `u v_λ` with `u` in the canonical basis.

## Main statements

* `Canon.NegativeHalf.CrystalLabelling.canonicalBasis_eq_range_globalVec`
* `Canon.NegativeHalf.CrystalLabelling.canonicalBasis_eq_globalBasis_of_isBalanced`
-/

noncomputable section

namespace Canon.NegativeHalf.CrystalLabelling

open CrystalLattice QuantumGroup

variable {I : Type*} {D : CartanDatum I}

section

variable {ι : Type*} (C : CrystalLabelling D ι) (H : ∀ n, C.IsCompatible n)

/-- The global elements of a labelling are the canonical basis. -/
theorem canonicalBasis_eq_range_globalVec :
    canonicalBasis D = Set.range (C.globalVec H) := by
  have hg := C.isGlobal_globalVec H
  refine canonicalBasis_eq_range C.deg (fun b => (hg b).mem_integralForm) (fun b => (hg b).bar_eq)
    (fun b => (hg b).mem) (C.isNearlyOrthonormal_globalVec H) (fun x hx => ?_) (fun b hq => ?_)
    (fun x hx y hy => ?_) ⟨C.one, C.globalVec_eq_one H C.deg_one⟩
    (fun b => C.globalVec_eq_one H) (fun b i => ?_) fun b hb => ?_
  · obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (C.mem_span_globalVec H hx)
    refine ⟨c.mapRange (↑) rfl, fun b => by simp, ?_⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
    rfl
  · exact not_isSmall_of_sub_one ((C.isNearlyOrthonormal_globalVec H).diag b)
      (C.mem_qMul_iff.1 hq)
  · show _ / RatFunc.X ∈ regularAtZero
    rw [div_eq_inv_mul, ← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul]
    exact C.bilin_mem hx hy
  · obtain ⟨c, hc, hcb⟩ := C.exists_iterate i b
    obtain ⟨z, hz⟩ := C.globalVec_sub_mem_leftMultiples H hc hcb
    exact ⟨C.eps i b, c, by rw [← C.deg_iterate, hcb], C.kashiwaraE_globalVec H hc, z, hz.symm⟩
  · obtain ⟨i, hi⟩ := C.exists_eps b fun e => hb (e ▸ C.deg_one)
    obtain ⟨z, hz⟩ := C.globalVec_mem_leftMultiples H hi
    refine ⟨i, ?_⟩
    rw [kerComponent_zero_eq_zero_iff.2 ⟨z, by simpa using hz.symm⟩]
    exact zero_mem _

end

variable (C : CrystalLabelling D (crystalSet D)) (H : ∀ n, C.IsCompatible n)
  (hvec : ∀ b : crystalSet D, ∃ m : C.vec b ∈ crystalLattice D,
    reduce (⟨C.vec b, m⟩ : crystalLattice D) = b.1)
include hvec

variable (hbal : IsBalanced
  (Submodule.span rationalLaurent (integralForm D : Set (NegativeHalf D))) (crystalLattice D)
  (bar '' (crystalLattice D : Set (NegativeHalf D))))
include hbal

/-- The global elements of `b` in the integral form are `globalVec b` alone. -/
lemma isGlobalElement_iff {b : crystalSet D} {x : NegativeHalf D} :
    IsGlobalElement bar (integralForm D : Set (NegativeHalf D)) (crystalLattice D) b.1 x ↔
      x = C.globalVec H b := by
  have hg := C.isGlobal_globalVec H b
  have hG : IsGlobalElement bar (integralForm D : Set (NegativeHalf D)) (crystalLattice D) b.1
      (C.globalVec H b) :=
    ⟨⟨bar_bar, fun c u v => by rw [map_add, bar_smul]⟩, hbal, hg.mem_integralForm, hg.bar_eq,
      hg.mem, C.reduce_globalVec H hvec b⟩
  exact ⟨fun hx => hx.eq hG, fun hx => hx ▸ hG⟩

omit hbal

variable {n : I → ℕ}
  (hbalV : IsBalanced (Submodule.span rationalLaurent
    (projHighestWeight D n '' (integralForm D : Set (NegativeHalf D))))
    (highestWeightCrystalLattice D n)
    (highestWeightBar D n '' (highestWeightCrystalLattice D n : Set (HighestWeightModule D n))))
include hbalV

/-- Every element of `B(λ)` has exactly one global element, and the global elements of `B(λ)`
are the non-zero images of those of `B(∞)`. -/
theorem existsUnique_isGlobalElement_module_and_eq :
    (∀ β ∈ highestWeightCrystalSet D n, ∃! y, IsGlobalElement (highestWeightBar D n)
      (projHighestWeight D n '' (integralForm D : Set (NegativeHalf D)))
      (highestWeightCrystalLattice D n) β y) ∧
    {y | y ≠ 0 ∧ ∃ u ∈ Set.range (C.globalVec H), projHighestWeight D n u = y} =
      {y | ∃ β ∈ highestWeightCrystalSet D n, IsGlobalElement (highestWeightBar D n)
        (projHighestWeight D n '' (integralForm D : Set (NegativeHalf D)))
        (highestWeightCrystalLattice D n) β y} := by
  have hglobal : ∀ (b : crystalSet D) {β : Reduction (highestWeightCrystalLattice D n)},
      reduce (⟨_, (H n).projHighestWeight_mem (C.isGlobal_globalVec H b).mem⟩ :
        highestWeightCrystalLattice D n) = β →
      IsGlobalElement (highestWeightBar D n)
        (projHighestWeight D n '' (integralForm D : Set (NegativeHalf D)))
        (highestWeightCrystalLattice D n) β (projHighestWeight D n (C.globalVec H b)) :=
    fun b _ hb => ⟨⟨highestWeightBar_involutive,
        fun c u v => by rw [map_add, highestWeightBar_scalar_smul]⟩, hbalV,
      ⟨_, (C.isGlobal_globalVec H b).mem_integralForm, rfl⟩,
      by rw [highestWeightBar_projHighestWeight, (C.isGlobal_globalVec H b).bar_eq],
      _, hb⟩
  have hex : ∀ β ∈ highestWeightCrystalSet D n, ∃ b : crystalSet D,
      projHighestWeight D n (C.globalVec H b) ≠ 0 ∧
        reduce (⟨_, (H n).projHighestWeight_mem (C.isGlobal_globalVec H b).mem⟩ :
          highestWeightCrystalLattice D n) = β := by
    rintro β ⟨hβ0, w, hw⟩
    have hne : QuantumGroup.wordVector D n w ∉ qMul (highestWeightCrystalLattice D n) := fun hq =>
      hβ0 (hw ▸ reduce_eq_zero_iff.2 hq)
    have hwB : reduce ⟨_, foldr_mem_wordLattice (kashiwaraF D) 1 w⟩ ∈ crystalSet D :=
      ⟨fun h0 => hne (by
        have h2 := sub_mem ((H n).projHighestWeight_mem_qMul (reduce_eq_zero_iff.1 h0))
          (proj_wordVector_sub (isCrystalDegree D) n w)
        rwa [wordVector, sub_sub_cancel] at h2), w, rfl⟩
    have h1 := C.projHighestWeight_globalVec_sub_wordVector H hvec n (isCrystalDegree D)
      (b := ⟨_, hwB⟩) rfl
    refine ⟨_, fun h0 => hne ?_, (reduce_eq_reduce_iff.2 h1).trans hw⟩
    rw [h0, zero_sub, neg_mem_iff] at h1
    exact h1
  refine ⟨fun β hβ => ?_, Set.ext fun y => ⟨?_, fun ⟨β, hβ, hy⟩ => ?_⟩⟩
  · obtain ⟨b, -, rfl⟩ := hex β hβ
    exact ⟨_, hglobal b rfl, fun y hy => hy.eq (hglobal b rfl)⟩
  · rintro ⟨hy0, _, ⟨b, rfl⟩, rfl⟩
    obtain ⟨-, w, hw⟩ := b.2
    have hb : b ∈ C.surviving n := by
      by_contra hb
      exact hy0 (C.projHighestWeight_globalVec H hb)
    have h1 := C.projHighestWeight_globalVec_sub_wordVector H hvec n (isCrystalDegree D) hw
    refine ⟨reduce ⟨_, foldr_mem_wordLattice _ _ w⟩,
      ⟨fun h0 => hb ?_, w, rfl⟩,
      hglobal b (reduce_eq_reduce_iff.2 h1)⟩
    simpa [QuantumGroup.wordVector] using sub_mem (add_mem h1 (reduce_eq_zero_iff.1 h0))
      (C.projHighestWeight_globalVec_sub_vec H n b)
  · obtain ⟨b, hb0, rfl⟩ := hex β hβ
    obtain rfl := hy.eq (hglobal b rfl)
    exact ⟨hb0, _, ⟨b, rfl⟩, rfl⟩

omit hbalV
include H hbal

/-- The theorem of Grojnowski and Lusztig for a compatible labelling by `B(∞)` with balanced
triples. -/
theorem canonicalBasis_eq_globalBasis_of_isBalanced
    (hbalV : ∀ n : I → ℕ, IsBalanced (Submodule.span rationalLaurent
      (projHighestWeight D n '' (integralForm D : Set (NegativeHalf D))))
      (highestWeightCrystalLattice D n)
      (highestWeightBar D n '' (highestWeightCrystalLattice D n : Set (HighestWeightModule D n)))) :
    ((∀ b ∈ crystalSet D, ∃! x, IsGlobalElement bar
        (integralForm D : Set (NegativeHalf D)) (crystalLattice D) b x) ∧
      canonicalBasis D = {x | ∃ b ∈ crystalSet D, IsGlobalElement bar
        (integralForm D : Set (NegativeHalf D)) (crystalLattice D) b x}) ∧
    ∀ n : I → ℕ,
      let v := highestWeightVector D n
      let VA := (fun u => toQuantumGroup D.rootLattice u • v) ''
        (integralForm D : Set (NegativeHalf D))
      (∀ b ∈ highestWeightCrystalSet D n,
        ∃! y, IsGlobalElement (highestWeightBar D n) VA (highestWeightCrystalLattice D n) b y) ∧
      {y | y ≠ 0 ∧ ∃ u ∈ canonicalBasis D, toQuantumGroup D.rootLattice u • v = y} =
        {y | ∃ b ∈ highestWeightCrystalSet D n, IsGlobalElement (highestWeightBar D n) VA
          (highestWeightCrystalLattice D n) b y} := by
  have hiff := fun {b x} => C.isGlobalElement_iff H hvec hbal (b := b) (x := x)
  refine ⟨⟨fun b hb => ⟨_, hiff.2 rfl, fun x hx => hiff (b := ⟨b, hb⟩).1 hx⟩, ?_⟩, fun n => ?_⟩
  · rw [C.canonicalBasis_eq_range_globalVec H]
    exact Set.ext fun x => ⟨fun ⟨b, hb⟩ => ⟨b.1, b.2, hiff.2 hb.symm⟩,
      fun ⟨b, hb, hx⟩ => ⟨⟨b, hb⟩, (hiff (b := ⟨b, hb⟩).1 hx).symm⟩⟩
  intro v VA
  obtain ⟨h1, h2⟩ := C.existsUnique_isGlobalElement_module_and_eq H hvec (hbalV n)
  have hVA : VA = projHighestWeight D n '' (integralForm D : Set (NegativeHalf D)) :=
    Set.image_congr fun u _ => (projHighestWeight_apply D n u).symm
  rw [hVA, C.canonicalBasis_eq_range_globalVec H, ← h2]
  refine ⟨h1, ?_⟩
  simp only [v, projHighestWeight_apply]

end Canon.NegativeHalf.CrystalLabelling

end

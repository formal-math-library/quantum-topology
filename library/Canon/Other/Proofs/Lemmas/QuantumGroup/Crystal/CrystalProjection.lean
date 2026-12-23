import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Embedding
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.InducedCrystal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.TensorClosure

/-!
# The projection of `B(∞)` to `B(λ)`

When the classes of a word in `B(∞)` and in `B(λ)` are non-zero, the word determines either class
from the other and `ε_i` is the same for both; so `B(∞)` projects onto `B(λ)`.

## Main statements

* `Canon.QuantumGroup.wordClass_eq_of_module`: the projection is injective where it is not zero.
* `Canon.QuantumGroup.isProjection_highestWeight`
* `Canon.QuantumGroup.bijOn_projection`, `Canon.QuantumGroup.projection_kashiwaraE`: on classes
  sent to a non-zero one, the reduction of `P ↦ P v_λ` is a bijection onto `B(λ)` and commutes
  with `ẽ_i`.
-/

noncomputable section

open scoped TensorProduct
open Finsupp (single)

namespace Canon.QuantumGroup

open CrystalLattice CrystalLattice.HasOrthonormalWords
open NegativeHalf (wordWeight)

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] {R : RootDatum D X}
  (h : ∀ η, IsCrystalDegree D η) {n : I → ℕ} {w v : List I}
include h

lemma wordVector_mem_qMul_latticePart (hw : wordVector D n w ∈
    qMul (highestWeightCrystalLattice D n)) :
    wordVector D n w ∈ qMul (latticePart D n (wordWeight w)) :=
  ((h _).orthonormal_module n).null ⟨w, rfl⟩ ((hasOrthonormalWords_module h n).isSmall_left hw w)

/-- A word with a non-zero class in `B(λ)` goes to that class tensor `1` in `V(λ) ⊗ f`. -/
lemma embed_wordVector_sub_tmul_one
    (hn : wordVector D n w ∉ qMul (latticePart D n (wordWeight w))) :
    BosonTensor.embed (highestWeightVector D n) (NegativeHalf.wordVector D w) -
        wordVector D n w ⊗ₜ[RatFunc ℚ] (1 : NegativeHalf D) ∈
      qMul (tensorLattice D n (wordWeight w)) := by
  have hp := (h _).proj_sub n w rfl
  rcases embed_wordVector_congr (n := n) w fun μ _ => h μ with h0 | ⟨v, u, hvu, h1⟩
  · have h2 := leftComponent_mem_qMul h0
    rw [leftComponent_embed] at h2
    exact absurd (by simpa using sub_mem h2 hp) hn
  have h2 := leftComponent_mem_qMul h1
  rw [map_sub, leftComponent_embed, leftComponent_tmul] at h2
  rcases eq_or_ne u [] with rfl | hu
  · rw [NegativeHalf.wordVector_nil, map_one, one_smul] at h2
    have h3 : wordVector D n w - wordVector D n v ∈ qMul (latticePart D n (wordWeight w)) := by
      simpa using sub_mem h2 hp
    have hv : wordWeight v = wordWeight w := by simpa using hvu
    have h4 := tmul_sub_tmul_mem_qMul (η := wordWeight w) (by simp) h3
      (hv ▸ wordVector_mem_latticePart D n v)
      (ν' := 0) (y := (1 : NegativeHalf D)) (y' := 1) (by simp)
      (by simpa using NegativeHalf.wordVector_mem_latticePart D ([] : List I))
    simpa using sub_mem h1 h4
  · rw [augmentation_wordVector hu, zero_smul, sub_zero] at h2
    exact absurd (by simpa using sub_mem h2 hp) hn

/-- The classes in `B(∞)` of two words agree when their classes in `B(λ)` agree and are not
zero. -/
theorem wordClass_eq_of_module
    (hn : wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) w
      ≠ 0)
    (he : wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) w =
      wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) v) :
    wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w =
      wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) v := by
  have hW := hasOrthonormalWords_module h n
  have hd := reduce_eq_reduce_iff.1 he
  have hvn : v.foldr (fun j => (highestWeightModule_isIntegrable D n).kashiwaraF j)
      (highestWeightVector D n) ∉ qMul (wordLattice
        (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n)) :=
    fun hq => hn (he.trans (reduce_eq_zero_iff.2 hq))
  have hwv : wordWeight w = wordWeight v := by
    by_contra hne
    have := (hW.congr_iff hvn).1 hd
    rw [hW.orth w v hne] at this
    exact not_isSmall_of_sub_one this isSmall_zero
  have hle := qMul_mono (latticePart_le_highestWeightCrystalLattice (D := D) n (wordWeight w))
  have hwn : wordVector D n w ∉ qMul (latticePart D n (wordWeight w)) := fun hq =>
    hn (reduce_eq_zero_iff.2 (hle hq))
  have hvn' : wordVector D n v ∉ qMul (latticePart D n (wordWeight v)) := fun hq =>
    hvn (qMul_mono (latticePart_le_highestWeightCrystalLattice (D := D) n (wordWeight v)) hq)
  have h1 := embed_wordVector_sub_tmul_one h hwn
  have h2 := embed_wordVector_sub_tmul_one h hvn'
  have h3 : wordVector D n w - wordVector D n v ∈ qMul (latticePart D n (wordWeight w)) :=
    ((h _).orthonormal_module n).congr ⟨w, rfl⟩ ⟨v, hwv.symm⟩ ((hW.congr_iff hvn).1 hd)
  rw [← hwv] at h2
  have h4 := tmul_sub_tmul_mem_qMul (η := wordWeight w) (by simp) h3
    (hwv ▸ wordVector_mem_latticePart D n v)
    (ν' := 0) (y := (1 : NegativeHalf D)) (y' := 1) (by simp)
    (by simpa using NegativeHalf.wordVector_mem_latticePart D ([] : List I))
  have h5 : BosonTensor.embed (highestWeightVector D n)
      (NegativeHalf.wordVector D w - NegativeHalf.wordVector D v) ∈
      qMul (tensorLattice D n (wordWeight w)) := by
    rw [map_sub]
    convert add_mem (sub_mem h1 h2) h4 using 1
    abel
  exact reduce_eq_reduce_iff.2 (qMul_mono (latticePart_le_crystalLattice (wordWeight w))
    (mem_qMul_of_embed (fun μ _ => h μ) h5))

/-- The classes in `B(λ)` of two words agree when their classes in `B(∞)` agree. -/
lemma wordClass_module_eq_of_eq
    (he : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w =
      wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) v) :
    wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) w =
      wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) v := by
  refine reduce_eq_reduce_iff.2 ?_
  have h1 : projHighestWeight D n (NegativeHalf.wordVector D w - NegativeHalf.wordVector D v) ∈
      qMul (highestWeightCrystalLattice D n) := by
    rw [mem_qMul, ← map_smul]
    exact proj_mem_crystalLattice h n (mem_qMul.1 (reduce_eq_reduce_iff.1 he))
  rw [map_sub] at h1
  change wordVector D n w - wordVector D n v ∈ qMul (highestWeightCrystalLattice D n)
  convert sub_mem (add_mem h1 (proj_wordVector_sub h n v)) (proj_wordVector_sub h n w) using 1
  abel

variable {i : I} {b : wordClasses (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D)}
  {b' : wordClasses (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n)}

/-- A class of `B(∞)` and its non-zero image in `B(λ)` have the same `ε`. -/
lemma epsNat_module_eq (hb : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w = b.1)
    (hb' : wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n)
      w = b'.1) :
    (hasOrthonormalWords_module h n).epsNat i b' = (hasOrthonormalWords h).epsNat i b := by
  have hF := hasOrthonormalWords h
  have hV := hasOrthonormalWords_module h n
  suffices key : ∀ (m : ℕ) (b : wordClasses (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D))
      (b' : wordClasses (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n))
      (w : List I), wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w = b.1 →
      wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) w =
        b'.1 →
      hV.epsNat i b' = m → hF.epsNat i b = m from
    (key _ b b' w hb hb' rfl).symm
  intro m
  induction m with
  | zero =>
    intro b b' w hb hb' hm
    by_contra hne
    have h1 := (hF.isGreatest_epsNat i b).1
    obtain ⟨l, hl⟩ : ∃ l, hF.epsNat i b = l + 1 := ⟨hF.epsNat i b - 1, by omega⟩
    rw [hl, Set.mem_ofPred_eq, Function.iterate_succ_apply] at h1
    rcases Set.mem_insert_iff.1 (hF.isCrystalBasis_top.e_reduction i b b.2) with h0 | hc
    · rw [h0] at h1
      exact h1 (Function.iterate_fixed (map_zero _) l)
    obtain ⟨hc0, v, hv⟩ := hc
    have hfv : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D)
        (i :: v) = b.1 := by
      rw [← (hF.reductionMap_e_eq_iff (b := b) (c := ⟨_, hc0, v, hv⟩)).1 rfl]
      exact congrArg (reductionMap _ (map_mem_wordLattice i)) hv
    have he := (wordClass_module_eq_of_eq h (n := n) (hfv.trans hb.symm)).trans hb'
    have hv0 : wordClass (highestWeightModule_isIntegrable D n).kashiwaraF
        (highestWeightVector D n) v ≠ 0 := fun h0 => b'.2.1 (by
      have := congrArg (reductionMap _ (map_mem_wordLattice i)) h0
      rw [map_zero] at this
      exact he.symm.trans this)
    have h2 := hV.epsNat_e ((hV.reductionMap_e_eq_iff (i := i) (b := b')
      (c := ⟨_, wordClass_mem hv0⟩)).2 he)
    omega
  | succ m ih =>
    intro b b' w hb hb' hm
    have h1 := (hV.isGreatest_epsNat i b').1
    rw [hm, Set.mem_ofPred_eq, Function.iterate_succ_apply] at h1
    rcases Set.mem_insert_iff.1 (hV.isCrystalBasis_top.e_reduction i b' b'.2) with h0 | hc
    · rw [h0] at h1
      exact absurd (Function.iterate_fixed (map_zero _) m) h1
    obtain ⟨hc0, v, hv⟩ := hc
    have hfv : wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n)
        (i :: v) = b'.1 := by
      rw [← (hV.reductionMap_e_eq_iff (b := b') (c := ⟨_, hc0, v, hv⟩)).1 rfl]
      exact congrArg (reductionMap _ (map_mem_wordLattice i)) hv
    have he : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D)
        (i :: v) = b.1 :=
      (wordClass_eq_of_module h (hfv ▸ b'.2.1) (hfv.trans hb'.symm)).trans hb
    have hv0 : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) v ≠ 0 := fun h0 =>
      b.2.1 (by
        have := congrArg (reductionMap _ (map_mem_wordLattice i)) h0
        rw [map_zero] at this
        exact he.symm.trans this)
    have h2 := hF.epsNat_e ((hF.reductionMap_e_eq_iff (i := i) (b := b)
      (c := ⟨_, wordClass_mem hv0⟩)).2 he)
    have h3 := hV.epsNat_e (i := i) (b := b') (c := ⟨_, hc0, v, hv⟩) rfl
    rw [h2, ih ⟨_, wordClass_mem hv0⟩ ⟨_, hc0, v, hv⟩ v rfl hv (by omega)]

variable (R)

/-- The weight of the image is shifted by `λ`. -/
lemma wt_highestWeightCrystal {lam : {x : X // R.IsDominant x}} {b : NegativeHalf.crystalSet D}
    {b' : highestWeightCrystalSet D (R.dominantValues lam)}
    (hb : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w = b.1)
    (hb' : wordClass (highestWeightModule_isIntegrable D (R.dominantValues lam)).kashiwaraF
      (highestWeightVector D (R.dominantValues lam)) w = b'.1) :
    (highestWeightCrystal R h lam).wt b' = (lam : X) + (infinityCrystal R h).wt b := by
  change (lam : X) - R.natRootHom _ = (lam : X) + (0 - R.natRootHom _)
  rw [(hasOrthonormalWords h).classWeight_eq hb,
    (hasOrthonormalWords_module h _).classWeight_eq hb']
  abel

/-- `ε` is unchanged. -/
theorem eps_highestWeightCrystal {lam : {x : X // R.IsDominant x}} {i : I}
    {b : NegativeHalf.crystalSet D} {b' : highestWeightCrystalSet D (R.dominantValues lam)}
    (hb : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w = b.1)
    (hb' : wordClass (highestWeightModule_isIntegrable D (R.dominantValues lam)).kashiwaraF
      (highestWeightVector D (R.dominantValues lam)) w = b'.1) :
    (highestWeightCrystal R h lam).eps i b' = (infinityCrystal R h).eps i b :=
  congrArg (fun m : ℕ => ((m : ℤ) : WithBot ℤ)) (epsNat_module_eq h hb hb')

omit h in
lemma option_ext {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    {f : I → M →ₗ[RatFunc ℚ] M} {x₀ : M} {o o' : Option (wordClasses f x₀)}
    (he : o.elim 0 Subtype.val = o'.elim 0 Subtype.val) : o = o' := by
  rcases o with _ | c <;> rcases o' with _ | c'
  · rfl
  · exact absurd he.symm c'.2.1
  · exact absurd he c.2.1
  · exact congrArg some (Subtype.ext he)

lemma wordClass_module_eq_zero
    (he : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w = 0) :
    wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) w = 0 :=
  reduce_eq_zero_iff.2 <| by
    have h1 : projHighestWeight D n (NegativeHalf.wordVector D w) ∈
        qMul (highestWeightCrystalLattice D n) := by
      rw [mem_qMul, ← map_smul]
      exact proj_mem_crystalLattice h n (mem_qMul.1 (reduce_eq_zero_iff.1 he))
    change wordVector D n w ∈ qMul (highestWeightCrystalLattice D n)
    simpa using sub_mem h1 (proj_wordVector_sub h n w)

/-- The class of `1` in `B(∞)`. -/
def infinityStart : NegativeHalf.crystalSet D :=
  (hasOrthonormalWords h).startClass (by simp)

/-- The class of `v_λ` in `B(λ)`. -/
def highestWeightStart (n : I → ℕ) : highestWeightCrystalSet D n :=
  (hasOrthonormalWords_module h n).startClass (by simp)

open Classical in
omit h in
/-- The projection of `B(∞)` to `B(λ)` with zero adjoined. -/
def highestWeightProjection (n : I → ℕ) (b : NegativeHalf.crystalSet D) :
    Option (highestWeightCrystalSet D n) :=
  if hb : wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n)
      (classWord (b : wordClasses (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D))) ≠ 0
  then some ⟨_, wordClass_mem hb⟩ else none

lemma elim_highestWeightProjection {b : NegativeHalf.crystalSet D}
    (hw : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w = b.1) :
    (highestWeightProjection n b).elim 0 Subtype.val =
      wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) w := by
  rw [wordClass_module_eq_of_eq h (v := classWord b) (hw.trans (wordClass_classWord b).symm)]
  unfold highestWeightProjection
  split_ifs with hb
  · rfl
  · exact (not_not.1 hb).symm

/-- `B(∞)` projects onto `B(λ)`. -/
theorem isProjection_highestWeight (lam : {x : X // R.IsDominant x}) :
    Crystal.IsProjection (infinityCrystal R h) (highestWeightCrystal R h lam) (lam : X)
      (infinityStart h) (highestWeightStart h (R.dominantValues lam))
      (highestWeightProjection (R.dominantValues lam)) := by
  have hV := hasOrthonormalWords_module h (R.dominantValues lam)
  have hF := hasOrthonormalWords h
  have hπ : ∀ ⦃b c⦄, highestWeightProjection (R.dominantValues lam) b = some c →
      wordClass _ _ (classWord b) = c.1 := fun b c hbc => by
    rw [← elim_highestWeightProjection h (wordClass_classWord b), hbc]
    rfl
  refine ⟨option_ext ?_, fun i b => option_ext ?_, fun b c hbc => ?_, fun b c hbc i => ?_,
    fun b b' c hb hb' => ?_⟩
  · exact elim_highestWeightProjection h (w := []) rfl
  · have e1 : ((highestWeightProjection (R.dominantValues lam) b).bind
        ((highestWeightCrystal R h lam).f i)).elim 0 Subtype.val =
        wordClass _ _ (i :: classWord b) := by
      have e := elim_highestWeightProjection h (n := R.dominantValues lam) (wordClass_classWord b)
      change _ = reductionMap _ (map_mem_wordLattice i) (wordClass _ _ (classWord b))
      rw [← e]
      cases highestWeightProjection (R.dominantValues lam) b with
      | none => exact (map_zero _).symm
      | some c => exact elim_partialMap (hV.isCrystalBasis_top.f_reduction i c.1 c.2)
    refine e1.trans ?_
    have e0 : ((infinityCrystal R h).f i b).elim 0 Subtype.val =
        wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) (i :: classWord b) :=
      (elim_partialMap (hF.isCrystalBasis_top.f_reduction i b.1 b.2)).trans
        (congrArg (reductionMap _ (map_mem_wordLattice i)) (wordClass_classWord b).symm)
    cases hc : (infinityCrystal R h).f i b with
    | none =>
      rw [hc] at e0
      exact wordClass_module_eq_zero h e0.symm
    | some c =>
      rw [hc] at e0
      exact (elim_highestWeightProjection h e0.symm).symm
  · exact wt_highestWeightCrystal R h (wordClass_classWord b) (hπ hbc)
  · exact eps_highestWeightCrystal R h (wordClass_classWord b) (hπ hbc)
  · refine Subtype.ext ((wordClass_classWord b).symm.trans
      ((wordClass_eq_of_module h ?_ ((hπ hb).trans (hπ hb').symm)).trans (wordClass_classWord b')))
    rw [hπ hb]
    exact c.2.1

/-- In `B(∞)` every `ε_i` is a natural number, zero exactly where `ẽ_i` vanishes. -/
lemma exists_eps_infinityCrystal (i : I) (b : NegativeHalf.crystalSet D) :
    ∃ k : ℕ, (infinityCrystal R h).eps i b = ((k : ℤ) : WithBot ℤ) ∧
      ((infinityCrystal R h).e i b = none ↔ k = 0) :=
  ⟨_, rfl, (hasOrthonormalWords h).crystal_e_eq_none_iff i b⟩

lemma e_infinityStart (i : I) : (infinityCrystal R h).e i (infinityStart h) = none :=
  ((hasOrthonormalWords h).crystal_isHighestWeight (R := R) (μ₀ := 0) (by simp)).2.1 i

section Reduction

variable {p : Reduction (NegativeHalf.crystalLattice D) →ₗ[regularAtZero]
    Reduction (highestWeightCrystalLattice D n)}
  (hp : ∀ P : NegativeHalf.crystalLattice D,
    ∃ hm : projHighestWeight D n P ∈ highestWeightCrystalLattice D n,
      p (reduce P) = reduce (⟨_, hm⟩ : highestWeightCrystalLattice D n))
include hp

/-- The reduction of `P ↦ P v_λ` sends the class of a word in `B(∞)` to its class in `B(λ)`. -/
lemma projection_wordClass (w : List I) :
    p (wordClass (NegativeHalf.kashiwaraF D) 1 w) =
      wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n) w := by
  obtain ⟨_, e⟩ := hp ⟨_, foldr_mem_wordLattice _ _ w⟩
  exact e.trans (reduce_eq_reduce_iff.2 (proj_wordVector_sub h n w))

/-- The elements of `B(∞)` with non-zero image correspond bijectively to those of `B(λ)`. -/
theorem bijOn_projection :
    Set.BijOn p {b | b ∈ NegativeHalf.crystalSet D ∧ p b ≠ 0} (highestWeightCrystalSet D n) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨⟨-, w, rfl⟩, hb⟩
    exact ⟨hb, w, (projection_wordClass h hp w).symm⟩
  · rintro _ ⟨⟨-, w, rfl⟩, hb⟩ _ ⟨⟨-, v, rfl⟩, -⟩ he
    exact wordClass_eq_of_module h ((projection_wordClass h hp w).symm.trans_ne hb)
      ((projection_wordClass h hp w).symm.trans (he.trans (projection_wordClass h hp v)))
  · rintro _ ⟨hb, w, rfl⟩
    have e := projection_wordClass h hp w
    exact ⟨_, ⟨wordClass_mem fun h0 => hb (e.symm.trans ((congrArg p h0).trans (map_zero p))),
      e.trans_ne hb⟩, e⟩

/-- The reduction of `P ↦ P v_λ` commutes with `ẽ_i` at the elements of `B(∞)` that it does not
send to zero. -/
theorem projection_kashiwaraE (i : I)
    (h₁ : ∀ x ∈ NegativeHalf.crystalLattice D,
      NegativeHalf.kashiwaraE D i x ∈ NegativeHalf.crystalLattice D)
    (h₂ : ∀ x ∈ highestWeightCrystalLattice D n,
      (highestWeightModule_isIntegrable D n).kashiwaraE i x ∈ highestWeightCrystalLattice D n)
    {b : Reduction (NegativeHalf.crystalLattice D)} (hb : b ∈ NegativeHalf.crystalSet D)
    (hb0 : p b ≠ 0) :
    reductionMap ((highestWeightModule_isIntegrable D n).kashiwaraE i) h₂ (p b) =
      p (reductionMap (NegativeHalf.kashiwaraE D i) h₁ b) := by
  have hF := (hasOrthonormalWords h).isCrystalBasis_top
  have hV := (hasOrthonormalWords_module h n).isCrystalBasis_top
  have hpb := (bijOn_projection h hp).mapsTo ⟨hb, hb0⟩
  rcases Set.mem_insert_iff.1 (hF.e_reduction i b hb) with h0 | hc
  · refine Eq.trans ?_ ((congrArg p h0).trans (map_zero p)).symm
    refine (Set.mem_insert_iff.1 (hV.e_reduction i _ hpb)).resolve_right ?_
    intro hc
    obtain ⟨-, v, hv⟩ := id hc
    obtain ⟨-, w, hw⟩ := id hb
    have e1 : wordClass (highestWeightModule_isIntegrable D n).kashiwaraF (highestWeightVector D n)
        (i :: v) = p b := by
      rw [← (hV.f_eq_iff i _ hc _ hpb).2 rfl]
      exact congrArg (reductionMap _ (map_mem_wordLattice i)) hv
    have e2 : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) (i :: v) = b := by
      refine (wordClass_eq_of_module h (e1.trans_ne hb0) (e1.trans ?_)).trans hw
      rw [← hw]
      exact projection_wordClass h hp w
    have hv0 : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) v ≠ 0 := fun hz =>
      hb.1 (e2.symm.trans
        ((congrArg (reductionMap _ (map_mem_wordLattice i)) hz).trans (map_zero _)))
    exact hv0 (((hF.f_eq_iff i _ (wordClass_mem hv0) b hb).1 e2).symm.trans h0)
  · obtain ⟨-, v, hv⟩ := id hc
    have e1 : reductionMap _ (hV.f_mem i) (p (wordClass (NegativeHalf.kashiwaraF D) 1 v)) =
        p b := by
      rw [projection_wordClass h hp]
      refine (projection_wordClass h hp (i :: v)).symm.trans (congrArg p ?_)
      refine Eq.trans ?_ ((hF.f_eq_iff i _ hc b hb).2 rfl)
      exact congrArg (reductionMap _ (map_mem_wordLattice i)) hv
    have hne : p (wordClass (NegativeHalf.kashiwaraF D) 1 v) ≠ 0 := fun hz =>
      hb0 (e1.symm.trans ((congrArg (reductionMap _ (hV.f_mem i)) hz).trans (map_zero _)))
    have hvc : wordClass (NegativeHalf.kashiwaraF D) 1 v ∈ NegativeHalf.crystalSet D :=
      hv.symm.subst (motive := (· ∈ NegativeHalf.crystalSet D)) hc
    exact ((hV.f_eq_iff i _ ((bijOn_projection h hp).mapsTo ⟨hvc, hne⟩) _ hpb).1 e1).trans
      (congrArg p hv)

end Reduction

end Canon.QuantumGroup

end

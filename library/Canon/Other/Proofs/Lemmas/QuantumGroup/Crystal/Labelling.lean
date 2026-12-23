import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.CrystalProjection
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.GlobalData
import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Induction

/-!
# The labelling of `B(∞)` by its elements

The elements of `B(∞)`, each represented by a word vector in its class, form a labelling, and it
is compatible with every `V(λ)`.

## Main definitions

* `Canon.QuantumGroup.crystalLabelling`

## Main statements

* `Canon.QuantumGroup.crystalLabelling_isCompatible`
-/

noncomputable section

open scoped TensorProduct
open Finsupp (single)

namespace Canon.QuantumGroup

open CrystalLattice CrystalLattice.HasOrthonormalWords BosonTensor
open NegativeHalf (wordWeight crystalLattice crystalSet)

variable {I : Type*} {D : CartanDatum I} {n : I → ℕ} {i : I} {η : I →₀ ℕ}

/-- A word vector of `V(λ)` of non-zero class whose word vector in `f` is sent into `qL(∞)` by
`ẽ i` is congruent to a vector killed by `E_i`. -/
lemma exists_killed_of_kashiwaraE_mem_qMul {w : List I} (hw : wordWeight w = η)
    (hb : ∀ ν, single i 1 + ν = η → NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D w) ∈
      qMul (NegativeHalf.latticePart D ν))
    (hne : wordVector D n w ∉ qMul (latticePart D n η)) :
    ∃ c ∈ latticePart D n η, (E i : QuantumGroup D.rootLattice qVar) • c = 0 ∧
      wordVector D n w - c ∈ qMul (latticePart D n η) := by
  have hl : ∀ μ ≤ η, IsLatticeDegree D μ := fun μ _ => (isCrystalDegree D μ).toIsLatticeDegree
  have hx : wordVector D n w ∈ latticePart D n η := hw ▸ wordVector_mem_latticePart D n w
  obtain ⟨c, hc⟩ := exists_isString i (latticePart_le D n η hx)
  refine ⟨c 0, by simpa using (hc.mem_latticePart hl hx).1 0, hc.killed 0, ?_⟩
  rcases Nat.eq_zero_or_pos (η i) with h0 | hpos
  · have e := hc.sum_eq
    rw [h0, zero_add, Finset.sum_range_one, dividedF_zero_smul] at e
    rw [e, sub_self]
    exact zero_mem _
  obtain ⟨ν, rfl⟩ : ∃ ν, single i 1 + ν = η :=
    ⟨η - single i 1, add_tsub_cancel_of_le (Finsupp.single_le_iff.2 hpos)⟩
  have h0' := (wordVector_congr_left (n := n) w fun μ _ => isCrystalDegree D μ).resolve_left
    (by rwa [hw])
  rw [hw] at h0'
  have h1 := kashiwaraE_mem_qMul_tensorLattice rfl hl h0'
  rw [map_sub, ← embed_kashiwaraE] at h1
  have h2 := leftComponent_mem_qMul (add_mem h1 (kashiwaraE_tmul_one_congr hl rfl hx))
  rw [sub_add_sub_cancel, map_sub, leftComponent_embed, leftComponent_tmul, map_one,
    one_smul] at h2
  have hE : (highestWeightModule_isIntegrable D n).kashiwaraE i (wordVector D n w) ∈
      qMul (latticePart D n ν) := by
    simpa using sub_mem (proj_mem_qMul (fun μ _ => isCrystalDegree D μ) (hb ν rfl)) h2
  have hF := kashiwaraF_mem_qMul D n i hE
  convert hF using 1
  conv_lhs => rw [hc.sum_eq, show (single i 1 + ν : I →₀ ℕ) i + 1 = ν i + 1 + 1 by simp; omega,
    Finset.sum_range_succ', dividedF_zero_smul, add_sub_cancel_right]
  rw [hc.kashiwaraE.sum_eq, map_sum]
  exact Finset.sum_congr rfl fun m _ => (hc.kashiwaraE.kashiwaraF_dividedF_smul m).symm

variable (D) in
lemma reductionMap_kashiwaraF_mem_crystalSet (i : I) (b : crystalSet D) :
    reductionMap (NegativeHalf.kashiwaraF D i) (map_mem_wordLattice i) b.1 ∈ crystalSet D := by
  have h := hasOrthonormalWords (isCrystalDegree D)
  refine (Set.mem_insert_iff.1 (h.isCrystalBasis_top.f_reduction i b.1 b.2)).resolve_left
    fun h0 => ?_
  refine classWord_notMem b ?_
  rw [← wordClass_classWord b, wordClass, reductionMap_reduce, reduce_eq_zero_iff] at h0
  have h1 := map_mem_qMul _ (h.shortening.map_mem i) h0
  rwa [NegativeHalf.kashiwaraE_kashiwaraF_apply] at h1

variable (D) in
/-- The vectors of the elements of `B(∞)` span `L(∞)`. -/
lemma span_vec_eq : Submodule.span regularAtZero
    (Set.range fun b : crystalSet D => NegativeHalf.wordVector D (classWord b)) =
      crystalLattice D := by
  have h := hasOrthonormalWords (isCrystalDegree D)
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨b, rfl⟩
    exact foldr_mem_wordLattice _ _ _
  rintro _ ⟨w, rfl⟩
  refine le_of_le_sup_qMul (NegativeHalf.fg_latticePart D (wordWeight w))
    (Submodule.span_le.2 ?_) (NegativeHalf.wordVector_mem_latticePart D w)
  rintro _ ⟨v, hv, rfl⟩
  by_cases hc : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) v = 0
  · rw [← hv]
    exact Submodule.mem_sup_right ((isCrystalDegree D _).orthonormal.null ⟨v, rfl⟩
      (h.isSmall_left (reduce_eq_zero_iff.1 hc) v))
  set b : crystalSet D := ⟨_, wordClass_mem hc⟩
  have e := h.classWeight_eq (b := b) (w := v) rfl
  replace e : wordWeight (classWord b) = wordWeight w := e.trans hv
  rw [← add_sub_cancel (NegativeHalf.wordVector D (classWord b)) (NegativeHalf.wordVector D v)]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨b, rfl⟩)
    ((isCrystalDegree D _).orthonormal.congr ⟨v, hv⟩ ⟨_, e⟩
      ((h.congr_iff (classWord_notMem b)).1
        (reduce_eq_reduce_iff.1 (wordClass_classWord b).symm)))

variable (D) in
/-- The labelling of `B(∞)` by its elements, each represented by the vector of a word in its
class. -/
def crystalLabelling : NegativeHalf.CrystalLabelling D (crystalSet D) where
  deg b := classWeight b
  vec b := NegativeHalf.wordVector D (classWord b)
  one := (hasOrthonormalWords (isCrystalDegree D)).startClass NegativeHalf.form_one_one
  next i b := ⟨_, reductionMap_kashiwaraF_mem_crystalSet D i b⟩
  eps i b := (hasOrthonormalWords (isCrystalDegree D)).epsNat i b
  vec_one := by
    have h := hasOrthonormalWords (isCrystalDegree D)
    have e := h.classWeight_startClass NegativeHalf.form_one_one
    change wordWeight _ = 0 at e
    rw [show classWord (h.startClass NegativeHalf.form_one_one) = [] from
      of_not_not fun hne => NegativeHalf.wordWeight_ne_zero hne e, NegativeHalf.wordVector_nil]
  deg_one := (hasOrthonormalWords (isCrystalDegree D)).classWeight_startClass
    NegativeHalf.form_one_one
  deg_next i b := (hasOrthonormalWords (isCrystalDegree D)).classWeight_f (b := b) rfl
  vec_mem_weightSpace b := NegativeHalf.wordVector_mem_weightSpace _
  span_eq := span_vec_eq D
  span_top := by
    have h := hasOrthonormalWords (isCrystalDegree D)
    refine top_unique (h.span.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨w, rfl⟩
    exact Submodule.span_subset_span regularAtZero (RatFunc ℚ) _
      ((span_vec_eq D).ge (foldr_mem_wordLattice _ _ w))
  orth := by
    have h := hasOrthonormalWords (isCrystalDegree D)
    refine ⟨fun b => h.isSmall_norm_sub_one (classWord_notMem b), fun b c hne => ?_⟩
    by_cases e : classWeight b = classWeight c
    · refine ((isCrystalDegree D _).orthonormal.zeroOrOne ⟨classWord b, e⟩
        ⟨classWord c, rfl⟩).resolve_right fun h1 => hne (Subtype.ext ?_)
      rw [← wordClass_classWord b, ← wordClass_classWord c]
      exact reduce_eq_reduce_iff.2 ((h.congr_iff (classWord_notMem c)).2 h1)
    · exact (h.orth _ _ e).symm ▸ isSmall_zero
  vec_next i b := by
    refine (reduce_eq_reduce_iff (v := ⟨_, foldr_mem_wordLattice _ _ _⟩)
      (w := ⟨_, map_mem_wordLattice i _ (foldr_mem_wordLattice _ _ (classWord b))⟩)).1 ?_
    exact (wordClass_classWord _).trans
      (congrArg (reductionMap _ (map_mem_wordLattice i)) (wordClass_classWord b).symm)
  eps_next i b :=
    (hasOrthonormalWords (isCrystalDegree D)).epsNat_e
      ((hasOrthonormalWords (isCrystalDegree D)).reductionMap_e_eq_iff.2 rfl)
  exists_next i b hb := by
    have h := hasOrthonormalWords (isCrystalDegree D)
    rcases Set.mem_insert_iff.1 (h.isCrystalBasis_top.e_reduction i b.1 b.2) with h0 | hc
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hb
      have h1 := (h.isGreatest_epsNat i b).1
      rw [hm, Set.mem_ofPred_eq, Function.iterate_succ_apply, h0] at h1
      exact absurd (Function.iterate_fixed (map_zero _) m) h1
    · exact ⟨⟨_, hc⟩, Subtype.ext ((h.reductionMap_e_eq_iff (b := b) (c := ⟨_, hc⟩)).1 rfl)⟩
  exists_eps b hb := by
    have h := hasOrthonormalWords (isCrystalDegree D)
    obtain ⟨i, u, e⟩ := List.exists_cons_of_ne_nil (l := classWord b) fun e =>
      hb (h.eq_startClass NegativeHalf.form_one_one e)
    have hb' := wordClass_classWord b
    rw [e] at hb'
    have hu : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) u ≠ 0 := fun h0 =>
      b.2.1 (hb'.symm.trans
        ((congrArg (reductionMap _ (map_mem_wordLattice i)) h0).trans (map_zero _)))
    have h2 := h.epsNat_e (i := i) (b := b) (c := ⟨_, wordClass_mem hu⟩)
      (h.reductionMap_e_eq_iff.2 hb')
    exact ⟨i, by omega⟩
  kashiwaraE_mem := (hasOrthonormalWords (isCrystalDegree D)).shortening.map_mem
  kashiwaraE_vec i b hb := by
    have h := hasOrthonormalWords (isCrystalDegree D)
    by_contra h0
    have h1 : 1 ≤ h.epsNat i b := (h.isGreatest_epsNat i b).2 (by
      rw [Set.mem_ofPred_eq, Function.iterate_one, ← wordClass_classWord b, wordClass,
        reductionMap_reduce]
      exact fun e => h0 (reduce_eq_zero_iff.1 e))
    omega

/-- The vector of an element represents it. -/
lemma reduce_vec_crystalLabelling (b : crystalSet D) :
    ∃ m : (crystalLabelling D).vec b ∈ crystalLattice D, reduce ⟨_, m⟩ = b.1 :=
  ⟨_, wordClass_classWord b⟩

lemma crystalLabelling_vec_sub (b : crystalSet D) :
    projHighestWeight D n ((crystalLabelling D).vec b) - wordVector D n (classWord b) ∈
      qMul (highestWeightCrystalLattice D n) :=
  proj_wordVector_sub (isCrystalDegree D) n _

/-- An element survives in `V(λ)` when the vector there of any of its words is not a multiple of
`q`. -/
lemma mem_surviving_crystalLabelling_iff {b : crystalSet D} {w : List I}
    (hw : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) w = b.1) :
    b ∈ (crystalLabelling D).surviving n ↔
      wordVector D n w ∉ qMul (highestWeightCrystalLattice D n) := by
  have h1 := reduce_eq_reduce_iff.1 (wordClass_module_eq_of_eq (isCrystalDegree D) (n := n)
    (hw.trans (wordClass_classWord b).symm))
  have h2 := sub_mem (crystalLabelling_vec_sub (n := n) b) h1
  exact not_congr ⟨fun h => by simpa [wordVector] using sub_mem h h2,
    fun h => by simpa [wordVector] using add_mem h2 h⟩

variable (D n)

/-- The images of the surviving elements are orthonormal modulo `q`. -/
lemma isNearlyOrthonormal_proj_vec : IsNearlyOrthonormal (polarisation D n)
    fun b : (crystalLabelling D).surviving n =>
      projHighestWeight D n ((crystalLabelling D).vec b) := by
  have hd := isCrystalDegree D
  have hV := hasOrthonormalWords_module hd n
  refine IsNearlyOrthonormal.of_congr
    (e := fun b : (crystalLabelling D).surviving n => wordVector D n (classWord b.1))
    ⟨fun b => hV.isSmall_norm_sub_one
      ((mem_surviving_crystalLabelling_iff (wordClass_classWord b.1)).1 b.2),
      fun b c hne => ?_⟩
    (fun _ hv _ hw => bilin_mem_of_mem_span hV.regular hv hw)
    (fun b => foldr_mem_wordLattice _ _ _) fun b => crystalLabelling_vec_sub b.1
  by_cases e : classWeight b.1 = classWeight c.1
  · refine ((hd _).orthonormal_module n).zeroOrOne ⟨classWord b.1, e⟩
      ⟨classWord c.1, rfl⟩ |>.resolve_right fun h1 => hne (Subtype.ext (Subtype.ext ?_))
    have hb := (mem_surviving_crystalLabelling_iff (wordClass_classWord b.1)).1 b.2
    have hc := (mem_surviving_crystalLabelling_iff (wordClass_classWord c.1)).1 c.2
    rw [← wordClass_classWord b.1, ← wordClass_classWord c.1]
    exact wordClass_eq_of_module hd (n := n) (fun h0 => hb (reduce_eq_zero_iff.1 h0))
      (reduce_eq_reduce_iff.2 ((hV.congr_iff hc).2 h1))
  · exact (hV.orth _ _ e).symm ▸ isSmall_zero

/-- The images of the surviving elements span `L(λ)`. -/
lemma span_proj_vec : Submodule.span regularAtZero
    ((fun b => projHighestWeight D n ((crystalLabelling D).vec b)) ''
      (crystalLabelling D).surviving n) = highestWeightCrystalLattice D n := by
  have hd := isCrystalDegree D
  have hV := hasOrthonormalWords_module hd n
  have hF := hasOrthonormalWords hd
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨b, -, rfl⟩
    exact proj_mem_crystalLattice hd n ((crystalLabelling D).vec_mem b)
  rintro _ ⟨w, rfl⟩
  refine le_of_le_sup_qMul (fg_latticePart D n (wordWeight w)) (Submodule.span_le.2 ?_)
    (wordVector_mem_latticePart D n w)
  rintro _ ⟨v, hv, rfl⟩
  by_cases hvq : wordVector D n v ∈ qMul (highestWeightCrystalLattice D n)
  · rw [← hv]
    exact Submodule.mem_sup_right (wordVector_mem_qMul_latticePart hd hvq)
  have hc : wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D) v ≠ 0 := fun h0 => hvq (by
    have h1 := map_mem_qMul (projHighestWeight D n)
      (fun _ hy => proj_mem_crystalLattice hd n hy) (reduce_eq_zero_iff.1 h0)
    simpa [wordVector, NegativeHalf.wordVector] using sub_mem h1 (proj_wordVector_sub hd n v))
  set b : crystalSet D := ⟨_, wordClass_mem hc⟩
  have hb : b ∈ (crystalLabelling D).surviving n :=
    (mem_surviving_crystalLabelling_iff (w := v) rfl).2 hvq
  have e := hF.classWeight_eq (b := b) (w := v) rfl
  replace e : wordWeight (classWord b) = wordWeight w := e.trans hv
  have h1 := ((hd _).orthonormal_module n).congr ⟨v, hv⟩ ⟨_, e⟩
    ((hV.congr_iff ((mem_surviving_crystalLabelling_iff (wordClass_classWord b)).1 hb)).1
      (reduce_eq_reduce_iff.1 (wordClass_module_eq_of_eq hd (n := n)
        (wordClass_classWord b).symm)))
  have h2 := (hd _).proj_sub n _ e
  rw [show wordVector D n v = projHighestWeight D n ((crystalLabelling D).vec b) +
    (wordVector D n v - wordVector D n (classWord b) -
      (projHighestWeight D n (NegativeHalf.wordVector D (classWord b)) -
        wordVector D n (classWord b))) by simp [crystalLabelling]]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨b, hb, rfl⟩) (sub_mem h1 h2)

variable {D n}

/-- `f̃ i` keeps an element that does not survive from surviving. -/
lemma next_notMem_surviving {b : crystalSet D} (hb : b ∉ (crystalLabelling D).surviving n) :
    (crystalLabelling D).next i b ∉ (crystalLabelling D).surviving n := by
  have hd := isCrystalDegree D
  have hv := map_mem_qMul _ (map_mem_wordLattice
    (f := (highestWeightModule_isIntegrable D n).kashiwaraF) i) (not_not.1 hb)
  have h1 := add_mem (proj_kashiwaraF_sub hd n i ((crystalLabelling D).vec_mem b)) hv
  rw [sub_add_cancel] at h1
  have h2 := map_mem_qMul (projHighestWeight D n)
    (fun _ hy => proj_mem_crystalLattice hd n hy) ((crystalLabelling D).vec_next i b)
  rw [map_sub] at h2
  exact not_not.2 (by simpa using add_mem h2 h1)

/-- From a surviving element with `ε_i = 0` the steps of `f̃ i` outside are more than its weight. -/
lemma degreeWeight_lt_of_notMem_surviving {b : crystalSet D} {m : ℕ}
    (hb : b ∈ (crystalLabelling D).surviving n) (he : (crystalLabelling D).eps i b = 0)
    (hm : ((crystalLabelling D).next i)^[m] b ∉ (crystalLabelling D).surviving n) :
    degreeWeight D n ((crystalLabelling D).deg b) i < m := by
  have hd := isCrystalDegree D
  have hV := hasOrthonormalWords_module hd n
  have hF := hasOrthonormalWords hd
  by_contra! hk
  set v := classWord b
  change (m : ℤ) ≤ degreeWeight D n (wordWeight v) i at hk
  have hvne : wordVector D n v ∉ qMul (latticePart D n (wordWeight v)) := fun h =>
    (mem_surviving_crystalLabelling_iff (wordClass_classWord b)).1 hb
      (qMul_mono (latticePart_le_highestWeightCrystalLattice n _) h)
  have hE : ∀ ν, single i 1 + ν = wordWeight v →
      NegativeHalf.kashiwaraE D i (NegativeHalf.wordVector D v) ∈
        qMul (NegativeHalf.latticePart D ν) := fun ν hν => by
    rcases (hd (wordWeight v)).kashiwaraE_mem i ν hν v rfl with h0 | ⟨u, hu, h0⟩
    · exact h0
    · have h1 := sub_mem ((crystalLabelling D).kashiwaraE_vec i b he)
        (qMul_mono (latticePart_le_crystalLattice ν) h0)
      rw [show (crystalLabelling D).vec b = NegativeHalf.wordVector D v from rfl,
        sub_sub_cancel] at h1
      have h2 := (hd ν).orthonormal.null ⟨u, hu⟩ (hF.isSmall_left h1 u)
      simpa using add_mem h0 h2
  obtain ⟨c, hcL, hcE, hcv⟩ := exists_killed_of_kashiwaraE_mem_qMul rfl hE hvne
  have hwl := degreeSpace_le_weightLine D n i _ (latticePart_le D n _ hcL)
  have hstr : ∀ l : ℕ, wordVector D n (List.replicate l i ++ v) -
      (dividedF i l : QuantumGroup D.rootLattice qVar) • c ∈
        qMul (latticePart D n (single i l + wordWeight v)) := fun l => by
    induction l with
    | zero => simpa [dividedF_zero_smul] using hcv
    | succ l ih =>
      have h1 := kashiwaraF_mem_qMul D n i ih
      rw [map_sub, kashiwaraF_dividedF_smul_of_killed (latticePart_le D n _ hcL) hcE,
        ← add_assoc, ← Finsupp.single_add, add_comm 1] at h1
      rwa [List.replicate_succ, List.cons_append, wordVector_cons]
  have hcls : ∀ l : ℕ, wordClass (NegativeHalf.kashiwaraF D) (1 : NegativeHalf D)
      (List.replicate l i ++ v) = (((crystalLabelling D).next i)^[l] b).1 := fun l => by
    induction l with
    | zero => exact wordClass_classWord b
    | succ l ih =>
      rw [Function.iterate_succ_apply', List.replicate_succ, List.cons_append]
      show _ = reductionMap _ _ _
      rw [← ih]
      rfl
  have hWn : wordVector D n (List.replicate m i ++ v) ∈
      qMul (highestWeightCrystalLattice D n) :=
    not_not.1 fun h => hm ((mem_surviving_crystalLabelling_iff (hcls m)).2 h)
  have hFc : (dividedF i m : QuantumGroup D.rootLattice qVar) • c ∈
      qMul (highestWeightCrystalLattice D n) := by
    simpa using sub_mem hWn (qMul_mono (latticePart_le_highestWeightCrystalLattice n _) (hstr m))
  have hs := isSmall_bilin_of_mem_qMul (B := polarisation D n)
    (fun _ hp _ hq => bilin_mem_of_mem_span hV.regular hp hq) hFc (qMul_le _ hFc)
  rw [polarisation_dividedF_smul_dividedF_smul hcE hwl hcE, if_pos rfl] at hs
  have h2 := hs.sub ((isSmall_stringNorm_sub_one (D := D) i hk).mul_right
    (((hd _).orthonormal_module n).bilin_mem hcL hcL))
  have h3 : IsSmall (polarisation D n c c) := by
    convert h2 using 1
    ring
  have h4 : c ∈ qMul (latticePart D n (wordWeight v)) :=
    ((hd (wordWeight v)).orthonormal_module n).mem_qMul_of_isSmall
      ((hd (wordWeight v)).mem_span_module (latticePart_le D n _ hcL)) h3
  exact hvne (by simpa using add_mem hcv h4)

/-- The labelling of `B(∞)` by its elements is compatible with every `V(λ)`. -/
theorem crystalLabelling_isCompatible (D : CartanDatum I) (n : I → ℕ) :
    (crystalLabelling D).IsCompatible n :=
  ⟨isNearlyOrthonormal_proj_vec D n, span_proj_vec D n, fun _ _ => next_notMem_surviving,
    fun _ _ _ => degreeWeight_lt_of_notMem_surviving⟩

end Canon.QuantumGroup

end

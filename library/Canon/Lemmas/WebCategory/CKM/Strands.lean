/-
The strands labelled one in the spider of SL_n as a category with a crossing and a determinant.
-/
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.WebCategory.ColourStrands
import Canon.Lemmas.WebCategory.Generation
import Canon.Lemmas.WebCategory.HeckeAction
import Canon.Lemmas.WebCategory.CKM.Rungs
import Canon.Lemmas.WebCategory.CKM.Zigzags

/-!
# The strands labelled one

* `Skein.CKM.strands`: the webs between words of strands `1⁺`.
* `Skein.CKM.crossing`: the split after the merge of two strands as a crossing.
* `Skein.CKM.exists_action_eq`: the split after the merge of `k` strands as the image of an
  element of the Hecke algebra with sign character `[k]!`.
* `Skein.CKM.detData`: the determinant of `n` strands.
-/

universe u

open PresentedBicategory QuantumGroup Skein Skein.PlanarWebSignature Skein.PlanarWebCategory
open HeckeAlgebraB (incl)

namespace Skein.CKM

variable {n : ℕ} {K : Type u} [Field K] (v : Kˣ) (hn : 1 < n)

/-- The webs between words of strands `1⁺`. -/
def strands : LinearStrandCat.{u, u} K :=
  colourStrands (relations n v) (upward ⟨1, Nat.one_pos, hn⟩)

/-- The morphism of a combination of diagrams. -/
def webMor {a b : ℕ} (m : (signature n).Diagram K) (h : m ∈ webSpan K (ones hn a) (ones hn b)) :
    (strands v hn).Hom a b :=
  Hom₂.mk (allRelations (relations n v)) m h

variable {v hn}

/-- Diagrams that give the same web give the same morphism. -/
theorem webMor_congr {a b : ℕ} {m m' : (signature n).Diagram K}
    (h : DiagEq (relations n v) (ones hn a) (ones hn b) m m') :
    webMor v hn m h.mem_left = webMor v hn m' h.mem_right :=
  h.mk_eq

/-- Composition multiplies diagrams, the first below. -/
theorem comp_webMor {a b c : ℕ} {m m' : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) (h' : m' ∈ webSpan K (ones hn b) (ones hn c)) :
    (strands v hn).comp (webMor v hn m' h') (webMor v hn m h) =
      webMor v hn (m * m') (mul_mem_cells h h') :=
  rfl

/-- The boundary words of diagrams side by side. -/
theorem mem_side_by_side {a b c d : ℕ} {m m' : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) (h' : m' ∈ webSpan K (ones hn c) (ones hn d)) :
    whisk K [] (ones hn c) m * whisk K (ones hn b) [] m' ∈
      webSpan K (ones hn (a + c)) (ones hn (b + d)) :=
  mul_mem_cells (y := ones hn b ++ ones hn c) (whisk_mem _ _ h (by rw [ones_add]; rfl) rfl)
    (whisk_mem _ _ h' (List.append_nil _) (by rw [List.append_nil, ones_add]))

/-- The tensor product puts diagrams side by side. -/
theorem tens_webMor {a b c d : ℕ} {m m' : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) (h' : m' ∈ webSpan K (ones hn c) (ones hn d)) :
    (strands v hn).tens (webMor v hn m h) (webMor v hn m' h') =
      webMor v hn (whisk K [] (ones hn c) m * whisk K (ones hn b) [] m')
        (mem_side_by_side h h') :=
  rfl

/-- The identity is the empty diagram. -/
theorem one_eq_webMor (a : ℕ) :
    (strands v hn).one a = webMor v hn 1 (one_mem_webSpan rfl) :=
  rfl

/-- Moving a morphism keeps the diagram. -/
theorem cst_webMor {a b a' b' : ℕ} (ha : a = a') (hb : b = b') {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) (h' : m ∈ webSpan K (ones hn a') (ones hn b')) :
    (strands v hn).cst ha hb (webMor v hn m h) = webMor v hn m h' := by
  subst ha hb; rfl

/-- A multiple of a morphism. -/
theorem smul_webMor {a b : ℕ} (r : K) {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) :
    r • webMor v hn m h = webMor v hn (r • m) (Submodule.smul_mem _ r h) :=
  rfl

/-- A difference of morphisms. -/
theorem sub_webMor {a b : ℕ} {m m' : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) (h' : m' ∈ webSpan K (ones hn a) (ones hn b)) :
    webMor v hn m h - webMor v hn m' h' = webMor v hn (m - m') (Submodule.sub_mem _ h h') :=
  rfl

/-- A morphism with strands on the right. -/
theorem tens_one_webMor {a b : ℕ} (r : ℕ) {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) :
    (strands v hn).tens (webMor v hn m h) ((strands v hn).one r) =
      webMor v hn (whisk K [] (ones hn r) m)
        (whisk_mem _ _ h (by rw [ones_add]; rfl) (by rw [ones_add]; rfl)) :=
  Hom₂.mk_congr ((congrArg (_ * ·) (map_one _)).trans (mul_one _))

/-- A morphism with strands on the left. -/
theorem one_tens_webMor {a b : ℕ} (p : ℕ) {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn b)) :
    (strands v hn).tens ((strands v hn).one p) (webMor v hn m h) =
      webMor v hn (whisk K (ones hn p) [] m)
        (whisk_mem _ _ h (by rw [List.append_nil, ones_add]) (by rw [List.append_nil, ones_add])) :=
  Hom₂.mk_congr ((congrArg (· * _) (map_one _)).trans (one_mul _))

/-- An endomorphism with strands on the right. -/
theorem padRight_webMor {a r : ℕ} {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn a)) :
    (strands v hn).padRight a r (webMor v hn m h) =
      webMor v hn (whisk K [] (ones hn r) m)
        (whisk_mem _ _ h (by rw [ones_add]; rfl) (by rw [ones_add]; rfl)) :=
  Hom₂.mk_congr ((congrArg (_ * ·) (map_one _)).trans (mul_one _))

/-- An endomorphism with strands on the left. -/
theorem padLeft_webMor {p a : ℕ} {m : (signature n).Diagram K}
    (h : m ∈ webSpan K (ones hn a) (ones hn a)) :
    (strands v hn).padLeft p a (webMor v hn m h) =
      webMor v hn (whisk K (ones hn p) [] m)
        (whisk_mem _ _ h (by rw [List.append_nil, ones_add]) (by rw [List.append_nil, ones_add])) :=
  Hom₂.mk_congr ((congrArg (· * _) (map_one _)).trans (one_mul _))

variable (v hn)

/-- The bigon of two strands labelled one. -/
theorem mergeSplit_mul_self :
    DiagEq (relations n v) (ones hn 2) (ones hn 2) (mergeSplit n K * mergeSplit n K)
      (qInt v 2 • mergeSplit n K) := by
  have hb := bigon_diagEq v (K := K) (a := 1) (b := 1) hn
  have hx : ones hn 2 = strand n 1 ++ strand n 1 := by rw [ones_add hn 1 1, ones_one]
  rw [qBinomial_one_right] at hb
  have e := ((DiagEq.refl (rel := relations n v) (mergeWeb_mem (K := K) 1 1)).mul hb).mul
    (DiagEq.refl (rel := relations n v) (splitWeb_mem (K := K) 1 1))
  refine ((DiagEq.of_eq e.mem_left ?_).symm.trans (e.trans (DiagEq.of_eq e.mem_right ?_))).cast
    hx.symm hx.symm
  · simp [mergeSplit, mul_assoc]
  · simp [mergeSplit]

/-- The split after the merge of two strands labelled one is a crossing. -/
def crossing : LinearStrandCat.Crossing v (strands v hn) where
  u := webMor v hn (mergeSplit n K) (mergeSplit_mem hn)
  mul_self := by
    rw [LinearStrandCat.End.mul_def, comp_webMor]
    exact webMor_congr (mergeSplit_mul_self v hn)
  braid := by
    rw [padRight_webMor, padLeft_webMor, LinearStrandCat.End.mul_def, LinearStrandCat.End.mul_def]
    simp only [LinearStrandCat.End.mul_def]
    have h := mergeSplit_braid v hn (K := K)
    rw [← ones_one hn] at h
    simp only [comp_webMor, sub_webMor]
    refine Hom₂.mk_eq_mk_iff.2 ?_
    simp only [mul_assoc] at h
    exact h.sub_mem

/-- The split after the merge of `j + 1` strands is the image of an element with sign character
`[j + 1]!`, for `j ≤ n`; it is zero for `j = n`. -/
theorem exists_action_eq (hv : ∀ i : ℤ, v ^ i = 1 → i = 0) : ∀ j, j ≤ n →
    ∃ x, (crossing v hn).action (j + 1) x =
        webMor v hn (mergeSplitOnes n K (j + 1)) (mergeSplitOnes_mem hn (j + 1)) ∧
      ∀ χ : HeckeAlgebraB K ((v : K) ^ 2 - 1) ((v : K) ^ 2) (j + 1) →ₐ[K] K,
        (∀ i, χ (HeckeAlgebraB.T _ _ i) = -1) → χ x = qFactorial v (j + 1)
  | 0, _ => by
    refine ⟨1, ?_, fun χ _ => by simp [qFactorial_succ, qFactorial_zero]⟩
    rw [map_one, LinearStrandCat.End.one_def, one_eq_webMor]
    exact Hom₂.mk_congr (by simp [mergeSplitOnes, mergeOnes_one hn, splitOnes_one hn])
  | j + 1, hj => by
    obtain ⟨x, hx, hχx⟩ := exists_action_eq hv j (by omega)
    have hf : qFactorial v j ≠ 0 := qFactorial_ne_zero v hv j
    let last : Fin (j + 1 + 1 - 1) := ⟨j, by omega⟩
    let y := incl ((v : K) ^ 2 - 1) ((v : K) ^ 2) (Nat.le_add_right (j + 1) 1) x
    let uH : HeckeAlgebraB K ((v : K) ^ 2 - 1) ((v : K) ^ 2) (j + 1 + 1) :=
      (v : K) • 1 - ((v⁻¹ : Kˣ) : K) • HeckeAlgebraB.T _ _ last
    refine ⟨(qFactorial v j)⁻¹ • (y * uH * y) - qInt v (j : ℤ) • y, ?_, fun χ hχ => ?_⟩
    · have hy : (crossing v hn).action (j + 1 + 1) y =
          webMor v hn (whisk K [] (ones hn 1) (mergeSplitOnes n K (j + 1)))
            (whisk_mem _ _ (mergeSplitOnes_mem hn _) (by rw [ones_add hn (j + 1) 1]; rfl)
              (by rw [ones_add hn (j + 1) 1]; rfl)) := by
        rw [LinearStrandCat.Crossing.action_incl, hx, padRight_webMor]
      have hu : (crossing v hn).action (j + 1 + 1) uH =
          webMor v hn (whisk K (ones hn j) [] (mergeSplit n K))
            (whisk_mem _ _ (mergeSplit_mem hn) (by rw [List.append_nil, ← ones_add])
              (by rw [List.append_nil, ← ones_add])) := by
        rw [map_sub, map_smul, map_smul, map_one, LinearStrandCat.Crossing.action_T,
          LinearStrandCat.Crossing.gen, LinearStrandCat.Crossing.T, map_sub, map_smul, map_smul, map_one,
          smul_sub, smul_smul, smul_smul]
        have e1 : ((v⁻¹ : Kˣ) : K) * (v : K) ^ 2 = (v : K) := by
          rw [pow_two, ← mul_assoc, Units.inv_mul, one_mul]
        rw [e1, Units.inv_mul, sub_sub_cancel, one_smul]
        have h0 : j + 2 - (j + 2) = 0 := Nat.sub_self _
        refine eq_of_heq (((strands v hn).pad_heq _ _ _ _).trans ?_)
        refine HEq.trans (b := (strands v hn).tens ((strands v hn).tens ((strands v hn).one j)
          (webMor v hn (mergeSplit n K) (mergeSplit_mem hn))) ((strands v hn).one 0)) ?_ ?_
        · exact (strands v hn).tens_heq rfl rfl (by simp [last]) (by simp [last]) HEq.rfl
            ((strands v hn).one_heq (by simp [last]))
        · rw [(strands v hn).tens_one_zero]
          exact heq_of_eq (Hom₂.mk_congr ((congrArg (· * _) (map_one _)).trans (one_mul _)))
      rw [map_sub, map_smul, map_smul, map_mul, map_mul, hy, hu]
      simp only [LinearStrandCat.End.mul_def, comp_webMor, smul_webMor, sub_webMor]
      have h := (mergeSplit_recursion v hn (j := j) (K := K) (by omega)).smul (qFactorial v j)⁻¹
      have hA : whisk K [] (ones hn 1) (mergeSplitOnes n K (j + 1)) ∈
          webSpan K (ones hn (j + 1 + 1)) (ones hn (j + 1 + 1)) :=
        whisk_mem _ _ (mergeSplitOnes_mem hn _) (by rw [ones_add hn (j + 1) 1]; rfl)
          (by rw [ones_add hn (j + 1) 1]; rfl)
      rw [smul_smul, inv_mul_cancel₀ hf, one_smul, ← ones_one hn] at h
      have h2 := h.sub ((DiagEq.refl (rel := relations n v) hA).smul (qInt v (j : ℤ)))
      rw [add_sub_cancel_right] at h2
      refine Hom₂.mk_eq_mk_iff.2 ?_
      simpa only [mul_assoc] using h2.sub_mem
    · have hy : χ y = qFactorial v (j + 1) := hχx (χ.comp (incl _ _ (Nat.le_add_right _ 1)))
        fun i => by rw [AlgHom.comp_apply, HeckeAlgebraB.incl_T, hχ]
      have hu : χ uH = qInt v 2 := by
        simp only [uH, map_sub, map_smul, map_one, hχ, qInt_two, smul_eq_mul]
        ring
      rw [map_sub, map_smul, map_smul, map_mul, map_mul, hy, hu, smul_eq_mul, smul_eq_mul]
      rw [qFactorial_succ v (j + 1), qFactorial_succ v j]
      have h2 := qInt_two_mul v ((j : ℤ) + 1)
      rw [show (j : ℤ) + 1 - 1 = (j : ℤ) by ring] at h2
      push_cast
      linear_combination (qFactorial v j * qInt v ((j : ℤ) + 1)) * h2 +
        (qFactorial v j * qInt v ((j : ℤ) + 1) ^ 2 * qInt v 2) * inv_mul_cancel₀ hf

/-- The boundary words of the split into `n` strands. -/
theorem splitOnes_mem_top : splitOnes n K n ∈ webSpan K (ones hn 0) (ones hn n) := by
  have h := splitOnes_mem (K := K) hn n
  rwa [strand_of_le le_rfl] at h

/-- The boundary words of the merge of `n` strands. -/
theorem mergeOnes_mem_top : mergeOnes n K n ∈ webSpan K (ones hn n) (ones hn 0) := by
  have h := mergeOnes_mem (K := K) hn n
  rwa [strand_of_le le_rfl] at h

/-- The value of the first zigzag of the determinant. -/
theorem detData_zigzag :
    DiagEq (relations n v) (ones hn 1) (ones hn 1)
      (whisk K (ones hn 1) [] (splitOnes n K n) * whisk K [] (ones hn 1) (mergeOnes n K n))
      ((qFactorial v (n - 1) * (-1 : K) ^ (1 * (n - 1))) • 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hz := zigzag_split_merge' (K := K) v hn
  rw [Nat.add_sub_cancel] at hz
  have hm := mergeOnes_add v hn 1 j (by omega) (K := K)
  rw [Nat.add_comm 1 j, mergeOnes_one hn, map_one, one_mul, strand_of_le le_rfl] at hm
  have h1 : ones hn 1 = strand (j + 1) 1 := ones_one hn
  have h1' : [upward (oneLabel hn)] = ones hn 1 := rfl
  rw [h1'] at hz
  have hS : whisk K (ones hn 1) [] (splitOnes (j + 1) K (j + 1)) ∈
      webSpan K (ones hn 1) (ones hn 1 ++ ones hn (j + 1)) :=
    whisk_mem _ _ (splitOnes_mem_top hn) (by simp) (by simp)
  have a1 := (DiagEq.refl (rel := relations (j + 1) v) hS).mul
    ((hm.whisk [] (ones hn 1)).cast (by
      rw [List.nil_append, ← ones_add, ← ones_add]; exact congrArg (ones hn) (by omega)) (by rfl))
  have hfac := ((splitOnes_mergeOnes v hn j (by omega) (K := K)).whisk
    (ones hn 1) (ones hn 1))
  have hsp : whisk K (ones hn 1) [] (splitWeb (n := j + 1) K j 1) ∈
      webSpan K (ones hn 1) (ones hn 1 ++ strand (j + 1) j ++ ones hn 1) :=
    whisk_mem _ _ (splitWeb_mem j 1) (by rw [strand_of_le le_rfl]; simp) (by rw [h1]; simp)
  have hme : whisk K [] (ones hn 1) (mergeWeb (n := j + 1) K 1 j) ∈
      webSpan K (ones hn 1 ++ strand (j + 1) j ++ ones hn 1) (ones hn 1) :=
    whisk_mem _ _ (mergeWeb_mem 1 j) (by rw [h1]; simp) (by rw [strand_of_le (by omega)]; simp)
  have a2 := ((DiagEq.refl (rel := relations (j + 1) v) hsp).mul hfac).mul
    (DiagEq.refl (rel := relations (j + 1) v) hme)
  have a3 := hz.smul (qFactorial v j)
  refine (DiagEq.of_eq ?_ ?_).trans (a1.trans ((DiagEq.of_eq a1.mem_right ?_).trans (a2.trans
    ((DiagEq.of_eq a2.mem_right ?_).trans (a3.trans (DiagEq.of_eq a3.mem_right ?_))))))
  · exact mul_mem_cells hS (whisk_mem _ _ (mergeOnes_mem_top hn)
      (by rw [List.nil_append, ← ones_add, ← ones_add]; exact congrArg (ones hn) (by omega)) rfl)
  · rfl
  · simp [splitOnes, map_mul, whisk_whisk, h1, mul_assoc]
  · simp [map_smul, h1]
  · rw [smul_smul]

/-- The value of the second zigzag of the determinant. -/
theorem detData_zigzag' :
    DiagEq (relations n v) (ones hn 1) (ones hn 1)
      (whisk K [] (ones hn 1) (splitOnes n K n) * whisk K (ones hn 1) [] (mergeOnes n K n))
      ((qFactorial v (n - 1) * (-1 : K) ^ ((n - 1) * 1)) • 1) := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hz := zigzag_split_merge (K := K) v hn
  rw [Nat.add_sub_cancel] at hz
  have hs := splitOnes_add v hn 1 j (by omega) (K := K)
  rw [Nat.add_comm 1 j, splitOnes_one hn, map_one, mul_one, strand_of_le le_rfl] at hs
  have h1 : ones hn 1 = strand (j + 1) 1 := ones_one hn
  have h1' : [upward (oneLabel hn)] = ones hn 1 := rfl
  rw [h1'] at hz
  have hM : whisk K (ones hn 1) [] (mergeOnes (j + 1) K (j + 1)) ∈
      webSpan K (ones hn 1 ++ ones hn (j + 1)) (ones hn 1) :=
    whisk_mem _ _ (mergeOnes_mem_top hn) (by simp) (by simp)
  have a1 := ((hs.whisk [] (ones hn 1)).cast (by rfl) (by
      rw [List.nil_append, ← ones_add, ← ones_add]; exact congrArg (ones hn) (by omega))).mul
    (DiagEq.refl (rel := relations (j + 1) v) hM)
  have hfac := ((splitOnes_mergeOnes v hn j (by omega) (K := K)).whisk
    (ones hn 1) (ones hn 1))
  have hsp : whisk K [] (ones hn 1) (splitWeb (n := j + 1) K 1 j) ∈
      webSpan K (ones hn 1) (ones hn 1 ++ strand (j + 1) j ++ ones hn 1) :=
    whisk_mem _ _ (splitWeb_mem 1 j) (by rw [strand_of_le (by omega)]; simp) (by rw [h1]; simp)
  have hme : whisk K (ones hn 1) [] (mergeWeb (n := j + 1) K j 1) ∈
      webSpan K (ones hn 1 ++ strand (j + 1) j ++ ones hn 1) (ones hn 1) :=
    whisk_mem _ _ (mergeWeb_mem j 1) (by rw [h1]; simp) (by rw [strand_of_le le_rfl]; simp)
  have a2 := ((DiagEq.refl (rel := relations (j + 1) v) hsp).mul hfac).mul
    (DiagEq.refl (rel := relations (j + 1) v) hme)
  have a3 := hz.smul (qFactorial v j)
  refine (DiagEq.of_eq ?_ ?_).trans (a1.trans ((DiagEq.of_eq a1.mem_right ?_).trans (a2.trans
    ((DiagEq.of_eq a2.mem_right ?_).trans (a3.trans (DiagEq.of_eq a3.mem_right ?_))))))
  · exact mul_mem_cells (whisk_mem _ _ (splitOnes_mem_top hn) rfl
      (by rw [List.nil_append, ← ones_add, ← ones_add]; exact congrArg (ones hn) (by omega))) hM
  · rfl
  · simp [mergeOnes, map_mul, whisk_whisk, h1, mul_assoc]
  · simp [map_smul, h1]
  · rw [smul_smul]

/-- The determinant of `n` strands labelled one. -/
def detData (hv : ∀ i : ℤ, v ^ i = 1 → i = 0) : LinearStrandCat.DetData (strands v hn) where
  n := n
  pos := by omega
  R := (crossing v hn).image
  one_mem := (crossing v hn).one_mem_image
  comp_mem := (crossing v hn).comp_mem_image
  tens_mem := (crossing v hn).tens_mem_image
  C := webMor v hn (splitOnes n K n) (splitOnes_mem_top hn)
  D := webMor v hn (mergeOnes n K n) (mergeOnes_mem_top hn)
  c := qFactorial v n
  c_ne_zero := qFactorial_ne_zero v hv n
  comp_D_C := by
    have h := (splitOnes_mergeOnes v hn n le_rfl (K := K)).cast (strand_of_le le_rfl)
      (strand_of_le le_rfl)
    exact h.mk_eq
  comp_C_D := by
    have hk : n - 1 + 1 = n := by omega
    obtain ⟨x, hx, -⟩ := exists_action_eq v hn hv (n - 1) (by omega)
    show webMor v hn (mergeSplitOnes n K n) (mergeSplitOnes_mem hn n) ∈ (crossing v hn).image n
    have key : ∀ k, k = n →
        webMor v hn (mergeSplitOnes n K k) (mergeSplitOnes_mem hn k) ∈ (crossing v hn).image k →
        webMor v hn (mergeSplitOnes n K n) (mergeSplitOnes_mem hn n) ∈
          (crossing v hn).image n := by
      intro k e h
      subst e
      exact h
    exact key _ hk ⟨x, hx⟩
  z := qFactorial v (n - 1) * (-1 : K) ^ (1 * (n - 1))
  z_ne_zero := mul_ne_zero (qFactorial_ne_zero v hv _) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  zigzag := by
    have h := detData_zigzag v hn (K := K)
    have hC : whisk K (ones hn 1) [] (splitOnes n K n) ∈
        webSpan K (ones hn 1) (ones hn (n + 1)) :=
      whisk_mem _ _ (splitOnes_mem_top hn) (by simp) (by
        rw [List.append_nil, ← ones_add]; exact congrArg (ones hn) (by omega))
    refine (congrArg₂ (fun g f => (strands v hn).comp g f) (tens_one_webMor 1 _)
      ((congrArg _ (one_tens_webMor 1 _)).trans (cst_webMor _ _ _ hC))).trans ?_
    exact webMor_congr h
  z' := qFactorial v (n - 1) * (-1 : K) ^ ((n - 1) * 1)
  z'_ne_zero := mul_ne_zero (qFactorial_ne_zero v hv _) (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
  zigzag' := by
    have h := detData_zigzag' v hn (K := K)
    have hC : whisk K [] (ones hn 1) (splitOnes n K n) ∈
        webSpan K (ones hn 1) (ones hn (1 + n)) :=
      whisk_mem _ _ (splitOnes_mem_top hn) (by simp) (by
        rw [List.nil_append, ← ones_add]; exact congrArg (ones hn) (by omega))
    refine (congrArg₂ (fun g f => (strands v hn).comp g f) (one_tens_webMor 1 _)
      ((congrArg _ (tens_one_webMor 1 _)).trans (cst_webMor _ _ _ hC))).trans ?_
    exact webMor_congr h

end Skein.CKM

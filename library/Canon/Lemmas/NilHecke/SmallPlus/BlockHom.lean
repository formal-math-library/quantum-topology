import Canon.Algebra.PDG.Restrict
import Canon.Algebra.PDG.Tensor
import Canon.Lemmas.NilHecke.BlockMonomial
import Canon.Lemmas.NilHecke.SmallPlus.Data

/-!
# Two blocks of strands as a morphism of p-DG algebras

Two disjoint blocks of `n` and of `m` of the `N` strands give a morphism of p-DG algebras
`NH_n ⊗ NH_m → NH_N` (`NilHecke.exists_blockHom`).  If neither block crosses the place `l`, the
element `e (x_0 + ⋯ + x_{l-1})` twists the restriction along it
(`NilHecke.isTwist_blockHom`): with `y = (x_0 ⋯ x_{l-1}) ^ e` one has
`∂ (y a) = y (∂ a + e (x_0 + ⋯ + x_{l-1}) a)`.
-/

noncomputable section

open MvPolynomial
open scoped TensorProduct

namespace NilHecke

universe u

/-- Two disjoint blocks of strands commute. -/
theorem commute_strandShift_of_disjoint (k : Type*) [CommSemiring k] {n m N o o' : ℕ}
    (h : o + n ≤ N) (h' : o' + m ≤ N) (hd : o + n ≤ o' ∨ o' + m ≤ o) (p : StrandAlgebra k n)
    (q : StrandAlgebra k m) :
    Commute (strandShift k n N o h p) (strandShift k m N o' h' q) := by
  have hgen : ∀ g ∈ Set.range (dot (n := n) k) ∪ Set.range (crossing (n := n) k),
      ∀ g' ∈ Set.range (dot (n := m) k) ∪ Set.range (crossing (n := m) k),
        Commute (strandShift k n N o h g) (strandShift k m N o' h' g') := by
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩) _ (⟨i', rfl⟩ | ⟨j', rfl⟩) <;>
      simp only [strandShift_dot, strandShift_crossing] <;>
      simp only [dot, crossing, Commute, SemiconjBy, ← map_mul]
    · exact RingQuot.mkAlgHom_rel k (StrandRel.dot_comm _ _)
    · exact (RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot_comm _ _
        (Fin.ne_of_val_ne (by simp [blockStrand, blockCrossing, leftStrand]; omega))
        (Fin.ne_of_val_ne (by simp [blockStrand, blockCrossing, rightStrand]; omega)))).symm
    · exact RingQuot.mkAlgHom_rel k (StrandRel.crossing_dot_comm _ _
        (Fin.ne_of_val_ne (by simp [blockStrand, blockCrossing, leftStrand]; omega))
        (Fin.ne_of_val_ne (by simp [blockStrand, blockCrossing, rightStrand]; omega)))
    · rcases hd with hd | hd
      · exact RingQuot.mkAlgHom_rel k (StrandRel.crossing_comm _ _
          (by simp only [blockCrossing]; omega))
      · exact (RingQuot.mkAlgHom_rel k (StrandRel.crossing_comm _ _
          (by simp only [blockCrossing]; omega))).symm
  induction (adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top :
      p ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
    using Algebra.adjoin_induction with
  | mem g hg =>
    induction (adjoin_range_dot_union_range_crossing k m ▸ Algebra.mem_top :
        q ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
      using Algebra.adjoin_induction with
    | mem g' hg' => exact hgen g hg g' hg'
    | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
    | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂
  | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact h₁.add_left h₂
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_left h₂

/-- A block keeps the degrees. -/
theorem strandShift_mem (k : Type*) [CommSemiring k] {n N o : ℕ} (h : o + n ≤ N) {d : ℤ}
    {a : StrandAlgebra k n} (ha : a ∈ strandGrading k n d) :
    strandShift k n N o h a ∈ strandGrading k N d := by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    refine Submodule.subset_span ⟨l.map (Sum.map (blockStrand n N o h) (blockCrossing n N o h)),
      ?_, ?_⟩
    · rw [← hl, List.map_map]
      exact congrArg List.sum (List.map_congr_left fun g _ => by cases g <;> rfl)
    · rw [map_list_prod, List.map_map, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun g _ => ?_)
      cases g <;> simp [strandShift_dot, strandShift_crossing]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha

section Field

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- A block commutes with the derivations that square the dots. -/
theorem dotSquareD_strandShift {n N o : ℕ} (h : o + n ≤ N) (a : StrandAlgebra k n) :
    dotSquareD k p N (strandShift k n N o h a) = strandShift k n N o h (dotSquareD k p n a) := by
  refine Algebra.map_derivation_eq_of_adjoin_eq_top (adjoin_range_dot_union_range_crossing k n)
    (dotSquareAlg k p n).isPDGAlgebra.leibniz (dotSquareAlg k p N).isPDGAlgebra.leibniz _ ?_ a
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · rw [dotSquareD_dot, map_pow, strandShift_dot, dotSquareD_dot]
  · rw [dotSquareD_crossing, map_sub, map_neg, map_mul, map_mul, strandShift_dot, strandShift_dot,
      strandShift_crossing, dotSquareD_crossing, leftStrand_blockCrossing,
      rightStrand_blockCrossing]

/-- Two disjoint blocks of strands give a morphism of p-DG algebras. -/
theorem exists_blockHom {n m N o o' : ℕ} (h : o + n ≤ N) (h' : o' + m ≤ N)
    (hd : o + n ≤ o' ∨ o' + m ≤ o) :
    ∃ ι : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
        (dotSquareAlg k p N),
      ∀ (a : StrandAlgebra k n) (b : StrandAlgebra k m),
        ι.toNonUnitalAlgHom (a ⊗ₜ[k] b) = strandShift k n N o h a * strandShift k m N o' h' b := by
  let φ : StrandAlgebra k n ⊗[k] StrandAlgebra k m →ₐ[k] StrandAlgebra k N :=
    Algebra.TensorProduct.lift (strandShift k n N o h) (strandShift k m N o' h')
      (commute_strandShift_of_disjoint k h h' hd)
  have hφ : ∀ a b, φ (a ⊗ₜ b) = strandShift k n N o h a * strandShift k m N o' h' b :=
    fun a b => Algebra.TensorProduct.lift_tmul _ _ _ a b
  refine ⟨⟨φ.toNonUnitalAlgHom, fun i t ht => ?_, fun t => ?_⟩, hφ⟩
  · refine Submodule.tensorGrading_induction (p := fun t => φ t ∈ strandGrading k N i)
      (by simp) (fun a b hab v hv w hw => ?_)
      (fun s t hs ht => by simpa using add_mem hs ht)
      (fun c t ht => by simpa using Submodule.smul_mem _ c ht) ht
    rw [hφ, ← hab]
    exact (gradedMonoid_strandGrading k N).mul_mem (strandShift_mem k h hv)
      (strandShift_mem k h' hw)
  · change φ (TensorProduct.map (dotSquareD k p n) LinearMap.id t +
      TensorProduct.map LinearMap.id (dotSquareD k p m) t) = dotSquareD k p N (φ t)
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hφ, (dotSquareAlg k p N).isPDGAlgebra.leibniz, dotSquareD_strandShift,
        dotSquareD_strandShift]
      simp [hφ]
    | add s t hs ht =>
      simp only [map_add] at hs ht ⊢
      rw [← hs, ← ht]
      abel

/-- If neither block crosses the place `l`, the element `e (x_0 + ⋯ + x_{l-1})` twists the
restriction along the blocks. -/
theorem isTwist_blockHom {n m N o o' : ℕ} {h : o + n ≤ N} {h' : o' + m ≤ N}
    {ι : PDG.AlgHom (PDG.Alg.tensor (dotSquareAlg k p n) (dotSquareAlg k p m))
        (dotSquareAlg k p N)}
    (hι : ∀ (a : StrandAlgebra k n) (b : StrandAlgebra k m),
        ι.toNonUnitalAlgHom (a ⊗ₜ[k] b) = strandShift k n N o h a * strandShift k m N o' h' b)
    {l : ℕ} (hl : o + n ≤ l ∨ l ≤ o) (hl' : o' + m ≤ l ∨ l ≤ o') (e : ℕ) :
    PDG.IsTwist ι (∑ i : Fin N, (if (i : ℕ) < l then (e : k) else 0) • dot k i) := by
  obtain ⟨φ, hφ⟩ := exists_dotAlgHom (k := k) N
  set s := Finset.univ.filter fun i : Fin N => (i : ℕ) < l
  set f : MvPolynomial (Fin N) k := e • ∑ i ∈ s, X i with hf
  have hc : ∑ i : Fin N, (if (i : ℕ) < l then (e : k) else 0) • dot k i = φ f := by
    simp only [hf, s, Finset.sum_filter, Finset.smul_sum, map_sum, ite_smul, zero_smul, smul_ite,
      smul_zero, Nat.cast_smul_eq_nsmul, apply_ite φ, map_nsmul, map_zero, hφ]
  rw [hc]
  have hfix : ∀ {r o₁ : ℕ} (h₁ : o₁ + r ≤ N), (o₁ + r ≤ l ∨ l ≤ o₁) → ∀ j,
      rename (Equiv.swap (leftStrand (blockCrossing r N o₁ h₁ j))
        (rightStrand (blockCrossing r N o₁ h₁ j))) f = f := by
    intro r o₁ h₁ hr j
    rw [hf, map_nsmul, map_sum]
    simp only [rename_X]
    congr 1
    refine Finset.sum_equiv (Equiv.swap _ _) (fun i => ?_) fun i _ => rfl
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.swap_apply_def]
    have := j.isLt
    split_ifs with h2 h3
    · subst h2; simp [leftStrand, rightStrand, blockCrossing]; omega
    · subst h3; simp [leftStrand, rightStrand, blockCrossing]; omega
    · rfl
  have hcomm : ∀ {r o₁ : ℕ} (h₁ : o₁ + r ≤ N), (o₁ + r ≤ l ∨ l ≤ o₁) → ∀ g,
      Commute (φ f) (strandShift k r N o₁ h₁ g) := fun {r o₁} h₁ hr g =>
    commute_dotAlgHom_strandShift hφ (strandRepHom_injective k N) strandRepHom_dot
      strandRepHom_crossing h₁ (hfix h₁ hr) g
  refine .of_pow_apply_one ?_ ?_ (fun t => ?_) ?_
  · refine (hι 1 1).trans ?_
    rw [map_one, map_one, one_mul]
  · simp only [hf, map_nsmul, map_sum, hφ]
    exact nsmul_mem (sum_mem fun i _ => (Submodule.subset_span
      ⟨[(Sum.inl i : Fin N ⊕ Fin (N - 1))], by simp, by simp⟩ :
        dot k i ∈ strandGrading k N 2)) e
  · change Commute (φ f) (ι.toNonUnitalAlgHom (t : StrandAlgebra k n ⊗[k] StrandAlgebra k m))
    induction (t : StrandAlgebra k n ⊗[k] StrandAlgebra k m) using TensorProduct.induction_on with
    | zero => exact (map_zero ι.toNonUnitalAlgHom).symm ▸ Commute.zero_right _
    | tmul a b => rw [hι]; exact (hcomm h hl a).mul_right (hcomm h' hl' b)
    | add s t hs ht => exact (map_add ι.toNonUnitalAlgHom s t).symm ▸ hs.add_right ht
  · let D := mkDerivation k fun i : Fin N => (X i ^ 2 : MvPolynomial (Fin N) k)
    have hD : ∀ i, D (X i) = X i ^ 2 := fun i => mkDerivation_X k _ i
    set y : MvPolynomial (Fin N) k := (∏ i ∈ s, X i) ^ e
    have hleib := (dotSquareAlg k p N).isPDGAlgebra.leibniz
    have hy : D y = f * y := derivation_prod_X_pow hD id s e
    have step : ∀ a, dotSquareD k p N (φ y * a) =
        φ y * (dotSquareD k p N + LinearMap.mulLeft k (φ f)) a := fun a => by
      rw [hleib, algHom_derivation_of_sq hD hleib φ (fun i => by rw [hφ, dotSquareD_dot]),
        hy, LinearMap.add_apply, LinearMap.mulLeft_apply, mul_add,
        ← mul_assoc, ← map_mul φ y, mul_comm y f, add_comm]
    have pow : ∀ j : ℕ, ∀ a, (dotSquareD k p N ^ j) (φ y * a) =
        φ y * ((dotSquareD k p N + LinearMap.mulLeft k (φ f)) ^ j) a := fun j => by
      induction j with
      | zero => exact fun a => rfl
      | succ j ih =>
        intro a
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, step, ih]
    have h0 := pow p 1
    rw [show dotSquareD k p N ^ p = 0 from (dotSquareAlg k p N).isPDGAlgebra.pow_eq_zero,
      LinearMap.zero_apply] at h0
    refine strandRepHom_injective k N (LinearMap.ext fun P => ?_)
    have hP := LinearMap.congr_fun (congrArg (strandRepHom k N) h0) P
    rw [map_zero, map_mul, Module.End.mul_apply, LinearMap.zero_apply,
      rep_dotAlgHom hφ strandRepHom_dot] at hP
    rw [map_zero, LinearMap.zero_apply]
    exact (mul_eq_zero.1 hP.symm).resolve_left
      (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_ne_zero i))

end Field

end NilHecke

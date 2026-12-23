/-
Based graded complexes over a field are determined up to homotopy by their homology.
-/
import Canon.Lemmas.GradedModule.Concentrated
import Canon.Lemmas.Homology.GradedMatrixHomotopy
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Based graded complexes over a field

Over a field with the trivial grading a based graded complex reduces, by cancelling one nonzero
entry at a time, to one whose differential is zero.  The number of generators that are left in a
bidegree is the dimension of the homology there, so these dimensions determine the complex up to
homotopy.

## Main results

* `GradedMatrix.exists_isHomotopyEquivalent_zero`: the reduction.
* `GradedMatrix.finrank_homology_eq_card`: the generators left count the homology.
* `GradedMatrix.IsHomotopyEquivalent.of_card_eq`: complexes without differential with the same
  numbers of generators are equivalent.
-/

open Matrix GradedModule

namespace GradedMatrix

variable {K : Type*} [Field K] {G G' : Type} [Fintype G] [DecidableEq G] [Fintype G']
  [DecidableEq G']

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- For the trivial grading a matrix is homogeneous of height `k` exactly when its nonzero
entries raise the height by `k` and keep the degree. -/
theorem isHomogeneous_trivialGrading_iff {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ} {k : ℤ}
    {P : Matrix G G' K} :
    IsHomogeneous (trivialGrading K) gr gr' k P ↔
      ∀ x y, P x y ≠ 0 → gr' y = ((gr x).1 + k, (gr x).2) := by
  refine ⟨fun h x y hne => Prod.ext ((h x y).2 hne) ?_, fun h x y => ⟨?_, fun hne => ?_⟩⟩
  · by_contra hd
    exact hne ((mem_trivialGrading_of_ne (sub_ne_zero.2 (Ne.symm hd))).1 (h x y).1)
  · by_cases hne : P x y = 0
    · rw [hne]
      exact zero_mem _
    · rw [h x y hne, sub_self]
      exact mem_trivialGrading_zero _
  · rw [h x y hne]

/-- **Reduction over a field.**  A based graded complex over a field with the trivial grading is
homotopy equivalent to some of its generators with zero differential. -/
theorem exists_isHomotopyEquivalent_zero (gr : G → ℤ × ℤ) (M : Matrix G G K)
    (hM : IsHomogeneous (trivialGrading K) gr gr 1 M) (hsq : M * M = 0) :
    ∃ s : Finset G,
      IsHomotopyEquivalent (trivialGrading K) gr M (fun x : s => gr x.1) 0 := by
  induction hn : Fintype.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
    by_cases hM0 : M = 0
    · subst hM0
      exact ⟨Finset.univ, .of_reindex (Equiv.subtypeUnivEquiv Finset.mem_univ) (fun _ => 1)
        (fun _ => mem_trivialGrading_zero _) (fun _ => mem_trivialGrading_zero _)
        (fun _ => rfl) fun _ _ => by simp⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, M a b ≠ 0 := by
      by_contra h
      exact hM0 (Matrix.ext fun a b => by_contra fun hne => h ⟨a, b, hne⟩)
    have hgab := isHomogeneous_trivialGrading_iff.1 hM a b hab
    have hne : a ≠ b := fun h => by simpa [h] using congrArg Prod.fst hgab
    let W := {x : G // x ≠ a ∧ x ≠ b}
    let e : Unit ⊕ Unit ⊕ W ≃ G := Equiv.ofBijective
      (Sum.elim (fun _ => a) (Sum.elim (fun _ => b) Subtype.val)) <| by
        constructor
        · rintro (u | u | x) (v | v | y) h <;>
            simp only [Sum.elim_inl, Sum.elim_inr] at h
          · rfl
          · exact absurd h hne
          · exact absurd h.symm y.2.1
          · exact absurd h.symm hne
          · rfl
          · exact absurd h.symm y.2.2
          · exact absurd h x.2.1
          · exact absurd h x.2.2
          · rw [Subtype.ext h]
        · intro x
          by_cases hxa : x = a
          · exact ⟨Sum.inl (), hxa.symm⟩
          by_cases hxb : x = b
          · exact ⟨Sum.inr (Sum.inl ()), hxb.symm⟩
          · exact ⟨Sum.inr (Sum.inr ⟨x, hxa, hxb⟩), rfl⟩
    let ε : Unit → Kˣ := fun _ => Units.mk0 _ hab
    have hε : ∀ k k', M (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
        if k = k' then (ε k : K) else 0 := fun k k' => by
      rw [if_pos (Subsingleton.elim k k')]
      rfl
    let B : Matrix W W K := fun w w' => M w.1 w'.1 - M w.1 b * (M a b)⁻¹ * M a w'.1
    have hB : ∀ w w', B w w' = M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
        ∑ k, M (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * (((ε k)⁻¹ : Kˣ) : K) *
          M (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))) := fun w w' => by
      rw [Fintype.sum_unique, Units.val_inv_eq_inv_val]
      rfl
    have hM' := isHomogeneous_trivialGrading_iff.1 hM
    have hBh : IsHomogeneous (trivialGrading K) (fun w : W => gr w.1) (fun w : W => gr w.1) 1
        B := by
      refine isHomogeneous_trivialGrading_iff.2 fun w w' hne' => ?_
      by_cases h1 : M w.1 w'.1 = 0
      · simp only [B, h1, zero_sub, ne_eq, neg_eq_zero, mul_eq_zero, not_or] at hne'
        rw [hM' a w'.1 hne'.2]
        have h2 := hM' w.1 b hne'.1.1
        rw [hgab, Prod.mk.injEq] at h2
        exact Prod.ext h2.1 h2.2
      · exact hM' _ _ h1
    have hBB : B * B = 0 := by
      let ψ : Matrix Unit Unit K := Matrix.diagonal fun k => (((ε k)⁻¹ : Kˣ) : K)
      have h₁ := Cancellation.matching_mul_diagonal M e ε hε
      have h₂ := Cancellation.matching_diagonal_mul M e ε hε
      refine Matrix.ext_iff_vecMul.2 fun y => ?_
      rw [← Cancellation.matrixProj_matrixIncl M e ψ (y ᵥ* (B * B)), ← Matrix.vecMul_vecMul,
        ← Cancellation.redMatrix_diagonal M e ε B hB,
        Cancellation.matrixIncl_vecMul M e ψ hsq h₁ h₂,
        Cancellation.matrixIncl_vecMul M e ψ hsq h₁ h₂, Matrix.vecMul_vecMul, hsq,
        Matrix.vecMul_zero, map_zero, Matrix.vecMul_zero]
    have hpair : ∀ k, gr (e (Sum.inr (Sum.inl k))) =
        ((gr (e (Sum.inl k))).1 + 1, (gr (e (Sum.inl k))).2) := fun _ => hgab
    have heq := IsHomotopyEquivalent.of_matching hM hsq e ε (fun _ => mem_trivialGrading_zero _)
      hε hpair B hB
    have hcard : Fintype.card W < n := hn ▸ Fintype.card_subtype_lt (x := a) fun h => h.1 rfl
    obtain ⟨s, hs⟩ := ih _ hcard (fun w : W => gr w.1) B hBh hBB rfl
    refine ⟨s.map (Function.Embedding.subtype _), (heq.trans hs).trans ?_⟩
    refine .of_reindex
      ((Equiv.subtypeEquivRight fun x => ?_).trans
        (Equiv.subtypeSubtypeEquivSubtypeExists (fun x : G => x ≠ a ∧ x ≠ b) (· ∈ s)).symm)
      (fun _ => 1) (fun _ => mem_trivialGrading_zero _) (fun _ => mem_trivialGrading_zero _)
      (fun _ => rfl) fun _ _ => by simp
    simp [Finset.mem_map]

/-- **The generators left count the homology.**  If a based graded complex is homotopy equivalent
to a complex without differential, the cycles of one bidegree modulo the boundaries have the
dimension of the number of generators of that bidegree of the latter. -/
theorem finrank_homology_eq_card {gr : G → ℤ × ℤ} {M : Matrix G G K} {gr' : G' → ℤ × ℤ}
    (h : IsHomotopyEquivalent (trivialGrading K) gr M gr' 0) (i q : ℤ)
    (P₀ P₁ : Submodule K (G → K)) (hP₀ : ∀ f, f ∈ P₀ ↔ ∀ x, f x ≠ 0 → gr x = (i - 1, q))
    (hP₁ : ∀ f, f ∈ P₁ ↔ ∀ x, f x ≠ 0 → gr x = (i, q)) :
    Module.finrank K (↥(LinearMap.ker M.vecMulLinear ⊓ P₁) ⧸
        (P₀.map M.vecMulLinear).comap (LinearMap.ker M.vecMulLinear ⊓ P₁).subtype) =
      Fintype.card {x : G' // gr' x = (i, q)} := by
  obtain ⟨P, Q, H, H', hP, hQ, hH, -, hMP, hQM, hPQ, hQP⟩ := h
  rw [Matrix.zero_mul] at hQM
  rw [Matrix.mul_zero] at hMP
  rw [Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero] at hQP
  have hmove : ∀ {A B : Type _} [Fintype A] (gA : A → ℤ × ℤ) (gB : B → ℤ × ℤ) {k : ℤ}
      {T : Matrix A B K}, IsHomogeneous (trivialGrading K) gA gB k T → ∀ (f : A → K) (j : ℤ),
      (∀ x, f x ≠ 0 → gA x = (j, q)) → ∀ y, (f ᵥ* T) y ≠ 0 → gB y = (j + k, q) := by
    intro A B _ gA gB k T hT f j hf y hy
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
    rw [isHomogeneous_trivialGrading_iff.1 hT x y (right_ne_zero_of_mul hx),
      hf x (left_ne_zero_of_mul hx)]
  let Z := LinearMap.ker M.vecMulLinear ⊓ P₁
  let Ψ : ↥Z →ₗ[K] ({x : G' // gr' x = (i, q)} → K) :=
    (LinearMap.funLeft K K Subtype.val).comp (P.vecMulLinear.comp Z.subtype)
  have hsurj : Function.Surjective Ψ := fun g => by
    let g' : G' → K := fun x => if hx : gr' x = (i, q) then g ⟨x, hx⟩ else 0
    have hg' : ∀ x, g' x ≠ 0 → gr' x = (i, q) := fun x hx =>
      by_contra fun hne => hx (dif_neg hne)
    refine ⟨⟨g' ᵥ* Q, LinearMap.mem_ker.2 ?_, (hP₁ _).2 fun x hx => ?_⟩, ?_⟩
    · rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, ← hQM, Matrix.vecMul_zero]
    · rw [hmove gr' gr hQ g' i hg' x hx, add_zero]
    · funext x
      change ((g' ᵥ* Q) ᵥ* P) x.1 = g x
      rw [Matrix.vecMul_vecMul, hQP, Matrix.vecMul_one]
      exact dif_pos x.2
  have hker : LinearMap.ker Ψ = (P₀.map M.vecMulLinear).comap Z.subtype := by
    ext ⟨f, hf, hfP⟩
    have hfM : f ᵥ* M = 0 := hf
    constructor
    · intro hΨ
      have hzero : f ᵥ* P = 0 := by
        funext y
        by_contra hy
        have hgy : gr' y = (i, q) := by
          rw [hmove gr gr' hP f i ((hP₁ f).1 hfP) y hy, add_zero]
        exact hy (congrFun hΨ ⟨y, hgy⟩)
      refine ⟨-(f ᵥ* H), (hP₀ _).2 fun x hx => ?_, ?_⟩
      · rw [hmove gr gr hH f i ((hP₁ f).1 hfP) x fun h0 => hx (neg_eq_zero.2 h0), sub_eq_add_neg]
      · have h1 : f ᵥ* (P * Q) = f + (f ᵥ* H) ᵥ* M := by
          rw [hPQ, Matrix.vecMul_add, Matrix.vecMul_add, Matrix.vecMul_one,
            ← Matrix.vecMul_vecMul f M H, hfM, Matrix.zero_vecMul, zero_add,
            Matrix.vecMul_vecMul]
        rw [← Matrix.vecMul_vecMul, hzero, Matrix.zero_vecMul] at h1
        change (-(f ᵥ* H)) ᵥ* M = f
        rw [Matrix.neg_vecMul]
        exact (eq_neg_of_add_eq_zero_left h1.symm).symm
    · rintro ⟨g, -, hg⟩
      refine funext fun x => ?_
      have hg' : g ᵥ* M = f := hg
      change (f ᵥ* P) x.1 = 0
      rw [← hg', Matrix.vecMul_vecMul, hMP, Matrix.vecMul_zero]
      rfl
  rw [← hker, (Ψ.quotKerEquivOfSurjective hsurj).finrank_eq, Module.finrank_fintype_fun_eq_card]

/-- Complexes without differential with as many generators in every bidegree are homotopy
equivalent. -/
theorem IsHomotopyEquivalent.of_card_eq {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ}
    (h : ∀ p, Fintype.card {x // gr x = p} = Fintype.card {x // gr' x = p}) :
    IsHomotopyEquivalent (trivialGrading K) gr (0 : Matrix G G K) gr' 0 :=
  .of_reindex (Equiv.ofFiberEquiv fun p => Fintype.equivOfCardEq (h p).symm) (fun _ => 1)
    (fun _ => mem_trivialGrading_zero _) (fun _ => mem_trivialGrading_zero _)
    (fun x => Equiv.ofFiberEquiv_map _ x) fun _ _ => by simp

omit [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] in
/-- A matrix that is homogeneous for the trivial grading stays so when all degrees are set to
zero. -/
theorem IsHomogeneous.forgetDegree {gr : G → ℤ × ℤ} {gr' : G' → ℤ × ℤ} {k : ℤ}
    {P : Matrix G G' K} (h : IsHomogeneous (trivialGrading K) gr gr' k P) :
    IsHomogeneous (trivialGrading K) (fun x => ((gr x).1, 0)) (fun y => ((gr' y).1, 0)) k P :=
  isHomogeneous_trivialGrading_iff.2 fun x y hne => by
    rw [isHomogeneous_trivialGrading_iff.1 h x y hne]

/-- Homotopy equivalent based complexes stay so when all degrees are set to zero. -/
theorem IsHomotopyEquivalent.forgetDegree {gr : G → ℤ × ℤ} {M : Matrix G G K}
    {gr' : G' → ℤ × ℤ} {M' : Matrix G' G' K}
    (h : IsHomotopyEquivalent (trivialGrading K) gr M gr' M') :
    IsHomotopyEquivalent (trivialGrading K) (fun x => ((gr x).1, 0)) M
      (fun y => ((gr' y).1, 0)) M' :=
  let ⟨P, Q, H, H', hP, hQ, hH, hH', h⟩ := h
  ⟨P, Q, H, H', hP.forgetDegree, hQ.forgetDegree, hH.forgetDegree, hH'.forgetDegree, h⟩

end GradedMatrix

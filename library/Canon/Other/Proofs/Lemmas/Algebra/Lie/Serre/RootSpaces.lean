import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Nonzero
import Canon.Other.Proofs.Lemmas.Algebra.Lie.Serre.Sl2Injective
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylGroupFiniteType
import Canon.Other.Proofs.QuantumGroup.CartanDatum.LieAlgebra
import Canon.Other.Proofs.QuantumGroup.PivotalElement
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The root space decomposition of Serre's Lie algebra

For a Cartan datum of finite type and a field of characteristic zero the Lie algebra of the
Cartan matrix is the sum of the span of the `h i` and of one line for each root, the roots being
the positive roots of the datum and their negatives; so it has finite dimension.
-/

noncomputable section

namespace Canon.SerreAlgebra

open Finsupp

variable {I : Type*} [DecidableEq I]

variable {D : CartanDatum I} {k : Type*} [Field k]

/-- The iterated bracket of a word in given elements, nested to the right. -/
def wordBracket {L : Type*} [LieRing L] (g : I → L) : List I → L
  | [] => 0
  | [i] => g i
  | i :: j :: l => ⁅g i, wordBracket g (j :: l)⁆

/-- The degree of a word. -/
def content (l : List I) : I →₀ ℤ := (l.map fun i => single i 1).sum

omit [DecidableEq I] in
/-- The degree of a word is non-negative. -/
theorem content_nonneg (l : List I) : 0 ≤ content l := by
  induction l with
  | nil => simp [content]
  | cons i l ih =>
    simpa [content] using add_nonneg (single_nonneg.2 (zero_le_one (α := ℤ))) ih

omit [DecidableEq I] in
/-- Only the empty word has degree zero. -/
theorem eq_nil_of_content_eq_zero {l : List I} (h : content l = 0) : l = [] := by
  rcases l with _ | ⟨i, l⟩
  · rfl
  · have h1 := DFunLike.congr_fun h i
    have h2 : 0 ≤ content l i := content_nonneg l i
    simp [content] at h1 h2
    omega

variable (D k) in
/-- The part of degree `γ`: the span of the brackets of words in the `e` or in the `f` of that
degree, and of the `h i` in degree zero. -/
def piece (γ : I →₀ ℤ) : Submodule k (D.lieAlgebra k) :=
  Submodule.span k
    ({x | ∃ l, content l = γ ∧ wordBracket (genE k (Matrix.of D.a)) l = x} ∪
      ({x | ∃ l, -content l = γ ∧ wordBracket (genF k (Matrix.of D.a)) l = x} ∪
        {x | γ = 0 ∧ ∃ i, genH k (Matrix.of D.a) i = x}))

/-- A word in the `e` lies in its piece. -/
theorem wordBracketE_mem (l : List I) :
    wordBracket (genE k (Matrix.of D.a)) l ∈ piece D k (content l) :=
  Submodule.subset_span (Or.inl ⟨l, rfl, rfl⟩)

/-- A word in the `f` lies in its piece. -/
theorem wordBracketF_mem (l : List I) :
    wordBracket (genF k (Matrix.of D.a)) l ∈ piece D k (-content l) :=
  Submodule.subset_span (Or.inr (Or.inl ⟨l, rfl, rfl⟩))

/-- The `h i` lie in degree zero. -/
theorem genH_mem (i : I) : genH k (Matrix.of D.a) i ∈ piece D k 0 :=
  Submodule.subset_span (Or.inr (Or.inr ⟨rfl, i, rfl⟩))

/-- The degree of `e i`. -/
theorem genE_mem (i : I) : genE k (Matrix.of D.a) i ∈ piece D k (single i 1) := by
  simpa [content, wordBracket] using wordBracketE_mem (D := D) (k := k) [i]

/-- The degree of `f i`. -/
theorem genF_mem (i : I) : genF k (Matrix.of D.a) i ∈ piece D k (-single i 1) := by
  simpa [content, wordBracket] using wordBracketF_mem (D := D) (k := k) [i]

/-- An element of degree `γ` has weight `γ`. -/
theorem lie_genH_of_mem {γ : I →₀ ℤ} {x : D.lieAlgebra k} (hx : x ∈ piece D k γ) (i : I) :
    ⁅genH k (Matrix.of D.a) i, x⁆ = D.rootLattice.coroot i γ • x := by
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  have hE : ∀ l, ⁅genH k (Matrix.of D.a) i, wordBracket (genE k (Matrix.of D.a)) l⁆ =
      D.rootLattice.coroot i (content l) • wordBracket (genE k (Matrix.of D.a)) l := by
    intro l
    induction l with
    | nil => simp [wordBracket]
    | cons j l ih =>
      rcases l with _ | ⟨j', l⟩
      · simpa [wordBracket, content, CartanDatum.rootLattice_coroot_single] using hs.lie_H_E i j
      · rw [wordBracket, leibniz_lie, hs.lie_H_E, Matrix.of_apply, ih, zsmul_lie, lie_zsmul,
          ← add_smul, show content (j :: j' :: l) = single j 1 + content (j' :: l) from rfl,
          map_add, CartanDatum.rootLattice_coroot_single, one_mul]
  have hF : ∀ l, ⁅genH k (Matrix.of D.a) i, wordBracket (genF k (Matrix.of D.a)) l⁆ =
      D.rootLattice.coroot i (-content l) • wordBracket (genF k (Matrix.of D.a)) l := by
    intro l
    induction l with
    | nil => simp [wordBracket]
    | cons j l ih =>
      rcases l with _ | ⟨j', l⟩
      · simpa [wordBracket, content, CartanDatum.rootLattice_coroot_single] using hs.lie_H_F i j
      · rw [wordBracket, leibniz_lie, hs.lie_H_F, Matrix.of_apply, ih, neg_lie, zsmul_lie,
          lie_zsmul, ← neg_smul, ← add_smul,
          show content (j :: j' :: l) = single j 1 + content (j' :: l) from rfl,
          neg_add, map_add, map_neg, map_neg, CartanDatum.rootLattice_coroot_single, one_mul]
  induction hx using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨rfl, j, rfl⟩
    · exact hE l
    · exact hF l
    · simp [hs.lie_H_H]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => rw [lie_smul, ha, smul_comm]

/-- The word brackets in the `f`, and their images, of a given degree. -/
theorem lie_genE_wordBracketF (i : I) : ∀ (j : I) (l : List I),
    ⁅genE k (Matrix.of D.a) i, wordBracket (genF k (Matrix.of D.a)) (j :: l)⁆ ∈
      piece D k (single i 1 - content (j :: l)) ∧
    (l ≠ [] → ⁅genE k (Matrix.of D.a) i, wordBracket (genF k (Matrix.of D.a)) (j :: l)⁆ ∈
      Submodule.span k {x | ∃ m, single i 1 + content m = content (j :: l) ∧
        wordBracket (genF k (Matrix.of D.a)) m = x}) := by
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  intro j l
  induction l generalizing j with
  | nil =>
    refine ⟨?_, fun h => absurd rfl h⟩
    rcases eq_or_ne i j with rfl | hij
    · simpa [wordBracket, content, hs.lie_E_F_self] using genH_mem (D := D) (k := k) i
    · simp [wordBracket, hs.lie_E_F_ne i j hij]
  | cons j' l ih =>
    suffices hmain : ⁅genE k (Matrix.of D.a) i,
        wordBracket (genF k (Matrix.of D.a)) (j :: j' :: l)⁆ ∈
          Submodule.span k {x | ∃ m, single i 1 + content m = content (j :: j' :: l) ∧
            wordBracket (genF k (Matrix.of D.a)) m = x} by
      refine ⟨?_, fun _ => hmain⟩
      refine Submodule.span_le.2 ?_ hmain
      rintro x ⟨m, hm, rfl⟩
      rw [← hm, sub_add_cancel_left]
      exact wordBracketF_mem m
    rw [wordBracket, leibniz_lie]
    refine add_mem ?_ ?_
    · rcases eq_or_ne i j with rfl | hij
      · rw [hs.lie_E_F_self, lie_genH_of_mem (wordBracketF_mem (D := D) (k := k) (j' :: l)) i]
        refine zsmul_mem (Submodule.subset_span ?_) _
        exact ⟨j' :: l, rfl, rfl⟩
      · rw [hs.lie_E_F_ne i j hij, zero_lie]
        exact zero_mem _
    · rcases l with _ | ⟨j'', l⟩
      · rcases eq_or_ne i j' with rfl | hij
        · simp only [wordBracket, hs.lie_E_F_self]
          rw [← lie_skew, hs.lie_H_F, neg_neg]
          refine zsmul_mem (Submodule.subset_span ?_) _
          exact ⟨[j], by simp [content, add_comm], rfl⟩
        · simp [wordBracket, hs.lie_E_F_ne i j' hij]
      · have hle : Submodule.span k {x | ∃ m, single i 1 + content m = content (j' :: j'' :: l) ∧
            wordBracket (genF k (Matrix.of D.a)) m = x} ≤
          (Submodule.span k {x | ∃ m, single i 1 + content m = content (j :: j' :: j'' :: l) ∧
            wordBracket (genF k (Matrix.of D.a)) m = x}).comap
              (LieAlgebra.ad k _ (genF k (Matrix.of D.a) j)) := by
          refine Submodule.span_le.2 ?_
          rintro x ⟨m, hm, rfl⟩
          rcases m with _ | ⟨p, m⟩
          · simp [wordBracket]
          · refine Submodule.subset_span ⟨j :: p :: m, ?_, rfl⟩
            rw [show content (j :: j' :: j'' :: l) = single j 1 + content (j' :: j'' :: l) from rfl,
              ← hm, show content (j :: p :: m) = single j 1 + content (p :: m) from rfl]
            abel
        exact hle ((ih j').2 (List.cons_ne_nil _ _))

/-- Bracketing with `e i` raises the degree by `α_i`. -/
theorem lie_genE_mem {γ : I →₀ ℤ} {x : D.lieAlgebra k} (hx : x ∈ piece D k γ) (i : I) :
    ⁅genE k (Matrix.of D.a) i, x⁆ ∈ piece D k (γ + single i 1) := by
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
  | smul r a _ ha => rw [lie_smul]; exact Submodule.smul_mem _ _ ha
  | mem y hy =>
    rcases hy with ⟨_ | ⟨j, l⟩, rfl, rfl⟩ | ⟨_ | ⟨j, l⟩, rfl, rfl⟩ | ⟨rfl, j, rfl⟩
    · simp [wordBracket]
    · have := wordBracketE_mem (D := D) (k := k) (i :: j :: l)
      rwa [show content (i :: j :: l) = content (j :: l) + single i 1 from add_comm _ _] at this
    · simp [wordBracket]
    · rw [neg_add_eq_sub]
      exact (lie_genE_wordBracketF i j l).1
    · rw [← lie_skew, hs.lie_H_E, zero_add]
      exact neg_mem (zsmul_mem (genE_mem i) _)

/-- The Chevalley involution exchanges `e i` with `-f i`. -/
theorem isSerreFamily_chevalley :
    IsSerreFamily (Matrix.of D.a) (D.lieAlgebra k) (fun i => -genH k (Matrix.of D.a) i)
      (fun i => -genF k (Matrix.of D.a) i) (fun i => -genE k (Matrix.of D.a) i) := by
  have hs := isSerreFamily_gen (k := k) (A := Matrix.of D.a)
  have hit : ∀ (x y : D.lieAlgebra k) (n : ℕ), (fun z => ⁅x, z⁆)^[n] ⁅x, y⁆ = 0 →
      (fun z => ⁅-x, z⁆)^[n] ⁅-x, -y⁆ = 0 := by
    intro x y n h
    have e : ∀ m, (fun z => ⁅-x, z⁆)^[m] ⁅x, y⁆ =
        ((-1 : ℤ) ^ m) • (fun z => ⁅x, z⁆)^[m] ⁅x, y⁆ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, lie_zsmul, neg_lie,
          pow_succ, mul_neg_one, neg_smul, smul_neg]
    rw [neg_lie, lie_neg, neg_neg, e, h, smul_zero]
  refine ⟨fun i j => by simp [hs.lie_H_H], fun i => ?_, fun i j h => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => hit _ _ _ (hs.serre_F i j), fun i j => hit _ _ _ (hs.serre_E i j)⟩
  · simp only [neg_lie, lie_neg, neg_neg]
    rw [← lie_skew, hs.lie_E_F_self]
  · simp only [neg_lie, lie_neg, neg_neg]
    rw [← lie_skew, hs.lie_E_F_ne j i h.symm, neg_zero]
  · simp [hs.lie_H_F]
  · simp [hs.lie_H_E]

variable (D k) in
/-- The Chevalley involution. -/
def chevalley : D.lieAlgebra k →ₗ⁅k⁆ D.lieAlgebra k := lift isSerreFamily_chevalley

/-- The values of the Chevalley involution on the generators. -/
theorem chevalley_gen (i : I) :
    chevalley D k (genH k (Matrix.of D.a) i) = -genH k (Matrix.of D.a) i ∧
      chevalley D k (genE k (Matrix.of D.a) i) = -genF k (Matrix.of D.a) i ∧
        chevalley D k (genF k (Matrix.of D.a) i) = -genE k (Matrix.of D.a) i :=
  lift_gen isSerreFamily_chevalley i

/-- The Chevalley involution squares to the identity. -/
theorem chevalley_chevalley (x : D.lieAlgebra k) : chevalley D k (chevalley D k x) = x := by
  let S : LieSubalgebra k (D.lieAlgebra k) :=
    { LinearMap.eqLocus ((chevalley D k).comp (chevalley D k)).toLinearMap LinearMap.id with
      lie_mem' := fun {a b} ha hb => by
        change chevalley D k (chevalley D k ⁅a, b⁆) = ⁅a, b⁆
        change chevalley D k (chevalley D k a) = a at ha
        change chevalley D k (chevalley D k b) = b at hb
        rw [LieHom.map_lie, LieHom.map_lie, ha, hb] }
  refine eq_top_of_genE_genF_mem (Matrix.of D.a) S (fun i => ?_) (fun i => ?_) x
  · change chevalley D k (chevalley D k _) = _
    simp [(chevalley_gen i).2.1, (chevalley_gen i).2.2]
  · change chevalley D k (chevalley D k _) = _
    simp [(chevalley_gen i).2.1, (chevalley_gen i).2.2]

/-- The Chevalley involution sends degree `γ` to degree `-γ`. -/
theorem chevalley_mem {γ : I →₀ ℤ} {x : D.lieAlgebra k} (hx : x ∈ piece D k γ) :
    chevalley D k x ∈ piece D k (-γ) := by
  have e : ∀ {L : Type _} [LieRing L] [LieAlgebra k L] (φ : D.lieAlgebra k →ₗ⁅k⁆ L)
      (g : I → D.lieAlgebra k) (g' : I → L) (_ : ∀ i, φ (g i) = -g' i) (l : List I),
      φ (wordBracket g l) = wordBracket g' l ∨ φ (wordBracket g l) = -wordBracket g' l := by
    intro L _ _ φ g g' hg l
    induction l with
    | nil => exact Or.inl (map_zero φ)
    | cons i l ih =>
      rcases l with _ | ⟨j, l⟩
      · exact Or.inr (hg i)
      · rw [wordBracket, wordBracket, φ.map_lie, hg]
        rcases ih with h | h <;> rw [h] <;> simp
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  | mem y hy =>
    rcases hy with ⟨l, rfl, rfl⟩ | ⟨l, rfl, rfl⟩ | ⟨rfl, j, rfl⟩
    · rcases e (chevalley D k) _ _ (fun i => (chevalley_gen i).2.1) l with h | h <;> rw [h]
      · exact wordBracketF_mem l
      · exact neg_mem (wordBracketF_mem l)
    · rw [neg_neg]
      rcases e (chevalley D k) _ _ (fun i => (chevalley_gen i).2.2) l with h | h <;> rw [h]
      · exact wordBracketE_mem l
      · exact neg_mem (wordBracketE_mem l)
    · rw [(chevalley_gen j).1, neg_zero]
      exact neg_mem (genH_mem j)

/-- Bracketing with `f i` lowers the degree by `α_i`. -/
theorem lie_genF_mem {γ : I →₀ ℤ} {x : D.lieAlgebra k} (hx : x ∈ piece D k γ) (i : I) :
    ⁅genF k (Matrix.of D.a) i, x⁆ ∈ piece D k (γ - single i 1) := by
  have h := chevalley_mem (lie_genE_mem (chevalley_mem hx) i)
  rw [LieHom.map_lie, chevalley_chevalley, (chevalley_gen i).2.1, neg_lie] at h
  rw [show γ - single i 1 = -(-γ + single i 1) by abel]
  exact neg_mem_iff.1 h

/-- The pieces span the Lie algebra. -/
theorem iSup_piece : ⨆ γ, piece D k γ = ⊤ := by
  let P := ⨆ γ, piece D k γ
  let S : LieSubalgebra k (D.lieAlgebra k) :=
    { carrier := {x | ∀ y ∈ P, ⁅x, y⁆ ∈ P}
      zero_mem' := fun y _ => by simp
      add_mem' := fun {a b} ha hb y hy => by rw [add_lie]; exact add_mem (ha y hy) (hb y hy)
      smul_mem' := fun r a ha y hy => by rw [smul_lie]; exact P.smul_mem r (ha y hy)
      lie_mem' := fun {a b} ha hb y hy => by
        rw [lie_lie]; exact sub_mem (ha _ (hb y hy)) (hb _ (ha y hy)) }
  have he : ∀ i, genE k (Matrix.of D.a) i ∈ S := fun i y hy => by
    induction hy using Submodule.iSup_induction' with
    | mem γ x hx => exact Submodule.mem_iSup_of_mem _ (lie_genE_mem hx i)
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
  have hf : ∀ i, genF k (Matrix.of D.a) i ∈ S := fun i y hy => by
    induction hy using Submodule.iSup_induction' with
    | mem γ x hx => exact Submodule.mem_iSup_of_mem _ (lie_genF_mem hx i)
    | zero => simp
    | add a b _ _ ha hb => rw [lie_add]; exact add_mem ha hb
  let T : LieSubalgebra k (D.lieAlgebra k) :=
    { P with lie_mem' := fun {a b} _ hb => eq_top_of_genE_genF_mem _ S he hf a b hb }
  exact eq_top_iff.2 fun x _ => eq_top_of_genE_genF_mem _ T
    (fun i => Submodule.mem_iSup_of_mem _ (genE_mem i))
    (fun i => Submodule.mem_iSup_of_mem _ (genF_mem i)) x

end Canon.SerreAlgebra

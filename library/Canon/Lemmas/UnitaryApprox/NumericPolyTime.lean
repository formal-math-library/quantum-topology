import Canon.Lemmas.Complexity.PolyTime.Finite
import Canon.Lemmas.Complexity.PolyTime.ListOps
import Canon.Lemmas.Complexity.PolyTime.Pi
import Canon.Lemmas.UnitaryApprox.NumericBound

/-!
# The exact arithmetic of numeric matrices in polynomial time

The operations of `Canon.Lemmas.UnitaryApprox.Numeric` on matrices of Gaussian integers over a
shared denominator are computed in polynomial time: the product of two matrices
(`UnitaryApprox.polyTime_numMat_mul`), the cost of two matrices (`UnitaryApprox.polyTime_sqCost`),
the comparison of two costs (`UnitaryApprox.polyTime_costLE`) and, the main point, the numeric
matrix of a word whose letters have numeric matrices computed in polynomial time from a
precision given in unary (`UnitaryApprox.polyTime_numWord`). The last one is a fold along the
word; the sizes of its values are bounded through `UnitaryApprox.numWord_take_below`.

The file also gives the choice between finitely many functions by a value of a finite coded
type (`Complexity.PolyTime.finiteCases`).
-/

namespace Complexity

open PCode

variable {α β : Type} [PCode α] [PCode β]

/-- The choice between finitely many functions computed in polynomial time, by a value of a
finite coded type that is itself computed in polynomial time. -/
theorem PolyTime.finiteCases {ι : Type} [PCode ι] [Finite ι] {c : α → ι} {f : ι → α → β}
    (hc : PolyTime c) (hf : ∀ i, PolyTime (f i)) : PolyTime fun a => f (c a) a := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  exact (PolyTime.finCases (ι := Fin n) (fun b => b) (fun _ => rfl) (c := fun a => e (c a))
    (f := fun j a => f (e.symm j) a) ((PolyTime.of_finite e).comp hc)
    fun j => hf (e.symm j)).congr fun a => by rw [Equiv.symm_apply_apply]

/-- The sum in the product of four copies of the natural numbers is computed in polynomial
time. -/
theorem polyTime_natGauss_add : PolyTime fun p : NatGauss × NatGauss => p.1 + p.2 :=
  (PolyTime.natGaussAdd PolyTime.fst' PolyTime.snd').congr fun _ => rfl

/-- The size of four natural numbers with at most `e` binary digits each is at most `4 * e`. -/
theorem NatGauss.size_le_of_below {z : NatGauss} {e : ℕ} (h : z.Below (2 ^ e)) :
    size z ≤ 4 * e := by
  obtain ⟨h1, h2, h3, h4⟩ := NatGauss.below_two_pow_iff.1 h
  rw [size_prod, size_prod, size_prod, size_nat, size_nat, size_nat, size_nat]
  omega

/-- Four natural numbers of total size at most `e` are less than `2 ^ e`. -/
theorem NatGauss.below_of_size_le {z : NatGauss} {e : ℕ} (h : size z ≤ e) :
    z.Below (2 ^ e) := by
  rw [size_prod, size_prod, size_prod, size_nat, size_nat, size_nat, size_nat] at h
  exact NatGauss.below_two_pow_iff.2 ⟨by omega, by omega, by omega, by omega⟩

end Complexity

open Complexity Complexity.PCode

namespace UnitaryApprox

variable {α : Type} [PCode α] {ι : Type} [Fintype ι]

/-- The product of two numeric matrices is computed in polynomial time. -/
theorem polyTime_numMat_mul : PolyTime fun p : NumMat ι × NumMat ι => p.1.mul p.2 := by
  unfold NumMat.mul
  refine PolyTime.prodMk (PolyTime.pi fun i => PolyTime.pi fun k =>
    PolyTime.finsetSum_of_add polyTime_natGauss_add _ fun j _ => ?_) ?_
  · fun_prop
  · fun_prop

/-- The cost of two numeric matrices is computed in polynomial time. -/
theorem polyTime_sqCost : PolyTime fun p : NumMat ι × NumMat ι => sqCost p.1 p.2 := by
  unfold sqCost diffNum NatGauss.sqPos NatGauss.sqNeg
  fun_prop

/-- The comparison of two costs is computed in polynomial time. -/
theorem polyTime_costLE : PolyTime fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => costLE p.1 p.2 := by
  unfold costLE
  fun_prop

/-- The size of a numeric matrix all of whose numbers have at most `e` binary digits. -/
theorem NumMat.size_le_of_below {A : NumMat ι} {e : ℕ} (h : A.Below (2 ^ e)) :
    size A ≤ Fintype.card ι * (Fintype.card ι * (4 * e + 1) + 1) + e := by
  have h1 : ∀ i k, size (A.1 i k) ≤ 4 * e := fun i k => NatGauss.size_le_of_below (h.1 i k)
  have h2 : ∀ i, size (A.1 i) ≤ Fintype.card ι * (4 * e + 1) := fun i => by
    rw [PCode.size_pi]
    calc ∑ k, (size (A.1 i k) + 1) ≤ ∑ _k : ι, (4 * e + 1) :=
          Finset.sum_le_sum fun k _ => Nat.succ_le_succ (h1 i k)
      _ = Fintype.card ι * (4 * e + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h3 : size A.1 ≤ Fintype.card ι * (Fintype.card ι * (4 * e + 1) + 1) := by
    rw [PCode.size_pi]
    calc ∑ i, (size (A.1 i) + 1) ≤ ∑ _i : ι, (Fintype.card ι * (4 * e + 1) + 1) :=
          Finset.sum_le_sum fun i _ => Nat.succ_le_succ (h2 i)
      _ = Fintype.card ι * (Fintype.card ι * (4 * e + 1) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have h4 : size A.2 ≤ e := by
    rw [size_nat]
    exact Nat.size_le.2 h.2
  rw [size_prod]
  omega

/-- The numbers of a numeric matrix of size at most `e` are less than `2 ^ e`. -/
theorem NumMat.below_of_size_le {A : NumMat ι} {e : ℕ} (h : size A ≤ e) : A.Below (2 ^ e) := by
  rw [size_prod] at h
  refine ⟨fun i k => NatGauss.below_of_size_le ?_, ?_⟩
  · have h1 : size (A.1 i k) + 1 ≤ size (A.1 i) := by
      rw [PCode.size_pi (A.1 i)]
      exact Finset.single_le_sum (f := fun k => size (A.1 i k) + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    have h2 : size (A.1 i) + 1 ≤ size A.1 := by
      rw [PCode.size_pi A.1]
      exact Finset.single_le_sum (f := fun i => size (A.1 i) + 1) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  · have h1 : Nat.size A.2 ≤ e := by
      rw [← size_nat]
      omega
    exact Nat.size_le.1 h1

/-- **The numeric matrix of a word in polynomial time.** If the numeric matrix `gen p a` of each
letter `a` is computed in polynomial time from the precision `p` in unary, then the numeric
matrix of a word, for the matrices of the precision `p`, is computed in polynomial time from `p`
in unary and the word. -/
theorem polyTime_numWord [DecidableEq ι] [Finite α] {gen : ℕ → α → NumMat ι}
    (hgen : ∀ a, PolyTime fun l : List Unit => gen l.length a) :
    PolyTime fun p : List Unit × List α => numWord (gen p.1.length) p.2 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  -- the numbers of the matrices of the letters
  choose q hq using fun a => (hgen a).size_le
  obtain ⟨c, hc⟩ : ∃ c, 4 * Fintype.card ι ≤ 2 ^ c :=
    ⟨4 * Fintype.card ι, Nat.lt_two_pow_self.le⟩
  have hbelow : ∀ (l : List Unit) (a : α),
      (gen l.length a).Below (2 ^ (∑ a, q a).eval (size l)) := by
    intro l a
    refine (NumMat.below_of_size_le (hq a l)).mono (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [Polynomial.eval_finsetSum]
    exact Finset.single_le_sum (f := fun a => (q a).eval (size l)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ a)
  -- one step of the fold
  have hstep : PolyTime fun p : (List Unit × List α) × NumMat ι × α =>
      p.2.1.mul (gen p.1.1.length p.2.2) := by
    have hg : PolyTime fun p : (List Unit × List α) × NumMat ι × α => gen p.1.1.length p.2.2 :=
      PolyTime.finiteCases (c := fun p : (List Unit × List α) × NumMat ι × α => p.2.2)
        (f := fun a p => gen p.1.1.length a) (by fun_prop)
        fun a => (hgen a).comp (PolyTime.fst'.comp PolyTime.fst')
    exact PolyTime.comp (f := fun p : NumMat ι × NumMat ι => p.1.mul p.2)
      (g := fun p : (List Unit × List α) × NumMat ι × α => (p.2.1, gen p.1.1.length p.2.2))
      polyTime_numMat_mul ((PolyTime.fst'.comp PolyTime.snd').prodMk hg)
  -- the bound for the sizes
  set Q : Polynomial ℕ := ∑ a, q a with hQ
  have h := PolyTime.foldl (f := fun (p : List Unit × List α) S a => S.mul (gen p.1.length a))
    (init := fun _ => NumMat.one) (l := fun p => p.2) hstep (polyTime_const _) PolyTime.snd'
    (Polynomial.C (Fintype.card ι) * (Polynomial.C (Fintype.card ι) *
      (4 * ((Q + Polynomial.C c) * Polynomial.X + 1) + 1) + 1) +
      ((Q + Polynomial.C c) * Polynomial.X + 1)) ?_
  · exact h
  · intro p i _
    have hb := numWord_take_below hc (fun a => hbelow p.1 a) p.2 i
    have hs := NumMat.size_le_of_below hb
    have hl : p.2.length ≤ size p := by
      rw [size_prod]
      exact (length_le_size p.2).trans (Nat.le_add_left _ _)
    have hp : size p.1 ≤ size p := by
      rw [size_prod]
      exact Nat.le_add_right _ _
    have hQp : Q.eval (size p.1) ≤ Q.eval (size p) := Q.eval_mono_nat hp
    have he : (Q.eval (size p.1) + c) * p.2.length + 1 ≤ (Q.eval (size p) + c) * size p + 1 :=
      Nat.succ_le_succ (Nat.mul_le_mul (Nat.add_le_add_right hQp c) hl)
    refine hs.trans ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    gcongr

end UnitaryApprox

namespace Complexity

open UnitaryApprox

variable {α : Type} [PCode α] {ι : Type} [Fintype ι]

/-- The cost of two numeric matrices computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.sqCost {f g : α → NumMat ι} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => UnitaryApprox.sqCost (f a) (g a) :=
  PolyTime.comp (f := fun p : NumMat ι × NumMat ι => UnitaryApprox.sqCost p.1 p.2)
    (g := fun a => (f a, g a)) polyTime_sqCost (hf.prodMk hg)

/-- The comparison of two costs computed in polynomial time. -/
@[fun_prop]
theorem PolyTime.costLE {f g : α → ℕ × ℕ × ℕ} (hf : PolyTime f) (hg : PolyTime g) :
    PolyTime fun a => UnitaryApprox.costLE (f a) (g a) :=
  PolyTime.comp (f := fun p : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => UnitaryApprox.costLE p.1 p.2)
    (g := fun a => (f a, g a)) polyTime_costLE (hf.prodMk hg)

end Complexity

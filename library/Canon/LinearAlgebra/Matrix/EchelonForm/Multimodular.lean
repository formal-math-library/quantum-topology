import Canon.LinearAlgebra.Matrix.EchelonForm.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.Shortlex
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Echelon.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

open Matrix Polynomial

namespace Matrix

variable {m n K : Type*}

/-- Column `c` of `A` is a *pivot column*: in the reduced row echelon form `E = P A` of `A`
(`P` invertible) some row of `E` has its leading `1` in column `c`.
See more: Stein, Modular Forms: A Computational Approach, §7.1, unnumbered (after Definition 7.1).
Catalogue: nt-def-pivot-column. -/
def IsPivotColumn [Field K] [Fintype m] [DecidableEq m] [LinearOrder m] [LinearOrder n]
    (A : Matrix m n K) (c : n) : Prop :=
  ∃ P : GL m K, ((P : Matrix m m K) * A).IsReducedRowEchelon ∧
    ∃ i, ((P : Matrix m m K) * A).IsLeadingEntry i c

/-- The kernel vector of an echelon form `E` with pivot map `l` (`Matrix.IsPivotedBy E l`) for a
nonpivot column `j`: `1` at `j`, `-E i j` at the pivot column of each row `i`, `0` elsewhere.
See more: Stein, Modular Forms: A Computational Approach, §7.1, unnumbered ('Kernel of A').
Catalogue: nt-con-computing-the-kernel-of-a-matrix-from-its-echelon-form. -/
def echelonKernelVector [Ring K] [Fintype m] [DecidableEq n] (E : Matrix m n K)
    (l : m → WithTop n) (j : n) : n → K :=
  fun k => (if k = j then 1 else 0) - ∑ i, if l i = k then E i j else 0

/-- For `W₁, W₂` the column spans of `A₁, A₂`: the map `ker [A₁ | A₂] → W₁ ∩ W₂`,
`b ↦ A₁ (b|_{n₁})`, which lands in `W₂` because `A₁ b₁ = A₂ (-b₂)`.
See more: Stein, Modular Forms: A Computational Approach, §7.1, unnumbered
('Intersection of Subspaces').
Catalogue: nt-con-computing-the-intersection-of-two-subspaces-via-a-kernel. -/
def kernelToIntersection {n₁ n₂ : Type*} [Field K] [Fintype n₁] [Fintype n₂]
    (A₁ : Matrix m n₁ K) (A₂ : Matrix m n₂ K) :
    LinearMap.ker (fromCols A₁ A₂).mulVecLin →ₗ[K]
      ↥(LinearMap.range A₁.mulVecLin ⊓ LinearMap.range A₂.mulVecLin) :=
  LinearMap.codRestrict _ ((A₁.mulVecLin ∘ₗ LinearMap.funLeft K K Sum.inl) ∘ₗ Submodule.subtype _)
    fun b => Submodule.mem_inf.2 ⟨⟨_, rfl⟩, ⟨-(b.1 ∘ Sum.inr), by
      have h := b.2
      rw [LinearMap.mem_ker, mulVecLin_apply, fromCols_mulVec] at h
      simpa only [mulVecBilin_apply, mulVec_neg, LinearMap.funLeft, LinearMap.coe_comp,
        LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype, Function.comp_apply]
        using (eq_neg_of_add_eq_zero_left h).symm⟩⟩

/-- The *height* `H(A)` of a rational matrix: the largest of `|num|` and `den` over its entries
(in lowest terms); `0` for a matrix with no entries.
See more: Stein, Modular Forms: A Computational Approach, §7.3, unnumbered (before Algorithm 7.6).
Catalogue: nt-def-height-of-a-matrix. -/
def height [Fintype m] [Fintype n] (A : Matrix m n ℚ) : ℕ :=
  Finset.univ.sup fun ij : m × n => max (A ij.1 ij.2).num.natAbs (A ij.1 ij.2).den

end Matrix

/-- `x ≡ y (mod p)` for rationals: `p` divides neither denominator, and `p` divides the numerator
of `x - y` in lowest terms (the source takes `p` prime).
See more: Stein, Modular Forms: A Computational Approach, §7.3, unnumbered (before Algorithm 7.6).
Catalogue: nt-def-congruence-of-rationals-modulo-a-prime. -/
def Rat.ModEq (p : ℕ) (x y : ℚ) : Prop :=
  ¬ p ∣ x.den ∧ ¬ p ∣ y.den ∧ (p : ℤ) ∣ (x - y).num

/-- The order on pivot lists, Mathlib's shortlex order `List.Shortlex (· > ·)`: `l₁ < l₂` if `l₁`
is shorter, or of equal length and, at the first entry where they differ, the entry of `l₁` is
larger (`[1,2] < [1,2,3]`, `[1,2,7] < [1,2,5]`).
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.6, step (5).
Catalogue: nt-def-ordering-on-pivot-column-lists-maximal-optimal-pivot-list. -/
abbrev List.PivotLT : List ℕ → List ℕ → Prop :=
  List.Shortlex (· > ·)

/-- The pivot-list order is decidable: by `List.shortlex_def`, compare lengths, then `List.Lex`.
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.6, step (5).
Catalogue: nt-def-ordering-on-pivot-column-lists-maximal-optimal-pivot-list. -/
instance List.decidableRelPivotLT : DecidableRel List.PivotLT := fun _ _ =>
  decidable_of_iff' _ List.shortlex_def

/-- A pivot list `l` is *maximal* (*optimal*) among the lists `seen` so far: it is one of them and
none of them is larger in `List.PivotLT`.
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.6, step (5).
Catalogue: nt-def-ordering-on-pivot-column-lists-maximal-optimal-pivot-list. -/
def List.IsOptimalPivotList (seen : List (List ℕ)) (l : List ℕ) : Prop :=
  l ∈ seen ∧ ∀ l' ∈ seen, ¬ l.PivotLT l'

/-- Step (4) of rational reconstruction, for at most `fuel` rounds: while `|V₂| > b`, replace
`(U, V)` by `(V, U - ⌊U₂/V₂⌋ V)`.
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.4.
Catalogue: nt-con-rational-reconstruction-2. -/
def Rat.reconstructLoop (b : ℤ) : ℕ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, _, V => V
  | k + 1, U, V => if b < |V.2.2| then reconstructLoop b k V (U - (U.2.2 / V.2.2) • V) else V

/-- *Rational reconstruction* of `a` modulo `m > 1`: the `n/d` with `|n|, d ≤ √(m/2)`,
`gcd(n, d) = 1` and `n ≡ a d (mod m)`, or `none`. The half-extended Euclidean algorithm runs from
`U = (1, 0, m)`, `V = (0, 1, a mod m)`; the answer is `V₂/V₁` (sign carried by `V₁`).
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.4.
Catalogue: nt-con-rational-reconstruction-2. -/
def Rat.reconstruct (a m : ℤ) : Option ℚ :=
  let a := a % m
  if a = 0 ∨ a = 1 then some a else
    let b : ℤ := Nat.sqrt (m.toNat / 2)
    let V := reconstructLoop b m.toNat (1, 0, m) (0, 1, a)
    if |V.2.1| ≤ b ∧ Int.gcd V.2.2 V.2.1 = 1 then some ((V.2.2 : ℚ) / V.2.1) else none

/-- Entrywise rational reconstruction of an integer vector modulo `M`; `none` if an entry fails.
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.4.
Catalogue: nt-con-rational-reconstruction-2. -/
def Rat.reconstructPi {ι : Type*} [Fintype ι] (x : ι → ℤ) (M : ℤ) : Option (ι → ℚ) :=
  if h : ∀ i, (reconstruct (x i) M).isSome then some fun i => (reconstruct (x i) M).get (h i)
  else none

/-- The *multimodular echelon form* of `A` over `ℚ` from the pairwise coprime primes `ps`, with
`ech p` computing echelon forms over `𝔽_p`: rescale `A` to `A.num`; reduce `A.num` mod each `p`;
keep the `p` whose pivot list is maximal; lift by CRT to `∏ p`; reconstruct `E`; return `E` if
`H(dE) H(A.num) n < ∏ p` (`d` the denominator of `E`), else `none` (more primes are needed).
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.6.
Catalogue: nt-con-multimodular-algorithm-for-reduced-row-echelon-form-over-q. -/
def Matrix.multimodularRREF {m n : ℕ}
    (ech : (p : ℕ) → Matrix (Fin m) (Fin n) (ZMod p) → Matrix (Fin m) (Fin n) (ZMod p))
    (A : Matrix (Fin m) (Fin n) ℚ) (ps : List ℕ) (hps : ps.Pairwise Nat.Coprime) :
    Option (Matrix (Fin m) (Fin n) ℚ) :=
  let B := fun p => ech p (A.num.map fun x => (x : ZMod p))
  let piv := fun p => (B p).pivotSequence.map Fin.val
  let good := ps.filter fun p => ∀ q ∈ ps, ¬ (piv p).PivotLT (piv q)
  let lift := fun ij : Fin m × Fin n =>
    ((Nat.chineseRemainderOfList (fun p => (B p ij.1 ij.2).val) id good (hps.filter _) : ℕ) : ℤ)
  (Rat.reconstructPi lift good.prod).bind fun E =>
    let E : Matrix (Fin m) (Fin n) ℚ := of fun i j => E (i, j)
    if (((E.den : ℚ) • E).height * (A.num.map ((↑) : ℤ → ℚ)).height * n < good.prod) then some E
    else none

/-- The splitting `Ψ : 𝔽_p[X]/Φ_n → 𝔽_p^d`, `f ↦ (f(ζ))_ζ` over the primitive `n`-th roots `ζ`
in `𝔽_p` (an isomorphism when `p` splits completely in `ℚ(ζ_n)`), used to reduce echelon forms
over `ℤ[ζ_n]` mod `p` to `d` echelon forms over `𝔽_p`.
See more: Stein, Modular Forms: A Computational Approach, §7.3, Remark 7.7.
Catalogue: nt-con-multimodular-echelon-form-algorithm-over-a-cyclotomic-field. -/
noncomputable def AdjoinRoot.cyclotomicEvalAtRoots (p n : ℕ) [Fact p.Prime] [NeZero n] :
    AdjoinRoot (cyclotomic n (ZMod p)) →+* (primitiveRoots n (ZMod p) → ZMod p) :=
  RingHom.pi fun ζ => AdjoinRoot.lift (RingHom.id _) ζ.1 <| by
    rw [eval₂_id]
    exact ((mem_primitiveRoots (NeZero.pos n)).1 ζ.2).isRoot_cyclotomic (NeZero.pos n)

/-- `Ψ` as a ring isomorphism `𝔽_p[X]/Φ_n ≃ 𝔽_p^d` when `p ≡ 1 (mod n)`, i.e. when `p` splits
completely in `ℚ(ζ_n)`; `Ψ⁻¹` is its `symm`. `Ψ` is injective as `Φ_n = ∏ (X - ζ)` over the
primitive roots `ζ ∈ 𝔽_p`, and onto by Lagrange interpolation at them (the source inverts a matrix).
See more: Stein, Modular Forms: A Computational Approach, §7.3, Remark 7.7.
Catalogue: nt-con-multimodular-echelon-form-algorithm-over-a-cyclotomic-field. -/
noncomputable def AdjoinRoot.cyclotomicEvalAtRootsEquiv (p n : ℕ) [Fact p.Prime] [NeZero n]
    (h : p ≡ 1 [MOD n]) :
    AdjoinRoot (cyclotomic n (ZMod p)) ≃+* (primitiveRoots n (ZMod p) → ZMod p) :=
  RingEquiv.ofBijective (cyclotomicEvalAtRoots p n) <| by
    have hp := (Fact.out : p.Prime)
    obtain ⟨e, he⟩ := (Nat.modEq_iff_dvd' hp.one_le).1 h.symm
    obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
    rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
    have he0 : e ≠ 0 := by rintro rfl; have := hp.two_le; omega
    have hζ := (IsPrimitiveRoot.coe_units_iff.2 (hg ▸ IsPrimitiveRoot.orderOf g)).pow_of_dvd
      he0 (he ▸ dvd_mul_left _ _)
    rw [he, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero he0)] at hζ
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun v => ?_⟩
    · induction x using AdjoinRoot.induction_on with | ih f => ?_
      rw [AdjoinRoot.mk_eq_zero, cyclotomic_eq_prod_X_sub_primitiveRoots hζ]
      refine Finset.prod_dvd_of_coprime (fun a ha b hb hab => pairwise_coprime_X_sub_C
        (Subtype.val_injective (p := (· ∈ primitiveRoots n (ZMod p)))) (i := ⟨a, ha⟩)
        (j := ⟨b, hb⟩) (by simpa using hab)) fun ζ hζ' => dvd_iff_isRoot.2 ?_
      simpa [cyclotomicEvalAtRoots, lift_mk, eval₂_id] using congrFun hx ⟨ζ, hζ'⟩
    · refine ⟨mk _ (Lagrange.interpolate (primitiveRoots n (ZMod p)) id
        fun x => if hx : x ∈ primitiveRoots n (ZMod p) then v ⟨x, hx⟩ else 0), funext fun ζ => ?_⟩
      simp only [cyclotomicEvalAtRoots, RingHom.pi_apply, lift_mk, eval₂_id]
      rw [show ζ.1 = id ζ.1 from rfl, Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) ζ.2]
      simp [ζ.2]

/-- Reduction mod `p` of `ℤ[ζ_n] = ℤ[X]/Φ_n` onto `𝔽_p[X]/Φ_n = ℤ[ζ_n]/(p)`: `ζ_n ↦ X`, integer
coefficients mod `p`.
See more: Stein, Modular Forms: A Computational Approach, §7.3, Remark 7.7.
Catalogue: nt-con-multimodular-echelon-form-algorithm-over-a-cyclotomic-field. -/
noncomputable def AdjoinRoot.cyclotomicReduce (p n : ℕ) :
    AdjoinRoot (cyclotomic n ℤ) →+* AdjoinRoot (cyclotomic n (ZMod p)) :=
  map (Int.castRingHom _) _ _ (by rw [map_cyclotomic])

/-- The echelon form `ech p (f_ζ(A))` of the image of a matrix `A` over `ℤ[ζ_n]` under the
coordinate `f_ζ : ℤ[ζ_n] → 𝔽_p`, `ζ_n ↦ ζ`, of `Ψ`, for a primitive `n`-th root `ζ` in `𝔽_p`.
See more: Stein, Modular Forms: A Computational Approach, §7.3, Remark 7.7.
Catalogue: nt-con-multimodular-echelon-form-algorithm-over-a-cyclotomic-field. -/
noncomputable def Matrix.cyclotomicRREFAtRoot {r c n : ℕ} [NeZero n]
    (ech : (p : ℕ) → Matrix (Fin r) (Fin c) (ZMod p) → Matrix (Fin r) (Fin c) (ZMod p))
    (A : Matrix (Fin r) (Fin c) (AdjoinRoot (cyclotomic n ℤ))) (p : ℕ) [Fact p.Prime]
    (ζ : primitiveRoots n (ZMod p)) : Matrix (Fin r) (Fin c) (ZMod p) :=
  ech p (A.map fun x =>
    AdjoinRoot.cyclotomicEvalAtRoots p n (AdjoinRoot.cyclotomicReduce p n x) ζ)

/-- The echelon form of `A` over `ℤ[ζ_n]` modulo a split prime `p` (`p ≡ 1 (mod n)`): reduce `A`
mod `p`, apply each coordinate `f_ζ` of `Ψ` to get `d` matrices over `𝔽_p`, take their echelon
forms `ech p`, and reassemble each entry with `Ψ⁻¹`.
See more: Stein, Modular Forms: A Computational Approach, §7.3, Remark 7.7.
Catalogue: nt-con-multimodular-echelon-form-algorithm-over-a-cyclotomic-field. -/
noncomputable def Matrix.cyclotomicRREFModP {r c n : ℕ} [NeZero n]
    (ech : (p : ℕ) → Matrix (Fin r) (Fin c) (ZMod p) → Matrix (Fin r) (Fin c) (ZMod p))
    (A : Matrix (Fin r) (Fin c) (AdjoinRoot (cyclotomic n ℤ))) (p : ℕ) [Fact p.Prime]
    (h : p ≡ 1 [MOD n]) : Matrix (Fin r) (Fin c) (AdjoinRoot (cyclotomic n (ZMod p))) :=
  of fun i j => (AdjoinRoot.cyclotomicEvalAtRootsEquiv p n h).symm fun ζ =>
    A.cyclotomicRREFAtRoot ech p ζ i j

/-- The pivot lists of the echelon forms over `𝔽_p` from which `cyclotomicRREFModP` assembles the
echelon form of `A` modulo a split prime `p`; no lists if `p` is not a prime with `p ≡ 1 (mod n)`.
See more: Stein, Modular Forms: A Computational Approach, §7.3, Remark 7.7.
Catalogue: nt-con-multimodular-echelon-form-algorithm-over-a-cyclotomic-field. -/
def Matrix.cyclotomicPivotLists {r c n : ℕ} [NeZero n]
    (ech : (p : ℕ) → Matrix (Fin r) (Fin c) (ZMod p) → Matrix (Fin r) (Fin c) (ZMod p))
    (A : Matrix (Fin r) (Fin c) (AdjoinRoot (cyclotomic n ℤ))) (p : ℕ) : Set (List ℕ) :=
  {l | ∃ (_ : Fact p.Prime) (ζ : primitiveRoots n (ZMod p)), p ≡ 1 [MOD n] ∧
    (A.cyclotomicRREFAtRoot ech p ζ).pivotSequence.map Fin.val = l}

/-- The coefficients of the entries of a matrix over `ℤ[ζ_n]` in the basis `1, ζ, …, ζ^(φ(n)-1)`.
See more: Stein, Modular Forms: A Computational Approach, §7.3, Remark 7.7.
Catalogue: nt-con-multimodular-echelon-form-algorithm-over-a-cyclotomic-field. -/
noncomputable def Matrix.cyclotomicCoeff {r c n : ℕ}
    (A : Matrix (Fin r) (Fin c) (AdjoinRoot (cyclotomic n ℤ))) :
    Matrix (Fin r) (Fin c × Fin n.totient) ℚ :=
  of fun i x => ((AdjoinRoot.modByMonicHom (cyclotomic.monic n ℤ) (A i x.1)).coeff x.2 : ℤ)

open Classical in
/-- The *multimodular echelon form over `ℚ(ζ_n) = ℚ[X]/Φ_n`* of `A` over `ℤ[ζ_n]` from the primes
`ps`, Algorithm 7.6 carried over to `ℤ[ζ_n]`: of the `p ∈ ps` that are prime with `p ≡ 1 (mod n)`
keep those all of whose pivot lists are maximal; write each entry of `cyclotomicRREFModP ech A p`
as `∑_{k < φ(n)} a_k ζ^k`; lift each `a_k` by CRT to `∏ p`; rationally reconstruct it; return the
matrix `E` with the entries `∑ a_k ζ^k` if `H(dE) H(A) c φ(n)² < ∏ p`, else `none` (more primes are
needed). Here `c` is the number of columns, `d` the denominator of `E`, and `H` the height of the
matrix of coefficients. The source does not print the bound for `ℤ[ζ_n]`. The factor `φ(n)²` is for
the size of a product of two elements at the complex places.
See more: Stein, Modular Forms: A Computational Approach, §7.3, Remark 7.7.
Catalogue: nt-con-multimodular-echelon-form-algorithm-over-a-cyclotomic-field. -/
noncomputable def Matrix.cyclotomicMultimodularRREF {r c n : ℕ} [NeZero n]
    (ech : (p : ℕ) → Matrix (Fin r) (Fin c) (ZMod p) → Matrix (Fin r) (Fin c) (ZMod p))
    (A : Matrix (Fin r) (Fin c) (AdjoinRoot (cyclotomic n ℤ))) (ps : List ℕ)
    (hps : ps.Pairwise Nat.Coprime) :
    Option (Matrix (Fin r) (Fin c) (AdjoinRoot (cyclotomic n ℚ))) :=
  let good := ps.filter fun p => (p.Prime ∧ p ≡ 1 [MOD n]) ∧ ∀ l ∈ A.cyclotomicPivotLists ech p,
    ∀ q ∈ ps, ∀ l' ∈ A.cyclotomicPivotLists ech q, ¬ l.PivotLT l'
  let a := fun (p : ℕ) (x : Fin r × Fin c × Fin n.totient) =>
    if h : p.Prime ∧ p ≡ 1 [MOD n] then
      haveI : Fact p.Prime := ⟨h.1⟩
      ((AdjoinRoot.modByMonicHom (cyclotomic.monic n (ZMod p))
        (A.cyclotomicRREFModP ech p h.2 x.1 x.2.1)).coeff x.2.2).val
    else 0
  let lift := fun x => ((Nat.chineseRemainderOfList (a · x) id good (hps.filter _) : ℕ) : ℤ)
  (Rat.reconstructPi lift good.prod).bind fun E =>
    let E : Matrix (Fin r) (Fin c × Fin n.totient) ℚ := of fun i x => E (i, x)
    if ((E.den : ℚ) • E).height * A.cyclotomicCoeff.height * (c * n.totient ^ 2) < good.prod then
      some (of fun i j => AdjoinRoot.mk _ (∑ k : Fin n.totient, monomial k (E i (j, k))))
    else none

/-- Steps (4)–(6) of Dixon's algorithm, given `y₀ ≠ 0` with `A y₀ ≡ 0 (mod p)` and `solve b` with
`A (solve b) ≡ b (mod p)`: the `k`-th value is `(y_k, b_{k+1}, x_k)` with `b₀ = 0`,
`y_k = solve b_k`, `b_{k+1} = (b_k - A y_k)/p` and `x_k = y₀ + y₁ p + ⋯ + y_k p^k`.
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.16.
Catalogue: nt-con-dixon-s-p-adic-lifting-algorithm. -/
def Matrix.dixonLift {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (p : ℕ)
    (solve : (m → ℤ) → n → ℤ) (y₀ : n → ℤ) : ℕ → (n → ℤ) × (m → ℤ) × (n → ℤ)
  | 0 => (y₀, fun i => -(A *ᵥ y₀) i / p, y₀)
  | k + 1 =>
    let b := (A.dixonLift p solve y₀ k).2.1
    let y := solve b
    (y, fun i => (b i - (A *ᵥ y) i) / p, (A.dixonLift p solve y₀ k).2.2 + (p : ℤ) ^ (k + 1) • y)

/-- Dixon's *p-adic nullspace algorithm* (step (7)): rational reconstruction of `x_k` modulo
`p^(k+1)`, a candidate nonzero vector of `ker A` over `ℚ`; `none` asks for larger `k` or new `p`.
See more: Stein, Modular Forms: A Computational Approach, Algorithm 7.16.
Catalogue: nt-con-dixon-s-p-adic-lifting-algorithm. -/
def Matrix.dixonKernelVector {m n : Type*} [Fintype n] (A : Matrix m n ℤ) (p : ℕ)
    (solve : (m → ℤ) → n → ℤ) (y₀ : n → ℤ) (k : ℕ) : Option (n → ℚ) :=
  Rat.reconstructPi (A.dixonLift p solve y₀ k).2.2 ((p : ℤ) ^ (k + 1))

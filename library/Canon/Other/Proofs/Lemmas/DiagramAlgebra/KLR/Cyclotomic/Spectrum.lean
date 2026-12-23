import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Algebra
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.DotSpectrum

/-!
# The dots of cyclotomic quotients

## Main statements

* `Canon.KLR.SizeAlgebra.isNilpotent_dot`: if every `a i` is a power of `X`, all dots are nilpotent.
* `Canon.KLR.SizeAlgebra.exists_aeval_dot_eq_zero`: if no `a i` vanishes at `0`, every dot is killed
  by a monic polynomial that does not vanish at `0`.
* `Canon.KLR.SizeAlgebra.finiteDimensional_cyclotomicAlgebra`: the quotient has finite dimension
  once its dots are integral.
-/

noncomputable section

namespace Canon.KLR

universe u v

open scoped Classical
open Polynomial

namespace SizeAlgebra

variable {I : Type u} [Fintype I] {D : CartanDatum I} {k : Type v} [Field k]
  {P : KLRParameters D k} {n : ℕ} {a : I → k[X]}

variable (P n a) in
/-- A dot in the cyclotomic quotient. -/
abbrev dot (b : ℕ) : CyclotomicAlgebra P n a := cyclotomicMk P n a (X P b)

variable (P n a) in
/-- The idempotent of two colours in the positions `b`, `b + 1`. -/
def colourPair (b : ℕ) (i j : I) : CyclotomicAlgebra P n a :=
  cyclotomicMk P n a (colour P b i * colour P (b + 1) j)

lemma sum_colourPair {b : ℕ} (hb : b + 1 < n) : ∑ i, ∑ j, colourPair P n a b i j = 1 := by
  simp only [colourPair, ← map_sum, ← Finset.mul_sum, sum_colour hb, mul_one,
    sum_colour (show b < n by omega), map_one]

lemma commute_dot_colourPair (c b : ℕ) (i j : I) :
    Commute (dot P n a c) (colourPair P n a b i j) :=
  ((commute_X_colour c b i).mul_right (commute_X_colour c (b + 1) j)).map _

lemma colourPair_mul_self (b : ℕ) (i j : I) :
    colourPair P n a b i j * colourPair P n a b i j = colourPair P n a b i j := by
  rw [colourPair, ← map_mul, (commute_colour (b + 1) b j i).mul_mul_mul_comm, colour_mul_self,
    colour_mul_self]

lemma cyclotomicMk_T_mul_colourPair {b : ℕ} (hb : b + 1 < n) (i j : I) :
    cyclotomicMk P n a (T P b) * colourPair P n a b i j =
      colourPair P n a b j i * cyclotomicMk P n a (T P b) := by
  rw [colourPair, colourPair, ← map_mul, ← map_mul, ← mul_assoc, T_mul_colour hb,
    Equiv.swap_apply_left, mul_assoc (colour P (b + 1) i), T_mul_colour hb,
    Equiv.swap_apply_right, ← mul_assoc, (commute_colour (b + 1) b i j).eq]

/-- The polynomials in two neighbouring dots, modulo those that vanish on two colours. -/
def pairEvalMap (b : ℕ) : MvPolynomial (Fin 2) k →ₐ[k] CyclotomicAlgebra P n a :=
  haveI : IsMulCommutative (Algebra.adjoin k (Set.range (dot P n a))) :=
    Algebra.isMulCommutative_adjoin k (by
      rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
      exact (commute_X c c').map _)
  open scoped IsMulCommutative in
  (Algebra.adjoin k (Set.range (dot P n a))).val.comp
    (MvPolynomial.aeval fun q : Fin 2 => (⟨dot P n a (b + q), Algebra.subset_adjoin ⟨_, rfl⟩⟩ :
      Algebra.adjoin k (Set.range (dot P n a))))

@[simp] lemma pairEvalMap_X (b : ℕ) (q : Fin 2) :
    pairEvalMap (P := P) (n := n) (a := a) b (MvPolynomial.X q) = dot P n a (b + q) := by
  simp [pairEvalMap]

variable (P n a) in
/-- The polynomials in two neighbouring dots that vanish on two colours. -/
def pairKernel (b : ℕ) (i j : I) : Ideal (MvPolynomial (Fin 2) k) where
  carrier := {f | pairEvalMap (P := P) (n := n) (a := a) b f * colourPair P n a b i j = 0}
  add_mem' hf hg := by
    show _ * _ = 0
    rw [map_add, add_mul, hf, hg, add_zero]
  zero_mem' := by simp
  smul_mem' c f hf := by
    show _ * _ = 0
    rw [smul_eq_mul, map_mul, mul_assoc, hf, mul_zero]

lemma aeval_mk_eq_zero_iff (b : ℕ) (i j : I) (q : Fin 2) (ψ : k[X]) :
    aeval (Ideal.Quotient.mk (pairKernel P n a b i j) (MvPolynomial.X q)) ψ = 0 ↔
      aeval (dot P n a (b + q)) ψ * colourPair P n a b i j = 0 := by
  rw [← Ideal.Quotient.mkₐ_eq_mk k, aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem, ← pairEvalMap_X (P := P) (n := n) (a := a) b q,
    aeval_algHom_apply]
  rfl

/-- A property of polynomials that passes from the kills of a dot to those of the next. -/
theorem exists_aeval_dot {S : k[X] → Prop} (h1 : S 1) (hmul : ∀ f g, S f → S g → S (f * g))
    (ha : ∀ i, S (a i))
    (hstep : ∀ ⦃i j : I⦄, i ≠ j → ∀ {R : Type v} [CommRing R] [Algebra k R] (x y : R) (ψ : k[X]),
      S ψ → aeval x ψ = 0 → aeval y ψ * evalPair (P.Q i j) x y = 0 → ∃ φ, S φ ∧ aeval y φ = 0)
    {b : ℕ} (hb : b < n) : ∃ φ, S φ ∧ aeval (dot P n a b) φ = 0 := by
  have hprod : ∀ {ι : Type u} (s : Finset ι) (f : ι → k[X]), (∀ p ∈ s, S (f p)) → S (∏ p ∈ s, f p) :=
    fun s f h => Finset.prod_induction f S hmul h1 h
  induction b with
  | zero =>
    refine ⟨∏ i, a i, hprod _ _ fun i _ => ha i, ?_⟩
    rw [← mul_one (aeval _ _), ← map_one (cyclotomicMk P n a), ← sum_colour hb, map_sum,
      Finset.mul_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), map_mul, mul_assoc, aeval_algHom_apply,
      aeval_algHom_apply, ← map_mul (cyclotomicMk P n a)]
    refine mul_eq_zero_of_right _ (cyclotomicMk_eq_zero.2 ?_)
    have h := bottom_mul_mem_cyclotomicIdeal (P := P) (n := n) (a := a) (Pi.single i 1)
    rwa [show a * Pi.single i 1 = Pi.single i (a i) by
      funext l
      rcases eq_or_ne l i with rfl | hl <;> simp [*], bottom_single] at h
  | succ b ih =>
    obtain ⟨ψ, hS, hψ⟩ := ih (by omega)
    set x := dot P n a b
    set y := dot P n a (b + 1)
    set t := cyclotomicMk P n a (T P b)
    have key (p : I × I) : ∃ φ, S φ ∧ aeval y φ * colourPair P n a b p.1 p.2 = 0 := by
      obtain ⟨i, j⟩ := p
      set e := colourPair P n a b i j
      by_cases hij : i = j
      · subst hij
        refine ⟨ψ ^ 2, by rw [pow_two]; exact hmul _ _ hS hS,
          aeval_sq_mul_eq_zero (x := x) (t := t) ((commute_X b (b + 1)).map _)
            (commute_dot_colourPair b b i i).symm (commute_dot_colourPair (b + 1) b i i).symm
            (cyclotomicMk_T_mul_colourPair hb i i).symm (colourPair_mul_self b i i) ?_ ?_ ?_
            (by rw [hψ, zero_mul])⟩
        · simp only [x, t, colourPair, ← map_mul, ← map_sub, (T_mul_X_sub hb i i).1, if_true]
        · simp only [x, t, colourPair, ← map_mul, ← map_sub, (T_mul_X_sub hb i i).2, if_true]
        · simp [t, colourPair, ← map_mul, T_mul_T hb, P.Q_self, evalPair]
      · let e' := colourPair P n a b j i
        have hyx : t * x * e' = y * t * e' := by
          rw [← sub_eq_zero, ← sub_mul]
          simp only [x, y, t, e', colourPair, ← map_mul, ← map_sub, (T_mul_X_sub hb j i).1,
            if_neg (Ne.symm hij), map_zero]
        have hpow (m : ℕ) : t * x ^ m * e' = y ^ m * t * e' := by
          induction m with
          | zero => simp
          | succ m ih =>
            have hxe : Commute x e' := commute_dot_colourPair b b j i
            calc t * x ^ (m + 1) * e' = t * x ^ m * e' * x := by
                  rw [pow_succ, mul_assoc _ e' x, ← hxe.eq]; simp only [mul_assoc]
              _ = y ^ m * (t * x * e') := by
                  rw [ih, mul_assoc _ e' x, ← hxe.eq]; simp only [mul_assoc]
              _ = y ^ (m + 1) * t * e' := by rw [hyx, pow_succ]; simp only [mul_assoc]
        have hpoly : t * aeval x ψ * e' = aeval y ψ * t * e' := by
          clear hψ hS
          induction ψ using Polynomial.induction_on' with
          | add f g hf hg => simp only [map_add, mul_add, add_mul, hf, hg]
          | monomial m c =>
            simp only [aeval_monomial, ← Algebra.smul_def, mul_smul_comm, smul_mul_assoc, hpow]
        have hQ : aeval y ψ * (evalPair (P.Q i j) x y * e) = 0 := by
          have h2 : t * t * e = evalPair (P.Q i j) x y * e := by
            simp only [t, x, y, e, colourPair]
            rw [← map_mul, ← map_mul, T_mul_T hb, map_mul, map_evalPair]
          rw [← h2, mul_assoc t, cyclotomicMk_T_mul_colourPair hb i j]
          change aeval y ψ * (t * (e' * t)) = 0
          rw [← mul_assoc t, ← mul_assoc, ← mul_assoc (aeval y ψ) t, ← hpoly, hψ, mul_zero,
            zero_mul, zero_mul]
        let J := pairKernel P n a b i j
        obtain ⟨φ, hφS, hφ⟩ := hstep hij (Ideal.Quotient.mk J (MvPolynomial.X 0))
          (Ideal.Quotient.mk J (MvPolynomial.X 1)) ψ hS
          ((aeval_mk_eq_zero_iff b i j 0 ψ).2 (by simpa using by rw [hψ, zero_mul]))
          (by
            rw [← Ideal.Quotient.mkₐ_eq_mk k, ← map_evalPair, aeval_algHom_apply, ← map_mul,
              Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
            show pairEvalMap b (_ * _) * e = 0
            rw [map_mul, map_evalPair, ← aeval_algHom_apply, pairEvalMap_X, pairEvalMap_X,
              mul_assoc]
            simpa using hQ)
        exact ⟨φ, hφS, by simpa using (aeval_mk_eq_zero_iff b i j 1 φ).1 hφ⟩
    choose φ hφS hφ using key
    refine ⟨∏ p, φ p, hprod _ _ fun p _ => hφS p, ?_⟩
    rw [← mul_one (aeval _ _), ← sum_colourPair hb, ← Fintype.sum_prod_type', Finset.mul_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p), map_mul, mul_assoc, hφ, mul_zero]

/-- If every `a i` is a power of `X`, all dots are nilpotent. -/
theorem isNilpotent_dot (ha : ∀ i, ∃ N, a i = Polynomial.X ^ N) (b : ℕ) :
    IsNilpotent (dot P n a b) := by
  rcases le_or_gt n b with h | h
  · rw [dot, X_out h, map_zero]; exact IsNilpotent.zero
  obtain ⟨φ, ⟨M, rfl⟩, hφ⟩ := exists_aeval_dot (P := P) (a := a) (S := fun f => ∃ M, f = Polynomial.X ^ M)
    ⟨0, (pow_zero _).symm⟩ (by rintro _ _ ⟨M, rfl⟩ ⟨M', rfl⟩; exact ⟨M + M', (pow_add _ _ _).symm⟩)
    ha
    (fun i j hij R _ _ x y ψ hS hx hy => by
      obtain ⟨M, rfl⟩ := hS
      rw [map_pow, aeval_X] at hx hy
      obtain ⟨M', hM'⟩ := isNilpotent_of_mul_evalPair_eq_zero P hij ⟨M, hx⟩ hy
      exact ⟨Polynomial.X ^ M', ⟨M', rfl⟩, by rw [map_pow, aeval_X, hM']⟩) h
  exact ⟨M, by rwa [map_pow, aeval_X] at hφ⟩

/-- If no `a i` vanishes at `0`, every dot is killed by a monic polynomial that does not vanish at
`0`. -/
theorem exists_aeval_dot_eq_zero (ha : ∀ i, (a i).Monic ∧ (a i).eval 0 ≠ 0) {b : ℕ} (hb : b < n) :
    ∃ φ : k[X], φ.Monic ∧ φ.eval 0 ≠ 0 ∧ aeval (dot P n a b) φ = 0 := by
  obtain ⟨φ, ⟨h1, h2⟩, hφ⟩ := exists_aeval_dot (P := P) (a := a)
    (S := fun f : k[X] => f.Monic ∧ f.eval 0 ≠ 0)
    ⟨monic_one, by simp⟩
    (fun f g hf hg => ⟨hf.1.mul hg.1, by rw [eval_mul]; exact mul_ne_zero hf.2 hg.2⟩) ha
    (fun i j hij R _ _ x y ψ hS hx hy => by
      obtain ⟨φ, hφ1, hφ2, hφ⟩ :=
        exists_aeval_eq_zero_of_mul_evalPair_eq_zero P hij hS.1 hS.2 hx hy
      exact ⟨φ, ⟨hφ1, hφ2⟩, hφ⟩) hb
  exact ⟨φ, h1, h2, hφ⟩

/-- A cyclotomic quotient with integral dots has finite dimension. -/
theorem finiteDimensional_cyclotomicAlgebra (h : ∀ b < n, IsIntegral k (dot P n a b)) :
    FiniteDimensional k (CyclotomicAlgebra P n a) := by
  have : Fintype (SizeWeight I n) := Fintype.ofFinite _
  let f (ν : SizeWeight I n) : KLRAlgebra P ν.1 →ₗ[k] CyclotomicAlgebra P n a :=
    (cyclotomicMk P n a).toLinearMap ∘ₗ LinearMap.single k (fun μ => KLRAlgebra P μ.1) ν
  have fmul (ν : SizeWeight I n) (r s : KLRAlgebra P ν.1) : f ν (r * s) = f ν r * f ν s := by
    show cyclotomicMk P n a (Pi.single ν (r * s)) = _
    rw [Pi.single_mul, map_mul]
    rfl
  have fmap (ν : SizeWeight I n) (S T : Submodule k (KLRAlgebra P ν.1))
      (hS : (S.map (f ν)).FG) (hT : (T.map (f ν)).FG) : ((S * T).map (f ν)).FG := by
    have hle : (S * T).map (f ν) = S.map (f ν) * T.map (f ν) := by
      refine le_antisymm (Submodule.map_le_iff_le_comap.2 (Submodule.mul_le.2 fun r hr s hs => ?_))
        (Submodule.mul_le.2 ?_)
      · rw [Submodule.mem_comap, fmul]
        exact Submodule.mul_mem_mul ⟨r, hr, rfl⟩ ⟨s, hs, rfl⟩
      · rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
        rw [← fmul]
        exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hr hs)
    rw [hle]
    exact hS.mul hT
  have fdots (ν : SizeWeight I n) :
      ((Subalgebra.toSubmodule (strandAlgebra P ν.1 0)).map (f ν)).FG := by
    have key : ∀ m ≤ n, ((dotSpan P ν.1 m).map (f ν)).FG := by
      intro m hm
      induction m with
      | zero =>
        rw [dotSpan, Submodule.map_span]
        exact Submodule.fg_span (Set.finite_range _ |>.image _)
      | succ m ih =>
        rw [dotSpan]
        refine fmap ν _ _ (ih (by omega)) ?_
        have hA := (h m (by omega)).fg_adjoin_singleton
        have hle : (Submodule.span k (Set.range fun p : ℕ × Seq ν.1 =>
              x P ν.1 m ^ p.1 * e P p.2)).map (f ν) ≤
            Subalgebra.toSubmodule (Algebra.adjoin k {dot P n a m}) *
              Submodule.span k (Set.range fun s => f ν (e P s)) := by
          rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
          rintro _ ⟨⟨p, s⟩, rfl⟩
          refine Submodule.mem_comap.2 ?_
          dsimp only
          have e₁ : f ν (x P ν.1 m ^ p * e P s) = dot P n a m ^ p * f ν (e P s) := by
            show cyclotomicMk P n a (Pi.single ν (x P ν.1 m ^ p * e P s)) = _
            rw [dot, ← map_pow]
            show _ = cyclotomicMk P n a _ * cyclotomicMk P n a (Pi.single ν (e P s))
            rw [← map_mul]
            congr 1
            funext μ
            rcases eq_or_ne μ ν with rfl | hμ
            · rw [Pi.mul_apply, Pi.pow_apply, Pi.single_eq_same, Pi.single_eq_same]
              rfl
            · rw [Pi.mul_apply, Pi.single_eq_of_ne hμ, Pi.single_eq_of_ne hμ, mul_zero]
          rw [e₁]
          exact Submodule.mul_mem_mul (pow_mem (Algebra.self_mem_adjoin_singleton k _) p)
            (Submodule.subset_span ⟨s, rfl⟩)
        exact (hA.mul (Submodule.fg_span (Set.finite_range _))).of_le hle
    refine (key n le_rfl).of_le (Submodule.map_mono ?_)
    have h0 : strandAlgebra P ν.1 0 ≤ dotAlgebra P ν.1 := Algebra.adjoin_mono (by simp)
    exact le_trans h0 (le_of_le_of_eq (dotAlgebra_le_dotSpan P) (by rw [ν.2]))
  have fstrands (ν : SizeWeight I n) :
      ((Subalgebra.toSubmodule (strandAlgebra P ν.1 n)).map (f ν)).FG := by
    have key : ∀ m, ((Subalgebra.toSubmodule (strandAlgebra P ν.1 m)).map (f ν)).FG := by
      intro m
      induction m with
      | zero => exact fdots ν
      | succ m ih =>
        refine (fmap ν _ (Submodule.span k (cycleWord P ν.1 m '' {l | l ≤ m})) ih ?_).of_le
          (Submodule.map_mono (strandAlgebra_succ_le P m))
        rw [Submodule.map_span]
        exact Submodule.fg_span (((Set.finite_le_nat m).image _).image _)
    exact key n
  have htop : (⊤ : Submodule k (CyclotomicAlgebra P n a)) ≤
      ⨆ ν, (Subalgebra.toSubmodule (strandAlgebra P ν.1 n)).map (f ν) := by
    intro z _
    obtain ⟨r, rfl⟩ := cyclotomicMk_surjective z
    rw [← Finset.univ_sum_single r, map_sum]
    refine sum_mem fun ν _ => Submodule.mem_iSup_of_mem ν ⟨r ν, ?_, rfl⟩
    have htop := strandAlgebra_eq_top P (ν := ν.1)
    rw [ν.2] at htop
    rw [htop]
    trivial
  exact ⟨(Submodule.fg_iSup _ fstrands).of_le htop⟩

end SizeAlgebra

end Canon.KLR

end

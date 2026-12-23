/-
Invariant preimages for operators closed under adjoints.
-/
import Canon.Lemmas.AffineGroup.Cohomological.FischerPairing
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.RingTheory.Finiteness.Subalgebra

/-!
# Invariant preimages for operators closed under adjoints

For a set of operators on a space with an inner product that is closed under adjoints, a linear
map that kills the images of the preimages of the multiples of an invariant value has an invariant
preimage of that value: subtract from a preimage its orthogonal projection to the images.  On
polynomials the Fischer pairing makes linear derivations adjoint to their conjugate transposes.

## Main results

* `ShortProofs.QuiverFinite.exists_killed_preimage`: the invariant preimage.
* `ShortProofs.QuiverFinite.fischerCore`: the inner product on tuples of polynomials.
* `ShortProofs.QuiverFinite.fischerInner_derivation`: adjoints of linear derivations.
* `ShortProofs.QuiverFinite.exists_finite_stable`: tuples lie in finite stable subspaces.
-/

noncomputable section

open MvPolynomial
open scoped ComplexConjugate

namespace ShortProofs.QuiverFinite

/-- **An invariant preimage.**  If the operators are closed under adjoints, preserve a finite
subspace containing `b` and `L` kills their values at the preimages of the multiples of `L b`,
then some preimage of `L b` is killed by all of them. -/
theorem exists_killed_preimage {W M : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup M]
    [Module ℂ M] (core : InnerProductSpace.Core ℂ W) (S : Set (Module.End ℂ W))
    (hS : ∀ D ∈ S, ∃ D' ∈ S, ∀ x y, core.inner (D x) y = core.inner x (D' y))
    (L : W →ₗ[ℂ] M) (b : W)
    (hfin : ∃ V : Submodule ℂ W, FiniteDimensional ℂ V ∧ b ∈ V ∧ ∀ D ∈ S, ∀ x ∈ V, D x ∈ V)
    (hL : ∀ D ∈ S, ∀ (x : W) (t : ℂ), L x = t • L b → L (D x) = 0) :
    ∃ x, L x = L b ∧ ∀ D ∈ S, D x = 0 := by
  let : NormedAddCommGroup W := core.toNormedAddCommGroup
  let : InnerProductSpace ℂ W := InnerProductSpace.ofCore core.toCore
  obtain ⟨V, hV, hbV, hstab⟩ := hfin
  -- the stable span of `b`, on which `L` takes multiples of `L b`
  let U : Submodule ℂ W :=
    sInf {U : Submodule ℂ W | b ∈ U ∧ ∀ D ∈ S, ∀ x ∈ U, D x ∈ U}
  have hbU : b ∈ U := Submodule.mem_sInf.2 fun U' h => h.1
  have hU : ∀ D ∈ S, ∀ x ∈ U, D x ∈ U := fun D hD x hx =>
    Submodule.mem_sInf.2 fun U' h => h.2 D hD x (Submodule.mem_sInf.1 hx U' h)
  let T : Submodule ℂ W := (Submodule.span ℂ {L b}).comap L
  have hT : ∀ x ∈ U, x ∈ T := fun x hx =>
    Submodule.mem_sInf.1 hx T ⟨Submodule.mem_span_singleton_self _, fun D hD y hy => by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hy
      exact Submodule.mem_span_singleton.2 ⟨0, by rw [hL D hD y t ht.symm, zero_smul]⟩⟩
  have hUV : U ≤ V := sInf_le ⟨hbV, hstab⟩
  let G : Submodule ℂ W := ⨆ D : S, U.map (D : Module.End ℂ W)
  have hGU : G ≤ U := iSup_le fun D => Submodule.map_le_iff_le_comap.2 fun x hx => hU D D.2 x hx
  have hG : FiniteDimensional ℂ G :=
    Submodule.finiteDimensional_of_le (hGU.trans hUV)
  have hLG : G ≤ LinearMap.ker L := iSup_le fun D => Submodule.map_le_iff_le_comap.2 fun x hx => by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hT x hx)
    exact hL D D.2 x t ht.symm
  obtain ⟨g, hg, x, hx, hb⟩ := G.exists_add_mem_mem_orthogonal b
  have hxU : x ∈ U := by
    have : x = b - g := by rw [hb]; abel
    rw [this]
    exact sub_mem hbU (hGU hg)
  refine ⟨x, ?_, fun D hD => ?_⟩
  · rw [hb, map_add, LinearMap.mem_ker.1 (hLG hg), zero_add]
  · obtain ⟨D', hD', hadj⟩ := hS D hD
    refine (inner_self_eq_zero (𝕜 := ℂ)).1 ?_
    change core.inner (D x) (D x) = 0
    rw [hadj]
    refine (Submodule.mem_orthogonal' G x).1 hx _ ?_
    exact le_iSup (fun D : S => U.map (D : Module.End ℂ W)) ⟨D', hD'⟩
      ⟨D x, hU D hD x hxU, rfl⟩

variable {σ : Type*} [Fintype σ]

/-- The Fischer pairing is symmetric. -/
theorem fischerPairing_comm {R : Type*} [CommRing R] (p q : MvPolynomial σ R) :
    fischerPairing p q = fischerPairing q p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | monomial n b =>
      rw [fischerPairing_monomial, fischerPairing_monomial, coeff_monomial, coeff_monomial]
      by_cases h : n = m
      · subst h; simp only [if_true]; ring
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    | add q q' hq hq' => rw [map_add, hq, hq', map_add, LinearMap.add_apply]
  | add p p' hp hp' => rw [map_add, LinearMap.add_apply, hp, hp', map_add]

/-- Conjugation of the coefficients, the pairing in the first place. -/
def fischerInner (p q : MvPolynomial σ ℂ) : ℂ :=
  fischerPairing (MvPolynomial.map (starRingEnd ℂ) p) q

omit [Fintype σ] in
/-- Conjugation of the coefficients is conjugate linear. -/
theorem map_conj_smul (c : ℂ) (p : MvPolynomial σ ℂ) :
    MvPolynomial.map (starRingEnd ℂ) (c • p) = conj c • MvPolynomial.map (starRingEnd ℂ) p := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

/-- The pairing of a polynomial with itself. -/
theorem fischerInner_self (p : MvPolynomial σ ℂ) :
    fischerInner p p =
      ((∑ m ∈ p.support, (multiFactorial m : ℝ) * Complex.normSq (coeff m p) : ℝ) : ℂ) := by
  rw [fischerInner, fischerPairing_eq_sum,
    support_map_of_injective p (RingHom.injective (starRingEnd ℂ)), Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_map, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.ofReal_natCast]
  ring

/-- Only zero pairs to zero with itself. -/
theorem fischerInner_self_nonneg_and_definite (p : MvPolynomial σ ℂ) :
    0 ≤ (fischerInner p p).re ∧ ((fischerInner p p).re = 0 → p = 0) := by
  rw [fischerInner_self, Complex.ofReal_re]
  have hpos : ∀ m ∈ p.support, 0 < (multiFactorial m : ℝ) * Complex.normSq (coeff m p) :=
    fun m hm => mul_pos (Nat.cast_pos.2 (Finset.prod_pos fun i _ => Nat.factorial_pos _))
      (Complex.normSq_pos.2 (mem_support_iff.1 hm))
  refine ⟨Finset.sum_nonneg fun m hm => (hpos m hm).le, fun h => ?_⟩
  by_contra hp
  exact (Finset.sum_pos hpos (support_nonempty.2 hp)).ne' h

/-- Exchanging the arguments conjugates the pairing. -/
theorem fischerInner_conj (p q : MvPolynomial σ ℂ) :
    conj (fischerInner q p) = fischerInner p q := by
  rw [fischerInner, fischerInner, ← fischerPairing_map, MvPolynomial.map_map]
  simp only [MvPolynomial.map_id,
    show (starRingEnd ℂ).comp (starRingEnd ℂ) = RingHom.id ℂ from
      RingHom.ext Complex.conj_conj]
  exact fischerPairing_comm _ _

variable (ι : Type*) [Fintype ι] (σ) in
/-- The inner product on tuples of polynomials. -/
@[implicit_reducible]
def fischerCore : InnerProductSpace.Core ℂ (ι → MvPolynomial σ ℂ) where
  inner x y := ∑ i, fischerInner (x i) (y i)
  conj_inner_symm x y := by simp only [map_sum, fischerInner_conj]
  re_inner_nonneg x := by
    rw [map_sum]
    exact Finset.sum_nonneg fun i _ => (fischerInner_self_nonneg_and_definite _).1
  add_left x y z := by
    simp [fischerInner, Finset.sum_add_distrib]
  smul_left x y r := by
    simp [fischerInner, Finset.mul_sum, map_conj_smul]
  definite x h := funext fun i => (fischerInner_self_nonneg_and_definite _).2 <| by
    have h' := congrArg Complex.re h
    rw [Complex.re_sum, Complex.zero_re] at h'
    exact (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => (fischerInner_self_nonneg_and_definite (x i)).1).1 h' i (Finset.mem_univ i)

/-- A derivation is the sum of its values on the variables times the partial derivatives. -/
theorem derivation_eq_sum {R : Type*} [CommRing R]
    (D : Derivation R (MvPolynomial σ R) (MvPolynomial σ R)) (p : MvPolynomial σ R) :
    D p = ∑ b, D (X b) * pderiv b p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [Derivation.leibniz, smul_eq_mul, hp, pderiv_X, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun b _ => by ring)
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb])
      (fun h => absurd (Finset.mem_univ j) h), Pi.single_eq_same]
    ring

/-- A combination of the variables is that of its coefficients. -/
theorem eq_sum_coeff_of_mem_span {p : MvPolynomial σ ℂ}
    (hp : p ∈ Submodule.span ℂ (Set.range (X : σ → MvPolynomial σ ℂ))) :
    p = ∑ a, coeff (Finsupp.single a 1) p • X a := by
  classical
  obtain ⟨c, rfl⟩ := Submodule.mem_span_range_iff_exists_fun ℂ |>.1 hp
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  simp only [coeff_sum, coeff_smul, coeff_X, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by
    simp [Finsupp.single_left_inj, hb]) (fun h => absurd (Finset.mem_univ a) h)]
  simp

/-- **Linear derivations with conjugate transposed values on the variables are adjoint.** -/
theorem fischerInner_derivation
    (D D' : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ b, D (X b) ∈ Submodule.span ℂ (Set.range (X : σ → MvPolynomial σ ℂ)))
    (hD' : ∀ b, D' (X b) ∈ Submodule.span ℂ (Set.range (X : σ → MvPolynomial σ ℂ)))
    (h : ∀ a b, coeff (Finsupp.single b 1) (D' (X a)) =
      conj (coeff (Finsupp.single a 1) (D (X b))))
    (p q : MvPolynomial σ ℂ) : fischerInner (D p) q = fischerInner p (D' q) := by
  have hp : ∀ (b : σ) (p : MvPolynomial σ ℂ), MvPolynomial.map (starRingEnd ℂ) (pderiv b p) =
      pderiv b (MvPolynomial.map (starRingEnd ℂ) p) := fun b p => (pderiv_map).symm
  rw [derivation_eq_sum D p, derivation_eq_sum D' q]
  simp only [fischerInner, Finset.sum_congr rfl fun b _ =>
    congrArg (· * pderiv b p) (eq_sum_coeff_of_mem_span (hD b)),
    Finset.sum_congr rfl fun a _ =>
    congrArg (· * pderiv a q) (eq_sum_coeff_of_mem_span (hD' a)),
    Finset.sum_mul, smul_mul_assoc, map_sum, LinearMap.sum_apply, map_conj_smul,
    map_mul, MvPolynomial.map_X, map_smul, LinearMap.smul_apply, hp, smul_eq_mul, h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [fischerPairing_X_mul, fischerPairing_comm, ← fischerPairing_X_mul, fischerPairing_comm]

omit [Fintype σ] in
/-- A derivation with linear values on the variables preserves the powers of the span of one and
the variables. -/
theorem derivation_mem_pow (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (hD : ∀ b, D (X b) ∈ Submodule.span ℂ (Set.range (X : σ → MvPolynomial σ ℂ))) (N : ℕ)
    {p : MvPolynomial σ ℂ}
    (hp : p ∈ (Submodule.span ℂ (insert 1 (Set.range (X : σ → MvPolynomial σ ℂ)))) ^ N) :
    D p ∈ (Submodule.span ℂ (insert 1 (Set.range (X : σ → MvPolynomial σ ℂ)))) ^ N := by
  set V := Submodule.span ℂ (insert 1 (Set.range (X : σ → MvPolynomial σ ℂ)))
  have h1 : ∀ v ∈ V, D v ∈ V := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨b, rfl⟩
      · simp
      · exact Submodule.span_mono (Set.subset_insert _ _) (hD b)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x _ hx => rw [Derivation.map_smul]; exact Submodule.smul_mem _ c hx
  induction N generalizing p with
  | zero =>
    rw [pow_zero, Submodule.mem_one] at hp
    obtain ⟨c, rfl⟩ := hp
    simp
  | succ n ih =>
    rw [pow_succ] at hp ⊢
    induction hp using Submodule.mul_induction_on' with
    | mem_mul_mem a ha b hb =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Submodule.mul_mem_mul ha (h1 b hb)) ?_
      rw [mul_comm b]
      exact Submodule.mul_mem_mul (ih ha) hb
    | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

/-- A tuple of polynomials lies in a finite space that is stable under all derivations with
linear values on the variables acting on each coordinate, and under scalars there. -/
theorem exists_finite_stable {ι : Type*} [Fintype ι] (x : ι → MvPolynomial σ ℂ) :
    ∃ V : Submodule ℂ (ι → MvPolynomial σ ℂ), FiniteDimensional ℂ V ∧ x ∈ V ∧
      ∀ (D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ)),
        (∀ b, D (X b) ∈ Submodule.span ℂ (Set.range (X : σ → MvPolynomial σ ℂ))) →
        ∀ (c : ι → ℂ), ∀ y ∈ V, (fun i => D (y i) - c i • y i) ∈ V := by
  classical
  set V₁ := Submodule.span ℂ (insert 1 (Set.range (X : σ → MvPolynomial σ ℂ)))
  have h1 : (1 : MvPolynomial σ ℂ) ∈ V₁ := Submodule.subset_span (Set.mem_insert _ _)
  have hmono : ∀ {i j : ℕ}, i ≤ j → V₁ ^ i ≤ V₁ ^ j := fun {i j} hij =>
    pow_le_pow_right' (Submodule.one_le.2 h1) hij
  have hmem : ∀ p, ∃ N, p ∈ V₁ ^ N := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      exact ⟨0, by rw [pow_zero, Submodule.mem_one]; exact ⟨a, rfl⟩⟩
    | add p q hp hq =>
      obtain ⟨i, hi⟩ := hp
      obtain ⟨j, hj⟩ := hq
      exact ⟨i + j, add_mem (hmono (by omega) hi) (hmono (by omega) hj)⟩
    | mul_X p b hp =>
      obtain ⟨i, hi⟩ := hp
      exact ⟨i + 1, by
        rw [pow_succ]
        exact Submodule.mul_mem_mul hi
          (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨b, rfl⟩))⟩
  choose N hN using fun i => hmem (x i)
  have hfg : (V₁ ^ (∑ i, N i)).FG :=
    Submodule.FG.pow (Submodule.fg_span ((Set.finite_range _).insert _)) _
  refine ⟨Submodule.pi Set.univ fun _ => V₁ ^ (∑ i, N i), ?_, ?_, fun D hD c y hy => ?_⟩
  · exact Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => hfg)
  · exact fun i _ => hmono (Finset.single_le_sum (fun j _ => Nat.zero_le (N j))
      (Finset.mem_univ i)) (hN i)
  · exact fun i _ => sub_mem (derivation_mem_pow D hD _ (hy i trivial))
      (Submodule.smul_mem _ _ (hy i trivial))

end ShortProofs.QuiverFinite

end

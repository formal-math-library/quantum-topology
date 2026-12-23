import Canon.LinearAlgebra.CliffordAlgebra.SignedSuperalgebra
import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay
import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Tests for the real Clifford superalgebras `Cliff_{±n}`

The generators `e_a` of `signedSuperalgebra s` satisfy the relations
`e_a e_b + e_b e_a = 2ε δ_{ab}`, and the algebra is presented by them: a family of elements of a
real algebra with these relations is the image of the generators under exactly one homomorphism.
The grading makes the unit even and the generators odd, is multiplicative, splits the algebra,
and its two parts are spanned by the products of an even, respectively odd, number of generators.
`Cliff_0` is `ℝ` in even degree, `Cliff_{-1}` is `ℂ` with the real numbers for even part, and
`Cliff_{+1}` has zero divisors.  The underlying algebra is the Clifford algebra
`CliffordAlgebra (signedForm s)` of the form of the ten-fold way.

The first section proves the relations in Mathlib's Clifford algebra of the form
`signedSumSquares s`, which is the carrier of `signedSuperalgebra s`; the tests that follow state
them for the superalgebra.
-/

noncomputable section

namespace CliffordAlgebra.SignedSuperalgebraSanity

open CliffordAlgebra

/-! ### The Clifford algebra of the form `ε (x₁² + ⋯ + xₙ²)` -/

theorem signedSumSquares_single (s : ℤ) (a : Fin s.natAbs) :
    signedSumSquares s (Pi.single a 1) = if 0 ≤ s then 1 else -1 := by
  rw [signedSumSquares, QuadraticMap.weightedSumSquares_apply,
    Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

theorem polar_signedSumSquares_single (s : ℤ) (a b : Fin s.natAbs) :
    QuadraticMap.polar (signedSumSquares s) (Pi.single a 1) (Pi.single b 1) =
      if a = b then 2 * (if 0 ≤ s then 1 else -1 : ℝ) else 0 := by
  have key : ∀ x y : Fin s.natAbs → ℝ, QuadraticMap.polar (signedSumSquares s) x y =
      ∑ i, (if 0 ≤ s then 1 else -1 : ℝ) * (2 * x i * y i) := by
    intro x y
    simp only [QuadraticMap.polar, signedSumSquares, QuadraticMap.weightedSumSquares_apply,
      Pi.add_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key, Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
    Pi.single_eq_same, Pi.single_apply]
  split_ifs <;> ring

theorem ι_single_mul_add_swap (s : ℤ) (a b : Fin s.natAbs) :
    ι (signedSumSquares s) (Pi.single a 1) * ι (signedSumSquares s) (Pi.single b 1) +
        ι (signedSumSquares s) (Pi.single b 1) * ι (signedSumSquares s) (Pi.single a 1) =
      algebraMap ℝ _ (if a = b then 2 * (if 0 ≤ s then 1 else -1 : ℝ) else 0) := by
  rw [ι_mul_ι_add_swap, polar_signedSumSquares_single]

theorem ι_eq_sum_single (s : ℤ) (v : Fin s.natAbs → ℝ) :
    ι (signedSumSquares s) v = ∑ a, v a • ι (signedSumSquares s) (Pi.single a 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← map_smul]
  congr 1
  ext b
  simp [Pi.single_apply]

theorem adjoin_range_ι_single (s : ℤ) : Algebra.adjoin ℝ
    (Set.range fun a : Fin s.natAbs => ι (signedSumSquares s) (Pi.single a 1)) = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_ι]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨v, rfl⟩
  rw [ι_eq_sum_single]
  exact Subalgebra.sum_mem _ fun a _ =>
    Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self a)) _

theorem existsUnique_algHom_ι_single (s : ℤ) {B : Type*} [Ring B] [Algebra ℝ B]
    (f : Fin s.natAbs → B) (hf : ∀ a b, f a * f b + f b * f a =
      algebraMap ℝ B (if a = b then 2 * (if 0 ≤ s then 1 else -1 : ℝ) else 0)) :
    ∃! φ : CliffordAlgebra (signedSumSquares s) →ₐ[ℝ] B,
      ∀ a, φ (ι (signedSumSquares s) (Pi.single a 1)) = f a := by
  let F : (Fin s.natAbs → ℝ) →ₗ[ℝ] B :=
    ∑ a, (LinearMap.proj a : (Fin s.natAbs → ℝ) →ₗ[ℝ] ℝ).smulRight (f a)
  have hF : ∀ v, F v = ∑ a, v a • f a := fun v => by
    simp only [F, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  have hsq : ∀ v, F v * F v = algebraMap ℝ B (signedSumSquares s v) := by
    intro v
    have h2 : (2 : ℝ) • (F v * F v) = (2 : ℝ) • algebraMap ℝ B (signedSumSquares s v) := by
      have e1 : F v * F v = ∑ a, ∑ b, (v a * v b) • (f a * f b) := by
        rw [hF, Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [smul_mul_smul_comm]
      have e2 : F v * F v = ∑ a, ∑ b, (v a * v b) • (f b * f a) := by
        rw [e1, Finset.sum_comm]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
          rw [mul_comm (v b)]
      rw [two_smul]
      nth_rw 1 [e1]
      rw [e2, ← Finset.sum_add_distrib]
      simp only [← Finset.sum_add_distrib, ← smul_add, hf]
      simp only [signedSumSquares, QuadraticMap.weightedSumSquares_apply, Algebra.smul_def,
        ← map_mul, ← map_sum]
      congr 1
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Algebra.algebraMap_self, RingHom.id_apply]; split_ifs <;> ring
    have := congrArg (fun x => (2 : ℝ)⁻¹ • x) h2
    simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero' ℝ), one_smul] using this
  refine ⟨lift (signedSumSquares s) ⟨F, hsq⟩, fun a => ?_, fun ψ hψ => ?_⟩
  · rw [lift_ι_apply, hF, Finset.sum_eq_single a
      (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (by simp), Pi.single_eq_same,
      one_smul]
  · refine hom_ext (LinearMap.pi_ext' fun a => LinearMap.ext_ring ?_)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.coe_single]
    rw [lift_ι_apply, hF, Finset.sum_eq_single a
      (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul]) (by simp), Pi.single_eq_same,
      one_smul]
    exact hψ a

theorem evenOdd_eq_span_prod (s : ℤ) (i : ZMod 2) :
    evenOdd (signedSumSquares s) i = Submodule.span ℝ
      {x | ∃ l : List (Fin s.natAbs), (l.length : ZMod 2) = i ∧
        (l.map fun a => ι (signedSumSquares s) (Pi.single a 1)).prod = x} := by
  have hrange : LinearMap.range (ι (signedSumSquares s)) = Submodule.span ℝ
      (Set.range fun a : Fin s.natAbs => ι (signedSumSquares s) (Pi.single a 1)) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      rw [ι_eq_sum_single]
      exact Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self a))
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, rfl⟩
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rw [evenOdd]
    refine iSup_le fun j => ?_
    rw [hrange, Submodule.span_pow]
    refine Submodule.span_mono fun x hx => ?_
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 hx
    choose a ha using fun k => (f k).2
    refine ⟨List.ofFn a, by rw [List.length_ofFn]; exact j.2, ?_⟩
    rw [List.map_ofFn]
    congr 1
    exact congrArg List.ofFn (funext fun k => ha k)
  · rintro _ ⟨l, rfl, rfl⟩
    induction l with
    | nil => simpa using Submodule.one_le.1 (one_le_evenOdd_zero _)
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm]
      exact evenOdd_mul_le _ 1 _ (Submodule.mul_mem_mul (ι_mem_evenOdd_one _ _) ih)

/-! ### The generators and the presentation of the superalgebra -/

/-- The generator `e_a` of `Cliff_{±|s|}`: the image of the `a`-th basis vector of `ℝⁿ`. -/
def gen (s : ℤ) (a : Fin s.natAbs) : (signedSuperalgebra s).carrier :=
  ι (signedSumSquares s) (Pi.single a 1)

/-- The defining relations of the page: `e_a e_b + e_b e_a = 2ε δ_{ab}`. -/
theorem gen_mul_gen_add_swap (s : ℤ) (a b : Fin s.natAbs) :
    gen s a * gen s b + gen s b * gen s a =
      algebraMap ℝ _ (if a = b then 2 * (if 0 ≤ s then 1 else -1 : ℝ) else 0) :=
  ι_single_mul_add_swap s a b

theorem gen_mul_self_of_nonneg {s : ℤ} (hs : 0 ≤ s) (a : Fin s.natAbs) :
    gen s a * gen s a = 1 := by
  change ι (signedSumSquares s) (Pi.single a 1) * ι (signedSumSquares s) (Pi.single a 1) = 1
  rw [ι_sq_scalar, signedSumSquares_single, if_pos hs, map_one]

theorem gen_mul_self_of_neg {s : ℤ} (hs : s < 0) (a : Fin s.natAbs) :
    gen s a * gen s a = -1 := by
  change ι (signedSumSquares s) (Pi.single a 1) * ι (signedSumSquares s) (Pi.single a 1) = -1
  rw [ι_sq_scalar, signedSumSquares_single, if_neg (not_le.2 hs), map_neg, map_one]

theorem gen_mul_gen_of_ne (s : ℤ) {a b : Fin s.natAbs} (h : a ≠ b) :
    gen s a * gen s b = -(gen s b * gen s a) := by
  rw [eq_neg_iff_add_eq_zero, gen_mul_gen_add_swap, if_neg h, map_zero]

/-- The generators generate the algebra. -/
theorem adjoin_range_gen (s : ℤ) : Algebra.adjoin ℝ (Set.range (gen s)) = ⊤ :=
  adjoin_range_ι_single s

/-- The presentation of the page: elements `f₁, …, fₙ` of a real algebra `B` with
`f_a f_b + f_b f_a = 2ε δ_{ab}` are the images of the generators under exactly one homomorphism
of algebras `Cliff_{±|s|} → B`. -/
theorem existsUnique_algHom_gen (s : ℤ) {B : Type*} [Ring B] [Algebra ℝ B]
    (f : Fin s.natAbs → B) (hf : ∀ a b, f a * f b + f b * f a =
      algebraMap ℝ B (if a = b then 2 * (if 0 ≤ s then 1 else -1 : ℝ) else 0)) :
    ∃! φ : (signedSuperalgebra s).carrier →ₐ[ℝ] B, ∀ a, φ (gen s a) = f a :=
  existsUnique_algHom_ι_single s f hf

/-! ### The grading -/

theorem gen_mem_odd (s : ℤ) (a : Fin s.natAbs) : gen s a ∈ (signedSuperalgebra s).grading 1 :=
  ι_mem_evenOdd_one _ _

theorem one_mem_even (s : ℤ) :
    (1 : (signedSuperalgebra s).carrier) ∈ (signedSuperalgebra s).grading 0 :=
  Submodule.one_le.1 (one_le_evenOdd_zero (signedSumSquares s))

theorem mul_mem {s : ℤ} {i j : ZMod 2} {x y : (signedSuperalgebra s).carrier}
    (hx : x ∈ (signedSuperalgebra s).grading i) (hy : y ∈ (signedSuperalgebra s).grading j) :
    x * y ∈ (signedSuperalgebra s).grading (i + j) :=
  evenOdd_mul_le (signedSumSquares s) i j (Submodule.mul_mem_mul hx hy)

theorem isCompl (s : ℤ) :
    IsCompl ((signedSuperalgebra s).grading 0) ((signedSuperalgebra s).grading 1) :=
  evenOdd_isCompl (signedSumSquares s)

theorem prod_map_gen_mem (s : ℤ) (l : List (Fin s.natAbs)) :
    (l.map (gen s)).prod ∈ (signedSuperalgebra s).grading (l.length : ZMod 2) := by
  induction l with
  | nil => simpa using one_mem_even s
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ, add_comm]
    exact mul_mem (gen_mem_odd s a) ih

/-- The description of the page: the even part is spanned by the products of an even number of
generators and the odd part by the products of an odd number. -/
theorem grading_eq_span (s : ℤ) (i : ZMod 2) :
    (signedSuperalgebra s).grading i = Submodule.span ℝ
      {x | ∃ l : List (Fin s.natAbs), (l.length : ZMod 2) = i ∧ (l.map (gen s)).prod = x} :=
  evenOdd_eq_span_prod s i

theorem one_ne_zero (s : ℤ) : (1 : (signedSuperalgebra s).carrier) ≠ 0 :=
  _root_.one_ne_zero (α := CliffordAlgebra (signedSumSquares s))

/-- A generator is not even. -/
theorem gen_not_mem_even (s : ℤ) (a : Fin s.natAbs) :
    gen s a ∉ (signedSuperalgebra s).grading 0 := by
  intro h
  have h0 : gen s a = 0 := (Submodule.disjoint_def.1 (isCompl s).disjoint) _ h (gen_mem_odd s a)
  have h1 := gen_mul_gen_add_swap s a a
  rw [h0, mul_zero, add_zero, if_pos rfl] at h1
  have h2 : (2 * (if 0 ≤ s then 1 else -1 : ℝ)) ≠ 0 := by split_ifs <;> norm_num
  exact h2 ((map_eq_zero_iff _ (algebraMap ℝ (CliffordAlgebra (signedSumSquares s))).injective).1
    h1.symm)

/-- The unit is not odd. -/
theorem one_not_mem_odd (s : ℤ) :
    (1 : (signedSuperalgebra s).carrier) ∉ (signedSuperalgebra s).grading 1 := fun h =>
  one_ne_zero s ((Submodule.disjoint_def.1 (isCompl s).disjoint) _ (one_mem_even s) h)

/-- Two different generators anticommute; their product is even and, whatever the sign, has
square `-1`: `(e_a e_b)² = -e_a² e_b² = -ε² = -1`. -/
theorem gen_mul_gen_mem_even_of_ne (s : ℤ) (a b : Fin s.natAbs) (h : a ≠ b) :
    gen s a * gen s b ∈ (signedSuperalgebra s).grading 0 ∧
      gen s a * gen s b = -(gen s b * gen s a) ∧
        gen s a * gen s b * (gen s a * gen s b) = -1 := by
  refine ⟨?_, gen_mul_gen_of_ne s h, ?_⟩
  · have := mul_mem (gen_mem_odd s a) (gen_mem_odd s b)
    rwa [show (1 + 1 : ZMod 2) = 0 from by decide] at this
  · have hsq : gen s a * gen s a * (gen s b * gen s b) = 1 := by
      rcases le_or_gt 0 s with hs | hs
      · rw [gen_mul_self_of_nonneg hs, gen_mul_self_of_nonneg hs, mul_one]
      · rw [gen_mul_self_of_neg hs, gen_mul_self_of_neg hs, neg_mul_neg, mul_one]
    calc gen s a * gen s b * (gen s a * gen s b)
        = gen s a * (gen s b * gen s a) * gen s b := by simp only [mul_assoc]
      _ = -(gen s a * gen s a * (gen s b * gen s b)) := by
        rw [gen_mul_gen_of_ne s h.symm]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = -1 := by rw [hsq]

/-! ### Small values of `s` -/

/-- `Cliff_0` is `ℝ`. -/
theorem algebraMap_bijective_zero :
    Function.Bijective (algebraMap ℝ (signedSuperalgebra 0).carrier) := by
  refine ⟨(algebraMap ℝ (CliffordAlgebra (signedSumSquares 0))).injective, fun x => ?_⟩
  have hx : x ∈ Algebra.adjoin ℝ (Set.range (gen 0)) := by rw [adjoin_range_gen]; trivial
  have he : Set.range (gen 0) = ∅ := Set.range_eq_empty_iff.2 ⟨fun a => a.elim0⟩
  rw [he, Algebra.adjoin_empty] at hx
  exact Algebra.mem_bot.1 hx

/-- `Cliff_0` is purely even. -/
theorem grading_zero_one : (signedSuperalgebra 0).grading 1 = ⊥ := by
  rw [grading_eq_span, Submodule.span_eq_bot]
  rintro _ ⟨l, hl, rfl⟩
  cases l with
  | nil => exact absurd hl (by decide)
  | cons a l => exact a.elim0

/-- `Cliff_{-1}` is `ℂ`, its generator the imaginary unit and its even part the real numbers. -/
theorem exists_algEquiv_complex :
    ∃ φ : (signedSuperalgebra (-1)).carrier ≃ₐ[ℝ] ℂ,
      (∀ a, φ (gen (-1) a) = Complex.I) ∧
        ∀ x, x ∈ (signedSuperalgebra (-1)).grading 0 ↔ (φ x).im = 0 := by
  have hsub : ∀ a b : Fin (-1 : ℤ).natAbs, a = b := fun a b => Fin.ext (by
    have ha := a.2
    have hb := b.2
    simp only [Int.natAbs_neg, Int.natAbs_one, Nat.lt_one_iff] at ha hb
    rw [ha, hb])
  let a₀ : Fin (-1 : ℤ).natAbs := ⟨0, by decide⟩
  have hgg : gen (-1) a₀ * gen (-1) a₀ = -1 := gen_mul_self_of_neg (by decide) a₀
  obtain ⟨φ, hφ, -⟩ := existsUnique_algHom_gen (-1) (B := ℂ) (fun _ => Complex.I) (fun a b => by
    rw [hsub a b, if_pos rfl, if_neg (by decide), Complex.I_mul_I]
    norm_num)
  have hdec : ∀ x : (signedSuperalgebra (-1)).carrier,
      ∃ r t : ℝ, x = algebraMap ℝ _ r + t • gen (-1) a₀ := by
    intro x
    have hx : x ∈ Algebra.adjoin ℝ (Set.range (gen (-1))) := by rw [adjoin_range_gen]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      exact ⟨0, 1, by rw [hsub a a₀, map_zero, zero_add, one_smul]⟩
    | algebraMap r => exact ⟨r, 0, by rw [zero_smul, add_zero]⟩
    | add y z _ _ hy hz =>
      obtain ⟨r, t, rfl⟩ := hy
      obtain ⟨r', t', rfl⟩ := hz
      exact ⟨r + r', t + t', by rw [map_add, add_smul]; abel⟩
    | mul y z _ _ hy hz =>
      obtain ⟨r, t, rfl⟩ := hy
      obtain ⟨r', t', rfl⟩ := hz
      refine ⟨r * r' - t * t', r * t' + t * r', ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      simp only [add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, hgg]
      module
  have hφx : ∀ r t : ℝ, φ (algebraMap ℝ _ r + t • gen (-1) a₀) = ⟨r, t⟩ := fun r t => by
    rw [map_add, map_smul, hφ, AlgHom.commutes]
    apply Complex.ext <;> simp
  have hinj : Function.Injective φ := fun x y hxy => by
    obtain ⟨r, t, rfl⟩ := hdec x
    obtain ⟨r', t', rfl⟩ := hdec y
    rw [hφx, hφx] at hxy
    have h1 : r = r' := congrArg Complex.re hxy
    have h2 : t = t' := congrArg Complex.im hxy
    rw [h1, h2]
  have hsurj : Function.Surjective φ := fun z =>
    ⟨algebraMap ℝ _ z.re + z.im • gen (-1) a₀, hφx _ _⟩
  have hbij : Function.Bijective φ := ⟨hinj, hsurj⟩
  refine ⟨AlgEquiv.ofBijective φ hbij, fun a => hφ a, fun x => ?_⟩
  obtain ⟨r, t, rfl⟩ := hdec x
  change _ ↔ (φ _).im = 0
  rw [hφx]
  have hr : algebraMap ℝ (signedSuperalgebra (-1)).carrier r ∈
      (signedSuperalgebra (-1)).grading 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_even _)
  constructor
  · intro h
    have h1 : t • gen (-1) a₀ ∈ (signedSuperalgebra (-1)).grading 0 := by
      have := Submodule.sub_mem _ h hr
      rwa [add_sub_cancel_left] at this
    have h0 : t • gen (-1) a₀ = 0 := (Submodule.disjoint_def.1 (isCompl (-1)).disjoint) _ h1
      (Submodule.smul_mem _ _ (gen_mem_odd _ _))
    have h2 := congrArg φ h0
    rw [map_smul, hφ, map_zero] at h2
    simpa using congrArg Complex.im h2
  · intro h
    rw [show t = 0 from h, zero_smul, add_zero]
    exact hr

/-- In `Cliff_{+1}` the generator has square `1`, in `Cliff_{-1}` square `-1`, and the two
differ. -/
theorem gen_mul_self_one (a : Fin (1 : ℤ).natAbs) : gen 1 a * gen 1 a = 1 :=
  gen_mul_self_of_nonneg (by decide) a

theorem gen_mul_self_neg_one (a : Fin (-1 : ℤ).natAbs) : gen (-1) a * gen (-1) a = -1 :=
  gen_mul_self_of_neg (by decide) a

theorem neg_one_ne_one (s : ℤ) : (-1 : (signedSuperalgebra s).carrier) ≠ 1 := by
  intro h
  have h2 : algebraMap ℝ (CliffordAlgebra (signedSumSquares s)) (-1) = algebraMap ℝ _ 1 := by
    rw [map_neg, map_one]; exact h
  have := (algebraMap ℝ (CliffordAlgebra (signedSumSquares s))).injective h2
  norm_num at this

/-- `Cliff_{+1}` has zero divisors, `(1 - e)(1 + e) = 0` with both factors non-zero, unlike
`Cliff_{-1}`, which is the field `ℂ`. -/
theorem one_sub_gen_mul_one_add_gen (a : Fin (1 : ℤ).natAbs) :
    (1 - gen 1 a) * (1 + gen 1 a) = 0 ∧ 1 - gen 1 a ≠ 0 ∧ 1 + gen 1 a ≠ 0 := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · rw [sub_mul, one_mul, mul_add, mul_one, gen_mul_self_one]; abel
  · refine gen_not_mem_even 1 a ?_
    rw [← sub_eq_zero.1 h]
    exact one_mem_even 1
  · refine gen_not_mem_even 1 a ?_
    rw [show gen 1 a = -1 from (eq_neg_of_add_eq_zero_right h)]
    exact Submodule.neg_mem _ (one_mem_even 1)

/-! ### The Clifford algebra of the form of the ten-fold way -/

/-- The underlying algebra of `signedSuperalgebra s` is the Clifford algebra
`CliffordAlgebra (signedForm s)` of the form of the ten-fold way, with the same generators. -/
theorem exists_algEquiv_signedCliff (s : ℤ) :
    ∃ φ : (signedSuperalgebra s).carrier ≃ₐ[ℝ] CliffordAlgebra (signedForm s),
      ∀ a, φ (gen s a) = ι (signedForm s) (Pi.single a 1) := by
  have h : signedSumSquares s = signedForm s := by
    ext v
    rw [signedSumSquares, signedForm, QuadraticMap.weightedSumSquares_apply,
      QuadraticMap.weightedSumSquares_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rcases lt_trichotomy s 0 with h | h | h
    · rw [if_neg (not_le.2 h), Int.sign_eq_neg_one_of_neg h]; norm_num
    · subst h; exact a.elim0
    · rw [if_pos h.le, Int.sign_eq_one_of_pos h]; norm_num
  have key : ∀ Q : QuadraticForm ℝ (Fin s.natAbs → ℝ), signedSumSquares s = Q →
      ∃ φ : CliffordAlgebra (signedSumSquares s) ≃ₐ[ℝ] CliffordAlgebra Q,
        ∀ a, φ (ι (signedSumSquares s) (Pi.single a 1)) = ι Q (Pi.single a 1) := by
    rintro Q rfl
    exact ⟨AlgEquiv.refl, fun _ => rfl⟩
  exact key _ h

end CliffordAlgebra.SignedSuperalgebraSanity

end

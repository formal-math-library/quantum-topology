/-
The Markov property of the Markov trace for every number of strands, Jones's decomposition of
the Temperley–Lieb algebra along the last generator, and the uniqueness of the Markov trace.
-/
import Canon.Lemmas.TemperleyLieb.PartialTrace
import Canon.Lemmas.TemperleyLieb.Presentation

/-!
# The Markov property and the uniqueness of the Markov trace

* `markovTrace_addStrand`: adding a strand multiplies the Markov trace by the loop value;
* `markovTrace_addStrand_mul_gen`: the Markov property, `tr (x eₙ) = tr x` for `x` on `n + 1`
  strands and `eₙ` the last generator on `n + 2` strands;
* `TL.range_addStrand_sup_lastGenSpan`: Jones's decomposition, every element on `n + 2` strands
  is a sum of an element with a vertical last strand and of products `a eₙ b`;
* `eq_markovTrace_of_markov`: a family of linear forms with value `1` on the empty diagram, the
  trace property, the factor `δ` for an added strand and the Markov property is the Markov trace.
-/

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k] {δ : k}

/-- Adding a vertical strand multiplies the Markov trace by the loop value. -/
theorem markovTrace_addStrand (n : ℕ) (x : TL k δ n) :
    markovTrace k δ (n + 1) (TL.addStrand k δ n x) = δ * markovTrace k δ n x := by
  have h1 : markovTrace k δ 1 (Finsupp.single (Diagram.id 1) 1) = δ := by
    have h := markovTrace_single (δ := δ) (Diagram.id 1) (1 : k)
    rw [Diagram.closureLoops_id, one_mul, pow_one] at h
    exact h
  have h : markovTrace k δ (n + 1)
      (tensorLin (x : Diagram n n →₀ k) (Finsupp.single (Diagram.id 1) 1)) =
        markovTrace k δ n x * markovTrace k δ 1 (Finsupp.single (Diagram.id 1) 1) :=
    markovTrace_tensorLin (δ := δ) (m := n) (n := 1) x (Finsupp.single (Diagram.id 1) 1)
  rw [h1, mul_comm] at h
  exact h

/-- **The Markov property.** An element `x` of the Temperley–Lieb algebra on `n + 1` strands,
with one more strand added and then multiplied by the last generator on `n + 2` strands, has
the Markov trace of `x`. -/
theorem markovTrace_addStrand_mul_gen (n : ℕ) (x : TL k δ (n + 1)) :
    markovTrace k δ (n + 2)
        (TL.addStrand k δ (n + 1) x * TL.gen k δ n (Nat.lt_succ_self (n + 1))) =
      markovTrace k δ (n + 1) x := by
  have key : ∀ x : Diagram (n + 1) (n + 1) →₀ k,
      ptrace δ (n + 1) (compose δ (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1)
        (tensorLin x (Finsupp.single (Diagram.id 1) 1))) = x := by
    intro x
    have h := ptrace_compose δ (Finsupp.single (Diagram.id (n + 1)) 1) x
      (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1)
    rw [ptrace_single_cupCap, compose_id_left, compose_id_left, tensorLin_single_single,
      Diagram.tensor_id, mul_one, compose_id_left] at h
    exact h
  have h := markovTrace_ptrace (s := n + 1) δ
    (compose δ (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) 1)
      (tensorLin (x : Diagram (n + 1) (n + 1) →₀ k) (Finsupp.single (Diagram.id 1) 1)))
  exact h.symm.trans (congrArg (markovTrace k δ (n + 1)) (key x))

namespace TL

variable (k δ)

/-- The span of the products `a eₙ b` in the Temperley–Lieb algebra on `n + 2` strands, where
`a` and `b` come from the algebra on `n + 1` strands by adding a strand and `eₙ` is the last
generator. -/
noncomputable def lastGenSpan (n : ℕ) : Submodule k (TL k δ (n + 2)) :=
  Submodule.span k {z | ∃ a b : TL k δ (n + 1),
    z = addStrand k δ (n + 1) a * gen k δ n (Nat.lt_succ_self (n + 1)) * addStrand k δ (n + 1) b}

variable {k δ}

/-- A product `a eₙ b` lies in the span of these products. -/
theorem mul_gen_mul_mem_lastGenSpan (n : ℕ) (a b : TL k δ (n + 1)) :
    addStrand k δ (n + 1) a * gen k δ n (Nat.lt_succ_self (n + 1)) * addStrand k δ (n + 1) b ∈
      lastGenSpan k δ n :=
  Submodule.subset_span ⟨a, b, rfl⟩

/-- The span of the products `a eₙ b` is stable under multiplication on the right by elements
with a vertical last strand. -/
theorem mul_addStrand_mem_lastGenSpan {n : ℕ} {z : TL k δ (n + 2)} (hz : z ∈ lastGenSpan k δ n)
    (c : TL k δ (n + 1)) : z * addStrand k δ (n + 1) c ∈ lastGenSpan k δ n := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    rw [mul_assoc, ← addStrand_mul]
    exact mul_gen_mul_mem_lastGenSpan n a (b * c)
  | zero => rw [zero_mul]; exact zero_mem _
  | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hy

/-- The span of the products `a eₙ b` is stable under multiplication on the left by elements
with a vertical last strand. -/
theorem addStrand_mul_mem_lastGenSpan {n : ℕ} {z : TL k δ (n + 2)} (hz : z ∈ lastGenSpan k δ n)
    (c : TL k δ (n + 1)) : addStrand k δ (n + 1) c * z ∈ lastGenSpan k δ n := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, b, rfl⟩ := hz
    rw [← mul_assoc, ← mul_assoc, ← addStrand_mul]
    exact mul_gen_mul_mem_lastGenSpan n (c * a) b
  | zero => rw [mul_zero]; exact zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy

/-- If the last generator `eₙ` maps every element with a vertical last strand into the span of
the products `a eₙ b` by `x ↦ eₙ x eₙ`, then every element of the algebra on `n + 2` strands is
the sum of an element with a vertical last strand and of an element of that span. -/
theorem range_addStrand_sup_lastGenSpan_of (n : ℕ)
    (H : ∀ a : TL k δ (n + 1), gen k δ n (Nat.lt_succ_self (n + 1)) * addStrand k δ (n + 1) a *
      gen k δ n (Nat.lt_succ_self (n + 1)) ∈ lastGenSpan k δ n) :
    LinearMap.range (addStrand k δ (n + 1)) ⊔ lastGenSpan k δ n = ⊤ := by
  set M : Submodule k (TL k δ (n + 2)) :=
    LinearMap.range (addStrand k δ (n + 1)) ⊔ lastGenSpan k δ n with hM
  -- multiplication on the left by the last generator preserves the span
  have hS : ∀ z ∈ lastGenSpan k δ n,
      gen k δ n (Nat.lt_succ_self (n + 1)) * z ∈ lastGenSpan k δ n := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨b, c, rfl⟩ := hz
      rw [← mul_assoc, ← mul_assoc]
      exact mul_addStrand_mem_lastGenSpan (H b) c
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul r y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hy
  -- multiplication on the left by a generator preserves `M`
  have hgen : ∀ (i : ℕ) (hi : i + 1 < n + 2) (y : TL k δ (n + 2)), y ∈ M →
      gen k δ i hi * y ∈ M := by
    intro i hi y hy
    obtain ⟨y₁, ⟨a, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    rw [mul_add]
    by_cases hin : i + 1 < n + 1
    · -- a generator with a vertical last strand
      have e : gen k δ i hi = addStrand k δ (n + 1) (gen k δ i hin) := (addStrand_gen i hin).symm
      rw [e]
      exact add_mem (Submodule.mem_sup_left ⟨gen k δ i hin * a, addStrand_mul _ _⟩)
        (Submodule.mem_sup_right (addStrand_mul_mem_lastGenSpan hz _))
    · -- the last generator
      obtain rfl : n = i := by omega
      refine add_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_right (hS z hz))
      have h := mul_gen_mul_mem_lastGenSpan (k := k) (δ := δ) n 1 a
      rwa [addStrand_one, one_mul] at h
  -- hence multiplication on the left by any element preserves `M`
  have hall : ∀ x : TL k δ (n + 2), ∀ y ∈ M, x * y ∈ M := by
    intro x
    have hx : x ∈ Algebra.adjoin k
        {x : TL k δ (n + 2) | ∃ (i : ℕ) (hi : i + 1 < n + 2), x = gen k δ i hi} := by
      rw [adjoin_gen_eq_top]
      exact Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact hgen i hi
    | algebraMap r =>
      intro y hy
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ r hy
    | add x y _ _ hx hy =>
      intro z hz
      rw [add_mul]
      exact add_mem (hx z hz) (hy z hz)
    | mul x y _ _ hx hy =>
      intro z hz
      rw [mul_assoc]
      exact hx _ (hy z hz)
  rw [eq_top_iff]
  intro x _
  have h1 : (1 : TL k δ (n + 2)) ∈ M :=
    Submodule.mem_sup_left ⟨1, addStrand_one⟩
  have h := hall x 1 h1
  rwa [mul_one] at h

/-- On one strand every element is a multiple of the unit. -/
theorem eq_smul_one_of_one (x : TL k δ 1) : ∃ r : k, x = r • 1 := by
  have key : ∀ y : Diagram 1 1 →₀ k, ∃ r : k, y = r • Finsupp.single (Diagram.id 1) 1 := by
    intro y
    refine ⟨y (Diagram.id 1), ?_⟩
    ext d
    have hd : ∀ d : Diagram 1 1, d = Diagram.id 1 := by decide
    rw [hd d]
    simp
  exact key x

/-- On no strand every element is a multiple of the unit. -/
theorem eq_smul_one_of_zero (x : TL k δ 0) : ∃ r : k, x = r • 1 := by
  have key : ∀ y : Diagram 0 0 →₀ k, ∃ r : k, y = r • Finsupp.single (Diagram.id 0) 1 := by
    intro y
    refine ⟨y (Diagram.id 0), ?_⟩
    ext d
    have hd : ∀ d : Diagram 0 0, d = Diagram.id 0 := by decide
    rw [hd d]
    simp
  exact key x

/-- **Jones's decomposition.** Every element of the Temperley–Lieb algebra on `n + 2` strands
is the sum of an element with a vertical last strand and of a combination of products `a eₙ b`,
where `a` and `b` have a vertical last strand and `eₙ` is the last generator. -/
theorem range_addStrand_sup_lastGenSpan (n : ℕ) :
    LinearMap.range (addStrand k δ (n + 1)) ⊔ lastGenSpan k δ n = ⊤ := by
  induction n with
  | zero =>
    refine range_addStrand_sup_lastGenSpan_of 0 fun a => ?_
    obtain ⟨r, rfl⟩ := eq_smul_one_of_one a
    rw [map_smul, addStrand_one, mul_smul_comm, mul_one, smul_mul_assoc, gen_mul_self, smul_smul]
    have h := mul_gen_mul_mem_lastGenSpan (k := k) (δ := δ) 0 1 1
    rw [addStrand_one, one_mul, mul_one] at h
    exact Submodule.smul_mem _ _ h
  | succ n ih =>
    refine range_addStrand_sup_lastGenSpan_of (n + 1) fun a => ?_
    have ha : a ∈ LinearMap.range (addStrand k δ (n + 1)) ⊔ lastGenSpan k δ n := by
      rw [ih]
      exact Submodule.mem_top
    have hS : ∀ z ∈ lastGenSpan k δ n, gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) *
        addStrand k δ (n + 2) z * gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) ∈
          lastGenSpan k δ (n + 1) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, c, rfl⟩ := hz
        have e : gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) *
            addStrand k δ (n + 2) (addStrand k δ (n + 1) b * gen k δ n (Nat.lt_succ_self (n + 1)) *
              addStrand k δ (n + 1) c) * gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) =
            addStrand k δ (n + 2) (addStrand k δ (n + 1) b) *
              gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) *
                addStrand k δ (n + 2) (addStrand k δ (n + 1) c) := by
          rw [addStrand_mul, addStrand_mul, addStrand_gen]
          have hb := gen_mul_addStrand_addStrand (k := k) (δ := δ) b
          have hc := gen_mul_addStrand_addStrand (k := k) (δ := δ) c
          have hbr := gen_mul_gen_mul_gen (k := k) (δ := δ) (n + 1) n (Nat.lt_succ_self (n + 2))
            (Nat.lt_succ_of_lt (Nat.lt_succ_self (n + 1))) (Or.inr rfl)
          calc gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) *
                (addStrand k δ (n + 2) (addStrand k δ (n + 1) b) *
                  gen k δ n (Nat.lt_succ_of_lt (Nat.lt_succ_self (n + 1))) *
                  addStrand k δ (n + 2) (addStrand k δ (n + 1) c)) *
                gen k δ (n + 1) (Nat.lt_succ_self (n + 2))
              = (gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) *
                  addStrand k δ (n + 2) (addStrand k δ (n + 1) b)) *
                  gen k δ n (Nat.lt_succ_of_lt (Nat.lt_succ_self (n + 1))) *
                  (addStrand k δ (n + 2) (addStrand k δ (n + 1) c) *
                    gen k δ (n + 1) (Nat.lt_succ_self (n + 2))) := by
                simp only [mul_assoc]
            _ = addStrand k δ (n + 2) (addStrand k δ (n + 1) b) *
                  (gen k δ (n + 1) (Nat.lt_succ_self (n + 2)) *
                    gen k δ n (Nat.lt_succ_of_lt (Nat.lt_succ_self (n + 1))) *
                    gen k δ (n + 1) (Nat.lt_succ_self (n + 2))) *
                  addStrand k δ (n + 2) (addStrand k δ (n + 1) c) := by
                rw [hb, ← hc]
                simp only [mul_assoc]
            _ = _ := by rw [hbr]
        rw [e]
        exact mul_gen_mul_mem_lastGenSpan (n + 1) _ _
      | zero =>
        rw [map_zero, mul_zero, zero_mul]
        exact zero_mem _
      | add y z _ _ hy hz =>
        rw [map_add, mul_add, add_mul]
        exact add_mem hy hz
      | smul r y _ hy =>
        rw [map_smul, mul_smul_comm, smul_mul_assoc]
        exact Submodule.smul_mem _ r hy
    obtain ⟨y₁, ⟨a', rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 ha
    rw [map_add, mul_add, add_mul]
    refine add_mem ?_ (hS z hz)
    -- the last generator commutes with what is supported on the strands before its two
    rw [gen_mul_addStrand_addStrand, mul_assoc, gen_mul_self, mul_smul_comm]
    have h := mul_gen_mul_mem_lastGenSpan (k := k) (δ := δ) (n + 1)
      (addStrand k δ (n + 1) a') 1
    rw [addStrand_one, mul_one] at h
    exact Submodule.smul_mem _ _ h

end TL

/-- **Uniqueness of the Markov trace.** A family of linear forms on the Temperley–Lieb algebras
that takes the value `1` on the empty diagram, is a trace, is multiplied by the loop value when
a strand is added and has the Markov property is the Markov trace. -/
theorem eq_markovTrace_of_markov (τ : ∀ n : ℕ, TL k δ n →ₗ[k] k) (h0 : τ 0 1 = 1)
    (hcomm : ∀ (n : ℕ) (x y : TL k δ n), τ n (x * y) = τ n (y * x))
    (hadd : ∀ (n : ℕ) (x : TL k δ n), τ (n + 1) (TL.addStrand k δ n x) = δ * τ n x)
    (hmarkov : ∀ (n : ℕ) (x : TL k δ (n + 1)),
      τ (n + 2) (TL.addStrand k δ (n + 1) x * TL.gen k δ n (Nat.lt_succ_self (n + 1))) =
        τ (n + 1) x) :
    ∀ n : ℕ, τ n = markovTrace k δ n := by
  have hzero : τ 0 = markovTrace k δ 0 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨r, rfl⟩ := TL.eq_smul_one_of_zero x
    rw [map_smul, map_smul, h0, markovTrace_one, pow_zero]
  have hone : τ 1 = markovTrace k δ 1 := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨r, rfl⟩ := TL.eq_smul_one_of_one x
    have e : (1 : TL k δ 1) = TL.addStrand k δ 0 1 := TL.addStrand_one.symm
    rw [map_smul, map_smul, e, hadd, markovTrace_addStrand, hzero]
  intro n
  induction n using Nat.twoStepInduction with
  | zero => exact hzero
  | one => exact hone
  | more n _ ih =>
    have hS : ∀ z ∈ TL.lastGenSpan k δ n, τ (n + 2) z = markovTrace k δ (n + 2) z := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨b, c, rfl⟩ := hz
        rw [hcomm, markovTrace_mul_comm, ← mul_assoc, ← TL.addStrand_mul, hmarkov,
          markovTrace_addStrand_mul_gen, ih]
      | zero => rw [map_zero, map_zero]
      | add y z _ _ hy hz => rw [map_add, map_add, hy, hz]
      | smul r y _ hy => rw [map_smul, map_smul, hy]
    refine LinearMap.ext fun x => ?_
    have hx : x ∈ LinearMap.range (TL.addStrand k δ (n + 1)) ⊔ TL.lastGenSpan k δ n := by
      rw [TL.range_addStrand_sup_lastGenSpan]
      exact Submodule.mem_top
    obtain ⟨y₁, ⟨a, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add, map_add, hadd, markovTrace_addStrand, ih, hS z hz]

end TemperleyLiebB

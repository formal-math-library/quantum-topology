import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.RedEmbedding

/-!
# Independence of the cycle words

The map from `T̃^lam` to the quotient of the KLR algebra of the extended datum is injective, as
decompositions by cycle words are unique there and the dots on red strands are central. So the
decomposition along a cycle word is unique in `T̃^lam` as well.

## Main statements

* `Canon.Stendhal.redEmbedding_injective`: the map is injective.
* `Canon.Stendhal.mul_e_eq_zero_of_sum_cycleProd_eq_zero`: uniqueness of the decomposition.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace Canon.Stendhal

universe u v

open scoped Classical
open StendhalAlgebra (e x tau)
open IsCrossingFamily (strandSpan cycleProd)

attribute [local instance high] instBEqOfDecidableEq
open MvPolynomial (rename)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] {P : KLRParameters D k}
  {ℓ : ℕ} {lam : Fin ℓ → I → ℕ} {ν : I →₀ ℕ}


/-- The dots on red strands lie in the algebra of dots. -/
lemma redDot_mem_dotAlgebra (m : ℕ) :
    redDot P lam ν m ∈ KLR.dotAlgebra (extParams P lam) (redContent ν ℓ) :=
  sum_mem fun s _ => mul_mem (KLR.x_mem_dotAlgebra _ _) (KLR.e_mem_dotAlgebra _ s)

/-- Elements of the first `n + 1` strands are sums over the cycle words. -/
lemma exists_eq_sum_cycleWord {n : ℕ} {r : RedAlgebra P lam ν}
    (hr : r ∈ KLR.strandAlgebra (extParams P lam) (redContent ν ℓ) (n + 1)) :
    ∃ c : ℕ → RedAlgebra P lam ν,
      (∀ d, c d ∈ KLR.strandAlgebra (extParams P lam) (redContent ν ℓ) n) ∧
      r = ∑ d ∈ Finset.range (n + 1),
        c d * KLR.cycleWord (extParams P lam) (redContent ν ℓ) n d := by
  refine KLR.cycleSpan_induction (extParams P lam) (C := fun r => ∃ c : ℕ → RedAlgebra P lam ν,
    (∀ d, c d ∈ KLR.strandAlgebra (extParams P lam) (redContent ν ℓ) n) ∧
      r = ∑ d ∈ Finset.range (n + 1), c d * KLR.cycleWord (extParams P lam) (redContent ν ℓ) n d)
    (KLR.strandAlgebra_succ_le (extParams P lam) n hr) (fun g hg l hl => ?_) ?_
  · refine ⟨fun d => if d = l then g else 0, fun d => ?_, ?_⟩
    · dsimp only; split_ifs
      exacts [hg, zero_mem _]
    · simp [Nat.lt_succ_of_le hl]
  · rintro y z ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    exact ⟨c + c', fun d => add_mem (hc d) (hc' d), by simp [Finset.sum_add_distrib, add_mul]⟩

/-- An element of the first strands that lies in the red ideal is made of red dots with
coefficients among the first strands. -/
lemma exists_eq_sum_redDot {n : ℕ} (hn : n ≤ KLR.size (redContent ν ℓ))
    {a : RedAlgebra P lam ν} (ha : a ∈ KLR.strandAlgebra (extParams P lam) (redContent ν ℓ) n)
    (haJ : a ∈ redIdeal P lam ν) :
    ∃ b : Fin ℓ → RedAlgebra P lam ν,
      (∀ m, b m ∈ KLR.strandAlgebra (extParams P lam) (redContent ν ℓ) n) ∧
      a = ∑ m : Fin ℓ, redDot P lam ν m * b m := by
  induction hn using Nat.decreasingInduction with
  | self =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 haJ
    refine ⟨c, fun m => by rw [KLR.strandAlgebra_eq_top]; trivial, ?_⟩
    simp only [← hc, (commute_redDot _ _).eq]
  | of_succ n hn ih =>
    obtain ⟨b, hb, hab⟩ := ih (Algebra.adjoin_mono (Set.union_subset_union_right _
      (Set.image_mono fun j (hj : j + 1 < n) => (by omega : j + 1 < n + 1))) ha)
    have key := fun m => exists_eq_sum_cycleWord (hb m)
    choose c hc hcb using key
    refine ⟨fun m => c m 0, fun m => hc m 0, ?_⟩
    let A : ℕ → RedAlgebra P lam ν := fun d =>
      (if d = 0 then a else 0) - ∑ m : Fin ℓ, redDot P lam ν m * c m d
    have hA : ∀ d, A d ∈ KLR.strandAlgebra (extParams P lam) (redContent ν ℓ) n := fun d => sub_mem
      (by split_ifs; exacts [ha, zero_mem _]) (sum_mem fun m _ => mul_mem
        (KLR.dotAlgebra_le_strandAlgebra (extParams P lam) n (redDot_mem_dotAlgebra _)) (hc m d))
    have hzero : ∑ d ∈ Finset.range (n + 1),
        A d * KLR.cycleWord (extParams P lam) (redContent ν ℓ) n d = 0 := by
      have : ∑ d ∈ Finset.range (n + 1),
          (∑ m : Fin ℓ, redDot P lam ν m * c m d) *
            KLR.cycleWord (extParams P lam) (redContent ν ℓ) n d = a := by
        rw [hab]
        simp only [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, ← hcb]
      simp only [A, sub_mul, Finset.sum_sub_distrib, this, ite_mul, zero_mul]
      simp [KLR.cycleWord]
    have h0 : A 0 = 0 := by
      rw [← mul_one (A 0), ← KLR.sum_e (extParams P lam), Finset.mul_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      have := KLR.mul_e_eq_zero_of_sum_cycleWord_eq_zero (extParams P lam) (by omega) s A hA
        (by rw [hzero, zero_mul]) 0 (Nat.zero_le n)
      simpa [KLR.cycleLetters, KLR.wordSeq] using this
    exact sub_eq_zero.1 h0

/-- The image of vertical strands. -/
lemma redEmbedding_e (w : Triple ν ℓ) :
    redEmbedding P lam ν (e P lam w) = redGen P lam ν (.e w) :=
  StendhalAlgebra.lift_mk _ _ _

/-- The image of a dot. -/
lemma redEmbedding_x (a : ℕ) : redEmbedding P lam ν (x P lam ν a) = redGen P lam ν (.x a) :=
  StendhalAlgebra.lift_mk _ _ _

/-- The image of a crossing. -/
lemma redEmbedding_tau (a : ℕ) : redEmbedding P lam ν (tau P lam ν a) = redGen P lam ν (.tau a) :=
  StendhalAlgebra.lift_mk _ _ _

/-- An element of the first strands has its image among the first strands. -/
lemma exists_redEmbedding_val {n : ℕ} {c : StendhalAlgebra P lam ν}
    (hc : c ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) n) :
    ∃ c' ∈ KLR.strandAlgebra (extParams P lam) (redContent ν ℓ) n,
      (redEmbedding P lam ν c).val = redQuotientMap P lam ν c' := by
  let S : Subalgebra k (RedAlgebra P lam ν) := KLR.strandAlgebra (extParams P lam) (redContent ν
      ℓ) n
  have hE : redUnit P lam ν ∈ S :=
    sum_mem fun w _ => KLR.dotAlgebra_le_strandAlgebra (extParams P lam) n (KLR.e_mem_dotAlgebra
        _ _)
  have hgen : ∀ g : Gen ν ℓ, (match g with
      | .e w => KLR.e (extParams P lam) w.toSeq | .x a => KLR.x (extParams P lam) _ a | .tau a =>
          KLR.tau (extParams P lam) _ a) ∈ S →
      ∃ c' ∈ S, (redGen P lam ν g).val = redQuotientMap P lam ν c' := by
    intro g hg
    rcases g with w | a | a <;>
    · simp only at hg
      exact ⟨_, mul_mem (mul_mem hE hg) hE, by
        rw [redGen, IsIdempotentElem.Corner.val_mk', map_mul, map_mul]⟩
  induction hc using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨j, hj, rfl⟩
    · induction hy using Algebra.adjoin_induction with
      | mem y hy =>
        rcases hy with ⟨a, rfl⟩ | ⟨w, rfl⟩
        · simpa [redEmbedding_x] using hgen (.x a)
            (KLR.dotAlgebra_le_strandAlgebra (extParams P lam) n (KLR.x_mem_dotAlgebra _ a))
        · simpa [redEmbedding_e] using hgen (.e w)
            (KLR.dotAlgebra_le_strandAlgebra (extParams P lam) n (KLR.e_mem_dotAlgebra _ _))
      | algebraMap r => exact ⟨r • redUnit P lam ν, Subalgebra.smul_mem _ hE r, by
      rw [AlgHom.commutes, IsIdempotentElem.Corner.val_algebraMap, map_smul]⟩
      | add p q _ _ hp hq =>
        obtain ⟨⟨p', hp', e1⟩, ⟨q', hq', e2⟩⟩ := And.intro hp hq
        exact ⟨p' + q', add_mem hp' hq', by
      rw [map_add, IsIdempotentElem.Corner.val_add, e1, e2, map_add]⟩
      | mul p q _ _ hp hq =>
        obtain ⟨⟨p', hp', e1⟩, ⟨q', hq', e2⟩⟩ := And.intro hp hq
        exact ⟨p' * q', mul_mem hp' hq', by
      rw [map_mul, IsIdempotentElem.Corner.val_mul, e1, e2, map_mul]⟩
    · simpa [redEmbedding_tau] using hgen (.tau j) (KLR.tau_mem_strandAlgebra (extParams P lam) hj)
  | algebraMap r => exact ⟨r • redUnit P lam ν, Subalgebra.smul_mem _ hE r, by
      rw [AlgHom.commutes, IsIdempotentElem.Corner.val_algebraMap, map_smul]⟩
  | add p q _ _ hp hq =>
    obtain ⟨⟨p', hp', e1⟩, ⟨q', hq', e2⟩⟩ := And.intro hp hq
    exact ⟨p' + q', add_mem hp' hq', by
      rw [map_add, IsIdempotentElem.Corner.val_add, e1, e2, map_add]⟩
  | mul p q _ _ hp hq =>
    obtain ⟨⟨p', hp', e1⟩, ⟨q', hq', e2⟩⟩ := And.intro hp hq
    exact ⟨p' * q', mul_mem hp' hq', by
      rw [map_mul, IsIdempotentElem.Corner.val_mul, e1, e2, map_mul]⟩

/-- The top of the cycle word of length `d` on strand `n` over the triple `z`. -/
def cycleTriple (n : ℕ) : ℕ → Triple ν ℓ → Triple ν ℓ
  | 0, z => z
  | d + 1, z => cycleTriple n d (z.swap (n - 1 - d))

/-- A cycle word passes vertical strands. -/
lemma cycleProd_mul_e (n : ℕ) : ∀ (d : ℕ) (z : Triple ν ℓ),
    cycleProd (tau P lam ν) n d * e P lam z =
      e P lam (cycleTriple n d z) * cycleProd (tau P lam ν) n d
  | 0, z => by simp [cycleProd, cycleTriple]
  | d + 1, z => by
    rw [cycleProd, cycleTriple, mul_assoc, StendhalAlgebra.tau_mul_e, ← mul_assoc,
      cycleProd_mul_e n d, mul_assoc]

/-- The cycle word of length `d` on strand `n` meets, over `z`, two red strands. -/
def CrossesRed (n : ℕ) : ℕ → Triple ν ℓ → Prop
  | 0, _ => False
  | d + 1, z => (z.1[n - 1 - d]? = some none ∧ z.1[n - 1 - d + 1]? = some none) ∨
      KLR.size ν + ℓ ≤ n - 1 - d + 1 ∨ CrossesRed n d (z.swap (n - 1 - d))

/-- A cycle word through two red strands vanishes. -/
lemma cycleProd_mul_e_eq_zero (n : ℕ) : ∀ (d : ℕ) (z : Triple ν ℓ), CrossesRed n d z →
    cycleProd (tau P lam ν) n d * e P lam z = 0
  | 0, _, h => h.elim
  | d + 1, z, h => by
    rcases lt_or_ge (n - 1 - d + 1) (KLR.size ν + ℓ) with hlt | hlt
    swap
    · simp [cycleProd, StendhalAlgebra.tau_out P lam hlt]
    obtain ⟨l₁, l₂, p, q, hz, ha⟩ := z.exists_split₂ hlt
    rcases h with ⟨h1, h2⟩ | h | h
    · obtain ⟨rfl, rfl⟩ : p = none ∧ q = none := by simpa [hz, ha] using And.intro h1 h2
      rw [cycleProd, mul_assoc, StendhalAlgebra.tau_red P lam hz ha, mul_zero]
    · omega
    · rw [cycleProd, mul_assoc, StendhalAlgebra.tau_mul_e, ← mul_assoc,
        cycleProd_mul_e_eq_zero n d _ h, zero_mul]

/-- A cycle word that meets no two red strands is realised by the cycle word of the extended
datum. -/
lemma realises_cycleProd (n : ℕ) : ∀ (d : ℕ) (z : Triple ν ℓ), ¬CrossesRed n d z →
    Realises (redEmbedding P lam ν (cycleProd (tau P lam ν) n d))
        (KLR.cycleWord (extParams P lam) (redContent ν ℓ) n d) z (cycleTriple n d z) ∧
      KLR.wordSeq (KLR.cycleLetters n d) z.toSeq = (cycleTriple n d z).toSeq
  | 0, z, _ => ⟨by simpa [cycleProd, KLR.cycleWord, cycleTriple] using Realises.one,
      by simp [KLR.cycleLetters, KLR.wordSeq, cycleTriple]⟩
  | d + 1, z, h => by
    simp only [CrossesRed, not_or, not_le] at h
    obtain ⟨h1, hlt, h2⟩ := h
    obtain ⟨l₁, l₂, p, q, hz, ha⟩ := z.exists_split₂ hlt
    have hpq : ¬(p = none ∧ q = none) := fun ⟨hp, hq⟩ => h1 (by simp [hz, ha, hp, hq])
    obtain ⟨hR, hW⟩ := realises_cycleProd n d _ h2
    refine ⟨?_, ?_⟩
    · have h' := hR.mul (Realises.crossing hz ha (not_and_or.1 hpq))
      simpa [cycleProd, KLR.cycleWord, cycleTriple, redEmbedding_tau] using h'
    · rw [KLR.cycleLetters_succ, KLR.wordSeq_append, cycleTriple, ← hW]
      simp [KLR.wordSeq, Triple.toSeq_swap hz ha (not_and_or.1 hpq)]

open scoped IsMulCommutative in
/-- The polynomials in the dots of `T̃^lam`, in variables for all strands. -/
def dotPoly : MvPolynomial (Fin (KLR.size (redContent ν ℓ))) k →ₐ[k] StendhalAlgebra P lam ν :=
  haveI : IsMulCommutative (Algebra.adjoin k (Set.range (x P lam ν))) :=
    Algebra.isMulCommutative_adjoin k (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact StendhalAlgebra.x_mul_x P lam a b)
  (Algebra.adjoin k (Set.range (x P lam ν))).val.comp
    (MvPolynomial.aeval fun q => (⟨x P lam ν q, Algebra.subset_adjoin ⟨q.1, rfl⟩⟩ :
      Algebra.adjoin k (Set.range (x P lam ν))))

@[simp] lemma dotPoly_X (q : Fin (KLR.size (redContent ν ℓ))) :
    dotPoly (P := P) (lam := lam) (MvPolynomial.X q) = x P lam ν q := by
  simp [dotPoly]

/-- An element of the algebra of dots is, on a triple, a polynomial in the dots. -/
lemma exists_dotPoly_mul_e {r : StendhalAlgebra P lam ν} (hr : r ∈ dotAlgebra P lam ν)
    (z : Triple ν ℓ) : ∃ p, r * e P lam z = dotPoly p * e P lam z := by
  have hcomm : ∀ p, dotPoly p * e P lam z = e P lam z * dotPoly p := fun p => by
    induction p using MvPolynomial.induction_on with
    | C r =>
      rw [show (MvPolynomial.C r : MvPolynomial _ k) = algebraMap k _ r from rfl, AlgHom.commutes,
        Algebra.commutes]
    | add p q hp hq => rw [map_add, add_mul, mul_add, hp, hq]
    | mul_X p q hp =>
      rw [map_mul, dotPoly_X, mul_assoc, StendhalAlgebra.x_mul_e, ← mul_assoc, hp, mul_assoc]
  induction hr using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ⟨a, rfl⟩ | ⟨t, rfl⟩
    · rcases lt_or_ge a (KLR.size (redContent ν ℓ)) with h | h
      · exact ⟨MvPolynomial.X ⟨a, h⟩, by rw [dotPoly_X]⟩
      · exact ⟨0, by simp [StendhalAlgebra.x_out P lam (a := a) (by simpa [size_redContent] using
          h)]⟩
    · rcases eq_or_ne t z with rfl | h
      · exact ⟨1, by simp [StendhalAlgebra.e_mul_self]⟩
      · exact ⟨0, by simp [StendhalAlgebra.e_mul_of_ne P lam h]⟩
  | algebraMap c => exact ⟨algebraMap k _ c, by rw [AlgHom.commutes]⟩
  | add p q _ _ hp hq =>
    obtain ⟨⟨p', hp⟩, ⟨q', hq⟩⟩ := And.intro hp hq
    exact ⟨p' + q', by rw [map_add, add_mul, add_mul, hp, hq]⟩
  | mul p q _ _ hp hq =>
    obtain ⟨⟨p', hp⟩, ⟨q', hq⟩⟩ := And.intro hp hq
    refine ⟨p' * q', ?_⟩
    rw [mul_assoc, hq, hcomm, ← mul_assoc, hp, mul_assoc, ← hcomm, map_mul, mul_assoc]

/-- Polynomials in the dots are realised by polynomials in the dots. -/
lemma realises_dotPoly (p : MvPolynomial (Fin (KLR.size (redContent ν ℓ))) k) (z : Triple ν ℓ) :
    Realises (redEmbedding P lam ν (dotPoly p)) (KLR.dotPoly (extParams P lam) (redContent ν ℓ)
        p) z z := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    rw [show (MvPolynomial.C r : MvPolynomial _ k) = algebraMap k _ r from rfl, AlgHom.commutes,
      AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    exact Realises.one.smul r
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p q hp =>
    have hd : redEmbedding P lam ν (x P lam ν q) = redGen P lam ν (.x q) :=
      StendhalAlgebra.lift_mk _ _ _
    simpa only [map_mul, dotPoly_X, KLR.dotPoly_X, hd] using hp.mul (Realises.dot _)

/-- Distinct polynomials in the dots differ on every colour sequence. -/
lemma eq_zero_of_dotPoly_mul_e_eq_zero {μ : I →₀ ℕ} {p : MvPolynomial (Fin (KLR.size μ)) k}
    {s : KLR.Seq μ} (h : KLR.dotPoly P μ p * KLR.e P s = 0) : p = 0 := by
  have h' := congrFun (LinearMap.congr_fun (congrArg (KLR.polynomialRepresentation P μ) h)
    (Pi.single s (1 : MvPolynomial ℕ k) : KLR.PolySpace k μ)) s
  rw [map_mul, Module.End.mul_apply, KLR.polynomialRepresentation_e, if_pos rfl,
    KLR.polynomialRepresentation_dotPoly, Pi.single_eq_same, mul_one, map_zero,
    LinearMap.zero_apply, Pi.zero_apply, ← map_zero (rename (R := k) Fin.val)] at h'
  exact MvPolynomial.rename_injective _ Fin.val_injective h'

/-- One step of the induction: a cycle sum that the map kills vanishes term by term. -/
lemma mul_e_eq_zero_step {n : ℕ} (hn : n + 1 ≤ KLR.size (redContent ν ℓ))
    (ih : ∀ c ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) n,
      redEmbedding P lam ν c = 0 → c = 0)
    (a : ℕ → StendhalAlgebra P lam ν)
    (ha : ∀ d, a d ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) n) (z : Triple ν ℓ)
    (h : redEmbedding P lam ν
      ((∑ d ∈ Finset.range (n + 1), a d * cycleProd (tau P lam ν) n d) * e P lam z) = 0) :
    ∀ d ≤ n, ¬CrossesRed n d z → a d * e P lam (cycleTriple n d z) = 0 := by
  let S : Subalgebra k (RedAlgebra P lam ν) := KLR.strandAlgebra (extParams P lam) (redContent ν
      ℓ) n
  let zero : ℕ → Prop := fun d => CrossesRed n d z
  have hterm : ∀ d, ∃ a' ∈ S, (¬zero d → (redEmbedding P lam ν
      (a d * e P lam (cycleTriple n d z))).val = redQuotientMap P lam ν a') ∧
      (zero d → a' = 0) ∧
      (redEmbedding P lam ν (a d * cycleProd (tau P lam ν) n d * e P lam z)).val =
        redQuotientMap P lam ν (a' * KLR.cycleWord (extParams P lam) (redContent ν ℓ) n d *
          KLR.e (extParams P lam) z.toSeq) := fun d => by
    by_cases h0 : zero d
    · refine ⟨0, zero_mem _, fun hh => absurd h0 hh, fun _ => rfl, ?_⟩
      rw [mul_assoc, cycleProd_mul_e_eq_zero n d z h0, mul_zero, map_zero, zero_mul, zero_mul,
        map_zero,
        IsIdempotentElem.Corner.val_zero]
    obtain ⟨a', ha', e1⟩ := exists_redEmbedding_val
      (mul_mem (ha d) (IsCrossingFamily.le_strandSpan n
        (e_mem_dotAlgebra (cycleTriple n d z))))
    refine ⟨a', ha', fun _ => e1, fun hh => absurd hh h0, ?_⟩
    obtain ⟨hR, -⟩ := realises_cycleProd (P := P) (lam := lam) n d z h0
    rw [mul_assoc, ← mul_one (cycleProd _ n d * e P lam z), ← mul_assoc]
    have he : redEmbedding P lam ν (e P lam z) = redGen P lam ν (.e z) :=
      StendhalAlgebra.lift_mk _ _ _
    rw [mul_one, show a d * (cycleProd (tau P lam ν) n d * e P lam z) =
        a d * e P lam (cycleTriple n d z) * (cycleProd (tau P lam ν) n d * e P lam z) by
      conv_rhs => rw [cycleProd_mul_e, mul_assoc (a d), ← mul_assoc (e P lam _),
        StendhalAlgebra.e_mul_self, ← cycleProd_mul_e],
      map_mul, IsIdempotentElem.Corner.val_mul, e1, map_mul, he, hR.1, mul_assoc, ← map_mul]
  choose a' ha' hval hzero hprod using hterm
  have hmem : (∑ d ∈ Finset.range (n + 1), a' d * KLR.cycleWord (extParams P lam) (redContent ν
      ℓ) n d) *
      KLR.e (extParams P lam) z.toSeq ∈ redIdeal P lam ν := by
    refine Ideal.Quotient.eq_zero_iff_mem.1 ?_
    have h' := congrArg IsIdempotentElem.Corner.val h
    simp only [Finset.sum_mul, map_sum, IsIdempotentElem.Corner.val_sum, hprod,
      IsIdempotentElem.Corner.val_zero] at h'
    rw [Finset.sum_mul]
    exact (map_sum (redQuotientMap P lam ν) _ _).trans h'
  have hstrand : ∀ d ≤ n, KLR.cycleWord (extParams P lam) (redContent ν ℓ) n d ∈
      KLR.strandAlgebra (extParams P lam) (redContent ν ℓ) (n + 1) := by
    intro d hd
    induction d with
    | zero => exact one_mem _
    | succ d ihd => exact mul_mem (ihd (by omega)) (KLR.tau_mem_strandAlgebra (extParams P lam)
        (by omega))
  obtain ⟨b, hb, hab⟩ := exists_eq_sum_redDot hn (mul_mem (sum_mem fun d hd => mul_mem
    ((Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono
      fun j (hj : j + 1 < n) => (by omega : j + 1 < n + 1)))) (ha' d))
    (hstrand d (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd))))
    (KLR.dotAlgebra_le_strandAlgebra (extParams P lam) _ (KLR.e_mem_dotAlgebra _ _))) hmem
  have key : ∀ m, ∃ c : ℕ → RedAlgebra P lam ν, (∀ d, c d ∈ S) ∧
      b m = ∑ d ∈ Finset.range (n + 1), c d * KLR.cycleWord (extParams P lam) (redContent ν ℓ) n
          d :=
    fun m => exists_eq_sum_cycleWord (hb m)
  choose c hc hcb using key
  let A : ℕ → RedAlgebra P lam ν := fun d => a' d - ∑ m : Fin ℓ, redDot P lam ν m * c m d
  have hA : (∑ d ∈ Finset.range (n + 1), A d * KLR.cycleWord (extParams P lam) (redContent ν ℓ) n
      d) *
      KLR.e (extParams P lam) z.toSeq = 0 := by
    have e2 : ∑ d ∈ Finset.range (n + 1), (∑ m : Fin ℓ, redDot P lam ν m * c m d) *
        KLR.cycleWord (extParams P lam) (redContent ν ℓ) n d =
        ∑ m : Fin ℓ, redDot P lam ν m * b m := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← hcb]
    simp only [A, sub_mul _ _ (KLR.cycleWord _ _ n _), Finset.sum_sub_distrib]
    rw [e2, ← hab, sub_mul, mul_assoc _ _ (KLR.e _ _), KLR.e_mul_self, sub_self]
  intro d hd h0
  obtain ⟨-, hW⟩ := realises_cycleProd (P := P) (lam := lam) n d z h0
  have hAd := KLR.mul_e_eq_zero_of_sum_cycleWord_eq_zero (extParams P lam) (by omega) z.toSeq A
    (fun d => sub_mem (ha' d) (sum_mem fun m _ => mul_mem
      (KLR.dotAlgebra_le_strandAlgebra (extParams P lam) n (redDot_mem_dotAlgebra _)) (hc m d)))
          hA d hd
  rw [hW, sub_mul, sub_eq_zero] at hAd
  have hz : a d * e P lam (cycleTriple n d z) = 0 := by
    refine ih _ (mul_mem (ha d) (IsCrossingFamily.le_strandSpan n (e_mem_dotAlgebra _))) ?_
    refine IsIdempotentElem.Corner.val_injective ?_
    have he : redEmbedding P lam ν (e P lam (cycleTriple n d z)) =
        redGen P lam ν (.e (cycleTriple n d z)) := StendhalAlgebra.lift_mk _ _ _
    have h2 : (redEmbedding P lam ν (a d * e P lam (cycleTriple n d z))).val =
        redQuotientMap P lam ν (a' d * KLR.e (extParams P lam) (cycleTriple n d z).toSeq) := by
      rw [map_mul (redQuotientMap P lam ν), ← hval d h0, ← val_redGen_e, ← he,
        ← IsIdempotentElem.Corner.val_mul, ← map_mul, mul_assoc, StendhalAlgebra.e_mul_self]
    rw [h2, hAd, IsIdempotentElem.Corner.val_zero]
    refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
    rw [Finset.sum_mul]
    refine sum_mem fun m _ => ?_
    rw [(commute_redDot (m : ℕ) _).eq, mul_assoc, (commute_redDot (m : ℕ) _).eq, ← mul_assoc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨m, rfl⟩)
  exact hz

/-- The map to the extended algebra is injective on the algebra of the first strands. -/
theorem redEmbedding_eq_zero {n : ℕ} (hn : n ≤ KLR.size (redContent ν ℓ))
    {c : StendhalAlgebra P lam ν} (hc : c ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) n)
    (h : redEmbedding P lam ν c = 0) : c = 0 := by
  induction n generalizing c with
  | zero =>
    rw [← mul_one c, ← StendhalAlgebra.sum_e P lam, Finset.mul_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    have hc0 : c ∈ dotAlgebra P lam ν := by
      refine Algebra.adjoin_le ?_ hc
      rintro y (hy | ⟨j, hj, -⟩)
      · exact hy
      · simp at hj
    obtain ⟨p, hp⟩ := exists_dotPoly_mul_e hc0 z
    have hπ : redQuotientMap P lam ν (KLR.dotPoly (extParams P lam) _ p * KLR.e (extParams P lam)
        z.toSeq) = 0 := by
      have he : redEmbedding P lam ν (e P lam z) = redGen P lam ν (.e z) :=
        StendhalAlgebra.lift_mk _ _ _
      rw [← (realises_dotPoly p z).1, ← he, ← map_mul, ← hp, map_mul, h, zero_mul]
      rfl
    obtain ⟨b, hb, hpb⟩ := exists_eq_sum_redDot (Nat.zero_le _) (mul_mem (by
      rw [KLR.strandAlgebra]
      exact Algebra.adjoin_mono Set.subset_union_left
        (show KLR.dotPoly (extParams P lam) _ p ∈ KLR.dotAlgebra (extParams P lam) _ from by
          clear hp hπ
          induction p using MvPolynomial.induction_on with
          | C r =>
            rw [show (MvPolynomial.C r : MvPolynomial _ k) = algebraMap k _ r from rfl,
              AlgHom.commutes]
            exact Subalgebra.algebraMap_mem _ r
          | add p q hp hq => rw [map_add]; exact add_mem hp hq
          | mul_X p q hp =>
            rw [map_mul, KLR.dotPoly_X]
            exact mul_mem hp (KLR.x_mem_dotAlgebra _ _)))
      (KLR.dotAlgebra_le_strandAlgebra (extParams P lam) 0 (KLR.e_mem_dotAlgebra _ _)))
      (Ideal.Quotient.eq_zero_iff_mem.1 hπ)
    have hb0 : ∀ m, ∃ q, b m * KLR.e (extParams P lam) z.toSeq = KLR.dotPoly (extParams P lam) _
        q * KLR.e (extParams P lam) z.toSeq :=
      fun m => KLR.exists_dotPoly_mul_e (extParams P lam) (Algebra.adjoin_le (by
        rintro y (hy | ⟨j, hj, -⟩)
        · exact Algebra.subset_adjoin hy
        · simp at hj) (hb m)) _
    choose q hq using hb0
    let pos : Fin ℓ → ℕ := fun m => z.toSeq.1.idxOf (Sum.inr (m : ℕ))
    have hsplit : ∀ m : Fin ℓ, ∃ l₁ l₂, z.1 = l₁ ++ none :: l₂ ∧ pos m = l₁.length := fun m => by
      have hmem : Sum.inr (m : ℕ) ∈ colours 0 z.1 := by
        have : (Sum.inr (m : ℕ) : I ⊕ ℕ) ∈ Finsupp.toMultiset (redContent ν ℓ) := by
          simp [toMultiset_redContent, m.2]
        rw [← z.toSeq.2] at this
        exact Multiset.mem_coe.1 this
      have hlt : pos m < z.1.length := by
        have h' := List.idxOf_lt_length_of_mem hmem
        rw [length_colours] at h'
        exact h'
      refine ⟨z.1.take (pos m), z.1.drop (pos m + 1), ?_, by rw [List.length_take]; omega⟩
      have hget : z.1[pos m] = none := by
        by_contra hne
        obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 hne
        have hsp : z.1 = z.1.take (pos m) ++ some i :: z.1.drop (pos m + 1) := by
          rw [← hi, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
        have h1 : z.toSeq.1[pos m]'(by simpa [Triple.toSeq] using hlt) = Sum.inr (m : ℕ) :=
          List.getElem_idxOf _
        have h2 : z.toSeq.1 = colours 0 (z.1.take (pos m)) ++ Sum.inl i ::
            colours (redCount (z.1.take (pos m))) (z.1.drop (pos m + 1)) := by
          show colours 0 z.1 = _
          conv_lhs => rw [hsp]
          rw [colours_append, zero_add]
          rfl
        rw [List.getElem_of_eq h2, List.getElem_append_right (by simp)] at h1
        simp only [length_colours, List.length_take, Nat.min_eq_left hlt.le, Nat.sub_self] at h1
        simp at h1
      rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]
    have hlt : ∀ m, pos m < KLR.size (redContent ν ℓ) := fun m => by
      obtain ⟨l₁, l₂, hz, e⟩ := hsplit m
      rw [size_redContent, ← z.length_eq, hz, e]
      simp
    have hdot : ∀ m : Fin ℓ, redDot P lam ν m * b m * KLR.e (extParams P lam) z.toSeq =
        KLR.dotPoly (extParams P lam) _ (MvPolynomial.X ⟨pos m, hlt m⟩ * q m) * KLR.e (extParams
            P lam) z.toSeq := fun m => by
      rw [mul_assoc, hq, ← mul_assoc, (commute_redDot (m : ℕ) (KLR.dotPoly (extParams P lam) _ (q
          m))).eq,
        mul_assoc]
      have : redDot P lam ν m * KLR.e (extParams P lam) z.toSeq =
          KLR.x (extParams P lam) _ (pos m) * KLR.e (extParams P lam) z.toSeq := by
        rw [redDot, Finset.sum_mul, Finset.sum_eq_single z.toSeq]
        · rw [mul_assoc, KLR.e_mul_self]
        · intro t _ ht
          rw [mul_assoc, KLR.e_mul_of_ne _ ht, mul_zero]
        · simp
      rw [this, mul_comm (MvPolynomial.X _), map_mul, KLR.dotPoly_X, mul_assoc]
    have hpq : p = ∑ m, MvPolynomial.X ⟨pos m, hlt m⟩ * q m := by
      refine sub_eq_zero.1 (eq_zero_of_dotPoly_mul_e_eq_zero (s := z.toSeq) (P := (extParams P
          lam)) ?_)
      rw [map_sub, map_sum, sub_mul, Finset.sum_mul, ← Finset.sum_congr rfl fun m _ => hdot m,
        ← Finset.sum_mul, ← hpb, mul_assoc, KLR.e_mul_self, sub_self]
    rw [hp, hpq, map_sum, Finset.sum_mul]
    refine Finset.sum_eq_zero fun m _ => ?_
    obtain ⟨l₁, l₂, hz, hpos⟩ := hsplit m
    rw [mul_comm (MvPolynomial.X _), map_mul, dotPoly_X, mul_assoc,
      StendhalAlgebra.x_red P lam hz hpos, mul_zero]
  | succ n ih =>
    obtain ⟨a, ha, hca⟩ := exists_eq_sum_of_mem_cycleSpan
      (IsCrossingFamily.span_succ_le (isCrossingFamily P lam ν) n hc)
    rw [← mul_one c, ← StendhalAlgebra.sum_e P lam, Finset.mul_sum]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [hca, Finset.sum_mul]
    refine Finset.sum_eq_zero fun d hd => ?_
    by_cases h0 : CrossesRed n d z
    · rw [mul_assoc, cycleProd_mul_e_eq_zero n d z h0, mul_zero]
    · rw [mul_assoc, cycleProd_mul_e, ← mul_assoc, mul_e_eq_zero_step hn
        (fun c hc h => ih (by omega) hc h) a ha z (by rw [← hca, map_mul, h, zero_mul]) d
        (Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)) h0, zero_mul]

/-- The decomposition by cycle words is unique, term by term, on the cycle words that meet no two
red strands. -/
theorem mul_e_eq_zero_of_sum_cycleProd_eq_zero {n : ℕ} (hn : n < KLR.size ν + ℓ)
    (a : ℕ → StendhalAlgebra P lam ν)
    (ha : ∀ d, a d ∈ strandSpan (dotAlgebra P lam ν) (tau P lam ν) n) (z : Triple ν ℓ)
    (h : (∑ d ∈ Finset.range (n + 1), a d * cycleProd (tau P lam ν) n d) * e P lam z = 0) :
    ∀ d ≤ n, ¬CrossesRed n d z → a d * e P lam (cycleTriple n d z) = 0 := by
  have hn' : n + 1 ≤ KLR.size (redContent ν ℓ) := by rw [size_redContent]; omega
  exact mul_e_eq_zero_step hn' (fun c hc => redEmbedding_eq_zero (by omega) hc) a ha z
    (by rw [h, map_zero])

/-- The map to the corner of the extended algebra is injective. -/
theorem redEmbedding_injective : Function.Injective (redEmbedding P lam ν) :=
  (injective_iff_map_eq_zero _).2 fun c hc => redEmbedding_eq_zero le_rfl (by
    rw [size_redContent, strandSpan_eq_top fun a ha => ⟨a, ha, rfl⟩]
    trivial) hc

end Canon.Stendhal

end

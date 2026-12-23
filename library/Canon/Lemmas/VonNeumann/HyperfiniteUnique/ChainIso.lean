import Canon.Lemmas.Subfactor.StandardRep
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Defs
import Canon.Lemmas.VonNeumann.RelativeDixmier
import Canon.Lemmas.VonNeumann.UnitBall

/-!
# Extension of an isomorphism of dense chains

Let `M₁` and `M₂` be von Neumann algebras with trace vectors. An increasing sequence of
trace-preserving star-isomorphisms between finite-dimensional star-subalgebras `D₁ n ⊆ M₁` and
`D₂ n ⊆ M₂`, whose unions are dense in trace norm, extends to a star-isomorphism of `M₁` onto
`M₂`. This is the last step in the proof of Murray and von Neumann that two hyperfinite factors
of type II₁ are isomorphic.

The proof works with the graphs `G n` of the isomorphisms, which are star-algebras of pairs. An
operator `x` of `M₁` and an operator `y` of `M₂` are related when they are the limits in trace
norm of the two components of a sequence of pairs `p n ∈ G n` that is bounded in operator norm.
This relation is the graph of the isomorphism: it is closed under the algebraic operations,
because multiplication is continuous in trace norm on sets bounded in operator norm; it is
one-to-one, because the two components of a pair have the same trace norm; and it is defined
everywhere on both sides, because an operator is the limit in trace norm of its closest points
in the subalgebras, which are bounded in operator norm, and because the unit ball is complete in
trace norm.

## Main definitions

* `VonNeumannAlgebra.IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G`: `G` is an increasing sequence of star-algebras
  of pairs of an operator of `M₁` and an operator of `M₂` with equal norms and equal traces.
* `VonNeumannAlgebra.ChainRel M₁ M₂ Ξ₁ Ξ₂ G`: the relation between `M₁` and `M₂` obtained from
  `G` by passing to limits in trace norm of sequences bounded in operator norm.

## Main statements

* `VonNeumannAlgebra.IsTraceSeq.exists_tendsto_ampApply`: a sequence of `M` that is bounded in
  operator norm and Cauchy in trace norm converges in trace norm to an operator of `M`.
* `VonNeumannAlgebra.IsTraceChain.nonempty_starAlgEquiv`: a trace chain that is dense on both
  sides gives a star-isomorphism.
* `VonNeumannAlgebra.nonempty_starAlgEquiv_of_chain_of_closest`: the extension of an isomorphism
  of dense chains of finite-dimensional subalgebras with closest points of bounded norm.
-/

open Filter Topology

namespace VonNeumannAlgebra

universe u u₁ u₂

section TwoNorm

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- A sequence of `M` that is bounded in operator norm and Cauchy in trace norm converges in
trace norm to an element of `M`. -/
theorem IsTraceSeq.exists_tendsto_ampApply (hΞ : M.IsTraceSeq Ξ) {b : ℕ → H →L[ℂ] H}
    {C : ℝ} (hb : ∀ n, b n ∈ M) (hC : ∀ n, ‖b n‖ ≤ C)
    (hcau : CauchySeq fun n => ampApply Ξ (b n)) :
    ∃ y ∈ M, Tendsto (fun n => ampApply Ξ (b n)) atTop (𝓝 (ampApply Ξ y)) := by
  obtain ⟨η, hη⟩ := cauchySeq_tendsto_of_complete hcau
  have hC0 : 0 ≤ C := (norm_nonneg (b 0)).trans (hC 0)
  set c : ℝ := C + 1 with hc
  have hcpos : 0 < c := by positivity
  have hmem : (c⁻¹ : ℂ) • η ∈ ampApply Ξ '' {h : H →L[ℂ] H | h ∈ M ∧ ‖h‖ ≤ 1} := by
    refine (isClosed_image_ampApply_ball M Ξ hΞ.faithful).mem_of_tendsto
      (hη.const_smul (c⁻¹ : ℂ)) (Eventually.of_forall fun n => ?_)
    refine ⟨(c⁻¹ : ℂ) • b n, ⟨M.toStarSubalgebra.smul_mem (hb n) _, ?_⟩, ampApply_smul _ _ _⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcpos.le,
      inv_mul_le_iff₀ hcpos, mul_one]
    exact (hC n).trans (by linarith)
  obtain ⟨h, ⟨hhM, -⟩, hh⟩ := hmem
  refine ⟨(c : ℂ) • h, M.toStarSubalgebra.smul_mem hhM _, ?_⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hcpos.ne'
  rw [ampApply_smul, hh, smul_smul, mul_inv_cancel₀ hc', one_smul]
  exact hη

/-- In trace norm, the product of two convergent sequences of `M`, the first of them bounded in
operator norm, converges to the product of the limits. -/
theorem IsTraceSeq.tendsto_ampApply_mul (hΞ : M.IsTraceSeq Ξ) {a a' : ℕ → H →L[ℂ] H}
    {x x' : H →L[ℂ] H} {C : ℝ} (ha : ∀ n, a n ∈ M) (hx : x ∈ M) (hx' : x' ∈ M)
    (hC : ∀ n, ‖a n‖ ≤ C)
    (h : Tendsto (fun n => ampApply Ξ (a n)) atTop (𝓝 (ampApply Ξ x)))
    (h' : Tendsto (fun n => ampApply Ξ (a' n)) atTop (𝓝 (ampApply Ξ x'))) :
    Tendsto (fun n => ampApply Ξ (a n * a' n)) atTop (𝓝 (ampApply Ξ (x * x'))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h h' ⊢
  have hC0 : 0 ≤ C := (norm_nonneg (a 0)).trans (hC 0)
  have hlim : Tendsto (fun n => C * ‖ampApply Ξ (a' n) - ampApply Ξ x'‖ +
      ‖x'‖ * ‖ampApply Ξ (a n) - ampApply Ξ x‖) atTop (𝓝 0) := by
    simpa using (h'.const_mul C).add (h.const_mul ‖x'‖)
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  have h1 : a n * a' n - x * x' = a n * (a' n - x') + (a n - x) * x' := by noncomm_ring
  rw [← ampApply_sub, h1, ampApply_add, ← ampApply_sub, ← ampApply_sub]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_ampApply_mul_left_le Ξ _ _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))
  · exact norm_ampApply_mul_le hΞ.mul_comm (sub_mem (ha n) hx) hx'

/-- In trace norm, the adjoints of a convergent sequence of `M` converge to the adjoint of the
limit. -/
theorem IsTraceSeq.tendsto_ampApply_star (hΞ : M.IsTraceSeq Ξ) {a : ℕ → H →L[ℂ] H}
    {x : H →L[ℂ] H} (ha : ∀ n, a n ∈ M) (hx : x ∈ M)
    (h : Tendsto (fun n => ampApply Ξ (a n)) atTop (𝓝 (ampApply Ξ x))) :
    Tendsto (fun n => ampApply Ξ (star (a n))) atTop (𝓝 (ampApply Ξ (star x))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine h.congr fun n => ?_
  rw [← ampApply_sub, ← ampApply_sub, ← star_sub,
    norm_ampApply_star hΞ.mul_comm (sub_mem (ha n) hx)]

end TwoNorm

section Chain

variable {H₁ : Type u₁} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type u₂} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
variable {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
variable {Ξ₁ : lp (fun _ : ℕ => H₁) 2} {Ξ₂ : lp (fun _ : ℕ => H₂) 2}
variable {G : ℕ → StarSubalgebra ℂ ((H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂))}

/-- Two limits are equal when the sequences converging to them are at the same distances as two
sequences with a common limit. -/
private theorem eq_of_tendsto_of_norm_sub_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {u u' : ℕ → E} {v v' : ℕ → F} {e : E} {f f' : F}
    (hu : Tendsto u atTop (𝓝 e)) (hu' : Tendsto u' atTop (𝓝 e)) (hv : Tendsto v atTop (𝓝 f))
    (hv' : Tendsto v' atTop (𝓝 f')) (hd : ∀ n, ‖v n - v' n‖ = ‖u n - u' n‖) : f = f' := by
  have h1 : Tendsto (fun n => ‖u n - u' n‖) atTop (𝓝 0) := by
    simpa using (hu.sub hu').norm
  have h2 : Tendsto (fun n => ‖v n - v' n‖) atTop (𝓝 ‖f - f'‖) := (hv.sub hv').norm
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique (h2.congr hd) h1))

/-- A sequence is Cauchy when its terms are at the same distances as those of a Cauchy
sequence. -/
private theorem cauchySeq_of_norm_sub_eq {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] {u : ℕ → E} {v : ℕ → F} (hu : CauchySeq u)
    (hd : ∀ m n, ‖v m - v n‖ = ‖u m - u n‖) : CauchySeq v := by
  rw [Metric.cauchySeq_iff] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun m hm n hn => by rw [dist_eq_norm, hd, ← dist_eq_norm]; exact hN m hm n hn⟩

/-- A *trace chain* between `M₁` and `M₂`: an increasing sequence of star-algebras `G n` of pairs
`(a, b)` of an operator `a` of `M₁` and an operator `b` of `M₂` with the same norm and the same
trace. The graphs of an increasing sequence of trace-preserving star-isomorphisms between
subalgebras of `M₁` and of `M₂` form such a chain. -/
structure IsTraceChain (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂)
    (Ξ₁ : lp (fun _ : ℕ => H₁) 2) (Ξ₂ : lp (fun _ : ℕ => H₂) 2)
    (G : ℕ → StarSubalgebra ℂ ((H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂))) : Prop where
  /-- The sequence increases. -/
  mono : Monotone G
  /-- The first components lie in `M₁`. -/
  fst_mem : ∀ n, ∀ p ∈ G n, p.1 ∈ M₁
  /-- The second components lie in `M₂`. -/
  snd_mem : ∀ n, ∀ p ∈ G n, p.2 ∈ M₂
  /-- The two components have the same operator norm. -/
  norm_eq : ∀ n, ∀ p ∈ G n, ‖p.2‖ = ‖p.1‖
  /-- The two components have the same trace. -/
  vecSum_eq : ∀ n, ∀ p ∈ G n, vecSum Ξ₂ p.2 = vecSum Ξ₁ p.1

/-- The two components of a pair of a trace chain have the same trace norm. -/
theorem IsTraceChain.norm_ampApply_eq (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G) {n : ℕ}
    {p : (H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)} (hp : p ∈ G n) :
    ‖ampApply Ξ₂ p.2‖ = ‖ampApply Ξ₁ p.1‖ := by
  have h := hG.vecSum_eq n _ (mul_mem (star_mem hp) hp)
  rw [Prod.snd_mul, Prod.fst_mul, Prod.snd_star, Prod.fst_star, vecSum_star_mul_self,
    vecSum_star_mul_self] at h
  have h2 : ‖ampApply Ξ₂ p.2‖ ^ 2 = ‖ampApply Ξ₁ p.1‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h2

/-- The differences of the components of two pairs of a trace chain have the same trace
norm. -/
theorem IsTraceChain.norm_ampApply_sub_eq (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G) {m n : ℕ}
    {p q : (H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)} (hp : p ∈ G m) (hq : q ∈ G n) :
    ‖ampApply Ξ₂ p.2 - ampApply Ξ₂ q.2‖ = ‖ampApply Ξ₁ p.1 - ampApply Ξ₁ q.1‖ := by
  have h := hG.norm_ampApply_eq
    (sub_mem (hG.mono (le_max_left m n) hp) (hG.mono (le_max_right m n) hq))
  rwa [Prod.snd_sub, Prod.fst_sub, ampApply_sub, ampApply_sub] at h

/-- The relation between `M₁` and `M₂` generated by a chain `G`: `x ∈ M₁` and `y ∈ M₂` are
related when they are the limits in trace norm of the two components of a sequence of pairs
`p n ∈ G n` which is bounded in operator norm. -/
def ChainRel (M₁ : VonNeumannAlgebra H₁) (M₂ : VonNeumannAlgebra H₂)
    (Ξ₁ : lp (fun _ : ℕ => H₁) 2) (Ξ₂ : lp (fun _ : ℕ => H₂) 2)
    (G : ℕ → StarSubalgebra ℂ ((H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂))) (x : H₁ →L[ℂ] H₁)
    (y : H₂ →L[ℂ] H₂) : Prop :=
  x ∈ M₁ ∧ y ∈ M₂ ∧ ∃ (C : ℝ) (p : ℕ → (H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)),
    (∀ n, p n ∈ G n) ∧ (∀ n, ‖(p n).1‖ ≤ C) ∧
    Tendsto (fun n => ampApply Ξ₁ (p n).1) atTop (𝓝 (ampApply Ξ₁ x)) ∧
    Tendsto (fun n => ampApply Ξ₂ (p n).2) atTop (𝓝 (ampApply Ξ₂ y))

variable {x x' : H₁ →L[ℂ] H₁} {y y' : H₂ →L[ℂ] H₂}

/-- Sums of related operators are related. -/
theorem ChainRel.add (h : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y) (h' : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x' y') :
    ChainRel M₁ M₂ Ξ₁ Ξ₂ G (x + x') (y + y') := by
  obtain ⟨hx, hy, C, p, hp, hC, h1, h2⟩ := h
  obtain ⟨hx', hy', C', p', hp', hC', h1', h2'⟩ := h'
  refine ⟨add_mem hx hx', add_mem hy hy', C + C', fun n => p n + p' n,
    fun n => add_mem (hp n) (hp' n), fun n => (norm_add_le _ _).trans (add_le_add (hC n) (hC' n)),
    ?_, ?_⟩
  · simpa only [Prod.fst_add, ampApply_add] using h1.add h1'
  · simpa only [Prod.snd_add, ampApply_add] using h2.add h2'

/-- Scalar multiples of related operators are related. -/
theorem ChainRel.smul (c : ℂ) (h : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y) :
    ChainRel M₁ M₂ Ξ₁ Ξ₂ G (c • x) (c • y) := by
  obtain ⟨hx, hy, C, p, hp, hC, h1, h2⟩ := h
  refine ⟨M₁.toStarSubalgebra.smul_mem hx c, M₂.toStarSubalgebra.smul_mem hy c, ‖c‖ * C,
    fun n => c • p n, fun n => (G n).smul_mem (hp n) c, fun n => ?_, ?_, ?_⟩
  · rw [Prod.smul_fst, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg c)
  · simpa only [Prod.smul_fst, ampApply_smul] using h1.const_smul c
  · simpa only [Prod.smul_snd, ampApply_smul] using h2.const_smul c

/-- Adjoints of related operators are related. -/
theorem ChainRel.star (hΞ₁ : M₁.IsTraceSeq Ξ₁) (hΞ₂ : M₂.IsTraceSeq Ξ₂)
    (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G) (h : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y) :
    ChainRel M₁ M₂ Ξ₁ Ξ₂ G (star x) (star y) := by
  obtain ⟨hx, hy, C, p, hp, hC, h1, h2⟩ := h
  refine ⟨star_mem hx, star_mem hy, C, fun n => Star.star (p n), fun n => star_mem (hp n),
    fun n => ?_, ?_, ?_⟩
  · rw [Prod.fst_star, norm_star]
    exact hC n
  · exact hΞ₁.tendsto_ampApply_star (fun n => hG.fst_mem n _ (hp n)) hx h1
  · exact hΞ₂.tendsto_ampApply_star (fun n => hG.snd_mem n _ (hp n)) hy h2

/-- Products of related operators are related. -/
theorem ChainRel.mul (hΞ₁ : M₁.IsTraceSeq Ξ₁) (hΞ₂ : M₂.IsTraceSeq Ξ₂)
    (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G) (h : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y)
    (h' : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x' y') : ChainRel M₁ M₂ Ξ₁ Ξ₂ G (x * x') (y * y') := by
  obtain ⟨hx, hy, C, p, hp, hC, h1, h2⟩ := h
  obtain ⟨hx', hy', C', p', hp', hC', h1', h2'⟩ := h'
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨mul_mem hx hx', mul_mem hy hy', C * C', fun n => p n * p' n,
    fun n => mul_mem (hp n) (hp' n), fun n => ?_, ?_, ?_⟩
  · exact (norm_mul_le _ _).trans (mul_le_mul (hC n) (hC' n) (norm_nonneg _) hC0)
  · exact hΞ₁.tendsto_ampApply_mul (fun n => hG.fst_mem n _ (hp n)) hx hx' hC h1 h1'
  · exact hΞ₂.tendsto_ampApply_mul (fun n => hG.snd_mem n _ (hp n)) hy hy'
      (fun n => (hG.norm_eq n _ (hp n)).trans_le (hC n)) h2 h2'

/-- An operator of `M₁` is related to at most one operator of `M₂`. -/
theorem ChainRel.eq_right (hΞ₂ : M₂.IsTraceSeq Ξ₂) (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G)
    (h : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y) (h' : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y') : y = y' := by
  obtain ⟨-, hy, C, p, hp, -, h1, h2⟩ := h
  obtain ⟨-, hy', C', p', hp', -, h1', h2'⟩ := h'
  have h3 : ampApply Ξ₂ y = ampApply Ξ₂ y' :=
    eq_of_tendsto_of_norm_sub_eq h1 h1' h2 h2' fun n => hG.norm_ampApply_sub_eq (hp n) (hp' n)
  refine sub_eq_zero.mp (hΞ₂.faithful _ (sub_mem hy hy') ?_)
  rw [ampApply_sub, h3, sub_self]

/-- An operator of `M₂` is related to at most one operator of `M₁`. -/
theorem ChainRel.eq_left (hΞ₁ : M₁.IsTraceSeq Ξ₁) (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G)
    (h : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y) (h' : ChainRel M₁ M₂ Ξ₁ Ξ₂ G x' y) : x = x' := by
  obtain ⟨hx, -, C, p, hp, -, h1, h2⟩ := h
  obtain ⟨hx', -, C', p', hp', -, h1', h2'⟩ := h'
  have h3 : ampApply Ξ₁ x = ampApply Ξ₁ x' :=
    eq_of_tendsto_of_norm_sub_eq h2 h2' h1 h1'
      fun n => (hG.norm_ampApply_sub_eq (hp n) (hp' n)).symm
  refine sub_eq_zero.mp (hΞ₁.faithful _ (sub_mem hx hx') ?_)
  rw [ampApply_sub, h3, sub_self]

/-- An operator of `M₁` that is a limit in trace norm of first components of a bounded sequence
of pairs of the chain is related to an operator of `M₂`. -/
theorem IsTraceChain.exists_chainRel_right (hΞ₂ : M₂.IsTraceSeq Ξ₂)
    (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G) (hx : x ∈ M₁) {C : ℝ}
    {p : ℕ → (H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)} (hp : ∀ n, p n ∈ G n) (hC : ∀ n, ‖(p n).1‖ ≤ C)
    (h : Tendsto (fun n => ampApply Ξ₁ (p n).1) atTop (𝓝 (ampApply Ξ₁ x))) :
    ∃ y, ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y := by
  have hcau : CauchySeq fun n => ampApply Ξ₂ (p n).2 :=
    cauchySeq_of_norm_sub_eq h.cauchySeq fun m n => hG.norm_ampApply_sub_eq (hp m) (hp n)
  obtain ⟨y, hy, hlim⟩ := hΞ₂.exists_tendsto_ampApply (fun n => hG.snd_mem n _ (hp n))
    (fun n => (hG.norm_eq n _ (hp n)).trans_le (hC n)) hcau
  exact ⟨y, hx, hy, C, p, hp, hC, h, hlim⟩

/-- An operator of `M₂` that is a limit in trace norm of second components of a bounded sequence
of pairs of the chain is related to an operator of `M₁`. -/
theorem IsTraceChain.exists_chainRel_left (hΞ₁ : M₁.IsTraceSeq Ξ₁)
    (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G) (hy : y ∈ M₂) {C : ℝ}
    {p : ℕ → (H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)} (hp : ∀ n, p n ∈ G n) (hC : ∀ n, ‖(p n).2‖ ≤ C)
    (h : Tendsto (fun n => ampApply Ξ₂ (p n).2) atTop (𝓝 (ampApply Ξ₂ y))) :
    ∃ x, ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y := by
  have hC' : ∀ n, ‖(p n).1‖ ≤ C := fun n => (hG.norm_eq n _ (hp n)).symm.trans_le (hC n)
  have hcau : CauchySeq fun n => ampApply Ξ₁ (p n).1 :=
    cauchySeq_of_norm_sub_eq h.cauchySeq
      fun m n => (hG.norm_ampApply_sub_eq (hp m) (hp n)).symm
  obtain ⟨x, hx, hlim⟩ := hΞ₁.exists_tendsto_ampApply (fun n => hG.fst_mem n _ (hp n)) hC' hcau
  exact ⟨x, hx, hy, C, p, hp, hC', hlim, h⟩

/-- A trace chain both of whose sides are dense, in trace norm and with a bound on the operator
norm, gives a star-isomorphism of `M₁` onto `M₂`. -/
theorem IsTraceChain.nonempty_starAlgEquiv (hΞ₁ : M₁.IsTraceSeq Ξ₁)
    (hΞ₂ : M₂.IsTraceSeq Ξ₂) (hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G)
    (h₁ : ∀ x ∈ M₁, ∃ (C : ℝ) (p : ℕ → (H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)), (∀ n, p n ∈ G n) ∧
      (∀ n, ‖(p n).1‖ ≤ C) ∧ Tendsto (fun n => ampApply Ξ₁ (p n).1) atTop (𝓝 (ampApply Ξ₁ x)))
    (h₂ : ∀ y ∈ M₂, ∃ (C : ℝ) (p : ℕ → (H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)), (∀ n, p n ∈ G n) ∧
      (∀ n, ‖(p n).2‖ ≤ C) ∧ Tendsto (fun n => ampApply Ξ₂ (p n).2) atTop (𝓝 (ampApply Ξ₂ y))) :
    Nonempty (M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) := by
  have tot₁ : ∀ x : M₁.toStarSubalgebra, ∃ y : M₂.toStarSubalgebra,
      ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y := fun x => by
    obtain ⟨C, p, hp, hC, h⟩ := h₁ x x.2
    obtain ⟨y, hy⟩ := hG.exists_chainRel_right hΞ₂ x.2 hp hC h
    exact ⟨⟨y, hy.2.1⟩, hy⟩
  have tot₂ : ∀ y : M₂.toStarSubalgebra, ∃ x : M₁.toStarSubalgebra,
      ChainRel M₁ M₂ Ξ₁ Ξ₂ G x y := fun y => by
    obtain ⟨C, p, hp, hC, h⟩ := h₂ y y.2
    obtain ⟨x, hx⟩ := hG.exists_chainRel_left hΞ₁ y.2 hp hC h
    exact ⟨⟨x, hx.1⟩, hx⟩
  choose f hf using tot₁
  choose g hg using tot₂
  exact ⟨{ toFun := f
           invFun := g
           left_inv := fun x => Subtype.ext ((hg (f x)).eq_left hΞ₁ hG (hf x))
           right_inv := fun y => Subtype.ext ((hf (g y)).eq_right hΞ₂ hG (hg y))
           map_mul' := fun x x' =>
            Subtype.ext ((hf (x * x')).eq_right hΞ₂ hG ((hf x).mul hΞ₁ hΞ₂ hG (hf x')))
           map_add' := fun x x' => Subtype.ext ((hf (x + x')).eq_right hΞ₂ hG ((hf x).add (hf x')))
           map_star' := fun x => Subtype.ext ((hf (star x)).eq_right hΞ₂ hG ((hf x).star hΞ₁ hΞ₂ hG))
           map_smul' := fun c x => Subtype.ext ((hf (c • x)).eq_right hΞ₂ hG ((hf x).smul c)) }⟩

end Chain

section Approx

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H} {Ξ : lp (fun _ : ℕ => H) 2}

/-- Best approximations in trace norm from an increasing sequence of subalgebras whose union is
dense in trace norm converge in trace norm. -/
theorem tendsto_ampApply_of_best_approx {D : ℕ → StarSubalgebra ℂ (H →L[ℂ] H)} (hmono : Monotone D)
    {x : H →L[ℂ] H} (hdense : ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ D n, ‖ampApply Ξ (x - a)‖ < ε)
    {y : ℕ → H →L[ℂ] H}
    (hbest : ∀ n, ∀ a ∈ D n, ‖ampApply Ξ (x - y n)‖ ≤ ‖ampApply Ξ (x - a)‖) :
    Tendsto (fun n => ampApply Ξ (y n)) atTop (𝓝 (ampApply Ξ x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, a, ha, hlt⟩ := hdense ε hε
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, norm_sub_rev, ← ampApply_sub]
  exact (hbest n a (hmono hn ha)).trans_lt hlt

end Approx

section Main

variable {H₁ : Type u₁} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
variable {H₂ : Type u₂} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
variable {M₁ : VonNeumannAlgebra H₁} {M₂ : VonNeumannAlgebra H₂}
variable {Ξ₁ : lp (fun _ : ℕ => H₁) 2} {Ξ₂ : lp (fun _ : ℕ => H₂) 2}

/-- A star-isomorphism between finite-dimensional star-subalgebras of operators preserves the
operator norm. -/
theorem norm_starAlgEquiv_apply {D₁ : StarSubalgebra ℂ (H₁ →L[ℂ] H₁)}
    {D₂ : StarSubalgebra ℂ (H₂ →L[ℂ] H₂)} [FiniteDimensional ℂ D₁] [FiniteDimensional ℂ D₂]
    (φ : D₁ ≃⋆ₐ[ℂ] D₂) (a : D₁) : ‖(φ a : H₂ →L[ℂ] H₂)‖ = ‖(a : H₁ →L[ℂ] H₁)‖ := by
  have : IsClosed (D₁ : Set (H₁ →L[ℂ] H₁)) :=
    Submodule.closed_of_finiteDimensional D₁.toSubalgebra.toSubmodule
  have : IsClosed (D₂ : Set (H₂ →L[ℂ] H₂)) :=
    Submodule.closed_of_finiteDimensional D₂.toSubalgebra.toSubmodule
  exact StarAlgEquiv.norm_map φ a

/-- Extension of an isomorphism of dense chains, given closest points of bounded norm. Let
`D₁ n ⊆ M₁` and `D₂ n ⊆ M₂` be increasing sequences of finite-dimensional star-subalgebras whose
unions are dense in trace norm, in which every operator `x` of the ambient algebra has a closest
point in trace norm of operator norm at most `‖x‖`. A compatible sequence of trace-preserving
star-isomorphisms `D₁ n ≃ D₂ n` extends to a star-isomorphism of `M₁` onto `M₂`. -/
theorem nonempty_starAlgEquiv_of_chain_of_closest (hΞ₁ : M₁.IsTraceSeq Ξ₁)
    (hΞ₂ : M₂.IsTraceSeq Ξ₂) (D₁ : ℕ → StarSubalgebra ℂ (H₁ →L[ℂ] H₁))
    (D₂ : ℕ → StarSubalgebra ℂ (H₂ →L[ℂ] H₂)) (hmono₁ : Monotone D₁) (hmono₂ : Monotone D₂)
    (hfin₁ : ∀ n, FiniteDimensional ℂ (D₁ n)) (hfin₂ : ∀ n, FiniteDimensional ℂ (D₂ n))
    (hmem₁ : ∀ n, ∀ a ∈ D₁ n, a ∈ M₁) (hmem₂ : ∀ n, ∀ a ∈ D₂ n, a ∈ M₂)
    (hdense₁ : ∀ x ∈ M₁, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ D₁ n, ‖ampApply Ξ₁ (x - a)‖ < ε)
    (hdense₂ : ∀ x ∈ M₂, ∀ ε : ℝ, 0 < ε → ∃ n, ∃ a ∈ D₂ n, ‖ampApply Ξ₂ (x - a)‖ < ε)
    (hclosest₁ : ∀ n, ∀ x ∈ M₁, ∃ y ∈ D₁ n, ‖y‖ ≤ ‖x‖ ∧
      ∀ a ∈ D₁ n, ‖ampApply Ξ₁ (x - y)‖ ≤ ‖ampApply Ξ₁ (x - a)‖)
    (hclosest₂ : ∀ n, ∀ x ∈ M₂, ∃ y ∈ D₂ n, ‖y‖ ≤ ‖x‖ ∧
      ∀ a ∈ D₂ n, ‖ampApply Ξ₂ (x - y)‖ ≤ ‖ampApply Ξ₂ (x - a)‖)
    (φ : ∀ n, D₁ n ≃⋆ₐ[ℂ] D₂ n)
    (hcompat : ∀ n (a : D₁ n),
      (φ (n + 1) ⟨a, hmono₁ n.le_succ a.2⟩ : H₂ →L[ℂ] H₂) = φ n a)
    (htr : ∀ n (a : D₁ n), vecSum Ξ₂ (φ n a : H₂ →L[ℂ] H₂) = vecSum Ξ₁ (a : H₁ →L[ℂ] H₁)) :
    Nonempty (M₁.toStarSubalgebra ≃⋆ₐ[ℂ] M₂.toStarSubalgebra) := by
  let G : ℕ → StarSubalgebra ℂ ((H₁ →L[ℂ] H₁) × (H₂ →L[ℂ] H₂)) := fun n =>
    ((D₁ n).subtype.prod ((D₂ n).subtype.comp (φ n : D₁ n →⋆ₐ[ℂ] D₂ n))).range
  have hGmem : ∀ n (a : D₁ n), ((a : H₁ →L[ℂ] H₁), (φ n a : H₂ →L[ℂ] H₂)) ∈ G n :=
    fun n a => ⟨a, rfl⟩
  have hG : IsTraceChain M₁ M₂ Ξ₁ Ξ₂ G :=
    { mono := monotone_nat_of_le_succ fun n => by
        rintro _ ⟨a, rfl⟩
        exact ⟨⟨a, hmono₁ n.le_succ a.2⟩, Prod.ext rfl (hcompat n a)⟩
      fst_mem := by
        rintro n _ ⟨a, rfl⟩
        exact hmem₁ n _ a.2
      snd_mem := by
        rintro n _ ⟨a, rfl⟩
        exact hmem₂ n _ (φ n a).2
      norm_eq := by
        rintro n _ ⟨a, rfl⟩
        have := hfin₁ n
        have := hfin₂ n
        exact norm_starAlgEquiv_apply (φ n) a
      vecSum_eq := by
        rintro n _ ⟨a, rfl⟩
        exact htr n a }
  refine hG.nonempty_starAlgEquiv hΞ₁ hΞ₂ (fun x hx => ?_) (fun y hy => ?_)
  · choose a ha hnorm hbest using fun n => hclosest₁ n x hx
    exact ⟨‖x‖, fun n => (a n, φ n ⟨a n, ha n⟩), fun n => hGmem n ⟨a n, ha n⟩, hnorm,
      tendsto_ampApply_of_best_approx hmono₁ (hdense₁ x hx) hbest⟩
  · choose b hb hnorm hbest using fun n => hclosest₂ n y hy
    refine ⟨‖y‖, fun n => (((φ n).symm ⟨b n, hb n⟩ : D₁ n), b n), fun n => ?_, hnorm,
      tendsto_ampApply_of_best_approx hmono₂ (hdense₂ y hy) hbest⟩
    have h := hGmem n ((φ n).symm ⟨b n, hb n⟩)
    rwa [StarAlgEquiv.apply_symm_apply] at h

end Main

end VonNeumannAlgebra

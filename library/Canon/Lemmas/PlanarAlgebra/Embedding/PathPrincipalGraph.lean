/-
Subfactor planar algebras whose principal graph is the one-sided infinite path.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.PrincipalGraphShape
import Canon.PrincipalGraph.Dynkin

/-!
# When the principal graph is the one-sided infinite path

Suppose that in every algebra `P (+, n)` of a subfactor planar algebra an element `f n` absorbs
all others up to a number `ε x`, that the ideal of the Jones projection is the kernel of `ε`, and
that `ε` does not change under adding a strand.  Then `f n` is the only minimal projection
outside the ideal, so the principal graph has one vertex in every depth and is the one-sided
infinite path, pointed at its end.

## Main results

* `PlanarEmbedding.Absorbing.eq_of_minimal`: the minimal projection outside the ideal is unique.
* `PlanarEmbedding.Absorbing.isomorphic_dynkinAInfty`: the principal graph is the path.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar SubfactorCalculus Module

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable (O : Operations P)

/-- In each `P (+, n)` an element `f n` absorbs the others up to the numbers `ε n`, which vanish
exactly on the ideal of the Jones projection and do not change under adding a strand. -/
structure Absorbing (f : ∀ n, P (false, n)) (ε : ∀ n, P (false, n) →ₗ[ℂ] ℂ) : Prop where
  eps_self : ∀ n, ε n (f n) = 1
  self_mul : ∀ n x, O.mul (f n) x = ε n x • f n
  mul_self' : ∀ n x, O.mul x (f n) = ε n x • f n
  mem_ideal : ∀ n x, x ∈ O.basicIdeal n ↔ ε n x = 0
  eps_incl : ∀ n x, ε (n + 1) (O.incl x) = ε n x

namespace Absorbing

variable {O} {δ : ℝ} (h : IsSubfactor O δ)
variable {f : ∀ n, P (false, n)} {ε : ∀ n, P (false, n) →ₗ[ℂ] ℂ} (A : Absorbing O f ε) {n : ℕ}

include A

/-- The absorbing element is not zero. -/
theorem ne_zero (n : ℕ) : f n ≠ 0 := fun e => by
  have := A.eps_self n
  rw [e, map_zero] at this
  exact zero_ne_one this

/-- The absorbing element is idempotent. -/
theorem mul_idem (n : ℕ) : O.mul (f n) (f n) = f n := by
  rw [A.self_mul, A.eps_self, one_smul]

include h

/-- The absorbing element is self-adjoint. -/
theorem star_self (n : ℕ) : O.star (f n) = f n := by
  set F := boxEquiv h n (f n)
  set c := ε n (O.star (f n))
  have e1 : star F * F = c • F := by
    rw [← boxEquiv_star, ← boxEquiv_mul, A.mul_self', map_smul]
  have hF : F ≠ 0 := (boxEquiv h n).map_ne_zero_iff.2 (A.ne_zero n)
  have hne : star F * F ≠ 0 := fun e => by
    obtain ⟨r, hr, hr'⟩ := (EndBox.isPosTrace (K := subfactorCalculus h) n).pos F hF
    rw [e, map_zero] at hr'
    exact hr.ne' (by exact_mod_cast hr'.symm)
  have hc : c ≠ 0 := fun hc => hne (by rw [e1, hc, zero_smul])
  have e2 : star F * F = starRingEnd ℂ c • star F := by
    have := congrArg star e1
    rwa [star_mul, star_star, star_smul, Complex.star_def] at this
  have hcc : starRingEnd ℂ c ≠ 0 := by simpa using hc
  have e3 : star F = (c / starRingEnd ℂ c) • F := by
    rw [div_eq_inv_mul, mul_smul, ← e1, e2, smul_smul, inv_mul_cancel₀ hcc, one_smul]
  have e4 : O.star (f n) = (c / starRingEnd ℂ c) • f n := (boxEquiv h n).injective (by
    rw [boxEquiv_star, map_smul]
    exact e3)
  have e5 : c = c / starRingEnd ℂ c := by
    conv_lhs => rw [show c = ε n (O.star (f n)) from rfl, e4, map_smul, A.eps_self, smul_eq_mul,
      mul_one]
  have e6 : starRingEnd ℂ c = 1 := by
    have := congrArg (· * starRingEnd ℂ c) e5
    simp only [div_mul_cancel₀ _ hcc] at this
    exact mul_left_cancel₀ hc (this.trans (mul_one c).symm)
  have e7 : c = 1 := by
    have := congrArg (starRingEnd ℂ) e6
    rwa [Complex.conj_conj, map_one] at this
  rw [e4, e6, e7, div_one, one_smul]

/-- The numbers of a product are the products of the numbers. -/
theorem eps_mul (x y : P (false, n)) : ε n (O.mul x y) = ε n x * ε n y := by
  refine smul_left_injective ℂ ((boxEquiv h n).map_ne_zero_iff.2 (A.ne_zero n)) ?_
  show ε n (O.mul x y) • boxEquiv h n (f n) = (ε n x * ε n y) • boxEquiv h n (f n)
  rw [← map_smul, ← A.self_mul, boxEquiv_mul, boxEquiv_mul, ← mul_assoc, ← boxEquiv_mul,
    A.self_mul, map_smul, smul_mul_assoc, ← boxEquiv_mul, A.self_mul, map_smul, smul_smul]

/-- A projection outside the kernel has number one. -/
theorem eps_eq_one {p : P (false, n)} (hp : O.IsProjection p) (hne : ε n p ≠ 0) : ε n p = 1 := by
  have := A.eps_mul h p p
  rw [hp.2] at this
  exact (mul_eq_left₀ hne).1 this.symm

/-- The absorbing element is a minimal projection outside the ideal. -/
theorem minimal (n : ℕ) : O.IsMinimalProjection (f n) ∧ f n ∉ O.basicIdeal n := by
  refine ⟨⟨⟨A.star_self h n, A.mul_idem n⟩, A.ne_zero n, fun q hq e => ?_⟩, fun e => ?_⟩
  · rw [A.self_mul] at e
    rcases eq_or_ne (ε n q) 0 with h0 | h0
    · exact Or.inl (by rw [← e, h0, zero_smul])
    · exact Or.inr (by rw [← e, A.eps_eq_one h hq h0, one_smul])
  · have := (A.mem_ideal n _).1 e
    rw [A.eps_self] at this
    exact one_ne_zero this

/-- There is no other minimal projection outside the ideal. -/
theorem eq_of_minimal {p : P (false, n)} (hp : O.IsMinimalProjection p)
    (hI : p ∉ O.basicIdeal n) : p = f n := by
  have he : O.mul p (f n) = f n := by
    rw [A.mul_self', A.eps_eq_one h hp.1 fun e => hI ((A.mem_ideal n p).2 e), one_smul]
  exact ((hp.2.2 _ (A.minimal h n).1.1 he).resolve_left (A.ne_zero n)).symm

/-- One edge joins neighbouring depths. -/
theorem edgeDim_eq_one (n : ℕ) : O.edgeDim (f n) (f (n + 1)) = 1 := by
  have key : ∀ x, O.mul (O.mul (f (n + 1)) x) (O.incl (f n)) = ε (n + 1) x • f (n + 1) := by
    intro x
    refine (boxEquiv h (n + 1)).injective ?_
    rw [boxEquiv_mul, A.self_mul, map_smul, smul_mul_assoc, ← boxEquiv_mul, A.self_mul,
      A.eps_incl, A.eps_self, one_smul]
  have hspan : Submodule.span ℂ {z | ∃ x, O.mul (O.mul (f (n + 1)) x) (O.incl (f n)) = z} =
      Submodule.span ℂ {f (n + 1)} := by
    refine le_antisymm (Submodule.span_le.2 ?_)
      (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨f (n + 1), ?_⟩))
    · rintro _ ⟨x, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨ε (n + 1) x, (key x).symm⟩
    · rw [key, A.eps_self, one_smul]
  rw [Operations.edgeDim, hspan, finrank_span_singleton (A.ne_zero (n + 1))]

/-- The representative of a vertex is the absorbing element of its depth. -/
theorem rep_eq (v : O.GraphVertex) : Operations.GraphVertex.rep v = f v.1 :=
  A.eq_of_minimal h v.2.out.2.1 v.2.out.2.2

/-- The depth identifies the vertices with the natural numbers. -/
theorem depth_bijective : Function.Bijective fun v : O.GraphVertex => v.1 := by
  refine ⟨?_, fun n => ⟨O.vertexMk (f n) (A.minimal h n), rfl⟩⟩
  rintro ⟨n, a⟩ ⟨m, b⟩ (rfl : n = m)
  refine congrArg (Sigma.mk n) ?_
  induction a using Quot.ind with
  | mk p =>
    induction b using Quot.ind with
    | mk q =>
      obtain ⟨p, hp⟩ := p
      obtain ⟨q, hq⟩ := q
      obtain rfl := A.eq_of_minimal h hp.1 hp.2
      obtain rfl := A.eq_of_minimal h hq.1 hq.2
      rfl

/-- The edges going up join each depth to the next once. -/
theorem upEdges_eq (v w : O.GraphVertex) :
    O.upEdges v w = if w.1 = v.1 + 1 then 1 else 0 := by
  have hv := A.rep_eq h v
  have hw := A.rep_eq h w
  obtain ⟨n, a⟩ := v
  obtain ⟨m, b⟩ := w
  unfold Operations.upEdges
  by_cases hm : m = n + 1
  · subst hm
    rw [dif_pos rfl, if_pos rfl]
    rw [hv]
    show O.edgeDim _ (Operations.GraphVertex.rep ⟨n + 1, b⟩) = 1
    rw [hw]
    exact A.edgeDim_eq_one h n
  · rw [dif_neg hm, if_neg hm]

/-- **The principal graph is the one-sided infinite path**, pointed at its end. -/
theorem isomorphic_dynkinAInfty :
    PointedGraph.Isomorphic
      ⟨(Operations.principalGraph h).1.adj, (Operations.principalGraph h).1.adj_comm,
        (Operations.principalGraph h).2⟩ PointedGraph.dynkinAInfty := by
  refine ⟨Equiv.ofBijective _ (A.depth_bijective h), rfl, fun v w => ?_⟩
  show SimpleGraph.adjMatrix ℕ _ v.1 w.1 = O.upEdges v w + O.upEdges w v
  rw [A.upEdges_eq h, A.upEdges_eq h, SimpleGraph.adjMatrix_apply]
  simp only [SimpleGraph.fromRel_adj]
  split_ifs <;> omega

end Absorbing

end PlanarEmbedding

end

/-
Chains that become zero in a quotient by groups.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.NerveCells

/-!
# Chains that become zero in a quotient

Let an oriented simplicial set be covered by simplicial sets with actions of groups `G i`.  In
characteristic zero, a cell becomes zero in the quotient only if an element of its stabiliser does
not act on it by the sign of the orientation.

## Main results

* `StatementNotions.OpenModuli.OrientedSimplicialSet.Cover.exists_chainRep_ne_of_support`: the same
  for chains whose simplices are moved away by all elements outside a finite subgroup.
* `StatementNotions.OpenModuli.OrientedSimplicialSet.Cover.exists_chainRep_ne`: cells of nerves.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedSimplicialSet

attribute [local instance] permuteSimplices

variable {K : Type u} [Field K]

/-- The group permutes the basis of nondegenerate simplices. -/
theorem chainRep_chainBasis {G : Type*} [Group G] (T : Action SSet.{u} G) (g : G)
    (s : Σ n : ℕ, T.V.nonDegenerate n) :
    chainRep T K g (chainBasis K T.V s) = chainBasis K T.V (g • s) := by
  rw [chainBasis_apply, chainBasis_apply, chainRep_chain]
  rfl

variable {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {χ : ∀ i, G i → ℤ}
  {W : OrientedSimplicialSet.{u}} [CharZero K]

/-- A chain that is not zero and becomes zero in the quotient is not changed by the signs of the
orientation only, if a finite subgroup contains all elements that send one of its simplices to
another one. -/
theorem Cover.exists_chainRep_ne_of_support {T : ∀ i, Action SSet.{u} (G i)} (c : Cover χ T W)
    (d : ℤ) {i : I} {H : Subgroup (G i)} [Finite H] {x : (ofSSet (T i).V).Chains K 0} (hx : x ≠ 0)
    (hH : ∀ (g : G i) s, (chainBasis K (T i).V).repr x s ≠ 0 →
      (chainBasis K (T i).V).repr x (g • s) ≠ 0 → g ∈ H) (h0 : c.chains K d i x = 0) :
    ∃ g ∈ H, chainRep (T i) K g x ≠ (((d * χ i g).negOnePow : ℤ) : K) • x := by
  classical
  by_contra! h
  let β := chainBasis K (T i).V
  let e (g : G i) : K := (((d * χ i g).negOnePow : ℤ) : K)
  obtain ⟨s, hs⟩ : ∃ s, β.repr x s ≠ 0 := by
    by_contra! h
    exact hx (β.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  have hβ : ∀ (g : G i) t, chainRep (T i) K g (β t) = (1 : K) • β (g • t) :=
    fun g t => (chainRep_chainBasis (T i) g t).trans (one_smul _ _).symm
  have hcoeff : ∀ g ∈ H, β.repr x s = e g * β.repr x (g • s) := fun g hg => by
    have h' := repr_apply_smul (fun g t => ⟨1, hβ g t⟩) (hβ g s) x
    rw [h g hg, LinearEquiv.map_smul, one_mul] at h'
    exact h'.symm
  have hmul : ∀ g g' : G i, e (g * g') = e g * e g' := fun g g' => by
    have h₁ := c.proj_act (g * g') s.2.1
    rw [act_mul, c.proj_act, c.proj_act, turn_turn] at h₁
    have h₂ := congrArg (W.turn (χ i (g * g'))) h₁
    rw [turn_turn, turn_turn, turn_of_even (k := χ i (g * g') + χ i (g * g')) ⟨_, rfl⟩] at h₂
    obtain ⟨k, hk, hk'⟩ := c.exists_act s.2.1 s.2.1 _ h₂.symm
    have hks : k • s = s := Sigma.ext rfl (heq_of_eq (Subtype.ext hk))
    have h₃ := hcoeff k (hH k s hs (by rwa [hks]))
    rw [hks, eq_comm, mul_eq_right₀ hs] at h₃
    have h₄ : Even (d * χ i k) := by
      rw [← Int.negOnePow_eq_one_iff, ← Units.val_inj, ← Int.cast_inj (α := K)]
      exact h₃.trans (by simp)
    have h₅ : (d * χ i (g * g')).negOnePow = (d * χ i g + d * χ i g').negOnePow := by
      rw [Int.negOnePow_eq_iff]
      obtain ⟨a, ha⟩ := h₄
      obtain ⟨b, hb⟩ := hk'
      refine ⟨d * b - a - d * χ i g - d * χ i g', ?_⟩
      linear_combination d * hb - ha
    simp only [e]
    rw [h₅, Int.negOnePow_add, Units.val_mul, Int.cast_mul]
  have hfin : ∀ t, ((fun g : G i => g • s) ⁻¹' {t}).Finite := fun t => by
    by_cases h : ∃ g₀ : G i, g₀ • s = t
    · obtain ⟨g₀, rfl⟩ := h
      refine ((Set.toFinite (H : Set (G i))).image (g₀ * ·)).subset
        fun g hg => ⟨g₀⁻¹ * g, hH _ s hs ?_, mul_inv_cancel_left _ _⟩
      rwa [mul_smul, show g • s = g₀ • s from hg, inv_smul_smul]
    · exact Set.finite_empty.subset fun g hg => h ⟨g, hg⟩
  let F := β.constr K fun t => ∑ g ∈ (hfin t).toFinset, e g
  have hF : ∀ (g : G i) v, F (chainRep (T i) K g v) = e g • F v := fun g v => by
    refine LinearMap.congr_fun (f := F ∘ₗ chainRep (T i) K g) (g := e g • F)
      (β.ext fun t => ?_) v
    rw [LinearMap.comp_apply, LinearMap.smul_apply, hβ, one_smul, β.constr_basis, β.constr_basis,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_nbij' (g⁻¹ * ·) (g * ·) (fun a ha => ?_) (fun a ha => ?_)
      (fun a _ => mul_inv_cancel_left g a) (fun a _ => inv_mul_cancel_left g a) fun a _ => ?_
    · rw [Set.Finite.mem_toFinset] at ha ⊢
      exact (mul_smul _ _ _).trans (inv_smul_eq_iff.2 ha)
    · rw [Set.Finite.mem_toFinset] at ha ⊢
      exact (mul_smul _ _ _).trans (congrArg (g • ·) ha)
    · rw [← hmul, mul_inv_cancel_left]
  have hFx : F x = ((∑ t ∈ (β.repr x).support, (hfin t).toFinset.card : ℕ) : K) * β.repr x s := by
    rw [β.constr_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [smul_eq_mul, Finset.mul_sum, ← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun g hg => ?_
    obtain rfl : g • s = t := (hfin t).mem_toFinset.1 hg
    rw [hcoeff g (hH g s hs (Finsupp.mem_support_iff.1 ht)), mul_comm]
  obtain ⟨F', hF'⟩ := c.exists_descend (K := K) (d := d) (M := K) (Function.update 0 i F)
    fun j g v => by
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        exact hF g v
      · rw [Function.update_of_ne hj]
        simp
  have h1 := hF' i x
  rw [h0, map_zero, Function.update_self, hFx, eq_comm, mul_eq_zero, Nat.cast_eq_zero,
    Finset.sum_eq_zero_iff] at h1
  exact Finset.card_ne_zero_of_mem ((hfin s).mem_toFinset.2 (one_smul _ s)) (h1.resolve_right hs s
    (Finsupp.mem_support_iff.2 hs))

variable {P : I → Type u} [∀ i, PartialOrder (P i)] [∀ i, MulAction (G i) (P i)]
  {hG : ∀ i (g : G i), Monotone fun x : P i => g • x}

/-- **A cell that becomes zero in the quotient** has an element in its stabiliser that does not act
on it by the sign of the orientation. -/
theorem Cover.exists_chainRep_ne (c : Cover χ (fun i => nerveAction (hG i)) W) (d : ℤ) {i : I}
    {b : P i} [Finite (MulAction.stabilizer (G i) b)] {y : List (P i) →₀ K}
    {x : (ofSSet (nerve (P i))).Chains K 0} (hx : x ≠ 0) (hxy : toLists K x = listCone K b y)
    (h0 : c.chains K d i x = 0) : ∃ g : G i, g • b = b ∧
      chainRep (nerveAction (hG i)) K g x ≠ (((d * χ i g).negOnePow : ℤ) : K) • x := by
  have hb : ∀ s, (chainBasis K (nerve (P i))).repr x s ≠ 0 → s.2.1.obj 0 = b := fun s hs => by
    by_contra hne
    rw [← toLists_vertices, hxy, vertices, List.ofFn_succ] at hs
    exact hs (listCone_cons_of_ne (Ne.symm hne) _ _)
  refine c.exists_chainRep_ne_of_support d (H := MulAction.stabilizer (G i) b) hx
    (fun g s hs hgs => ?_) h0
  exact (congrArg (g • ·) (hb s hs).symm).trans (hb _ hgs)

end StatementNotions.OpenModuli.OrientedSimplicialSet

end

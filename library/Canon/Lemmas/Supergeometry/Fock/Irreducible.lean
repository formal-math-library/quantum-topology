import Canon.Lemmas.Supergeometry.Fock.Duality
import Canon.Lemmas.Supergeometry.Fock.Universal

/-!
# Fock spaces are irreducible

## Main results

* `Fock.Pieces.eq_top_of_act`: a subspace of a Fock space that is preserved by the ends is trivial.
-/

open Module Function

noncomputable section

universe u

namespace Fock

/-- A subspace of the exterior algebra that is preserved by contractions contains the unit. -/
theorem one_mem_of_contract {X : Type*} [InvolutiveNeg X] [Finite X]
    {N : Submodule ℝ (ExteriorAlgebra ℝ (Chain X))} (hN : N ≠ ⊥)
    (h : ∀ x, ∀ z ∈ N, contract (Chain.coeff x) z ∈ N) : 1 ∈ N := by
  have := Fintype.ofFinite X
  suffices ∀ (L : List X), ∀ z ∈ N, z ≠ 0 → (∀ x ∉ L, contract (Chain.coeff x) z = 0) → 1 ∈ N by
    obtain ⟨z, hz, hz'⟩ := N.exists_mem_ne_zero_of_ne_bot hN
    exact this Finset.univ.toList z hz hz' fun x hx => (hx (by simp)).elim
  intro L
  induction L with
  | nil =>
    intro z hz hz' h₀
    have e := eq_smul_one_of_contract fun x => h₀ x List.not_mem_nil
    have hc : ExteriorAlgebra.algebraMapInv z ≠ 0 := fun hc => hz' (by rw [e, hc, zero_smul])
    exact (N.smul_mem_iff hc).1 (e ▸ hz)
  | cons x L ih =>
    intro z hz hz' h₀
    by_cases hx : contract (Chain.coeff x) z = 0
    · refine ih z hz hz' fun y hy => ?_
      by_cases e : y = x
      · rw [e, hx]
      · exact h₀ y (by simp [e, hy])
    · refine ih _ (h x z hz) hx fun y hy => ?_
      by_cases e : y = x
      · rw [e, CliffordAlgebra.contractLeft_contractLeft]
      · rw [CliffordAlgebra.contractLeft_comm, h₀ y (by simp [e, hy]), map_zero, neg_zero]

namespace Pieces

variable (A : Pieces.{u})

/-- The coefficients of the pieces without ends are a basis of the functionals that vanish at all
ends. -/
theorem exists_basis_vanishing : ∃ (k : ℕ) (ξ : Fin k → A.Piece)
    (b : Basis (Fin k) ℝ (vanishing A.piece)), ∀ f i, b.repr f i = f.1 (.of (ξ i)) := by
  obtain ⟨L, hL⟩ := A.exists_isClosedPieces
  obtain ⟨R, h₁, h₂, h₃⟩ := exists_representatives A.Piece
  classical
  let M := R.filter (· ∈ L)
  have hM : M.Pairwise fun x y => x ≠ y ∧ x ≠ -y := h₁.filter _
  have hM' (i) : M.get i ∈ L := of_decide_eq_true (List.mem_filter.1 (M.get_mem i)).2
  have key (i j) : Chain.coeff (M.get i) (.of (M.get j)) = if i = j then 1 else 0 := by
    rcases lt_trichotomy i j with h | rfl | h
    · obtain ⟨h₄, h₅⟩ := List.pairwise_iff_get.1 hM i j h
      rw [if_neg h.ne, Chain.coeff_of_ne h₄ h₅]
    · rw [if_pos rfl, Chain.coeff_of_self ((hL _).1 (hM' i)).1]
    · obtain ⟨h₄, h₅⟩ := List.pairwise_iff_get.1 hM j i h
      rw [if_neg h.ne', Chain.coeff_comm, Chain.coeff_of_ne h₄ h₅]
  let e : vanishing A.piece →ₗ[ℝ] Fin M.length → ℝ :=
    LinearMap.pi fun i => LinearMap.applyₗ (.of (M.get i)) ∘ₗ (vanishing A.piece).subtype
  have he (f i) : e f i = f.1 (.of (M.get i)) := rfl
  have he' : Bijective e := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext (Chain.hom_ext fun x => ?_),
      fun c => ⟨⟨∑ i, c i • Chain.coeff (M.get i), sum_mem fun i _ => Submodule.smul_mem _ _
        (hL.coeff_mem_vanishing A.isEnds.map_neg (hM' i))⟩, funext fun j => ?_⟩⟩
    · have h₄ {x} (hx : x ∈ R) (hx' : x ∈ L) : f.1 (.of x) = 0 := by
        obtain ⟨i, rfl⟩ := List.get_of_mem (List.mem_filter.2 ⟨hx, decide_eq_true hx'⟩ : x ∈ M)
        exact congrFun hf i
      by_cases hx : x = -x
      · rw [Chain.of_eq_zero hx, map_zero, map_zero]
      by_cases hx' : ∃ e, A.piece e = x
      · obtain ⟨e, rfl⟩ := hx'
        exact f.2 e
      have hx'' (e) (he : A.piece e = -x) : False :=
        hx' ⟨-e, by rw [A.isEnds.map_neg, he, neg_neg]⟩
      rcases (h₃ x).resolve_left hx with h | h
      · exact h₄ h ((hL x).2 ⟨hx, not_exists.1 hx'⟩)
      · have h₅ := h₄ h ((hL _).2 ⟨fun e => hx (neg_injective e), hx''⟩)
        rwa [Chain.of_neg, map_neg, neg_eq_zero] at h₅
    · simp only [he, LinearMap.sum_apply, LinearMap.smul_apply, key, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact ⟨M.length, M.get, .ofEquivFun (.ofBijective e he'), fun f i => rfl⟩

variable {A} in
/-- A subspace of the Fock space that is preserved by the ends is trivial. -/
theorem eq_top_of_act {N : Submodule ℝ A.Space} (hN : N ≠ ⊥)
    (h : ∀ e, ∀ z ∈ N, A.isEnds.act (.of e) z ∈ N) : N = ⊤ := by
  obtain ⟨k, ξ, b, hb⟩ := A.exists_basis_vanishing
  let J := integral (pairs b ξ)
  have hJ (w) : w - volume (pairs b ξ) * J w ∈ relations (functionals (vanishing A.piece)) :=
    (isDual_pairs hb).sub_volume_mul_mem (fun p hp y => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact (Submodule.Quotient.mk_eq_zero _).1 (mk_contract (b i).2 y)) w
  have hJ' (f w) : contract f (J w) = (-1 : ℝ) ^ k • J (contract f w) := by
    have h₁ := integral_op (L := pairs b ξ) (q := (0, f)) (fun p _ => map_zero p.2) w
    rw [op_zero_left, op_zero_left, map_neg, smul_neg, neg_inj, pairs, List.length_ofFn] at h₁
    change _ = (-1 : ℝ) ^ k • integral (pairs b ξ) (contract f w)
    rw [pairs, h₁, smul_smul, ← pow_add, Even.neg_one_pow ⟨k, rfl⟩, one_smul]
    rfl
  have key := one_mem_of_contract (N := (N.comap A.toSpace).map J) ?_ ?_
  · obtain ⟨w, hw, hw'⟩ := key
    refine A.isEnds.eq_top_of_act hb ?_ fun u z hz => ?_
    · have h₁ := hJ w
      rw [hw', mul_one, volume_pairs] at h₁
      exact (congrArg (· ∈ N) ((Submodule.Quotient.eq _).2 h₁)).mp hw
    · exact Chain.apply_mem (LinearMap.applyₗ z ∘ₗ A.isEnds.action) (fun e => h e z hz) u
  · obtain ⟨z, hz, hz'⟩ := N.exists_mem_ne_zero_of_ne_bot hN
    obtain ⟨w, rfl⟩ := A.toSpace_surjective z
    refine (Submodule.ne_bot_iff _).2 ⟨J w, ⟨w, hz, rfl⟩, fun h₀ => hz' ?_⟩
    have h₁ := hJ w
    rw [h₀, mul_zero, sub_zero] at h₁
    exact (Submodule.Quotient.mk_eq_zero _).2 h₁
  · rintro x _ ⟨w, hw, rfl⟩
    rw [hJ']
    refine Submodule.smul_mem _ _ ⟨_, ?_, rfl⟩
    change A.toSpace (contract (Chain.coeff x) w) ∈ N
    by_cases hx : ∃ e, A.piece e = x
    · obtain ⟨e, rfl⟩ := hx
      obtain ⟨e', he, hs⟩ := A.isEnds.exists_other e
      have h₁ := sub_mem (h e' _ hw) (h e _ hw)
      have h₂ : op (A.isEnds.pair (.of e')) w - op (A.isEnds.pair (.of e)) w =
          (2 * A.sign e) • contract (Chain.coeff (A.piece e)) w := by
        rw [A.isEnds.pair_of, A.isEnds.pair_of, he, hs, op_apply, op_apply, map_smul, map_smul,
          LinearMap.smul_apply, LinearMap.smul_apply]
        module
      refine (N.smul_mem_iff (mul_ne_zero two_ne_zero (A.isEnds.ne_zero e))).1 ?_
      rw [← map_smul, ← h₂, map_sub]
      exact h₁
    · refine (congrArg (· ∈ N) (mk_contract (fun e => Chain.coeff_of_ne (fun h => hx ⟨e, h.symm⟩)
        fun h => hx ⟨-e, (A.isEnds.map_neg e).trans h.symm⟩) w)).mpr (zero_mem N)

end Pieces

end Fock

end

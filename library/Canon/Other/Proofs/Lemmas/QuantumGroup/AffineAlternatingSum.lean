import Canon.Other.Proofs.Lemmas.QuantumGroup.AffineWeylFundamentalDomain
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylCharacterExpansion

/-!
# Alternating sums over the affine Weyl group

For a combination `∑ n κ • χ(κ)` of Weyl characters the alternating sum of the multiplicities
`n (w · c)` over the affine Weyl group vanishes as soon as the combination is a product of an
invariant element of the group ring with a combination of characters `χ(m)` whose `m + ρ` are fixed
by odd elements of the group.

## Main results

* `Canon.CartanDatum.IsFiniteType.affineAlternatingSum_eq_zero_of_sum`
* `Canon.CartanDatum.IsFiniteType.affineAlternatingSum_single`
-/

noncomputable section

open Finsupp

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {l : ℕ}

omit [Fintype I] in
/-- An affine map of the weights is its linear part followed by a translation. -/
lemma affineEquiv_apply_eq (g : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)) (x : I → ℤ) : g x = g.linear x + g 0 := by
  simpa using g.map_vadd 0 x

/-- Only finitely many elements of the affine Weyl group move a weight into a given finite set. -/
lemma IsFiniteType.finite_setOf_affine_apply_mem (h : D.IsFiniteType) (x : I → ℤ)
    {S : Set (I → ℤ)} (hS : S.Finite) :
    {w : D.affineWeylGroup l | w.1 x ∈ S}.Finite := by
  have := h.finite_weightLattice_weylGroup
  let e : D.affineWeylGroup l → D.weightLattice.weylGroup × (I → ℤ) :=
    fun w => (⟨w.1.linear, ((D.mem_affineWeylGroup_iff).1 w.2).1⟩, w.1 x)
  refine Set.Finite.of_finite_image (f := e) (((Set.finite_univ).prod hS).subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨trivial, hw⟩
  · intro v _ w _ hvw
    obtain ⟨hl, hx⟩ := Prod.ext_iff.1 hvw
    have hl' : v.1.linear = w.1.linear := congrArg Subtype.val hl
    have h0 : v.1 0 = w.1 0 := by
      have : v.1 x = w.1 x := hx
      rwa [affineEquiv_apply_eq v.1 x, affineEquiv_apply_eq w.1 x, hl', add_right_inj] at this
    exact Subtype.ext (AffineEquiv.ext fun y => by
      rw [affineEquiv_apply_eq v.1 y, affineEquiv_apply_eq w.1 y, hl', h0])

/-- An affine map whose linear part is a Weyl reflection and which fixes a weight on one of the
hyperplanes of the affine Weyl group. -/
lemma exists_affine_fixing_odd {v : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hv : v ∈ D.weightLattice.weylGroup)
    {i : I} {k : ℤ} {ν : I → ℤ} (hν : v ν i = k * (D.translationMultiple l i : ℤ)) :
    ∃ g ∈ D.affineWeylGroup l, (LinearEquiv.det g.linear : ℤ) = -1 ∧ g ν = ν := by
  set s := D.affineSimpleReflection i (k * (D.translationMultiple l i : ℤ)) with hs
  have hv' := D.toAffineEquiv_mem_affineWeylGroup (l := l) hv
  refine ⟨v.toAffineEquiv⁻¹ * s * v.toAffineEquiv,
    mul_mem (mul_mem (inv_mem hv') (Subgroup.subset_closure ⟨(i, k), rfl⟩)) hv', ?_, ?_⟩
  · have : (v.toAffineEquiv⁻¹ * s * v.toAffineEquiv).linear =
        v⁻¹ * D.weightLattice.reflection i * v := by
      rw [← affineSimpleReflection_linear D i (k * (D.translationMultiple l i : ℤ))]
      rfl
    rw [this, map_mul, map_mul, map_inv, mul_right_comm, inv_mul_cancel, one_mul,
      det_weightLattice_reflection]
  · show v.symm (s (v ν)) = ν
    rw [hs, affineSimpleReflection_apply, hν, sub_self, zero_smul, sub_zero,
      LinearEquiv.symm_apply_apply]

omit [Fintype I] in
/-- An element of the group ring fixed by the simple reflections has invariant coefficients. -/
lemma coeff_apply_of_invariant {f : AddMonoidAlgebra ℤ (I → ℤ)}
    (hf : ∀ i, weightTransport (D.weightLattice.reflection i) f = f)
    {g : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hg : g ∈ D.weightLattice.weylGroup) (μ : I → ℤ) :
    f.coeff (g μ) = f.coeff μ := by
  induction hg using Subgroup.closure_induction generalizing μ with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    conv_lhs => rw [← hf i]
    exact coeff_weightTransport _ f μ
  | one => rfl
  | mul a b _ _ ha hb => rw [LinearEquiv.mul_apply, ha, hb]
  | inv a _ ha =>
    rw [← ha (a⁻¹ μ), ← LinearEquiv.mul_apply, mul_inv_cancel]
    rfl

variable (D) in
/-- The alternating sum of the coefficients of `x` over the orbit of `μ` under the affine Weyl
group. -/
def affinePairing (l : ℕ) (μ : I → ℤ) (x : AddMonoidAlgebra ℤ (I → ℤ)) : ℤ :=
  ∑ᶠ w : D.affineWeylGroup l, (LinearEquiv.det w.1.linear : ℤ) * x.coeff (w.1 μ)

variable (D) in
/-- The alternating sum `∑ w, det w * n (w · c)` over the affine Weyl group, for multiplicities
`n` and the dot action `w · c = w (c + ρ) - ρ`. -/
def affineAlternatingSum (l : ℕ) (c : I → ℤ) (n : (I → ℤ) →₀ ℤ) : ℤ :=
  ∑ᶠ w : D.affineWeylGroup l,
    (LinearEquiv.det w.1.linear : ℤ) * n (w.1 (c + D.weylVector) - D.weylVector)

/-- The alternating sum has finitely many non-zero terms. -/
lemma IsFiniteType.finite_support_affineAlternatingSum (h : D.IsFiniteType) (c : I → ℤ)
    (n : (I → ℤ) →₀ ℤ) :
    (Function.support fun w : D.affineWeylGroup l =>
      (LinearEquiv.det w.1.linear : ℤ) * n (w.1 (c + D.weylVector) - D.weylVector)).Finite := by
  refine (h.finite_setOf_affine_apply_mem (c + D.weylVector)
    ((n.support.finite_toSet).image (· + D.weylVector))).subset fun w hw => ?_
  exact ⟨w.1 (c + D.weylVector) - D.weylVector,
    mem_support_iff.2 (right_ne_zero_of_mul hw), sub_add_cancel _ _⟩

/-- The pairing with an alternating sum times an invariant element vanishes at a weight fixed by
an odd element of the affine Weyl group. -/
theorem IsFiniteType.affinePairing_alternatingSum_mul_eq_zero (h : D.IsFiniteType)
    {f : AddMonoidAlgebra ℤ (I → ℤ)}
    (hf : ∀ i, weightTransport (D.weightLattice.reflection i) f = f) (μ : I → ℤ) {ν : I → ℤ}
    {g : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)} (hg : g ∈ D.affineWeylGroup l)
    (hdet : (LinearEquiv.det g.linear : ℤ) = -1) (hfix : g ν = ν) :
    D.affinePairing l μ (D.alternatingSum ν * f) = 0 := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  set Q : ℤ := ∑ᶠ u : D.affineWeylGroup l,
    (LinearEquiv.det u.1.linear : ℤ) * f.coeff (u.1 μ - ν) with hQ
  have hcoeff : ∀ x, (D.alternatingSum ν * f).coeff x = ∑ v : D.weightLattice.weylGroup,
      (LinearEquiv.det v.1 : ℤ) * f.coeff (x - v.1 ν) := fun x => by
    rw [alternatingSum, finsum_eq_sum_of_fintype, Finset.sum_mul, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
  have hfin : ∀ v : D.weightLattice.weylGroup,
      (Function.support fun u : D.affineWeylGroup l => (LinearEquiv.det u.1.linear : ℤ) *
        ((LinearEquiv.det v.1 : ℤ) * f.coeff (u.1 μ - v.1 ν))).Finite := fun v => by
    refine (h.finite_setOf_affine_apply_mem μ
      ((f.coeff.support.finite_toSet).image (· + v.1 ν))).subset fun u hu => ?_
    exact ⟨u.1 μ - v.1 ν, mem_support_iff.2 (right_ne_zero_of_mul (right_ne_zero_of_mul hu)),
      sub_add_cancel _ _⟩
  -- each element of the Weyl group contributes the sum at the identity
  have hone : ∀ v : D.weightLattice.weylGroup,
      ∑ᶠ u : D.affineWeylGroup l, (LinearEquiv.det u.1.linear : ℤ) *
        ((LinearEquiv.det v.1 : ℤ) * f.coeff (u.1 μ - v.1 ν)) = Q := fun v => by
    refine finsum_eq_of_bijective
      (((⟨_, D.toAffineEquiv_mem_affineWeylGroup (l := l) v.2⟩ : D.affineWeylGroup l))⁻¹ * ·)
      (Group.mulLeft_bijective _) fun u => ?_
    change _ = (LinearEquiv.det (v.1.toAffineEquiv⁻¹ * u.1).linear : ℤ) *
      f.coeff (v.1.symm (u.1 μ) - ν)
    rw [show v.1.symm (u.1 μ) - ν = v.1.symm (u.1 μ - v.1 ν) by simp,
      ← coeff_apply_of_invariant hf v.2 (v.1.symm (u.1 μ - v.1 ν)),
      LinearEquiv.apply_symm_apply, show (v.1.toAffineEquiv⁻¹ * u.1).linear = v.1⁻¹ * u.1.linear
        from rfl, map_mul, map_inv, Int.units_inv_eq_self, Units.val_mul]
    ring
  -- the odd element negates the sum at the identity
  have hzero : Q = 0 := by
    have hneg : Q = -Q := by
      conv_lhs => rw [hQ]
      rw [← finsum_neg_distrib]
      refine finsum_eq_of_bijective ((⟨g, hg⟩ : D.affineWeylGroup l) * ·)
        (Group.mulLeft_bijective _) fun u => ?_
      change _ = -((LinearEquiv.det (g * u.1).linear : ℤ) * f.coeff (g (u.1 μ) - ν))
      have hlin : g (u.1 μ) - ν = g.linear (u.1 μ - ν) := by
        conv_lhs => rw [← hfix]
        rw [affineEquiv_apply_eq g (u.1 μ), affineEquiv_apply_eq g ν, map_sub]
        abel
      rw [hlin, coeff_apply_of_invariant hf ((D.mem_affineWeylGroup_iff).1 hg).1,
        show (g * u.1).linear = g.linear * u.1.linear from rfl, map_mul, Units.val_mul, hdet]
      ring
    omega
  rw [affinePairing]
  simp only [hcoeff, Finset.mul_sum]
  rw [finsum_sum_comm _ _ fun v _ => hfin v, Finset.sum_eq_zero fun v _ => (hone v).trans hzero]

/-- The order of the Weyl group times the alternating sum of multiplicities is the pairing of the
combination of characters times the Weyl denominator. -/
theorem IsFiniteType.card_mul_affineAlternatingSum (h : D.IsFiniteType) {n : (I → ℤ) →₀ ℤ}
    (hn : ∀ κ ∈ n.support, D.weightLattice.IsDominant κ) (c : I → ℤ) :
    (Nat.card D.weightLattice.weylGroup : ℤ) * D.affineAlternatingSum l c n =
      D.affinePairing l (c + D.weylVector)
        ((n.sum fun κ a => a • D.weylCharacter κ) * D.alternatingSum D.weylVector) := by
  classical
  have := h.finite_weightLattice_weylGroup
  cases nonempty_fintype D.weightLattice.weylGroup
  set x := (n.sum fun κ a => a • D.weylCharacter κ) * D.alternatingSum D.weylVector with hx
  set μ := c + D.weylVector with hμ
  have hanti : ∀ i ν, x.coeff (D.weightLattice.reflection i ν) = -x.coeff ν := by
    refine coeff_reflection_of_weightTransport fun i => ?_
    rw [hx, map_mul, h.weightTransport_reflection_alternatingSum, map_finsuppSum, mul_neg,
      Finsupp.sum_congr (g2 := fun κ a => a • D.weylCharacter κ) fun κ hκ => by
        rw [map_zsmul, ((h.weylCharacter_spec (hn κ hκ)).weightTransport_eq i)]]
  set F : D.affineWeylGroup l → ℤ := fun w =>
    if ∀ i, 0 < w.1 μ i then (LinearEquiv.det w.1.linear : ℤ) * x.coeff (w.1 μ) else 0 with hF
  have hterm : D.affineAlternatingSum l c n = ∑ᶠ w, F w := by
    refine finsum_congr fun w => ?_
    simp only [hF, ← hμ]
    split_ifs with hp
    · rw [← h.coeff_sum_weylCharacter_mul hn (ν := w.1 μ - D.weylVector) fun i => ?_,
        sub_add_cancel, hx]
      have := hp i
      show 0 ≤ (w.1 μ - D.weylVector) i
      simp only [Pi.sub_apply, weylVector]
      omega
    · rw [mul_eq_zero]
      refine Or.inr (notMem_support_iff.1 fun hmem => hp fun i => ?_)
      have : 0 ≤ (w.1 μ - D.weylVector) i := hn _ hmem i
      simp only [Pi.sub_apply, weylVector] at this
      omega
  have hsupp : (Function.support fun w : D.affineWeylGroup l =>
      (LinearEquiv.det w.1.linear : ℤ) * x.coeff (w.1 μ)).Finite :=
    (h.finite_setOf_affine_apply_mem μ x.coeff.support.finite_toSet).subset fun w hw =>
      mem_support_iff.2 (right_ne_zero_of_mul hw)
  let emb : D.weightLattice.weylGroup → D.affineWeylGroup l := fun v =>
    ⟨v.1.toAffineEquiv, D.toAffineEquiv_mem_affineWeylGroup v.2⟩
  have hmove : ∀ (v : D.weightLattice.weylGroup) w,
      (LinearEquiv.det (emb v * w).1.linear : ℤ) * x.coeff ((emb v * w).1 μ) =
        (LinearEquiv.det w.1.linear : ℤ) * x.coeff (w.1 μ) := fun v w => by
    change (LinearEquiv.det (v.1.toAffineEquiv * w.1).linear : ℤ) * x.coeff (v.1 (w.1 μ)) = _
    rw [show (v.1.toAffineEquiv * w.1).linear = v.1 * w.1.linear from rfl, map_mul, Units.val_mul,
      coeff_apply_of_antisymmetric hanti v.2]
    calc (LinearEquiv.det v.1 : ℤ) * (LinearEquiv.det w.1.linear : ℤ) *
          ((LinearEquiv.det v.1 : ℤ) * x.coeff (w.1 μ))
        = ((LinearEquiv.det v.1 * LinearEquiv.det v.1 : ℤˣ) : ℤ) *
            ((LinearEquiv.det w.1.linear : ℤ) * x.coeff (w.1 μ)) := by push_cast; ring
      _ = _ := by rw [Int.units_mul_self, Units.val_one, one_mul]
  -- exactly one translate of a weight off the walls is strictly dominant
  have hsplit : ∀ w : D.affineWeylGroup l,
      (LinearEquiv.det w.1.linear : ℤ) * x.coeff (w.1 μ) =
        ∑ v : D.weightLattice.weylGroup, F (emb v * w) := fun w => by
    by_cases h0 : x.coeff (w.1 μ) = 0
    · rw [h0, mul_zero, Finset.sum_eq_zero fun v _ => ?_]
      simp only [hF]
      rw [hmove, h0, mul_zero, ite_self]
    · obtain ⟨v₀, hv₀, hdom⟩ := h.exists_apply_dominant (w.1 μ)
      have hpos : ∀ i, 0 < v₀ (w.1 μ) i := fun i => (hdom i).lt_of_ne fun e => by
        have e' := hanti i (v₀ (w.1 μ))
        rw [RootDatum.reflection_apply, show D.weightLattice.coroot i (v₀ (w.1 μ)) = 0 from e.symm,
          zero_smul, sub_zero, coeff_apply_of_antisymmetric hanti hv₀] at e'
        exact h0 ((mul_eq_zero.1 (by linarith)).resolve_left (Units.ne_zero _))
      rw [Finset.sum_eq_single (⟨v₀, hv₀⟩ : D.weightLattice.weylGroup) (fun v _ hne => ?_)
        (fun hn' => absurd (Finset.mem_univ _) hn')]
      · simp only [hF]
        rw [if_pos (show ∀ i, 0 < (emb ⟨v₀, hv₀⟩ * w).1 μ i from hpos), hmove]
      · simp only [hF]
        refine if_neg fun hv => hne (Subtype.ext ?_)
        have := h.eq_one_of_apply_pos (mul_mem v.2 (inv_mem hv₀)) hpos (by
          intro i
          rw [LinearEquiv.mul_apply, ← LinearEquiv.mul_apply v₀⁻¹, inv_mul_cancel]
          exact hv i)
        exact mul_inv_eq_one.1 this
  have hFfin : ∀ v : D.weightLattice.weylGroup,
      (Function.support fun w => F (emb v * w)).Finite := fun v => by
    refine hsupp.subset fun w hw => ?_
    simp only [Function.mem_support, hF, ne_eq, ite_eq_right_iff, not_forall] at hw
    obtain ⟨-, hw⟩ := hw
    rwa [hmove] at hw
  rw [hterm, affinePairing, finsum_congr hsplit, finsum_sum_comm _ _ fun v _ => hFfin v,
    Finset.sum_congr rfl fun v _ =>
      finsum_eq_of_bijective (g := F) (emb v * ·) (Group.mulLeft_bijective _) fun _ => rfl,
    Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- The alternating sum of the multiplicities of Weyl characters in `(∑ b κ • χ(κ)) f`, for
invariant `f`, vanishes when every `κ + ρ` with `b κ ≠ 0` is fixed by an odd element of the affine
Weyl group. -/
theorem IsFiniteType.affineAlternatingSum_eq_zero_of_sum (h : D.IsFiniteType) {n b : (I → ℤ) →₀ ℤ}
    (hn : ∀ κ ∈ n.support, D.weightLattice.IsDominant κ)
    (hb : ∀ κ ∈ b.support, D.weightLattice.IsDominant κ ∧ ∃ g ∈ D.affineWeylGroup l,
      (LinearEquiv.det g.linear : ℤ) = -1 ∧ g (κ + D.weylVector) = κ + D.weylVector)
    {f : AddMonoidAlgebra ℤ (I → ℤ)}
    (hf : ∀ i, weightTransport (D.weightLattice.reflection i) f = f)
    (e : (n.sum fun κ a => a • D.weylCharacter κ) = (b.sum fun κ a => a • D.weylCharacter κ) * f)
    (c : I → ℤ) : D.affineAlternatingSum l c n = 0 := by
  have := h.finite_weightLattice_weylGroup
  have hcard := h.card_mul_affineAlternatingSum (l := l) hn c
  have hsum : (b.sum fun κ a => a • D.weylCharacter κ) * f * D.alternatingSum D.weylVector =
      ∑ κ ∈ b.support, b κ • (D.alternatingSum (κ + D.weylVector) * f) := by
    rw [mul_right_comm, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun κ hκ => by
      rw [smul_mul_assoc, smul_mul_assoc, (h.weylCharacter_spec (hb κ hκ).1).2.2]
  have hfin : ∀ x : AddMonoidAlgebra ℤ (I → ℤ), (Function.support fun w : D.affineWeylGroup l =>
      (LinearEquiv.det w.1.linear : ℤ) * x.coeff (w.1 (c + D.weylVector))).Finite := fun x =>
    (h.finite_setOf_affine_apply_mem _ x.coeff.support.finite_toSet).subset fun w hw =>
      mem_support_iff.2 (right_ne_zero_of_mul hw)
  rw [e, hsum] at hcard
  refine (mul_eq_zero.1 (hcard.trans ?_)).resolve_left (Int.natCast_ne_zero.2 Nat.card_pos.ne')
  simp only [affinePairing, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_smul_apply, Finset.mul_sum]
  rw [finsum_sum_comm _ _ fun κ _ => (hfin (b κ • (D.alternatingSum (κ + D.weylVector) * f))).subset
    fun w hw => by simpa only [Function.mem_support, AddMonoidAlgebra.coeff_smul_apply] using hw]
  refine Finset.sum_eq_zero fun κ hκ => ?_
  obtain ⟨-, g, hg, hdet, hfix⟩ := hb κ hκ
  have hzero := h.affinePairing_alternatingSum_mul_eq_zero hf (c + D.weylVector) hg hdet hfix
  rw [affinePairing] at hzero
  simp only [smul_eq_mul, mul_left_comm _ (b κ)]
  rw [← mul_finsum' _ _ (hfin _), hzero, mul_zero]

/-- Inside the walls the alternating sum of a single Weyl character is the delta function. -/
theorem IsFiniteType.affineAlternatingSum_single [DecidableEq (I → ℤ)] (h : D.IsFiniteType)
    {a c : I → ℤ} (ha : ∀ i, 0 < (a + D.weylVector) i) (hc : ∀ i, 0 < (c + D.weylVector) i)
    (hab : ∀ w ∈ D.weightLattice.weylGroup, ∀ i,
      |w (a + D.weylVector) i| < D.translationMultiple l i)
    (hcb : ∀ w ∈ D.weightLattice.weylGroup, ∀ i,
      |w (c + D.weylVector) i| < D.translationMultiple l i) :
    D.affineAlternatingSum l c (Finsupp.single a 1) = if c = a then 1 else 0 := by
  rw [affineAlternatingSum, finsum_eq_single _ (1 : D.affineWeylGroup l) fun w hw => ?_]
  · simp only [Subgroup.coe_one, AffineEquiv.coe_one, id, add_sub_cancel_right,
      show ((1 : (I → ℤ) ≃ᵃ[ℤ] (I → ℤ)).linear) = 1 from rfl, map_one, Units.val_one, one_mul,
      Finsupp.single_apply, eq_comm (a := a)]
  · rw [Finsupp.single_eq_of_ne, mul_zero]
    intro e
    exact hw (Subtype.ext (h.eq_one_of_mem_affineWeylGroup_of_abs_lt hc ha hcb hab w.2
      (sub_eq_iff_eq_add.1 e)))

end Canon.CartanDatum

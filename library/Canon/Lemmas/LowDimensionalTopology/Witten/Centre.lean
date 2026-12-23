/-
The centre of a simply connected compact form counted by the special vertices.
-/
import Canon.Lemmas.KTheory.FHT.FactorDecomposition
import Canon.Lemmas.Lie.CompactStrata.AlcoveSystem
import Canon.Lemmas.Lie.CompactStrata.Normalizer
import Canon.Lemmas.Lie.CompactStrata.Surjective
import Canon.Lemmas.RootSystem.SmallRank

/-!
# The centre of a simply connected compact form

A point of the maximal torus is central exactly when all simple roots are integral at it.  The
Weyl group fixes such a point modulo the coroot lattice, so the centre is in bijection with the
points of the closed alcove at which the simple roots are integral.  In a simple factor these are
the origin and the vertices of the simple roots whose coefficient in the highest root is one.

## Main results

* `LowDimensionalTopology.Witten.natCard_center`: the order of the centre.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup NormedSpace
open KTheory KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

namespace LowDimensionalTopology.Witten

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  {K : Subgroup (Matrix.unitaryGroup n ℂ)} {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L}
  {ι : Type*} [Fintype ι] {B : LieAlgebra.Basis ι H} {τ : L →ₛₗ[starRingEnd ℂ] L}
  (hF : LieStrata.IsCompactFrame (matrixSubmonoid K) φ B τ)

include hF in
/-- A torus point is an element of the group. -/
theorem exists_coe_eq_torusPoint (x : ι → ℝ) :
    ∃ g : K, g.1.1 = LieStrata.torusPoint B φ x := by
  obtain ⟨g, hg, h⟩ := Submonoid.mem_map.1 (hF.torusPoint_mem x)
  exact ⟨⟨g, hg⟩, h⟩

/-- An element is central when its matrix commutes with those of all elements. -/
theorem mem_center_iff_commute {g : K} :
    g ∈ Subgroup.center K ↔ ∀ k : K, Commute g.1.1 k.1.1 := by
  refine Subgroup.mem_center_iff.trans (forall_congr' fun k => ?_)
  exact ⟨fun h => (congrArg (fun a : K => a.1.1) h).symm,
    fun h => Subtype.ext (Subtype.ext h.eq.symm)⟩

variable [IsKilling ℂ L] [FiniteDimensional ℂ L] [DecidableEq ι]

include hF in
/-- **Central torus points**: a point of the maximal torus is central exactly when the simple
roots are integral at it. -/
theorem mem_center_iff_forall_simple {g : K} {x : ι → ℝ}
    (hg : g.1.1 = LieStrata.torusPoint B φ x) :
    g ∈ Subgroup.center K ↔ ∀ i, ∃ k : ℤ, LieStrata.rootForm B (Pi.single i 1) x = k := by
  rw [mem_center_iff_commute, hg]
  constructor
  · intro hc i
    have hfix : ∀ y, τ y = y → Commute (LieStrata.torusPoint B φ x) (φ y) := fun y hy => by
      have hX : ∀ t : ℝ, Commute (LieStrata.torusPoint B φ x) (exp (t • φ y)) := fun t => by
        obtain ⟨k, hk, h⟩ := Submonoid.mem_map.1 ((hF.mem_lieAlgebra _).2 ⟨y, hy, rfl⟩ t)
        have h' := hc ⟨k, hk⟩
        rwa [show ((⟨k, hk⟩ : K).1.1) = exp (t • φ y) from h] at h'
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (φ y) 0).const_mul
        (LieStrata.torusPoint B φ x)
      have h2 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (φ y) 0).mul_const
        (LieStrata.torusPoint B φ x)
      rw [show (fun t : ℝ => LieStrata.torusPoint B φ x * exp (t • φ y)) =
        fun t => exp (t • φ y) * LieStrata.torusPoint B φ x from funext fun t => (hX t).eq] at h1
      show _ * _ = _ * _
      simpa using h1.unique h2
    set u := B.e i with hu
    have h1 : τ ((1 / 2 : ℂ) • (u + τ u)) = (1 / 2 : ℂ) • (u + τ u) := by
      rw [LinearMap.map_smulₛₗ, map_add, hF.conj_conj, add_comm, map_div₀, map_one, map_ofNat]
    have h2 : τ ((Complex.I / 2) • (τ u - u)) = (Complex.I / 2) • (τ u - u) := by
      rw [LinearMap.map_smulₛₗ, map_sub, hF.conj_conj, map_div₀, Complex.conj_I, map_ofNat,
        neg_div, neg_smul, ← smul_neg, neg_sub]
    have hue : u = (1 / 2 : ℂ) • (u + τ u) + Complex.I • ((Complex.I / 2) • (τ u - u)) := by
      rw [smul_smul, ← mul_div_assoc, Complex.I_mul_I]
      module
    have hcu : Commute (LieStrata.torusPoint B φ x) (φ u) := by
      rw [hue, map_add, map_smul φ Complex.I]
      exact (hfix _ h1).add_right ((hfix _ h2).smul_right _)
    have h3 := hF.torusPoint_mul_map (B.e_mem_weightSpace i) x
    rw [← hu, hcu.eq] at h3
    have hne : φ u * LieStrata.torusPoint B φ x ≠ 0 := fun h0 => by
      have h4 := congrArg (fun M => M * (LieStrata.torusPoint B φ x).adjugate) h0
      simp only [mul_assoc, hF.mul_adjugate (hF.torusPoint_mem x), mul_one, zero_mul] at h4
      exact (B.sl2 i).e_ne_zero (hF.isCompactForm.injective (h4.trans (map_zero φ).symm))
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1
      (smul_left_injective ℂ hne (h3.symm.trans (one_smul ℂ _).symm))
    refine ⟨k, ?_⟩
    have h5 : (LieStrata.rootForm B (Pi.single i 1) x : ℂ) = k :=
      mul_left_cancel₀ Complex.two_pi_I_ne_zero (by rw [hk]; ring)
    exact_mod_cast h5
  · intro hx k
    choose m hm using hx
    have hall : ∀ y, Commute (LieStrata.torusPoint B φ x) (φ y) := fun y => by
      have hy : y ∈ ⨆ β, B.weightSpace β := B.iSup_weightSpace ▸ Submodule.mem_top
      induction hy using Submodule.iSup_induction' with
      | mem β y hy =>
        refine hF.commute_torusPoint_map hy ⟨∑ i, β i * m i, ?_⟩
        push_cast
        simp only [← hm, LieStrata.rootForm_apply, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Pi.single_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      | zero => simp
      | add a b _ _ ha hb => rw [map_add]; exact ha.add_right hb
    obtain ⟨y, -, hy⟩ := hF.exists_exp_eq
      (show k.1.1 ∈ matrixSubmonoid K from Submonoid.mem_map.2 ⟨k.1, k.2, rfl⟩)
    rw [← hy]
    exact (hall y).exp_right

include hF in
/-- A central element is a torus point of the closed alcove with integral simple roots. -/
theorem exists_mem_alcove_of_mem_center {g : K} (hg : g ∈ Subgroup.center K) :
    ∃ x ∈ hF.alcoveSystem.alcove, g.1.1 = LieStrata.torusPoint B φ x := by
  have hcomm : ∀ k ∈ matrixSubmonoid K, k * g.1.1 * k.adjugate = g.1.1 := fun k hk => by
    obtain ⟨k', hk', rfl⟩ := Submonoid.mem_map.1 hk
    have h : g.1.1 * k'.1 = k'.1 * g.1.1 := (mem_center_iff_commute.1 hg ⟨k', hk'⟩).eq
    show k'.1 * g.1.1 * k'.1.adjugate = g.1.1
    rw [← h]
    exact (mul_assoc _ _ _).trans
      ((congrArg (g.1.1 * ·) (hF.mul_adjugate hk)).trans (mul_one _))
  obtain ⟨k, hk, z, hz⟩ := hF.exists_conj_torusPoint
    (show g.1.1 ∈ matrixSubmonoid K from Submonoid.mem_map.2 ⟨g.1, g.2, rfl⟩)
  have hz' : LieStrata.torusPoint B φ z = g.1.1 := by
    have h := congrArg (fun M => k.adjugate * M * k) (hz.trans (hcomm k hk).symm)
    simpa only [← mul_assoc, hF.adjugate_mul hk, one_mul, mul_assoc _ k.adjugate k, mul_one]
      using h
  obtain ⟨A, hA, m, hm, hmem⟩ := hF.alcoveSystem.exists_mem_alcove z
  obtain ⟨k', hk', hkA⟩ := hA
  refine ⟨A z - m, hmem, ?_⟩
  have h := hF.conj_torusPoint hk' hkA z
  rw [hz', hcomm k' hk'] at h
  have h' := hF.torusPoint_add (A z - m) m
  rw [sub_add_cancel, (hF.torusPoint_eq_one_iff m).2 hm, mul_one] at h'
  exact h.trans h'

variable [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L]
  {b : (rootSystem H).Base} {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
  {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

omit hF in
/-- A tuple of nonnegative integers whose highest root value is at most one is zero or a unit at
a coefficient one. -/
theorem exists_option_eq {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable) {c : I → ℤ} (hc : 0 ≤ c)
    (hle : ∑ i, C.highestRoot i * c i ≤ 1) :
    ∃ o : Option {i // C.highestRoot i = 1}, ∀ i,
      c i = if o.map Subtype.val = some i then 1 else 0 := by
  have hθ : ∀ i, 1 ≤ C.highestRoot i := fun i => by
    simpa using (hC.isGreatest_highestRoot hI).2 (C.single_mem_roots i) i
  have hterm : ∀ i, c i ≤ C.highestRoot i * c i := fun i => le_mul_of_one_le_left (hc i) (hθ i)
  have hnn : ∀ i ∈ Finset.univ, (0 : ℤ) ≤ C.highestRoot i * c i := fun i _ =>
    (hc i).trans (hterm i)
  by_cases h0 : c = 0
  · exact ⟨none, fun i => by simp [h0]⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    have hi1 : 1 ≤ c i := lt_of_le_of_ne (hc i) (Ne.symm hi)
    have hsi : C.highestRoot i * c i ≤ 1 :=
      (Finset.single_le_sum hnn (Finset.mem_univ i)).trans hle
    have hθi : C.highestRoot i = 1 :=
      le_antisymm (le_trans (le_mul_of_one_le_right (zero_le_one.trans (hθ i)) hi1) hsi) (hθ i)
    refine ⟨some ⟨i, hθi⟩, fun l => ?_⟩
    by_cases hl : i = l
    · subst hl
      simp only [Option.map_some, if_true]
      exact le_antisymm ((hterm i).trans hsi) hi1
    · simp only [Option.map_some, Option.some.injEq, hl, if_false]
      have h2 := Finset.add_le_sum hnn (Finset.mem_univ i) (Finset.mem_univ l) hl
      linarith [hterm i, hterm l, show 0 ≤ c l from hc l]

/-- **The order of the centre** of a simply connected compact form: the product over its simple
factors of one more than the number of the coefficients one of the highest root. -/
theorem natCard_center (hG : IsSimplyConnectedCompactForm (matrixSubmonoid K) φ)
    (h : IsAdaptedDecomposition K φ H b C e) :
    Finite (Subgroup.center K) ∧
      Nat.card (Subgroup.center K) = ∏ j, (1 + {i | (C j).highestRoot i = 1}.ncard) := by
  classical
  obtain ⟨B, τ, hF, -, hsame, hother⟩ := h.exists_isCompactFrame hG
  set S := hF.alcoveSystem
  have hsimple : ∀ (x : (Σ j, I j) → ℝ) j i,
      S.simple ⟨j, i⟩ x = ∑ i', x ⟨j, i'⟩ * ((C j).cartan i' i : ℝ) := fun x j i => by
    show LieStrata.rootForm B (Pi.single ⟨j, i⟩ 1) x = _
    rw [LieStrata.rootForm_apply]
    refine (Fintype.sum_of_injective (Sigma.mk j) sigma_mk_injective _ _ (fun y hy => ?_)
      fun i' => ?_).symm
    · obtain ⟨j', i'⟩ := y
      have hne : j ≠ j' := fun h' => hy ⟨h'.symm ▸ i', by subst h'; rfl⟩
      simp [Pi.single_apply, hother _ _ _ _ hne]
    · simp [Pi.single_apply, hsame]
  have hhigh : ∀ (x : (Σ j, I j) → ℝ) j,
      ∑ i, x ⟨j, i⟩ * ((C j).toWeight (C j).highestRoot i : ℝ) =
        ∑ i, ((C j).highestRoot i : ℝ) * S.simple ⟨j, i⟩ x := fun x j => by
    simp only [hsimple, CartanDatum.toWeight_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
  let T := ∀ j, Option {i : I j // (C j).highestRoot i = 1}
  let c : T → (Σ j, I j) → ℝ := fun o p =>
    if (o p.1).map Subtype.val = some p.2 then 1 else 0
  have hx : ∀ o : T, ∃ (g : Subgroup.center K) (x : (Σ j, I j) → ℝ),
      x ∈ S.alcove ∧ (∀ p, S.simple p x = c o p) ∧ g.1.1.1 = LieStrata.torusPoint B φ x := by
    intro o
    obtain ⟨x, hx⟩ := S.exists_simple_eq (c o)
    obtain ⟨g, hg⟩ := exists_coe_eq_torusPoint hF x
    have hc : g ∈ Subgroup.center K := (mem_center_iff_forall_simple hF hg).2 fun p =>
      ⟨if (o p.1).map Subtype.val = some p.2 then 1 else 0, by
        rw [show LieStrata.rootForm B (Pi.single p 1) x = c o p from hx p]
        push_cast
        rfl⟩
    refine ⟨⟨g, hc⟩, x, (mem_alcove_iff_of_cartan hF h.isFiniteType h.isIndecomposable hsame
      hother).2 ⟨fun j i => ?_, fun j => ?_⟩, hx, hg⟩
    · rw [← hsimple, hx]
      simp only [c]
      split_ifs <;> norm_num
    · rw [hhigh]
      simp only [hx]
      show ∑ i, ((C j).highestRoot i : ℝ) *
        (if (o j).map Subtype.val = some i then 1 else 0) ≤ 1
      obtain ⟨_ | ⟨i₀, hi₀⟩, hoj⟩ : ∃ a, o j = a := ⟨_, rfl⟩ <;> rw [hoj]
      · simp
      · rw [Finset.sum_eq_single i₀ (fun i _ hne => by simp [hne.symm]) (by simp)]
        simp [hi₀]
  choose f x hxA hxc hfx using hx
  have hf : Function.Bijective f := by
    refine ⟨fun o o' hoo => ?_, fun ⟨g, hg⟩ => ?_⟩
    · have heq : LieStrata.torusPoint B φ (x o) = LieStrata.torusPoint B φ (x o') := by
        rw [← hfx, ← hfx, hoo]
      have hint : LieStrata.IsIntegral (x o - x o') := by
        refine (hF.torusPoint_eq_one_iff _).1 ?_
        have h1 := hF.torusPoint_add (x o') (-x o')
        rw [add_neg_cancel, LieStrata.IsCompactFrame.torusPoint_zero] at h1
        rw [sub_eq_add_neg, hF.torusPoint_add, heq, ← h1]
      have hxx : x o = x o' :=
        S.eq_of_mem_alcove (one_mem S.weyl) (hxA o) (hxA o') (by simpa using hint)
      funext j
      refine Option.map_injective Subtype.val_injective (Option.ext fun i => ?_)
      have h1 : c o ⟨j, i⟩ = c o' ⟨j, i⟩ := by rw [← hxc, ← hxc, hxx]
      simp only [c] at h1
      by_cases ha : (o j).map Subtype.val = some i <;>
        by_cases hb : (o' j).map Subtype.val = some i <;> simp_all
    · obtain ⟨y, hy, hgy⟩ := exists_mem_alcove_of_mem_center hF hg
      choose k hk using (mem_center_iff_forall_simple hF hgy).1 hg
      have hk' : ∀ p, S.simple p y = k p := hk
      obtain ⟨hy0, hy1⟩ := (mem_alcove_iff_of_cartan hF h.isFiniteType h.isIndecomposable hsame
        hother).1 hy
      have ho : ∀ j, ∃ o : Option {i : I j // (C j).highestRoot i = 1}, ∀ i,
          k ⟨j, i⟩ = if o.map Subtype.val = some i then 1 else 0 := fun j =>
        exists_option_eq (h.isFiniteType j) (h.isIndecomposable j)
          (fun i => by
            have h1 := hy0 j i
            rw [← hsimple, hk'] at h1
            exact_mod_cast h1)
          (by
            have h1 := hy1 j
            simp only [hhigh, hk'] at h1
            exact_mod_cast h1)
      choose o ho using ho
      refine ⟨o, Subtype.ext (Subtype.ext (Subtype.ext ?_))⟩
      rw [hfx, hgy]
      congr 1
      refine sub_eq_zero.1 (S.eq_zero_of_simple fun p => ?_)
      rw [map_sub, hxc, hk', ho p.1 p.2, sub_eq_zero]
      simp only [c]
      split_ifs <;> simp
  refine ⟨Finite.of_surjective f hf.2, ?_⟩
  rw [← Nat.card_eq_of_bijective f hf, Nat.card_pi]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finite.card_option, ← Nat.card_coe_set_eq, add_comm]
  rfl

end LowDimensionalTopology.Witten

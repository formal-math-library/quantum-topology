import Canon.Lemmas.Subfactor.Normalizer.OnSpace
import Canon.Lemmas.Subfactor.Intermediate.Projection
import Canon.Subfactor.GroupSubgroup
import Mathlib.Data.ZMod.Basic

/-!
# The dual action of a normalising unitary

Let a unitary `m` of `M = L 1` normalise `N = L 0`, let `m ^ k ∈ N` and let the `k` projections
`m ^ i e₁ m ^ (-i)` be orthogonal with sum `1`, as for a crossed product of `N` by a cyclic group.
The basic construction `L 2` then has an automorphism that fixes `M` and moves `e₁` to the next
projection. It generates an outer action of the group of order `k` with fixed point algebra `M`:
the inclusion `M ⊆ M₁` is the fixed point inclusion of an outer cyclic action.

## Main results

* `Subfactor.Normalizer.exists_shiftEquiv`: the automorphism.
* `Subfactor.Normalizer.exists_isOuterAction_fixedPoints`: the action and its fixed points.
-/

namespace Subfactor.Normalizer

open Tower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L : ℕ → VonNeumannAlgebra H} {e : ℕ → H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}
  {m : H →L[ℂ] H}

/-- The automorphism of the basic construction that fixes `M` and moves `e₁` to the projection
of `m`. -/
theorem exists_shiftEquiv (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hirr : IsIrreducible (L 0) (L 1))
    (hm : IsNormalizing (fun k => (L k).toStarSubalgebra) m) :
    ∃ β : (L 2).toStarSubalgebra ≃⋆ₐ[ℂ] (L 2).toStarSubalgebra,
      (∀ x : (L 2).toStarSubalgebra, (x : H →L[ℂ] H) ∈ L 1 → β x = x) ∧
        (β ⟨e 1, h.e_mem 0⟩ : H →L[ℂ] H) = proj e m := by
  set T : ℕ → StarSubalgebra ℂ (H →L[ℂ] H) := fun k => (L k).toStarSubalgebra with hT
  have hm' := hm.inv h (exists_eq_smul_one_of_commute hirr)
  have hE : ∀ x ∈ T 1, ∃ y ∈ T 0, (∀ z ∈ T 0, tr (y * z) = tr (x * z)) ∧
      proj e m * x * proj e m = y * proj e m := by
    intro x hx
    have hmx : star m * x * m ∈ T 1 := mul_mem (mul_mem (star_mem hm.mem) hx) hm.mem
    have hc := cexp_mem T tr 0 (star m * x * m)
    have hy : m * cexp T tr 0 (star m * x * m) * star m ∈ T 0 := by
      have h1 := hm'.conj_mem _ hc
      rwa [star_star] at h1
    refine ⟨_, hy, fun z hz => ?_, ?_⟩
    · have hz' : star m * z * m ∈ T 0 := hm.conj_mem z hz
      rw [mul_assoc, mul_assoc, h.tr_mul_comm 1 m hm.mem _
        (mul_mem (h.mono 0 hc) (mul_mem (star_mem hm.mem) (h.mono 0 hz))), mul_assoc,
        tr_cexp_mul h hmx hz']
      have h2 : star m * x * m * (star m * z * m) = star m * (x * z) * m := by
        rw [show star m * x * m * (star m * z * m) = star m * x * (m * star m) * z * m by
          simp only [mul_assoc], hm.coisometry, mul_one]
        simp only [mul_assoc]
      rw [h2, h.tr_mul_comm 1 _ (mul_mem (star_mem hm.mem) (mul_mem hx (h.mono 0 hz))) m hm.mem,
        ← mul_assoc, hm.coisometry, one_mul]
    · calc proj e m * x * proj e m = m * (e 1 * (star m * x * m) * e 1) * star m := by
            simp only [proj, mul_assoc]
        _ = m * (cexp T tr 0 (star m * x * m) * e 1) * star m := by
            rw [e_mul_mul_e_eq_cexp h hmx]
        _ = m * cexp T tr 0 (star m * x * m) * (star m * m) * e 1 * star m := by
            rw [hm.isometry, mul_one]; simp only [mul_assoc]
        _ = _ := by simp only [proj, mul_assoc]
  have hspan : Submodule.span ℂ {z : H →L[ℂ] H | ∃ x ∈ T 1, ∃ y ∈ T 1, z = x * proj e m * y} =
      (T 2).toSubalgebra.toSubmodule := by
    rw [← h.span_eq 0]
    congr 1
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨x * m, mul_mem hx hm.mem, star m * y, mul_mem (star_mem hm.mem) hy,
        by simp only [proj, Nat.zero_add, mul_assoc]⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      refine ⟨x * star m, mul_mem hx (star_mem hm.mem), m * y, mul_mem hm.mem hy, ?_⟩
      calc x * e (0 + 1) * y = x * (star m * m) * e 1 * ((star m * m) * y) := by
            rw [hm.isometry, mul_one, one_mul]
        _ = _ := by simp only [proj, mul_assoc]
  have hM : ∀ x ∈ T 1, tr (x * proj e m) = tr (e 1) * tr x := by
    intro x hx
    have hmx : star m * x * m ∈ T 1 := mul_mem (mul_mem (star_mem hm.mem) hx) hm.mem
    have h1 : x * proj e m = x * m * e 1 * star m := by simp only [proj, mul_assoc]
    rw [h1, h.tr_mul_comm 2 _ (mul_mem (h.mono 1 (mul_mem hx hm.mem)) (h.e_mem 0)) _
      (h.mono 1 (star_mem hm.mem)), ← mul_assoc, ← mul_assoc, h.markov 0 _ hmx,
      h.tr_mul_comm 1 _ (mul_mem (star_mem hm.mem) hx) m hm.mem, ← mul_assoc,
      hm.coisometry, one_mul]
  obtain ⟨-, β, hfix, hβe, -⟩ := BasicConstruction.exists_starAlgEquiv_of_span
    (C := T 0) (A := T 1) (D := T 2) (e := e 1) (τ := tr (e 1))
    (C' := T 0) (A' := T 1) (D' := T 2) (e' := proj e m) (τ' := tr (e 1)) (tr' := tr)
    h.tr_one (h.mono 0) (h.tr_mul_comm 2) (h.tr_star_mul_self_pos 2) (h.e_isStarProjection 0)
    (h.e_mul_mul_e 0) (h.span_eq 0) (h.markov 0) h.tau_ne_zero (h.mono 0) (h.tr_mul_comm 2)
    (h.tr_star_mul_self_pos 2) (hm.isStarProjection_proj h) hE hspan hM h.tau_ne_zero
    (StarAlgEquiv.refl ℂ (T 1)) (fun _ => Iff.rfl) (fun _ => rfl)
  exact ⟨β, fun x hx => Subtype.ext (hfix ⟨x, hx⟩), hβe⟩

/-- Only scalars of the basic construction commute with `M`. -/
theorem eq_smul_one_of_commute_levelOne
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hirr : IsIrreducible (L 0) (L 1)) {z : H →L[ℂ] H} (hz : z ∈ L 2)
    (hcomm : ∀ y ∈ L 1, y * z = z * y) : ∃ c : ℂ, z = c • (1 : H →L[ℂ] H) := by
  obtain ⟨x, hx, hxe⟩ := exists_mem_mul_e_one_eq h hz
  obtain ⟨c, hc⟩ := exists_eq_smul_one_of_commute hirr x hx fun n hn => by
    refine sub_eq_zero.1 (h.eq_zero_of_mul_e 0
      (sub_mem (mul_mem (h.mono 0 hn) hx) (mul_mem hx (h.mono 0 hn))) ?_)
    rw [sub_mul, mul_assoc, ← hxe, ← mul_assoc, hcomm n (h.mono 0 hn), mul_assoc, mul_assoc x,
      ← h.e_commute 0 hn, ← mul_assoc, ← mul_assoc, hxe, sub_self]
  refine ⟨c, sub_eq_zero.1 (Intermediate.eq_zero_of_forall_mul_e h 0 fun y hy => ?_)⟩
  rw [sub_mul, sub_mul, ← hcomm y hy, mul_assoc, hxe, hc, smul_mul_assoc, one_mul,
    smul_mul_assoc, one_mul, smul_mul_assoc, mul_smul_comm, sub_self]

/-- An element fixed by a map with the averaging property lies in `M`. -/
theorem mem_levelOne_of_average
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr) {k : ℕ} [NeZero k]
    (hsum : orbitSum e m k = 1)
    (γ : ℕ → ((L 2).toStarSubalgebra ≃⋆ₐ[ℂ] (L 2).toStarSubalgebra))
    (hfix : ∀ (i : ℕ) (x : (L 2).toStarSubalgebra), (x : H →L[ℂ] H) ∈ L 1 → γ i x = x)
    (horb : ∀ i : ℕ, (γ i ⟨e 1, h.e_mem 0⟩ : H →L[ℂ] H) = proj e (m ^ i))
    {z : (L 2).toStarSubalgebra} (hz : ∀ i, γ i z = z) : (z : H →L[ℂ] H) ∈ L 1 := by
  have havg : ∀ w : (L 2).toStarSubalgebra,
      (∑ i ∈ Finset.range k, (γ i w : H →L[ℂ] H)) ∈ L 1 := by
    intro w
    induction w using BasicConstruction.induction_of_span (h.span_eq 0) with
    | hgen x y hxy =>
      have hx2 : (x : H →L[ℂ] H) ∈ L 2 := h.mono 1 x.2
      have hy2 : (y : H →L[ℂ] H) ∈ L 2 := h.mono 1 y.2
      have h1 : ∀ i : ℕ, (γ i ⟨x * e (0 + 1) * y, hxy⟩ : H →L[ℂ] H) =
          x * proj e (m ^ i) * y := fun i => by
        have hsplit : (⟨x * e (0 + 1) * y, hxy⟩ : (L 2).toStarSubalgebra) =
            ⟨x, hx2⟩ * ⟨e 1, h.e_mem 0⟩ * ⟨y, hy2⟩ := rfl
        rw [hsplit, map_mul, map_mul, hfix i ⟨x, hx2⟩ x.2, hfix i ⟨y, hy2⟩ y.2, ← horb]
        rfl
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_mul, ← Finset.mul_sum, ← orbitSum,
        hsum, mul_one]
      exact mul_mem x.2 y.2
    | hzero =>
      refine sum_mem fun i _ => ?_
      rw [map_zero]
      exact zero_mem _
    | hadd z w hz hw =>
      have h1 : ∀ i : ℕ, (γ i (z + w) : H →L[ℂ] H) = γ i z + γ i w := fun i => by
        rw [map_add]
        rfl
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib]
      exact add_mem hz hw
    | hsmul c z hz =>
      have h1 : ∀ i : ℕ, (γ i (c • z) : H →L[ℂ] H) = c • (γ i z : H →L[ℂ] H) := fun i => by
        rw [map_smul]
        rfl
      rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.smul_sum]
      exact (L 1).toStarSubalgebra.smul_mem hz c
  have h1 := havg z
  rw [Finset.sum_congr rfl fun i _ => congrArg Subtype.val (hz i), Finset.sum_const,
    Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ] at h1
  have h2 : ((k : ℂ)⁻¹ • (k : ℂ) • (z : H →L[ℂ] H)) ∈ L 1 :=
    (L 1).toStarSubalgebra.smul_mem h1 _
  rwa [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne k)), one_smul] at h2

/-- **The dual action.** If `m ^ k ∈ N` and the `k` projections of the powers of `m` are orthogonal
with sum `1`, the basic construction carries an outer action of the cyclic group of order `k`
whose fixed point algebra is `M`. -/
theorem exists_isOuterAction_fixedPoints
    (h : IsAlgebraicJonesTower (fun k => (L k).toStarSubalgebra) e tr)
    (hirr : IsIrreducible (L 0) (L 1))
    (hm : IsNormalizing (fun k => (L k).toStarSubalgebra) m) {k : ℕ} [NeZero k]
    (hmk : m ^ k ∈ L 0)
    (horth : ∀ i < k, ∀ j < k, i ≠ j → proj e (m ^ i) * proj e (m ^ j) = 0)
    (hsum : orbitSum e m k = 1) :
    ∃ α : Multiplicative (ZMod k) →* ((L 2).toStarSubalgebra ≃⋆ₐ[ℂ] (L 2).toStarSubalgebra),
      IsOuterAction (L 2) α ∧ IsFixedPointAlgebra (L 2) α Set.univ (L 1) ∧
        IsFixedPointAlgebra (L 2) α
          ((⊥ : Subgroup (Multiplicative (ZMod k))) : Set (Multiplicative (ZMod k))) (L 2) ∧
        ∀ g : Multiplicative (ZMod k),
          (α g ⟨e 1, h.e_mem 0⟩ : H →L[ℂ] H) = proj e (m ^ g.toAdd.val) := by
  classical
  obtain ⟨β, hfix, hβe⟩ := exists_shiftEquiv h hirr hm
  have hfixpow : ∀ (i : ℕ) (x : (L 2).toStarSubalgebra), (x : H →L[ℂ] H) ∈ L 1 →
      (β ^ i) x = x := by
    intro i
    induction i with
    | zero => exact fun x _ => rfl
    | succ i ih =>
      intro x hx
      rw [pow_succ]
      show (β ^ i) (β x) = x
      rw [hfix x hx, ih x hx]
  -- the orbit of the Jones projection
  have horb : ∀ i : ℕ, ((β ^ i) ⟨e 1, h.e_mem 0⟩ : H →L[ℂ] H) = proj e (m ^ i) := by
    intro i
    induction i with
    | zero =>
      show e 1 = _
      rw [proj, pow_zero, star_one, one_mul, mul_one]
    | succ i ih =>
      have hmi : m ^ i ∈ (L 1 : Set (H →L[ℂ] H)) := (hm.pow i).mem
      have hmi2 : m ^ i ∈ L 2 := h.mono 1 hmi
      have heq : ((β ^ i) ⟨e 1, h.e_mem 0⟩ : (L 2).toStarSubalgebra) =
          ⟨m ^ i, hmi2⟩ * ⟨e 1, h.e_mem 0⟩ * star ⟨m ^ i, hmi2⟩ := Subtype.ext ih
      rw [pow_succ']
      show (β ((β ^ i) ⟨e 1, h.e_mem 0⟩) : H →L[ℂ] H) = _
      rw [heq, map_mul, map_mul, map_star, hfix _ hmi]
      show m ^ i * (β ⟨e 1, h.e_mem 0⟩ : H →L[ℂ] H) * star (m ^ i) = _
      rw [hβe, proj, proj, pow_succ, star_mul]
      simp only [mul_assoc]
  have hek : proj e (m ^ k) = e 1 := by
    rw [proj, ← h.e_commute 0 hmk, mul_assoc, (hm.pow k).coisometry, mul_one]
  -- maps that agree on `e₁` and fix `M` agree
  have hext : ∀ i, ((β ^ i) ⟨e 1, h.e_mem 0⟩ : H →L[ℂ] H) = e 1 → β ^ i = 1 := by
    intro i hi
    refine StarAlgEquiv.ext fun z => ?_
    induction z using BasicConstruction.induction_of_span (h.span_eq 0) with
    | hgen x y hxy =>
      have hx2 : (x : H →L[ℂ] H) ∈ L 2 := h.mono 1 x.2
      have hy2 : (y : H →L[ℂ] H) ∈ L 2 := h.mono 1 y.2
      have hsplit : (⟨x * e (0 + 1) * y, hxy⟩ : (L 2).toStarSubalgebra) =
          ⟨x, hx2⟩ * ⟨e 1, h.e_mem 0⟩ * ⟨y, hy2⟩ := rfl
      show (β ^ i) ⟨_, hxy⟩ = ⟨_, hxy⟩
      rw [hsplit, map_mul, map_mul, hfixpow i ⟨x, hx2⟩ x.2, hfixpow i ⟨y, hy2⟩ y.2,
        show (β ^ i) ⟨e 1, h.e_mem 0⟩ = ⟨e 1, h.e_mem 0⟩ from Subtype.ext hi]
    | hzero => exact (map_zero (β ^ i)).trans rfl
    | hadd z w hz hw =>
      rw [map_add, hz, hw]
      rfl
    | hsmul c z hz =>
      rw [map_smul, hz]
      rfl
  have hβk : β ^ k = 1 := hext k ((horb k).trans hek)
  let α : Multiplicative (ZMod k) →*
      ((L 2).toStarSubalgebra ≃⋆ₐ[ℂ] (L 2).toStarSubalgebra) :=
    { toFun := fun g => β ^ g.toAdd.val
      map_one' := by simp
      map_mul' := fun g g' => by
        show β ^ (g.toAdd + g'.toAdd).val = β ^ g.toAdd.val * β ^ g'.toAdd.val
        rw [ZMod.val_add, ← pow_add, ← pow_eq_pow_mod _ hβk] }
  have hα : ∀ g, α g = β ^ g.toAdd.val := fun g => rfl
  refine ⟨α, fun g hg ⟨u, hu1, hu2, hu⟩ => ?_, ⟨h.mono 1, fun z => ⟨fun hz g _ => ?_, fun hz => ?_⟩⟩,
    ⟨le_rfl, fun z => ⟨fun _ g hg => ?_, fun _ => z.2⟩⟩, fun g => horb _⟩
  · -- an inner implementation would commute with `M`
    obtain ⟨c, hc⟩ := eq_smul_one_of_commute_levelOne h hirr u.2 fun y hy => by
      have h1 := hu ⟨y, h.mono 1 hy⟩
      rw [hα, hfixpow _ _ hy] at h1
      have h2 := congrArg (fun w : (L 2).toStarSubalgebra => (w : H →L[ℂ] H) * (u : H →L[ℂ] H)) h1
      have h3 := congrArg Subtype.val hu1
      change y * (u : H →L[ℂ] H) = (u : H →L[ℂ] H) * y * star (u : H →L[ℂ] H) * u at h2
      change star (u : H →L[ℂ] H) * u = 1 at h3
      rwa [mul_assoc _ (star (u : H →L[ℂ] H)), h3, mul_one] at h2
    have hcomm : ∀ z : (L 2).toStarSubalgebra, u * z = z * u := fun z => Subtype.ext (by
      show (u : H →L[ℂ] H) * z = z * u
      rw [hc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one])
    have h1 := hu ⟨e 1, h.e_mem 0⟩
    rw [hcomm, mul_assoc, hu2, mul_one] at h1
    have hv : g.toAdd.val ≠ 0 := fun h0 => hg (toAdd_eq_zero.1 ((ZMod.val_eq_zero _).1 h0))
    have h2 := horth g.toAdd.val (ZMod.val_lt _) 0 (Nat.pos_of_ne_zero (NeZero.ne k)) hv
    rw [← horb, ← horb, ← hα g, h1] at h2
    refine h.e_ne_zero 0 ?_
    rw [← h.e_mul_self 0]
    exact h2
  · rw [hα]
    exact hfixpow _ z hz
  · -- a fixed point is its own average
    refine mem_levelOne_of_average h hsum (fun i => β ^ i) hfixpow horb fun i => ?_
    have h1 := hz (Multiplicative.ofAdd (i : ZMod k)) (Set.mem_univ _)
    rw [hα, toAdd_ofAdd, ZMod.val_natCast, ← pow_eq_pow_mod _ hβk] at h1
    exact h1
  · have hg' : g = 1 := hg
    rw [hg', map_one]
    rfl

end Subfactor.Normalizer

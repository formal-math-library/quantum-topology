import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Lemmas.Knot.CapMoves
import Canon.Other.Proofs.Lemmas.Knot.Circle
import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSymm
import Canon.Other.Proofs.Lemmas.Knot.UnlinkOrientation

/-!
# Prime links

Primality is invariant under isotopy. A trivial link of three or more circles is a sum of two
trivial links of several circles, so no prime link is trivial.

## Main results

* `Canon.Link.IsPrime.congr`
* `Canon.Link.IsPrime.not_isUnlink`
-/

noncomputable section

open Real Set
open scoped ContDiff

namespace Canon.Link

/-- A link isotopic to a prime link is prime. -/
theorem IsPrime.congr {L M : Link} (hL : L.IsPrime) (h : L.IsIsotopic M) : M.IsPrime := by
  obtain ⟨h0, hu, hd⟩ := hL
  have hn : M.numComponents = L.numComponents := by
    obtain ⟨e, -⟩ := h
    simpa using (Fintype.card_congr e).symm
  refine ⟨hn.trans_ne h0, fun ⟨hM, h2⟩ => hu ⟨?_, by rwa [← hn]⟩, fun A B H =>
    hd A B (H.congr (isIsotopic_refl _) (isIsotopic_refl _) h.symm)⟩
  obtain ⟨r, hr⟩ := hM
  obtain ⟨e, ψ, φ, H⟩ := h
  refine ⟨fun i => r (e i), Link.IsIsotopic.trans ?_ (hn ▸ hr)⟩
  let φ' : Fin L.numComponents → CircleReparam := fun i =>
    if r (e i) then
      ⟨fun t => -(φ i).toFun (-t), ((φ i).smooth.comp contDiff_neg).neg,
        fun t => by rw [deriv.fun_neg, deriv_comp_neg]; simpa using (φ i).deriv_pos (-t),
        fun t => by
          have := (φ i).map_add_one (-t - 1)
          rw [sub_add_cancel] at this
          simp only [neg_add, ← sub_eq_add_neg]; linarith⟩
    else φ i
  refine ⟨e, ψ, φ', fun i t => ?_⟩
  change ψ.toFun 1 (if r (e i) = true then L.curve i (-t) else L.curve i t) =
    if r (e i) = true then M.curve (e i) (-(φ' i).toFun t) else M.curve (e i) ((φ' i).toFun t)
  cases hri : r (e i)
  · simpa [φ', hri] using H i t
  · simpa [φ', hri] using H i (-t)

/-- Circles of a flat link that stay off one side of the plane may be dropped from a summand. -/
theorem isPlanarClosure_of_sublink {σ : ℝ} {N M : Link}
    (f : Fin N.numComponents → Fin M.numComponents) (hf : ∀ i t, N.curve i t = M.curve (f i) t)
    (hz : ∀ j t, M.curve j t 2 = 0) (hmeet : ∀ i, ∃ t, 0 < σ * N.curve i t 0)
    (hoff : ∀ j t, 0 < σ * M.curve j t 0 → ∃ i, f i = j) :
    Link.IsPlanarClosure σ N M := by
  refine ⟨?_, fun i j s t h _ => ⟨1, one_pos, ?_⟩, fun i s _ => by rw [hf]; exact hz _ _, hmeet⟩
  · ext q
    constructor
    · rintro ⟨hq, h⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
      exact ⟨mem_iUnion.2 ⟨f i, t, (hf i t).symm⟩, h⟩
    · rintro ⟨hq, h⟩
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hq
      obtain ⟨i, rfl⟩ := hoff j t h
      exact ⟨mem_iUnion.2 ⟨i, t, hf i t⟩, h⟩
  · rw [hf] at h
    obtain ⟨rfl, k, rfl⟩ := M.eq_imp (f i) j s t h
    have hp : Function.Periodic (deriv (M.curve (f i))) 1 := fun u => by
      have := congrFun (congrArg deriv (funext (M.periodic (f i)) :
        (fun v => M.curve (f i) (v + 1)) = M.curve (f i))) u
      rwa [deriv_comp_add_const] at this
    rw [one_smul, show N.curve i = M.curve (f i) from funext (hf i)]
    simpa using (hp.int_mul k) s

/-- The `i`th circle of the standard trivial link. -/
theorem unlink_curve_eq (n : ℕ) (i : Fin n) (t : ℝ) :
    (Link.unlink n).curve i t =
      !₂[3 * ((i : ℕ) : ℝ) + cos (2 * π * t), sin (2 * π * t), 0] := rfl

/-- A trivial link of `k + 3` circles is a sum of trivial links of two and of `k + 2` circles. -/
theorem unlink_isConnectedSum (k : ℕ) :
    Link.IsConnectedSum (Link.unlink 2) (Link.unlink (k + 2)) (Link.unlink (k + 3)) := by
  let ψ := Canon.CapMoves.translate !₂[-3, 0, 0]
  have hψ : ∀ q : EuclideanSpace ℝ (Fin 3), ψ.toFun 1 q = q + !₂[-3, 0, 0] := fun q => by
    exact Canon.CapMoves.translate_apply _ q
  have hx : ∀ (i : Fin (k + 3)) (t : ℝ), ((Link.unlink (k + 3)).move ψ).curve i t 0 =
      3 * ((i : ℕ) : ℝ) + cos (2 * π * t) - 3 := fun i t => by
    change (ψ.toFun 1 ((Link.unlink (k + 3)).curve i t)) 0 = _
    rw [hψ, unlink_curve_eq]; simp; ring
  have hplane : ∀ (i : Fin (k + 3)) (t : ℝ), ((Link.unlink (k + 3)).move ψ).curve i t 2 = 0 :=
    fun i t => by
    change (ψ.toFun 1 ((Link.unlink (k + 3)).curve i t)) 2 = 0
    rw [hψ, unlink_curve_eq]; simp
  have hleft : ∀ i : Fin 2, 0 < -1 *
      ((Link.unlink (k + 3)).move ψ).curve (Fin.castLE (by omega) i : Fin (k + 3)) (1 / 2) 0 :=
    fun i => by
      rw [hx, show 2 * π * (1 / 2 : ℝ) = π by ring, cos_pi]
      fin_cases i <;> norm_num
  have hright : ∀ (i : Fin (k + 2)) (t : ℝ),
      ((Link.unlink (k + 3)).move ψ).curve i.succ t = (Link.unlink (k + 2)).curve i t :=
    fun i t => by
    change ψ.toFun 1 ((Link.unlink (k + 3)).curve i.succ t) = _
    rw [hψ, unlink_curve_eq, unlink_curve_eq]
    ext k; fin_cases k <;> simp
    ring
  have hcos : ∀ t : ℝ, -1 ≤ cos (2 * π * t) ∧ cos (2 * π * t) ≤ 1 := fun t =>
    ⟨neg_one_le_cos _, cos_le_one _⟩
  have hzero : ∀ (i : Fin (k + 3)) (t : ℝ), ((Link.unlink (k + 3)).move ψ).curve i t 0 = 0 →
      i = 1 ∧ cos (2 * π * t) = 0 := fun i t h => by
    rw [hx] at h
    have h1 : (i : ℕ) = 1 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h' | h'
      · rw [Nat.lt_one_iff.1 h', Nat.cast_zero] at h
        linarith [(hcos t).2]
      · have : (2 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h'
        linarith [(hcos t).1]
    refine ⟨Fin.ext (by simpa using h1), ?_⟩
    rw [h1, Nat.cast_one] at h
    linarith
  have hsum : Link.IsConnectedSum (Link.unlink 2) (Link.unlink (k + 2)) (Link.unlink (k + 3)) := by
    refine ⟨(Link.unlink 2).move ψ, Link.unlink (k + 2), (Link.unlink (k + 3)).move ψ,
      Link.isIsotopic_move _ ψ, Link.isIsotopic_refl _, Link.isIsotopic_move _ ψ, ?_, ?_, ?_, ?_⟩
    · have : {p : Fin (k + 3) × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧
          ((Link.unlink (k + 3)).move ψ).curve p.1 p.2 0 = 0} =
            {((1 : Fin (k + 3)), (1 / 4 : ℝ)), ((1 : Fin (k + 3)), (3 / 4 : ℝ))} := by
        ext ⟨i, t⟩
        simp only [mem_insert_iff, mem_singleton_iff, mem_ofPred_eq, Prod.mk.injEq]
        constructor
        · rintro ⟨ht, h⟩
          obtain ⟨rfl, hc⟩ := hzero i t h
          simpa using (Canon.Knot.cos_eq_zero_quarters t).1 ⟨ht, hc⟩
        · intro h
          obtain ⟨rfl, ht⟩ : i = 1 ∧ (t = 1 / 4 ∨ t = 3 / 4) := by tauto
          obtain ⟨hI, hc⟩ := (Canon.Knot.cos_eq_zero_quarters t).2 ht
          exact ⟨hI, by rw [hx, hc]; simp⟩
      change {p : Fin (k + 3) × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ _}.ncard = 2
      rw [this, ncard_pair (by norm_num)]
    · intro i s h
      obtain ⟨rfl, hc⟩ := hzero i s h
      have ha : HasDerivAt (fun u : ℝ => 2 * π * u) (2 * π) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * π)
      rw [show (fun u => ((Link.unlink (k + 3)).move ψ).curve (1 : Fin (k + 3)) u 0) =
        fun u => cos (2 * π * u) from funext fun u => by rw [hx]; simp, ha.cos.deriv]
      have := sin_sq_add_cos_sq (2 * π * s)
      intro h0
      simp_all [pi_ne_zero]
    · refine isPlanarClosure_of_sublink (fun i : Fin 2 => (Fin.castLE (by omega) i : Fin (k + 3)))
        (fun i t => rfl) hplane (fun i => ⟨1 / 2, hleft i⟩) ?_
      show ∀ (j : Fin (k + 3)) (t : ℝ), _ → ∃ i : Fin 2, (Fin.castLE (by omega) i : Fin (k + 3)) = j
      intro j t h
      rw [hx] at h
      refine ⟨⟨j, ?_⟩, Fin.ext rfl⟩
      by_contra hne
      have : (2 : ℝ) ≤ ((j : ℕ) : ℝ) := by exact_mod_cast not_lt.1 hne
      linarith [(hcos t).1]
    · refine isPlanarClosure_of_sublink (fun i : Fin (k + 2) => (i.succ : Fin (k + 3)))
        (fun i t => (hright i t).symm) hplane (fun i => ⟨0, ?_⟩) ?_
      · change 0 < 1 * (!₂[3 * ((i : ℕ) : ℝ) + cos (2 * π * 0), sin (2 * π * 0), 0] :
          EuclideanSpace ℝ (Fin 3)) 0
        simp; positivity
      · show ∀ (j : Fin (k + 3)) (t : ℝ), _ → ∃ i : Fin (k + 2), i.succ = j
        intro j t h
        rw [hx] at h
        refine Fin.exists_succ_eq.2 fun hj => ?_
        subst hj
        simp at h
        linarith [(hcos t).2]
  exact hsum

/-- Every prime link is non-trivial. -/
theorem IsPrime.not_isUnlink {L : Link} (hL : L.IsPrime) : ¬ L.IsUnlink := by
  intro hu
  have hp := hL.congr hu.isIsotopic_unlink
  match hn : L.numComponents with
  | 0 => exact hL.1 hn
  | 1 => exact hL.2.1 ⟨hu, Or.inl hn⟩
  | 2 => exact hL.2.1 ⟨hu, Or.inr hn⟩
  | k + 3 =>
    rw [hn] at hp
    rcases hp.2.2 _ _ (unlink_isConnectedSum k) with ⟨_, e, -⟩ | ⟨_, e, -⟩
    · exact absurd ((Fintype.card_fin 2).symm.trans ((Fintype.card_congr e).trans
        (Fintype.card_fin 1))) (by decide)
    · have := (Fintype.card_fin (k + 2)).symm.trans ((Fintype.card_congr e).trans
        (Fintype.card_fin 1))
      omega

end Canon.Link

end

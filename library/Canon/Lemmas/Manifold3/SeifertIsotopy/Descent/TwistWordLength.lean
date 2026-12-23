/-
The word of a circle under the twist is two letters shorter.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistReturnPieces

/-!
# The length of the twisted word

A circle that crosses the dividing circle `n` times in a period, with a piece of winding zero in
the part of multiplicity two and a passage back in the other part, has under a twisted cocycle a
value conjugate to a product of at most `max (n - 2) 1` letters of the two factors: the piece of
winding zero is trivial and the two pieces beside it are clean towards it, so they merge.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.exists_short_word`
-/

open Set Function
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {H : Type*} [Group H] {Ψ : ∀ a b : L, Path a b → H}
  {Q R : Subgroup H} {T : TwistTable Q R} {γ : C(ℝ, L)} {k d : ℤ} {σ : Bool}
  {h₀ h₁ hs t : ℝ} {n : ℕ} {ν : ℕ → ℝ}

/-- **Two letters fewer.** -/
theorem IsCutPair.exists_short_word (hP : F.IsCutPair γ k d h₀ h₁ hs (ν 0) t (ν 1))
    (hT : F.IsTautCircle γ) (hν : F.IsCutTimes γ n ν) (hret : F.HasSideReturn γ (k - 1) σ)
    (hfree : ∀ high : Bool, F.HasFreeLevel γ k σ (if high then d else d - 1))
    (hR : F.IsTwistReading T k d Ψ)
    (hd : HasLevel (F.crossingEnds γ k) d) (hd' : HasLevel (F.crossingEnds γ k) (d - 1))
    (hpair : F.IsPiece (fun x => (γ x : M)) (stripPart k) (ν 0) (ν 1)) :
    ∃ w : List H, w.length ≤ max (n - 2) 1 ∧ (∀ x ∈ w, x ∈ Q ∨ x ∈ R) ∧
      IsConj (Ψ _ _ ((Path.segment (ν 0) (ν 0 + 1)).map γ.continuous)) w.prod := by
  have hγ := hT.isCrossingCircle
  have hper : ∀ (x : ℝ) (l : ℤ), γ (x + l) = γ x := fun x l =>
    Subtype.ext (by rw [hγ.apply_add_int])
  obtain ⟨Γ, hΓ⟩ := F.exists_pointGauge Ψ T k h₀ h₁
  obtain ⟨τ, hτ, halt, -, hn⟩ := hν.exists_parts hT
  have hk0 : stripPart k ≠ 0 ∧ stripPart (k - 1) ≠ 0 := by
    constructor <;> unfold stripPart <;> split_ifs <;> decide
  have hkne : stripPart (k - 1) ≠ stripPart k := by
    unfold stripPart
    rcases Int.even_or_odd k with g | g <;> simp [g, parity_simps]
  have hτ2 : ∀ j, τ (2 * j) = stripPart k ∧ τ (2 * j + 1) = stripPart (k - 1) := by
    have hstep : ∀ p, τ p = stripPart k → τ (p + 1) = stripPart (k - 1) := fun p h => by
      have h1 := halt p
      have h2 := (hτ (p + 1)).1
      revert h h1 h2 hkne
      obtain ⟨g, g'⟩ := hk0
      omega
    have hstep' : ∀ p, τ p = stripPart (k - 1) → τ (p + 1) = stripPart k := fun p h => by
      have h1 := halt p
      have h2 := (hτ (p + 1)).1
      revert h h1 h2 hkne
      obtain ⟨g, g'⟩ := hk0
      omega
    intro j
    induction j with
    | zero =>
      have h0 : τ 0 = stripPart k := hν.part_unique (hτ 0).1 hk0.1 (hτ 0).2 hpair
      exact ⟨h0, hstep 0 h0⟩
    | succ j ih => exact ⟨hstep' _ ih.2, hstep _ (hstep' _ ih.2)⟩
  set p : ℕ → H := fun i => Γ (γ (ν i)) *
    Ψ _ _ ((Path.segment (ν i) (ν (i + 1))).map γ.continuous) * (Γ (γ (ν (i + 1))))⁻¹ with hp
  have hp0 : p 0 = 1 := by
    simp only [hp]
    rw [hP.value_zero hΓ hR]
    group
  -- the pieces of the part of multiplicity two
  have heven : ∀ j, p (2 * j) ∈ Q := fun j => by
    by_cases h : ∃ l : ℤ, ν (2 * j) = ν 0 + l
    · obtain ⟨l, hl⟩ := h
      lift l to ℕ using by
        have := hν.strictMono.monotone (Nat.zero_le (2 * j))
        exact_mod_cast (show (0 : ℝ) ≤ l by linarith) with l'
      rw [Int.cast_natCast, ← hν.add_mul_period 0 l'] at hl
      have hl' := hν.strictMono.injective hl
      have e : ∀ i, i ≤ 1 → γ (ν (i + 2 * j)) = γ (ν i) := fun i _ => by
        rw [show i + 2 * j = i + l' * n by omega, hν.add_mul_period]
        exact_mod_cast hper (ν i) l'
      have hval : Ψ _ _ ((Path.segment (ν (2 * j)) (ν (2 * j + 1))).map γ.continuous) =
          Ψ _ _ ((Path.segment (ν 0) (ν 1)).map γ.continuous) :=
        VanKampen.congr_of_forall_eq Ψ _ _ fun r => by
          show γ (AffineMap.lineMap (ν (2 * j)) (ν (2 * j + 1)) (r : ℝ)) =
            γ (AffineMap.lineMap (ν 0) (ν 1) (r : ℝ))
          rw [show 2 * j + 1 = 1 + l' * n by omega, show 2 * j = 0 + l' * n by omega,
            hν.add_mul_period, hν.add_mul_period]
          conv_rhs => rw [← hper _ (l' : ℤ)]
          congr 1
          simp [AffineMap.lineMap_apply_module]
          ring
      have e0 := e 0 zero_le_one
      have e1 := e 1 le_rfl
      rw [zero_add] at e0
      rw [add_comm 1] at e1
      simp only [hp, hval, e0, e1]
      simp only [hp, zero_add] at hp0
      rw [hp0]
      exact one_mem _
    · push Not at h
      obtain ⟨x, hx, hv⟩ := hP.exists_qPiece hΓ hR hT rfl (j := d - 1) hd'
        (by rwa [sub_add_cancel]) hpair ((hτ2 j).1 ▸ (hτ (2 * j)).2) (hν.succ_le _) h
      simp only [hp, hv]
      convert hx using 1
      group
  -- the pieces of the other part
  have hodd : ∀ j, ∃ al ∈ Q, ∃ x ∈ R, ∃ bl ∈ Q, p (2 * j + 1) = al * x * bl ∧
      (al = 1 ∨ F.HasTurnAt γ k σ (ν (2 * j + 1))) ∧
      (bl = 1 ∨ F.HasTurnAt γ k σ (ν (2 * j + 1 + 1))) := fun j => by
    obtain ⟨al, hal, x, hx, bl, hbl, hv, ha, hb⟩ :=
      hP.exists_rPiece hT hν hret hfree hΓ hR rfl ((hτ2 j).2 ▸ (hτ (2 * j + 1)).2) (hν.succ_le _)
    refine ⟨al, hal, x, hx, bl, hbl, ?_, ha, hb⟩
    simp only [hp, hv]
    group
  choose al hal x hx bl hbl hv ha hb using hodd
  obtain ⟨m', hm'⟩ := hn
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * (m + 1) := ⟨m' - 1, by have := hν.pos; omega⟩
  have hend : γ (ν (2 * (m + 1))) = γ (ν 0) := by
    have := hν.add_period 0
    rw [zero_add] at this
    rw [this]
    exact_mod_cast hper (ν 0) 1
  have hnot := fun τ (h : τ = ν 0 ∨ τ = ν 1) => hP.not_hasTurnAt hT hν hret hfree h
  obtain ⟨w, hlen, hmem, hconj⟩ := exists_short_of_pieces (Q := Q) (R := R) m p hp0 heven al x bl
    hal hx hbl (fun j _ => hv j) ((ha 0).resolve_right (hnot _ (.inr rfl)))
    ((hb m).resolve_right fun ⟨y, N, hturn, hy⟩ => hnot _ (.inl rfl) ⟨y, N, hturn, by
      rw [hy, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, hend]⟩)
  refine ⟨w, hlen.trans_eq (by congr 1), hmem, IsConj.trans ?_ hconj⟩
  have hprod : ∀ i, ((List.range i).map p).prod = Γ (γ (ν 0)) *
      Ψ _ _ ((Path.segment (ν 0) (ν i)).map γ.continuous) * (Γ (γ (ν i)))⁻¹ := by
    intro i
    induction i with
    | zero =>
      have h := cocycle_segment_mul (γ := γ) hR.isCocycleOn (ν 0) (ν 0) (ν 0)
      rw [mul_eq_left] at h
      simp only [List.range_zero, List.map_nil, List.prod_nil]
      rw [h]
      group
    | succ i ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_cons, List.map_nil,
        List.prod_singleton, ← cocycle_segment_mul (γ := γ) hR.isCocycleOn (ν 0) (ν i) (ν (i + 1))]
      simp only [hp]
      group
  rw [hprod, show ν (2 * (m + 1)) = ν 0 + 1 by simpa using hν.add_period 0,
    congrArg Γ (show γ (ν 0 + 1) = γ (ν 0) by exact_mod_cast hper (ν 0) 1)]
  exact isConj_iff.2 ⟨Γ (γ (ν 0)), rfl⟩

end Manifold3.SeifertIsotopy.LevelFrame

end

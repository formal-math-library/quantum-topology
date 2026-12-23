import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Group
import Canon.Other.Proofs.Lemmas.Braid.Word.InclusionPure
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass

/-!
# Kinks of a doubled strand

A kink of the last strand doubles to the crossing of two pairs, and two destabilisations turn it
into a full twist of one pair. So a chain of kinks of the component slid over puts its framing
number of full twists on the pair.

## Main results

* `Canon.BraidWord.cableValue_map_inclusion`: strands added on the right of a cable.
* `Canon.BraidGroup.closureClass_kink`: one doubled kink is a full twist.
-/

noncomputable section

namespace Canon

open CableFormula

namespace BraidWord

open BraidGroup

/-- A cable read on more strands, with more blocks on the right, is the same cable with straight
strands added. -/
theorem cableValue_map_inclusion {n n' N N' : ℕ} (hN : N ≤ N') (ι : Fin (n - 1) → Fin (n' - 1))
    (hι : ∀ i, (ι i : ℕ) = i) (hn : n ≤ n') :
    ∀ (w : BraidWord n) (s : Fin n → ℕ) (s' : Fin n' → ℕ), (∀ p, s' (Fin.castLE hn p) = s p) →
      ∑ p, s p = N →
      cableValue N' (w.map fun l => (ι l.1, l.2) : BraidWord n') s' =
        inclusion hN (cableValue N w s)
  | [], s, s', _, _ => by simp [cableValue, blockLetters, lettersValue]
  | (i, b) :: w, s, s', hs, hsum => by
    have hl : left (ι i) = Fin.castLE hn (left i) := Fin.ext (hι i)
    have hr : right (ι i) = Fin.castLE hn (right i) := Fin.ext (by simp [right, hι i])
    have hstart : blockStart s' (Fin.castLE hn (left i)) = blockStart s (left i) := by
      rw [blockStart, blockStart]
      refine (Finset.sum_bij (fun p _ => Fin.castLE hn p) (fun p hp => ?_)
        (fun p _ q _ h => Fin.castLE_injective hn h) (fun q hq => ?_) fun p _ => (hs p).symm).symm
      · rw [Finset.mem_Iio] at hp ⊢
        exact hp
      · have hq' : (q : ℕ) < (left i : ℕ) := Fin.lt_def.1 (Finset.mem_Iio.1 hq)
        exact ⟨⟨q, hq'.trans (left i).isLt⟩, Finset.mem_Iio.2 (Fin.lt_def.2 hq'), Fin.ext rfl⟩
    have hgrid : blockGrid s' (ι i, b) = blockGrid s (i, b) := by
      simp only [blockGrid, hl, hr, hs, hstart]
    have hmem : ∀ a ∈ blockGrid s (i, b), a.1 + 2 ≤ N := fun a ha =>
      hsum ▸ add_two_le_of_mem_blockLetters (w := ([(i, b)] : BraidWord n)) (s := s)
        (show a ∈ blockGrid s (i, b) ++ _ from List.mem_append_left _ ha)
    have hletters : ∀ l : List (ℕ × Bool), (∀ a ∈ l, a.1 + 2 ≤ N) →
        lettersValue N' l = inclusion hN (lettersValue N l) := by
      intro l hl'
      induction l with
      | nil => simp [lettersValue]
      | cons a l ih =>
        rw [lettersValue_cons, lettersValue_cons, map_mul,
          ih fun x hx => hl' x (List.mem_cons_of_mem _ hx)]
        have := hl' a (by simp)
        rcases a with ⟨k, _ | _⟩ <;>
          simp [letterElement, inclusion_natGen hN (show k < N - 1 by simp at this; omega)]
    rw [List.map_cons, cableValue_cons, cableValue_cons, map_mul, hgrid, hletters _ hmem]
    congr 1
    refine cableValue_map_inclusion hN ι hι hn w _ _ (fun p => ?_) ?_
    · simp only [Function.comp_apply, hl, hr]
      rw [(Fin.castLE_injective hn).swap_apply, hs]
    · exact (Equiv.sum_comp (Equiv.swap (left i) (right i)) s).trans hsum

end BraidWord

namespace BraidGroup

open BraidWord

variable {m : ℕ}

/-- A doubled kink of the last pair is a full twist of the pair, after two destabilisations. -/
theorem closureClass_kink (A : BraidGroup (m + 2)) (φ : Fin (m + 2) → ℤ) (o : Bool) :
    closureClass (inclusion (show m + 2 ≤ m + 4 by omega) A *
        lettersValue (m + 4) ((gridLetters 2 2).map fun k => (m + k, o)))
      (Fin.snoc (Fin.snoc φ (φ (Fin.last m).castSucc)) (φ (Fin.last (m + 1)))) =
    closureClass (A * letterElement (m + 2) (m, o) ^ 2) φ := by
  set a := letterElement (m + 2) (m, o) with ha
  set a₀ := letterElement (m + 3) (m, o)
  set b₀ := letterElement (m + 3) (m + 1, o)
  set a₁ := letterElement (m + 4) (m, o)
  set b₁ := letterElement (m + 4) (m + 1, o)
  set c₁ := letterElement (m + 4) (m + 2, o)
  have hinc : ∀ {M M' : ℕ} (h : M ≤ M') (k : ℕ), k < M - 1 →
      inclusion h (letterElement M (k, o)) = letterElement M' (k, o) := fun h k hk => by
    cases o <;> simp [letterElement, inclusion_natGen h hk]
  have hperm : ∀ {M : ℕ} (k : ℕ) (h : k + 1 < M), toPerm (letterElement M (k, o)) =
      Equiv.swap ⟨k, by omega⟩ ⟨k + 1, h⟩ := fun {M} k h => by
    cases o <;> simp [letterElement, natGen_of_lt (show k < M - 1 by omega)] <;> rfl
  have hac : Commute a₁ c₁ := by
    have := commute_natGen (n := m + 4) (i := m) (j := m + 2) (Or.inl le_rfl)
    cases o <;> simp only [a₁, c₁, letterElement, cond_true, cond_false]
    exacts [this.inv_inv, this]
  have hbr : b₀ * a₀ * b₀ = a₀ * b₀ * a₀ := by
    have := natGen_braid (n := m + 3) (i := m) (by omega)
    cases o <;> simp only [a₀, b₀, letterElement, cond_true, cond_false]
    · simpa [mul_assoc] using congrArg (·⁻¹) this.symm
    · exact this.symm
  have hstab : ∀ {M : ℕ} (Z : BraidGroup (M + 1)),
      stabilization M.succ_pos Z o = inclusion (M + 1).le_succ Z * letterElement (M + 2) (M, o) :=
    fun {M} Z => by
    cases o <;> simp [stabilization, letterElement, natGen_of_lt (show M < M + 2 - 1 by omega)]
  -- the four steps
  have e₁ : inclusion (show m + 2 ≤ m + 4 by omega) A *
      lettersValue (m + 4) ((gridLetters 2 2).map fun k => (m + k, o)) =
      inclusion (show m + 2 ≤ m + 4 by omega) A * b₁ * a₁ * c₁ * b₁ := by
    simp only [show (gridLetters 2 2).map (fun k => (m + k, o)) =
      [(m + 1, o), (m + 2, o), (m, o), (m + 1, o)] from by simp [gridLetters, rowLetters,
        List.range_succ], lettersValue, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    show _ * (b₁ * (c₁ * (a₁ * b₁))) = _
    rw [← mul_assoc c₁, ← hac.eq]
    simp [mul_assoc]
  set Y := b₀ * inclusion (show m + 2 ≤ m + 3 by omega) A * b₀ * a₀
  have e₂ : b₁ * (inclusion (show m + 2 ≤ m + 4 by omega) A * b₁ * a₁ * c₁ * b₁) * b₁⁻¹ =
      stabilization (m + 2).succ_pos Y o := by
    rw [hstab]
    simp only [Y, map_mul, b₀, a₀, hinc _ (m + 1) (show m + 1 < m + 3 - 1 by omega),
      hinc _ m (show m < m + 3 - 1 by omega), inclusion_inclusion]
    simp [mul_assoc]
    rfl
  have e₃ : a₀ * (b₀⁻¹ * Y * b₀) * a₀⁻¹ =
      stabilization (m + 1).succ_pos (a * A * a) o := by
    rw [hstab]
    simp only [map_mul, ha, hinc (m + 2).le_succ m (show m < m + 2 - 1 by omega)]
    calc a₀ * (b₀⁻¹ * Y * b₀) * a₀⁻¹
        = a₀ * inclusion (show m + 2 ≤ m + 3 by omega) A * (b₀ * a₀ * b₀) * a₀⁻¹ := by
          simp [Y, mul_assoc]
      _ = _ := by rw [hbr]; simp [mul_assoc]; rfl
  have e₄ : a⁻¹ * (a * A * a) * a = A * a ^ 2 := by simp [pow_two, mul_assoc]
  -- the framing numbers
  set ψ : Fin (m + 4) → ℤ :=
    Fin.snoc (Fin.snoc φ (φ (Fin.last m).castSucc)) (φ (Fin.last (m + 1)))
  set ψ₁ : Fin (m + 3) → ℤ := fun p => ψ (toPerm b₁⁻¹ p.castSucc)
  set ψ₂ : Fin (m + 3) → ℤ := ψ₁ ∘ toPerm b₀
  set ψ₃ : Fin (m + 2) → ℤ := fun p => ψ₂ (toPerm a₀⁻¹ p.castSucc)
  have hne : ∀ {M : ℕ} {i j : Fin M}, (i : ℕ) ≠ j → i ≠ j := fun h e => h (congrArg Fin.val e)
  have v₀ : ∀ q : Fin (m + 2), ψ q.castSucc.castSucc = φ q := fun q => by simp [ψ]
  have v₂ : ψ (⟨m + 2, by omega⟩ : Fin (m + 4)) = φ (Fin.last m).castSucc :=
    (Fin.snoc_castSucc (α := fun _ => ℤ) _ _ (Fin.last (m + 2))).trans (Fin.snoc_last _ _)
  have v₃ : ψ (⟨m + 3, by omega⟩ : Fin (m + 4)) = φ (Fin.last (m + 1)) := Fin.snoc_last _ _
  have hψ₂ : ∀ p : Fin (m + 3), ψ₂ p = ψ p.castSucc := fun p => by
    simp only [ψ₂, ψ₁, Function.comp_apply, map_inv, b₀, b₁, hperm (M := m + 4) (m + 1) (by omega),
      hperm (M := m + 3) (m + 1) (by omega), Equiv.swap_inv]
    rw [← (Fin.castSucc_injective _).swap_apply]
    simp only [Fin.castSucc_mk, Equiv.swap_apply_self]
  have hψ₁ : ψ ∘ toPerm b₁⁻¹ = Fin.snoc ψ₁ (ψ₁ (Fin.last (m + 2))) := by
    funext q
    induction q using Fin.lastCases with
    | cast q => simp [ψ₁]
    | last =>
      simp only [Fin.snoc_last, Function.comp_apply, ψ₁, map_inv, b₁,
        hperm (M := m + 4) (m + 1) (by omega), Equiv.swap_inv]
      rw [Equiv.swap_apply_of_ne_of_ne (hne (by simp)) (hne (by simp)),
        show (Fin.last (m + 2)).castSucc = (⟨m + 2, by omega⟩ : Fin (m + 4)) from rfl]
      simp only [Equiv.swap_apply_right]
      exact v₃.trans (v₀ (Fin.last (m + 1))).symm
  have hψ₃ : ψ₂ ∘ toPerm a₀⁻¹ = Fin.snoc ψ₃ (ψ₃ (Fin.last (m + 1))) := by
    funext q
    induction q using Fin.lastCases with
    | cast q => simp [ψ₃]
    | last =>
      simp only [Fin.snoc_last, Function.comp_apply, ψ₃, hψ₂, map_inv, a₀,
        hperm (M := m + 3) m (by omega), Equiv.swap_inv]
      rw [Equiv.swap_apply_of_ne_of_ne (hne (by simp)) (hne (by simp)),
        show (Fin.last (m + 1)).castSucc = (⟨m + 1, by omega⟩ : Fin (m + 3)) from rfl]
      simp only [Equiv.swap_apply_right]
      exact v₂.trans (v₀ (Fin.last m).castSucc).symm
  have hψ₄ : ψ₃ ∘ toPerm a = φ := by
    funext q
    simp only [Function.comp_apply, ψ₃, hψ₂, map_inv, a, a₀,
      hperm (M := m + 3) m (by omega), hperm (M := m + 2) m (by omega), Equiv.swap_inv]
    rw [← (Fin.castSucc_injective _).swap_apply, ← (Fin.castSucc_injective _).swap_apply,
      ← (Fin.castSucc_injective _).swap_apply]
    simp only [Fin.castSucc_mk, Equiv.swap_apply_self]
    exact v₀ q
  rw [e₁, ← closureClass_conj _ b₁⁻¹ ψ, inv_inv, e₂, hψ₁, closureClass_stabilization,
    ← closureClass_conj Y b₀, ← closureClass_conj _ a₀⁻¹ (ψ₁ ∘ toPerm b₀), inv_inv, e₃]
  rw [show (ψ₁ ∘ toPerm b₀) ∘ toPerm a₀⁻¹ = _ from hψ₃, closureClass_stabilization,
    ← closureClass_conj _ a, e₄, hψ₄]

end BraidGroup

end Canon

end

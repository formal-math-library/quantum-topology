/-
The flags of a set of regions, counted along its boundary.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Exchange
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LeastNaming
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Boundary sums

Weigh the regions of a stack.  The weights along the heights of two names of equal totals differ
only by what the weights change at the crossings between them.  So two sets of regions that have
the same signed sides at every crossing have the same excess of flags chosen at the height of one
name over those chosen at the height of another.

## Main definitions

* `NormalSurfaces.Haken.sideChange`: the change of a weight across the two traces of a crossing.
* `NormalSurfaces.Haken.Naming.chosenAt`: the flags whose region at one name is chosen.

## Main results

* `NormalSurfaces.Haken.sum_weight_stackHeight_eq`: the sums along two names.
* `NormalSurfaces.Haken.Naming.card_chosenAt_add`: equal sides, equal excesses.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

/-- The change of the weight `W` across the two traces of the crossing `c` above the sheet `k`. -/
def sideChange (W : ℕ → ℕ → ℤ) (k c : ℕ) : ℤ :=
  W k (2 * c) - W k (2 * c + 1) + (W (k + 1) (2 * c + 1) - W (k + 1) (2 * c + 2))

/-- **Weights that do not change at the crossings of two names** sum alike along both. -/
theorem sum_weight_stackHeight_eq (W : ℕ → ℕ → ℤ) {u v : ℕ → Bool} {n : ℕ}
    (htotal : Nat.count (fun i => u i = true) n = Nat.count (fun i => v i = true) n)
    (hW : ∀ k c, k + 1 < n → Crosses u v (k + 1) c → sideChange W k c = 0) :
    ∑ k ∈ Finset.range n, W k (stackHeight u k) = ∑ k ∈ Finset.range n, W k (stackHeight v k) := by
  -- what the strips below a count add at a gap
  let E : ℕ → ℕ → ℤ := fun i a => ∑ c ∈ Finset.range a, (W (i - 1) (2 * c) - W (i - 1) (2 * c + 1))
  suffices H : ∀ i ≤ n,
      ∑ k ∈ Finset.range i, W k (stackHeight u k) + E i (Nat.count (fun j => u j = true) i) =
        ∑ k ∈ Finset.range i, W k (stackHeight v k) + E i (Nat.count (fun j => v j = true) i) by
    have h := H n le_rfl
    rw [htotal] at h
    linarith
  intro i hi
  induction i with
  | zero => simp [E]
  | succ k ih =>
    let Φ : ℕ → ℤ := fun h => W k h + E (k + 1) ((h + 1) / 2) - E k (h / 2)
    have hstep : ∀ {a b : ℕ → Bool},
        (∀ c, Crosses a b k c → Crosses u v k c) →
        stackHeight a k ≤ stackHeight b k →
        Φ (stackHeight a k) = Φ (stackHeight b k) := by
      intro a b hab hle
      have key : ∀ h, stackHeight a k ≤ h → h ≤ stackHeight b k → Φ (stackHeight a k) = Φ h := by
        intro h h₁
        induction h, h₁ using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ h h₁ ihh =>
          intro h₂
          rw [ihh (Nat.le_of_succ_le h₂)]
          obtain ⟨c, rfl | rfl⟩ := h.even_or_odd'
          · simp only [Φ, E, show (2 * c + 1 + 1) / 2 = c + 1 by omega,
              show (2 * c + 1) / 2 = c by omega, show 2 * c / 2 = c by omega,
              Nat.add_sub_cancel, Finset.sum_range_succ]
            ring
          · have hc : Crosses a b k c := crosses_iff_two_mul_succ_lt.2 (by omega)
            obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
              subst h0
              exact not_crosses_of_count_eq (by simp) c hc
            have he := hW j c hi (hab c hc)
            simp only [sideChange] at he
            simp only [Φ, E, show (2 * c + 1 + 1 + 1) / 2 = c + 1 by omega,
              show (2 * c + 1 + 1) / 2 = c + 1 by omega, show (2 * c + 1) / 2 = c by omega,
              Nat.add_sub_cancel, Finset.sum_range_succ, show 2 * c + 1 + 1 = 2 * c + 2 from rfl]
            linarith
      exact key _ hle le_rfl
    have hconst : Φ (stackHeight u k) = Φ (stackHeight v k) := by
      rcases le_total (stackHeight u k) (stackHeight v k) with h | h
      · exact hstep (fun _ hc => hc) h
      · exact (hstep (fun _ hc => fun e => hc e.symm) h).symm
    have ih' := ih (k.le_succ.trans hi)
    simp only [Φ, (stackHeight_halves _ k).1, (stackHeight_halves _ k).2] at hconst
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    linarith

namespace Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The flags whose region at the height of the name `s` is chosen by `f`. -/
def chosenAt (f : CellFlag x × ℕ → Bool) (s : Fin 3) (φ : CellFlag x) : Bool :=
  f (φ, flagHeight (N.names s) φ)

/-- The flags of a column chosen at a name, read along its stack. -/
theorem count_chosenAt_column (f : CellFlag x × ℕ → Bool) (C : Column τ) (s : Fin 3) :
    ((Nat.count (fun i => edgeStack (N.chosenAt f s) C.edge C.face C.face_ne_fst C.face_ne_snd i =
        true) (edgeCount x C.edge) : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (edgeCount x C.edge),
        ((N.columnChoice f C k (stackHeight (N.columnNames C s) k)).toNat : ℤ) := by
  rw [Nat.count_eq_card_filter_range, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_range.1 hk
  have e : edgeStack (N.chosenAt f s) C.edge C.face C.face_ne_fst C.face_ne_snd k =
      N.columnChoice f C k (stackHeight (N.columnNames C s) k) := by
    rw [edgeStack, dif_pos hk', chosenAt, columnChoice, dif_pos hk',
      (N.flagHeight_flagAt C s hk').1]
    rfl
  rw [e]
  cases N.columnChoice f C k (stackHeight (N.columnNames C s) k) <;> simp

/-- **Sets with equal sides at every crossing have equal excesses**: of the flags chosen at the
name `a` over those chosen at the name `b`. -/
theorem card_chosenAt_add {f f' : CellFlag x × ℕ → Bool} (a b : Fin 3)
    (hfin : ∀ s, {φ | N.chosenAt f s φ = true}.Finite)
    (hfin' : ∀ s, {φ | N.chosenAt f' s φ = true}.Finite)
    (h : ∀ (C : Column τ) k c, k + 1 < edgeCount x C.edge →
      Crosses (N.columnNames C a) (N.columnNames C b) (k + 1) c →
      sideChange (fun k h => ((N.columnChoice f C k h).toNat : ℤ)) k c =
        sideChange (fun k h => ((N.columnChoice f' C k h).toNat : ℤ)) k c) :
    Nat.card {φ // N.chosenAt f a φ = true} + Nat.card {φ // N.chosenAt f' b φ = true} =
      Nat.card {φ // N.chosenAt f b φ = true} + Nat.card {φ // N.chosenAt f' a φ = true} := by
  classical
  let K : (CellFlag x → Bool) → FlagPlace τ → ℕ := fun m p =>
    Nat.count (fun i => cornerStack m p.1.1 p.2.1 p.2.2.1 p.2.2.2 i = true)
      (arcSum x (p.1.1, p.1.2.1) p.1.2.2.1)
  let e : Equiv.Perm (FlagPlace τ) := Function.Involutive.toPerm
    (fun p => ⟨(p.1.1, p.1.2.1, p.1.2.2.2, p.1.2.2.1), p.2.2.1, p.2.1, p.2.2.2.symm⟩)
    fun _ => rfl
  let U : Finset (CellFlag x) :=
    (hfin a).toFinset ∪ (hfin b).toFinset ∪ ((hfin' a).toFinset ∪ (hfin' b).toFinset)
  let P : Finset (FlagPlace τ) := U.image flagPlace ∪ (U.image flagPlace).image e
  have hPe : ∀ p ∈ P, e p ∈ P := fun p hp => by
    rcases Finset.mem_union.1 hp with hp | hp
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_union_left _ hq
  -- the chosen flags are counted in the places of `P`
  have hcard : ∀ m : CellFlag x → Bool, (∀ φ, m φ = true → φ ∈ U) →
      Nat.card {φ // m φ = true} = ∑ p ∈ P, K m p := fun m hm => by
    let S : Finset (CellFlag x) := U.filter fun φ => m φ = true
    have hS : ∀ φ, φ ∈ S ↔ m φ = true := fun φ =>
      Finset.mem_filter.trans ⟨And.right, fun h => ⟨hm φ h, h⟩⟩
    rw [← Nat.card_congr (Equiv.subtypeEquivRight hS), Nat.card_eq_finsetCard,
      Finset.card_eq_sum_card_fiberwise (f := flagPlace) (t := P) fun φ hφ =>
        Finset.mem_coe.2 (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (hm φ ((hS φ).1 hφ))))]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Nat.card_eq_finsetCard]
    exact (Nat.card_congr (Equiv.subtypeEquivRight fun φ => by
      rw [Finset.mem_filter, hS, and_comm])).trans (card_flagPlace_eq m p)
  have hswap : ∀ m, ∑ p ∈ P, K m (e p) = ∑ p ∈ P, K m p := fun m =>
    Finset.sum_nbij' e e hPe hPe (fun p _ => rfl) (fun p _ => rfl) fun p _ => rfl
  have hplace : ∀ p : FlagPlace τ,
      (K (N.chosenAt f a) p + K (N.chosenAt f a) (e p)) +
          (K (N.chosenAt f' b) p + K (N.chosenAt f' b) (e p)) =
        (K (N.chosenAt f b) p + K (N.chosenAt f b) (e p)) +
          (K (N.chosenAt f' a) p + K (N.chosenAt f' a) (e p)) := fun p => by
    let C : Column τ := ⟨⟨(p.1.1, p.1.2.2), p.2.2.2⟩, p.1.2.1, p.2.1, p.2.2.1⟩
    have hK : ∀ m : CellFlag x → Bool, K m p + K m (e p) = Nat.count
        (fun i => edgeStack m C.edge C.face C.face_ne_fst C.face_ne_snd i = true)
        (edgeCount x C.edge) := fun m =>
      (count_edgeStack m C.edge C.face C.face_ne_fst C.face_ne_snd).symm
    rw [hK, hK, hK, hK, ← Nat.cast_inj (R := ℤ)]
    simp only [Nat.cast_add, N.count_chosenAt_column]
    have hsum := sum_weight_stackHeight_eq
      (fun k v => ((N.columnChoice f C k v).toNat : ℤ) - (N.columnChoice f' C k v).toNat)
      (u := N.columnNames C a) (v := N.columnNames C b)
      (by rw [N.count_columnNames, N.count_columnNames]) fun k c hk hc => by
        have := h C k c hk hc
        unfold sideChange at this ⊢
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum
    linarith
  have hU : ∀ s, s = a ∨ s = b → (∀ φ, N.chosenAt f s φ = true → φ ∈ U) ∧
      ∀ φ, N.chosenAt f' s φ = true → φ ∈ U := fun s hs => by
    rcases hs with rfl | rfl <;> constructor <;> intro φ hφ <;>
      simp [U, hφ]
  have h₂ := Finset.sum_congr rfl fun p (_ : p ∈ P) => hplace p
  simp only [Finset.sum_add_distrib, hswap] at h₂
  rw [hcard _ (hU a (Or.inl rfl)).1, hcard _ (hU b (Or.inr rfl)).2, hcard _ (hU b (Or.inr rfl)).1,
    hcard _ (hU a (Or.inl rfl)).2]
  omega

end Naming

end NormalSurfaces.Haken

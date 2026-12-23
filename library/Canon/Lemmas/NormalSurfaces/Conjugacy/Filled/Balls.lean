/-
Balls of a family of curves under a tuple fill their pieces or sit beside an invariant multicurve.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Sweep.Defs
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-!
# The ball of a family fills or has an invariant multicurve next to it

For a family `P` of curves off a multicurve `C` let its free set be the curves off `C` crossing no
member, and the centre of a set of curves the members crossing no member.  Along the balls of `P`
under a tuple keeping `C` the free sets decrease; when they stop, the free set and its centre are
kept by the tuple, so the orbit of one central curve enlarges `C`.  The surface enters through one
hypothesis, the boundary curves of a finite family: they cross no member, they are crossed at most
twice as often as the family, and they separate every curve missing the family from all members.

The steps are at most `(N + 1) ^ 2` when a multicurve has at most `N` curves: at every strict step
the largest multicurve in the free set shrinks, or it does not and the centre grows.

## Main results

* `NormalSurfaces.Conjugacy.CurveData.fills_or_exists_isSystem`.

This file contains lemmas and auxiliary definitions only.
-/

open Relation

namespace NormalSurfaces.Conjugacy.CurveData

variable {A Γ : Type*} [Group A] [MulAction A Γ] (D : CurveData A Γ)

/-- The finite family `E` bounds the family `K`: it misses it, is crossed at most twice as often,
and separates the curves missing `K` from its members. -/
def IsBoundaryFamily (K E : Finset Γ) : Prop :=
  (∀ e ∈ E, ∀ k ∈ K, D.inter k e = 0) ∧ (∀ e ∈ E, ∀ d, D.inter e d ≤ 2 * D.weight K d) ∧
    ∀ x, (∀ k ∈ K, D.inter k x = 0) → x ∉ K → ∀ p ∈ K, ¬ D.Linked E x p

/-- The curves off `C` which cross no member of `P`. -/
def free (C P : Finset Γ) : Set Γ :=
  {c | D.Off C c ∧ ∀ p ∈ P, D.inter p c = 0}

/-- The members which cross no member. -/
def centre (S : Set Γ) : Set Γ :=
  {c | c ∈ S ∧ ∀ x ∈ S, D.inter c x = 0}

section
variable {D}
variable {r N : ℕ} {φ : Fin r → A} {C : Finset Γ}

/-- Weights grow with the family. -/
theorem weight_mono {F F' : Finset Γ} (h : F ⊆ F') (d : Γ) : D.weight F d ≤ D.weight F' d :=
  Finset.sum_le_sum_of_subset h

/-- A larger family frees fewer curves. -/
theorem free_anti {P P' : Finset Γ} (h : P ⊆ P') : D.free C P' ⊆ D.free C P :=
  fun _ hc => ⟨hc.1, fun p hp => hc.2 p (h hp)⟩

/-- Curves which pairwise do not cross are no more than a multicurve has. -/
theorem card_le_of_pairwise (hmulti : ∀ C, D.IsMulti C ↔ ∀ x ∈ C, ∀ y ∈ C, D.inter x y = 0)
    (hcard : ∀ C, D.IsMulti C → C.card ≤ N) {S : Set Γ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, D.inter x y = 0) : S.Finite ∧ S.ncard ≤ N := by
  have h : ∀ F : Finset Γ, (↑F : Set Γ) ⊆ S → F.card ≤ N := fun F hF =>
    hcard F ((hmulti F).2 fun x hx y hy => hS x (hF hx) y (hF hy))
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hF, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf (N + 1)
    have := h F hF
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact h _ (by simp)

/-- Fewer curves cut into larger pieces. -/
theorem linked_mono {E : Finset Γ} (hE : E ⊆ C) {x y : Γ} (h : D.Linked C x y) :
    D.Linked E x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ h ih =>
    exact ih.tail ⟨⟨fun hx => h.1.1 (hE hx), fun z hz => h.1.2 z (hE hz)⟩,
      ⟨fun hx => h.2.1.1 (hE hx), fun z hz => h.2.1.2 z (hE hz)⟩, h.2.2⟩

variable [DecidableEq Γ]

/-- A member of the next ball is in the ball or one step from it. -/
theorem mem_orbitBall_succ {P : Finset Γ} {j : ℕ} {c : Γ} :
    c ∈ orbitBall φ P (j + 1) ↔ c ∈ orbitBall φ P j ∨ ∃ i, ∃ b ∈ orbitBall φ P j,
      φ i • b = c ∨ (φ i)⁻¹ • b = c := by
  simp only [orbitBall, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image]
  grind

/-- A weight moved to the family. -/
theorem weight_inv_smul (hsmul : ∀ (g : A) c d, D.inter (g • c) (g • d) = D.inter c d) (g : A)
    (F : Finset Γ) (d : Γ) : D.weight F (g⁻¹ • d) = D.weight (F.image (g • ·)) d := by
  rw [CurveData.weight, CurveData.weight,
    Finset.sum_image fun a _ b _ h => MulAction.injective g h]
  exact Finset.sum_congr rfl fun x _ => (inter_smul_left hsmul g x d).symm

/-- The tuple moves curves free of a ball to curves free of the ball before. -/
theorem smul_mem_free (hsmul : ∀ (g : A) c d, D.inter (g • c) (g • d) = D.inter c d)
    (hφ : D.IsSystem φ C) {P : Finset Γ} {j : ℕ} (i : Fin r) {c : Γ}
    (hc : c ∈ D.free C (orbitBall φ P (j + 1))) :
    φ i • c ∈ D.free C (orbitBall φ P j) ∧ (φ i)⁻¹ • c ∈ D.free C (orbitBall φ P j) := by
  refine ⟨⟨(off_smul hsmul hφ i hc.1).1, fun p hp => ?_⟩,
    ⟨(off_smul hsmul hφ i hc.1).2, fun p hp => ?_⟩⟩
  · rw [← smul_inv_smul (φ i) p, hsmul]
    exact hc.2 _ (smul_mem_orbitBall hp i).2
  · rw [← inv_smul_smul (φ i) p, hsmul]
    exact hc.2 _ (smul_mem_orbitBall hp i).1

/-- The boundary curves of `C` and `P` are in `C` or in the centre of the free set. -/
theorem mem_or_mem_centre {P E : Finset Γ}
    (hE : D.IsBoundaryFamily (C ∪ P) E) {e : Γ} (he : e ∈ E) :
    e ∈ C ∨ e ∈ D.centre (D.free C P) := by
  refine or_iff_not_imp_left.2 fun heC => ⟨⟨⟨heC, fun x hx => hE.1 e he x
    (Finset.mem_union_left _ hx)⟩, fun p hp => hE.1 e he p (Finset.mem_union_right _ hp)⟩,
    fun x hx => ?_⟩
  refine Nat.eq_zero_of_le_zero ((hE.2.1 e he x).trans (le_of_eq ?_))
  simp only [CurveData.weight, mul_eq_zero, OfNat.ofNat_ne_zero, false_or, Finset.sum_eq_zero_iff,
    Finset.mem_union]
  rintro k (hk | hk)
  exacts [hx.1.2 k hk, hx.2 k hk]

/-- The closing argument: if a larger family frees equally large multicurves with the same centre
then it frees the same curves. -/
theorem free_subset_free {P P' : Finset Γ} (hcomm : ∀ c d, D.inter c d = D.inter d c)
    (hmulti : ∀ C, D.IsMulti C ↔ ∀ x ∈ C, ∀ y ∈ C, D.inter x y = 0)
    (hself : ∀ c, D.inter c c = 0) (hbdry : ∀ K, ∃ E, D.IsBoundaryFamily K E)
    (hoff : ∀ p ∈ P', D.Off C p) (hPP' : P ⊆ P') {M : Finset Γ} (hM : D.IsMulti M)
    (hMS : (↑M : Set Γ) ⊆ D.free C P')
    (hmax : ∀ L, D.IsMulti L → (↑L : Set Γ) ⊆ D.free C P → L.card ≤ M.card)
    (hcentre : D.centre (D.free C P') = D.centre (D.free C P)) :
    D.free C P ⊆ D.free C P' := by
  intro x hx
  by_contra hx'
  obtain ⟨p, hp, hpx⟩ : ∃ p ∈ P', D.inter p x ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hx' ⟨hx.1, hno⟩
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ M, D.inter x y ≠ 0 := by
    by_contra hno
    push Not at hno
    have hxM : x ∉ M := fun h => hx' (hMS h)
    have hins := hmax (insert x M) ((hmulti _).2 ?_) ?_
    · rw [Finset.card_insert_of_notMem hxM] at hins
      omega
    · intro a ha b hb
      rcases Finset.mem_insert.1 ha with rfl | haM <;> rcases Finset.mem_insert.1 hb with rfl | hbM
      · exact hself _
      · exact hno b hbM
      · rw [hcomm]; exact hno a haM
      · exact (hmulti M).1 hM a haM b hbM
    · rw [Finset.coe_insert]
      exact Set.insert_subset hx fun z hz => free_anti hPP' (hMS hz)
  have hyS := hMS hy
  have hync : y ∉ D.centre (D.free C P') := by
    rw [hcentre]
    exact fun h => hxy (by rw [hcomm]; exact h.2 x hx)
  obtain ⟨z, hz, hyz⟩ : ∃ z ∈ D.free C P', D.inter y z ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hync ⟨hyS, hno⟩
  have hyK : y ∉ C ∪ P' := fun h => (Finset.mem_union.1 h).elim hyS.1.1 fun h => hyz (hz.2 y h)
  obtain ⟨E, hE⟩ := hbdry (C ∪ P')
  refine hE.2.2 y (fun k hk => (Finset.mem_union.1 hk).elim (hyS.1.2 k) (hyS.2 k)) hyK p
    (Finset.mem_union_right _ hp) ?_
  have offE : ∀ w, D.Off C w → w ∉ D.centre (D.free C P') →
      (∀ e ∈ D.centre (D.free C P'), D.inter e w = 0) → D.Off E w := fun w hwC hw hwe =>
    ⟨fun h => (mem_or_mem_centre hE h).elim hwC.1 hw,
      fun e he => (mem_or_mem_centre hE he).elim (hwC.2 e) (hwe e)⟩
  have hyE := offE y hyS.1 hync fun e he => he.2 y hyS
  have hxE := offE x hx.1 (fun h => hx' h.1) (by rw [hcentre]; exact fun e he => he.2 x hx)
  have hpE := offE p (hoff p hp) (by rw [hcentre]; exact fun h => hpx (h.2 x hx))
    fun e he => by rw [hcomm]; exact he.1.2 p hp
  exact (ReflTransGen.single ⟨hyE, hxE, by rw [hcomm]; exact hxy⟩).tail
    ⟨hxE, hpE, by rw [hcomm]; exact hpx⟩

/-- Among the first `(N + 1) ^ 2` balls two consecutive ones free the same curves. -/
theorem exists_free_eq_free_succ (P : Finset Γ) (hcomm : ∀ c d, D.inter c d = D.inter d c)
    (hmulti : ∀ C, D.IsMulti C ↔ ∀ x ∈ C, ∀ y ∈ C, D.inter x y = 0)
    (hself : ∀ c, D.inter c c = 0) (hcard : ∀ C, D.IsMulti C → C.card ≤ N)
    (hbdry : ∀ K, ∃ E, D.IsBoundaryFamily K E)
    (hoff : ∀ p ∈ orbitBall φ P ((N + 1) ^ 2), D.Off C p) :
    ∃ j < (N + 1) ^ 2, D.free C (orbitBall φ P j) = D.free C (orbitBall φ P (j + 1)) := by
  classical
  set S := fun j => D.free C (orbitBall φ P j)
  set m := fun j => Nat.findGreatest
    (fun n => ∃ L, D.IsMulti L ∧ (↑L : Set Γ) ⊆ S j ∧ L.card = n) N
  set c := fun j => (D.centre (S j)).ncard
  have hm : ∀ j, ∃ L, D.IsMulti L ∧ (↑L : Set Γ) ⊆ S j ∧ L.card = m j := fun j =>
    Nat.findGreatest_spec (P := fun n => ∃ L, D.IsMulti L ∧ (↑L : Set Γ) ⊆ S j ∧ L.card = n)
      (Nat.zero_le N) ⟨∅, (hmulti ∅).2 (by simp), by simp⟩
  have hle : ∀ j L, D.IsMulti L → (↑L : Set Γ) ⊆ S j → L.card ≤ m j := fun j L hL hLS =>
    Nat.le_findGreatest (hcard L hL) ⟨L, hL, hLS, rfl⟩
  have hcent : ∀ j, (D.centre (S j)).Finite ∧ c j ≤ N := fun j =>
    card_le_of_pairwise hmulti hcard fun x hx y hy => hx.2 y hy.1
  by_contra hno
  push Not at hno
  have step : ∀ j < (N + 1) ^ 2,
      (N - m j) * (N + 1) + c j < (N - m (j + 1)) * (N + 1) + c (j + 1) := by
    intro j hj
    have hsub : S (j + 1) ⊆ S j := free_anti (subset_orbitBall_succ P j)
    obtain ⟨M, hM, hMS, hMc⟩ := hm (j + 1)
    have hmj : m (j + 1) ≤ m j := hMc ▸ hle j M hM (hMS.trans hsub)
    have hmN : m j ≤ N := Nat.findGreatest_le N
    rcases lt_or_eq_of_le hmj with hlt | heq
    · have h1 : (N - m j + 1) * (N + 1) ≤ (N - m (j + 1)) * (N + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have := (hcent j).2
      rw [add_mul] at h1
      omega
    · have hmax : ∀ L, D.IsMulti L → (↑L : Set Γ) ⊆ S j → L.card ≤ M.card := fun L hL hLS => by
        have := hle j L hL hLS
        omega
      have hB : D.centre (S j) ⊆ D.centre (S (j + 1)) := by
        intro b hb
        have hbM : b ∈ M := by
          by_contra hbM
          have hins := hmax (insert b M) ((hmulti _).2 ?_) ?_
          · rw [Finset.card_insert_of_notMem hbM] at hins
            omega
          · intro u hu v hv
            rcases Finset.mem_insert.1 hu with rfl | huM <;>
              rcases Finset.mem_insert.1 hv with rfl | hvM
            · exact hself _
            · exact hb.2 v (hsub (hMS hvM))
            · rw [hcomm]; exact hb.2 u (hsub (hMS huM))
            · exact (hmulti M).1 hM u huM v hvM
          · rw [Finset.coe_insert]
            exact Set.insert_subset hb.1 (hMS.trans hsub)
        exact ⟨hMS hbM, fun z hz => hb.2 z (hsub hz)⟩
      have hlt : c j < c (j + 1) := by
        refine lt_of_le_of_ne (Set.ncard_le_ncard hB (hcent (j + 1)).1) fun hceq => hno j hj ?_
        have hBeq := Set.eq_of_subset_of_ncard_le hB hceq.ge (hcent (j + 1)).1
        exact (free_subset_free hcomm hmulti hself hbdry
          (fun p hp => hoff p (orbitBall_mono φ P hj hp)) (subset_orbitBall_succ P j) hM hMS
          hmax hBeq.symm).antisymm hsub
      rw [heq]
      omega
  have hgrow : ∀ j ≤ (N + 1) ^ 2, j ≤ (N - m j) * (N + 1) + c j := by
    intro j hj
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact (Nat.succ_le_succ (ih (by omega))).trans (step j (by omega))
  have h1 := hgrow _ le_rfl
  have h2 := (hcent ((N + 1) ^ 2)).2
  have h3 : (N - m ((N + 1) ^ 2)) * (N + 1) ≤ N * (N + 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  nlinarith

/-- An invariant set of pairwise disjoint curves contains the whole orbit of a member, and it is
reached in `N` steps. -/
theorem exists_orbitBall_stable (hmulti : ∀ C, D.IsMulti C ↔ ∀ x ∈ C, ∀ y ∈ C, D.inter x y = 0)
    (hcard : ∀ C, D.IsMulti C → C.card ≤ N) {S : Set Γ}
    (hS : ∀ x ∈ S, ∀ y ∈ S, D.inter x y = 0)
    (hinv : ∀ i, ∀ x ∈ S, φ i • x ∈ S ∧ (φ i)⁻¹ • x ∈ S) {e : Γ} (he : e ∈ S) :
    ∃ k ≤ N, (↑(orbitBall φ {e} k) : Set Γ) ⊆ S ∧
      orbitBall φ {e} (k + 1) = orbitBall φ {e} k := by
  have hsub : ∀ k, (↑(orbitBall φ {e} k) : Set Γ) ⊆ S := by
    intro k
    induction k with
    | zero => simpa [orbitBall] using he
    | succ k ih =>
      intro x hx
      rcases mem_orbitBall_succ.1 (Finset.mem_coe.1 hx) with h | ⟨i, b, hb, rfl | rfl⟩
      exacts [ih h, (hinv i b (ih hb)).1, (hinv i b (ih hb)).2]
  by_contra hno
  push Not at hno
  have hgrow : ∀ k ≤ N + 1, k ≤ (orbitBall φ {e} k).card := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact (Nat.succ_le_succ (ih (by omega))).trans (Finset.card_lt_card
        ((subset_orbitBall_succ _ k).ssubset_of_ne (hno k (by omega) (hsub k)).symm))
  have := (hgrow _ le_rfl).trans (hcard _ ((hmulti _).2 fun x hx y hy =>
    hS x (hsub _ hx) y (hsub _ hy)))
  omega

/-- **The ball of a family meeting every piece fills, or an invariant multicurve missing it
strictly enlarges the given one**, each new curve crossed at most twice as often as the ball and
the given multicurve. -/
theorem fills_or_exists_isSystem (hcomm : ∀ c d, D.inter c d = D.inter d c)
    (hsmul : ∀ (g : A) c d, D.inter (g • c) (g • d) = D.inter c d)
    (hmulti : ∀ C, D.IsMulti C ↔ ∀ x ∈ C, ∀ y ∈ C, D.inter x y = 0)
    (hself : ∀ c, D.inter c c = 0) (hcard : ∀ C, D.IsMulti C → C.card ≤ N)
    (hbdry : ∀ K, ∃ E, D.IsBoundaryFamily K E) {H : ℕ} (hH : (N + 1) ^ 2 + N ≤ H)
    (P : Finset Γ) (hφ : D.IsSystem φ C) (hoff : ∀ p ∈ orbitBall φ P H, D.Off C p)
    (hmeet : ∀ c, D.Off C c → ∃ p ∈ P, D.Linked C c p) :
    D.Fills C (orbitBall φ P H) ∨ ∃ C', D.IsSystem φ C' ∧ C ⊂ C' ∧
      (∀ x ∈ C', ∀ p ∈ orbitBall φ P H, D.inter x p = 0) ∧
      ∀ x ∈ C', x ∉ C → ∀ d,
        D.inter x d ≤ 2 * (D.weight C d + D.weight (orbitBall φ P H) d) := by
  obtain ⟨j, hj, hjeq⟩ := exists_free_eq_free_succ P hcomm hmulti hself hcard hbdry
    fun p hp => hoff p (orbitBall_mono φ P (by omega) hp)
  have hjH : orbitBall φ P j ⊆ orbitBall φ P H := orbitBall_mono φ P (by omega)
  by_cases hfill : D.Fills C (orbitBall φ P H)
  · exact .inl hfill
  refine .inr ?_
  simp only [CurveData.Fills, not_forall, not_exists, not_and, not_not] at hfill
  obtain ⟨c₀, hc₀C, hc₀⟩ := hfill
  set S := D.free C (orbitBall φ P j) with hSdef
  have hinv : ∀ i, ∀ x ∈ S, φ i • x ∈ S ∧ (φ i)⁻¹ • x ∈ S := fun i x hx =>
    smul_mem_free hsmul hφ i (hjeq ▸ hx)
  have hall : ∀ k, ∀ x ∈ S, ∀ q ∈ orbitBall φ P k, D.inter q x = 0 := by
    intro k
    induction k with
    | zero => exact fun x hx q hq => hx.2 q (orbitBall_mono φ P (Nat.zero_le j) hq)
    | succ k ih =>
      intro x hx q hq
      rcases mem_orbitBall_succ.1 hq with h | ⟨i, b, hb, rfl | rfl⟩
      · exact ih x hx q h
      · rw [inter_smul_left hsmul]; exact ih _ (hinv i x hx).2 b hb
      · rw [inter_smul_left hsmul, inv_inv]; exact ih _ (hinv i x hx).1 b hb
  have hc₀S : c₀ ∈ S := ⟨hc₀C, fun p hp => hc₀ p (hjH hp)⟩
  obtain ⟨e, heS, hebd⟩ : ∃ e ∈ D.centre S,
      ∀ d, D.inter e d ≤ 2 * (D.weight C d + D.weight (orbitBall φ P j) d) := by
    obtain ⟨E, hE⟩ := hbdry (C ∪ orbitBall φ P j)
    by_cases hEC : E ⊆ C
    · by_cases hc₀K : c₀ ∈ orbitBall φ P j
      · refine ⟨c₀, ⟨hc₀S, fun x hx => hall j x hx c₀ hc₀K⟩, fun d => ?_⟩
        have : D.inter c₀ d ≤ D.weight (orbitBall φ P j) d :=
          Finset.single_le_sum (f := fun x => D.inter x d) (fun _ _ => Nat.zero_le _) hc₀K
        omega
      · obtain ⟨p, hp, hpc⟩ := hmeet c₀ hc₀C
        exact absurd (linked_mono hEC hpc) (hE.2.2 c₀
          (fun k hk => (Finset.mem_union.1 hk).elim (hc₀C.2 k) (hc₀S.2 k))
          (by simp [hc₀C.1, hc₀K]) p
          (Finset.mem_union_right _ (orbitBall_mono φ P (Nat.zero_le j) hp)))
    · obtain ⟨e, he, heC⟩ := Finset.not_subset.1 hEC
      refine ⟨e, (mem_or_mem_centre hE he).resolve_left heC, fun d => ?_⟩
      refine (hE.2.1 e he d).trans (Nat.mul_le_mul_left _ ?_)
      exact (Finset.sum_union_inter (f := fun x => D.inter x d) ▸ Nat.le_add_right _ _ :
        D.weight (C ∪ orbitBall φ P j) d ≤ D.weight C d + D.weight (orbitBall φ P j) d)
  have hcinv : ∀ i, ∀ x ∈ D.centre S, φ i • x ∈ D.centre S ∧ (φ i)⁻¹ • x ∈ D.centre S := by
    refine fun i x hx => ⟨⟨(hinv i x hx.1).1, fun y hy => ?_⟩, (hinv i x hx.1).2, fun y hy => ?_⟩
    · rw [inter_smul_left hsmul]; exact hx.2 _ (hinv i y hy).2
    · rw [inter_smul_left hsmul, inv_inv]; exact hx.2 _ (hinv i y hy).1
  obtain ⟨k, hk, hkS, hkeq⟩ := exists_orbitBall_stable (φ := φ) hmulti hcard
    (fun x hx y hy => hx.2 y hy.1) hcinv heS
  set O := orbitBall φ {e} k
  have hbound : ∀ l, ∀ x ∈ orbitBall φ {e} l, ∀ d,
      D.inter x d ≤ 2 * (D.weight C d + D.weight (orbitBall φ P (j + l)) d) := by
    intro l
    induction l with
    | zero => simpa [orbitBall] using hebd
    | succ l ih =>
      intro x hx d
      rcases mem_orbitBall_succ.1 hx with h | ⟨i, b, hb, rfl | rfl⟩
      · exact (ih x h d).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left
          (weight_mono (subset_orbitBall_succ P (j + l)) d) _))
      · rw [inter_smul_left hsmul]
        refine (ih b hb _).trans (Nat.mul_le_mul_left _ (add_le_add (le_of_eq ?_) ?_))
        · rw [weight_inv_smul hsmul, image_smul_eq hφ]
        · rw [weight_inv_smul hsmul]
          exact weight_mono (fun z hz => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
            exact (smul_mem_orbitBall hq i).1) d
      · rw [inter_smul_left hsmul]
        refine (ih b hb _).trans (Nat.mul_le_mul_left _ (add_le_add (le_of_eq ?_) ?_))
        · rw [weight_inv_smul hsmul]
          congr 1
          conv_lhs => rw [← image_smul_eq hφ i, Finset.image_image]
          simp [Function.comp_def]
        · rw [weight_inv_smul hsmul]
          exact weight_mono (fun z hz => by
            obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
            exact (smul_mem_orbitBall hq i).2) d
  have heO : e ∈ O := orbitBall_mono φ {e} (Nat.zero_le k) (by simp [orbitBall])
  refine ⟨C ∪ O, ⟨(hmulti _).2 fun x hx y hy => ?_, fun i x hx => ?_⟩, ?_, fun x hx p hp => ?_,
    fun x hx hxC d => ?_⟩
  · rcases Finset.mem_union.1 hx with hxC | hxO <;> rcases Finset.mem_union.1 hy with hyC | hyO
    · exact (hmulti C).1 hφ.1 x hxC y hyC
    · exact (hkS hyO).1.1.2 x hxC
    · rw [hcomm]; exact (hkS hxO).1.1.2 y hyC
    · exact (hkS hxO).2 y (hkS hyO).1
  · rcases Finset.mem_union.1 hx with hxC | hxO
    · exact Finset.mem_union_left _ (hφ.2 i x hxC)
    · exact Finset.mem_union_right _ (hkeq ▸ (smul_mem_orbitBall hxO i).1)
  · exact Finset.subset_union_left.ssubset_of_ne fun h =>
      heS.1.1.1 (h.symm ▸ Finset.mem_union_right C heO)
  · rcases Finset.mem_union.1 hx with hxC | hxO
    · exact (hoff p hp).2 x hxC
    · rw [hcomm]; exact hall H x (hkS hxO).1 p hp
  · refine (hbound k x ((Finset.mem_union.1 hx).resolve_left hxC) d).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (weight_mono (orbitBall_mono φ P (by omega)) d) _)

end

end NormalSurfaces.Conjugacy.CurveData

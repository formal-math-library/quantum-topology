/-
The state at the top of a sweep.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.EdgeSwitches
import Canon.Lemmas.NormalSurfaces.Pattern.State
import Canon.Lemmas.NormalSurfaces.Sweep.Stage

/-!
# The state off the corners

A state whose coloured points are those that are not corners, any two of them in one face lying in
one region, is closed and open and has two switches on every edge.
-/

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}
  (hpts : ∀ t p, p ∈ Q.pts t ↔ ∀ c, p.1 c ≠ N + 1)

include hpts in
/-- A state whose coloured points are those off the corners is closed. -/
theorem isClosed_of_pts_offCorners : Q.IsClosed := by
  rintro t p q r ⟨hp, hr, -⟩ ⟨a, b, hab, h0, hpq, hqr⟩
  have hp' := (hpts t p).1 hp
  have hr' := (hpts t r).1 hr
  refine (hpts t q).2 fun c hc => ?_
  have hp₁ := Point.weight_add hab fun d ha hb => (h0 d ha hb).1
  have hq₁ := Point.weight_add hab fun d ha hb => (h0 d ha hb).2.1
  have := r.le_succ b
  have := hp' a
  have := hr' b
  rcases eq_or_ne c a with rfl | hca
  · omega
  rcases eq_or_ne c b with rfl | hcb
  · omega
  rw [(h0 c hca hcb).2.1] at hc
  omega

variable (hrel : ∀ (f : τ × Fin 4) (p q : Point N), p.OnFace f.2 → (∀ c, p.1 c ≠ N + 1) →
  q.OnFace f.2 → (∀ c, q.1 c ≠ N + 1) → Q.rel f p q)

include hpts hrel in
/-- No two corners of a face are in one region of the other side. -/
theorem eq_of_dual_rel_of_offCorners (hN : 0 < N) {f : τ × Fin 4} {r s : Point N}
    (h : Q.dual.rel f r s) : r = s := by
  obtain ⟨hr, hs, hrX, hsX, hside⟩ := h
  have hkey : ∀ {x : Point N}, x.OnFace f.2 → x ∉ Q.pts f.1 →
      x.key f.2 = 0 ∨ x.key f.2 = N + 1 ∨ x.key f.2 = 2 * (N + 1) := by
    intro x hx hX
    obtain ⟨c, hc⟩ := not_forall_not.1 ((hpts f.1 x).not.1 hX)
    obtain ⟨h₁, h₂⟩ := hx.weights
    have : c ≠ f.2 := fun e => by rw [e, hx] at hc; omega
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq this
    simp only [Point.key, Point.rimNumber]
    fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.isValue] at hc <;>
      split_ifs <;> omega
  have hin : ∀ {x : Point N}, x.OnFace f.2 → x.key f.2 = 1 ∨ x.key f.2 = N + 2 ∨
      x.key f.2 = 2 * (N + 1) + 1 → x ∈ Q.pts f.1 := fun {x} hx hk => by
    by_contra hX
    rcases hkey hx hX with h | h | h <;> omega
  obtain ⟨u, hu, hu'⟩ := Point.exists_key_eq (N := N) f.2 (k := 1) (by omega)
  obtain ⟨v, hv, hv'⟩ := Point.exists_key_eq (N := N) f.2 (k := N + 2) (by omega)
  obtain ⟨w, hw, hw'⟩ := Point.exists_key_eq (N := N) f.2 (k := 2 * (N + 1) + 1) (by omega)
  have huv := hside u v (hrel f u v hu ((hpts f.1 u).1 (hin hu (.inl hu'))) hv
    ((hpts f.1 v).1 (hin hv (.inr (.inl hv')))))
  have hvw := hside v w (hrel f v w hv ((hpts f.1 v).1 (hin hv (.inr (.inl hv')))) hw
    ((hpts f.1 w).1 (hin hw (.inr (.inr hw')))))
  refine Point.key_injective hr hs ?_
  simp only [SameSide, hu', hv', hw'] at huv hvw
  rcases hkey hr hrX with h | h | h <;> rcases hkey hs hsX with h' | h' | h' <;>
    rw [h, h'] at huv hvw ⊢ <;> omega

include hpts hrel in
/-- A state whose coloured points are those off the corners, with one region in each face, is
open. -/
theorem isOpen_of_pts_offCorners (hN : 0 < N) : Q.IsOpen := by
  rintro t p q r ⟨hp, -, hc⟩ ⟨a, b, hab, h0, hpq, hqr⟩
  suffices p = r by
    subst this
    have hp₁ := Point.weight_add hab fun d ha hb => (h0 d ha hb).1
    have hq₁ := Point.weight_add hab fun d ha hb => (h0 d ha hb).2.1
    suffices q = p from this ▸ hp
    refine Subtype.ext (funext fun c => ?_)
    rcases eq_or_ne c a with rfl | hca
    · omega
    rcases eq_or_ne c b with rfl | hcb
    · omega
    rw [(h0 c hca hcb).1, (h0 c hca hcb).2.1]
  clear hp hpq hqr h0
  induction hc with
  | rel x y hxy =>
    obtain ⟨c, hxy⟩ := hxy
    exact eq_of_dual_rel_of_offCorners hpts hrel hN hxy
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

include hpts in
/-- A state whose coloured points are those off the corners has two switches on every edge. -/
theorem switchCount_of_pts_offCorners (hN : 0 < N) {t : τ} {p q : Fin 4} (hpq : p ≠ q) :
    Q.switchCount t p q = 2 := by
  classical
  have hmem : ∀ {x : Point N} {j}, x.OnEdge p q → x.1 q = j → (x ∈ Q.pts t ↔ 0 < j ∧ j ≤ N) := by
    intro x j hx hj
    have := hx.add_eq hpq
    have := x.le_succ q
    rw [hpts]
    refine ⟨fun h => ?_, fun h c hc => ?_⟩
    · have := h p
      have := h q
      omega
    rcases eq_or_ne c p with rfl | hcp
    · omega
    rcases eq_or_ne c q with rfl | hcq
    · omega
    rw [hx c hcp hcq] at hc
    omega
  have hsw : ∀ j, Q.IsSwitch t p q j ↔ j = 0 ∨ j = N := fun j => by
    constructor
    · rintro ⟨x, y, hx, hy, hxj, hyj, hne⟩
      have := y.le_succ q
      rw [hmem hx hxj, hmem hy hyj] at hne
      omega
    · intro hj
      obtain ⟨x, hx, hxj⟩ := Point.exists_onEdge (N := N) hpq (j := j) (by omega)
      obtain ⟨y, hy, hyj⟩ := Point.exists_onEdge (N := N) hpq (j := j + 1) (by omega)
      refine ⟨x, y, hx, hy, hxj, hyj, ?_⟩
      rw [hmem hx hxj, hmem hy hyj]
      omega
  rw [switchCount, switchesBefore, Nat.count_eq_card_filter_range,
    show (Finset.range (N + 1)).filter (Q.IsSwitch t p q) = {0, N} from
      Finset.ext fun j => by simp [hsw]; omega]
  exact Finset.card_pair (by omega)

end NormalSurfaces.State

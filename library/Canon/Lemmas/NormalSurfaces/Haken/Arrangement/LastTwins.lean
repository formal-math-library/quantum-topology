/-
The last crossings in a column.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.CurveTraces
import Mathlib.Data.Finset.Max

/-!
# Last crossings are twins

Between two names of a stack the traces on one sheet lie between their heights, and a trace with
the twin above has the number `2 c`, its twin `2 c + 1`, with the first name on the same side.  In
a set of traces that is closed under twins, two neighbouring sheets have twins neither of which
has a trace of the set nearer to the first name: the highest sheet whose nearest trace goes on
above gives them, and if none does, the lowest would give one.

## Main definitions

* `NormalSurfaces.Haken.IsSideTrace`: a trace on a sheet between two names.
* `NormalSurfaces.Haken.IsLastTrace`: a trace of a set with none nearer to the first name.

## Main results

* `NormalSurfaces.Haken.exists_lastTwins`: two last traces are twins.
* `NormalSurfaces.Haken.Naming.exists_lastTwins`: the same in a column of a naming.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable (u v : ℕ → Bool) (J : ℕ → ℕ → Prop)

/-- The trace `h` of the sheet `k` runs between the heights of the two names. -/
def IsSideTrace (k h : ℕ) : Prop :=
  ¬ (h < stackHeight u k ↔ h < stackHeight v k)

/-- A trace of the set between the names with none of the set nearer to the name `u`. -/
def IsLastTrace (k h : ℕ) : Prop :=
  IsSideTrace u v k h ∧ J k h ∧
    ∀ h', IsSideTrace u v k h' → J k h' → if h < stackHeight u k then h' ≤ h else h ≤ h'

variable {u v} {J}

/-- A sheet with a trace of the set has a last one. -/
theorem exists_isLastTrace {k h : ℕ} (ht : IsSideTrace u v k h) (hJ : J k h) :
    ∃ h', IsLastTrace u v J k h' := by
  classical
  let s := (Finset.range (stackHeight u k + stackHeight v k)).filter
    fun h => IsSideTrace u v k h ∧ J k h
  have hb : ∀ {h}, IsSideTrace u v k h → J k h → h ∈ s := fun {h} h₁ h₂ => by
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, h₁, h₂⟩
    unfold IsSideTrace at h₁
    omega
  by_cases hu : h < stackHeight u k
  · obtain ⟨h', hm, hmax⟩ := s.exists_max_image id ⟨h, hb ht hJ⟩
    obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hm
    refine ⟨h', h₁, h₂, fun j hj hj' => ?_⟩
    have := hmax j (hb hj hj')
    simp only [id, IsSideTrace] at this ht h₁ hj ⊢
    split_ifs <;> omega
  · obtain ⟨h', hm, hmin⟩ := s.exists_min_image id ⟨h, hb ht hJ⟩
    obtain ⟨-, h₁, h₂⟩ := Finset.mem_filter.1 hm
    refine ⟨h', h₁, h₂, fun j hj hj' => ?_⟩
    have := hmin j (hb hj hj')
    simp only [id, IsSideTrace] at this ht h₁ hj ⊢
    split_ifs <;> omega

/-- **In a set that is closed under twins some two last traces are twins.** -/
theorem exists_lastTwins {n : ℕ}
    (htotal : Nat.count (fun i => u i = true) n = Nat.count (fun i => v i = true) n)
    (htwin : ∀ k c, k + 1 < n → Crosses u v (k + 1) c → (J k (2 * c) ↔ J (k + 1) (2 * c + 1)))
    {k₀ h₀ : ℕ} (hk₀ : k₀ < n) (ht₀ : IsSideTrace u v k₀ h₀) (hJ₀ : J k₀ h₀) :
    ∃ k c, k + 1 < n ∧ Crosses u v (k + 1) c ∧ IsLastTrace u v J k (2 * c) ∧
      IsLastTrace u v J (k + 1) (2 * c + 1) := by
  classical
  -- an odd trace goes on below, an even one above
  have hdown : ∀ {k c}, k < n → IsSideTrace u v k (2 * c + 1) → J k (2 * c + 1) →
      ∃ i, k = i + 1 ∧ IsSideTrace u v i (2 * c) ∧ J i (2 * c) := by
    intro k c hk ht hJ
    have hc : Crosses u v k c := crosses_iff_two_mul_succ_lt.2 ht
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
      subst h
      exact not_crosses_of_count_eq (by simp) c hc
    exact ⟨i, rfl, crosses_iff_two_mul_lt.1 hc, (htwin i c hk hc).2 hJ⟩
  have hup : ∀ {k c}, k < n → IsSideTrace u v k (2 * c) →
      k + 1 < n ∧ Crosses u v (k + 1) c ∧ IsSideTrace u v (k + 1) (2 * c + 1) := by
    intro k c hk ht
    have hc : Crosses u v (k + 1) c := crosses_iff_two_mul_lt.2 ht
    refine ⟨lt_of_le_of_ne hk fun h => ?_, hc, crosses_iff_two_mul_succ_lt.1 hc⟩
    exact not_crosses_of_count_eq (by rw [show k + 1 = n from h, htotal]) c hc
  -- the greatest sheet whose last trace goes on above
  let E := (Finset.range n).filter fun k => ∃ c, IsLastTrace u v J k (2 * c)
  have hE : E.Nonempty := by
    by_contra hne
    have hodd : ∀ {k h}, k < n → IsLastTrace u v J k h → ∃ c, h = 2 * c + 1 := fun {k h} hk hl =>
      (h.even_or_odd').elim fun c hc => hc.elim
        (fun e => absurd ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, c, e ▸ hl⟩⟩ hne)
        fun e => ⟨c, e⟩
    have hex : ∃ k h, k < n ∧ IsLastTrace u v J k h :=
      ⟨k₀, (exists_isLastTrace ht₀ hJ₀).choose, hk₀, (exists_isLastTrace ht₀ hJ₀).choose_spec⟩
    obtain ⟨h, hk, hl⟩ := Nat.find_spec hex
    obtain ⟨c, rfl⟩ := hodd hk hl
    obtain ⟨i, hi, ht, hJ⟩ := hdown hk hl.1 hl.2.1
    obtain ⟨h', hl'⟩ := exists_isLastTrace ht hJ
    exact Nat.find_min hex (m := i) (by omega) ⟨h', by omega, hl'⟩
  obtain ⟨k, hkE, hmax⟩ := E.exists_max_image id hE
  obtain ⟨hkn, c, hl⟩ := Finset.mem_filter.1 hkE
  obtain ⟨hk, hc, ht⟩ := hup (Finset.mem_range.1 hkn) hl.1
  have hJ : J (k + 1) (2 * c + 1) := (htwin k c hk hc).1 hl.2.1
  obtain ⟨h', hl'⟩ := exists_isLastTrace ht hJ
  obtain ⟨d, rfl | rfl⟩ := h'.even_or_odd'
  · have := hmax (k + 1) (Finset.mem_filter.2 ⟨Finset.mem_range.2 hk, d, hl'⟩)
    simp only [id] at this
    omega
  · obtain ⟨i, hi, hd, hJd⟩ := hdown hk hl'.1 hl'.2.1
    obtain rfl : i = k := by omega
    have h₁ := hl.2.2 _ hd hJd
    have h₂ := hl'.2.2 _ ht hJ
    have h₃ : 2 * c < stackHeight u i ↔ 2 * c + 1 < stackHeight u (i + 1) :=
      two_mul_lt_stackHeight_iff.trans two_mul_succ_lt_stackHeight_iff.symm
    have h₄ : 2 * d < stackHeight u i ↔ 2 * d + 1 < stackHeight u (i + 1) :=
      two_mul_lt_stackHeight_iff.trans two_mul_succ_lt_stackHeight_iff.symm
    obtain rfl : d = c := by split_ifs at h₁ h₂ <;> omega
    exact ⟨i, d, hk, hc, hl, hl'⟩

namespace Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)}
  (N : Naming g hx)

/-- **In a column some two traces of a twin-closed set, last before the name `a`, are twins.** -/
theorem exists_lastTwins (C : Column τ) (a b : Fin 3) {J : Set (CellFlag x × ℕ)}
    (hJ : ∀ p, N.IsTrace p.1 p.2 → p ∈ J → N.twin p ∈ J) {k₀ h₀ : ℕ}
    (hk₀ : k₀ < edgeCount x C.edge)
    (ht₀ : IsSideTrace (N.columnNames C a) (N.columnNames C b) k₀ h₀)
    (hJ₀ : N.columnTrace C k₀ hk₀ h₀ ∈ J) :
    ∃ (k c : ℕ) (hk : k < edgeCount x C.edge) (hk₁ : k + 1 < edgeCount x C.edge),
      Crosses (N.columnNames C a) (N.columnNames C b) (k + 1) c ∧
      N.twin (N.columnTrace C k hk (2 * c)) = N.columnTrace C (k + 1) hk₁ (2 * c + 1) ∧
      IsLastTrace (N.columnNames C a) (N.columnNames C b)
        (fun k h => ∃ hk, N.columnTrace C k hk h ∈ J) k (2 * c) ∧
      IsLastTrace (N.columnNames C a) (N.columnNames C b)
        (fun k h => ∃ hk, N.columnTrace C k hk h ∈ J) (k + 1) (2 * c + 1) := by
  obtain ⟨k, c, hk, hc, h₁, h₂⟩ := Haken.exists_lastTwins
    (J := fun k h => ∃ hk, N.columnTrace C k hk h ∈ J)
    (by rw [N.count_columnNames, N.count_columnNames])
    (fun k c hk hc => by
      have hk' : k < edgeCount x C.edge := k.lt_succ_self.trans hk
      have e := N.twin_columnTrace hk' hk hc
      have t := N.isTrace_columnTrace hk' (crosses_iff_two_mul_lt.1 hc)
      have t₁ := N.isTrace_twin t
      constructor
      · rintro ⟨_, h⟩
        have h' := hJ _ t h
        rw [e] at h'
        exact ⟨hk, h'⟩
      · rintro ⟨_, h⟩
        rw [← e] at h
        have h' := hJ _ t₁ h
        rw [N.twin_twin t] at h'
        exact ⟨hk', h'⟩)
    hk₀ ht₀ ⟨hk₀, hJ₀⟩
  exact ⟨k, c, k.lt_succ_self.trans hk, hk, hc, N.twin_columnTrace _ hk hc, h₁, h₂⟩

end Naming

end NormalSurfaces.Haken

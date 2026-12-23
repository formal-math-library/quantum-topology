/-
A smallest octagonal sphere is an indecomposable solution.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellCounts
import Canon.Lemmas.NormalSurface.Gluing.LinkCoordinates
import Canon.Lemmas.NormalSurface.Gluing.PieceArcs

/-!
# Smallest octagonal spheres in coordinates

Connected coordinates with one octagon and Euler characteristic two describe an octagonal almost
normal sphere.  If such coordinates exist, some are indecomposable solutions of the matching
equations (`TetrahedralGluing.exists_indecomposable_sphereCoordinates`): a decomposition of the
smallest would split into connected solutions with Euler characteristics at most two that add up
to two, and those without an octagon contribute at most zero.  Conversely indecomposable
coordinates are connected.

The facts about the cells of connected coordinates that the argument needs are hypotheses here.
-/

namespace TetrahedralGluing

open NormalSurface

/-- The number of octagons. -/
def octagonCount {n : ℕ} (x : Fin n × Fin 10 → ℕ) : ℕ :=
  ∑ t, (x (t, 7) + x (t, 8) + x (t, 9))

/-- The octagons of a sum add up. -/
theorem octagonCount_add {n : ℕ} (x y : Fin n × Fin 10 → ℕ) :
    octagonCount (x + y) = octagonCount x + octagonCount y := by
  simp only [octagonCount, ← Finset.sum_add_distrib, Pi.add_apply]
  exact Finset.sum_congr rfl fun t _ => by ring

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- Coordinates of an octagonal sphere, up to connectedness. -/
def IsSphereCandidate (x : Fin n × Fin 10 → ℕ) : Prop :=
  SolvesAll g.matchingEquations x ∧ IsCompatible x ∧ octagonCount x = 1 ∧
    g.HasEulerCharacteristic x 2

/-- A nonzero part has a smaller sum. -/
theorem sum_lt_sum_of_le_of_ne {ι : Type*} [Fintype ι] {x y : ι → ℕ} (h : y ≤ x) (hne : y ≠ x) :
    ∑ i, y i < ∑ i, x i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  exact Finset.sum_lt_sum (fun j _ => h j)
    ⟨i, Finset.mem_univ i, lt_of_le_of_ne (h i) hi⟩

variable
  (hsplit : ∀ x : Fin n × Fin 10 → ℕ, SolvesAll g.matchingEquations x → IsCompatible x →
    octagonCount x ≤ 1 → x ≠ 0 → ¬ g.IsConnectedCoordinates x →
      ∃ y z, y ≠ 0 ∧ z ≠ 0 ∧ SolvesAll g.matchingEquations y ∧
        SolvesAll g.matchingEquations z ∧ y + z = x)

include hsplit in
/-- Every admissible solution is a sum of connected ones. -/
theorem exists_eq_sum_connected (x : Fin n × Fin 10 → ℕ) :
    SolvesAll g.matchingEquations x → IsCompatible x → octagonCount x ≤ 1 →
      ∃ L : Multiset (Fin n × Fin 10 → ℕ), L.sum = x ∧
        ∀ c ∈ L, SolvesAll g.matchingEquations c ∧ g.IsConnectedCoordinates c := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    intro hx hc ho
    by_cases h0 : x = 0
    · exact ⟨0, by simp [h0], by simp⟩
    by_cases hcon : g.IsConnectedCoordinates x
    · exact ⟨{x}, by simp, fun c hc => by rw [Multiset.mem_singleton] at hc; exact hc ▸ ⟨hx, hcon⟩⟩
    obtain ⟨y, z, hy0, hz0, hy, hz, hsum⟩ := hsplit x hx hc ho h0 hcon
    have hoct := octagonCount_add y z
    rw [hsum] at hoct
    have hyx : y ≤ x := hsum ▸ le_self_add
    have hzx : z ≤ x := hsum ▸ le_add_self
    obtain ⟨L, hL, hL'⟩ := ih y (lt_of_le_of_ne hyx fun e => hz0 (by simpa [e] using hsum)) hy
      ((hc).mono hyx) (by omega)
    obtain ⟨M, hM, hM'⟩ := ih z (lt_of_le_of_ne hzx fun e => hy0 (by simpa [e] using hsum)) hz
      ((hc).mono hzx) (by omega)
    exact ⟨L + M, by rw [Multiset.sum_add, hL, hM, hsum],
      fun c hc => (Multiset.mem_add.1 hc).elim (hL' c) (hM' c)⟩

include hsplit in
/-- An indecomposable candidate is connected. -/
theorem IsSphereCandidate.isConnectedCoordinates {x : Fin n × Fin 10 → ℕ}
    (h : g.IsSphereCandidate x) (hi : IsIndecomposableSolution g.matchingEquations x) :
    g.IsConnectedCoordinates x := by
  by_contra hcon
  obtain ⟨y, z, hy0, hz0, hy, -, hsum⟩ := hsplit x h.1 h.2.1 h.2.2.1.le hi.1 hcon
  rcases hi.2.2 y hy (hsum ▸ le_self_add) with e | e
  · exact hy0 e
  · exact hz0 (by simpa [e] using hsum)

variable (hrev : g.HasNoReversedEdge)
  (hle : ∀ (c : Fin n × Fin 10 → ℕ) (χ : ℤ), SolvesAll g.matchingEquations c → IsCompatible c →
    octagonCount c ≤ 1 → g.IsConnectedCoordinates c → g.HasEulerCharacteristic c χ → χ ≤ 2)
  (hlink : ∀ c : Fin n × Fin 10 → ℕ, SolvesAll g.matchingEquations c → IsCompatible c →
    octagonCount c = 0 → g.IsConnectedCoordinates c → g.HasEulerCharacteristic c 2 →
      ∃ v, c = g.linkCoordinates v)
  (hbelow : ∀ (x : Fin n × Fin 10 → ℕ) (v : g.space), SolvesAll g.matchingEquations x →
    g.IsConnectedCoordinates x → g.linkCoordinates v ≠ 0 → g.linkCoordinates v ≤ x →
      g.linkCoordinates v = x)
  (hone : ∀ x c : Fin n × Fin 10 → ℕ, g.IsSphereCandidate x → g.IsConnectedCoordinates x →
    SolvesAll g.matchingEquations c → g.IsConnectedCoordinates c → octagonCount c = 0 → c ≤ x →
      ¬ g.HasEulerCharacteristic c 1)

include hrev hle hlink hbelow hone in
/-- The connected parts of a proper piece of a connected candidate: without an octagon their
Euler characteristics add up to at most zero; with one there is a part that is a candidate with
at least the Euler characteristic of the piece. -/
theorem euler_le_or_exists_candidate {x : Fin n × Fin 10 → ℕ} (hx : g.IsSphereCandidate x)
    (hxc : g.IsConnectedCoordinates x) (L : Multiset (Fin n × Fin 10 → ℕ)) :
    (∀ c ∈ L, SolvesAll g.matchingEquations c ∧ g.IsConnectedCoordinates c) → L.sum ≤ x →
      ∀ χ, g.HasEulerCharacteristic L.sum χ → χ ≤ 0 ∨
        ∃ d ∈ L, octagonCount d = 1 ∧ (χ ≤ 1 ∨ g.IsSphereCandidate d) := by
  induction L using Multiset.induction with
  | empty =>
    intro _ _ χ hχ
    left
    unfold HasEulerCharacteristic eulerTwice coordinateWeight at hχ
    simp [edgeCount, arcSum] at hχ
    omega
  | cons c L ih =>
    intro hL hLx χ hχ
    rw [Multiset.sum_cons] at hLx hχ
    obtain ⟨hc, hcc⟩ := hL c (Multiset.mem_cons_self c L)
    have hc' := (g.solvesAll_matchingEquations_iff c).1 hc
    obtain ⟨χc, hχc⟩ := g.exists_hasEulerCharacteristic hc'
    have hLsolves : SolvesAll g.matchingEquations L.sum := by
      have hmem : ∀ d ∈ L, SolvesAll g.matchingEquations d := fun d hd =>
        (hL d (Multiset.mem_cons_of_mem hd)).1
      clear ih hL hLx hχ
      induction L using Multiset.induction with
      | empty => intro r _; simp
      | cons d L ihL =>
        rw [Multiset.sum_cons]
        exact (g.solvesAll_matchingEquations_iff _).2 (g.arcSum_add_eq_partner
          ((g.solvesAll_matchingEquations_iff d).1 (hmem d (Multiset.mem_cons_self d L)))
          ((g.solvesAll_matchingEquations_iff _).1
            (ihL fun e he => hmem e (Multiset.mem_cons_of_mem he))))
    obtain ⟨χL, hχL⟩ := g.exists_hasEulerCharacteristic
      ((g.solvesAll_matchingEquations_iff _).1 hLsolves)
    obtain rfl := hχ.unique g (HasEulerCharacteristic.add g hrev hc' hχc hχL)
    have hcx : c ≤ x := le_self_add.trans hLx
    have hcc' := (hx.2.1).mono hcx
    have hLle : L.sum ≤ x := le_add_self.trans hLx
    have hcount : octagonCount c + octagonCount L.sum ≤ 1 := by
      have h1 : octagonCount (c + L.sum) ≤ octagonCount x := Finset.sum_le_sum fun t _ =>
        Nat.add_le_add (Nat.add_le_add (hLx _) (hLx _)) (hLx _)
      rw [octagonCount_add, hx.2.2.1] at h1
      exact h1
    have ihL := ih (fun d hd => hL d (Multiset.mem_cons_of_mem hd)) hLle χL hχL
    rcases Nat.eq_zero_or_pos (octagonCount c) with hco | hco
    · have hχc0 : χc ≤ 0 := by
        have h2 := hle c χc hc hcc' (by omega) hcc hχc
        have hne2 : χc ≠ 2 := by
          rintro rfl
          obtain ⟨v, rfl⟩ := hlink c hc hcc' hco hcc hχc
          have := hbelow x v hx.1 hxc (fun e => by
            obtain ⟨⟨p, hp⟩, -⟩ := hcc
            simp [e] at hp) hcx
          have h1 := hx.2.2.1
          rw [← this, hco] at h1
          exact absurd h1 (by decide)
        have hne1 : χc ≠ 1 := by
          rintro rfl
          exact hone x c hx hxc hc hcc hco hcx hχc
        omega
      rcases ihL with h | ⟨d, hd, hdo, h | h⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨d, Multiset.mem_cons_of_mem hd, hdo, Or.inl (by omega)⟩
      · exact Or.inr ⟨d, Multiset.mem_cons_of_mem hd, hdo, Or.inr h⟩
    · have hχL0 : χL ≤ 0 := by
        rcases ihL with h | ⟨d, hd, hdo, -⟩
        · exact h
        · have hdle : d ≤ L.sum := Multiset.single_le_sum (fun _ _ => zero_le) d hd
          have : octagonCount d ≤ octagonCount L.sum := Finset.sum_le_sum fun t _ =>
            Nat.add_le_add (Nat.add_le_add (hdle _) (hdle _)) (hdle _)
          omega
      have h2 := hle c χc hc hcc' (by omega) hcc hχc
      refine Or.inr ⟨c, Multiset.mem_cons_self c L, by omega, ?_⟩
      rcases lt_or_eq_of_le h2 with h | rfl
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hc, hcc', by omega, hχc⟩

include hsplit hrev hle hlink hbelow hone in
/-- If there are coordinates of an octagonal sphere, some are indecomposable solutions. -/
theorem exists_indecomposable_sphereCoordinates
    (h : ∃ x, g.IsSphereCandidate x ∧ g.IsConnectedCoordinates x) :
    ∃ x, g.IsSphereCandidate x ∧ g.IsConnectedCoordinates x ∧
      IsIndecomposableSolution g.matchingEquations x := by
  classical
  let P (m : ℕ) : Prop := ∃ x, g.IsSphereCandidate x ∧ g.IsConnectedCoordinates x ∧ ∑ i, x i = m
  have hP : ∃ m, P m := let ⟨x, h1, h2⟩ := h; ⟨_, x, h1, h2, rfl⟩
  obtain ⟨x, hx, hxc, hxm⟩ := Nat.find_spec hP
  have hmin : ∀ d, g.IsSphereCandidate d → g.IsConnectedCoordinates d →
      ∑ i, x i ≤ ∑ i, d i := fun d h1 h2 => hxm.trans_le (Nat.find_min' hP ⟨d, h1, h2, rfl⟩)
  have hx0 : x ≠ 0 := fun e => by
    have h1 := hx.2.2.1
    simp [e, octagonCount] at h1
  refine ⟨x, hx, hxc, hx0, hx.1, fun y hy hyx => ?_⟩
  by_contra hne
  push Not at hne
  -- a proper part with Euler characteristic two would contain a smaller sphere
  have key : ∀ a, SolvesAll g.matchingEquations a → a ≤ x → a ≠ x → ∀ χ,
      g.HasEulerCharacteristic a χ → χ ≤ 1 ∧ (octagonCount a = 0 → χ ≤ 0) := by
    intro a ha hax hane χ hχ
    have hao : octagonCount a ≤ 1 := hx.2.2.1 ▸ Finset.sum_le_sum fun t _ =>
      Nat.add_le_add (Nat.add_le_add (hax _) (hax _)) (hax _)
    obtain ⟨L, rfl, hL⟩ := g.exists_eq_sum_connected hsplit a ha ((hx.2.1).mono hax) hao
    rcases g.euler_le_or_exists_candidate hrev hle hlink hbelow hone hx hxc L hL hax χ hχ with
      h | ⟨d, hd, hdo, h⟩
    · exact ⟨by omega, fun _ => h⟩
    · have hdle : d ≤ L.sum := Multiset.single_le_sum (fun _ _ => zero_le) d hd
      rcases h with h | h
      · refine ⟨h, fun h0 => ?_⟩
        have : octagonCount d ≤ octagonCount L.sum := Finset.sum_le_sum fun t _ =>
          Nat.add_le_add (Nat.add_le_add (hdle _) (hdle _)) (hdle _)
        omega
      · refine absurd (hmin d h (hL d hd).2) (not_le.2 ?_)
        exact (Finset.sum_le_sum fun i _ => hdle i).trans_lt (sum_lt_sum_of_le_of_ne hax hane)
  have hy' := (g.solvesAll_matchingEquations_iff y).1 hy
  have hzs : SolvesAll g.matchingEquations (x - y) := hx.1.sub hy hyx
  have hz' := (g.solvesAll_matchingEquations_iff (x - y)).1 hzs
  have hzx : x - y ≤ x := fun i => Nat.sub_le (x i) (y i)
  have hyz : y + (x - y) = x := funext fun i => Nat.add_sub_of_le (hyx i)
  have hzne : x - y ≠ x := fun e => hne.1 (funext fun i => by
    have h1 : x i - y i = x i := congrFun e i
    have h2 : y i ≤ x i := hyx i
    show y i = 0
    omega)
  obtain ⟨χy, hχy⟩ := g.exists_hasEulerCharacteristic hy'
  obtain ⟨χz, hχz⟩ := g.exists_hasEulerCharacteristic hz'
  have hsum := HasEulerCharacteristic.add g hrev hy' hχy hχz
  rw [hyz] at hsum
  have htwo := hx.2.2.2.unique g hsum
  have hoct := octagonCount_add y (x - y)
  rw [hyz, hx.2.2.1] at hoct
  obtain ⟨h1, h1'⟩ := key y hy hyx hne.2 χy hχy
  obtain ⟨h2, h2'⟩ := key (x - y) hzs hzx hzne χz hχz
  rcases Nat.eq_zero_or_pos (octagonCount y) with e | e
  · have := h1' e
    omega
  · have := h2' (by omega)
    omega

end TetrahedralGluing

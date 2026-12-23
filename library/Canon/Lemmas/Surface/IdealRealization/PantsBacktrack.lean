/-
A closed curve which crosses a pants curve twice in a row is not minimal.
-/
import Canon.Lemmas.Surface.IdealRealization.PantsMixedCone

/-!
# Crossing a pants curve twice in a row

Let `T` be a triangulation of a surface `S` by the pattern of a pants decomposition, with one
vertex on each pants curve, and `lam` its restriction to the complement `U` of the vertices.
The pants curves are walls of `S` (`Surface.PuncturedIdealTriangulation.exists_pantsWalls`), and
a transport with values in the free group on the pants curves reads off, along a closed curve
which is cut at the edges of `lam`, one letter at each cut time on a loop: the pants curve,
with the colour of the pair of pants which the curve enters.

If two consecutive cut times on loops are on the same pants curve, the curve enters a pair of
pants and leaves it through the curve through which it came, the two letters cancel, and the
transport along a period is the element of a word with two letters of this pants curve less
than the curve has cut times on its loop.  A triangular curve of the mixed cone has a reduced
wall itinerary, so it has at most as many letters of every pants curve as any conjugate word:
it has at least two cut times less on this loop than a freely homotopic cut curve which
crosses the pants curve twice in a row.

## Main statements

* `Surface.ncard_setOf_le_lt_add_eq_of_periodic`: a periodic property of integers holds equally
  often in every window of the length of a period.
* `Surface.IdealTriangulation.IsCutStructure.alongCurve_eq_mk_of_side_eq_inl`,
  `Surface.IdealTriangulation.IsCutStructure.alongCurve_eq_one_of_not_isLeft`: the transport
  from the middle of a piece of a cut curve to the middle of the next one.
* `Surface.IdealTriangulation.IsCutStructure.exists_word_alongCurve`: the transport along
  consecutive pieces of a cut curve is the element of a word with one letter for each cut time
  on a loop.
* `Surface.IdealTriangulation.IsNormalSystem.ncard_add_two_le_of_loopHomotopic_of_mixedCone`:
  a curve of a triangular system of the mixed cone has at least two cut times less on the loop
  of a pants curve than a freely homotopic cut curve with two consecutive cut times on this
  loop.
-/

open scoped Manifold ContDiff Topology
open Set Sum TopologicalSpace

noncomputable section

namespace Surface

/-- A property of integers of period `m` holds as often between `d` and `d + m` as between `0`
and `m`. -/
theorem ncard_setOf_le_lt_add_eq_of_periodic {p : ℤ → Prop} {m : ℕ} (hm : 0 < m)
    (hp : ∀ k, p (k + m) ↔ p k) (d : ℤ) :
    {k : ℤ | d ≤ k ∧ k < d + m ∧ p k}.ncard = {k : ℤ | 0 ≤ k ∧ k < m ∧ p k}.ncard := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have hpz : ∀ (z : ℤ) (k : ℤ), p (k + z * m) ↔ p k := by
    intro z
    induction z using Int.induction_on with
    | zero => intro k; rw [zero_mul, add_zero]
    | succ z ih =>
      intro k
      rw [show k + ((z : ℤ) + 1) * m = k + z * m + m by ring, hp, ih]
    | pred z ih =>
      intro k
      rw [← hp (k + (-(z : ℤ) - 1) * m), show k + (-(z : ℤ) - 1) * m + m = k + -(z : ℤ) * m by ring,
        ih]
  refine Set.ncard_congr (fun k _ => k % m) (fun k hk => ?_) (fun k k' hk hk' h => ?_)
    fun r hr => ?_
  · refine ⟨Int.emod_nonneg _ hm'.ne', Int.emod_lt_of_pos _ hm', ?_⟩
    have e : k % m = k + -(k / m) * m := by
      have := Int.emod_add_mul_ediv k m
      linarith
    rw [e, hpz]
    exact hk.2.2
  · obtain ⟨z, hz⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 h)
    have h1 := hk.1
    have h2 := hk.2.1
    have h3 := hk'.1
    have h4 := hk'.2.1
    have hz0 : z = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (m : ℤ) * z ≤ m * (-1) := by nlinarith
        omega
      · have : (m : ℤ) * 1 ≤ m * z := by nlinarith
        omega
    rw [hz0, mul_zero] at hz
    omega
  · have e : d + (r - d) % m = r + -((r - d) / m) * m := by
      have := Int.emod_add_mul_ediv (r - d) m
      linarith
    refine ⟨d + (r - d) % m, ⟨?_, ?_, ?_⟩, ?_⟩
    · have := Int.emod_nonneg (r - d) hm'.ne'
      omega
    · have := Int.emod_lt_of_pos (r - d) hm'
      omega
    · rw [e, hpz]
      exact hr.2.2
    · rw [e, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr.1 hr.2.1]

namespace IdealTriangulation

variable {P Γ : Type*} [DecidableEq Γ] {S : Type*} [TopologicalSpace S] {U : Opens S}
  {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)} {Q : PantsPattern P Γ}
  {μ s : Γ → S → ℝ}

section Piece

variable {δ : ℝ → U} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → P × (Bool ⊕ Fin 3)}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} {W : Γ → Set S}
  {τ : PathTransport S (FreeGroup Γ)}

/-- Between the middles of two consecutive pieces of a cut curve in the triangulation of a
pants pattern, the mass at a curve is `1` at most at the cut time between them. -/
private theorem IsCutStructure.eq_of_mass_eq_one (h : lam.IsCutStructure δ m t f a b y)
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    {k : ℤ} {x : ℝ} (hx : x ∈ Icc ((t (k - 1) + t k) / 2) ((t k + t (k + 1)) / 2)) {c : Γ}
    (hc : μ c (δ x : S) = 1) : x = t k ∧ lam.side (f k) (a k) = inl c := by
  have h1 : t (k - 1) < t k := h.strictMono (by omega)
  have h2 : t k < t (k + 1) := h.strictMono (by omega)
  rcases lt_or_ge x (t k) with hlt | hge
  · have hx' : x ∈ Ico (t (k - 1)) (t (k - 1 + 1)) := by
      rw [sub_add_cancel]
      exact ⟨by linarith [hx.1], hlt⟩
    have := ((h.mass_eq_one_iff hlam hμ c hx').1 hc).1
    linarith [hx.1]
  · exact (h.mass_eq_one_iff hlam hμ c ⟨hge, by linarith [hx.2]⟩).1 hc

/-- **The letter of a cut time on a loop.**  The transport from the middle of a piece of a cut
curve in the triangulation of a pants pattern to the middle of the next piece, when the cut
time between them is on the loop of the pants curve `c`: the letter of `c`, with the colour of
the pair of pants which the curve enters. -/
theorem IsCutStructure.alongCurve_eq_mk_of_side_eq_inl (h : lam.IsCutStructure δ m t f a b y)
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    (hW : IsWallSystem (fun c => {z | μ c z = 1}) W s)
    (hτU : τ.IsPotentialOn (⋃ c, {z | μ c z = 1})ᶜ fun _ => 1)
    (hτW : τ.IsPotentialOn (⋃ c, W c) (wallSide W s))
    (hc : Continuous fun u => (δ u : S)) {c : Γ} {k : ℤ} (hk : lam.side (f k) (a k) = inl c) :
    τ.alongCurve hc ((t (k - 1) + t k) / 2) ((t k + t (k + 1)) / 2) =
      FreeGroup.mk [(c, !Q.colour (f k).1)] := by
  have h1 : t (k - 1) < t k := h.strictMono (by omega)
  have h2 : t k < t (k + 1) := h.strictMono (by omega)
  refine hW.alongCurve_eq_of_crossing hτU hτW hc (x₀ := t k) (by linarith) (by linarith)
    (fun x hx hxK => ?_) ?_ ?_ ?_
  · obtain ⟨c', hc'⟩ := mem_iUnion.1 hxK
    exact (h.eq_of_mass_eq_one hlam hμ hx hc').1
  · exact (h.mass_eq_one_iff hlam hμ c ⟨le_rfl, h2⟩).2 ⟨rfl, hk⟩
  · have hb : lam.side (f (k - 1)) (b (k - 1)) = inl c := by
      have := h.side_eq (k - 1)
      rw [sub_add_cancel] at this
      rw [this, hk]
    have hne := h.side_ne (k - 1)
    rw [sub_add_cancel] at hne
    have hcol : Q.colour (f (k - 1)).1 ≠ Q.colour (f k).1 :=
      PantsPattern.colour_ne_of_side_eq_inl (by rw [← hlam]; exact hb)
        (by rw [← hlam]; exact hk) hne
    have hev := h.eventually_pos_iff_left hlam hμ hs hb
    rw [sub_add_cancel] at hev
    filter_upwards [hev] with x hx
    rw [hx]
    exact (by decide : ∀ u v : Bool, u ≠ v → (u = false ↔ (!v) = false)) _ _ hcol
  · filter_upwards [h.eventually_pos_iff_right hlam hμ hs hk] with x hx
    rw [hx]
    cases Q.colour (f k).1 <;> simp

/-- The transport from the middle of a piece of a cut curve in the triangulation of a pants
pattern to the middle of the next piece is trivial when the cut time between them is not on a
loop. -/
theorem IsCutStructure.alongCurve_eq_one_of_not_isLeft (h : lam.IsCutStructure δ m t f a b y)
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hτU : τ.IsPotentialOn (⋃ c, {z | μ c z = 1})ᶜ fun _ => 1)
    (hc : Continuous fun u => (δ u : S)) {k : ℤ} (hk : ¬ (lam.side (f k) (a k)).isLeft) :
    τ.alongCurve hc ((t (k - 1) + t k) / 2) ((t k + t (k + 1)) / 2) = 1 := by
  have h1 : t (k - 1) < t k := h.strictMono (by omega)
  have h2 : t k < t (k + 1) := h.strictMono (by omega)
  rw [τ.alongCurve_eq_of_isPotentialOn hc hτU, inv_one, one_mul]
  intro x hx hxK
  rw [uIcc_of_le (by linarith)] at hx
  obtain ⟨c', hc'⟩ := mem_iUnion.1 hxK
  have := (h.eq_of_mass_eq_one hlam hμ hx hc').2
  rw [this] at hk
  exact hk rfl

/-- The transport along consecutive pieces of a cut curve in the triangulation of a pants
pattern is trivial when none of the cut times between them is on a loop. -/
theorem IsCutStructure.alongCurve_eq_one_of_forall_not_isLeft
    (h : lam.IsCutStructure δ m t f a b y) (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hτU : τ.IsPotentialOn (⋃ c, {z | μ c z = 1})ᶜ fun _ => 1)
    (hc : Continuous fun u => (δ u : S)) (k : ℤ) (n : ℕ)
    (hno : ∀ l : ℕ, 0 < l → l ≤ n → ¬ (lam.side (f (k + l)) (a (k + l))).isLeft) :
    τ.alongCurve hc ((t k + t (k + 1)) / 2) ((t (k + n) + t (k + n + 1)) / 2) = 1 := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero]
    exact τ.alongCurve_self hc _
  | succ n ih =>
    have e1 : k + ((n + 1 : ℕ) : ℤ) = k + n + 1 := by push_cast; ring
    have e2 : k + n + 1 - 1 = k + n := by ring
    have hstep := h.alongCurve_eq_one_of_not_isLeft hlam hμ hτU hc
      (k := k + n + 1) (by rw [← e1]; exact hno (n + 1) (by omega) le_rfl)
    rw [e2] at hstep
    rw [e1, ← τ.alongCurve_mul hc _ ((t (k + n) + t (k + n + 1)) / 2), hstep, mul_one]
    exact ih fun l hl hln => hno l hl (by omega)

open Classical in
/-- **The word of a cut curve.**  The transport along consecutive pieces of a cut curve in the
triangulation of a pants pattern is the element of a word which has, for every pants curve, as
many letters of this curve as there are cut times on its loop between the pieces. -/
theorem IsCutStructure.exists_word_alongCurve (h : lam.IsCutStructure δ m t f a b y)
    (hlam : lam.side = Q.side)
    (hμ : ∀ c g (x : idealTriangle), μ c (lam.faceMap g x : S) =
      ∑ k, if Q.vert g k = c then (x : Fin 3 → ℝ) k else 0)
    (hs : ∀ c g (x : idealTriangle), 1 / 2 < μ c (lam.faceMap g x : S) →
      s c (lam.faceMap g x : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g x : S)))
    (hW : IsWallSystem (fun c => {z | μ c z = 1}) W s)
    (hτU : τ.IsPotentialOn (⋃ c, {z | μ c z = 1})ᶜ fun _ => 1)
    (hτW : τ.IsPotentialOn (⋃ c, W c) (wallSide W s))
    (hc : Continuous fun u => (δ u : S)) (k : ℤ) (n : ℕ) :
    ∃ L : List (Γ × Bool),
      FreeGroup.mk L =
        τ.alongCurve hc ((t k + t (k + 1)) / 2) ((t (k + n) + t (k + n + 1)) / 2) ∧
      ∀ c, L.countP (fun x => decide (x.1 = c)) =
        {l : ℤ | k < l ∧ l ≤ k + n ∧ lam.side (f l) (a l) = inl c}.ncard := by
  induction n with
  | zero =>
    refine ⟨[], ?_, fun c => ?_⟩
    · rw [Nat.cast_zero, add_zero, τ.alongCurve_self hc]
      rfl
    · have : {l : ℤ | k < l ∧ l ≤ k + ((0 : ℕ) : ℤ) ∧ lam.side (f l) (a l) = inl c} = ∅ := by
        ext l
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        omega
      rw [this, ncard_empty]
      rfl
  | succ n ih =>
    obtain ⟨L, hL, hcount⟩ := ih
    have e1 : k + ((n + 1 : ℕ) : ℤ) = k + n + 1 := by push_cast; ring
    have e2 : k + n + 1 - 1 = k + n := by ring
    have hfin : ∀ c, {l : ℤ | k < l ∧ l ≤ k + n ∧ lam.side (f l) (a l) = inl c}.Finite :=
      fun c => (Set.finite_Ioc k (k + n)).subset fun l hl => ⟨hl.1, hl.2.1⟩
    by_cases hleft : (lam.side (f (k + n + 1)) (a (k + n + 1))).isLeft
    · obtain ⟨c', hc'⟩ : ∃ c', lam.side (f (k + n + 1)) (a (k + n + 1)) = inl c' :=
        ⟨_, (Sum.inl_getLeft _ hleft).symm⟩
      have hstep := h.alongCurve_eq_mk_of_side_eq_inl hlam hμ hs hW hτU hτW hc hc'
      rw [e2] at hstep
      refine ⟨L ++ [(c', !Q.colour (f (k + n + 1)).1)], ?_, fun c => ?_⟩
      · rw [← FreeGroup.mul_mk, hL, ← hstep, τ.alongCurve_mul hc, e1]
      · rw [List.countP_append, hcount c, e1]
        by_cases hcc : c' = c
        · have hset : {l : ℤ | k < l ∧ l ≤ k + n + 1 ∧ lam.side (f l) (a l) = inl c} =
              insert (k + n + 1)
                {l : ℤ | k < l ∧ l ≤ k + n ∧ lam.side (f l) (a l) = inl c} := by
            ext l
            simp only [Set.mem_ofPred_eq, mem_insert_iff]
            constructor
            · rintro ⟨h1, h2, h3⟩
              by_cases hl : l = k + n + 1
              · exact Or.inl hl
              · exact Or.inr ⟨h1, by omega, h3⟩
            · rintro (rfl | ⟨h1, h2, h3⟩)
              · exact ⟨by omega, le_rfl, by rw [hc', hcc]⟩
              · exact ⟨h1, by omega, h3⟩
          rw [hset, ncard_insert_of_notMem (fun hmem => by have := hmem.2.1; omega) (hfin c)]
          simp [hcc]
        · have hset : {l : ℤ | k < l ∧ l ≤ k + n + 1 ∧ lam.side (f l) (a l) = inl c} =
              {l : ℤ | k < l ∧ l ≤ k + n ∧ lam.side (f l) (a l) = inl c} := by
            ext l
            simp only [Set.mem_ofPred_eq]
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨h1, ?_, h3⟩
              by_contra hl
              have hl' : l = k + n + 1 := by omega
              rw [hl', hc', inl.injEq] at h3
              exact hcc h3
            · rintro ⟨h1, h2, h3⟩
              exact ⟨h1, by omega, h3⟩
          rw [hset]
          simp [hcc]
    · have hstep := h.alongCurve_eq_one_of_not_isLeft hlam hμ hτU hc hleft
      rw [e2] at hstep
      refine ⟨L, ?_, fun c => ?_⟩
      · rw [e1, ← τ.alongCurve_mul hc _ ((t (k + n) + t (k + n + 1)) / 2)
          ((t (k + n + 1) + t (k + n + 1 + 1)) / 2), hstep, mul_one]
        exact hL
      · have hset : {l : ℤ | k < l ∧ l ≤ k + ((n + 1 : ℕ) : ℤ) ∧ lam.side (f l) (a l) = inl c} =
            {l : ℤ | k < l ∧ l ≤ k + n ∧ lam.side (f l) (a l) = inl c} := by
          ext l
          simp only [Set.mem_ofPred_eq, e1]
          constructor
          · rintro ⟨h1, h2, h3⟩
            refine ⟨h1, ?_, h3⟩
            by_contra hl
            have hl' : l = k + n + 1 := by omega
            rw [hl'] at h3
            rw [h3] at hleft
            exact hleft rfl
          · rintro ⟨h1, h2, h3⟩
            exact ⟨h1, by omega, h3⟩
        rw [hset]
        exact hcount c

omit [DecidableEq Γ] in
/-- The pieces of a cut curve in the triangulation of a pants pattern between two cut times
with no cut time on a loop between them lie in one pair of pants. -/
theorem IsCutStructure.fst_eq_of_forall_not_isLeft (h : lam.IsCutStructure δ m t f a b y)
    (hlam : lam.side = Q.side) {k₀ : ℤ} {L : ℕ}
    (hmid : ∀ l : ℕ, 0 < l → l < L → ¬ (lam.side (f (k₀ + l)) (a (k₀ + l))).isLeft) (l : ℕ)
    (hl : l < L) : (f (k₀ + l)).1 = (f k₀).1 := by
  induction l with
  | zero => rw [Nat.cast_zero, add_zero]
  | succ l ih =>
    have ih' := ih (by omega)
    have hnot := hmid (l + 1) (by omega) hl
    have e : k₀ + ((l + 1 : ℕ) : ℤ) = k₀ + l + 1 := by push_cast; ring
    rw [e] at hnot ⊢
    have hse := h.side_eq (k₀ + l)
    rw [hlam, PantsPattern.side_eq, PantsPattern.side_eq] at hse
    rw [hlam, PantsPattern.side_eq] at hnot
    rcases h1 : PantsPattern.localSide (Q.colour (f (k₀ + l + 1)).1) (f (k₀ + l + 1)).2
      (a (k₀ + l + 1)) with j | x1
    · rw [h1] at hnot
      exact absurd rfl hnot
    · rcases h2 : PantsPattern.localSide (Q.colour (f (k₀ + l)).1) (f (k₀ + l)).2
        (b (k₀ + l)) with j | x2
      · rw [h1, h2] at hse
        exact absurd hse (by simp)
      · rw [h1, h2] at hse
        simp only [Sum.map_inr, inr.injEq, Prod.mk.injEq] at hse
        rw [← hse.1]
        exact ih'

end Piece

variable [ChartedSpace (EuclideanHalfSpace 2) S] [Finite Γ] {V : Set S} {n : ℕ}
  {γ : Fin n → ℝ → U} {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → P × (Bool ⊕ Fin 3)}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}
  {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- **A curve which crosses a pants curve twice in a row is not minimal.**  Let `T` be a
triangulation of the surface `S` by a pants pattern and `lam` its restriction to the complement
`U` of the vertices.  Let a normal curve system of `lam`, cut at the edges, have corner numbers
`x` in the mixed cone, positive on the loops and with the triangle inequalities in every pair
of pants.  Let `δ` be a closed curve of `U`, cut at the edges of `lam`, which is freely
homotopic in `S` to a curve of the system and has two cut times on the loop of the pants curve
`c` with no cut time on a loop between them: it enters a pair of pants through `c` and leaves
it through `c`.  Then the curve of the system has at least two cut times less on the loop of
`c`, in a period, than `δ`. -/
theorem IsNormalSystem.ncard_add_two_le_of_loopHomotopic_of_mixedCone
    (T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool))
    (hT : T.side = Q.side) (hlam : lam.side = Q.side)
    (hface : ∀ g (z : idealTriangle), (lam.faceMap g z : S) = T.faceMap g (toSimplex z))
    (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard = x g k + x g (k + 1))
    (hcone : ∀ p j, x (p, inr j) 1 = 0) (hpos : ∀ p j, 0 < x (p, inr j) 2)
    (htri : ∀ p j, x (p, inr j) 2 ≤ x (p, inr (j + 1)) 2 + x (p, inr (j + 2)) 2)
    (i : Fin n) {δ : ℝ → U} {m' : ℕ} {t' : ℤ → ℝ} {f' : ℤ → P × (Bool ⊕ Fin 3)}
    {a' b' : ℤ → Fin 3} {y' : ℤ → ℝ → Fin 3 → ℝ}
    (hδ : lam.IsCutStructure δ m' t' f' a' b' y')
    (hH : LoopHomotopic (fun τ => (γ i τ : S)) fun τ => (δ τ : S)) {c : Γ} {k₀ : ℤ} {L : ℕ}
    (hL : 0 < L) (h0 : lam.side (f' k₀) (a' k₀) = inl c)
    (h1 : lam.side (f' (k₀ + L)) (a' (k₀ + L)) = inl c)
    (hmid : ∀ l : ℕ, 0 < l → l < L → ¬ (lam.side (f' (k₀ + l)) (a' (k₀ + l))).isLeft) :
    {k : ℤ | 0 ≤ k ∧ k < m i ∧ lam.side (f i k) (a i k) = inl c}.ncard + 2 ≤
      {k : ℤ | 0 ≤ k ∧ k < m' ∧ lam.side (f' k) (a' k) = inl c}.ncard := by
  classical
  obtain ⟨μ, s, hμT, hsT, hW⟩ := T.exists_pantsWalls Q hT
  have hμ : ∀ c g (z : idealTriangle), μ c (lam.faceMap g z : S) =
      ∑ k, if Q.vert g k = c then (z : Fin 3 → ℝ) k else 0 := fun c g z => by
    rw [hface, hμT]
    rfl
  have hs : ∀ c g (z : idealTriangle), 1 / 2 < μ c (lam.faceMap g z : S) →
      s c (lam.faceMap g z : S) =
        (if Q.colour g.1 then -1 else 1) * (1 - μ c (lam.faceMap g z : S)) := fun c g z => by
    rw [hface]
    exact hsT c g (toSimplex z)
  obtain ⟨m₀, t₀, j₀, ε₀, hI, -, hcount⟩ :=
    hn.exists_isWallItinerary_forall_ne_of_mixedCone hcs hlam hμ hs hN hcone hpos htri i
  obtain ⟨τ, hτU, hτW⟩ := hW.exists_transport
  obtain ⟨H, hHc, hH0, hH1, hHper⟩ := id hH
  have hc : Continuous fun u => (γ i u : S) := by
    have : (fun u => (γ i u : S)) = fun u => H (0, u) := funext fun u => (hH0 u).symm
    rw [this]
    exact hHc.comp (continuous_const.prodMk continuous_id)
  have hc' : Continuous fun u => (δ u : S) := by
    have : (fun u => (δ u : S)) = fun u => H (1, u) := funext fun u => (hH1 u).symm
    rw [this]
    exact hHc.comp (continuous_const.prodMk continuous_id)
  have hp : Function.Periodic (fun u => (γ i u : S)) 1 := fun u => by
    rw [← hH0, ← hH0, hHper]
  have hp' : Function.Periodic (fun u => (δ u : S)) 1 := fun u => by
    rw [← hH1, ← hH1, hHper]
  -- the pieces between the two cut times lie in one pair of pants
  have hpants := hδ.fst_eq_of_forall_not_isLeft hlam hmid
  have eL : k₀ + ((L - 1 : ℕ) : ℤ) = k₀ + L - 1 := by
    rw [Nat.cast_sub hL]
    push_cast
    ring
  have hcol : Q.colour (f' k₀).1 ≠ Q.colour (f' (k₀ + L)).1 := by
    have hb : lam.side (f' (k₀ + L - 1)) (b' (k₀ + L - 1)) = inl c := by
      have := hδ.side_eq (k₀ + L - 1)
      rw [sub_add_cancel] at this
      rw [this, h1]
    have hne := hδ.side_ne (k₀ + L - 1)
    rw [sub_add_cancel] at hne
    have h3 := PantsPattern.colour_ne_of_side_eq_inl (by rw [← hlam]; exact hb)
      (by rw [← hlam]; exact h1) hne
    have h4 := hpants (L - 1) (by omega)
    rw [eL] at h4
    rwa [h4] at h3
  -- the second cut time lies in the period of the first
  have hLm : L < m' := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.1 hle) with hlt | heq
    · refine hmid m' hδ.pos hlt ?_
      rw [hδ.f_add, hδ.a_add, h0]
      rfl
    · rw [← heq, hδ.f_add] at hcol
      exact hcol rfl
  -- the transport along the period which starts before the first cut time
  have hfirst := hδ.alongCurve_eq_mk_of_side_eq_inl hlam hμ hs hW hτU hτW hc' h0
  have hsecond := hδ.alongCurve_eq_mk_of_side_eq_inl hlam hμ hs hW hτU hτW hc' h1
  have hbetween := hδ.alongCurve_eq_one_of_forall_not_isLeft hlam hμ hτU hc' k₀ (L - 1)
    fun l hl hlL => hmid l hl (by omega)
  rw [eL] at hbetween
  obtain ⟨Lw, hLw, hLcount⟩ :=
    hδ.exists_word_alongCurve hlam hμ hs hW hτU hτW hc' (k₀ + L) (m' - L - 1)
  have eM : k₀ + L + ((m' - L - 1 : ℕ) : ℤ) = k₀ - 1 + m' := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [eM] at hLw
  have eT : (t' (k₀ - 1 + m') + t' (k₀ - 1 + m' + 1)) / 2 = (t' (k₀ - 1) + t' k₀) / 2 + 1 := by
    rw [show k₀ - 1 + (m' : ℤ) + 1 = k₀ + m' by ring, hδ.t_add, hδ.t_add]
    ring
  rw [eT] at hLw
  have hcancel : FreeGroup.mk [(c, !Q.colour (f' k₀).1)] *
      FreeGroup.mk [(c, !Q.colour (f' (k₀ + L)).1)] = 1 := by
    have e : (!Q.colour (f' (k₀ + L)).1) = !(!Q.colour (f' k₀).1) := by
      revert hcol
      cases Q.colour (f' k₀).1 <;> cases Q.colour (f' (k₀ + L)).1 <;> simp
    rw [e]
    have e' : FreeGroup.mk [(c, !(!Q.colour (f' k₀).1))] =
        (FreeGroup.mk [(c, !Q.colour (f' k₀).1)])⁻¹ := by
      rw [FreeGroup.inv_mk]
      rfl
    rw [e', mul_inv_cancel]
  have hperiod : τ.alongCurve hc' ((t' (k₀ - 1) + t' k₀) / 2) ((t' (k₀ - 1) + t' k₀) / 2 + 1) =
      FreeGroup.mk Lw := by
    rw [hLw, ← τ.alongCurve_mul hc' _ ((t' (k₀ + L) + t' (k₀ + L + 1)) / 2),
      ← τ.alongCurve_mul hc' _ ((t' (k₀ + L - 1) + t' (k₀ + L)) / 2),
      ← τ.alongCurve_mul hc' _ ((t' k₀ + t' (k₀ + 1)) / 2), hfirst]
    have e3 : k₀ + L - 1 + 1 = k₀ + L := by ring
    rw [e3] at hbetween
    rw [hbetween, mul_one, hsecond, hcancel, one_mul]
  -- the reduced word of the curve of the system is conjugate to this word
  have hconj : IsConj (FreeGroup.mk (IsWallItinerary.word j₀ ε₀ m₀)) (FreeGroup.mk Lw) := by
    rw [← hperiod]
    have a3 := τ.isConj_alongCurve_add_one hc' hp' 0 ((t' (k₀ - 1) + t' k₀) / 2)
    rw [zero_add] at a3
    exact ((hI.isConj_mk_word_alongCurve hW hτU hτW hc hp).trans
      (τ.isConj_alongCurve_of_loopHomotopic hc hc' hH)).trans a3
  have hle := hI.isCyclicallyReduced_word.countP_le_of_isConj hconj fun x => decide (x.1 = c)
  have hword : (IsWallItinerary.word j₀ ε₀ m₀).countP (fun x => decide (x.1 = c)) =
      {k : ℤ | 0 ≤ k ∧ k < m₀ ∧ j₀ k = c}.ncard := by
    rw [← IsWallItinerary.countP_word j₀ ε₀ m₀ c]
    exact List.countP_congr fun x _ => by simp
  rw [hword, hcount c, hLcount c, eM] at hle
  -- the cut times of `δ` on the loop of `c` in the period which starts at the first one
  have hshift := ncard_setOf_le_lt_add_eq_of_periodic hδ.pos
    (p := fun k => lam.side (f' k) (a' k) = inl c) (fun k => by rw [hδ.f_add, hδ.a_add]) k₀
  have hfin : {l : ℤ | k₀ + L < l ∧ l ≤ k₀ - 1 + m' ∧ lam.side (f' l) (a' l) = inl c}.Finite :=
    (Set.finite_Ioc (k₀ + L) (k₀ - 1 + m')).subset fun l hl => ⟨hl.1, hl.2.1⟩
  have hset : {k : ℤ | k₀ ≤ k ∧ k < k₀ + m' ∧ lam.side (f' k) (a' k) = inl c} =
      insert k₀ (insert (k₀ + L)
        {l : ℤ | k₀ + L < l ∧ l ≤ k₀ - 1 + m' ∧ lam.side (f' l) (a' l) = inl c}) := by
    ext l
    simp only [Set.mem_ofPred_eq, mem_insert_iff]
    constructor
    · rintro ⟨h3, h4, h5⟩
      by_cases hl0 : l = k₀
      · exact Or.inl hl0
      · by_cases hlL : l = k₀ + L
        · exact Or.inr (Or.inl hlL)
        · refine Or.inr (Or.inr ⟨?_, by omega, h5⟩)
          by_contra hlt
          have hl' : k₀ + (((l - k₀).toNat : ℕ) : ℤ) = l := by
            rw [Int.toNat_of_nonneg (by omega)]
            ring
          refine hmid (l - k₀).toNat (by omega) (by omega) ?_
          rw [hl', h5]
          rfl
    · rintro (rfl | rfl | ⟨h3, h4, h5⟩)
      · exact ⟨le_rfl, by have := hδ.pos; omega, h0⟩
      · exact ⟨by omega, by omega, h1⟩
      · exact ⟨by omega, by omega, h5⟩
  rw [← hshift, hset, ncard_insert_of_notMem _ (hfin.insert _),
    ncard_insert_of_notMem (fun hmem => by have := hmem.1; omega) hfin]
  · omega
  · rintro (h3 | h3)
    · omega
    · have := h3.1
      omega

end IdealTriangulation

end Surface

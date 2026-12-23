/-
Counting circles in the resolutions of the trefoil diagrams.
-/
import Canon.Models.CableModels.TorusDiscs

/-!
# Circles in the resolutions of a trefoil diagram

A resolution of a torus diagram is made of six gaps of the picture, one between each pair of
consecutive discs, together with six arcs, two inside each disc.  This holds for any choice of
discs and arcs.  Gaps and arcs touch only at the twelve ends `(m, d)`, where `(m, d)` is the point
at which the passage at `sP m` leaves its disc in the direction `d`.  Hence the number of circles
is determined by the set of discs whose arcs join ends in the same direction.

## Main definitions

* `Khovanov.PlaneDiagram.CableModelsLift.gapOf`, `arcOf`: which gap and which arc meet at an end.
* `Khovanov.PlaneDiagram.CableModelsLift.circleLabel`: picks one gap on each circle.
* `Khovanov.PlaneDiagram.CableModelsLift.torusPt`: the crossings, indexed by `Fin 3`.

## Main results

* `Khovanov.PlaneDiagram.CableModelsLift.torus_ncomp_of_isResolution`: the count of circles.
* `Khovanov.PlaneDiagram.CableModelsLift.negTrefoil_numCircles`, `posTrefoil_numCircles`: the
  counts for the two trefoil diagrams.
-/

noncomputable section

namespace Khovanov.PlaneDiagram.CableModelsLift

open Set Real Relation

/-! ### Gaps and arcs as finite combinatorics -/

/-- The crossing that the `i`-th passage goes through. -/
def crossingOf (i : Fin 6) : Fin 3 where
  val := i.1 % 3
  isLt := Nat.mod_lt _ (by norm_num)

/-- True when the `i`-th passage is the later of the two through its crossing. -/
def branchOf (i : Fin 6) : Bool :=
  decide (3 ≤ i.1)

/-- The gap touching an end: a forward end starts the gap after its passage, a backward end
finishes the gap before it. -/
def gapOf (x : Fin 6 × Bool) : Fin 6 :=
  if x.2 then x.1 else x.1 - 1

/-- The arc touching an end.  An arc is named by its crossing and by the direction of its end on
the first branch; `par` records the crossings whose arcs join ends in equal directions. -/
def arcOf (par : Fin 3 → Bool) (x : Fin 6 × Bool) : Fin 3 × Bool :=
  (crossingOf x.1,
    if !branchOf x.1 || par (crossingOf x.1) then x.2 else !x.2)

/-- Whether some arc runs from one gap to the other. -/
def gapAdj (par : Fin 3 → Bool) (a b : Fin 6) : Bool :=
  decide (∃ x y : Fin 6 × Bool,
    gapOf x = a ∧ gapOf y = b ∧ arcOf par x = arcOf par y)

/-- Replace the label of each gap by the least label found on it and its neighbours. -/
def spread (par : Fin 3 → Bool) (lab : Fin 6 → Fin 6) (a : Fin 6) : Fin 6 :=
  (List.finRange 6).foldr
    (fun b acc => if gapAdj par a b then min (lab b) acc else acc) (lab a)

/-- The smallest gap lying on the same circle as a given gap. -/
def circleLabel (par : Fin 3 → Bool) : Fin 6 → Fin 6 :=
  (spread par)^[3] id

/-- Labels agree on gaps joined by an arc, each arc is met by some end, and there are
`2, 1, 2, 3` labels according as `0, 1, 2, 3` crossings join ends in equal directions. -/
theorem circleLabel_spec (par : Fin 3 → Bool) :
    (∀ a b, gapAdj par a b = true → circleLabel par a = circleLabel par b) ∧
    (∀ q, ∃ x, arcOf par x = q) ∧
    (Finset.univ.image (circleLabel par)).card =
      [2, 1, 2, 3].getD (Finset.univ.filter fun i => par i = true).card 0 := by
  revert par
  decide +kernel

/-- Following arcs, one can get from any gap to its label. -/
theorem eqvGen_circleLabel (par : Fin 3 → Bool) (a : Fin 6) :
    EqvGen (fun p q => gapAdj par p q = true) a (circleLabel par a) := by
  have least : ∀ x y z : Fin 6, EqvGen (fun p q => gapAdj par p q = true) x y →
      EqvGen (fun p q => gapAdj par p q = true) x z →
      EqvGen (fun p q => gapAdj par p q = true) x (min y z) := by
    intro x y z hy hz
    obtain e | e := min_choice y z <;> rw [e] <;> assumption
  have grow : ∀ lab : Fin 6 → Fin 6,
      (∀ x, EqvGen (fun p q => gapAdj par p q = true) x (lab x)) →
      ∀ x, EqvGen (fun p q => gapAdj par p q = true) x (spread par lab x) := by
    intro lab hlab x
    rw [spread]
    induction List.finRange 6 with
    | nil => exact hlab x
    | cons y ys ih =>
      rw [List.foldr_cons]
      split_ifs with hxy
      · exact least _ _ _ (EqvGen.trans _ _ _ (EqvGen.rel x y hxy) (hlab y)) ih
      · exact ih
  have many : ∀ (n : ℕ) (x : Fin 6),
      EqvGen (fun p q => gapAdj par p q = true) x ((spread par)^[n] id x) := by
    intro n
    induction n with
    | zero => exact fun x => EqvGen.refl x
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      exact grow _ ih x
  exact many 3 a

/-! ### Locating parameters on the curve -/

/-- Moving to the next passage adds a sixth of a period; this includes the step from the last
passage back to the first. -/
theorem torFun_sP_succ (r : ℝ) (i : Fin 6) (v : ℝ) :
    torFun r (sP (i + 1 : Fin 6).1 + v) = torFun r (sP i.1 + 1 / 6 + v) := by
  have wrap : ∀ j : Fin 6, (j + 1).1 = j.1 + 1 ∨ (j.1 = 5 ∧ (j + 1).1 = 0) := by decide
  rcases wrap i with h | ⟨h, h'⟩
  · refine congrArg (torFun r) ?_
    simp only [h, sP]
    push_cast
    ring
  · rw [← torFun_add_int r (sP (i + 1 : Fin 6).1 + v) 1]
    refine congrArg (torFun r) ?_
    simp only [h, h', sP]
    push_cast
    ring

/-- Modulo whole periods, each parameter falls into one of the six intervals that the passages
cut out. -/
theorem exists_between (r x : ℝ) :
    ∃ (i : Fin 6) (v : ℝ),
      0 ≤ v ∧ v < 1 / 6 ∧ torFun r x = torFun r (sP i.1 + v) := by
  obtain ⟨z, below, above⟩ :
      ∃ z : ℤ, (z : ℝ) ≤ 6 * x - 1 / 2 ∧ 6 * x - 1 / 2 < (z : ℝ) + 1 :=
    ⟨⌊6 * x - 1 / 2⌋, Int.floor_le _, Int.lt_floor_add_one _⟩
  obtain ⟨k, n, hk, hz⟩ : ∃ (k : ℕ) (n : ℤ), k < 6 ∧ z = 6 * n + (k : ℤ) :=
    ⟨(z % 6).toNat, z / 6, by omega, by omega⟩
  subst hz
  push_cast at below above
  refine ⟨⟨k, hk⟩, x - n - sP k, ?_, ?_, ?_⟩
  · simp only [sP]
    linarith
  · simp only [sP]
    linarith
  · calc
      torFun r x = torFun r (sP k + (x - n - sP k) + n) := congrArg (torFun r) (by ring)
      _ = torFun r (sP k + (x - n - sP k)) := torFun_add_int r _ n

/-- Modulo whole periods, the six intervals cut out by the passages are disjoint. -/
theorem between_unique {g : Fin 6} {g' : Fin 6} {u : ℝ} {u' : ℝ}
    (hb : 0 ≤ u ∧ u < 1 / 6) (hb' : 0 ≤ u' ∧ u' < 1 / 6) {n : ℤ}
    (hs : sP g'.1 + u' = sP g.1 + u + n) : g = g' ∧ u = u' := by
  rcases hb with ⟨b₀, b₁⟩
  rcases hb' with ⟨b₂, b₃⟩
  have lin := hs
  simp only [sP] at lin
  have upper : (g'.1 : ℤ) < (g.1 : ℤ) + 6 * n + 1 := by
    have real : ((g'.1 : ℤ) : ℝ) < (((g.1 : ℤ) + 6 * n + 1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_lt.1 real
  have lower : (g.1 : ℤ) + 6 * n - 1 < (g'.1 : ℤ) := by
    have real : (((g.1 : ℤ) + 6 * n - 1 : ℤ) : ℝ) < ((g'.1 : ℤ) : ℝ) := by
      push_cast
      linarith
    exact Int.cast_lt.1 real
  have l₁ := g.isLt
  have l₂ := g'.isLt
  have n0 : n = 0 := by omega
  have same : g = g' := Fin.ext (by omega)
  refine ⟨same, ?_⟩
  rw [n0, same, Int.cast_zero] at hs
  linarith

/-- The function `cos (6 π t)` has no zero strictly between two passages. -/
theorem cos6_between_ne (i : Fin 6) {v : ℝ} (hpos : 0 < v) (hlt : v < 1 / 6) :
    cos (6 * π * (sP i.1 + v)) ≠ 0 := by
  intro hz
  obtain ⟨k, hk, n, hn⟩ := exists_eq_sP_add_int hz
  have h0 : (0 : ℝ) ≤ 0 ∧ (0 : ℝ) < 1 / 6 := ⟨le_rfl, by norm_num⟩
  have hs : sP i.1 + v = sP (⟨k, hk⟩ : Fin 6).1 + 0 + n := by simpa using hn
  exact hpos.ne (between_unique h0 ⟨hpos.le, hlt⟩ hs).2

/-- Modulo whole periods, a point strictly between two passages has a single parameter above
it. -/
theorem eq_of_between {c : ℝ} {g : Fin 6} {g' : Fin 6} {u : ℝ} {u' : ℝ}
    (hin : 0 < u ∧ u < 1 / 6) (hin' : 0 ≤ u' ∧ u' < 1 / 6)
    (hpt : (torFun c (sP g.1 + u)).1 = (torFun c (sP g'.1 + u')).1) :
    g = g' ∧ u = u' := by
  rcases torFun_proj_eq hpt with ⟨n, hn⟩ | ⟨hz, -⟩
  · exact between_unique ⟨le_of_lt hin.1, hin.2⟩ hin' hn
  · exact absurd hz (cos6_between_ne g hin.1 hin.2)

/-- The `i`-th crossing, as a point of the plane. -/
def torusPt (r : ℝ) (i : Fin 3) : ℝ × ℝ :=
  (torFun r (sP i.1)).1

/-- Different indices give different crossings. -/
theorem torusPt_injective (r : ℝ) : Function.Injective (torusPt r) := by
  intro i j hij
  have hpt : (torFun r (sP i.1)).1 = (torFun r (sP j.1)).1 := hij
  have hi := i.isLt
  have hj := j.isLt
  rcases torFun_proj_eq hpt with ⟨n, hn⟩ | ⟨-, n, hn⟩
  · simp only [sP] at hn
    have real : ((j.1 : ℤ) : ℝ) = (((i.1 : ℤ) + 6 * n : ℤ) : ℝ) := by
      push_cast
      linarith
    have whole := Int.cast_inj.1 real
    exact Fin.ext (by omega)
  · simp only [sP] at hn
    have real : ((j.1 : ℤ) : ℝ) = (((i.1 : ℤ) + 3 + 6 * n : ℤ) : ℝ) := by
      push_cast
      linarith
    have whole := Int.cast_inj.1 real
    exact Fin.ext (by omega)

/-- The parameter of the `i`-th passage, recovered from its crossing and its branch. -/
theorem sP_branch (i : Fin 6) :
    sP (crossingOf i).1 + hOf (branchOf i) = sP i.1 := by
  fin_cases i <;> norm_num [sP, hOf, branchOf, crossingOf]

/-- The `i`-th passage projects to the crossing with index `crossingOf i`. -/
theorem torusPt_crossingOf (r : ℝ) (i : Fin 6) :
    torusPt r (crossingOf i) = (torFun r (sP i.1)).1 :=
  (torFun_sP_mod r i.2).symm

/-- Any pair of a crossing and a branch comes from a passage. -/
theorem exists_passage (i : Fin 3) (b : Bool) :
    ∃ p : Fin 6, crossingOf p = i ∧ branchOf p = b := by
  revert i b
  decide

/-- The sign in `SignType` that a Boolean stands for. -/
def sT (x : Bool) : SignType :=
  if x then 1 else -1

/-- As a real number, `sT x` is `sgn x`. -/
theorem sT_cast (x : Bool) : ((sT x : SignType) : ℝ) = sgn x := by
  cases x <;> simp [sgn, sT]

/-- The value of `sT` is always `1` or `-1`. -/
theorem sT_mem (x : Bool) : sT x = 1 ∨ sT x = -1 := by
  cases x
  exacts [Or.inr rfl, Or.inl rfl]

/-- Modulo whole periods, a parameter over the same point as `a` is `a` itself or lies half a
period after it. -/
theorem exists_branch {c a b : ℝ} (hab : (torFun c b).1 = (torFun c a).1) :
    ∃ k, ∃ n : ℤ, b = a + hOf k + n := by
  rcases torFun_proj_eq hab.symm with ⟨n, hn⟩ | ⟨-, n, hn⟩
  · refine ⟨false, n, ?_⟩
    simp [hOf, hn]
  · refine ⟨true, n, ?_⟩
    simp [hOf, hn]

/-- Shifting a parameter by a sixth of a period, either way, changes the point below it. -/
theorem sixth_ne {c : ℝ} {t : ℝ} (b : Bool) :
    (torFun c (t + sgn b / 6)).1 ≠ (torFun c t).1 := by
  have triple : ∀ k : ℤ, (3 * k : ℝ) ≠ sgn b := by
    intro k hk
    have hs : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]
    rcases hs with hs | hs
    · rw [hs] at hk
      have whole : 3 * k = 1 := by exact_mod_cast hk
      omega
    · rw [hs] at hk
      have whole : 3 * k = -1 := by exact_mod_cast hk
      omega
  intro hp
  rcases torFun_proj_eq hp.symm with ⟨n, hn⟩ | ⟨-, n, hn⟩
  · refine triple (2 * n) ?_
    push_cast
    linarith
  · refine triple (2 * n + 1) ?_
    push_cast
    linarith

variable {c : ℝ} (hc : c ≠ 0)

/-- A point is a crossing of the torus diagram exactly when it is some `torusPt c i`. -/
theorem mem_crossings_iff_torusPt {p : ℝ × ℝ} :
    p ∈ (torus c hc).crossings ↔ ∃ i, torusPt c i = p := by
  rw [mem_crossings_torus]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨k, hk, n, rfl⟩ := exists_eq_sP_add_int hx
    exact ⟨crossingOf ⟨k, hk⟩, by rw [torusPt_crossingOf, torFun_add_int]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, cos_sP _, rfl⟩

/-- What a smoothing at the crossing over `t₀` looks like: branch `m` exits the disc in direction
`d` after the time `ρ m d`, and inside the disc lie two arcs `arc`, numbered as by `arcOf`. -/
theorem smoothing_data {P : ℝ × ℝ} {res : Bool} {D : Set (ℝ × ℝ)} {S : Set (ℝ × ℝ)}
    (hsm : (torus c hc).IsSmoothingAt P res D S) {t₀ : ℝ}
    (hcos : cos (6 * π * t₀) = 0) (hP : (torFun c t₀).1 = P) :
    ∃ (ρ : Bool → Bool → ℝ) (arc : Bool → Set (ℝ × ℝ)),
      (∀ i, IsClosed (arc i) ∧ IsConnected (arc i)) ∧
      Disjoint (arc true) (arc false) ∧
      S ∩ D = arc true ∪ arc false ∧
      (∀ m d, 0 < ρ m d ∧ ρ m d < 1 / 6 ∧
        (torFun c (t₀ + hOf m + sgn d * ρ m d)).1 ∉ interior D) ∧
      (∀ m u, u ∈ Ioo (-ρ m false) (ρ m true) →
        (torFun c (t₀ + hOf m + u)).1 ∈ interior D) ∧
      (∀ m u, u ∈ Icc (-ρ m false) (ρ m true) →
        (torFun c (t₀ + hOf m + u)).1 ∈ D) ∧
      (∀ R ∈ (torus c hc).image ∩ D, ∃ m, ∃ u ∈ Icc (-ρ m false) (ρ m true),
        (torFun c (t₀ + hOf m + u)).1 = R) ∧
      ∀ m d, (torFun c (t₀ + hOf m + sgn d * ρ m d)).1 ∈
        arc (if !m || sameOf c res then d else !d) := by
  obtain ⟨_, -, hone, -, -, i₁, τ₁, i₂, τ₂, hcr, e₁, e₂, path, hpath, hapart, hfill,
    l₁, m₁, l₂, m₂, hτ₁, hτ₂, hcover, -, -, hint₁, hint₂, -, hedge⟩ := hsm
  obtain ⟨rfl, rfl⟩ : i₁ = (0 : Fin 1) ∧ i₂ = (0 : Fin 1) :=
    ⟨Subsingleton.elim (α := Fin 1) _ _, Subsingleton.elim (α := Fin 1) _ _⟩
  have hsign := torus_crossingSign hc hcr
  obtain ⟨hov, hun, hlow⟩ := hcr
  -- Put the data in terms of the parametrisation `torFun`.
  replace hov : (torFun c τ₁).1 = P := hov
  replace hun : (torFun c τ₂).1 = P := hun
  replace hlow : (torFun c τ₂).2 < (torFun c τ₁).2 := hlow
  replace hcover : (torus c hc).image ∩ D =
      (fun v => (torFun c v).1) '' Icc l₁ m₁ ∪ (fun v => (torFun c v).1) '' Icc l₂ m₂ :=
    hcover
  replace hint₁ : ∀ v ∈ Ioo l₁ m₁, (torFun c v).1 ∈ interior D := hint₁
  replace hint₂ : ∀ v ∈ Ioo l₂ m₂, (torFun c v).1 ∈ interior D := hint₂
  replace hedge : (torus c hc).image ∩ frontier D =
      {(torFun c l₁).1, (torFun c m₁).1, (torFun c l₂).1, (torFun c m₂).1} := hedge
  -- Call `up` the branch of the upper strand; the lower strand is then `!up`.
  obtain ⟨up, n₁, hn₁⟩ := exists_branch (hov.trans hP.symm)
  obtain ⟨dn, n₂, hn₂⟩ := exists_branch (hun.trans hP.symm)
  obtain rfl : dn = !up := Bool.eq_not.2 fun heq =>
    hlow.ne (by rw [hn₁, hn₂, heq, torFun_add_int, torFun_add_int])
  have hcase : ∀ m, m = up ∨ m = !up := fun m =>
    (eq_or_ne m up).imp_right Bool.eq_not.2
  -- Index the parameters of the two strands by their branches.
  obtain ⟨ctr, ini, fnl, rfl, rfl, rfl, rfl, rfl, rfl⟩ : ∃ ctr ini fnl : Bool → ℝ,
      ctr up = τ₁ ∧ ctr (!up) = τ₂ ∧ ini up = l₁ ∧ ini (!up) = l₂ ∧
        fnl up = m₁ ∧ fnl (!up) = m₂ :=
    ⟨fun m => if m = up then τ₁ else τ₂, fun m => if m = up then l₁ else l₂,
      fun m => if m = up then m₁ else m₂, by cases up <;> simp⟩
  obtain ⟨ρ, hρt, hρf⟩ : ∃ ρ : Bool → Bool → ℝ,
      (∀ m, ρ m true = fnl m - ctr m) ∧ ∀ m, ρ m false = ctr m - ini m :=
    ⟨fun m d => cond d (fnl m - ctr m) (ctr m - ini m), fun _ => rfl, fun _ => rfl⟩
  have hplus : (sgn true : ℝ) = 1 := by simp [sgn]
  have hminus : (sgn false : ℝ) = -1 := by simp [sgn]
  have hfnl : ∀ m, ctr m + sgn true * ρ m true = fnl m := by
    intro m
    rw [hplus, hρt]
    ring
  have hini : ∀ m, ctr m + sgn false * ρ m false = ini m := by
    intro m
    rw [hminus, hρf]
    ring
  have hctr : ∀ m, ini m < ctr m ∧ ctr m < fnl m := by
    intro m
    rcases hcase m with hm | hm <;> rw [hm]
    · exact hτ₁
    · exact hτ₂
  have hbase : ∀ m, (torFun c (ctr m)).1 = P := by
    intro m
    rcases hcase m with hm | hm <;> rw [hm]
    · exact hov
    · exact hun
  have hmove : ∀ m u, torFun c (t₀ + hOf m + u) = torFun c (ctr m + u) := by
    intro m u
    rcases hcase m with hm | hm <;> rw [hm]
    · rw [hn₁, add_right_comm _ (n₁ : ℝ), torFun_add_int]
    · rw [hn₂, add_right_comm _ (n₂ : ℝ), torFun_add_int]
  have hclosed : ∀ m, ∀ v ∈ Icc (ini m) (fnl m),
      (torFun c v).1 ∈ (torus c hc).image ∩ D := by
    intro m v hv
    rw [hcover]
    rcases hcase m with hm | hm <;> rw [hm] at hv
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, hv, rfl⟩
  have hopen : ∀ m, ∀ v ∈ Ioo (ini m) (fnl m),
      (torFun c v).1 ∈ interior D := by
    intro m v hv
    rcases hcase m with hm | hm <;> rw [hm] at hv
    · exact hint₁ v hv
    · exact hint₂ v hv
  have hleave : ∀ m d, (torFun c (ctr m + sgn d * ρ m d)).1 ∉ interior D := by
    intro m d
    have hfr : (torFun c (ctr m + sgn d * ρ m d)).1 ∈
        (torus c hc).image ∩ frontier D := by
      cases d
      · rw [hedge, hini]
        rcases hcase m with hm | hm <;> simp [hm]
      · rw [hedge, hfnl]
        rcases hcase m with hm | hm <;> simp [hm]
    exact disjoint_interior_frontier.notMem_of_mem_right hfr.2
  have hρpos : ∀ m d, 0 < ρ m d := by
    intro m d
    cases d
    · rw [hρf]
      exact sub_pos.2 (hctr m).1
    · rw [hρt]
      exact sub_pos.2 (hctr m).2
  -- On both branches, the neighbouring crossings are a sixth of a period away.
  have hneigh : ∀ m d, cos (6 * π * (t₀ + hOf m + sgn d / 6)) = 0 := by
    have hzero : hOf false = 0 := by norm_num [hOf]
    have hhalf : hOf true = 1 / 2 := by norm_num [hOf]
    intro m d
    obtain ⟨n, hn⟩ : ∃ n : ℤ,
        6 * π * (t₀ + hOf m + sgn d / 6) = 6 * π * t₀ + n * π := by
      cases m <;> cases d
      · refine ⟨-1, ?_⟩
        rw [hzero, hminus]
        push_cast
        ring
      · refine ⟨1, ?_⟩
        rw [hzero, hplus]
        push_cast
        ring
      · refine ⟨2, ?_⟩
        rw [hhalf, hminus]
        push_cast
        ring
      · refine ⟨4, ?_⟩
        rw [hhalf, hplus]
        push_cast
        ring
    rw [hn, Real.cos_add, hcos, Real.sin_int_mul_pi, zero_mul, mul_zero, sub_zero]
  -- Those crossings lie outside the disc, which bounds the exit times.
  have hρlt : ∀ m d, ρ m d < 1 / 6 := by
    intro m d
    by_contra hlong
    have hlate := not_lt.1 hlong
    have hwithin : ctr m + sgn d / 6 ∈ Icc (ini m) (fnl m) := by
      obtain ⟨hc₁, hc₂⟩ := hctr m
      cases d
      · rw [hρf] at hlate
        rw [hminus]
        constructor <;> linarith
      · rw [hρt] at hlate
        rw [hplus]
        constructor <;> linarith
    have hother : (torFun c (ctr m + sgn d / 6)).1 ∈ (torus c hc).crossings ∩ D :=
      ⟨(mem_crossings_torus hc).2 ⟨_, hneigh m d, by rw [hmove]⟩,
        (hclosed m _ hwithin).2⟩
    rw [hone] at hother
    exact sixth_ne d ((mem_singleton_iff.1 hother).trans (hbase m).symm)
  have hexit : ∀ m d, (torus c hc).LegExit D (0 : Fin 1) (ctr m) (sT d)
      (torFun c (ctr m + sgn d * ρ m d)).1 := by
    intro m d
    refine ⟨ρ m d, hρpos m d, ?_, hleave m d, fun u hu => ?_⟩
    · change (torFun c (ctr m + (sT d : ℝ) * ρ m d)).1 = _
      rw [sT_cast]
    · change (torFun c (ctr m + (sT d : ℝ) * u)).1 ∈ _
      rw [sT_cast]
      refine hopen m _ ?_
      obtain ⟨hc₁, hc₂⟩ := hctr m
      cases d
      · rw [hminus]
        constructor <;> linarith [hu.1, hu.2, hρf m]
      · rw [hplus]
        constructor <;> linarith [hu.1, hu.2, hρt m]
  -- An arc runs from an exit of the upper strand to an exit of the lower one.
  have hfrom : ∀ d, (torFun c (ctr up + sgn d * ρ up d)).1 ∈ range (path (sT d)) := by
    intro d
    have hsrc := (hpath (sT d) (sT_mem d)).1
    exact ⟨0, (path (sT d)).source.trans (hsrc.unique (hexit up d))⟩
  have hinto : ∀ d, (torFun c (ctr (!up) + sgn (if sameOf c res then d else !d) *
      ρ (!up) (if sameOf c res then d else !d))).1 ∈ range (path (sT d)) := by
    intro d
    have htgt := (hpath (sT d) (sT_mem d)).2.1
    rw [hsign, legDir_eq res (sT_mem d) hc,
      show decide (sT d = 1) = d by cases d <;> decide] at htgt
    change (torus c hc).LegExit D (0 : Fin 1) (ctr (!up))
      (sT (if sameOf c res then d else !d)) (e₂ (sT d)) at htgt
    exact ⟨1, (path (sT d)).target.trans
      (htgt.unique (hexit (!up) (if sameOf c res then d else !d)))⟩
  have hreach : ∀ m, ∀ v ∈ Icc (ini m) (fnl m),
      ∃ m', ∃ u ∈ Icc (-ρ m' false) (ρ m' true),
        (torFun c (t₀ + hOf m' + u)).1 = (torFun c v).1 := by
    intro m v hv
    refine ⟨m, v - ctr m, ⟨?_, ?_⟩, ?_⟩
    · linarith [hv.1, hρf m]
    · linarith [hv.2, hρt m]
    · rw [hmove, add_sub_cancel]
  refine ⟨ρ, fun i => range (path (sT (if up && !sameOf c res then !i else i))),
    fun i => ⟨(isCompact_range (path _).continuous).isClosed,
      isConnected_range (path _).continuous⟩,
    ?_, ?_, fun m d => ⟨hρpos m d, hρlt m d, by rw [hmove]; exact hleave m d⟩,
    ?_, ?_, ?_, ?_⟩
  · cases up && !sameOf c res
    · exact hapart
    · exact hapart.symm
  · cases up && !sameOf c res
    · exact hfill
    · exact hfill.trans (union_comm _ _)
  · intro m u hu
    rw [hmove]
    exact hopen m _ ⟨by linarith [hu.1, hρf m], by linarith [hu.2, hρt m]⟩
  · intro m u hu
    rw [hmove]
    exact (hclosed m _ ⟨by linarith [hu.1, hρf m], by linarith [hu.2, hρt m]⟩).2
  · intro R hR
    rw [hcover] at hR
    rcases hR with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · exact hreach up v hv
    · exact hreach (!up) v hv
  · intro m d
    rw [hmove]
    have g₁ := hfrom d
    have g₂ := hinto d
    have g₃ := hinto (!d)
    revert g₁ g₂ g₃
    cases sameOf c res <;> cases up <;> cases m <;> cases d <;> intro g₁ g₂ g₃ <;>
      first | exact g₁ | exact g₂ | exact g₃

/-- The number of circles of a resolution depends only on how many crossings have arcs that join
ends in one direction. -/
theorem torus_ncomp_of_isResolution {K : Finset (ℝ × ℝ)} {Z : Set (ℝ × ℝ)}
    (hZ : (torus c hc).IsResolution K Z) : CurveDiagram.ncomp Z =
      [2, 1, 2, 3].getD (Finset.univ.filter fun i =>
        sameOf c (decide (torusPt c i ∈ K)) = true).card 0 := by
  obtain ⟨-, D, hapart, hrest, hsm⟩ := hZ
  have hcr : ∀ j, torusPt c j ∈ (torus c hc).crossings := fun j =>
    (mem_crossings_iff_torusPt hc).mpr ⟨j, rfl⟩
  choose w A hA hAdisj hZD hw hopen hclos hcover htip using fun i : Fin 3 =>
    smoothing_data hc (hsm _ (hcr i)) (cos_sP i.1) rfl
  set par : Fin 3 → Bool := fun i => sameOf c (decide (torusPt c i ∈ K))
  -- the discs, the exit times, the twelve ends, the arcs and the gaps
  let disc : Fin 3 → Set (ℝ × ℝ) := fun j => D (torusPt c j)
  let T : Fin 6 → Bool → ℝ := fun n d => w (crossingOf n) (branchOf n) d
  let tip : Fin 6 × Bool → ℝ × ℝ := fun x => (torFun c (sP x.1.1 + sgn x.2 * T x.1 x.2)).1
  let arc : Fin 3 × Bool → Set (ℝ × ℝ) := fun p => A p.1 p.2
  let seg : Fin 6 → Set (ℝ × ℝ) := fun a =>
    (fun s => (torFun c (sP a.1 + s)).1) '' Icc (T a true) (1 / 6 - T (a + 1) false)
  have hT : ∀ n d, 0 < T n d ∧ T n d < 1 / 6 := fun n d =>
    ⟨(hw (crossingOf n) (branchOf n) d).1, (hw (crossingOf n) (branchOf n) d).2.1⟩
  have hdisc : ∀ i j R, R ∈ disc i → R ∈ disc j → i = j := fun i j R hi hj =>
    torusPt_injective c (hapart.elim_set (hcr i) (hcr j) R hi hj)
  -- a passage stays in its disc between its two exits
  have hstay : ∀ n s, s ∈ Icc (-T n false) (T n true) →
      (torFun c (sP n.1 + s)).1 ∈ disc (crossingOf n) := by
    intro n s hs
    rw [← sP_branch n]
    exact hclos _ _ s hs
  have hstay' : ∀ n s, s ∈ Ioo (-T n false) (T n true) →
      (torFun c (sP n.1 + s)).1 ∈ interior (disc (crossingOf n)) := by
    intro n s hs
    rw [← sP_branch n]
    exact hopen _ _ s hs
  have hend : ∀ x, tip x ∈ disc (crossingOf x.1) ∧ tip x ∉ interior (disc (crossingOf x.1)) ∧
      tip x ∈ arc (arcOf par x) := by
    rintro ⟨n, d⟩
    simp only [tip, T, ← sP_branch n]
    refine ⟨hclos _ _ _ ?_, (hw _ _ _).2.2, htip _ _ _⟩
    obtain ⟨hback, -, -⟩ := hw (crossingOf n) (branchOf n) false
    obtain ⟨hforth, -, -⟩ := hw (crossingOf n) (branchOf n) true
    cases d <;>
      simp only [sgn, if_true, if_false, Bool.false_eq_true] <;>
      exact ⟨by linarith, by linarith⟩
  -- consecutive discs are disjoint, so there is room between them
  have hroom : ∀ a, T a true < 1 / 6 - T (a + 1) false := by
    intro a
    refine not_le.1 fun hge => ?_
    have h₁ := hT a true
    have h₂ := hT a false
    have h₃ := hT (a + 1) true
    have hP := hstay a (T a true) ⟨by linarith [h₁.1, h₂.1], le_rfl⟩
    have hQ := hstay (a + 1) (T a true - 1 / 6) ⟨by linarith, by linarith [h₁.2, h₃.1]⟩
    rw [torFun_sP_succ, show sP a.1 + 1 / 6 + (T a true - 1 / 6) = sP a.1 + T a true by ring] at hQ
    exact absurd (hdisc _ _ _ hQ hP)
      ((by decide : ∀ i : Fin 6, crossingOf (i + 1) ≠ crossingOf i) a)
  have htipSeg : ∀ x, tip x ∈ seg (gapOf x) := by
    rintro ⟨n, _ | _⟩
    · refine ⟨1 / 6 - T n false, ⟨?_, ?_⟩, ?_⟩
      · simpa [gapOf] using (hroom (n - 1)).le
      · simp [gapOf]
      · have hs := torFun_sP_succ c (n - 1) (-T n false)
        simp only [sub_add_cancel] at hs
        simp [tip, gapOf, sgn, hs, sub_eq_add_neg, add_assoc]
    · exact ⟨T n true, ⟨le_rfl, (hroom n).le⟩, by simp [tip, gapOf, sgn]⟩
  have hrange : ∀ a s, s ∈ Icc (T a true) (1 / 6 - T (a + 1) false) → 0 < s ∧ s < 1 / 6 :=
    fun a s hs => ⟨(hT a true).1.trans_le hs.1, by linarith [hs.2, (hT (a + 1) false).1]⟩
  -- a gap touches a disc only in an end
  have htouch : ∀ a j R, R ∈ seg a → R ∈ disc j →
      ∃ x, gapOf x = a ∧ crossingOf x.1 = j ∧ R = tip x := by
    rintro a j R ⟨s, hs, rfl⟩ hRD
    obtain ⟨k, r, hr, he⟩ := hcover j _ ⟨(mem_image_torus hc).2 ⟨_, rfl⟩, hRD⟩
    rcases exists_passage j k with ⟨n, rfl, rfl⟩
    rw [sP_branch] at he
    have hwn := hw (crossingOf n) (branchOf n)
    rcases le_or_gt 0 r with hr0 | hr0
    · rcases eq_of_between (hrange a s hs)
        ⟨hr0, hr.2.trans_lt (hwn true).2.1⟩ he.symm with ⟨rfl, rfl⟩
      refine ⟨(a, true), rfl, rfl, ?_⟩
      simp [tip, sgn, T, le_antisymm hs.1 hr.2]
    · have hprev := torFun_sP_succ c (n - 1) r
      rw [sub_add_cancel] at hprev
      rw [hprev, add_assoc] at he
      rcases eq_of_between (hrange a s hs)
        ⟨by linarith [hr.1, (hwn false).2.1], by linarith⟩ he.symm with ⟨rfl, rfl⟩
      refine ⟨(n, false), by simp [gapOf], rfl, ?_⟩
      have hrT : r = -T n false := by
        have hle := hs.2
        rw [sub_add_cancel] at hle
        refine le_antisymm ?_ hr.1
        linarith
      change (torFun c (sP (n - 1).1 + (1 / 6 + r))).1 = _
      rw [← add_assoc, ← hprev, hrT]
      simp [tip, sgn]
  -- outside the open discs the picture consists of the gaps
  have houter : (torus c hc).image \ ⋃ y ∈ (torus c hc).crossings, interior (D y) =
      ⋃ a, seg a := by
    ext R
    simp only [mem_iUnion, mem_sdiff, not_exists, not_and, exists_prop]
    constructor
    · rintro ⟨hR, hout⟩
      rcases (mem_image_torus hc).1 hR with ⟨t, rfl⟩
      rcases exists_between c t with ⟨a, s, hs₀, hs₁, he⟩
      rw [he] at hout ⊢
      refine ⟨a, s, ⟨?_, ?_⟩, rfl⟩
      · refine not_lt.1 fun hlt => ?_
        exact hout _ (hcr (crossingOf a)) (hstay' a s ⟨by linarith [(hT a false).1], hlt⟩)
      · refine not_lt.1 fun hlt => ?_
        have hin := hstay' (a + 1) (s - 1 / 6)
          ⟨by linarith, by linarith [(hT (a + 1) true).1]⟩
        rw [torFun_sP_succ, show sP a.1 + 1 / 6 + (s - 1 / 6) = sP a.1 + s by ring] at hin
        exact hout _ (hcr (crossingOf (a + 1))) hin
    · rintro ⟨a, ha⟩
      have ha' := ha
      obtain ⟨s, -, rfl⟩ := ha
      refine ⟨(mem_image_torus hc).2 ⟨_, rfl⟩, ?_⟩
      intro y hy hin
      rcases (mem_crossings_iff_torusPt hc).1 hy with ⟨j, rfl⟩
      obtain ⟨x, -, rfl, he⟩ := htouch a j _ ha' (interior_subset hin)
      exact (hend x).2.1 (he ▸ hin)
  have harcD : ∀ p, arc p ⊆ Z ∩ disc p.1 := by
    rintro ⟨j, f⟩
    rw [hZD j]
    cases f
    · exact subset_union_right
    · exact subset_union_left
  have harcEq : ∀ p q R, R ∈ arc p → R ∈ arc q → p = q := by
    rintro ⟨i, f⟩ ⟨i', f'⟩ R hR hR'
    obtain rfl := hdisc i i' R (harcD _ hR).2 (harcD _ hR').2
    cases f <;> cases f'
    · rfl
    · exact absurd hR (disjoint_left.1 (hAdisj i) hR')
    · exact absurd hR' (disjoint_left.1 (hAdisj i) hR)
    · rfl
  -- the pieces to be counted: each gap together with the arcs at its two ends
  let piece : Fin 6 → Set (ℝ × ℝ) := fun a =>
    seg a ∪ arc (arcOf par (a, true)) ∪ arc (arcOf par (a + 1, false))
  have hpiece : ∀ a R, R ∈ piece a ↔
      R ∈ seg a ∨ ∃ x, gapOf x = a ∧ R ∈ arc (arcOf par x) := by
    intro a R
    constructor
    · rintro ((h | h) | h)
      · exact .inl h
      · exact .inr ⟨(a, true), rfl, h⟩
      · exact .inr ⟨(a + 1, false), by simp [gapOf], h⟩
    · rintro (h | ⟨⟨n, d⟩, rfl, h⟩)
      · exact .inl (.inl h)
      · cases d
        · refine .inr ?_
          simpa [gapOf] using h
        · exact .inl (.inr h)
  have hwhole : Z = ⋃ a, piece a := by
    refine Subset.antisymm (fun R hR => ?_) <|
      iUnion_subset fun a R hR => ?_
    · by_cases hI : R ∈ ⋃ y ∈ (torus c hc).crossings, interior (D y)
      · rcases mem_iUnion₂.1 hI with ⟨y, hy, hRy⟩
        rcases (mem_crossings_iff_torusPt hc).1 hy with ⟨j, rfl⟩
        have hside : ∃ f, R ∈ arc (j, f) := by
          have hRD : R ∈ Z ∩ disc j := ⟨hR, interior_subset hRy⟩
          rw [hZD j] at hRD
          rcases hRD with h | h
          · exact ⟨true, h⟩
          · exact ⟨false, h⟩
        obtain ⟨f, hf⟩ := hside
        rcases (circleLabel_spec par).2.1 (j, f) with ⟨x, hxf⟩
        exact mem_iUnion.2
          ⟨gapOf x, (hpiece _ _).2 (.inr ⟨x, rfl, hxf ▸ hf⟩)⟩
      · have hRout : R ∈ Z \ _ := ⟨hR, hI⟩
        rw [hrest, houter] at hRout
        obtain ⟨a, ha⟩ := mem_iUnion.1 hRout
        exact mem_iUnion.2 ⟨a, (hpiece _ _).2 (.inl ha)⟩
    · rcases (hpiece _ _).1 hR with h | ⟨x, -, h⟩
      · exact (show R ∈ Z \ _ by rw [hrest, houter]; exact mem_iUnion.2 ⟨a, h⟩).1
      · exact (harcD _ h).1
  have hrun : ∀ a : Fin 6, Continuous fun s => (torFun c (sP a.1 + s)).1 := by
    intro a
    refine (continuous_torFun_fst c).comp ?_
    fun_prop
  have hshut : ∀ a, IsClosed (piece a) := fun a =>
    (((isCompact_Icc.image (hrun a)).isClosed).union (hA _ _).1).union (hA _ _).1
  have hwhole₁ : ∀ a, IsConnected (piece a) := by
    intro a
    have hlast := htipSeg (a + 1, false)
    simp only [gapOf, Bool.false_eq_true, if_false, add_sub_cancel_right] at hlast
    exact (((isConnected_Icc (hroom a).le).image _ (hrun a).continuousOn).union
      ⟨tip (a, true), htipSeg (a, true), (hend (a, true)).2.2⟩ (hA _ _).2).union
      ⟨tip (a + 1, false), .inl hlast, (hend (a + 1, false)).2.2⟩ (hA _ _).2
  -- pieces that meet carry the same label
  have hlabel : ∀ a b, (piece a ∩ piece b).Nonempty →
      circleLabel par a = circleLabel par b := by
    intro a b ⟨R, hR, hR'⟩
    have joined : ∀ x y : Fin 6 × Bool, gapOf x = a → gapOf y = b →
        arcOf par x = arcOf par y → circleLabel par a = circleLabel par b := by
      intro x y hxa hyb hxy
      exact (circleLabel_spec par).1 a b (decide_eq_true ⟨x, y, hxa, hyb, hxy⟩)
    rcases (hpiece _ _).1 hR with h | ⟨x, hxa, h⟩ <;>
      rcases (hpiece _ _).1 hR' with h' | ⟨y, hyb, h'⟩
    · obtain ⟨s, hs, rfl⟩ := h
      obtain ⟨r, hr, hh⟩ := h'
      obtain ⟨hlo, hhi⟩ := hrange b r hr
      rw [(eq_of_between (hrange a s hs) ⟨hlo.le, hhi⟩ hh.symm).1]
    · obtain ⟨x, hxa, -, rfl⟩ := htouch a _ R h (harcD _ h').2
      exact joined x y hxa hyb (harcEq _ _ _ (hend x).2.2 h')
    · obtain ⟨y, hyb, -, rfl⟩ := htouch b _ R h' (harcD _ h).2
      exact joined x y hxa hyb (harcEq _ _ _ h (hend y).2.2)
    · exact joined x y hxa hyb (harcEq _ _ _ h h')
  -- and every piece is linked to the one that gives its label
  have hmeet : ∀ a b, gapAdj par a b = true → (piece a ∩ piece b).Nonempty := by
    intro a b h
    obtain ⟨x, y, rfl, rfl, harcs⟩ := of_decide_eq_true h
    have hmem := (hend x).2.2
    exact ⟨tip x, (hpiece _ _).2 (.inr ⟨x, rfl, hmem⟩),
      (hpiece _ _).2 (.inr ⟨y, rfl, harcs ▸ hmem⟩)⟩
  have hchain : ∀ a, EqvGen (fun p q => (piece p ∩ piece q).Nonempty) a (circleLabel par a) :=
    fun a => EqvGen.mono (fun p q => hmeet p q) a (circleLabel par a)
      (eqvGen_circleLabel par a)
  -- so the circles correspond to the labels, which have been counted
  refine Eq.trans ?_ (circleLabel_spec par).2.2
  rw [hwhole, ← Set.ncard_coe_finset, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  refine CurveDiagram.ncomp_iUnion_eq_ncard_range piece (circleLabel par) hwhole₁ ?_ ?_
  · intro a b hne
    rw [(hshut a).closure_eq]
    exact disjoint_left.2 fun R hR hR' => hne (hlabel a b ⟨R, hR, hR'⟩)
  · intro a b heq
    exact (hchain a).trans _ _ _ (heq ▸ (hchain b).symm)

/-- The size of a set of crossings is the number of indices `j` whose crossing lies in it. -/
theorem card_eq_card_filter {K : Finset (ℝ × ℝ)}
    (hK : K ∈ (torus c hc).crossingFinset.powerset) :
    K.card = (Finset.univ.filter fun i => torusPt c i ∈ K).card := by
  have himg : K = (Finset.univ.filter fun i => torusPt c i ∈ K).image (torusPt c) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    refine ⟨fun hy => ?_, ?_⟩
    · have hcross := (mem_crossingFinset' _).1 (Finset.mem_powerset.1 hK hy)
      obtain ⟨j, rfl⟩ := (mem_crossings_iff_torusPt hc).1 hcross
      exact ⟨j, hy, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact hj
  exact (congrArg Finset.card himg).trans
    (Finset.card_image_of_injective _ (torusPt_injective c))

/-- How many circles the torus diagram has when resolved along a given set of crossings. -/
theorem torus_numCircles_eq {K : Finset (ℝ × ℝ)}
    (hK : K ∈ (torus c hc).crossingFinset.powerset) :
    (torus c hc).numCircles K =
      [2, 1, 2, 3].getD (Finset.univ.filter fun i =>
        sameOf c (decide (torusPt c i ∈ K)) = true).card 0 :=
  torus_ncomp_of_isResolution hc <| Classical.epsilon_spec <| torus_exists_isResolution hc hK

/-- Resolving the negative trefoil diagram along `0, 1, 2, 3` crossings gives `3, 2, 1, 2`
circles. -/
theorem negTrefoil_numCircles :
    ∀ K ∈ negTrefoil.crossingFinset.powerset,
      negTrefoil.numCircles K = [3, 2, 1, 2].getD K.card 0 := by
  intro K hK
  rw [negTrefoil, torus_numCircles_eq one_ne_zero hK,
    card_eq_card_filter one_ne_zero hK]
  have hflip : ∀ b, sameOf (1 : ℝ) b = !b := by
    intro b
    cases b <;> simp [sameOf]
  have htotal := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 3)))
    (fun j => torusPt (1 : ℝ) j ∈ K)
  simp only [hflip, Bool.not_eq_true', decide_eq_false_iff_not]
  generalize hp : (Finset.univ.filter fun j => torusPt (1 : ℝ) j ∈ K).card = p at htotal ⊢
  generalize hq : (Finset.univ.filter fun j => torusPt (1 : ℝ) j ∉ K).card = q at htotal ⊢
  simp only [Finset.card_univ, Fintype.card_fin] at htotal
  have hp3 : p ≤ 3 := by omega
  obtain rfl : q = 3 - p := by omega
  interval_cases p <;> rfl

/-- Resolving the positive trefoil diagram along `0, 1, 2, 3` crossings gives `2, 1, 2, 3`
circles. -/
theorem posTrefoil_numCircles :
    ∀ K ∈ posTrefoil.crossingFinset.powerset,
      posTrefoil.numCircles K = [2, 1, 2, 3].getD K.card 0 := by
  intro K hK
  have hneg : (-1 : ℝ) ≠ 0 := by norm_num
  rw [posTrefoil, torus_numCircles_eq hneg hK, card_eq_card_filter hneg hK]
  have hkeep : ∀ b, sameOf (-1 : ℝ) b = b := by
    intro b
    cases b <;> simp [sameOf]
  simp only [hkeep, decide_eq_true_eq]

end Khovanov.PlaneDiagram.CableModelsLift

end

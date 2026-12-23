/-
The isolated double point of a singular knot whose chord diagram has an isolated chord.
-/
import Canon.Vassiliev.Symbol
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# Isolated chords of the chord diagram of a singular knot

The chord diagram of a singular knot is defined through the Gauss code of the parameters of its
double points, and a diagram has an isolated chord when a suitable rotation of a standard code
reads `a u a v` with every chord of `u` named twice in `u`. This file translates that statement
about words into a statement about the parameters themselves: one double point `j₀`, with
preimages at `a < b < a + 2π`, such that every other double point has both preimages in the arc
`(a, b)` or both in the arc `(b, a + 2π)`.

## Main results

* `ChordDiagram.exists_isolated_of_hasIsolatedChord_ofEndpoints`: the statement for the chord
  diagram of a configuration of chords on one circle.
* `Knot.MarkedSingularLink.exists_isolated_of_hasIsolatedChord`: the isolated double point of a
  singular knot.
* `Knot.MarkedSingularLink.exists_isolated_lobes_of_hasIsolatedChord`: the two lobes of the knot at
  the isolated double point are disjoint.
-/

namespace ChordDiagram

variable {m : ℕ}

/-- The words of a family on one circle, joined, are its only word. -/
theorem flatten_ofFn_one (f : Fin 1 → List ℕ) : (List.ofFn f).flatten = f 0 := by
  simp [List.ofFn_succ]

/-- A foot with the same chord as `x` is `x` or the other foot of that chord. -/
theorem eq_or_eq_not_of_fst_eq {x y : Fin m × Bool} (h : y.1 = x.1) :
    y = x ∨ y = (x.1, !x.2) := by
  rcases x with ⟨j, b⟩
  rcases y with ⟨j', b'⟩
  simp only at h
  subst h
  cases b <;> cases b' <;> simp

/-- In a list of feet without repetition in which the chord of the foot `y` is named twice, the
other foot of that chord occurs as well. -/
theorem other_mem_of_countP_eq_two {U : List (Fin m × Bool)} (hU : U.Nodup) {y : Fin m × Bool}
    (hy : y ∈ U) (h : U.countP (fun z => z.1 = y.1) = 2) : (y.1, !y.2) ∈ U := by
  classical
  by_contra hne
  have h1 : U.countP (fun z => z.1 = y.1) = U.count y := by
    rw [List.count_eq_countP]
    refine List.countP_congr fun z hz => ?_
    simp only [decide_eq_true_eq, beq_iff_eq]
    constructor
    · intro hzy
      rcases eq_or_eq_not_of_fst_eq hzy with h' | h'
      · exact h'
      · exact absurd (h' ▸ hz) hne
    · intro hzy
      rw [hzy]
  rw [h1, List.count_eq_one_of_mem hU hy] at h
  omega


/-- A rotation of a list that is strictly increasing for a function `θ` with values in `[0, p)` is
strictly increasing for the lifts of the values to the period interval that starts at the value
of its first entry. -/
theorem pairwise_toIcoMod_rotate {α : Type*} {p : ℝ} (hp : 0 < p) (θ : α → ℝ)
    (hθ : ∀ x, θ x ∈ Set.Ico 0 p) {S : List α} (hS : S.Pairwise fun x y => θ x < θ y) (r : ℕ)
    {x₀ : α} {R₁ : List α} (hR : S.rotate r = x₀ :: R₁) :
    (x₀ :: R₁).Pairwise fun x y => toIcoMod hp (θ x₀) (θ x) < toIcoMod hp (θ x₀) (θ y) := by
  rw [← hR, List.rotate_eq_drop_append_take_mod]
  rw [List.rotate_eq_drop_append_take_mod] at hR
  set r' := r % S.length with hr'
  have hsplit : S = S.take r' ++ S.drop r' := (List.take_append_drop r' S).symm
  have hS' := hS
  rw [hsplit, List.pairwise_append] at hS'
  obtain ⟨hT, hD, hTD⟩ := hS'
  -- the first entry of the rotated list is the first entry of the dropped part
  have hne : S.drop r' ≠ [] := by
    intro h0
    have hlen : S.length ≤ r' := List.drop_eq_nil_iff.1 h0
    have hSne : S ≠ [] := by
      rintro rfl
      simp at hR
    have : r' < S.length := Nat.mod_lt _ (List.length_pos_iff.2 hSne)
    omega
  obtain ⟨d, D', hD'⟩ := List.exists_cons_of_ne_nil hne
  have hd : d = x₀ := by
    rw [hD'] at hR
    simpa using (List.cons.inj hR).1
  subst hd
  have hDge : ∀ y ∈ S.drop r', θ d ≤ θ y := by
    intro y hy
    rw [hD'] at hy hD
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact le_rfl
    · exact (List.rel_of_pairwise_cons hD hy').le
  have hTlt : ∀ z ∈ S.take r', θ z < θ d := fun z hz => hTD z hz d (by rw [hD']; simp)
  have hφD : ∀ y ∈ S.drop r', toIcoMod hp (θ d) (θ y) = θ y := fun y hy =>
    (toIcoMod_eq_self hp).2 ⟨hDge y hy, by have := (hθ y).2; have := (hθ d).1; linarith⟩
  have hφT : ∀ z ∈ S.take r', toIcoMod hp (θ d) (θ z) = θ z + p := by
    intro z hz
    rw [toIcoMod_eq_iff]
    refine ⟨⟨?_, ?_⟩, -1, by simp⟩
    · have := (hθ z).1; have := (hθ d).2; linarith
    · have := hTlt z hz; linarith
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine hD.imp_of_mem ?_
    intro x y hx hy hxy
    rw [hφD x hx, hφD y hy]
    exact hxy
  · refine hT.imp_of_mem ?_
    intro x y hx hy hxy
    rw [hφT x hx, hφT y hy]
    linarith
  · intro y hy z hz
    rw [hφD y hy, hφT z hz]
    have := (hθ y).2; have := (hθ z).1; linarith

/-- If the chord diagram of `m` chords on one circle, with pairwise distinct feet placed by
coordinates in `[0, p)`, has an isolated chord, then some chord `j₀` separates no other chord:
lifting the coordinates to the period interval that starts at a foot `e j₀ b₀`, the two feet of
every other chord lie on the same side of the other foot of `j₀`. -/
theorem exists_isolated_of_hasIsolatedChord_ofEndpoints {p : ℝ} (hp : 0 < p)
    (e : Fin m → Bool → Fin 1 × ℝ)
    (hinj : ∀ j b j' b', (e j b).2 = (e j' b').2 → j = j' ∧ b = b')
    (hmem : ∀ j b, (e j b).2 ∈ Set.Ico 0 p) (h : (ofEndpoints e).HasIsolatedChord) :
    ∃ (j₀ : Fin m) (b₀ : Bool), ∀ j, j ≠ j₀ → ∀ b,
      (toIcoMod hp (e j₀ b₀).2 (e j b).2 < toIcoMod hp (e j₀ b₀).2 (e j₀ !b₀).2 ↔
        toIcoMod hp (e j₀ b₀).2 (e j !b).2 < toIcoMod hp (e j₀ b₀).2 (e j₀ !b₀).2) := by
  classical
  obtain ⟨w, hw, c, a, -, u, -, v, -, hwc, hu⟩ := h
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hw
  obtain rfl : c = 0 := Subsingleton.elim _ _
  set θ : Fin m × Bool → ℝ := fun x => (e x.1 x.2).2 with hθ
  set S : List (Fin m × Bool) :=
    ((List.finRange m).flatMap fun j => [(j, false), (j, true)]).insertionSort
      (fun x y => θ x ≤ θ y) with hS
  have hW : ∀ c, endpointWords e c = S.map fun x => (x.1 : ℕ) := by
    intro c
    unfold endpointWords
    rw [List.filter_eq_self.2 fun x _ => by simp [Subsingleton.elim (e x.1 x.2).1 c]]
  set R : List (Fin m × Bool) := S.rotate (r 0) with hRdef
  have hst : standardize (fun c => (endpointWords e c).rotate (r c)) 0
      = R.map fun x => (R.map fun x => (x.1 : ℕ)).idxOf (x.1 : ℕ) := by
    simp only [standardize, flatten_ofFn_one, hW, ← List.map_rotate, List.map_map]
    rfl
  rw [hst] at hwc
  have hSperm : S.Perm ((List.finRange m).flatMap fun j => [(j, false), (j, true)]) :=
    List.perm_insertionSort _ _
  have hRperm : R.Perm ((List.finRange m).flatMap fun j => [(j, false), (j, true)]) :=
    (List.rotate_perm S _).trans hSperm
  have hRnodup : R.Nodup := hRperm.nodup_iff.2 nodup_allFeet
  have hRmem : ∀ x, x ∈ R := fun x => hRperm.mem_iff.2 (mem_allFeet x)
  -- the renaming of the chords is injective
  have hg : ∀ x y : Fin m × Bool,
      (R.map fun x => (x.1 : ℕ)).idxOf (x.1 : ℕ) = (R.map fun x => (x.1 : ℕ)).idxOf (y.1 : ℕ) ↔
        x.1 = y.1 := by
    intro x y
    have hx : (x.1 : ℕ) ∈ R.map fun x => (x.1 : ℕ) := List.mem_map.2 ⟨x, hRmem x, rfl⟩
    rw [List.idxOf_inj hx]
    exact ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
  -- the sorted list is strictly increasing
  have hSsorted : S.Pairwise fun x y => θ x < θ y := by
    have h1 : S.Pairwise fun x y => θ x ≤ θ y := by
      have : Std.Total fun x y : Fin m × Bool => θ x ≤ θ y := ⟨fun x y => le_total _ _⟩
      have : IsTrans (Fin m × Bool) fun x y => θ x ≤ θ y := ⟨fun x y z => le_trans⟩
      exact List.pairwise_insertionSort _ _
    have h2 : S.Pairwise fun x y => x ≠ y := hSperm.nodup_iff.2 nodup_allFeet
    refine (h1.and h2).imp ?_
    rintro x y ⟨hle, hne⟩
    refine lt_of_le_of_ne hle fun heq => hne ?_
    have := hinj x.1 x.2 y.1 y.2 heq
    exact Prod.ext this.1 this.2
  obtain ⟨x₀, R₁, hR, hx₀, hR₁⟩ := List.map_eq_cons_iff.1 hwc
  obtain ⟨U, R₂, hR₁', hU, hR₂⟩ := List.map_eq_append_iff.1 hR₁
  obtain ⟨x₁, V, hR₂', hx₁, hV⟩ := List.map_eq_cons_iff.1 hR₂
  subst hR₁' hR₂'
  have hpw := pairwise_toIcoMod_rotate hp θ (fun x => hmem x.1 x.2) hSsorted (r 0) hR
  have hmemR : ∀ x, x = x₀ ∨ x ∈ U ∨ x = x₁ ∨ x ∈ V := by
    intro x
    have := hRmem x
    rw [hR] at this
    simpa [List.mem_cons, List.mem_append] using this
  rw [hR] at hRnodup
  have h01 : x₀.1 = x₁.1 := (hg x₀ x₁).1 (hx₀.trans hx₁.symm)
  have hne01 : x₁ ≠ x₀ := by
    intro h
    rw [h] at hRnodup
    simp at hRnodup
  have hx₁eq : x₁ = (x₀.1, !x₀.2) := (eq_or_eq_not_of_fst_eq h01.symm).resolve_left hne01
  have hUnodup : U.Nodup := by
    have := (List.nodup_cons.1 hRnodup).2
    exact (List.nodup_append.1 this).1
  have hUV : ∀ y ∈ U, y ∉ V := by
    intro y hyU hyV
    have := (List.nodup_cons.1 hRnodup).2
    exact (List.nodup_append.1 this).2.2 y hyU y (List.mem_cons_of_mem _ hyV) rfl
  -- a chord with a foot in `U` has both feet there
  have hUother : ∀ y ∈ U, (y.1, !y.2) ∈ U := by
    intro y hy
    refine other_mem_of_countP_eq_two hUnodup hy ?_
    have hyu : (R.map fun x => (x.1 : ℕ)).idxOf (y.1 : ℕ) ∈ u := by
      rw [← hU]
      exact List.mem_map.2 ⟨y, hy, rfl⟩
    have h2 := hu _ hyu
    rw [← hU, List.count_eq_countP, List.countP_map] at h2
    rw [← h2]
    refine List.countP_congr fun z _ => ?_
    simp only [Function.comp_apply, decide_eq_true_eq, beq_iff_eq]
    exact (hg z y).symm
  -- order of the lifts
  have hUlt : ∀ y ∈ U, toIcoMod hp (θ x₀) (θ y) < toIcoMod hp (θ x₀) (θ x₁) := by
    intro y hy
    have := (List.pairwise_cons.1 hpw).2
    exact (List.pairwise_append.1 this).2.2 y hy x₁ List.mem_cons_self
  have hVgt : ∀ z ∈ V, toIcoMod hp (θ x₀) (θ x₁) < toIcoMod hp (θ x₀) (θ z) := by
    intro z hz
    have := (List.pairwise_cons.1 hpw).2
    exact List.rel_of_pairwise_cons (List.pairwise_append.1 this).2.1 hz
  refine ⟨x₀.1, x₀.2, fun j hj b => ?_⟩
  have hx₁' : (e x₀.1 !x₀.2).2 = θ x₁ := by rw [hx₁eq]
  have hx₀' : (e x₀.1 x₀.2).2 = θ x₀ := rfl
  rw [hx₁', hx₀']
  have key : ∀ b, (j, b) ∈ U ∨ (j, b) ∈ V := by
    intro b
    rcases hmemR (j, b) with h | h | h | h
    · exact absurd (congrArg Prod.fst h) hj
    · exact Or.inl h
    · exact absurd ((congrArg Prod.fst h).trans h01.symm) hj
    · exact Or.inr h
  have hside : ∀ b, (j, b) ∈ U → (j, !b) ∈ U := fun b hb => hUother (j, b) hb
  rcases key b with hb | hb
  · exact iff_of_true (hUlt _ hb) (hUlt _ (hside b hb))
  · have hb' : (j, !b) ∈ V := by
      rcases key (!b) with h | h
      · have := hside (!b) h
        rw [Bool.not_not] at this
        exact absurd hb (hUV _ this)
      · exact h
    exact iff_of_false (not_lt.2 (hVgt _ hb).le) (not_lt.2 (hVgt _ hb').le)

end ChordDiagram

namespace Knot

open scoped Manifold

/-- A parameter in the period interval `[a, a + 2π)` that names the same point of the circle as
`q` is the lift of the parameter of `q` to that interval. -/
theorem SameParam.toIcoMod_eq {n : ℕ} {a s : ℝ} (hs : s ∈ Set.Ico a (a + 2 * Real.pi))
    {i : Fin n} {q : Fin n × ℝ} (h : SameParam (i, s) q) :
    toIcoMod Real.two_pi_pos a q.2 = s := by
  obtain ⟨-, m, hm⟩ := h
  rw [toIcoMod_eq_iff]
  refine ⟨hs, -m, ?_⟩
  rw [zsmul_eq_mul]
  push_cast
  simp only at hm
  linarith

/-- Two parameters of one period interval that name the same point of the circle are equal. -/
theorem SameParam.eq_of_mem_Ico {n : ℕ} {a s t : ℝ} (hs : s ∈ Set.Ico a (a + 2 * Real.pi))
    (ht : t ∈ Set.Ico a (a + 2 * Real.pi)) {i i' : Fin n} (h : SameParam (i, s) (i', t)) :
    s = t := by
  have h1 := h.toIcoMod_eq hs
  rw [← h1]
  exact (toIcoMod_eq_self Real.two_pi_pos).2 ht

namespace MarkedSingularLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

/-- On a singular knot, two preimages of double points whose parameters have the same lift to a
period interval are the same preimage. -/
theorem eq_of_toIcoMod_branch_eq (K : MarkedSingularLink I M 1 k) (a : ℝ) {j j' : Fin k}
    {b b' : Bool}
    (h : toIcoMod Real.two_pi_pos a (K.branch j b).2
      = toIcoMod Real.two_pi_pos a (K.branch j' b').2) : j = j' ∧ b = b' := by
  obtain ⟨m, hm⟩ := (toIcoMod_eq_toIcoMod Real.two_pi_pos).1 h
  refine K.branch_injective _ _ _ _ ⟨Subsingleton.elim _ _, -m, ?_⟩
  rw [zsmul_eq_mul] at hm
  push_cast
  linarith

/-- **The isolated double point.** If the chord diagram of a singular knot has an isolated chord,
then the knot has a double point `j₀`, with preimages at the parameters `a` and `b`, where
`a < b < a + 2π`, such that every other double point has both its preimages in the arc `(a, b)`
or both in the complementary arc `(b, a + 2π)`. Here `a` is the parameter of the preimage
`branch j₀ b₀` and all other parameters are lifted to the period interval `[a, a + 2π)`. -/
theorem exists_isolated_of_hasIsolatedChord (K : MarkedSingularLink I M 1 k)
    (h : K.chordDiagram.HasIsolatedChord) :
    ∃ (j₀ : Fin k) (b₀ : Bool),
      (K.branch j₀ b₀).2 < toIcoMod Real.two_pi_pos (K.branch j₀ b₀).2 (K.branch j₀ !b₀).2 ∧
      toIcoMod Real.two_pi_pos (K.branch j₀ b₀).2 (K.branch j₀ !b₀).2
        < (K.branch j₀ b₀).2 + 2 * Real.pi ∧
      ∀ j, j ≠ j₀ →
        (∀ b, toIcoMod Real.two_pi_pos (K.branch j₀ b₀).2 (K.branch j b).2 ∈ Set.Ioo
          (K.branch j₀ b₀).2 (toIcoMod Real.two_pi_pos (K.branch j₀ b₀).2 (K.branch j₀ !b₀).2)) ∨
        (∀ b, toIcoMod Real.two_pi_pos (K.branch j₀ b₀).2 (K.branch j b).2 ∈ Set.Ioo
          (toIcoMod Real.two_pi_pos (K.branch j₀ b₀).2 (K.branch j₀ !b₀).2)
          ((K.branch j₀ b₀).2 + 2 * Real.pi)) := by
  have hinj : ∀ j b j' b',
      toIcoMod Real.two_pi_pos 0 (K.branch j b).2 = toIcoMod Real.two_pi_pos 0 (K.branch j' b').2 →
        j = j' ∧ b = b' := fun j b j' b' h' => K.eq_of_toIcoMod_branch_eq 0 h'
  obtain ⟨j₀, b₀, hiso⟩ := ChordDiagram.exists_isolated_of_hasIsolatedChord_ofEndpoints
    Real.two_pi_pos (fun j b => ((K.branch j b).1, toIcoMod Real.two_pi_pos 0 (K.branch j b).2))
    hinj (fun j b => toIcoMod_mem_Ico' Real.two_pi_pos _) h
  refine ⟨j₀, b₀, ?_⟩
  set a := (K.branch j₀ b₀).2 with ha
  set lift : ℝ → ℝ := toIcoMod Real.two_pi_pos a with hlift
  -- change the base of the lifts from the reduced parameter to `a`
  have hbase : ∀ x, toIcoMod Real.two_pi_pos (toIcoMod Real.two_pi_pos 0 a)
      (toIcoMod Real.two_pi_pos 0 x) = lift x - toIcoDiv Real.two_pi_pos 0 a • (2 * Real.pi) := by
    intro x
    have h0 : toIcoMod Real.two_pi_pos 0 a = a - toIcoDiv Real.two_pi_pos 0 a • (2 * Real.pi) :=
      (self_sub_toIcoDiv_zsmul _ _ _).symm
    rw [toIcoMod_toIcoMod, h0, toIcoMod_sub_zsmul']
  simp only [hbase, sub_lt_sub_iff_right] at hiso
  have hge : ∀ x, a ≤ lift x := fun x => left_le_toIcoMod _ _ _
  have hlt : ∀ x, lift x < a + 2 * Real.pi := fun x => toIcoMod_lt_right _ _ _
  have hla : lift a = a := toIcoMod_apply_left _ _
  have hne_a : ∀ j b, (j, b) ≠ (j₀, b₀) → a < lift (K.branch j b).2 := by
    intro j b hjb
    refine lt_of_le_of_ne (hge _) fun heq => hjb ?_
    have := K.eq_of_toIcoMod_branch_eq a (j := j₀) (b := b₀) (j' := j) (b' := b)
      (by rw [← ha]; exact hla.trans heq)
    exact Prod.ext this.1.symm this.2.symm
  have hne_b : ∀ j b, (j, b) ≠ (j₀, !b₀) → lift (K.branch j b).2 ≠ lift (K.branch j₀ !b₀).2 := by
    intro j b hjb heq
    have := K.eq_of_toIcoMod_branch_eq a heq
    exact hjb (Prod.ext this.1 this.2)
  refine ⟨hne_a j₀ (!b₀) (by simp), hlt _, fun j hj => ?_⟩
  have hjb : ∀ b, (j, b) ≠ (j₀, b₀) := fun b h' => hj (congrArg Prod.fst h')
  have hjb' : ∀ b, (j, b) ≠ (j₀, !b₀) := fun b h' => hj (congrArg Prod.fst h')
  by_cases hside : lift (K.branch j true).2 < lift (K.branch j₀ !b₀).2
  · left
    intro b
    refine ⟨hne_a j b (hjb b), ?_⟩
    cases b
    · exact (hiso j hj true).1 hside
    · exact hside
  · right
    intro b
    refine ⟨?_, hlt _⟩
    cases b
    · refine lt_of_le_of_ne (not_lt.1 fun h' => hside ((hiso j hj false).1 h')) ?_
      exact (hne_b j false (hjb' false)).symm
    · exact lt_of_le_of_ne (not_lt.1 hside) (hne_b j true (hjb' true)).symm

/-- **The two lobes at an isolated double point.** If the chord diagram of a singular knot `K`
has an isolated chord, then there are parameters `a < b < a + 2π` of the two preimages of a
double point `j₀` of `K`, so `K a = K b`, such that the two lobes `K (a, b)` and `K (b, a + 2π)`
are disjoint and do not pass through `K a` again. -/
theorem exists_isolated_lobes_of_hasIsolatedChord (K : MarkedSingularLink I M 1 k)
    (h : K.chordDiagram.HasIsolatedChord) :
    ∃ (j₀ : Fin k) (b₀ : Bool) (a b : ℝ), a = (K.branch j₀ b₀).2 ∧ a < b ∧ b < a + 2 * Real.pi ∧
      SameParam ((0 : Fin 1), b) (K.branch j₀ !b₀) ∧ K 0 a = K 0 b ∧
      (∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo b (a + 2 * Real.pi), K 0 s ≠ K 0 t) ∧
      ∀ s ∈ Set.Ioo a (a + 2 * Real.pi), s ≠ b → K 0 s ≠ K 0 a := by
  obtain ⟨j₀, b₀, hab, hb, hiso⟩ := K.exists_isolated_of_hasIsolatedChord h
  set a := (K.branch j₀ b₀).2 with ha
  set b := toIcoMod Real.two_pi_pos a (K.branch j₀ !b₀).2 with hb'
  have hSa : SameParam ((0 : Fin 1), a) (K.branch j₀ b₀) :=
    ⟨Subsingleton.elim _ _, 0, by simp [ha]⟩
  have hSb : SameParam ((0 : Fin 1), b) (K.branch j₀ !b₀) := by
    refine ⟨Subsingleton.elim _ _, -toIcoDiv Real.two_pi_pos a (K.branch j₀ !b₀).2, ?_⟩
    have := self_sub_toIcoDiv_zsmul Real.two_pi_pos a (K.branch j₀ !b₀).2
    rw [zsmul_eq_mul] at this
    push_cast
    rw [hb', ← this]
    ring
  have hla : toIcoMod Real.two_pi_pos a (K.branch j₀ b₀).2 = a := by
    rw [← ha]
    exact toIcoMod_apply_left _ _
  refine ⟨j₀, b₀, a, b, rfl, hab, hb, hSb, ?_, ?_, ?_⟩
  · exact (K.eq_iff (0, a) (0, b)).2 (Or.inr ⟨j₀, b₀, hSa, hSb⟩)
  · intro s hs t ht hst
    have hsI : s ∈ Set.Ico a (a + 2 * Real.pi) := ⟨hs.1.le, by linarith [hs.2, ht.1, ht.2]⟩
    have htI : t ∈ Set.Ico a (a + 2 * Real.pi) := ⟨by linarith [hs.1, hs.2, ht.1], ht.2⟩
    rcases (K.eq_iff (0, s) (0, t)).1 hst with h' | ⟨j, b', h1, h2⟩
    · have := SameParam.eq_of_mem_Ico hsI htI h'
      linarith [hs.2, ht.1]
    · have e1 := SameParam.toIcoMod_eq hsI h1
      have e2 := SameParam.toIcoMod_eq htI h2
      by_cases hj : j = j₀
      · subst hj
        rcases Bool.eq_or_eq_not b' b₀ with hb0 | hb0
        · rw [hb0, hla] at e1
          linarith [hs.1]
        · rw [hb0, Bool.not_not, hla] at e2
          linarith [hs.1, hs.2, ht.1]
      · rcases hiso j hj with hin | hout
        · have := (hin (!b')).2
          rw [e2] at this
          linarith [ht.1]
        · have := (hout b').1
          rw [e1] at this
          linarith [hs.2]
  · intro s hs hsb hsa
    have hsI : s ∈ Set.Ico a (a + 2 * Real.pi) := ⟨hs.1.le, hs.2⟩
    have haI : a ∈ Set.Ico a (a + 2 * Real.pi) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    rcases (K.eq_iff (0, s) (0, a)).1 hsa with h' | ⟨j, b', h1, h2⟩
    · have := SameParam.eq_of_mem_Ico hsI haI h'
      linarith [hs.1]
    · have e1 := SameParam.toIcoMod_eq hsI h1
      have e2 := SameParam.toIcoMod_eq haI h2
      have := K.eq_of_toIcoMod_branch_eq a (e2.trans hla.symm)
      obtain ⟨rfl, hbb⟩ := this
      rw [← hbb, Bool.not_not] at hb'
      exact hsb (e1.symm.trans hb'.symm)

end MarkedSingularLink

end Knot

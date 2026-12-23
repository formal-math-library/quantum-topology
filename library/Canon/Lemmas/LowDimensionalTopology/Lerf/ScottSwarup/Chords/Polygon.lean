/-
The regions of a maximal connected family of chords are triangles.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Dart
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Regions of a maximal family are triangles

The vertices of one region follow each other in the circular order.  If no arcs between the
translates of a point under one element cover the circle, a region of a connected family has
finitely many sides, and if moreover the family is maximal and the group torsion-free it has
three.

## Main results

* `LowDimensionalTopology.Lerf.Chords.Family.cyc_vertex_iff`: vertices of a region are on one side of
  each chord.
* `LowDimensionalTopology.Lerf.Chords.Family.mem_periodicPts`: regions of a connected family are finite.
* `LowDimensionalTopology.Lerf.Chords.Family.next_next_next`: regions of a maximal one are triangles.
-/

open Set MulAction

namespace LowDimensionalTopology.Lerf.Chords

variable {G V : Type*} [Group G] [MulAction G V] {K : Circle G V}

namespace Family

variable (M : Family K) {p q : V}

theorem next_injective : Function.Injective M.next := by
  intro d e h
  have h1 : d.1.1 = e.1.1 := congrArg (fun x : M.Dart => x.1.2) h
  have h2 : M.last d = M.last e := congrArg (fun x : M.Dart => x.1.1) h
  have hd := M.cyc_last d
  have he := M.cyc_last e
  rw [← h1] at he
  by_contra hne
  have h3 : d.1.2 ≠ e.1.2 := fun h3 => hne (Subtype.ext (Prod.ext h1 h3))
  rcases K.total (M.ne d.2.1) h3 (h1 ▸ M.ne e.2.1) with h4 | h4
  · refine M.not_cyc_last e (w := d.1.2) (h1 ▸ d.2.1) (h1 ▸ h4) ?_
    rw [← h2, ← h1]
    exact hd
  · have h5 : K.cyc d.1.1 e.1.2 d.1.2 := K.rot (K.rot h4)
    refine M.not_cyc_last d (w := e.1.2) (h1 ▸ e.2.1) h5 ?_
    rw [h2]
    exact he

theorem iterate_next_smul (g : G) (n : ℕ) (d : M.Dart) :
    M.next^[n] (g • d) = g • M.next^[n] d := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, M.next_smul]

theorem iterate_snd (d : M.Dart) (n : ℕ) :
    (M.next^[n + 1] d).1.2 = (M.next^[n] d).1.1 := by
  rw [Function.iterate_succ_apply']
  rfl

theorem onSide_iterate (d : M.Dart) (hpq : M.adj p q) (n : ℕ) :
    K.OnSide p q (M.next^[n] d).1.1 (M.next^[n] d).1.2 ↔ K.OnSide p q d.1.1 d.1.2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', M.onSide_next _ hpq, ih]

/-- The vertices of a region that are not ends of a chord are on one side of it. -/
theorem cyc_vertex_iff (d : M.Dart) (hpq : M.adj p q) {i j : ℕ}
    (hi : (M.next^[i] d).1.1 ≠ p) (hi' : (M.next^[i] d).1.1 ≠ q)
    (hj : (M.next^[j] d).1.1 ≠ p) (hj' : (M.next^[j] d).1.1 ≠ q) :
    K.cyc p (M.next^[i] d).1.1 q ↔ K.cyc p (M.next^[j] d).1.1 q := by
  rw [← M.onSide_iff_left hpq (M.next^[i] d).2.1 hi hi',
    ← M.onSide_iff_left hpq (M.next^[j] d).2.1 hj hj', M.onSide_iterate d hpq,
    M.onSide_iterate d hpq]

/-- Every other vertex of a region is on the inner side of each side. -/
theorem cyc_vertex (d : M.Dart) {i j : ℕ} (hj : (M.next^[j] d).1.1 ≠ (M.next^[i] d).1.1)
    (hj' : (M.next^[j] d).1.1 ≠ (M.next^[i] d).1.2) :
    K.cyc (M.next^[i] d).1.1 (M.next^[j] d).1.1 (M.next^[i] d).1.2 := by
  have h := (M.next^[i] d).2.1
  rw [← M.onSide_iff_left h (M.next^[j] d).2.1 hj hj', M.onSide_iterate d h,
    ← M.onSide_iterate d h i]
  exact K.onSide_self

theorem iterate_eq_of_vertex_eq (d : M.Dart) {i j : ℕ}
    (h : (M.next^[i] d).1.1 = (M.next^[j] d).1.1) : M.next^[i] d = M.next^[j] d := by
  refine Subtype.ext (Prod.ext h ?_)
  by_contra hne
  have hi := (M.next^[i] d).2.1
  have hj := (M.next^[j] d).2.1
  have h1 : K.OnSide (M.next^[i] d).1.1 (M.next^[i] d).1.2 (M.next^[j] d).1.1
      (M.next^[j] d).1.2 := by
    rw [M.onSide_iterate d hi, ← M.onSide_iterate d hi i]
    exact K.onSide_self
  have h2 : K.OnSide (M.next^[j] d).1.1 (M.next^[j] d).1.2 (M.next^[i] d).1.1
      (M.next^[i] d).1.2 := by
    rw [M.onSide_iterate d hj, ← M.onSide_iterate d hj j]
    exact K.onSide_self
  rw [h] at h1 h2
  rcases h1 with ⟨-, h1⟩ | h1 | h1
  · exact hne h1.symm
  · exact K.not_cyc₁₁ h1
  rcases h2 with ⟨-, h2⟩ | h2 | h2
  · exact hne h2
  · exact K.not_cyc₁₁ h2
  exact K.asymm h1 (K.rot h2)

/-- The vertices of a region follow each other in the circular order. -/
theorem cyc_vertices (d : M.Dart) {k : ℕ}
    (hk : ∀ i j, i < j → j ≤ k → (M.next^[i] d).1.1 ≠ (M.next^[j] d).1.1) :
    ∀ {i j : ℕ}, 0 < i → i < j → j ≤ k →
      K.cyc d.1.1 (M.next^[i] d).1.1 (M.next^[j] d).1.1 := by
  intro i j hi hij
  induction j, hij using Nat.le_induction with
  | base =>
    intro hk'
    have h := M.cyc_vertex d (i := i + 1) (j := 0) (hk 0 _ (by omega) hk') (by
      rw [iterate_snd]
      exact hk 0 i hi (by omega))
    rw [iterate_snd, Function.iterate_zero_apply] at h
    exact K.rot h
  | succ j hij ih =>
    intro hk'
    have h := M.cyc_vertex d (i := j + 1) (j := 0) (hk 0 _ (by omega) hk') (by
      rw [iterate_snd]
      exact hk 0 j (by omega) (by omega))
    rw [iterate_snd, Function.iterate_zero_apply] at h
    exact K.trans (ih (by omega)) (K.rot h)

/-- Regions of a connected family have finitely many sides, if translates of a point under one
element never bound arcs covering everything. -/
theorem mem_periodicPts
    (hmid : ∀ g : G, g ≠ 1 → ∀ x, K.cyc x (g • x) (g • g • x) →
      ∃ v, ∀ m : ℤ, v ≠ g ^ m • x ∧ ¬ K.cyc (g ^ m • x) v (g ^ (m + 1) • x))
    (hconn : ∀ x y, Relation.EqvGen M.adj x y) (d : M.Dart) :
    d ∈ Function.periodicPts M.next := by
  by_contra hnot
  obtain ⟨i, k, hk, g, hg⟩ : ∃ i k, 0 < k ∧ ∃ g : G, M.next^[k] (M.next^[i] d) =
      g • M.next^[i] d := by
    let f : ℕ → orbitRel.Quotient G M.Arrow :=
      fun n => Quotient.mk _ ⟨(M.next^[n] d).1, (M.next^[n] d).2.1⟩
    obtain ⟨i, j, hne, hij⟩ := Finite.exists_ne_map_eq_of_infinite f
    wlog hlt : i < j generalizing i j
    · exact this j i hne.symm hij.symm (by omega)
    obtain ⟨g, hg⟩ := Quotient.exact hij.symm
    refine ⟨i, j - i, by omega, g, Subtype.ext ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
    exact (congrArg (fun z : M.Arrow => z.1) hg).symm
  have hinj : ∀ (e : M.Dart) (a b : ℕ), e = M.next^[i] d →
      M.next^[a] e = M.next^[b] e → a = b := by
    intro e a b he hab
    subst he
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm (Ne.symm hne) (by omega)
    refine hnot ⟨b - a, by omega, ?_⟩
    refine (M.next_injective.iterate (a + i)) ?_
    rw [← Function.iterate_add_apply, show a + i + (b - a) = b + i by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, hab]
  replace hinj := fun a b => hinj _ a b rfl
  generalize M.next^[i] d = d at hg hinj
  have hg1 : g ≠ 1 := fun h => by
    rw [h, one_smul] at hg
    exact absurd (hinj k 0 hg) (by omega)
  have hdist : ∀ a b : ℕ, a < b → b ≤ 2 * k → (M.next^[a] d).1.1 ≠ (M.next^[b] d).1.1 :=
    fun a b hlt _ h => absurd (hinj a b (M.iterate_eq_of_vertex_eq d h)) (by omega)
  have hgk : (M.next^[k] d).1.1 = g • d.1.1 := congrArg (fun z : M.Dart => z.1.1) hg
  obtain ⟨v, hv⟩ := hmid g hg1 d.1.1 (by
    have h := M.cyc_vertices d hdist hk (show k < 2 * k by omega) le_rfl
    rw [two_mul, Function.iterate_add_apply, hg, M.iterate_next_smul, hg] at h
    exact h)
  -- the sides of the region and their translates bound arcs closed under chords
  let W : Set V := {w | ∃ (m : ℤ) (r : ℕ), w = g ^ m • (M.next^[r] d).1.1 ∨
    K.cyc (g ^ m • (M.next^[r] d).1.2) w (g ^ m • (M.next^[r] d).1.1)}
  have hmove : ∀ (m : ℤ) (r : ℕ), g ^ m • M.next^[r] d = g ^ (m - 1) • M.next^[r + k] d := by
    intro m r
    rw [Function.iterate_add_apply, hg, M.iterate_next_smul, ← mul_smul,
      ← zpow_add_one, sub_add_cancel]
  have hclosed : ∀ {w u}, M.adj w u → w ∈ W → u ∈ W := by
    rintro w u hwu ⟨m, r, rfl | hw⟩
    · set e : M.Dart := g ^ m • M.next^[r] d with he
      have hz : M.next e = g ^ m • M.next^[r + 1] d := by
        rw [he, M.next_smul, Function.iterate_succ_apply']
      change M.adj e.1.1 u at hwu
      by_cases hub : u = e.1.2
      · refine ⟨m - 1, r + k - 1, Or.inl ?_⟩
        rw [hub]
        rw [show e = g ^ (m - 1) • M.next^[r + k - 1 + 1] d by
          rw [he, hmove, Nat.sub_add_cancel (by omega)]]
        exact congrArg _ (M.iterate_snd d _)
      rcases K.total (M.ne e.2.1) (Ne.symm hub) (M.ne hwu) with h1 | h1
      · exact ⟨m, r, Or.inr (K.rot h1)⟩
      by_cases huz : u = M.last e
      · refine ⟨m, r + 1, Or.inl ?_⟩
        rw [huz]
        exact congrArg (fun z : M.Dart => z.1.1) hz
      rcases K.total (M.ne (M.adj_last e)) (Ne.symm huz) (M.ne hwu) with h2 | h2
      · exact absurd h2 (M.not_cyc_last e hwu (K.rot' h1))
      · refine ⟨m, r + 1, Or.inr ?_⟩
        change K.cyc (g ^ m • M.next^[r + 1] d : M.Dart).1.2 u
          (g ^ m • M.next^[r + 1] d : M.Dart).1.1
        rw [← hz]
        exact K.rot' h2
    · by_cases hu1 : u = g ^ m • (M.next^[r] d).1.1
      · exact ⟨m, r, Or.inl hu1⟩
      by_cases hu2 : u = g ^ m • (M.next^[r] d).1.2
      · refine ⟨m - 1, r + k - 1, Or.inl ?_⟩
        rw [hu2]
        change (g ^ m • M.next^[r] d : M.Dart).1.2 = _
        rw [hmove]
        change g ^ (m - 1) • (M.next^[r + k] d).1.2 = _
        rw [show r + k = r + k - 1 + 1 by omega, M.iterate_snd, Nat.add_sub_cancel]
      have hadj := M.symm ((M.smul_iff (g ^ m)).2 (M.next^[r] d).2.1)
      rcases K.total (Ne.symm hu2) hu1 (M.ne hadj) with h1 | h1
      · exact ⟨m, r, Or.inr h1⟩
      · exact absurd h1 (M.not_cross hadj hwu hw)
  have hiff : ∀ {w u}, Relation.EqvGen M.adj w u → (w ∈ W ↔ u ∈ W) := by
    intro w u h
    induction h with
    | rel a b h => exact ⟨hclosed h, hclosed (M.symm h)⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  obtain ⟨m, r, hW⟩ := (hiff (hconn d.1.1 v)).1 ⟨0, 0, Or.inl (by simp)⟩
  -- one period suffices
  obtain ⟨m, r, hr, hr', hW⟩ : ∃ (m : ℤ) (r : ℕ), 1 ≤ r ∧ r ≤ k ∧
      (v = g ^ m • (M.next^[r] d).1.1 ∨
        K.cyc (g ^ m • (M.next^[r] d).1.2) v (g ^ m • (M.next^[r] d).1.1)) := by
    induction r using Nat.strong_induction_on generalizing m with
    | _ r ih =>
      by_cases hr : r ≤ k
      · by_cases hr0 : 1 ≤ r
        · exact ⟨m, r, hr0, hr, hW⟩
        obtain rfl : r = 0 := by omega
        refine ⟨m - 1, k, hk, le_rfl, ?_⟩
        have e := hmove m 0
        rw [Nat.zero_add] at e
        change v = (g ^ (m - 1) • M.next^[k] d : M.Dart).1.1 ∨
          K.cyc (g ^ (m - 1) • M.next^[k] d : M.Dart).1.2 v
            (g ^ (m - 1) • M.next^[k] d : M.Dart).1.1
        rw [← e]
        exact hW
      · refine ih (r - k) (by omega) (m + 1) ?_
        change v = (g ^ (m + 1) • M.next^[r - k] d : M.Dart).1.1 ∨
          K.cyc (g ^ (m + 1) • M.next^[r - k] d : M.Dart).1.2 v
            (g ^ (m + 1) • M.next^[r - k] d : M.Dart).1.1
        rw [hmove, add_sub_cancel_right, Nat.sub_add_cancel (by omega)]
        exact hW
  set u := g ^ (-m) • v with hu
  have hvu : v = g ^ m • u := by
      rw [hu, ← mul_smul, ← zpow_add, add_neg_cancel, zpow_zero, one_smul]
  have key : u = g • d.1.1 ∨ K.cyc d.1.1 u (g • d.1.1) := by
    have hdist' : ∀ a b : ℕ, a < b → b ≤ k → (M.next^[a] d).1.1 ≠ (M.next^[b] d).1.1 :=
      fun a b h h' => hdist a b h (by omega)
    rw [← hgk]
    rw [hvu] at hW
    simp only [smul_left_cancel_iff, K.smul_iff] at hW
    rcases hW with hW | hW
    · rcases hr'.eq_or_lt with rfl | hlt
      · exact Or.inl hW
      · exact Or.inr (hW ▸ M.cyc_vertices d hdist' hr hlt le_rfl)
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
      rw [iterate_snd] at hW
      have h1 : K.cyc d.1.1 u (M.next^[s + 1] d).1.1 := by
        rcases Nat.eq_zero_or_pos s with rfl | hs
        · exact hW
        · exact (Circle.trans_left (M.cyc_vertices d hdist' hs (Nat.lt_succ_self s) hr') hW).2
      rcases hr'.eq_or_lt with h2 | hlt
      · exact Or.inr (h2 ▸ h1)
      · exact Or.inr (K.trans h1 (M.cyc_vertices d hdist' hr hlt le_rfl))
  rcases key with h | h
  · exact (hv (m + 1)).1 (by rw [zpow_add_one, mul_smul, ← h, ← hvu])
  · refine (hv m).2 ?_
    rw [hvu, zpow_add_one, mul_smul, K.smul_iff]
    exact h

/-- The regions of a maximal connected family of a torsion-free group are triangles. -/
theorem next_next_next
    (hmid : ∀ g : G, g ≠ 1 → ∀ x, K.cyc x (g • x) (g • g • x) →
      ∃ v, ∀ m : ℤ, v ≠ g ^ m • x ∧ ¬ K.cyc (g ^ m • x) v (g ^ (m + 1) • x))
    (htor : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1)
    (hconn : ∀ x y, Relation.EqvGen M.adj x y) (hmax : M.IsMaximal) (d : M.Dart) :
    M.next (M.next (M.next d)) = d := by
  have hper := M.mem_periodicPts hmid hconn d
  have hL : M.next^[Function.minimalPeriod M.next d] d = d := Function.iterate_minimalPeriod
  have hLpos := Function.minimalPeriod_pos_of_mem_periodicPts hper
  have hinj : ∀ a b, a < b → b < Function.minimalPeriod M.next d →
      (M.next^[a] d).1.1 ≠ (M.next^[b] d).1.1 := fun a b hab hb h =>
    hab.ne (Function.iterate_injOn_Iio_minimalPeriod (hab.trans hb) hb
      (M.iterate_eq_of_vertex_eq d h))
  generalize hLdef : Function.minimalPeriod M.next d = L at hL hLpos hinj
  have h3 : ¬ L ≤ 2 := by
    intro h
    obtain rfl | rfl : L = 1 ∨ L = 2 := by omega
    · exact M.next_ne d hL
    · exact M.next_next_ne d hL
  by_contra hne
  have h4 : 4 ≤ L := by
    by_contra h
    obtain rfl : L = 3 := by omega
    exact hne hL
  have hord : ∀ i j, 0 < i → i < j → j < L →
      K.cyc d.1.1 (M.next^[i] d).1.1 (M.next^[j] d).1.1 := fun i j hi hij hj =>
    M.cyc_vertices d (k := L - 1) (fun a b hab hb => hinj a b hab (by omega)) hi hij (by omega)
  set a₀ := d.1.1 with ha₀
  set a₁ := (M.next^[1] d).1.1 with ha₁
  set a₂ := (M.next^[2] d).1.1 with ha₂
  have h012 : K.cyc a₀ a₁ a₂ := hord 1 2 one_pos (by omega) (by omega)
  have hprev : (M.next^[L - 1] d).1.1 = d.1.2 := by
    conv_rhs => rw [← hL, show L = L - 1 + 1 by omega, M.iterate_snd]
  have h023 : K.cyc a₀ a₂ d.1.2 := hprev ▸ hord 2 (L - 1) two_pos (by omega) (by omega)
  have hnot : ¬ M.adj a₀ a₂ := fun h => M.not_cyc_last d h h023 h012
  have hc10 : M.adj a₁ a₀ := (M.next d).2.1
  have hc21 : M.adj a₂ a₁ := (M.next (M.next d)).2.1
  refine hnot (hmax a₀ a₂ (K.ne₁₃ h012) ?_ ?_)
  · intro p q hpq h
    have key : ∀ {x y : V}, K.cyc x a₀ y → K.cyc y a₂ x → M.adj x y → False := fun hx hy hxy =>
      K.asymm hy ((M.cyc_vertex_iff d hxy (i := 0) (j := 2) (K.ne₁₂ hx).symm (K.ne₂₃ hx)
        (K.ne₂₃ hy) (K.ne₁₂ hy).symm).1 hx)
    rcases Circle.linked_symm h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact key h1 h2 hpq
    · exact key h2 h1 (M.symm hpq)
  suffices key : ∀ g : G, K.cyc a₀ (g • a₀) a₂ → K.cyc a₂ (g • a₂) a₀ → False by
    rintro g (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact key g h1 h2
    rw [← K.smul_iff g⁻¹, inv_smul_smul] at h1 h2
    exact key g⁻¹ (K.rot' (K.trans h1 (K.rot' h2))) (K.trans' h1 (K.rot' h2))
  intro g hg0 hg2
  set e : M.Dart := g • d with he
  have hiter : ∀ n, (M.next^[n] e).1.1 = g • (M.next^[n] d).1.1 := fun n => by
    rw [he, M.iterate_next_smul]
    rfl
  -- the far vertex of the translate is on the inner side of both sides at `a₁`
  have hfar1 : K.cyc a₁ (g • a₂) a₀ := K.rot (K.trans h012 (K.rot' hg2))
  have hfar2 : K.cyc a₂ (g • a₂) a₁ :=
    K.trans hg2 (K.rot (K.rot h012))
  have side : ∀ {p q : V}, M.adj p q → K.cyc p (g • a₂) q → K.OnSide p q e.1.1 e.1.2 := by
    intro p q hpq h
    rw [← M.onSide_iterate e hpq 2]
    exact Or.inr (Or.inl (by rwa [hiter 2]))
  by_cases hga : g • a₀ = a₁
  · have hu : M.adj a₁ e.1.2 := hga ▸ e.2.1
    have he1 : e.1.1 = a₁ := hga
    rcases eq_or_ne e.1.2 a₀ with h1 | h1
    · have hed : e = M.next^[1] d := Subtype.ext (Prod.ext he1 h1)
      have hpow : ∀ n : ℕ, M.next^[n] d = g ^ n • d := by
        intro n
        induction n with
        | zero => rw [pow_zero, one_smul]; rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih, M.next_smul, pow_succ, mul_smul]
          exact congrArg _ hed.symm
      have hgL : g ^ L = 1 := K.free _ a₀
        (congrArg (fun z : M.Dart => z.1.1) ((hpow L).symm.trans hL))
      rw [htor g L hLpos hgL, one_smul] at hga
      exact K.ne₁₂ h012 hga
    rcases K.total (K.ne₁₂ h012).symm (Ne.symm h1) (M.ne hu) with h2 | h2
    · rcases side hc10 hfar1 with ⟨-, h3⟩ | h3 | h3
      · exact h1 h3
      · exact K.not_cyc₁₁ (he1 ▸ h3)
      · exact K.asymm h3 (K.rot h2)
    rcases side hc21 hfar2 with ⟨h3, -⟩ | h3 | h3
    · exact K.ne₂₃ h012 (he1.symm.trans h3)
    · exact K.not_cyc₂₂ (he1 ▸ h3)
    · have hz : M.last (M.next d) = a₂ := rfl
      refine M.not_cyc_last (M.next d) (w := e.1.2) hu (K.rot' h2) ?_
      rw [hz]
      exact K.rot' h3
  have hne0 : e.1.1 ≠ a₀ := (K.ne₁₂ hg0).symm
  have hne2 : e.1.1 ≠ a₂ := K.ne₂₃ hg0
  rcases K.total (K.ne₁₂ hg0) hga (K.ne₁₂ h012) with h1 | h1
  · have h2 : K.cyc a₁ e.1.1 a₀ := (M.onSide_iff_left hc10 e.2.1 hga hne0).1 (side hc10 hfar1)
    exact K.asymm h1 h2
  · have h2 : K.cyc a₂ e.1.1 a₁ := (M.onSide_iff_left hc21 e.2.1 hne2 hga).1 (side hc21 hfar2)
    exact K.asymm h2 (K.trans' (K.rot' h1) hg0)

end Family

end LowDimensionalTopology.Lerf.Chords

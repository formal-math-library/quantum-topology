/-
Shifting one orbit next to another in a space with walls.
-/
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellFounded

/-!
# Shifting orbits in spaces with walls

A group acts on places and on walls with two sides, of finitely many sorts; walls of one sort do
not cross, and no two walls of a sort cross the same two walls of a sort (no rectangles).  Let
`c` move `x` and `y` past at most `M` walls of each sort and fix at most one wall of each sort.
While more than `4 * M + 1` walls of a sort separate `x` from `y`, their numbers for `y`, `c • y`
and `c⁻¹ • y` form an arithmetic progression which is not constant.  Two sorts cannot grow in
opposite directions without a rectangle, so some power of `c` puts `y` within `9 * M + 5` walls of
each sort from `x`.  This bounds conjugators of elements of bounded displacement.

## Main definitions

* `NormalSurfaces.Conjugacy.WallSpace.IsHyperbolic`: the axioms.

## Main results

* `NormalSurfaces.Conjugacy.WallSpace.second_difference`: the progression.
* `NormalSurfaces.Conjugacy.WallSpace.exists_zpow_smul_near`: the shift.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces.Conjugacy.WallSpace

variable {G W V ι : Type*} [Group G] [MulAction G W] [MulAction G V]

/-- The walls of sort `i` between two places. -/
def sepIn (side : W → V → Bool) (sort : W → ι) (i : ι) (x y : V) : Set W :=
  {U | sort U = i ∧ side U x ≠ side U y}

/-- Two walls cross when there are places on all four pairs of their sides. -/
def Cross (side : W → V → Bool) (U U' : W) : Prop :=
  ∀ p q, ∃ v, side U v = p ∧ side U' v = q

/-- The places beyond a wall, seen from `x`. -/
def beyond (side : W → V → Bool) (x : V) (U : W) : Set V :=
  {v | side U v ≠ side U x}

/-- The number of walls of the sort of `U` between `x` and `U`. -/
noncomputable def depth (side : W → V → Bool) (sort : W → ι) (x : V) (U : W) : ℕ :=
  {U' | sort U' = sort U ∧ beyond side x U ⊂ beyond side x U'}.ncard

variable (G) in
/-- Walls of finitely separated places, invariant, each separating some two places alone, not
crossing those of their sort and forming no rectangles. -/
structure IsHyperbolic (side : W → V → Bool) (sort : W → ι) : Prop where
  /-- The group carries sides to sides. -/
  side_smul : ∀ (g : G) U v, side (g • U) (g • v) = side U v
  /-- The group keeps sorts. -/
  sort_smul : ∀ (g : G) U, sort (g • U) = sort U
  /-- Finitely many walls separate two places. -/
  finite : ∀ i x y, (sepIn side sort i x y).Finite
  /-- Each wall separates two places which no other wall separates. -/
  thin : ∀ U, ∃ u v, side U u ≠ side U v ∧ ∀ U', U' ≠ U → side U' u = side U' v
  /-- Walls of one sort do not cross. -/
  not_cross : ∀ U U', sort U = sort U' → ¬Cross side U U'
  /-- There are no rectangles. -/
  no_rectangle : ∀ U U' T T', sort U = sort U' → sort T = sort T' → U ≠ U' → T ≠ T' →
    Cross side U T → Cross side U T' → Cross side U' T → Cross side U' T' → False

variable {side : W → V → Bool} {sort : W → ι}

/-- Four places on the four pairs of sides. -/
theorem cross_of_sides {U T : W} {x y a b : V} (hUy : side U x ≠ side U y)
    (hTy : side T x ≠ side T y) (hUa : side U x ≠ side U a) (hTa : side T x = side T a)
    (hUb : side U x = side U b) (hTb : side T x ≠ side T b) : Cross side U T := by
  intro p q
  by_cases hp : side U x = p <;> by_cases hq : side T x = q
  · exact ⟨x, hp, hq⟩
  · exact ⟨b, hUb ▸ hp, by revert hq hTb; cases side T x <;> cases side T b <;> cases q <;> simp⟩
  · exact ⟨a, by revert hp hUa; cases side U x <;> cases side U a <;> cases p <;> simp,
      hTa ▸ hq⟩
  · exact ⟨y, by revert hp hUy; cases side U x <;> cases side U y <;> cases p <;> simp,
      by revert hq hTy; cases side T x <;> cases side T y <;> cases q <;> simp⟩

/-- The walls between two places lie between one of them and a third, or the other and it. -/
theorem sepIn_subset (i : ι) (x y z : V) :
    sepIn side sort i x y ⊆ sepIn side sort i x z ∪ sepIn side sort i z y := by
  rintro U ⟨hi, h⟩
  by_cases e : side U x = side U z
  · exact .inr ⟨hi, e ▸ h⟩
  · exact .inl ⟨hi, e⟩

/-- The order of two places does not matter. -/
theorem sepIn_comm (i : ι) (x y : V) : sepIn side sort i x y = sepIn side sort i y x :=
  Set.ext fun _ => and_congr_right fun _ => ne_comm

variable (h : IsHyperbolic G side sort) {i j : ι} {c : G} {x y : V} {M : ℕ}
include h

/-- Translates separate translates. -/
theorem smul_mem_sepIn_iff (g : G) {U : W} :
    g • U ∈ sepIn side sort i (g • x) (g • y) ↔ U ∈ sepIn side sort i x y := by
  simp only [sepIn, Set.mem_ofPred_eq, h.sort_smul, h.side_smul]

/-- Translated pairs are separated by as many walls. -/
theorem ncard_sepIn_smul (g : G) :
    (sepIn side sort i (g • x) (g • y)).ncard = (sepIn side sort i x y).ncard := by
  rw [← Set.ncard_image_of_injective (sepIn side sort i x y) (MulAction.injective g)]
  congr 1
  refine Set.ext fun U => ⟨fun hU => ⟨g⁻¹ • U, ?_, smul_inv_smul g U⟩, ?_⟩
  · exact (smul_mem_sepIn_iff h g).1 (by rwa [smul_inv_smul])
  · rintro ⟨U', hU', rfl⟩
    exact (smul_mem_sepIn_iff h g).2 hU'

/-- Two walls of a sort between `x` and `y` are nested. -/
theorem nested {U U' : W} (hU : U ∈ sepIn side sort i x y) (hU' : U' ∈ sepIn side sort i x y)
    (hne : U ≠ U') :
    beyond side x U ⊂ beyond side x U' ∨ beyond side x U' ⊂ beyond side x U := by
  have hne' : beyond side x U ≠ beyond side x U' := fun e => by
    obtain ⟨u, v, huv, honly⟩ := h.thin U
    have hu := Set.ext_iff.1 e u
    have hv := Set.ext_iff.1 e v
    simp only [beyond, Set.mem_ofPred_eq, honly U' hne.symm] at hu hv
    revert huv hu hv
    cases side U u <;> cases side U v <;> cases side U x <;> simp_all
  suffices beyond side x U ⊆ beyond side x U' ∨ beyond side x U' ⊆ beyond side x U from
    this.imp (fun e => e.ssubset_of_ne hne') fun e => e.ssubset_of_ne hne'.symm
  by_contra! hn
  obtain ⟨a, ha, ha'⟩ := Set.not_subset.1 hn.1
  obtain ⟨b, hb, hb'⟩ := Set.not_subset.1 hn.2
  simp only [beyond, Set.mem_ofPred_eq, not_not] at ha ha' hb hb'
  exact h.not_cross U U' (hU.1.trans hU'.1.symm)
    (cross_of_sides hU.2 hU'.2 ha.symm ha'.symm hb'.symm hb.symm)

omit [Group G] [MulAction G W] [MulAction G V] h in
/-- The walls nearer to `x` than one between `x` and `y` are between them. -/
theorem mem_of_beyond_ssubset {U U' : W} (hU : U ∈ sepIn side sort i x y)
    (hi : sort U' = sort U) (hlt : beyond side x U ⊂ beyond side x U') :
    U' ∈ sepIn side sort i x y :=
  ⟨hi.trans hU.1, (hlt.subset (show y ∈ beyond side x U from hU.2.symm)).symm⟩

/-- A wall between two places splits the others between them. -/
theorem ncard_sepIn_eq {U : W} (hU : U ∈ sepIn side sort i x y) :
    (sepIn side sort i x y).ncard = depth side sort x U + 1 + depth side sort y U := by
  set A := {U' | sort U' = sort U ∧ beyond side x U ⊂ beyond side x U'} with hA
  set B := {U' | sort U' = sort U ∧ beyond side y U ⊂ beyond side y U'} with hB
  have hcompl : ∀ {U' : W}, U' ∈ sepIn side sort i x y →
      beyond side y U' = (beyond side x U')ᶜ := fun {U'} hU' => by
    ext v
    have := hU'.2
    simp only [beyond, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
    revert this
    cases side U' v <;> cases side U' x <;> cases side U' y <;> simp
  have hUy : U ∈ sepIn side sort i y x := sepIn_comm (side := side) i x y ▸ hU
  have hAsub : A ⊆ sepIn side sort i x y := fun U' h' => mem_of_beyond_ssubset hU h'.1 h'.2
  have hBsub : B ⊆ sepIn side sort i x y := fun U' h' =>
    sepIn_comm (side := side) i y x ▸ mem_of_beyond_ssubset hUy h'.1 h'.2
  have hAfin := (h.finite i x y).subset hAsub
  have hBfin := (h.finite i x y).subset hBsub
  have hset : sepIn side sort i x y = insert U (A ∪ B) := by
    refine subset_antisymm (fun U' hU' => ?_) (Set.insert_subset hU (Set.union_subset hAsub hBsub))
    by_cases e : U = U'
    · exact .inl e.symm
    rcases nested h hU hU' e with hlt | hlt
    · exact .inr (.inl ⟨hU'.1.trans hU.1.symm, hlt⟩)
    · refine .inr (.inr ⟨hU'.1.trans hU.1.symm, ?_⟩)
      rw [hcompl hU, hcompl hU']
      exact (compl_lt_compl_iff_lt (α := Set V)).2 hlt
  have hdisj : Disjoint A B := Set.disjoint_left.2 fun U' hA' hB' => by
    have h' := hB'.2
    rw [hcompl hU, hcompl (hAsub hA'), Set.ssubset_def, Set.compl_subset_compl,
      Set.compl_subset_compl, ← Set.ssubset_def] at h'
    exact lt_irrefl _ (hA'.2.trans h')
  rw [hset, Set.ncard_insert_of_notMem (by rintro (h' | h') <;> exact lt_irrefl _ h'.2)
    (hAfin.union hBfin), Set.ncard_union_eq hdisj hAfin hBfin, depth, depth, ← hA, ← hB]
  omega

/-- Farther walls are deeper. -/
theorem depth_lt {U U' : W} (hU : U ∈ sepIn side sort i x y) (hU' : U' ∈ sepIn side sort i x y)
    (hlt : beyond side x U ⊂ beyond side x U') : depth side sort x U' < depth side sort x U := by
  have hs : sort U' = sort U := hU'.1.trans hU.1.symm
  refine Set.ncard_lt_ncard ?_
    ((h.finite i x y).subset fun U'' h' => mem_of_beyond_ssubset hU h'.1 h'.2)
  refine (Set.ssubset_iff_of_subset ?_).2 ⟨U', ⟨hs, hlt⟩, fun h' => lt_irrefl _ h'.2⟩
  exact fun U'' h' => ⟨h'.1.trans hs, hlt.trans h'.2⟩

/-- Distinct walls of a sort between two places have different depths. -/
theorem depth_injOn : Set.InjOn (depth side sort x) (sepIn side sort i x y) := by
  intro U hU U' hU' e
  by_contra hne
  rcases nested h hU hU' hne with hlt | hlt
  · exact (depth_lt h hU hU' hlt).ne' e
  · exact (depth_lt h hU' hU hlt).ne e

/-- Depths are equivariant. -/
theorem depth_smul (g : G) (U : W) :
    depth side sort (g • x) (g • U) = depth side sort x U := by
  have hb : ∀ U', beyond side (g • x) (g • U') = (g • ·) '' beyond side x U' := fun U' => by
    ext v
    refine ⟨fun hv => ⟨g⁻¹ • v, ?_, smul_inv_smul g v⟩, ?_⟩
    · rw [← smul_inv_smul g v] at hv
      simpa only [beyond, Set.mem_ofPred_eq, h.side_smul] using hv
    · rintro ⟨v', hv', rfl⟩
      simpa only [beyond, Set.mem_ofPred_eq, h.side_smul] using hv'
  rw [depth, depth]
  refine Eq.trans ?_ (Set.ncard_image_of_injective _ (MulAction.injective g))
  congr 1
  refine Set.ext fun U' => ⟨fun ⟨hs, hU'⟩ => ⟨g⁻¹ • U', ⟨?_, ?_⟩, smul_inv_smul g U'⟩, ?_⟩
  · rw [h.sort_smul, hs, h.sort_smul]
  · rwa [← smul_inv_smul g U', hb, hb, Set.ssubset_def,
      Set.image_subset_image_iff (MulAction.injective g),
      Set.image_subset_image_iff (MulAction.injective g), ← Set.ssubset_def] at hU'
  · rintro ⟨U'', ⟨hs, hlt⟩, rfl⟩
    exact ⟨by simp only [h.sort_smul, hs], by
      rw [hb, hb, Set.ssubset_def, Set.image_subset_image_iff (MulAction.injective g),
        Set.image_subset_image_iff (MulAction.injective g)]
      exact hlt⟩

variable (hfix : ∀ U U', sort U = sort U' → c • U = U → c • U' = U' → U = U')
  (hx : ∀ i, (sepIn side sort i x (c • x)).ncard ≤ M)
  (hy : ∀ i, (sepIn side sort i y (c • y)).ncard ≤ M)

include hx hy in
/-- Most walls between `x` and `y` are moved by `c` to walls between them, away from the walls
which `x` and `y` cross when moved by `c`. -/
theorem ncard_bad_le :
    {U ∈ sepIn side sort i x y |
      U ∈ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y) ∨
        c • U ∈ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y)}.ncard ≤ 4 * M := by
  set A := sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y)
  have hA : A.ncard ≤ 2 * M := (Set.ncard_union_le _ _).trans (by
    have := hx i; have := hy i; omega)
  have hAf : A.Finite := (h.finite _ _ _).union (h.finite _ _ _)
  have hA' : ((c⁻¹ • ·) '' A).ncard ≤ 2 * M :=
    (Set.ncard_image_le hAf).trans hA
  calc _ ≤ (A ∪ (c⁻¹ • ·) '' A).ncard := Set.ncard_le_ncard (fun U hU => hU.2.imp id
          fun hc => ⟨c • U, hc, inv_smul_smul c U⟩) (hAf.union (hAf.image _))
    _ ≤ 4 * M := (Set.ncard_union_le _ _).trans (by omega)

include hx hy in
/-- A deep wall between `x` and `y` away from those crossed when they are moved. -/
theorem exists_good (hd : 4 * M < (sepIn side sort i x y).ncard) :
    ∃ U ∈ sepIn side sort i x y,
      U ∉ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y) ∧
      c • U ∉ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y) ∧
      (sepIn side sort i x y).ncard ≤ depth side sort x U + (4 * M + 1) := by
  set S := sepIn side sort i x y with hS
  by_contra! hn
  have hbad := ncard_bad_le h (i := i) hx hy
  rw [← hS] at hbad
  set A := sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y)
  have hcard : (S \ {U ∈ S | U ∈ A ∨ c • U ∈ A}).ncard ≤
      (Finset.range (S.ncard - (4 * M + 1))).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn (depth side sort x) (fun U hU => ?_)
      ((depth_injOn h).mono Set.sdiff_subset) (Finset.finite_toSet _)
    have := hn U hU.1 (fun e => hU.2 ⟨hU.1, .inl e⟩) fun e => hU.2 ⟨hU.1, .inr e⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    omega
  rw [Finset.card_range] at hcard
  have := Set.ncard_le_ncard_sdiff_add_ncard S {U ∈ S | U ∈ A ∨ c • U ∈ A}
    ((h.finite i x y).subset fun U hU => hU.1)
  omega

include hfix hx hy in
/-- **The progression.** -/
theorem second_difference (hd : 4 * M + 1 < (sepIn side sort i x y).ncard) :
    (sepIn side sort i x (c • y)).ncard + (sepIn side sort i x (c⁻¹ • y)).ncard =
      2 * (sepIn side sort i x y).ncard ∧
    (sepIn side sort i x (c • y)).ncard ≠ (sepIn side sort i x y).ncard ∧
    ((sepIn side sort i x y).ncard < (sepIn side sort i x (c • y)).ncard →
      {U ∈ sepIn side sort i x y | depth side sort x U + (4 * M + 1) <
        (sepIn side sort i x y).ncard} ⊆ sepIn side sort i x (c • y)) := by
  have step : ∀ U ∈ sepIn side sort i x y,
      U ∉ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y) →
      c • U ∉ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y) →
      c • U ∈ sepIn side sort i x y ∧ c • U ∈ sepIn side sort i x (c • y) ∧
        U ∈ sepIn side sort i x (c • y) ∧ c⁻¹ • U ∈ sepIn side sort i x y ∧
        c⁻¹ • U ∈ sepIn side sort i x (c⁻¹ • y) := by
    intro U hU hA hcA
    have hcU := (smul_mem_sepIn_iff h c).2 hU
    obtain ⟨hi, hUne⟩ := hU
    simp only [Set.mem_union, sepIn, Set.mem_ofPred_eq, h.sort_smul, hi, true_and, not_or,
      not_not] at hA hcA hcU
    refine ⟨⟨by rw [h.sort_smul, hi], by rwa [hcA.1, hcA.2]⟩,
      ⟨by rw [h.sort_smul, hi], by rwa [hcA.1]⟩, ⟨hi, by rwa [← hA.2]⟩, ?_, ?_⟩
    · rw [← smul_mem_sepIn_iff h c, smul_inv_smul]
      exact ⟨hi, by rwa [← hA.1, ← hA.2]⟩
    · rw [← smul_mem_sepIn_iff h c, smul_inv_smul, smul_inv_smul]
      exact ⟨hi, by rwa [← hA.1]⟩
  obtain ⟨U, hU, hA, hcA, hdeep⟩ := exists_good h (i := i) hx hy (by omega)
  obtain ⟨hcU, hcU', hU', hVU, hVU'⟩ := step U hU hA hcA
  have hV : depth side sort (c • y) U = depth side sort y (c⁻¹ • U) := by
    conv_lhs => rw [← smul_inv_smul c U, depth_smul h]
  have hm : depth side sort (c⁻¹ • y) (c⁻¹ • U) = depth side sort y U := depth_smul h _ _
  have e1 := ncard_sepIn_eq h hU
  have e2 := ncard_sepIn_eq h hcU'
  have e3 := ncard_sepIn_eq h hU'
  have e4 := ncard_sepIn_eq h hVU
  have e5 := ncard_sepIn_eq h hVU'
  rw [depth_smul h] at e2
  rw [hV] at e3
  rw [hm] at e5
  refine ⟨by omega, fun e => ?_, fun hlt W' hW' => ?_⟩
  · have hcfix : c • U = U := depth_injOn h hcU hU (by omega)
    -- every other good wall is fixed as well
    have hall : ∀ U' ∈ sepIn side sort i x y,
        U' ∈ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y) ∨
        c • U' ∈ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y) ∨ U' = U := by
      intro U' hU'S
      by_contra! hn
      obtain ⟨hc1, hc2, -⟩ := step U' hU'S hn.1 hn.2.1
      have f1 := ncard_sepIn_eq h hU'S
      have f2 := ncard_sepIn_eq h hc2
      rw [depth_smul h] at f2
      exact hn.2.2 (hfix U' U (hU'S.1.trans hU.1.symm) (depth_injOn h hc1 hU'S (by omega)) hcfix)
    have hsub : sepIn side sort i x y ⊆ insert U {U' ∈ sepIn side sort i x y |
        U' ∈ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y) ∨
          c • U' ∈ sepIn side sort i x (c • x) ∪ sepIn side sort i y (c • y)} := fun U' hU' =>
      (hall U' hU').elim (fun h' => .inr ⟨hU', .inl h'⟩) fun h' =>
        h'.elim (fun h'' => .inr ⟨hU', .inr h''⟩) .inl
    have := (Set.ncard_le_ncard hsub (((h.finite i x y).subset fun _ hU' => hU'.1).insert U)).trans
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right (ncard_bad_le h hx hy) 1))
    omega
  · obtain ⟨hW, hWd⟩ := hW'
    have hne : c • U ≠ W' := fun e => by subst e; omega
    rcases nested h hcU hW hne with hlt' | hlt'
    · exact mem_of_beyond_ssubset hcU' (hW.1.trans hcU.1.symm) hlt'
    · exact absurd (depth_lt h hW hcU hlt') (by omega)

include hfix hx hy in
/-- Growing numbers grow for ever and keep all but the deepest walls. -/
theorem grows (hd : 4 * M + 1 < (sepIn side sort i x y).ncard)
    (hup : (sepIn side sort i x y).ncard < (sepIn side sort i x (c • y)).ncard) (n : ℕ) :
    (sepIn side sort i x y).ncard ≤ (sepIn side sort i x (c ^ n • y)).ncard ∧
      (sepIn side sort i x (c ^ n • y)).ncard < (sepIn side sort i x (c ^ (n + 1) • y)).ncard ∧
      {U ∈ sepIn side sort i x y | depth side sort x U + (4 * M + 1) <
        (sepIn side sort i x y).ncard} ⊆ sepIn side sort i x (c ^ n • y) := by
  induction n with
  | zero => simpa using hup
  | succ n ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    have hy' : ∀ i, (sepIn side sort i (c ^ n • y) (c • c ^ n • y)).ncard ≤ M := fun i => by
      rw [smul_smul, ← pow_succ', pow_succ c n, mul_smul, ncard_sepIn_smul h]
      exact hy i
    obtain ⟨-, -, hkeep⟩ := second_difference h hfix hx hy' (i := i) (by omega)
    rw [smul_smul, ← pow_succ'] at hkeep
    have hy'' : ∀ i, (sepIn side sort i (c ^ (n + 1) • y) (c • c ^ (n + 1) • y)).ncard ≤ M :=
      fun i => by
        rw [smul_smul, ← pow_succ', pow_succ c (n + 1), mul_smul, ncard_sepIn_smul h]
        exact hy i
    obtain ⟨hsum, -, -⟩ := second_difference h hfix hx hy'' (i := i) (by omega)
    rw [smul_smul, ← pow_succ', pow_succ' c n, mul_smul c (c ^ n), inv_smul_smul,
      ← mul_smul, ← pow_succ'] at hsum
    exact ⟨by omega, by omega, fun U hU => hkeep ih2 ⟨ih3 hU, hU.2.trans_le ih1⟩⟩

include hfix hx hy in
/-- Falling numbers fall down to `4 * M + 1`. -/
theorem exists_pow_le (hdown : (sepIn side sort i x (c • y)).ncard <
    (sepIn side sort i x y).ncard) :
    ∃ n : ℕ, (sepIn side sort i x (c ^ n • y)).ncard ≤ 4 * M + 1 := by
  generalize hd : (sepIn side sort i x y).ncard = d at hdown
  induction d using Nat.strong_induction_on generalizing y with
  | _ d ih =>
    by_cases hbig : (sepIn side sort i x (c • y)).ncard ≤ 4 * M + 1
    · exact ⟨1, by simpa using hbig⟩
    have hy' : ∀ i, (sepIn side sort i (c • y) (c • c • y)).ncard ≤ M := fun i => by
      rw [ncard_sepIn_smul h]
      exact hy i
    obtain ⟨hsum, -, -⟩ := second_difference h hfix hx hy' (i := i) (by omega)
    rw [inv_smul_smul] at hsum
    obtain ⟨n, hn⟩ := ih _ hdown hy' rfl (by omega)
    exact ⟨n + 1, by rwa [pow_succ, mul_smul]⟩

omit c in
/-- The hypotheses on `c` hold of its inverse. -/
theorem ncard_sepIn_inv_smul (c : G) (y : V) :
    (sepIn side sort i y (c⁻¹ • y)).ncard = (sepIn side sort i y (c • y)).ncard := by
  rw [← ncard_sepIn_smul h c, smul_inv_smul, sepIn_comm]

include hfix hx hy in
/-- Two sorts do not grow in opposite directions. -/
theorem false_of_opposite (hj : 8 * M + 4 < (sepIn side sort j x y).ncard)
    (hj' : (sepIn side sort j x (c⁻¹ • y)).ncard < (sepIn side sort j x y).ncard)
    (hi : 8 * M + 4 < (sepIn side sort i x y).ncard)
    (hi' : (sepIn side sort i x (c • y)).ncard < (sepIn side sort i x y).ncard) : False := by
  have hfix' : ∀ U U', sort U = sort U' → c⁻¹ • U = U → c⁻¹ • U' = U' → U = U' :=
    fun U U' hs e e' => hfix U U' hs (by rw [eq_comm, ← inv_smul_eq_iff]; exact e)
      (by rw [eq_comm, ← inv_smul_eq_iff]; exact e')
  have hx' : ∀ i, (sepIn side sort i x (c⁻¹ • x)).ncard ≤ M := fun i =>
    (ncard_sepIn_inv_smul h c x).trans_le (hx i)
  have hy' : ∀ i, (sepIn side sort i y (c⁻¹ • y)).ncard ≤ M := fun i =>
    (ncard_sepIn_inv_smul h c y).trans_le (hy i)
  obtain ⟨hjs, -, -⟩ := second_difference h hfix hx hy (i := j) (by omega)
  obtain ⟨his, -, -⟩ := second_difference h hfix hx hy (i := i) (by omega)
  obtain ⟨a, ha⟩ := exists_pow_le h hfix hx hy hi'
  obtain ⟨b, hb⟩ := exists_pow_le h hfix' hx' hy' hj'
  have hja := (grows h hfix hx hy (i := j) (by omega) (by omega) a).2.2
  have hib := (grows h hfix' hx' hy' (i := i) (by omega) (by omega) b).2.2
  -- two walls of each sort, kept on one side and lost on the other
  have htwo : ∀ {k : ι} {z : V}, 8 * M + 4 < (sepIn side sort k x y).ncard →
      (sepIn side sort k x z).ncard ≤ 4 * M + 1 → ∃ U U', U ≠ U' ∧
      (U ∈ sepIn side sort k x y ∧ depth side sort x U + (4 * M + 1) <
        (sepIn side sort k x y).ncard ∧ U ∉ sepIn side sort k x z) ∧
      (U' ∈ sepIn side sort k x y ∧ depth side sort x U' + (4 * M + 1) <
        (sepIn side sort k x y).ncard ∧ U' ∉ sepIn side sort k x z) := by
    intro k z hk hz
    set S := sepIn side sort k x y with hS
    set T := {U | U ∈ S ∧ depth side sort x U + (4 * M + 1) < S.ncard ∧
      U ∉ sepIn side sort k x z}
    have hdeep : {U ∈ S | S.ncard ≤ depth side sort x U + (4 * M + 1)}.ncard ≤ 4 * M + 1 := by
      refine (Set.ncard_le_ncard_of_injOn (depth side sort x)
        (t := ↑(Finset.Ico (S.ncard - (4 * M + 1)) S.ncard)) (fun U hU => ?_)
        ((depth_injOn h).mono fun U hU => hU.1) (Finset.finite_toSet _)).trans ?_
      · obtain ⟨hUS, hUd⟩ := hU
        have := ncard_sepIn_eq h (show U ∈ sepIn side sort k x y from hUS)
        rw [← hS] at this
        simp only [Finset.coe_Ico, Set.mem_Ico]
        omega
      · rw [Set.ncard_coe_finset, Nat.card_Ico]
        omega
    have hcover : S ⊆ T ∪ ({U ∈ S | S.ncard ≤ depth side sort x U + (4 * M + 1)} ∪
        sepIn side sort k x z) := fun U hU => by
      by_cases h1 : U ∈ sepIn side sort k x z
      · exact .inr (.inr h1)
      rcases le_or_gt S.ncard (depth side sort x U + (4 * M + 1)) with h2 | h2
      · exact .inr (.inl ⟨hU, h2⟩)
      · exact .inl ⟨hU, h2, h1⟩
    have hTfin : T.Finite := (h.finite k x y).subset fun U hU => hU.1
    have := (Set.ncard_le_ncard hcover (hTfin.union (((h.finite k x y).subset
      fun U hU => hU.1).union (h.finite k x z)))).trans
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _))
    obtain ⟨U, hU, U', hU', hne⟩ :=
      (Set.one_lt_ncard hTfin).1 (show 1 < T.ncard by omega)
    exact ⟨U, U', hne, hU, hU'⟩
  obtain ⟨U, U', hne, hU, hU'⟩ := htwo (by omega) hb
  obtain ⟨T, T', hne', hT, hT'⟩ := htwo hi ha
  have key : ∀ {U T : W}, (U ∈ sepIn side sort j x y ∧ depth side sort x U + (4 * M + 1) <
        (sepIn side sort j x y).ncard ∧ U ∉ sepIn side sort j x (c⁻¹ ^ b • y)) →
      (T ∈ sepIn side sort i x y ∧ depth side sort x T + (4 * M + 1) <
        (sepIn side sort i x y).ncard ∧ T ∉ sepIn side sort i x (c ^ a • y)) →
      Cross side U T := fun {U T} hU hT =>
    cross_of_sides hU.1.2 hT.1.2 (hja ⟨hU.1, hU.2.1⟩).2
      (by_contra fun e => hT.2.2 ⟨hT.1.1, e⟩) (by_contra fun e => hU.2.2 ⟨hU.1.1, e⟩)
      (hib ⟨hT.1, hT.2.1⟩).2
  exact h.no_rectangle U U' T T' (hU.1.1.trans hU'.1.1.symm) (hT.1.1.trans hT'.1.1.symm) hne hne'
    (key hU hT) (key hU hT') (key hU' hT) (key hU' hT')

include hfix hx hy in
/-- **The shift.** -/
theorem exists_zpow_smul_near [Fintype ι] :
    ∃ k : ℤ, ∀ i, (sepIn side sort i x (c ^ k • y)).ncard ≤ 9 * M + 5 := by
  set f : ℤ → ι → ℕ := fun k i => (sepIn side sort i x (c ^ k • y)).ncard with hf
  obtain ⟨_, ⟨k, rfl⟩, hmin⟩ := wellFounded_lt.has_min
    (Set.range fun k => Finset.univ.sup (f k)) (Set.range_nonempty _)
  refine ⟨k, fun i₀ => ?_⟩
  by_contra! hbig
  have hle : ∀ k', Finset.univ.sup (f k) ≤ Finset.univ.sup (f k') := fun k' =>
    not_lt.1 (hmin _ ⟨k', rfl⟩)
  set N := Finset.univ.sup (f k)
  have hN : 9 * M + 5 < N := hbig.trans_le (Finset.le_sup (f := f k) (Finset.mem_univ i₀))
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩ (f k)
  have hz : ∀ i, (sepIn side sort i (c ^ k • y) (c • c ^ k • y)).ncard ≤ M := fun i => by
    rw [smul_smul, ← zpow_one_add, add_comm, zpow_add_one, mul_smul, ncard_sepIn_smul h]
    exact hy i
  obtain ⟨hsum, hne, -⟩ := second_difference h hfix hx hz (i := j)
    (show 4 * M + 1 < f k j by omega)
  have hup : ∀ i, (sepIn side sort i x (c • c ^ k • y)).ncard = f (k + 1) i := fun i => by
    simp only [hf]
    rw [smul_smul, ← zpow_one_add, add_comm]
  have hdown : ∀ i, (sepIn side sort i x (c⁻¹ • c ^ k • y)).ncard = f (k - 1) i := fun i => by
    simp only [hf]
    rw [smul_smul, ← zpow_neg_one, ← zpow_add, neg_add_eq_sub]
  -- a sort which is as large one step off is large here as well
  have hstep : ∀ e : ℤ, (e = 1 ∨ e = -1) → ∃ i, 8 * M + 4 < f k i ∧
      (f (k + e) i = f k i → False) ∧ f k i ≤ f (k + e) i := by
    intro e he
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩ (f (k + e))
    have h1 : N ≤ f (k + e) i := hi ▸ hle (k + e)
    have h2 : f k i ≤ N := Finset.le_sup (f := f k) (Finset.mem_univ i)
    have h3 : f (k + e) i ≤ f k i + M := by
      refine (Set.ncard_le_ncard (sepIn_subset i x _ (c ^ k • y))
        ((h.finite _ _ _).union (h.finite _ _ _))).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_left ?_ _))
      rw [add_comm k, zpow_add, mul_smul]
      rcases he with rfl | rfl
      · simpa using hz i
      · rw [zpow_neg_one, ncard_sepIn_inv_smul h]
        exact hz i
    obtain ⟨hs, hn, -⟩ := second_difference h hfix hx hz (i := i)
      (show 4 * M + 1 < f k i by omega)
    rw [hup, hdown] at hs
    rw [hup] at hn
    refine ⟨i, by omega, fun e' => ?_, h2.trans h1⟩
    rcases he with rfl | rfl
    · exact hn e'
    · rw [← sub_eq_add_neg] at e'
      change f (k + 1) i ≠ f k i at hn
      change _ + _ = 2 * f k i at hs
      omega
  rw [hup, hdown] at hsum
  rw [hup] at hne
  change _ + _ = 2 * f k j at hsum
  rcases Nat.lt_or_ge (f k j) (f (k + 1) j) with hlt | hlt
  · obtain ⟨i, hbigi, hni, hgei⟩ := hstep (-1) (.inr rfl)
    rw [← sub_eq_add_neg] at hni hgei
    obtain ⟨hs, -, -⟩ := second_difference h hfix hx hz (i := i)
      (show 4 * M + 1 < f k i by omega)
    rw [hup, hdown] at hs
    change _ + _ = 2 * f k i at hs
    refine false_of_opposite h hfix hx hz (i := i) (j := j) (show 8 * M + 4 < f k j by omega)
      ?_ hbigi ?_
    · rw [hdown]; show f (k - 1) j < f k j; omega
    · rw [hup]; show f (k + 1) i < f k i
      have : f (k - 1) i ≠ f k i := hni
      omega
  · obtain ⟨i, hbigi, hni, hgei⟩ := hstep 1 (.inl rfl)
    obtain ⟨hs, -, -⟩ := second_difference h hfix hx hz (i := i)
      (show 4 * M + 1 < f k i by omega)
    rw [hup, hdown] at hs
    change _ + _ = 2 * f k i at hs
    have hne' : f (k + 1) j ≠ f k j := hne
    have hni' : f (k + 1) i ≠ f k i := hni
    refine false_of_opposite h hfix hx hz (i := j) (j := i) (show 8 * M + 4 < f k i by omega)
      ?_ (show 8 * M + 4 < f k j by omega) ?_
    · rw [hdown]; show f (k - 1) i < f k i; omega
    · rw [hup]; show f (k + 1) j < f k j; omega

end NormalSurfaces.Conjugacy.WallSpace

import Canon.Other.Proofs.Lemmas.Manifold.Stellar.Ball
import Canon.Other.Proofs.Lemmas.Manifold.Stellar.OrderComplex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FieldSimp

/-!
# Line shelling of polyhedral cones

For finitely many functionals which are simultaneously positive somewhere, the complex of chains of
the proper faces of the cone where all are non-negative that are visible from a general point is a
ball in the sense of `Canon.Stellar.Ball`, and its boundary is the horizon.
-/

open Set Filter
open scoped Topology

namespace Canon.Stellar

variable {E ι U : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι] [DecidableEq ι] [DecidableEq U]

/-- Two finite sets are comparable by inclusion. -/
def Comparable (Z W : Finset ι) : Prop := Z ⊆ W ∨ W ⊆ Z

/-- The proper faces of the cone of non-negativity of `g`, each given by the set of functionals
vanishing at one of its general points. -/
def faces (g : ι → E →ₗ[ℝ] ℝ) : Set (Finset ι) :=
  {Z | Z.Nonempty ∧ Z ≠ Finset.univ ∧ ∃ x, (∀ i, 0 ≤ g i x) ∧ ∀ i, i ∈ Z ↔ g i x = 0}

/-- The proper faces visible from `z`. -/
def visible (g : ι → E →ₗ[ℝ] ℝ) (z : E) : Set (Finset ι) :=
  {Z ∈ faces g | ∃ i ∈ Z, g i z < 0}

/-- The proper faces on the horizon seen from `z`. -/
def horizon (g : ι → E →ₗ[ℝ] ℝ) (z : E) : Set (Finset ι) :=
  {Z ∈ faces g | (∃ i ∈ Z, g i z < 0) ∧ ∃ i ∈ Z, 0 < g i z}

omit [Fintype ι] [DecidableEq ι] in
/-- The chains of two upward closed parts of a family form the union of their chains. -/
theorem chains_union_upper {D : Set (Finset ι)} {p q : Finset ι → Prop} {f : Finset ι → U}
    (hp : ∀ {Z W}, Z ⊆ W → p Z → p W) (hq : ∀ {Z W}, Z ⊆ W → q Z → q W) :
    chains Comparable f ({Z ∈ D | p Z} ∪ {Z ∈ D | q Z})
      = chains Comparable f {Z ∈ D | p Z} ∪ chains Comparable f {Z ∈ D | q Z} := by
  refine chains_union fun x hx hx' y hy hy' h => ?_
  rcases h with h | h
  exacts [hy' ⟨hy.1, hp h hx.2⟩, hx' ⟨hx.1, hq h hy.2⟩]

omit [DecidableEq ι] in
/-- Finitely many affine functions of `ε` which are positive at zero, or vanish there and have
positive slope, have a common positive `ε` at which they are all positive. -/
theorem exists_small (a b : ι → ℝ) (h : ∀ i, 0 < a i ∨ a i = 0 ∧ 0 < b i) :
    ∃ ε > (0 : ℝ), ∀ i, 0 < a i + ε * b i := by
  have : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < a i + ε * b i := fun i => by
    rcases h i with hi | ⟨hi, hb⟩
    · refine nhdsWithin_le_nhds (((continuous_const.add (continuous_id.mul
        continuous_const)).tendsto' 0 (a i) ?_).eventually (lt_mem_nhds hi))
      simp
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      rw [hi, zero_add]
      exact mul_pos hε hb
  obtain ⟨ε, hε, h'⟩ := (Filter.Eventually.and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ))
    (eventually_all.2 this)).exists
  exact ⟨ε, hε, h'⟩

omit [DecidableEq ι] in
/-- An interior point can be moved off finitely many proper hyperplanes. -/
theorem exists_interior_ne (g : ι → E →ₗ[ℝ] ℝ) {κ : Type*} (J : Finset κ) (h : κ → E →ₗ[ℝ] ℝ)
    {p : E} (hp : ∀ i, 0 < g i p) :
    ∃ p' : E, (∀ i, 0 < g i p') ∧ ∀ j ∈ J, h j ≠ 0 → h j p' ≠ 0 := by
  classical
  induction J using Finset.induction with
  | empty => exact ⟨p, hp, by simp⟩
  | @insert j J hj ih =>
    obtain ⟨q, hq, hqJ⟩ := ih
    by_cases hj0 : h j = 0 ∨ h j q ≠ 0
    · refine ⟨q, hq, fun k hk hk0 => ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      exacts [hj0.resolve_left hk0, hqJ k hk hk0]
    · rw [not_or, not_not] at hj0
      obtain ⟨v, hv⟩ : ∃ v, h j v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hj0.1 (LinearMap.ext hall)
      have hne : ∀ k ∈ insert j J, h k ≠ 0 →
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), h k (q + ε • v) ≠ 0 := fun k hk hk0 => by
        simp only [map_add, map_smul, smul_eq_mul]
        rcases Finset.mem_insert.1 hk with rfl | hk
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          simpa [hj0.2] using ⟨ne_of_gt hε, hv⟩
        · refine nhdsWithin_le_nhds (((continuous_const.add (continuous_id.mul
            continuous_const)).tendsto' 0 (h k q) ?_).eventually
                (isOpen_ne.mem_nhds (hqJ k hk hk0)))
          simp
      have hpos : ∀ i, ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < g i (q + ε • v) := fun i => by
        simp only [map_add, map_smul, smul_eq_mul]
        refine nhdsWithin_le_nhds (((continuous_const.add (continuous_id.mul
          continuous_const)).tendsto' 0 (g i q) ?_).eventually (lt_mem_nhds (hq i)))
        simp
      have hne' : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ k ∈ insert j J, h k ≠ 0 → h k (q + ε • v) ≠ 0 :=
        (eventually_all_finset _).2 fun k hk => by
          by_cases hk0 : h k = 0
          · exact Eventually.of_forall fun _ h0 => absurd hk0 h0
          · exact (hne k hk hk0).mono fun _ h' _ => h'
      obtain ⟨ε, hε₁, hε₂⟩ := ((eventually_all.2 hpos).and hne').exists
      exact ⟨q + ε • v, hε₁, hε₂⟩

section Line

variable {g : ι → E →ₗ[ℝ] ℝ} {z p : E}

/-- The time at which the line from `z` in direction `p` crosses the hyperplane of `g i`. -/
noncomputable def crossTime (g : ι → E →ₗ[ℝ] ℝ) (z p : E) (i : ι) : ℝ := -g i z / g i p

omit [Fintype ι] [DecidableEq ι] in
/-- A functional along the line is linear in the time with zero at its crossing time. -/
theorem apply_line (hp : ∀ i, 0 < g i p) (t : ℝ) (i : ι) :
    g i (z + t • p) = g i p * (t - crossTime g z p i) := by
  have := (hp i).ne'
  rw [crossTime, map_add, map_smul, smul_eq_mul]
  field_simp
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- The signs along the line are given by comparison with the crossing time. -/
theorem line_signs (hp : ∀ i, 0 < g i p) (t : ℝ) (i : ι) :
    (g i (z + t • p) < 0 ↔ t < crossTime g z p i) ∧
      (0 < g i (z + t • p) ↔ crossTime g z p i < t) := by
  rw [apply_line hp]
  constructor
  · rw [← sub_neg (a := t), mul_neg_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      exacts [h, absurd h (hp i).not_gt]
    · exact fun h => Or.inl ⟨hp i, h⟩
  · rw [← sub_pos (a := t)]
    exact mul_pos_iff_of_pos_left (hp i)

omit [DecidableEq ι] in
/-- Some direction into the cone separates the crossing times of different hyperplanes. -/
theorem exists_line (g : ι → E →ₗ[ℝ] ℝ) {z p₀ : E} (hp₀ : ∀ i, 0 < g i p₀)
    (hz : ∀ i, g i z ≠ 0) : ∃ p, (∀ i, 0 < g i p) ∧ ∀ i j,
      crossTime g z p i = crossTime g z p j → ∀ x, g i x = 0 → g j x = 0 := by
  obtain ⟨p, hp, hne⟩ := exists_interior_ne g (Finset.univ : Finset (ι × ι))
    (fun ij => g ij.2 z • g ij.1 - g ij.1 z • g ij.2) hp₀
  refine ⟨p, hp, fun i j hij x hx => ?_⟩
  have h0 : g j z • g i - g i z • g j = 0 := by
    by_contra h
    refine hne (i, j) (Finset.mem_univ _) h ?_
    have := (hp i).ne'
    have := (hp j).ne'
    simp only [crossTime] at hij
    field_simp at hij
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    linarith
  have := LinearMap.congr_fun h0 x
  simpa [hx, hz i] using this

omit [DecidableEq ι] in
/-- An extreme crossing time among the functionals vanishing at a point of the cone is the crossing
time of a facet. -/
theorem exists_facet_point (hp : ∀ i, 0 < g i p)
    (hgen : ∀ i j, crossTime g z p i = crossTime g z p j → ∀ x, g i x = 0 → g j x = 0)
    {x : E} (hx : ∀ i, 0 ≤ g i x) {j : ι} (hj : g j x = 0) {σ : ℝ} (hσ : σ ≠ 0)
    (hext : ∀ i, g i x = 0 → 0 ≤ σ * (crossTime g z p j - crossTime g z p i)) :
    ∃ y, (∀ i, 0 ≤ g i y) ∧ ∀ i, g i y = 0 ↔ crossTime g z p i = crossTime g z p j := by
  classical
  set t := crossTime g z p with ht
  obtain ⟨ε, hε, hεi⟩ := exists_small
    (fun i => if t i = t j then 1 else g i x)
    (fun i => if t i = t j then 0 else σ * g i (z + t j • p)) fun i => by
      by_cases hi : t i = t j
      · exact Or.inl (by simp [hi])
      · simp only [if_neg hi]
        rcases (hx i).eq_or_lt' with h | h
        · refine Or.inr ⟨h, ?_⟩
          rw [apply_line hp, mul_left_comm]
          refine mul_pos (hp i) ((hext i h).lt_of_ne' ?_)
          exact mul_ne_zero hσ (sub_ne_zero.2 (Ne.symm hi))
        · exact Or.inl h
  have hy : ∀ i, g i (x + ε • σ • (z + t j • p)) = g i x + ε * (σ * g i (z + t j • p)) :=
      fun i => by
    simp only [map_add, map_smul, smul_eq_mul]
  have hzero : ∀ i, t i = t j → g i (x + ε • σ • (z + t j • p)) = 0 := fun i hi => by
    rw [hy, hgen j i hi.symm x hj, apply_line hp]
    simp [← ht, hi]
  have hpos : ∀ i, t i ≠ t j → 0 < g i (x + ε • σ • (z + t j • p)) := fun i hi => by
    have := hεi i
    simp only [if_neg hi] at this
    rwa [hy]
  refine ⟨x + ε • σ • (z + t j • p), fun i => ?_, fun i => ⟨fun h => ?_, hzero i⟩⟩
  · by_cases hi : t i = t j
    exacts [(hzero i hi).ge, (hpos i hi).le]
  · by_contra hi
    exact (hpos i hi).ne' h

end Line

/-- The induction step of `ball_chains_visible` at a crossing time which is that of a facet. -/
theorem ball_chains_visible_facet {g : ι → E →ₗ[ℝ] ℝ} {z p y : E}
    {t₀ t₁ : ℝ} {j₀ : ι} (hp : ∀ i, 0 < g i p)
    (hgen : ∀ i j, crossTime g z p i = crossTime g z p j → ∀ x, g i x = 0 → g j x = 0)
    (hy : ∀ i, 0 ≤ g i y) (hy₀ : ∀ i, g i y = 0 ↔ crossTime g z p i = t₀)
    (hj₀ : crossTime g z p j₀ = t₀) (ht₀ : 0 < t₀)
    (hmin : ∀ i, 0 < crossTime g z p i → t₀ ≤ crossTime g z p i)
    (hneg₀ : ∀ i, crossTime g z p i ≠ 0) (hpos : ∃ i, crossTime g z p i < 0)
    (ht₁ : t₀ < t₁) (ht₁' : ∀ i, t₀ < crossTime g z p i → t₁ < crossTime g z p i)
    {f : Finset ι → U} (hf : InjOn f (faces g))
    (ih : (∃ i, t₀ < crossTime g z p i) →
      Ball (chains Comparable f (visible g (z + t₁ • p)))
        (chains Comparable f (horizon g (z + t₁ • p))))
    (ihker : ∀ (E' : Submodule ℝ E), E' = LinearMap.ker (g j₀) →
      ∀ (g' : {i // crossTime g z p i ≠ t₀} → E' →ₗ[ℝ] ℝ) (z' : E'),
      (∃ p', ∀ i, 0 < g' i p') → (∀ i, g' i z' ≠ 0) → (∃ i, g' i z' < 0) → (∃ i, 0 < g' i z') →
      ∀ {f' : Finset {i // crossTime g z p i ≠ t₀} → U}, InjOn f' (faces g') →
      Ball (chains Comparable f' (visible g' z')) (chains Comparable f' (horizon g' z'))) :
    Ball (chains Comparable f (visible g z)) (chains Comparable f (horizon g z)) := by
  classical
  set t := crossTime g z p with ht
  set F : Finset ι := Finset.univ.filter fun i => t i = t₀ with hF
  have memF : ∀ {i}, i ∈ F ↔ t i = t₀ := fun {i} => by simp [hF]
  set N : Finset ι → Prop := fun Z => ∃ i ∈ Z, t₀ < t i with hN
  set M : Finset ι → Prop := fun Z => ∃ i ∈ Z, t i < t₀ with hM
  have hNup : ∀ {Z W}, Z ⊆ W → N Z → N W := fun h ⟨i, hi, h'⟩ => ⟨i, h hi, h'⟩
  have hMup : ∀ {Z W}, Z ⊆ W → M Z → M W := fun h ⟨i, hi, h'⟩ => ⟨i, h hi, h'⟩
  -- a face meeting the class of the facet contains it
  have hclass : ∀ {Z}, Z ∈ faces g → ∀ i ∈ Z, t i = t₀ → F ⊆ Z := by
    rintro Z ⟨-, -, x, -, hxZ⟩ i hi hti k hk
    exact (hxZ k).2 (hgen i k (hti.trans (memF.1 hk).symm) x ((hxZ i).1 hi))
  have hFj : ∀ {Z}, F ⊆ Z → j₀ ∈ Z := fun h => h (memF.2 hj₀)
  -- signs along the line
  have sign₀ : ∀ i, (g i z < 0 ↔ t₀ < t i ∨ t i = t₀) ∧ (0 < g i z ↔ t i < t₀) := fun i => by
    have := line_signs (g := g) (z := z) hp 0 i
    rw [zero_smul, add_zero] at this
    rw [this.1, this.2, ← ht]
    rcases (hneg₀ i).lt_or_gt with h | h
    · refine ⟨⟨fun h' => absurd h' h.not_gt, ?_⟩, fun _ => h.trans ht₀, fun _ => h⟩
      rintro (h' | h') <;> linarith
    · have := hmin i h
      exact ⟨⟨fun _ => (this.lt_or_eq).imp id Eq.symm, fun _ => h⟩, fun h' => absurd h h'.not_gt,
        fun h' => absurd this h'.not_ge⟩
  have sign₁ : ∀ i, (g i (z + t₁ • p) < 0 ↔ t₀ < t i) ∧
      (0 < g i (z + t₁ • p) ↔ t i < t₀ ∨ t i = t₀) := fun i => by
    rw [(line_signs hp t₁ i).1, (line_signs hp t₁ i).2, ← ht, ← le_iff_lt_or_eq]
    refine ⟨⟨fun h => ht₁.trans h, ht₁' i⟩, fun h => ?_, fun h => h.trans_lt ht₁⟩
    by_contra h'
    exact (ht₁' i (not_le.1 h')).not_gt h
  have hFfaces : F ∈ faces g := by
    refine ⟨⟨j₀, memF.2 hj₀⟩, fun h => ?_, y, hy, fun i => memF.trans (hy₀ i).symm⟩
    obtain ⟨i, hi⟩ := hpos
    have := memF.1 (h ▸ Finset.mem_univ i)
    linarith
  have hFN : ¬ N F := fun ⟨i, hi, h⟩ => h.ne' (memF.1 hi)
  have hFM : ¬ M F := fun ⟨i, hi, h⟩ => h.ne (memF.1 hi)
  have hNM : ∀ {Z}, Z ∈ faces g → F ⊆ Z → Z ≠ F → N Z ∨ M Z := by
    intro Z _ hFZ hne
    obtain ⟨i, hi, hiF⟩ := Finset.not_subset.1 fun h => hne (h.antisymm hFZ)
    rcases lt_trichotomy (t i) t₀ with h | h | h
    exacts [Or.inr ⟨i, hi, h⟩, absurd (memF.2 h) hiF, Or.inl ⟨i, hi, h⟩]
  have hvis : visible g z = {Z ∈ faces g | N Z} ∪ {Z ∈ faces g | F ⊆ Z} := by
    ext Z
    constructor
    · rintro ⟨hZ, i, hi, hiz⟩
      exact ((sign₀ i).1.1 hiz).imp (fun h => ⟨hZ, i, hi, h⟩) fun h => ⟨hZ, hclass hZ i hi h⟩
    · rintro (⟨hZ, i, hi, h⟩ | ⟨hZ, h⟩)
      exacts [⟨hZ, i, hi, (sign₀ i).1.2 (Or.inl h)⟩,
        ⟨hZ, j₀, hFj h, (sign₀ j₀).1.2 (Or.inr hj₀)⟩]
  have hhor : horizon g z
      = {Z ∈ faces g | N Z ∧ M Z} ∪ {Z ∈ faces g | F ⊆ Z ∧ M Z} := by
    ext Z
    constructor
    · rintro ⟨hZ, ⟨i, hi, hiz⟩, k, hk, hkz⟩
      exact ((sign₀ i).1.1 hiz).imp (fun h => ⟨hZ, ⟨i, hi, h⟩, k, hk, (sign₀ k).2.1 hkz⟩)
        fun h => ⟨hZ, hclass hZ i hi h, k, hk, (sign₀ k).2.1 hkz⟩
    · rintro (⟨hZ, ⟨i, hi, h⟩, k, hk, h'⟩ | ⟨hZ, h, k, hk, h'⟩)
      exacts [⟨hZ, ⟨i, hi, (sign₀ i).1.2 (Or.inl h)⟩, k, hk, (sign₀ k).2.2 h'⟩,
        ⟨hZ, ⟨j₀, hFj h, (sign₀ j₀).1.2 (Or.inr hj₀)⟩, k, hk, (sign₀ k).2.2 h'⟩]
  set A : Set (Finset ι) := {Z ∈ faces g | F ⊆ Z ∧ Z ≠ F} with hA
  have hins : {Z ∈ faces g | F ⊆ Z} = insert F A := by
    ext Z
    by_cases hZF : Z = F
    · simp [hA, hZF, hFfaces]
    · simp only [hA, mem_ofPred_eq, mem_insert_iff, hZF, false_or, ne_eq, not_false_iff, and_true]
  have hcone : chains Comparable f {Z ∈ faces g | F ⊆ Z}
      = join (full {f F}) (chains Comparable f A) := by
    rw [hins]
    exact chains_insert fun x hx => ⟨Or.inl hx.2.1, Or.inr hx.2.1⟩
  have huA : f F ∉ verts (chains Comparable f A) := by
    rw [verts_chains]
    rintro ⟨Z, hZ, h⟩
    exact hZ.2.2 (hf hZ.1 hFfaces h)
  by_cases hN₀ : ∃ i, t₀ < t i
  swap
  · -- a single facet is visible
    have hnoN : ∀ Z, ¬ N Z := fun Z ⟨i, _, h⟩ => hN₀ ⟨i, h⟩
    have hv : visible g z = {Z ∈ faces g | F ⊆ Z} := by
      rw [hvis]
      ext Z
      simp [hnoN Z]
    have hh : horizon g z = A := by
      rw [hhor]
      ext Z
      simp only [mem_union, hA, mem_ofPred_eq, hnoN Z, false_and, and_false, false_or]
      constructor
      · exact fun ⟨hZ, hFZ, hMZ⟩ => ⟨hZ, hFZ, fun e => hFM (e ▸ hMZ)⟩
      · exact fun ⟨hZ, hFZ, hne⟩ => ⟨hZ, hFZ, (hNM hZ hFZ hne).resolve_left (hnoN Z)⟩
    rw [hv, hh, hcone]
    exact Ball.cone (isComplex_chains (toFinite _)) huA
  set P : Set (Finset ι) := {Z ∈ faces g | F ⊆ Z ∧ N Z} with hP
  set P' : Set (Finset ι) := {Z ∈ faces g | F ⊆ Z ∧ M Z} with hP'
  set Q : Set (Finset ι) := {Z ∈ faces g | F ⊆ Z ∧ N Z ∧ M Z} with hQ
  -- the two halves of the base are balls, by the cone one dimension lower
  set z' : LinearMap.ker (g j₀) := ⟨z + t₀ • p, by
    rw [LinearMap.mem_ker, apply_line hp]
    simp [← ht, hj₀]⟩ with hz'
  set g' : {i // t i ≠ t₀} → LinearMap.ker (g j₀) →ₗ[ℝ] ℝ :=
    fun i => (g i.1).comp (LinearMap.ker (g j₀)).subtype with hg'
  have hg'app : ∀ i x, g' i x = g i.1 x.1 := fun _ _ => rfl
  set e : Finset {i // t i ≠ t₀} → Finset ι := fun Z =>
      Z.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ F
    with he
  have meme : ∀ {Z : Finset {i // t i ≠ t₀}} {i} (hi : t i ≠ t₀), i ∈ e Z ↔
      (⟨i, hi⟩ : {i // t i ≠ t₀}) ∈ Z := by
    intro Z i hi
    simp [he, memF, hi]
  have heF : ∀ Z, F ⊆ e Z := fun Z => Finset.subset_union_right
  have einj : Function.Injective e := fun Z W h => by
    ext ⟨i, hi⟩
    rw [← meme hi, h, meme hi]
  have ecomp : ∀ Z W, Comparable (e Z) (e W) ↔ Comparable Z W := by
    have sub : ∀ Z W, e Z ⊆ e W ↔ Z ⊆ W := fun Z W =>
      ⟨fun h i hi => (meme i.2).1 (h ((meme i.2).2 hi)), fun h => Finset.union_subset_union
        (Finset.map_subset_map.2 h) subset_rfl⟩
    exact fun Z W => or_congr (sub Z W) (sub W Z)
  have efaces : ∀ {Z}, Z ∈ faces g' → e Z ∈ A := by
    rintro Z ⟨⟨⟨i, hi⟩, hiZ⟩, huniv, x, hx, hxZ⟩
    have hker : g j₀ x.1 = 0 := LinearMap.mem_ker.1 x.2
    have hzero : ∀ k, t k = t₀ → g k x.1 = 0 := fun k hk => hgen j₀ k (hj₀.trans hk.symm) _ hker
    refine ⟨⟨⟨i, (meme hi).2 hiZ⟩, fun h => huniv ?_, x.1, fun k => ?_, fun k => ?_⟩, heF Z,
      fun h => ?_⟩
    · exact Finset.eq_univ_iff_forall.2 fun k => (meme k.2).1 (h ▸ Finset.mem_univ _)
    · by_cases hk : t k = t₀
      exacts [(hzero k hk).ge, hx ⟨k, hk⟩]
    · by_cases hk : t k = t₀
      · simp [he, memF.2 hk, hzero k hk]
      · rw [meme hk, hxZ]
        rfl
    · exact hi (memF.1 (h ▸ (meme hi).2 hiZ))
  have esurj : ∀ {Z}, Z ∈ A → ∃ Z' ∈ faces g', e Z' = Z := by
    rintro Z ⟨⟨-, huniv, x, hx, hxZ⟩, hFZ, hne⟩
    set Z' : Finset {i // t i ≠ t₀} := Finset.univ.filter fun i => i.1 ∈ Z with hZ'
    have heq : e Z' = Z := by
      ext i
      by_cases hi : t i = t₀
      · simp [he, memF.2 hi, hFZ (memF.2 hi)]
      · simp [meme hi, hZ']
    refine ⟨Z', ⟨?_, ?_, ⟨x, LinearMap.mem_ker.2 ((hxZ j₀).1 (hFj hFZ))⟩, fun i => hx i.1,
      fun i => ?_⟩, heq⟩
    · obtain ⟨i, hi, hiF⟩ := Finset.not_subset.1 fun h => hne (h.antisymm hFZ)
      exact ⟨⟨i, fun h => hiF (memF.2 h)⟩, by simpa [hZ'] using hi⟩
    · intro h
      refine huniv (Finset.eq_univ_iff_forall.2 fun i => ?_)
      by_cases hi : t i = t₀
      · exact hFZ (memF.2 hi)
      · rw [← heq, meme hi, h]
        exact Finset.mem_univ _
    · simp [hZ', hxZ, hg'app]
  have hsgn : ∀ (i : {i // t i ≠ t₀}), (g' i z' < 0 ↔ t₀ < t i.1) ∧
      (g' i (-z') < 0 ↔ t i.1 < t₀) ∧ (0 < g' i z' ↔ t i.1 < t₀) := fun i => by
    rw [map_neg, neg_lt_zero, hg'app]
    exact ⟨(line_signs hp t₀ i.1).1, (line_signs hp t₀ i.1).2, (line_signs hp t₀ i.1).2⟩
  have eN : ∀ {Z}, (∃ i ∈ Z, g' i z' < 0) ↔ N (e Z) := by
    intro Z
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i.1, (meme i.2).2 hi, (hsgn i).1.1 h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨⟨i, h.ne'⟩, (meme h.ne').1 hi, (hsgn ⟨i, h.ne'⟩).1.2 h⟩
  have eM : ∀ {Z}, (∃ i ∈ Z, g' i (-z') < 0) ↔ M (e Z) := by
    intro Z
    constructor
    · rintro ⟨i, hi, h⟩
      exact ⟨i.1, (meme i.2).2 hi, (hsgn i).2.1.1 h⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨⟨i, h.ne⟩, (meme h.ne).1 hi, (hsgn ⟨i, h.ne⟩).2.1.2 h⟩
  have eM' : ∀ {Z}, (∃ i ∈ Z, 0 < g' i z') ↔ M (e Z) := fun {Z} => by
    rw [← eM]
    exact exists_congr fun i => and_congr_right fun _ => by rw [(hsgn i).2.2, (hsgn i).2.1]
  have eimage : ∀ (q' : Finset {i // t i ≠ t₀} → Prop) (q : Finset ι → Prop),
      (∀ Z, q' Z ↔ q (e Z)) → ¬ q F →
      e '' {Z ∈ faces g' | q' Z} = {Z ∈ faces g | F ⊆ Z ∧ q Z} := by
    intro q' q hq hqF
    ext Z
    constructor
    · rintro ⟨W, ⟨hW, hqW⟩, rfl⟩
      exact ⟨(efaces hW).1, heF W, (hq W).1 hqW⟩
    · rintro ⟨hZ, hFZ, hqZ⟩
      obtain ⟨W, hW, rfl⟩ := esurj ⟨hZ, hFZ, fun h => hqF (h ▸ hqZ)⟩
      exact ⟨W, ⟨hW, (hq W).2 hqZ⟩, rfl⟩
  have tr : ∀ {X : Set (Finset {i // t i ≠ t₀})}, chains Comparable f (e '' X)
      = chains Comparable (f ∘ e) X :=
    fun {X} => chains_image einj.injOn fun x _ y _ => ecomp x y
  have hneg' : ∃ i, g' i z' < 0 := hN₀.elim fun i hi => ⟨⟨i, hi.ne'⟩, (hsgn ⟨i, hi.ne'⟩).1.2 hi⟩
  have hpos' : ∃ i, 0 < g' i z' := hpos.elim fun i hi =>
    ⟨⟨i, (hi.trans ht₀).ne⟩, (hsgn ⟨i, (hi.trans ht₀).ne⟩).2.2.2 (hi.trans ht₀)⟩
  have hne' : ∀ i, g' i z' ≠ 0 := fun i h => by
    rw [hg'app, apply_line hp, mul_eq_zero, sub_eq_zero] at h
    exact i.2 ((h.resolve_left (hp i.1).ne').symm)
  have hp' : ∃ p', ∀ i, 0 < g' i p' := by
    refine ⟨⟨y, LinearMap.mem_ker.2 ((hy₀ j₀).2 hj₀)⟩, fun i => ?_⟩
    rw [hg'app]
    exact (hy i.1).lt_of_ne' fun h => i.2 ((hy₀ i.1).1 h)
  have hfe : InjOn (f ∘ e) (faces g') := hf.comp einj.injOn fun Z hZ => (efaces hZ).1
  have hQimg : e '' horizon g' z' = Q :=
    eimage _ (fun Z => N Z ∧ M Z) (fun Z => and_congr eN eM') fun h => hFN h.1
  have bP : Ball (chains Comparable f P) (chains Comparable f Q) := by
    rw [← hQimg, show P = e '' visible g' z' from (eimage _ N (fun Z => eN) hFN).symm, tr, tr]
    exact ihker _ rfl g' z' hp' hne' hneg' hpos' hfe
  have bP' : Ball (chains Comparable f P') (chains Comparable f Q) := by
    have hor : horizon g' (-z') = horizon g' z' := by
      ext Z
      simp only [horizon, mem_ofPred_eq, map_neg, neg_lt_zero, neg_pos]
      exact and_congr_right fun _ => and_comm
    rw [← hQimg, show P' = e '' visible g' (-z') from (eimage _ M (fun Z => eM) hFM).symm, tr, tr,
      ← hor]
    refine ihker _ rfl g' (-z') hp' (fun i => by simpa using hne' i) ?_ ?_ hfe
    · obtain ⟨i, hi⟩ := hpos'
      exact ⟨i, by simpa using hi⟩
    · obtain ⟨i, hi⟩ := hneg'
      exact ⟨i, by simpa using hi⟩
  -- the part visible just before reaching the facet
  have hv₁ : visible g (z + t₁ • p) = {Z ∈ faces g | N Z} := by
    ext Z
    exact and_congr_right fun _ => exists_congr fun i => and_congr_right fun _ => (sign₁ i).1
  set H : Set (Finset ι) := horizon g (z + t₁ • p) with hH
  have hH' : ∀ {Z}, Z ∈ H ↔ Z ∈ faces g ∧ N Z ∧ (M Z ∨ F ⊆ Z) := by
    intro Z
    constructor
    · rintro ⟨hZ, ⟨i, hi, h⟩, k, hk, h'⟩
      exact ⟨hZ, ⟨i, hi, (sign₁ i).1.1 h⟩, ((sign₁ k).2.1 h').imp (fun e' => ⟨k, hk, e'⟩)
        (hclass hZ k hk)⟩
    · rintro ⟨hZ, ⟨i, hi, h⟩, ⟨k, hk, h'⟩ | h'⟩
      exacts [⟨hZ, ⟨i, hi, (sign₁ i).1.2 h⟩, k, hk, (sign₁ k).2.2 (Or.inl h')⟩,
        ⟨hZ, ⟨i, hi, (sign₁ i).1.2 h⟩, j₀, hFj h', (sign₁ j₀).2.2 (Or.inr hj₀)⟩]
  have hPH : P ⊆ H := fun Z ⟨hZ, hFZ, hNZ⟩ => hH'.2 ⟨hZ, hNZ, Or.inr hFZ⟩
  have hQP : Q ⊆ P := fun Z ⟨hZ, hFZ, hNZ, _⟩ => ⟨hZ, hFZ, hNZ⟩
  have hsep : ∀ x ∈ H, x ∉ P → ∀ y ∈ P, y ∉ Q → ¬ Comparable x y := by
    rintro x hx hxP W ⟨hW, hFW, hNW⟩ hWQ hc
    obtain ⟨hxf, hNx, hMx⟩ := hH'.1 hx
    have hFx : ¬ F ⊆ x := fun h => hxP ⟨hxf, h, hNx⟩
    rcases hc with h | h
    exacts [hWQ ⟨hW, hFW, hNW, hMup h (hMx.resolve_right hFx)⟩, hFx (hFW.trans h)]
  have hinjH : InjOn f H := hf.mono fun Z hZ => hZ.1
  have hAPP : A = P ∪ P' := by
    ext Z
    constructor
    · rintro ⟨hZ, hFZ, hne⟩
      exact (hNM hZ hFZ hne).imp (fun h => ⟨hZ, hFZ, h⟩) fun h => ⟨hZ, hFZ, h⟩
    · rintro (⟨hZ, hFZ, h⟩ | ⟨hZ, hFZ, h⟩)
      exacts [⟨hZ, hFZ, fun e' => hFN (e' ▸ h)⟩, ⟨hZ, hFZ, fun e' => hFM (e' ▸ h)⟩]
  have hAch : chains Comparable f A = chains Comparable f P ∪ chains Comparable f P' := by
    rw [hAPP]
    exact chains_union_upper (fun h h' => ⟨h'.1.trans h, hNup h h'.2⟩)
      fun h h' => ⟨h'.1.trans h, hMup h h'.2⟩
  have hball := ih hN₀
  rw [hv₁] at hball
  have glue := Ball.glue (u := f F) hball bP bP' (by
      rw [verts_chains]
      rintro ⟨Z, hZ, h⟩
      exact hFN (hf hZ.1 hFfaces h ▸ hZ.2))
    (by
      rw [verts_chains]
      rintro ⟨Z, hZ, h⟩
      exact hFN (hf hZ.1 hFfaces h ▸ hZ.2.2))
    (by
      rw [verts_chains]
      rintro ⟨Z, hZ, h⟩
      exact hFM (hf hZ.1 hFfaces h ▸ hZ.2.2))
    (by
      rw [chains_inter (A := P) (B := P') (hf.mono fun Z hZ => hZ.elim And.left And.left)]
      congr 1
      ext Z
      exact ⟨fun ⟨⟨hZ, hFZ, hn⟩, _, _, hm⟩ => ⟨hZ, hFZ, hn, hm⟩,
        fun ⟨hZ, hFZ, hn, hm⟩ => ⟨⟨hZ, hFZ, hn⟩, hZ, hFZ, hm⟩⟩)
    (by
      rw [← hAch, ← hcone, chains_inter (A := {Z ∈ faces g | N Z}) (B := {Z ∈ faces g | F ⊆ Z})
        (hf.mono fun Z hZ => hZ.elim And.left And.left)]
      congr 1
      ext Z
      exact ⟨fun ⟨⟨hZ, hn⟩, _, hFZ⟩ => ⟨hZ, hFZ, hn⟩,
        fun ⟨hZ, hFZ, hn⟩ => ⟨⟨hZ, hn⟩, hZ, hFZ⟩⟩)
    (chains_mono hPH)
    (fun s hs hsP τ hτ hτP => chains_subchain hinjH hPH hsep hs hsP hτ hτP)
  rw [← hAch, ← hcone, chains_diff hinjH hPH hQP hsep] at glue
  have hdiff : H \ (P \ Q) = {Z ∈ faces g | N Z ∧ M Z} := by
    ext Z
    constructor
    · rintro ⟨hZ, hnot⟩
      obtain ⟨hZf, hn, hm⟩ := hH'.1 hZ
      refine ⟨hZf, hn, hm.elim id fun hFZ => ?_⟩
      by_contra hM'
      exact hnot ⟨⟨hZf, hFZ, hn⟩, fun hq => hM' hq.2.2.2⟩
    · rintro ⟨hZ, hn, hm⟩
      exact ⟨hH'.2 ⟨hZ, hn, Or.inl hm⟩, fun ⟨hp', hq⟩ => hq ⟨hZ, hp'.2.1, hn, hm⟩⟩
  rw [hdiff] at glue
  rw [hvis, hhor, chains_union_upper (fun h h' => hNup h h') (fun h h' => h'.trans h),
    chains_union_upper (fun h h' => ⟨hNup h h'.1, hMup h h'.2⟩)
      (fun h h' => ⟨h'.1.trans h, hMup h h'.2⟩)]
  exact glue

/-- The induction behind the line shelling, on the dimension and on the number of visible
hyperplanes. -/
theorem ball_chains_visible_aux.{u, v} : ∀ (n : ℕ) {E : Type u} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type v} [Fintype ι] [DecidableEq ι] (g : ι → E →ₗ[ℝ] ℝ) (z : E),
    Module.finrank ℝ E = n → (∃ p, ∀ i, 0 < g i p) → (∀ i, g i z ≠ 0) → (∃ i, g i z < 0) →
    (∃ i, 0 < g i z) → ∀ {f : Finset ι → U}, InjOn f (faces g) →
    Ball (chains Comparable f (visible g z)) (chains Comparable f (horizon g z)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro E _ _ _ ι _ _ g z hn hp₀ hz hneg hpos f hf
    obtain ⟨m, hm⟩ : ∃ m, (Finset.univ.filter fun i => g i z < 0).card = m := ⟨_, rfl⟩
    induction m using Nat.strong_induction_on generalizing z with
    | _ m ihm =>
    obtain ⟨p₀, hp₀'⟩ := hp₀
    obtain ⟨p, hp, hgen⟩ := exists_line g hp₀' hz
    set t := crossTime g z p with ht
    have sgn : ∀ i, (g i z < 0 ↔ 0 < t i) ∧ (0 < g i z ↔ t i < 0) := fun i => by
      have := line_signs (g := g) (z := z) hp 0 i
      rwa [zero_smul, add_zero] at this
    have hneg₀ : ∀ i, t i ≠ 0 := fun i h => by
      rcases (hz i).lt_or_gt with h' | h'
      · exact ((sgn i).1.1 h').ne' h
      · exact ((sgn i).2.1 h').ne h
    obtain ⟨j₀, hj₀, hjmin⟩ := (Finset.univ.filter fun i => 0 < t i).exists_min_image t
      (by obtain ⟨i, hi⟩ := hneg; exact ⟨i, by simpa using (sgn i).1.1 hi⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ hjmin
    obtain ⟨t₁, ht₁, ht₁'⟩ : ∃ t₁, t j₀ < t₁ ∧ ∀ i, t j₀ < t i → t₁ < t i := by
      obtain h | h := (Finset.univ.filter fun i => t j₀ < t i).eq_empty_or_nonempty
      · exact ⟨t j₀ + 1, lt_add_one _, fun i hi =>
          absurd (show i ∈ (Finset.univ.filter fun i => t j₀ < t i)
              by simpa using hi) (by simp [h])⟩
      · obtain ⟨k, hk, hkmin⟩ := Finset.exists_min_image _ t h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hkmin
        exact ⟨(t j₀ + t k) / 2, by linarith, fun i hi => by have := hkmin i hi; linarith⟩
    have sgn₁ : ∀ i, (g i (z + t₁ • p) < 0 ↔ t j₀ < t i) ∧
        (0 < g i (z + t₁ • p) ↔ t i ≤ t j₀) := fun i => by
      rw [(line_signs hp t₁ i).1, (line_signs hp t₁ i).2, ← ht]
      refine ⟨⟨fun h => ht₁.trans h, ht₁' i⟩, fun h => ?_, fun h => h.trans_lt ht₁⟩
      by_contra h'
      exact (ht₁' i (not_le.1 h')).not_gt h
    have hz₁ : ∀ i, g i (z + t₁ • p) ≠ 0 := fun i h => by
      rcases le_or_gt (t i) (t j₀) with h' | h'
      · exact ((sgn₁ i).2.2 h').ne' h
      · exact ((sgn₁ i).1.2 h').ne h
    have hlt : (Finset.univ.filter fun i => g i (z + t₁ • p) < 0).card < m := by
      rw [← hm]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i hi => ?_).2 ⟨j₀, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (sgn i).1.2 (hj₀.trans ((sgn₁ i).1.1 hi))
      · simpa using (sgn j₀).1.2 hj₀
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, (sgn₁ j₀).1, lt_irrefl,
          not_false_iff]
    have ih₁ : (∃ i, t j₀ < t i) → Ball (chains Comparable f (visible g (z + t₁ • p)))
        (chains Comparable f (horizon g (z + t₁ • p))) := fun ⟨i, hi⟩ =>
      ihm _ hlt (z + t₁ • p) hz₁ ⟨i, (sgn₁ i).1.2 hi⟩ ⟨j₀, (sgn₁ j₀).2.2 le_rfl⟩ rfl
    by_cases hfacet : ∃ y, (∀ i, 0 ≤ g i y) ∧ ∀ i, g i y = 0 ↔ t i = t j₀
    · obtain ⟨y, hy, hy₀⟩ := hfacet
      refine ball_chains_visible_facet hp hgen hy hy₀ rfl hj₀ hjmin hneg₀ ?_ ht₁ ht₁' hf ih₁ ?_
      · obtain ⟨i, hi⟩ := hpos
        exact ⟨i, (sgn i).2.1 hi⟩
      · intro E' hE' g' z' hp' hz' hneg' hpos' f' hf'
        refine ihn _ ?_ g' z' rfl hp' hz' hneg' hpos' hf'
        rw [← hn, hE']
        refine Submodule.finrank_lt fun htop => (hp j₀).ne' ?_
        exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top)
    -- crossing a redundant hyperplane changes nothing
    have extreme : ∀ {Z}, Z ∈ faces g ∨ Z = Finset.univ → ∀ {j}, j ∈ Z → ∀ {σ : ℝ}, σ ≠ 0 →
        (∀ i ∈ Z, 0 ≤ σ * (t j - t i)) → t j ≠ t j₀ := by
      intro Z hZ j hj σ hσ hext heq
      obtain ⟨x, hx, hxZ⟩ : ∃ x, (∀ i, 0 ≤ g i x) ∧ ∀ i, i ∈ Z ↔ g i x = 0 := by
        rcases hZ with hZ | rfl
        exacts [hZ.2.2, ⟨0, by simp, by simp⟩]
      obtain ⟨y, hy, hy₀⟩ := exists_facet_point hp hgen hx ((hxZ j).1 hj) hσ
        fun i hi => hext i ((hxZ i).2 hi)
      exact hfacet ⟨y, hy, fun i => (hy₀ i).trans (by rw [← ht, heq])⟩
    have negkeep : ∀ {Z}, Z ∈ faces g ∨ Z = Finset.univ → (∃ i ∈ Z, g i z < 0) →
        ∃ i ∈ Z, g i (z + t₁ • p) < 0 := by
      rintro Z hZ ⟨i, hi, hiz⟩
      obtain ⟨j, hj, hjmax⟩ := Z.exists_max_image t ⟨i, hi⟩
      have hjpos : 0 < t j := ((sgn i).1.1 hiz).trans_le (hjmax i hi)
      refine ⟨j, hj, (sgn₁ j).1.2 ((hjmin j hjpos).lt_of_ne' ?_)⟩
      exact extreme hZ hj one_ne_zero fun k hk => by linarith [hjmax k hk]
    have poskeep : ∀ {Z}, Z ∈ faces g → (∃ i ∈ Z, 0 < g i (z + t₁ • p)) →
        ∃ i ∈ Z, 0 < g i z := by
      rintro Z hZ ⟨i, hi, hiz⟩
      obtain ⟨j, hj, hjmin'⟩ := Z.exists_min_image t ⟨i, hi⟩
      refine ⟨j, hj, (sgn j).2.2 ?_⟩
      have hlej : t j < t j₀ := ((hjmin' i hi).trans ((sgn₁ i).2.1 hiz)).lt_of_ne
        (extreme (Or.inl hZ) hj (by norm_num : (-1 : ℝ) ≠ 0) fun k hk => by
          linarith [hjmin' k hk])
      exact (hneg₀ j).lt_or_gt.resolve_right fun h => absurd (hjmin j h) hlej.not_ge
    have negback : ∀ i, g i (z + t₁ • p) < 0 → g i z < 0 := fun i h =>
      (sgn i).1.2 (hj₀.trans ((sgn₁ i).1.1 h))
    have posgo : ∀ i, 0 < g i z → 0 < g i (z + t₁ • p) := fun i h =>
      (sgn₁ i).2.2 (((sgn i).2.1 h).trans hj₀).le
    have hvis : visible g z = visible g (z + t₁ • p) := by
      ext Z
      exact and_congr_right fun hZ => ⟨negkeep (Or.inl hZ), fun ⟨i, hi, h⟩ => ⟨i, hi, negback i h⟩⟩
    have hhor : horizon g z = horizon g (z + t₁ • p) := by
      ext Z
      refine and_congr_right fun hZ => and_congr ⟨negkeep (Or.inl hZ),
        fun ⟨i, hi, h⟩ => ⟨i, hi, negback i h⟩⟩ ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, posgo i h⟩, poskeep hZ⟩
    rw [hvis, hhor]
    obtain ⟨i, hi⟩ := hneg
    obtain ⟨k, -, hk⟩ := negkeep (Or.inr rfl) ⟨i, Finset.mem_univ i, hi⟩
    exact ih₁ ⟨k, (sgn₁ k).1.1 hk⟩

/-- The proper faces of a polyhedral cone visible from a general point form a ball whose boundary
is the horizon. -/
theorem ball_chains_visible [FiniteDimensional ℝ E]
    {g : ι → E →ₗ[ℝ] ℝ} {z p : E} (hp : ∀ i, 0 < g i p) (hz : ∀ i, g i z ≠ 0)
    (hneg : ∃ i, g i z < 0) (hpos : ∃ i, 0 < g i z) {f : Finset ι → U}
    (hf : InjOn f (faces g)) :
    Ball (chains Comparable f (visible g z)) (chains Comparable f (horizon g z)) :=
  ball_chains_visible_aux _ g z rfl ⟨p, hp⟩ hz hneg hpos hf

end Canon.Stellar

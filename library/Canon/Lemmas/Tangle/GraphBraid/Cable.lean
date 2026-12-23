/-
Braids of vertical lines and of a cable of strands that pass in front of them without crossing
one another.
-/
import Canon.Lemmas.Tangle.GraphBraid.Family
import Canon.Lemmas.Tangle.GraphBraid.Levels
import Canon.Lemmas.Tangle.GraphBraid.Product

/-!
# Vertical lines and a cable in front of them

The strands of the braids of this file are vertical lines over the abscissas of a list `c` and
the graphs over the height of `m` plane curves `Q j`, the strands of a cable
(`TangleB.cableStrands`). The strands of the cable keep their order from left to right at every
height, and each of them is in front of every vertical line it passes (`TangleB.IsCable`).

* `TangleB.IsCable.isGraphBraid`: such strands form a braid of graphs;
* `TangleB.IsCable.mem_carrier_tangle`: its points;
* `TangleB.IsCable.fixedEndIsotopic`: two such braids over the same vertical lines, whose cables
  have the same end points, are fixed-end isotopic;
* `TangleB.IsCable.isProduct`: such a braid, cut at a level at which the cable lies on the line
  `y = 0`, is the product of its two parts;
* `TangleB.IsCable.isLevelWord_tangle_of_list`: the sign word of such a level;
* `TangleB.IsGraphBraid.isLevelWord_tangle_of_list`: the sign word of a level of a braid of
  graphs, read from a list of the abscissas and directions of its strands.
-/

open Set
open scoped ContDiff

namespace TangleB

/-- Different entries of a list of strands with increasing abscissas have different
abscissas. -/
theorem get_injective_of_pairwise_fst_lt {c : List (ℝ × Bool)}
    (hc : c.Pairwise fun a b => a.1 < b.1) {j k : Fin c.length}
    (hjk : (c.get j).1 = (c.get k).1) : j = k := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact absurd hjk (List.pairwise_iff_get.1 hc j k hlt).ne
  · exact heq
  · exact absurd hjk (List.pairwise_iff_get.1 hc k j hgt).ne'

namespace IsGraphBraid

variable {n : ℕ} {W H : ℝ} {P : Fin n → ℝ → ℝ × ℝ}

/-- **The sign word of a level, from a list of strands.** If at the height `z` the strands of a
braid of graphs lie over pairwise different abscissas, and `l` lists these abscissas in
increasing order, each with the direction of its strand, then the level reads the directions
of `l`. -/
theorem isLevelWord_tangle_of_list (h : IsGraphBraid W H P) (d : Fin n → Bool) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) H) (hinj : ∀ i k, (P i z).1 = (P k z).1 → i = k)
    {l : List (ℝ × Bool)} (hl : l.Pairwise fun a b => a.1 < b.1)
    (hmem : ∀ a, a ∈ l ↔ ∃ i, a = ((P i z).1, d i)) :
    (h.tangle d).IsLevelWord 0 W z (l.map Prod.snd) := by
  choose f hf using fun (a : ℝ × Bool) (ha : a ∈ l) => (hmem a).1 ha
  have hσ : (l.pmap f fun _ ha => ha).Pairwise fun i k => (P i z).1 < (P k z).1 := by
    refine hl.pmap (fun _ ha => ha) fun a ha b hb hab => ?_
    have e1 : (P (f a ha) z).1 = a.1 := (congrArg Prod.fst (hf a ha)).symm
    have e2 : (P (f b hb) z).1 = b.1 := (congrArg Prod.fst (hf b hb)).symm
    rw [e1, e2]
    exact hab
  have hall : ∀ i, i ∈ l.pmap f fun _ ha => ha := by
    intro i
    have hi : ((P i z).1, d i) ∈ l := (hmem _).2 ⟨i, rfl⟩
    exact List.mem_pmap.2 ⟨_, hi, hinj _ _ (congrArg Prod.fst (hf _ hi)).symm⟩
  have key := h.isLevelWord_tangle d hz hσ hall
  have e : (l.pmap f fun _ ha => ha).map d = l.map Prod.snd := by
    rw [List.map_pmap, ← List.pmap_eq_map (p := fun a => a ∈ l) (f := Prod.snd) (l := l)
      fun _ ha => ha]
    exact List.pmap_congr_left l fun a ha _ _ => (congrArg Prod.snd (hf a ha)).symm
  rw [e] at key
  exact key

end IsGraphBraid

variable {m : ℕ}

/-- The strands of a braid of a cable and vertical lines: first the strands of the cable, the
graphs of the plane curves `Q j`, and then the vertical lines over the abscissas of the entries
of `c`. -/
def cableStrands (c : List (ℝ × Bool)) (Q : Fin m → ℝ → ℝ × ℝ) :
    Fin (m + c.length) → ℝ → ℝ × ℝ :=
  Fin.append Q fun j _ => ((c.get j).1, 0)

/-- The directions of the strands of a braid of a cable and vertical lines: the strand `j` of
the cable is run downwards when `s j` holds, and the vertical strands as `c` says. -/
def cableDirs (c : List (ℝ × Bool)) (s : Fin m → Bool) : Fin (m + c.length) → Bool :=
  Fin.append s fun j => (c.get j).2

/-- The first `m` strands of a braid of a cable and vertical lines are the strands of the cable. -/
@[simp] theorem cableStrands_castAdd (c : List (ℝ × Bool)) (Q : Fin m → ℝ → ℝ × ℝ) (j : Fin m) :
    cableStrands c Q (Fin.castAdd c.length j) = Q j :=
  Fin.append_left _ _ j

/-- The strands after the cable are the vertical lines over the abscissas of the entries of `c`. -/
@[simp] theorem cableStrands_natAdd (c : List (ℝ × Bool)) (Q : Fin m → ℝ → ℝ × ℝ)
    (j : Fin c.length) : cableStrands c Q (Fin.natAdd m j) = fun _ => ((c.get j).1, 0) :=
  Fin.append_right _ _ j

/-- The first `m` strands of a braid of a cable and vertical lines have the directions `s` of the
strands of the cable. -/
@[simp] theorem cableDirs_castAdd (c : List (ℝ × Bool)) (s : Fin m → Bool) (j : Fin m) :
    cableDirs c s (Fin.castAdd c.length j) = s j :=
  Fin.append_left _ _ j

/-- The vertical strands after the cable have the directions that the entries of `c` give. -/
@[simp] theorem cableDirs_natAdd (c : List (ℝ × Bool)) (s : Fin m → Bool) (j : Fin c.length) :
    cableDirs c s (Fin.natAdd m j) = (c.get j).2 :=
  Fin.append_right _ _ j

/-- The vertical lines over the abscissas of `c` and the graphs of the plane curves `Q j`, the
strands of a cable, form a braid in the box of width `W` and height `H` in which the cable is in
front: the abscissas increase along `c` and lie in the box, the curves are smooth, stay in the
open rectangle `(0, W) × (-1, 1)` and lie on the line `y = 0` at the heights `0` and `H`, at
every height the strands of the cable are ordered from left to right, and wherever a strand of
the cable passes over a vertical line it is in front of it. -/
structure IsCable (W H : ℝ) (c : List (ℝ × Bool)) (Q : Fin m → ℝ → ℝ × ℝ) : Prop where
  width_pos : 0 < W
  height_pos : 0 < H
  sorted : c.Pairwise fun a b => a.1 < b.1
  strand_mem : ∀ a ∈ c, 0 < a.1 ∧ a.1 < W
  contDiff : ∀ j, ContDiff ℝ ∞ (Q j)
  mem : ∀ j, ∀ z ∈ Icc (0 : ℝ) H,
    0 < (Q j z).1 ∧ (Q j z).1 < W ∧ -1 < (Q j z).2 ∧ (Q j z).2 < 1
  bot : ∀ j, (Q j 0).2 = 0
  top : ∀ j, (Q j H).2 = 0
  ordered : ∀ j k, j < k → ∀ z ∈ Icc (0 : ℝ) H, (Q j z).1 < (Q k z).1
  front : ∀ j, ∀ z ∈ Icc (0 : ℝ) H, ∀ a ∈ c, (Q j z).1 = a.1 → (Q j z).2 < 0

namespace IsCable

variable {W H : ℝ} {c : List (ℝ × Bool)} {Q Q' : Fin m → ℝ → ℝ × ℝ}

/-- Different strands of the cable lie over different abscissas at every height. -/
theorem cable_injective (h : IsCable W H c Q) {j k : Fin m} {z : ℝ} (hz : z ∈ Icc (0 : ℝ) H)
    (e : (Q j z).1 = (Q k z).1) : j = k := by
  rcases lt_trichotomy j k with hlt | heq | hgt
  · exact absurd e (h.ordered j k hlt z hz).ne
  · exact heq
  · exact absurd e (h.ordered k j hgt z hz).ne'

/-- Vertical lines and a cable in front of them form a braid of graphs. -/
theorem isGraphBraid (h : IsCable W H c Q) : IsGraphBraid W H (cableStrands c Q) where
  width_pos := h.width_pos
  height_pos := h.height_pos
  contDiff := fun i => by
    induction i using Fin.addCases with
    | left j =>
      rw [cableStrands_castAdd]
      exact h.contDiff j
    | right j =>
      rw [cableStrands_natAdd]
      exact contDiff_const
  mem := fun i z hz => by
    induction i using Fin.addCases with
    | left j =>
      rw [cableStrands_castAdd]
      exact h.mem j z hz
    | right j =>
      rw [cableStrands_natAdd]
      have := h.strand_mem _ (List.get_mem c j)
      exact ⟨this.1, this.2, by norm_num, by norm_num⟩
  bot := fun i => by
    induction i using Fin.addCases with
    | left j =>
      rw [cableStrands_castAdd]
      exact h.bot j
    | right j => rw [cableStrands_natAdd]
  top := fun i => by
    induction i using Fin.addCases with
    | left j =>
      rw [cableStrands_castAdd]
      exact h.top j
    | right j => rw [cableStrands_natAdd]
  inj := fun i k z hz e => by
    induction i using Fin.addCases with
    | left j =>
      induction k using Fin.addCases with
      | left k =>
        rw [cableStrands_castAdd, cableStrands_castAdd] at e
        rw [h.cable_injective hz (congrArg Prod.fst e)]
      | right k =>
        rw [cableStrands_castAdd, cableStrands_natAdd] at e
        have e1 : (Q j z).1 = (c.get k).1 := congrArg Prod.fst e
        have e2 : (Q j z).2 = 0 := congrArg Prod.snd e
        exact absurd e2 (h.front j z hz _ (List.get_mem c k) e1).ne
    | right j =>
      induction k using Fin.addCases with
      | left k =>
        rw [cableStrands_castAdd, cableStrands_natAdd] at e
        have e1 : (Q k z).1 = (c.get j).1 := (congrArg Prod.fst e).symm
        have e2 : (Q k z).2 = 0 := (congrArg Prod.snd e).symm
        exact absurd e2 (h.front k z hz _ (List.get_mem c j) e1).ne
      | right k =>
        simp only [cableStrands_natAdd] at e
        have e1 : (c.get j).1 = (c.get k).1 := (Prod.ext_iff.1 e).1
        rw [get_injective_of_pairwise_fst_lt h.sorted e1]

/-- The points of a braid of vertical lines and a cable. -/
theorem mem_carrier_tangle (h : IsCable W H c Q) (d : Fin (m + c.length) → Bool)
    {p : ℝ × ℝ × ℝ} :
    p ∈ (h.isGraphBraid.tangle d).carrier ↔ p.2.2 ∈ Icc (0 : ℝ) H ∧
      ((∃ a ∈ c, p.1 = a.1 ∧ p.2.1 = 0) ∨
        ∃ j, p.1 = (Q j p.2.2).1 ∧ p.2.1 = (Q j p.2.2).2) := by
  rw [h.isGraphBraid.mem_carrier_tangle]
  constructor
  · rintro ⟨i, z, hz, rfl⟩
    refine ⟨hz, ?_⟩
    induction i using Fin.addCases with
    | left j =>
      rw [cableStrands_castAdd]
      exact Or.inr ⟨j, rfl, rfl⟩
    | right j =>
      rw [cableStrands_natAdd]
      exact Or.inl ⟨_, List.get_mem c j, rfl, rfl⟩
  · rintro ⟨hz, ⟨a, ha, h1, h2⟩ | ⟨j, h1, h2⟩⟩
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
      refine ⟨Fin.natAdd m j, p.2.2, hz, ?_⟩
      rw [cableStrands_natAdd]
      exact Prod.ext h1 (Prod.ext h2 rfl)
    · refine ⟨Fin.castAdd c.length j, p.2.2, hz, ?_⟩
      rw [cableStrands_castAdd]
      exact Prod.ext h1 (Prod.ext h2 rfl)

/-- The levels of the strands of a braid of vertical lines and a cable: they increase with the
index, so the strands of the cable lie in front of the vertical lines. -/
noncomputable def depthLevel (n : ℕ) (i : Fin n) : ℝ := -1 / ((i : ℕ) + 1 : ℝ)

/-- The levels of the strands are at most `1` in absolute value. -/
theorem abs_depthLevel_le (n : ℕ) (i : Fin n) : |depthLevel n i| ≤ 1 := by
  have hi : (1 : ℝ) ≤ (i : ℕ) + 1 := by
    have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    linarith
  rw [depthLevel, abs_div, abs_neg, abs_one, abs_of_pos (by linarith)]
  exact (div_le_one (by linarith)).2 hi

/-- The level of a strand increases strictly with its index. -/
theorem depthLevel_lt (n : ℕ) {i k : Fin n} (hik : i < k) : depthLevel n i < depthLevel n k := by
  have hi : (0 : ℝ) < (i : ℕ) + 1 := by positivity
  have hk : ((i : ℕ) : ℝ) + 1 < (k : ℕ) + 1 := by
    have : ((i : ℕ) : ℝ) < (k : ℕ) := by exact_mod_cast hik
    linarith
  have := one_div_lt_one_div_of_lt hi hk
  rw [depthLevel, depthLevel, neg_div, neg_div]
  linarith

/-- Distinct strands have distinct levels. -/
theorem depthLevel_injective (n : ℕ) : Function.Injective (depthLevel n) := by
  intro i k e
  rcases lt_trichotomy i k with hlt | heq | hgt
  · exact absurd e (depthLevel_lt n hlt).ne
  · exact heq
  · exact absurd e (depthLevel_lt n hgt).ne'

/-- In a braid of vertical lines and a cable in front of them the strands are ordered in depth
by their levels. -/
theorem depth_pos (h : IsCable W H c Q) (i k : Fin (m + c.length)) (hik : i ≠ k) {z : ℝ}
    (hz : z ∈ Ioo (0 : ℝ) H) (hx : (cableStrands c Q i z).1 = (cableStrands c Q k z).1) :
    0 < (depthLevel _ i - depthLevel _ k) *
      ((cableStrands c Q i z).2 - (cableStrands c Q k z).2) := by
  have hz' : z ∈ Icc (0 : ℝ) H := Ioo_subset_Icc_self hz
  induction i using Fin.addCases with
  | left j =>
    induction k using Fin.addCases with
    | left k =>
      rw [cableStrands_castAdd, cableStrands_castAdd] at hx
      exact absurd (by rw [h.cable_injective hz' hx]) hik
    | right k =>
      rw [cableStrands_castAdd, cableStrands_natAdd] at hx ⊢
      have hy := h.front j z hz' _ (List.get_mem c k) hx
      have hlt : Fin.castAdd c.length j < Fin.natAdd m k := by
        rw [Fin.lt_def]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
      exact mul_pos_of_neg_of_neg (sub_neg.2 (depthLevel_lt _ hlt)) (by simpa using hy)
  | right j =>
    induction k using Fin.addCases with
    | left k =>
      rw [cableStrands_castAdd, cableStrands_natAdd] at hx ⊢
      have hy := h.front k z hz' _ (List.get_mem c j) hx.symm
      have hlt : Fin.castAdd c.length k < Fin.natAdd m j := by
        rw [Fin.lt_def]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        omega
      exact mul_pos (sub_pos.2 (depthLevel_lt _ hlt)) (by simpa using hy)
    | right k =>
      rw [cableStrands_natAdd, cableStrands_natAdd] at hx
      exact absurd (by rw [get_injective_of_pairwise_fst_lt h.sorted hx]) hik

/-- **Cables with the same ends.** Two braids of the same vertical lines and of cables in front
of them, whose strands have the same end points, are fixed-end isotopic. -/
theorem fixedEndIsotopic (h : IsCable W H c Q) (h' : IsCable W H c Q')
    (hbot : ∀ j, Q j 0 = Q' j 0) (htop : ∀ j, Q j H = Q' j H) :
    (FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero H) fun _ => false).FixedEndIsotopic
      (FramedTangleB.graphBraid h'.isGraphBraid (isGraphFraming_zero H) fun _ => false) :=
  FramedTangleB.fixedEndIsotopic_graphBraid_of_depths h.isGraphBraid h'.isGraphBraid
    (fun i => by
      induction i using Fin.addCases with
      | left j => rw [cableStrands_castAdd, cableStrands_castAdd, hbot j]
      | right j => rw [cableStrands_natAdd, cableStrands_natAdd])
    (fun i => by
      induction i using Fin.addCases with
      | left j => rw [cableStrands_castAdd, cableStrands_castAdd, htop j]
      | right j => rw [cableStrands_natAdd, cableStrands_natAdd])
    (depthLevel _) (abs_depthLevel_le _) (depthLevel_injective _)
    (fun i k hik z hz hx => h.depth_pos i k hik hz hx)
    (fun i k hik z hz hx => h'.depth_pos i k hik hz hx)

/-- The part of a braid of vertical lines and a cable below a level at which the cable lies on
the line `y = 0`. -/
theorem lower {H₁ H₂ : ℝ} (h : IsCable W (H₁ + H₂) c Q) (h₁ : 0 ≤ H₁) (h₂ : 0 < H₂)
    (hy : ∀ j, (Q j H₂).2 = 0) : IsCable W H₂ c Q where
  width_pos := h.width_pos
  height_pos := h₂
  sorted := h.sorted
  strand_mem := h.strand_mem
  contDiff := h.contDiff
  mem := fun j z hz => h.mem j z ⟨hz.1, by linarith [hz.2]⟩
  bot := h.bot
  top := hy
  ordered := fun j k hjk z hz => h.ordered j k hjk z ⟨hz.1, by linarith [hz.2]⟩
  front := fun j z hz => h.front j z ⟨hz.1, by linarith [hz.2]⟩

/-- The part of a braid of vertical lines and a cable above a level at which the cable lies on
the line `y = 0`, moved down to the bottom. -/
theorem upper {H₁ H₂ : ℝ} (h : IsCable W (H₁ + H₂) c Q) (h₁ : 0 < H₁) (h₂ : 0 ≤ H₂)
    (hy : ∀ j, (Q j H₂).2 = 0) : IsCable W H₁ c fun j z => Q j (z + H₂) where
  width_pos := h.width_pos
  height_pos := h₁
  sorted := h.sorted
  strand_mem := h.strand_mem
  contDiff := fun j => (h.contDiff j).comp (contDiff_id.add contDiff_const)
  mem := fun j z hz => h.mem j (z + H₂) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  bot := fun j => by
    show (Q j (0 + H₂)).2 = 0
    rw [zero_add]
    exact hy j
  top := h.top
  ordered := fun j k hjk z hz =>
    h.ordered j k hjk (z + H₂) ⟨by linarith [hz.1], by linarith [hz.2]⟩
  front := fun j z hz => h.front j (z + H₂) ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- **A cable cut at a level.** A braid of vertical lines and a cable, cut at a level at which
the cable lies on the line `y = 0`, is the product of its upper part on top of its lower
part. -/
theorem isProduct {H₁ H₂ : ℝ} (h : IsCable W (H₁ + H₂) c Q) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hy : ∀ j, (Q j H₂).2 = 0) (d : Fin (m + c.length) → Bool) :
    (FramedTangleB.graphBraid (h.upper h₁ h₂.le hy).isGraphBraid (isGraphFraming_zero H₁)
      d).IsProduct
      (FramedTangleB.graphBraid (h.lower h₁.le h₂ hy).isGraphBraid (isGraphFraming_zero H₂) d)
      (FramedTangleB.graphBraid h.isGraphBraid (isGraphFraming_zero (H₁ + H₂)) d) :=
  FramedTangleB.isProduct_graphBraid _ _ _ _ _ _ d (fun _ _ _ => rfl)
    (fun i z _ => by
      induction i using Fin.addCases with
      | left j => rw [cableStrands_castAdd, cableStrands_castAdd]
      | right j => rw [cableStrands_natAdd, cableStrands_natAdd])
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

/-- At a height at which the cable lies on the line `y = 0`, the strands of a braid of vertical
lines and a cable lie over pairwise different abscissas. -/
theorem fst_injective (h : IsCable W H c Q) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) H)
    (hy : ∀ j, (Q j z).2 = 0) {i k : Fin (m + c.length)}
    (e : (cableStrands c Q i z).1 = (cableStrands c Q k z).1) : i = k := by
  have hy' : ∀ i, (cableStrands c Q i z).2 = 0 := fun i => by
    induction i using Fin.addCases with
    | left j =>
      rw [cableStrands_castAdd]
      exact hy j
    | right j => rw [cableStrands_natAdd]
  exact h.isGraphBraid.inj i k z hz (Prod.ext e ((hy' i).trans (hy' k).symm))

/-- A braid of vertical lines and a cable whose strands stay on the line `y = 0` reads as the
empty word. -/
theorem isMorseWord_tangle_nil (h : IsCable W H c Q)
    (hy : ∀ j, ∀ z ∈ Icc (0 : ℝ) H, (Q j z).2 = 0) (d : Fin (m + c.length) → Bool) :
    (h.isGraphBraid.tangle d).IsMorseWord [] :=
  h.isGraphBraid.isMorseWord_tangle d [] List.Pairwise.nil
    (fun _ he => absurd he List.not_mem_nil) (fun _ he => absurd he List.not_mem_nil)
    (fun _ he => absurd he List.not_mem_nil) (fun _ he => absurd he List.not_mem_nil)
    (fun _ he => absurd he List.not_mem_nil) (fun _ he => absurd he List.not_mem_nil)
    (fun _ he => absurd he List.not_mem_nil)
    fun z hz _ _ _ e => h.fst_injective hz (fun j => hy j z hz) e

/-- **The sign word of a level of a cable braid.** If at the height `z` the cable lies on the
line `y = 0`, and `l` lists in increasing order the abscissas of the vertical lines and of the
strands of the cable at this height, each with its direction, then the level reads the
directions of `l`. -/
theorem isLevelWord_tangle_of_list (h : IsCable W H c Q) (s : Fin m → Bool) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) H) (hy : ∀ j, (Q j z).2 = 0) {l : List (ℝ × Bool)}
    (hl : l.Pairwise fun a b => a.1 < b.1)
    (hmem : ∀ a, a ∈ l ↔ a ∈ c ∨ ∃ j, a = ((Q j z).1, s j)) :
    (h.isGraphBraid.tangle (cableDirs c s)).IsLevelWord 0 W z (l.map Prod.snd) := by
  refine h.isGraphBraid.isLevelWord_tangle_of_list _ hz
    (fun _ _ e => h.fst_injective hz hy e) hl
    fun a => (hmem a).trans ⟨?_, ?_⟩
  · rintro (ha | ⟨j, rfl⟩)
    · obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ha
      refine ⟨Fin.natAdd m j, ?_⟩
      rw [cableStrands_natAdd, cableDirs_natAdd]
    · refine ⟨Fin.castAdd c.length j, ?_⟩
      rw [cableStrands_castAdd, cableDirs_castAdd]
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j =>
      rw [cableStrands_castAdd, cableDirs_castAdd]
      exact Or.inr ⟨j, rfl⟩
    | right j =>
      rw [cableStrands_natAdd, cableDirs_natAdd]
      exact Or.inl (List.get_mem c j)

/-- The word on the bottom line of a braid of vertical lines and a cable, read from a list of
the abscissas and directions of its strands on this line in increasing order. -/
theorem botWord_tangle_of_list (h : IsCable W H c Q) (s : Fin m → Bool) {l : List (ℝ × Bool)}
    (hl : l.Pairwise fun a b => a.1 < b.1)
    (hmem : ∀ a, a ∈ l ↔ a ∈ c ∨ ∃ j, a = ((Q j 0).1, s j)) :
    (h.isGraphBraid.tangle (cableDirs c s)).botWord = l.map Prod.snd :=
  (IsLevelWord.eq_botWord
    (h.isLevelWord_tangle_of_list s ⟨le_rfl, h.height_pos.le⟩ h.bot hl hmem)).symm

/-- The word on the top line of a braid of vertical lines and a cable, read from a list of the
abscissas and directions of its strands on this line in increasing order. -/
theorem topWord_tangle_of_list (h : IsCable W H c Q) (s : Fin m → Bool) {l : List (ℝ × Bool)}
    (hl : l.Pairwise fun a b => a.1 < b.1)
    (hmem : ∀ a, a ∈ l ↔ a ∈ c ∨ ∃ j, a = ((Q j H).1, s j)) :
    (h.isGraphBraid.tangle (cableDirs c s)).topWord = l.map Prod.snd :=
  (IsLevelWord.eq_topWord
    (h.isLevelWord_tangle_of_list s ⟨h.height_pos.le, le_rfl⟩ h.top hl hmem)).symm

end IsCable

end TangleB

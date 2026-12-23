/-
A triple point of a family of tangle diagrams: near the time of the triple point a small window
round it reads one of the two sides of the braid relation.
-/
import Canon.Lemmas.Tangle.WordBranches
import Canon.Lemmas.Tangle.MorseEvents
import Canon.Lemmas.Tangle.EventTriangle
import Canon.Lemmas.Tangle.HeightLevels

/-!
# The word of a triple point

Let a smooth family `G` of tangles have a triple point at the time `e`, over the point `q` of
the plane, and let none of its three branches be horizontal. Near `(e, q.2)` the three branches
are graphs `x = X (u, z)` over the height (`TangleB.exists_branches`) with pairwise different
slopes, so that each pair of branches crosses once, at a height that depends continuously on
the time. Two of the three crossing heights agree only if the three branches meet in one
point, which does not happen in Morse position. Listing the branches `A`, `B`, `C` with
decreasing slopes, the crossing of `A` and `C` then lies between the other two, and the window
reads the three crossings in one of two orders: the two sides of the braid relation
(`TangleB.IsTripleEvent.exists_isWordPairAt`). No transversality in the time is used.
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The level `z` of a diagram consists, in a window, of three regular points `jA`, `jB`, `jC`
at different depths whose slopes `dx / dz` decrease from `jA` to `jC`; the Booleans record
which points are in front and which are directed downwards. -/
private structure IsThreeLevel (T : TangleB a c) (x₀ x₁ z : ℝ)
    (jA jB jC : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (p₁₂ p₁₃ p₂₃ s₁ s₂ s₃ : Bool) :
    Prop where
  /-- No point of the level lies over the ends of the window. -/
  clear : T.IsClearLevel x₀ x₁ z
  /-- The points of the level in the window are the three points. -/
  mem : ∀ j, j ∈ T.levelJets x₀ x₁ z ↔ j = jA ∨ j = jB ∨ j = jC
  /-- The first two points lie at different depths. -/
  depth₁₂ : jA.1.2.1 ≠ jB.1.2.1 ∧ (p₁₂ = true ↔ jA.1.2.1 < jB.1.2.1)
  /-- The first and the third point lie at different depths. -/
  depth₁₃ : jA.1.2.1 ≠ jC.1.2.1 ∧ (p₁₃ = true ↔ jA.1.2.1 < jC.1.2.1)
  /-- The last two points lie at different depths. -/
  depth₂₃ : jB.1.2.1 ≠ jC.1.2.1 ∧ (p₂₃ = true ↔ jB.1.2.1 < jC.1.2.1)
  /-- The first point is a regular point of the height. -/
  dir₁ : jA.2.2.2 ≠ 0 ∧ (s₁ = true ↔ jA.2.2.2 < 0)
  /-- The second point is a regular point of the height. -/
  dir₂ : jB.2.2.2 ≠ 0 ∧ (s₂ = true ↔ jB.2.2.2 < 0)
  /-- The third point is a regular point of the height. -/
  dir₃ : jC.2.2.2 ≠ 0 ∧ (s₃ = true ↔ jC.2.2.2 < 0)
  /-- The slope of the second point is smaller than that of the first. -/
  slope₁₂ : jB.2.1 / jB.2.2.2 < jA.2.1 / jA.2.2.2
  /-- The slope of the third point is smaller than that of the second. -/
  slope₂₃ : jC.2.1 / jC.2.2.2 < jB.2.1 / jB.2.2.2

namespace IsThreeLevel

variable {T : TangleB a c} {x₀ x₁ z : ℝ}
  {jA jB jC : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {p₁₂ p₁₃ p₂₃ s₁ s₂ s₃ : Bool}

/-- A level of three points over different points of the plane is regular. -/
private theorem exists_isLevelWord
    (h : IsThreeLevel T x₀ x₁ z jA jB jC p₁₂ p₁₃ p₂₃ s₁ s₂ s₃)
    (hAB : jA.1.1 ≠ jB.1.1) (hAC : jA.1.1 ≠ jC.1.1) (hBC : jB.1.1 ≠ jC.1.1) :
    ∃ l, T.IsLevelWord x₀ x₁ z l := by
  refine exists_isLevelWord_of_finite h.clear ?_ ?_ ?_
  · refine (Set.toFinite ({jA, jB, jC} : Set _)).subset fun j hj => ?_
    rcases (h.mem j).mp hj with rfl | rfl | rfl <;> simp
  · intro j hj
    rcases (h.mem j).mp hj with rfl | rfl | rfl
    · exact h.dir₁.1
    · exact h.dir₂.1
    · exact h.dir₃.1
  · intro j hj j' hj' hx
    rcases (h.mem j).mp hj with rfl | rfl | rfl <;> rcases (h.mem j').mp hj' with rfl | rfl | rfl
    · rfl
    · exact absurd hx hAB
    · exact absurd hx hAC
    · exact absurd hx.symm hAB
    · rfl
    · exact absurd hx hBC
    · exact absurd hx.symm hAC
    · exact absurd hx.symm hBC
    · rfl

/-- The first two points cross and the third lies on their right. -/
private theorem isLayerAt₁₂_right
    (h : IsThreeLevel T x₀ x₁ z jA jB jC p₁₂ p₁₃ p₂₃ s₁ s₂ s₃)
    (hx : jA.1.1 = jB.1.1) (hC : jA.1.1 < jC.1.1) :
    T.IsLayerAt x₀ x₁ z ⟨[], .box (p₁₂, s₁, s₂), [s₃]⟩ := by
  have key := isLayerAt_of_cross (jsL := []) (jsR := [jC]) h.clear
    (fun j => (h.mem j).trans (by simp only [List.mem_singleton, List.not_mem_nil]; tauto))
    hx h.depth₁₂.1 h.dir₁.1 h.dir₂.1 h.slope₁₂
    h.depth₁₂.2 h.dir₁.2 h.dir₂.2 List.Pairwise.nil (List.pairwise_singleton _ _) (by simp)
    (by simpa using hC) (by simp) (by simpa using h.dir₃.1)
  have e : jetSigns [jC] = [s₃] := by rw [eq_decide_of_iff h.dir₃.2]; rfl
  rw [e] at key
  exact key

/-- The first two points cross and the third lies on their left. -/
private theorem isLayerAt₁₂_left
    (h : IsThreeLevel T x₀ x₁ z jA jB jC p₁₂ p₁₃ p₂₃ s₁ s₂ s₃)
    (hx : jA.1.1 = jB.1.1) (hC : jC.1.1 < jA.1.1) :
    T.IsLayerAt x₀ x₁ z ⟨[s₃], .box (p₁₂, s₁, s₂), []⟩ := by
  have key := isLayerAt_of_cross (jsL := [jC]) (jsR := []) h.clear
    (fun j => (h.mem j).trans (by simp only [List.mem_singleton, List.not_mem_nil]; tauto))
    hx h.depth₁₂.1 h.dir₁.1 h.dir₂.1 h.slope₁₂
    h.depth₁₂.2 h.dir₁.2 h.dir₂.2 (List.pairwise_singleton _ _) List.Pairwise.nil
    (by simpa using hC) (by simp) (by simpa using h.dir₃.1) (by simp)
  have e : jetSigns [jC] = [s₃] := by rw [eq_decide_of_iff h.dir₃.2]; rfl
  rw [e] at key
  exact key

/-- The first and the third point cross and the second lies on their right. -/
private theorem isLayerAt₁₃_right
    (h : IsThreeLevel T x₀ x₁ z jA jB jC p₁₂ p₁₃ p₂₃ s₁ s₂ s₃)
    (hx : jA.1.1 = jC.1.1) (hB : jA.1.1 < jB.1.1) :
    T.IsLayerAt x₀ x₁ z ⟨[], .box (p₁₃, s₁, s₃), [s₂]⟩ := by
  have key := isLayerAt_of_cross (jsL := []) (jsR := [jB]) h.clear
    (fun j => (h.mem j).trans (by simp only [List.mem_singleton, List.not_mem_nil]; tauto))
    hx h.depth₁₃.1 h.dir₁.1 h.dir₃.1
    (h.slope₂₃.trans h.slope₁₂) h.depth₁₃.2 h.dir₁.2 h.dir₃.2 List.Pairwise.nil
    (List.pairwise_singleton _ _) (by simp) (by simpa using hB) (by simp)
    (by simpa using h.dir₂.1)
  have e : jetSigns [jB] = [s₂] := by rw [eq_decide_of_iff h.dir₂.2]; rfl
  rw [e] at key
  exact key

/-- The first and the third point cross and the second lies on their left. -/
private theorem isLayerAt₁₃_left
    (h : IsThreeLevel T x₀ x₁ z jA jB jC p₁₂ p₁₃ p₂₃ s₁ s₂ s₃)
    (hx : jA.1.1 = jC.1.1) (hB : jB.1.1 < jA.1.1) :
    T.IsLayerAt x₀ x₁ z ⟨[s₂], .box (p₁₃, s₁, s₃), []⟩ := by
  have key := isLayerAt_of_cross (jsL := [jB]) (jsR := []) h.clear
    (fun j => (h.mem j).trans (by simp only [List.mem_singleton, List.not_mem_nil]; tauto))
    hx h.depth₁₃.1 h.dir₁.1 h.dir₃.1
    (h.slope₂₃.trans h.slope₁₂) h.depth₁₃.2 h.dir₁.2 h.dir₃.2 (List.pairwise_singleton _ _)
    List.Pairwise.nil (by simpa using hB) (by simp) (by simpa using h.dir₂.1) (by simp)
  have e : jetSigns [jB] = [s₂] := by rw [eq_decide_of_iff h.dir₂.2]; rfl
  rw [e] at key
  exact key

/-- The last two points cross and the first lies on their right. -/
private theorem isLayerAt₂₃_right
    (h : IsThreeLevel T x₀ x₁ z jA jB jC p₁₂ p₁₃ p₂₃ s₁ s₂ s₃)
    (hx : jB.1.1 = jC.1.1) (hA : jB.1.1 < jA.1.1) :
    T.IsLayerAt x₀ x₁ z ⟨[], .box (p₂₃, s₂, s₃), [s₁]⟩ := by
  have key := isLayerAt_of_cross (jsL := []) (jsR := [jA]) h.clear
    (fun j => (h.mem j).trans (by simp only [List.mem_singleton, List.not_mem_nil]; tauto))
    hx h.depth₂₃.1 h.dir₂.1 h.dir₃.1 h.slope₂₃
    h.depth₂₃.2 h.dir₂.2 h.dir₃.2 List.Pairwise.nil (List.pairwise_singleton _ _) (by simp)
    (by simpa using hA) (by simp) (by simpa using h.dir₁.1)
  have e : jetSigns [jA] = [s₁] := by rw [eq_decide_of_iff h.dir₁.2]; rfl
  rw [e] at key
  exact key

/-- The last two points cross and the first lies on their left. -/
private theorem isLayerAt₂₃_left
    (h : IsThreeLevel T x₀ x₁ z jA jB jC p₁₂ p₁₃ p₂₃ s₁ s₂ s₃)
    (hx : jB.1.1 = jC.1.1) (hA : jA.1.1 < jB.1.1) :
    T.IsLayerAt x₀ x₁ z ⟨[s₁], .box (p₂₃, s₂, s₃), []⟩ := by
  have key := isLayerAt_of_cross (jsL := [jA]) (jsR := []) h.clear
    (fun j => (h.mem j).trans (by simp only [List.mem_singleton, List.not_mem_nil]; tauto))
    hx h.depth₂₃.1 h.dir₂.1 h.dir₃.1 h.slope₂₃
    h.depth₂₃.2 h.dir₂.2 h.dir₃.2 (List.pairwise_singleton _ _) List.Pairwise.nil
    (by simpa using hA) (by simp) (by simpa using h.dir₁.1) (by simp)
  have e : jetSigns [jA] = [s₁] := by rw [eq_decide_of_iff h.dir₁.2]; rfl
  rw [e] at key
  exact key

end IsThreeLevel

/-- **Three branches in a window.** Let the levels of a window consist of the points of three
branches, graphs over the height with decreasing slopes, and let each pair of branches cross
once, at the heights `ζAB`, `ζAC`, `ζBC` inside the window. If the three branches never meet
in one point, the window reads as one of the two braid words. -/
private theorem isWordIn_of_isThreeLevel {T : TangleB a c} {x₀ x₁ a' b' : ℝ}
    {JA JB JC : ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} {ζAB ζAC ζBC : ℝ}
    {p₁₂ p₁₃ p₂₃ s₁ s₂ s₃ : Bool}
    (h : ∀ z ∈ Icc a' b', IsThreeLevel T x₀ x₁ z (JA z) (JB z) (JC z) p₁₂ p₁₃ p₂₃ s₁ s₂ s₃)
    (hAB : ∀ z ∈ Icc a' b', (z = ζAB → (JA z).1.1 = (JB z).1.1) ∧
      (z < ζAB → (JA z).1.1 < (JB z).1.1) ∧ (ζAB < z → (JB z).1.1 < (JA z).1.1))
    (hAC : ∀ z ∈ Icc a' b', (z = ζAC → (JA z).1.1 = (JC z).1.1) ∧
      (z < ζAC → (JA z).1.1 < (JC z).1.1) ∧ (ζAC < z → (JC z).1.1 < (JA z).1.1))
    (hBC : ∀ z ∈ Icc a' b', (z = ζBC → (JB z).1.1 = (JC z).1.1) ∧
      (z < ζBC → (JB z).1.1 < (JC z).1.1) ∧ (ζBC < z → (JC z).1.1 < (JB z).1.1))
    (hζAB : ζAB ∈ Ioo a' b') (hζAC : ζAC ∈ Ioo a' b') (hζBC : ζBC ∈ Ioo a' b')
    (hno : ∀ z ∈ Icc a' b', (JA z).1.1 = (JB z).1.1 → (JA z).1.1 = (JC z).1.1 → False) :
    T.IsWordIn x₀ x₁ a' b' []
        [⟨[], .box (p₁₂, s₁, s₂), [s₃]⟩, ⟨[s₂], .box (p₁₃, s₁, s₃), []⟩,
        ⟨[], .box (p₂₃, s₂, s₃), [s₁]⟩] ∨
      T.IsWordIn x₀ x₁ a' b' []
        [⟨[s₁], .box (p₂₃, s₂, s₃), []⟩, ⟨[], .box (p₁₃, s₁, s₃), [s₂]⟩,
        ⟨[s₃], .box (p₁₂, s₁, s₂), []⟩] := by
  have iAB := Ioo_subset_Icc_self hζAB
  have iAC := Ioo_subset_Icc_self hζAC
  have iBC := Ioo_subset_Icc_self hζBC
  have e1 : ζAB ≠ ζAC := fun he =>
    hno ζAB iAB ((hAB ζAB iAB).1 rfl) ((hAC ζAB iAB).1 he)
  have e2 : ζAB ≠ ζBC := fun he =>
    hno ζAB iAB ((hAB ζAB iAB).1 rfl) (((hAB ζAB iAB).1 rfl).trans ((hBC ζAB iAB).1 he))
  have e3 : ζAC ≠ ζBC := fun he =>
    hno ζAC iAC (((hAC ζAC iAC).1 rfl).trans ((hBC ζAC iAC).1 he).symm) ((hAC ζAC iAC).1 rfl)
  -- the regular levels
  have hreg : ∀ z ∈ Icc a' b', z ≠ ζAB → z ≠ ζAC → z ≠ ζBC → ∃ l, T.IsLevelWord x₀ x₁ z l := by
    intro z hz n1 n2 n3
    refine (h z hz).exists_isLevelWord ?_ ?_ ?_
    · rcases lt_or_gt_of_ne n1 with hlt | hlt
      · exact ((hAB z hz).2.1 hlt).ne
      · exact ((hAB z hz).2.2 hlt).ne'
    · rcases lt_or_gt_of_ne n2 with hlt | hlt
      · exact ((hAC z hz).2.1 hlt).ne
      · exact ((hAC z hz).2.2 hlt).ne'
    · rcases lt_or_gt_of_ne n3 with hlt | hlt
      · exact ((hBC z hz).2.1 hlt).ne
      · exact ((hBC z hz).2.2 hlt).ne'
  rcases lt_or_gt_of_ne e1 with h1 | h1
  · -- the first two branches cross first
    have hxB : (JB ζAC).1.1 < (JC ζAC).1.1 := by
      rw [← (hAC ζAC iAC).1 rfl]
      exact (hAB ζAC iAC).2.2 h1
    have h2 : ζAC < ζBC := by
      rcases lt_trichotomy ζAC ζBC with hlt | heq | hgt
      · exact hlt
      · exact absurd heq e3
      · exact absurd ((hBC ζAC iAC).2.2 hgt) (not_lt.mpr hxB.le)
    refine Or.inl (isWordIn_of_forall₂_isLayerAt (zs := [ζAB, ζAC, ζBC]) ?_ ?_ ?_ ?_)
    · simp [h1, h2, h1.trans h2]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hζAB
      · exact hζAC
      · exact hζBC
    · refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
      · exact (h ζAB iAB).isLayerAt₁₂_right ((hAB ζAB iAB).1 rfl) ((hAC ζAB iAB).2.1 h1)
      · exact (h ζAC iAC).isLayerAt₁₃_left ((hAC ζAC iAC).1 rfl) ((hAB ζAC iAC).2.2 h1)
      · refine (h ζBC iBC).isLayerAt₂₃_right ((hBC ζBC iBC).1 rfl) ?_
        rw [(hBC ζBC iBC).1 rfl]
        exact (hAC ζBC iBC).2.2 h2
    · intro z hz hzs
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzs
      exact hreg z hz hzs.1 hzs.2.1 hzs.2.2
  · -- the last two branches cross first
    have hxB : (JC ζAC).1.1 < (JB ζAC).1.1 := by
      rw [← (hAC ζAC iAC).1 rfl]
      exact (hAB ζAC iAC).2.1 h1
    have h2 : ζBC < ζAC := by
      rcases lt_trichotomy ζAC ζBC with hlt | heq | hgt
      · exact absurd ((hBC ζAC iAC).2.1 hlt) (not_lt.mpr hxB.le)
      · exact absurd heq e3
      · exact hgt
    refine Or.inr (isWordIn_of_forall₂_isLayerAt (zs := [ζBC, ζAC, ζAB]) ?_ ?_ ?_ ?_)
    · simp [h1, h2, h2.trans h1]
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact hζBC
      · exact hζAC
      · exact hζAB
    · refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
      · exact (h ζBC iBC).isLayerAt₂₃_left ((hBC ζBC iBC).1 rfl) ((hAB ζBC iBC).2.1 (h2.trans h1))
      · exact (h ζAC iAC).isLayerAt₁₃_right ((hAC ζAC iAC).1 rfl) ((hAB ζAC iAC).2.1 h1)
      · exact (h ζAB iAB).isLayerAt₁₂_left ((hAB ζAB iAB).1 rfl) ((hAC ζAB iAB).2.2 h1)
    · intro z hz hzs
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzs
      exact hreg z hz hzs.2.2 hzs.2.1 hzs.1

/-- The word of a triple point whose branches are listed with decreasing slopes. -/
private theorem IsTripleEvent.exists_isWordPairAt_of_slope {G : ℝ → TangleB a c}
    (hG : IsSmoothFamily G) {e : ℝ} {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ}
    (h : IsTripleEvent G e k t) (hz : ∀ l, (deriv (projCurve G (k l) e) (t l)).2 ≠ 0)
    (hq : 0 < (projCurve G (k 0) e (t 0)).2 ∧ (projCurve G (k 0) e (t 0)).2 < (G e).height)
    (hs₁₂ : (deriv ((G e).comp (k 1)) (t 1)).1 / (deriv ((G e).comp (k 1)) (t 1)).2.2 <
      (deriv ((G e).comp (k 0)) (t 0)).1 / (deriv ((G e).comp (k 0)) (t 0)).2.2)
    (hs₂₃ : (deriv ((G e).comp (k 2)) (t 2)).1 / (deriv ((G e).comp (k 2)) (t 2)).2.2 <
      (deriv ((G e).comp (k 1)) (t 1)).1 / (deriv ((G e).comp (k 1)) (t 1)).2.2) :
    ∃ p₁₂ p₁₃ p₂₃ s₁ s₂ s₃ : Bool,
      ¬(p₁₂ = true ∧ p₁₃ = false ∧ p₂₃ = true) ∧ ¬(p₁₂ = false ∧ p₁₃ = true ∧ p₂₃ = false) ∧
      IsWordPairAt G e (projCurve G (k 0) e (t 0))
        [⟨[], .box (p₁₂, s₁, s₂), [s₃]⟩, ⟨[s₂], .box (p₁₃, s₁, s₃), []⟩,
        ⟨[], .box (p₂₃, s₂, s₃), [s₁]⟩]
        [⟨[s₁], .box (p₂₃, s₂, s₃), []⟩, ⟨[], .box (p₁₃, s₁, s₃), [s₂]⟩,
        ⟨[s₃], .box (p₁₂, s₁, s₂), []⟩] := by
  set q := projCurve G (k 0) e (t 0) with hqdef
  have hproj : ∀ l, proj ((G e).comp (k l) (t l)) = q := fun l => by
    rw [comp_eq_familyCurve]
    exact h.proj_eq l
  have hreg : ∀ l, (deriv ((G e).comp (k l)) (t l)).2.2 ≠ 0 := fun l => by
    rw [← snd_deriv_projCurve]
    exact hz l
  have halone : ∀ j ∈ (G e).jets, proj j.1 = q → ∃ l, j.1 = (G e).comp (k l) (t l) := by
    intro j hj hp
    obtain ⟨κ', s, hs, rfl⟩ := (mem_jets_iff_comp _).mp hj
    have hd : s ∈ familyDomain κ' := by
      cases κ' with
      | inl i => exact hs
      | inr j => exact mem_univ s
    obtain ⟨l, hl⟩ := h.alone κ' s hd (by
      change proj (familyCurve G κ' e s) = q
      rw [← comp_eq_familyCurve]
      exact hp)
    exact ⟨l, by rw [comp_eq_familyCurve, comp_eq_familyCurve]; exact hl⟩
  obtain ⟨J, hJ0, hJc, hJd, ε, hε, hwin⟩ := exists_branches hG hq k t h.mem hproj hreg halone
  -- the three points over `q` lie at different depths
  have hdepth : ∀ l l', l ≠ l' → (J l (e, q.2)).1.2.1 ≠ (J l' (e, q.2)).1.2.1 := by
    intro l l' hne hy
    rw [hJ0, hJ0] at hy
    refine h.ne l l' hne ?_
    rw [← comp_eq_familyCurve, ← comp_eq_familyCurve]
    have h1 : proj ((G e).comp (k l) (t l)) = proj ((G e).comp (k l') (t l')) :=
      (hproj l).trans (hproj l').symm
    exact Prod.ext (congrArg Prod.fst h1 : (proj _).1 = (proj _).1)
      (Prod.ext hy (congrArg Prod.snd h1 : (proj _).2 = (proj _).2))
  have hx0 : ∀ l, (J l (e, q.2)).1.1 = q.1 := fun l => by
    rw [hJ0]
    exact (congrArg Prod.fst (hproj l) : (proj ((G e).comp (k l) (t l))).1 = q.1)
  have hw0 : ∀ l, (J l (e, q.2)).2.2.2 ≠ 0 := fun l => by
    rw [hJ0]
    exact hreg l
  have hcy : ∀ l, ContinuousAt (fun p => (J l p).1.2.1) (e, q.2) := fun l =>
    continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_fst.comp (hJc l)))
  have hcv : ∀ l, ContinuousAt (fun p => (J l p).2.1) (e, q.2) := fun l =>
    continuousAt_fst.comp (continuousAt_snd.comp (hJc l))
  have hcw : ∀ l, ContinuousAt (fun p => (J l p).2.2.2) (e, q.2) := fun l =>
    continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp (hJc l)))
  -- depths, directions and slopes persist
  have hEy : ∀ l l', l ≠ l' → ∀ᶠ p in 𝓝 (e, q.2), (J l p).1.2.1 ≠ (J l' p).1.2.1 ∧
      (decide ((J l (e, q.2)).1.2.1 < (J l' (e, q.2)).1.2.1) = true ↔
        (J l p).1.2.1 < (J l' p).1.2.1) := fun l l' hne =>
    eventually_ne_and_iff_lt (hcy l) (hcy l') (hdepth l l' hne) decide_eq_true_iff
  have hEw : ∀ l, ∀ᶠ p in 𝓝 (e, q.2), (J l p).2.2.2 ≠ 0 ∧
      (decide ((J l (e, q.2)).2.2.2 < 0) = true ↔ (J l p).2.2.2 < 0) := fun l =>
    eventually_ne_and_iff_lt (hcw l) continuousAt_const (hw0 l) decide_eq_true_iff
  have hs₁₂' : (J 1 (e, q.2)).2.1 / (J 1 (e, q.2)).2.2.2 <
      (J 0 (e, q.2)).2.1 / (J 0 (e, q.2)).2.2.2 := by
    rw [hJ0, hJ0]
    exact hs₁₂
  have hs₂₃' : (J 2 (e, q.2)).2.1 / (J 2 (e, q.2)).2.2.2 <
      (J 1 (e, q.2)).2.1 / (J 1 (e, q.2)).2.2.2 := by
    rw [hJ0, hJ0]
    exact hs₂₃
  have hEs₁₂ : ∀ᶠ p in 𝓝 (e, q.2),
      (J 1 p).2.1 / (J 1 p).2.2.2 < (J 0 p).2.1 / (J 0 p).2.2.2 :=
    ((hcv 1).div (hcw 1) (hw0 1)).eventually_lt ((hcv 0).div (hcw 0) (hw0 0)) hs₁₂'
  have hEs₂₃ : ∀ᶠ p in 𝓝 (e, q.2),
      (J 2 p).2.1 / (J 2 p).2.2.2 < (J 1 p).2.1 / (J 1 p).2.2.2 :=
    ((hcv 2).div (hcw 2) (hw0 2)).eventually_lt ((hcv 1).div (hcw 1) (hw0 1)) hs₂₃'
  -- the heights of the three crossings
  obtain ⟨ζAB, hζABc, hζABe, hζAB⟩ := exists_zero_of_hasDerivAt_pos
    (D := fun p => (J 0 p).1.1 - (J 1 p).1.1)
    (D' := fun p => (J 0 p).2.1 / (J 0 p).2.2.2 - (J 1 p).2.1 / (J 1 p).2.2.2)
    (by rw [hx0, hx0, sub_self])
    (hJd.mono fun p hp => (hp 0).1.sub (hp 1).1)
    (hJd.mono fun p hp => (hp 0).2.sub (hp 1).2)
    (hEs₁₂.mono fun p hp => sub_pos.mpr hp)
  obtain ⟨ζAC, hζACc, hζACe, hζAC⟩ := exists_zero_of_hasDerivAt_pos
    (D := fun p => (J 0 p).1.1 - (J 2 p).1.1)
    (D' := fun p => (J 0 p).2.1 / (J 0 p).2.2.2 - (J 2 p).2.1 / (J 2 p).2.2.2)
    (by rw [hx0, hx0, sub_self])
    (hJd.mono fun p hp => (hp 0).1.sub (hp 2).1)
    (hJd.mono fun p hp => (hp 0).2.sub (hp 2).2)
    ((hEs₁₂.and hEs₂₃).mono fun p hp => sub_pos.mpr (hp.2.trans hp.1))
  obtain ⟨ζBC, hζBCc, hζBCe, hζBC⟩ := exists_zero_of_hasDerivAt_pos
    (D := fun p => (J 1 p).1.1 - (J 2 p).1.1)
    (D' := fun p => (J 1 p).2.1 / (J 1 p).2.2.2 - (J 2 p).2.1 / (J 2 p).2.2.2)
    (by rw [hx0, hx0, sub_self])
    (hJd.mono fun p hp => (hp 1).1.sub (hp 2).1)
    (hJd.mono fun p hp => (hp 1).2.sub (hp 2).2)
    (hEs₂₃.mono fun p hp => sub_pos.mpr hp)
  refine ⟨decide ((J 0 (e, q.2)).1.2.1 < (J 1 (e, q.2)).1.2.1),
    decide ((J 0 (e, q.2)).1.2.1 < (J 2 (e, q.2)).1.2.1),
    decide ((J 1 (e, q.2)).1.2.1 < (J 2 (e, q.2)).1.2.1),
    decide ((J 0 (e, q.2)).2.2.2 < 0), decide ((J 1 (e, q.2)).2.2.2 < 0),
    decide ((J 2 (e, q.2)).2.2.2 < 0), ?_, ?_, ε, hε, fun x₀ x₁ h₀ h₀' h₁ h₁' => ?_⟩
  · rintro ⟨h1, h2, h3⟩
    rw [decide_eq_true_iff] at h1 h3
    rw [decide_eq_false_iff_not] at h2
    exact h2 (h1.trans h3)
  · rintro ⟨h1, h2, h3⟩
    rw [decide_eq_false_iff_not] at h1 h3
    rw [decide_eq_true_iff] at h2
    exact h3 (lt_of_le_of_lt (not_lt.mp h1) h2)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hwin x₀ x₁ h₀ h₀' h₁ h₁').and ((hEy 0 1 (by decide)).and ((hEy 0 2 (by decide)).and
      ((hEy 1 2 (by decide)).and ((eventually_all.mpr hEw).and (hEs₁₂.and (hEs₂₃.and
        (hζAB.and (hζAC.and hζBC)))))))))
  have hN := fun (u z : ℝ) (hu : |u - e| < r) (hzr : |z - q.2| < r) =>
    hball (y := (u, z)) (by
      rw [Prod.dist_eq]
      exact max_lt (by rwa [Real.dist_eq]) (by rwa [Real.dist_eq]))
  refine ⟨r, hr, fun a' b' ha ha' hb hb' => ?_⟩
  have hzr : ∀ z ∈ Icc a' b', |z - q.2| < r := fun z hz =>
    abs_lt.mpr ⟨lt_sub_iff_add_lt'.2 (ha.trans_le hz.1), sub_lt_iff_lt_add'.2 (hz.2.trans_lt hb')⟩
  have hthree : ∀ u, |u - e| < r → ∀ z ∈ Icc a' b',
      IsThreeLevel (G u) x₀ x₁ z (J 0 (u, z)) (J 1 (u, z)) (J 2 (u, z))
        (decide ((J 0 (e, q.2)).1.2.1 < (J 1 (e, q.2)).1.2.1))
        (decide ((J 0 (e, q.2)).1.2.1 < (J 2 (e, q.2)).1.2.1))
        (decide ((J 1 (e, q.2)).1.2.1 < (J 2 (e, q.2)).1.2.1))
        (decide ((J 0 (e, q.2)).2.2.2 < 0)) (decide ((J 1 (e, q.2)).2.2.2 < 0))
        (decide ((J 2 (e, q.2)).2.2.2 < 0)) := by
    intro u hu z hz
    obtain ⟨⟨hcl, hmem⟩, hy12, hy13, hy23, hw, hs12, hs23, -⟩ := hN u z hu (hzr z hz)
    refine ⟨hcl, fun j => (hmem j).trans ⟨?_, ?_⟩, hy12, hy13, hy23, hw 0, hw 1, hw 2, hs12,
      hs23⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hpAB : ∀ u, |u - e| < r → ∀ z ∈ Icc a' b',
      (z = ζAB u → (J 0 (u, z)).1.1 = (J 1 (u, z)).1.1) ∧
      (z < ζAB u → (J 0 (u, z)).1.1 < (J 1 (u, z)).1.1) ∧
      (ζAB u < z → (J 1 (u, z)).1.1 < (J 0 (u, z)).1.1) := by
    intro u hu z hz
    obtain ⟨-, -, -, -, -, -, -, hp, -, -⟩ := hN u z hu (hzr z hz)
    exact ⟨fun hh => sub_eq_zero.mp (hp.1 hh), fun hh => sub_neg.mp (hp.2.1 hh),
      fun hh => sub_pos.mp (hp.2.2 hh)⟩
  have hpAC : ∀ u, |u - e| < r → ∀ z ∈ Icc a' b',
      (z = ζAC u → (J 0 (u, z)).1.1 = (J 2 (u, z)).1.1) ∧
      (z < ζAC u → (J 0 (u, z)).1.1 < (J 2 (u, z)).1.1) ∧
      (ζAC u < z → (J 2 (u, z)).1.1 < (J 0 (u, z)).1.1) := by
    intro u hu z hz
    obtain ⟨-, -, -, -, -, -, -, -, hp, -⟩ := hN u z hu (hzr z hz)
    exact ⟨fun hh => sub_eq_zero.mp (hp.1 hh), fun hh => sub_neg.mp (hp.2.1 hh),
      fun hh => sub_pos.mp (hp.2.2 hh)⟩
  have hpBC : ∀ u, |u - e| < r → ∀ z ∈ Icc a' b',
      (z = ζBC u → (J 1 (u, z)).1.1 = (J 2 (u, z)).1.1) ∧
      (z < ζBC u → (J 1 (u, z)).1.1 < (J 2 (u, z)).1.1) ∧
      (ζBC u < z → (J 2 (u, z)).1.1 < (J 1 (u, z)).1.1) := by
    intro u hu z hz
    obtain ⟨-, -, -, -, -, -, -, -, -, hp⟩ := hN u z hu (hzr z hz)
    exact ⟨fun hh => sub_eq_zero.mp (hp.1 hh), fun hh => sub_neg.mp (hp.2.1 hh),
      fun hh => sub_pos.mp (hp.2.2 hh)⟩
  refine ⟨fun z hz hzq => ?_, ?_⟩
  · -- at the time of the event the levels off the triple point are regular
    have he : |e - e| < r := by simpa using hr
    refine (hthree e he z hz).exists_isLevelWord ?_ ?_ ?_
    · rcases lt_or_gt_of_ne hzq with hlt | hlt
      · exact ((hpAB e he z hz).2.1 (by rw [hζABe]; exact hlt)).ne
      · exact ((hpAB e he z hz).2.2 (by rw [hζABe]; exact hlt)).ne'
    · rcases lt_or_gt_of_ne hzq with hlt | hlt
      · exact ((hpAC e he z hz).2.1 (by rw [hζACe]; exact hlt)).ne
      · exact ((hpAC e he z hz).2.2 (by rw [hζACe]; exact hlt)).ne'
    · rcases lt_or_gt_of_ne hzq with hlt | hlt
      · exact ((hpBC e he z hz).2.1 (by rw [hζBCe]; exact hlt)).ne
      · exact ((hpBC e he z hz).2.2 (by rw [hζBCe]; exact hlt)).ne'
  · -- at the nearby times
    have hu1 : ∀ᶠ u in 𝓝 e, |u - e| < r := by
      filter_upwards [Metric.ball_mem_nhds e hr] with u hu
      rwa [Metric.mem_ball, Real.dist_eq] at hu
    have hI : Ioo a' b' ∈ 𝓝 q.2 := Ioo_mem_nhds ha' hb
    have hu2 : ∀ᶠ u in 𝓝 e, ζAB u ∈ Ioo a' b' := hζABc.tendsto.eventually (by rwa [hζABe])
    have hu3 : ∀ᶠ u in 𝓝 e, ζAC u ∈ Ioo a' b' := hζACc.tendsto.eventually (by rwa [hζACe])
    have hu4 : ∀ᶠ u in 𝓝 e, ζBC u ∈ Ioo a' b' := hζBCc.tendsto.eventually (by rwa [hζBCe])
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (hu1.and (hu2.and (hu3.and hu4)))]
      with u ⟨hu, h2, h3, h4⟩ hM
    refine isWordIn_of_isThreeLevel (JA := fun z => J 0 (u, z)) (JB := fun z => J 1 (u, z))
      (JC := fun z => J 2 (u, z)) (hthree u hu) (hpAB u hu) (hpAC u hu) (hpBC u hu) h2 h3 h4
      fun z hz hx1 hx2 => ?_
    -- in Morse position three points of the tangle do not lie over one point of the plane
    have h3l := hthree u hu z hz
    have hcar : ∀ {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}, j ∈ (G u).levelJets x₀ x₁ z →
        j.1 ∈ (G u).carrier ∧ j.1.2.2 = z := by
      rintro j ⟨hj, hjz, -, -⟩
      refine ⟨?_, hjz⟩
      rcases hj with ⟨i, s, hs, rfl⟩ | ⟨i, s, rfl⟩
      · exact Or.inl (mem_iUnion.2 ⟨i, s, hs, rfl⟩)
      · exact Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩)
    obtain ⟨cA, zA⟩ := hcar ((h3l.mem _).mpr (Or.inl rfl))
    obtain ⟨cB, zB⟩ := hcar ((h3l.mem _).mpr (Or.inr (Or.inl rfl)))
    obtain ⟨cC, zC⟩ := hcar ((h3l.mem _).mpr (Or.inr (Or.inr rfl)))
    rcases hM.generic.2.2 _ cA _ cB _ cC (Prod.ext hx1 (zA.trans zB.symm))
      (Prod.ext (hx1.symm.trans hx2) (zB.trans zC.symm)) with e1 | e1 | e1
    · exact h3l.depth₁₂.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e1)
    · exact h3l.depth₂₃.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e1)
    · exact h3l.depth₁₃.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e1)

/-- **A triple point reads the braid relation.** Let the family `G` have at the time `e` a
triple point over the point `q` of the plane, strictly between the faces of the box, none of
whose three branches is horizontal. Then, near the time `e`, every small window round `q` of
a member in Morse position reads one of the two sides of the braid relation of three strands:
with the strands numbered from the left at the bottom of the window, `sᵢ` says that the `i`-th
strand is directed downwards and `pᵢⱼ` that the `i`-th strand is in front of the `j`-th. The
three depth relations come from an order of the three strands. -/
theorem IsTripleEvent.exists_isWordPairAt {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {k : Fin 3 → Fin a ⊕ Fin c} {t : Fin 3 → ℝ} (h : IsTripleEvent G e k t)
    (hz : ∀ l, (deriv (projCurve G (k l) e) (t l)).2 ≠ 0)
    (hq : 0 < (projCurve G (k 0) e (t 0)).2 ∧ (projCurve G (k 0) e (t 0)).2 < (G e).height) :
    ∃ p₁₂ p₁₃ p₂₃ s₁ s₂ s₃ : Bool,
      (¬(p₁₂ = true ∧ p₁₃ = false ∧ p₂₃ = true) ∧ ¬(p₁₂ = false ∧ p₁₃ = true ∧ p₂₃ = false)) ∧
      IsWordPairAt G e (projCurve G (k 0) e (t 0))
        [⟨[], .box (p₁₂, s₁, s₂), [s₃]⟩, ⟨[s₂], .box (p₁₃, s₁, s₃), []⟩,
          ⟨[], .box (p₂₃, s₂, s₃), [s₁]⟩]
        [⟨[s₁], .box (p₂₃, s₂, s₃), []⟩, ⟨[], .box (p₁₃, s₁, s₃), [s₂]⟩,
          ⟨[s₃], .box (p₁₂, s₁, s₂), []⟩] := by
  -- list the branches with decreasing slopes
  have hreg : ∀ l, (deriv ((G e).comp (k l)) (t l)).2.2 ≠ 0 := fun l => by
    rw [← snd_deriv_projCurve]
    exact hz l
  have hinj : Function.Injective fun l =>
      -((deriv ((G e).comp (k l)) (t l)).1 / (deriv ((G e).comp (k l)) (t l)).2.2) := by
    intro l l' hs
    by_contra hne
    refine h.det_ne_zero l l' hne ?_
    rw [deriv_projCurve, deriv_projCurve, ← comp_eq_familyCurve, ← comp_eq_familyCurve]
    have h1 := neg_injective hs
    rw [div_eq_div_iff (hreg l) (hreg l')] at h1
    simp only [det2, proj]
    linarith
  obtain ⟨σ, h1, h2⟩ := exists_perm_lt_lt hinj
  have hp := h.proj_eq (σ 0)
  obtain ⟨p₁₂, p₁₃, p₂₃, s₁, s₂, s₃, hd, hd', key⟩ :=
    (h.comp_perm σ).exists_isWordPairAt_of_slope hG (fun l => hz (σ l))
      (by simpa only [Function.comp_apply, hp] using hq) (neg_lt_neg_iff.mp h1)
      (neg_lt_neg_iff.mp h2)
  exact ⟨p₁₂, p₁₃, p₂₃, s₁, s₂, s₃, ⟨hd, hd'⟩,
    by simpa only [Function.comp_apply, hp] using key⟩

end TangleB

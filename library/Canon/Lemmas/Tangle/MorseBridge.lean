/-
Morse position and words: a member of a family of tangles with vertical ends that is in Morse
position has a word, and a member whose diagram has a word is in Morse position.
-/
import Canon.Lemmas.Tangle.HeightLevels
import Canon.Lemmas.Tangle.MorseWordStatics
import Canon.Lemmas.Tangle.TransversalEnds

/-!
# Morse position and the word of a diagram

Morse position of a member of a family of tangles (`TangleB.IsMorseAt`) is stated through the
curves of the family: the projection is generic, the critical points of the height are
nondegenerate, no branch of a double point is critical and different nodes lie at different
heights. The word of a diagram (`TangleB.IsMorseWord`) is stated level by level, through the
points of the tangle with their velocities. This file shows that the two say the same.

* `TangleB.IsStrandWord.ne_zero_and_alone`: the points of a strand word are regular points of
  the height and alone over their points of the plane.
* `TangleB.IsNode.general_position`: over a node the diagram is in general position, also with
  respect to the height.
* `TangleB.IsMorseWord.exists_abscissa`: every level of a diagram with a word has an abscissa
  away from which its points are regular and alone, and which is the abscissa of a node when
  the level is not regular.
* `TangleB.IsMorseWord.hasGenericProjection`: a diagram with a word is generic.
* `TangleB.IsMorseAt.exists_isMorseWord`: a member in Morse position with vertical ends has a
  word.
* `TangleB.IsMorseWord.isMorseAt`: a member whose diagram has a word is in Morse position.
-/

open Set Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-! ### Points of a strand word and points over a node -/

/-- A point of a level in a window whose strands have a word is a regular point of the height
and is alone over its point of the plane. -/
theorem IsStrandWord.ne_zero_and_alone {T : TangleB a c} {x₀ x₁ z : ℝ} {l : List Bool}
    (h : T.IsStrandWord x₀ x₁ z l) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.levelJets x₀ x₁ z) :
    j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1 := by
  obtain ⟨js, hm, hp, hr, -⟩ := h
  refine ⟨hr j ((hm j).2 hj), fun j' hj' hq => ?_⟩
  have hx : j'.1.1 = j.1.1 := (congrArg Prod.fst hq : (proj j'.1).1 = (proj j.1).1)
  have hz : j'.1.2.2 = j.1.2.2 := (congrArg Prod.snd hq : (proj j'.1).2 = (proj j.1).2)
  have hj'm : j' ∈ T.levelJets x₀ x₁ z :=
    ⟨hj', hz.trans hj.2.1, by rw [hx]; exact hj.2.2.1, by rw [hx]; exact hj.2.2.2⟩
  by_contra hne
  exact fst_ne_of_pairwise_fst_lt hp ((hm j').2 hj'm) ((hm j).2 hj) (fun e => hne (by rw [e])) hx

/-- **General position over a node.** Over a node of a diagram the projected velocity does not
vanish, a critical point of the height is nondegenerate, two points of the tangle have
transversal branches neither of which is horizontal, and no three points of the tangle lie. -/
theorem IsNode.general_position {T : TangleB a c} {q : ℝ × ℝ} {g : Gen RibbonCat.sig}
    (h : T.IsNode q g) :
    (∀ j ∈ T.jets, proj j.1 = q → proj j.2 ≠ 0) ∧
    (∀ κ, ∀ t ∈ familyDomain (a := a) (c := c) κ, proj (T.comp κ t) = q →
      (deriv (T.comp κ) t).2.2 = 0 → iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t ≠ 0) ∧
    (∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j.1 = q → proj j'.1 = q → j.1 ≠ j'.1 →
      j.2.2.2 ≠ 0 ∧ det2 (proj j.2) (proj j'.2) ≠ 0) ∧
    ∀ j ∈ T.jets, ∀ j' ∈ T.jets, ∀ j'' ∈ T.jets, proj j.1 = q → proj j'.1 = q →
      proj j''.1 = q → j.1 = j'.1 ∨ j'.1 = j''.1 ∨ j.1 = j''.1 := by
  have hturn : ∀ top s, T.IsTurn q top s →
      (∀ j ∈ T.jets, proj j.1 = q → proj j.2 ≠ 0) ∧
      (∀ κ, ∀ t ∈ familyDomain (a := a) (c := c) κ, proj (T.comp κ t) = q →
        (deriv (T.comp κ) t).2.2 = 0 → iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t ≠ 0) ∧
      (∀ j ∈ T.jets, ∀ j' ∈ T.jets, proj j.1 = q → proj j'.1 = q → j.1 ≠ j'.1 →
        j.2.2.2 ≠ 0 ∧ det2 (proj j.2) (proj j'.2) ≠ 0) ∧
      ∀ j ∈ T.jets, ∀ j' ∈ T.jets, ∀ j'' ∈ T.jets, proj j.1 = q → proj j'.1 = q →
        proj j''.1 = q → j.1 = j'.1 ∨ j'.1 = j''.1 ∨ j.1 = j''.1 := by
    rintro top s ⟨κ₀, t₀, ht₀, -, -, hsec, hx, -, hall⟩
    refine ⟨fun j hj hq h0 => ?_, fun κ t ht hq _ => ?_, fun j hj j' hj' hq hq' hne => ?_,
      fun j hj j' hj' _ _ hq hq' _ => Or.inl ((hall j hj hq).trans (hall j' hj' hq').symm)⟩
    · have e := T.jets_ext hj (T.comp_mem_jets κ₀ ht₀) (hall j hj hq)
      rw [e] at h0
      exact hx (congrArg Prod.fst h0 : (proj (deriv (T.comp κ₀) t₀)).1 = (0 : ℝ × ℝ).1)
    · rw [T.iteratedDeriv_two_comp_eq_of_comp_eq ht ht₀ (hall _ (T.comp_mem_jets κ ht) hq)]
      cases top
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsec
        exact hsec.ne'
      · simp only [↓reduceIte] at hsec
        exact hsec.ne
    · exact absurd ((hall j hj hq).trans (hall j' hj' hq').symm) hne
  rcases g with g | s | s
  · obtain ⟨k, hk, k', hk', -, -, -, hall, hv, hv', hslope, -⟩ := h
    have key : ∀ j ∈ T.jets, proj j.1 = q → j = k ∨ j = k' := fun j hj hq =>
      (hall j hj hq).imp (T.jets_ext hj hk) (T.jets_ext hj hk')
    have hdet : det2 (proj k.2) (proj k'.2) ≠ 0 := by
      intro h0
      simp only [det2, proj] at h0
      have hs : k'.2.1 / k'.2.2.2 = k.2.1 / k.2.2.2 := by
        rw [div_eq_div_iff hv' hv]
        linarith
      exact hslope.ne hs
    have hdet' : det2 (proj k'.2) (proj k.2) ≠ 0 := by
      intro h0
      apply hdet
      simp only [det2, proj] at h0 ⊢
      linarith
    refine ⟨fun j hj hq h0 => ?_, fun κ t ht hq h0 => ?_, fun j hj j' hj' hq hq' hne => ?_,
      fun j hj j' hj' j'' hj'' hq hq' hq'' => ?_⟩
    · rcases key j hj hq with rfl | rfl
      · exact hv (congrArg Prod.snd h0 : (proj j.2).2 = (0 : ℝ × ℝ).2)
      · exact hv' (congrArg Prod.snd h0 : (proj j.2).2 = (0 : ℝ × ℝ).2)
    · rcases key _ (T.comp_mem_jets κ ht) hq with e | e
      · exact absurd (e ▸ h0 : k.2.2.2 = 0) hv
      · exact absurd (e ▸ h0 : k'.2.2.2 = 0) hv'
    · rcases key j hj hq with rfl | rfl <;> rcases key j' hj' hq' with rfl | rfl
      · exact absurd rfl hne
      · exact ⟨hv, hdet⟩
      · exact ⟨hv', hdet'⟩
      · exact absurd rfl hne
    · rcases key j hj hq with rfl | rfl <;> rcases key j' hj' hq' with rfl | rfl <;>
        rcases key j'' hj'' hq'' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
      · exact Or.inl rfl
  · exact hturn _ _ h
  · exact hturn _ _ h

/-! ### The levels of a diagram with a word -/

/-- The height of a point of a tangle lies between `0` and the height of the box. -/
theorem height_mem_Icc_of_mem_jets (T : TangleB a c) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) : j.1.2.2 ∈ Icc (0 : ℝ) T.height := by
  rcases hj with ⟨i, t, ht, rfl⟩ | ⟨k, t, rfl⟩
  · exact T.arc_snd_snd_mem_Icc i ht
  · exact ⟨(T.circle_snd_snd_mem_Ioo k t).1.le, (T.circle_snd_snd_mem_Ioo k t).2.le⟩

/-- Every level of a diagram with a word is regular or carries exactly one node. -/
theorem IsMorseWord.exists_isLevelWord_or_isLayerAt {T : TangleB a c}
    {w : List (Slab RibbonCat.sig)} (h : T.IsMorseWord w) {z : ℝ} (hz : z ∈ Icc 0 T.height) :
    (∃ l, T.IsLevelWord 0 T.width z l) ∨ ∃ s, T.IsLayerAt 0 T.width z s := by
  obtain ⟨zs, ws, -, -, hitem, -, hreg⟩ := h
  by_cases hzs : z ∈ zs
  · obtain ⟨ws', -, hi⟩ := exists_of_forall₂_of_mem hitem hzs
    obtain ⟨s, hs, -⟩ := isItemAt_nil_iff.mp hi
    exact Or.inr ⟨s, hs⟩
  · exact Or.inl (hreg z hz hzs).1

/-- **The levels of a diagram with a word.** Every level has an abscissa `x` such that the
points of the level that do not lie over `(x, z)` are regular points of the height, alone over
their points of the plane; and either `(x, z)` is a node of the diagram, or all points of the
level are regular and alone. -/
theorem IsMorseWord.exists_abscissa {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) (z : ℝ) :
    ∃ x : ℝ, (∀ j ∈ T.jets, j.1.2.2 = z → j.1.1 ≠ x →
        j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) ∧
      ((∃ g, T.IsNode (x, z) g) ∨ ∀ j ∈ T.jets, j.1.2.2 = z →
        j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) := by
  by_cases hz : z ∈ Icc 0 T.height
  · rcases h.exists_isLevelWord_or_isLayerAt hz with
      ⟨l, -, hl⟩ | ⟨s, -, x, -, -, hnode, hleft, hright⟩
    · have hall : ∀ j ∈ T.jets, j.1.2.2 = z →
          j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1 := fun j hj hjz =>
        hl.ne_zero_and_alone ⟨hj, hjz, (T.fst_mem_Ioo_of_mem_jets hj).1,
          (T.fst_mem_Ioo_of_mem_jets hj).2⟩
      exact ⟨0, fun j hj hjz _ => hall j hj hjz, Or.inr hall⟩
    · refine ⟨x, fun j hj hjz hne => ?_, Or.inl ⟨s.gen, hnode⟩⟩
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hleft.ne_zero_and_alone ⟨hj, hjz, (T.fst_mem_Ioo_of_mem_jets hj).1, hlt⟩
      · exact hright.ne_zero_and_alone ⟨hj, hjz, hgt, (T.fst_mem_Ioo_of_mem_jets hj).2⟩
  · have hno : ∀ j ∈ T.jets, j.1.2.2 = z →
        j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1 := fun j hj hjz =>
      absurd (hjz ▸ T.height_mem_Icc_of_mem_jets hj) hz
    exact ⟨0, fun j hj hjz _ => hno j hj hjz, Or.inr hno⟩

/-- A point of a diagram with a word is a regular point of the height that is alone over its
point of the plane, or it lies over a node of the diagram. -/
theorem IsMorseWord.ne_zero_and_alone_or_isNode {T : TangleB a c}
    {w : List (Slab RibbonCat.sig)} (h : T.IsMorseWord w) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hj : j ∈ T.jets) :
    (j.2.2.2 ≠ 0 ∧ ∀ j' ∈ T.jets, proj j'.1 = proj j.1 → j'.1 = j.1) ∨
      ∃ g, T.IsNode (proj j.1) g := by
  obtain ⟨x, hoff, hx⟩ := h.exists_abscissa j.1.2.2
  by_cases hjx : j.1.1 = x
  · rcases hx with ⟨g, hg⟩ | hall
    · refine Or.inr ⟨g, ?_⟩
      have e : proj j.1 = (x, j.1.2.2) := Prod.ext hjx rfl
      rw [e]
      exact hg
    · exact Or.inl (hall j hj rfl)
  · exact Or.inl (hoff j hj rfl hjx)

/-- In a diagram with a word the projected velocity vanishes nowhere: the diagram has no
cusp. -/
theorem IsMorseWord.proj_ne_zero {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) : proj j.2 ≠ 0 := by
  rcases h.ne_zero_and_alone_or_isNode hj with ⟨h0, -⟩ | ⟨g, hg⟩
  · exact fun e => h0 (congrArg Prod.snd e : (proj j.2).2 = (0 : ℝ × ℝ).2)
  · exact hg.general_position.1 j hj rfl

/-- In a diagram with a word the critical points of the height are nondegenerate. -/
theorem IsMorseWord.iteratedDeriv_two_ne_zero {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) {κ : Fin a ⊕ Fin c} {t : ℝ}
    (ht : t ∈ familyDomain (a := a) (c := c) κ) (h0 : (deriv (T.comp κ) t).2.2 = 0) :
    iteratedDeriv 2 (fun τ => (T.comp κ τ).2.2) t ≠ 0 := by
  rcases h.ne_zero_and_alone_or_isNode (T.comp_mem_jets κ ht) with ⟨h1, -⟩ | ⟨g, hg⟩
  · exact absurd h0 h1
  · exact hg.general_position.2.1 κ t ht rfl h0

/-- In a diagram with a word two different points of the tangle over one point of the plane
have transversal branches, and neither branch is horizontal. -/
theorem IsMorseWord.ne_zero_and_det2_ne_zero {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets)
    (hj' : j' ∈ T.jets) (hne : j.1 ≠ j'.1) (hp : proj j.1 = proj j'.1) :
    j.2.2.2 ≠ 0 ∧ det2 (proj j.2) (proj j'.2) ≠ 0 := by
  rcases h.ne_zero_and_alone_or_isNode hj with ⟨-, halone⟩ | ⟨g, hg⟩
  · exact absurd (halone j' hj' hp.symm).symm hne
  · exact hg.general_position.2.2.1 j hj j' hj' rfl hp.symm hne

/-- A diagram with a word is generic: it has no cusp, no tangency and no triple point. -/
theorem IsMorseWord.hasGenericProjection {T : TangleB a c} {w : List (Slab RibbonCat.sig)}
    (h : T.IsMorseWord w) : T.HasGenericProjection := by
  refine ⟨fun j hj => h.proj_ne_zero hj,
    fun j hj j' hj' hne hp => (h.ne_zero_and_det2_ne_zero hj hj' hne hp).2,
    fun p hp q hq r hr hpq hqr => ?_⟩
  rw [carrier_eq_image_jets] at hp hq hr
  obtain ⟨j, hj, rfl⟩ := hp
  obtain ⟨j', hj', rfl⟩ := hq
  obtain ⟨j'', hj'', rfl⟩ := hr
  rcases h.ne_zero_and_alone_or_isNode hj with ⟨-, halone⟩ | ⟨g, hg⟩
  · exact Or.inl (halone j' hj' hpq.symm).symm
  · exact hg.general_position.2.2.2 j hj j' hj' j'' hj'' rfl hpq.symm (hpq.trans hqr).symm

/-! ### Morse position and words -/

/-- **Morse position gives a word.** A member of a family of tangles in Morse position whose
arcs are vertical near their end points has a word: its bottom and top levels are regular, and
every level is regular or carries one node. -/
theorem IsMorseAt.exists_isMorseWord {G : ℝ → TangleB a c} {u : ℝ} (h : IsMorseAt G u)
    (hv : (G u).HasVerticalEnds) : ∃ w, (G u).IsMorseWord w := by
  have hends : ∀ i, (deriv ((G u).arc i) 0).2.2 ≠ 0 ∧ (deriv ((G u).arc i) 1).2.2 ≠ 0 := by
    intro i
    obtain ⟨ε, hε, he⟩ := hv i
    have h0 := he 0 (Or.inl ⟨le_rfl, hε.le⟩)
    have h1 := he 1 (Or.inr ⟨sub_le_self _ hε.le, le_rfl⟩)
    exact ⟨fun hz => (G u).arc_deriv_ne_zero i 0 (left_mem_Icc.2 zero_le_one)
        (Prod.ext h0.1 (Prod.ext h0.2 hz)),
      fun hz => (G u).arc_deriv_ne_zero i 1 (right_mem_Icc.2 zero_le_one)
        (Prod.ext h1.1 (Prod.ext h1.2 hz))⟩
  obtain ⟨l, hl⟩ := (G u).exists_isLevelWord_of_face hends (Or.inl rfl)
  obtain ⟨l', hl'⟩ := (G u).exists_isLevelWord_of_face hends (Or.inr rfl)
  exact exists_isWordIn (G u).height_pos.le le_rfl le_rfl hl hl'
    fun z _ => h.exists_isLevelWord_or_isLayerAt z

/-- **A word gives Morse position.** A member of a family of tangles whose diagram has a word is
in Morse position: the diagram is generic, the critical points of the height are nondegenerate,
no branch of a double point is critical, and two nodes at one height lie over the same point of
the plane, the node of their level. -/
theorem IsMorseWord.isMorseAt {G : ℝ → TangleB a c} {u : ℝ} {w : List (Slab RibbonCat.sig)}
    (h : (G u).IsMorseWord w) : IsMorseAt G u where
  generic := h.hasGenericProjection
  crit k t ht h1 := by
    rw [snd_iteratedDeriv_projCurve]
    rw [snd_deriv_projCurve] at h1
    exact h.iteratedDeriv_two_ne_zero ht h1
  crossing k₁ t₁ k₂ t₂ ht₁ ht₂ hne heq := by
    rw [snd_deriv_projCurve]
    rw [← comp_eq_familyCurve, ← comp_eq_familyCurve] at hne
    have hp : proj ((G u).comp k₁ t₁) = proj ((G u).comp k₂ t₂) := by
      rw [comp_eq_familyCurve, comp_eq_familyCurve]
      exact heq
    exact (h.ne_zero_and_det2_ne_zero ((G u).comp_mem_jets k₁ ht₁) ((G u).comp_mem_jets k₂ ht₂)
      hne hp).1
  level x y hx hy hxy := by
    obtain ⟨x₀, hoff, -⟩ := h.exists_abscissa x.2
    have key : ∀ p, IsNodeOver G u p → p.2 = x.2 → p.1 = x₀ := by
      intro p hp hpz
      obtain ⟨j₀, hj₀, hq, hn⟩ := hp.exists_mem_jets
      have hj₀x : j₀.1.1 = p.1 := (congrArg Prod.fst hq : (proj j₀.1).1 = p.1)
      have hj₀z : j₀.1.2.2 = x.2 := (congrArg Prod.snd hq : (proj j₀.1).2 = p.2).trans hpz
      by_contra hne
      obtain ⟨hreg, halone⟩ := hoff j₀ hj₀ hj₀z (by rw [hj₀x]; exact hne)
      rcases hn with h0 | ⟨j, hj, hne', hjp⟩
      · exact hreg h0
      · exact hne' (halone j hj (hjp.trans hq.symm))
    exact Prod.ext ((key x hx rfl).trans (key y hy hxy.symm).symm) hxy

end TangleB

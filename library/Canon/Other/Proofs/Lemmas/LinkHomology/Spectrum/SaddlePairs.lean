import Canon.Other.Proofs.Lemmas.LinkHomology.ReidemeisterTwo.Differential
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.KhovanovFunctorUnique

/-!
# Saddles that pair generators bijectively

If a saddle separates the circle of a point `P` from another one, the labellings of the joined
state correspond bijectively to those of the separated state with a given label at `P`. For the
label `x` of a split and the label `1` of a merge these are exactly the pairs of generators with
a nonzero coefficient.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {D : UnorientedDiagram}

/-- The labels of `coarse` are those of `fine` at all points off the circle of `P` in `fine`. -/
def IsGlued (P : MarkedPoint D) (fine coarse : KhovanovGenerator D) : Prop :=
  ∀ p, markedCircle p fine.state ≠ markedCircle P fine.state →
    coarse.label (markedCircle p coarse.state) = fine.label (markedCircle p fine.state)

/-- In `B'` the circles of `P` and `Q` in `B` are one, and nothing else changes. -/
def JoinsCircles (B B' : Finset (Fin D.numCrossings)) (P Q : MarkedPoint D) : Prop :=
  markedCircle P B ≠ markedCircle Q B ∧ ∀ p q, markedCircle p B' = markedCircle q B' ↔
    markedCircle p B = markedCircle q B ∨
      ((markedCircle p B = markedCircle P B ∨ markedCircle p B = markedCircle Q B) ∧
        (markedCircle q B = markedCircle P B ∨ markedCircle q B = markedCircle Q B))

variable {B B' : Finset (Fin D.numCrossings)} {P Q : MarkedPoint D}

theorem joinsCircles_of_isMerge {x y : Fin D.numCrossings × Fin 4}
    (h : IsMerge (D.stateSetoid B) (D.stateSetoid B') x y) :
    JoinsCircles B B' (.inl x) (.inl y) :=
  ⟨(isMerge_circleSetoid h).not_rel, fun _ _ => (isMerge_circleSetoid h).rel_iff⟩

namespace JoinsCircles

/-- The joined circles of `P` and `Q` are one. -/
theorem joined (h : JoinsCircles B B' P Q) : markedCircle P B' = markedCircle Q B' :=
  (h.2 P Q).2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)

theorem existsUnique_coarse (h : JoinsCircles B B' P Q) (g : KhovanovGenerator D)
    (hg : g.state = B) : ∃! k : KhovanovGenerator D, k.state = B' ∧ IsGlued P g k := by
  classical
  subst hg
  let move : MarkedPoint D → MarkedPoint D := fun p =>
    if markedCircle p g.state = markedCircle P g.state then Q else p
  have hmove : ∀ p, markedCircle (move p) g.state ≠ markedCircle P g.state := fun p => by
    unfold move
    split_ifs with hp
    exacts [h.1.symm, hp]
  obtain ⟨k, hk, hkl⟩ := exists_generator B' (fun p => g.label (markedCircle (move p) g.state))
    fun p q hpq => by
      refine congrArg g.label ?_
      rcases (h.2 p q).1 hpq with e | ⟨hp, hq⟩
      · unfold move
        rw [e]
        split_ifs with hq
        · rfl
        · exact e
      · have key : ∀ r, markedCircle r g.state = markedCircle P g.state ∨
            markedCircle r g.state = markedCircle Q g.state →
            markedCircle (move r) g.state = markedCircle Q g.state := fun r hr => by
          unfold move
          split_ifs with h'
          exacts [rfl, hr.resolve_left h']
        rw [key p hp, key q hq]
  refine ⟨k, ⟨hk, fun p hp => ?_⟩, fun k' ⟨hk', hk'l⟩ =>
    generator_ext (hk'.trans hk.symm) fun p => ?_⟩
  · rw [hkl]
    exact congrArg (fun z => g.label (markedCircle z g.state)) (if_neg hp)
  · have hsame : markedCircle p k'.state = markedCircle (move p) k'.state := by
      rw [hk']
      unfold move
      split_ifs with hp
      · exact (h.2 p Q).2 (Or.inr ⟨Or.inl hp, Or.inr rfl⟩)
      · rfl
    rw [hkl, hsame, hk'l _ (hmove p)]

theorem existsUnique_fine (h : JoinsCircles B B' P Q) (k : KhovanovGenerator D)
    (hk : k.state = B') (c : KhovanovLabel) :
    ∃! g : KhovanovGenerator D,
      g.state = B ∧ g.label (markedCircle P g.state) = c ∧ IsGlued P g k := by
  classical
  subst hk
  obtain ⟨g, hg, hgl⟩ := exists_generator B
    (fun p => if markedCircle p B = markedCircle P B then c else k.label (markedCircle p k.state))
    fun p q hpq => by
      by_cases hp : markedCircle p B = markedCircle P B
      · rw [if_pos hp, if_pos (hpq ▸ hp)]
      · rw [if_neg hp, if_neg (hpq ▸ hp)]
        exact congrArg k.label ((h.2 p q).2 (Or.inl hpq))
  refine ⟨g, ⟨hg, by rw [hgl, if_pos rfl], fun p hp => ?_⟩, fun g' ⟨hg', hc, hg'l⟩ =>
    generator_ext (hg'.trans hg.symm) fun p => ?_⟩
  · rw [hg] at hp
    rw [hgl, if_neg hp]
  · rw [hgl]
    by_cases hp : markedCircle p B = markedCircle P B
    · rw [if_pos hp, ← hc]
      refine congrArg g'.label ?_
      rw [hg']
      exact hp
    · rw [if_neg hp, hg'l p (by rw [hg']; exact hp)]

variable {a : Fin D.numCrossings} {u : Fin 4} {g k : KhovanovGenerator D}

/-- Where the edge at `a` splits and the new circle at the slot `u` has the label `x`, the
coefficient is nonzero exactly for glued labellings. -/
theorem edgeCoeff_split_ne_zero_iff
    (h : JoinsCircles k.state g.state (.inl (a, u)) (.inl (a, u + 2))) (hu : u = 0 ∨ u = 2)
    (hx : k.label (D.circleThrough k.state (a, u)) = .x) :
    edgeCoeff (0 : ℤ) 0 a g k ≠ 0 ↔ IsGlued (.inl (a, u)) k g := by
  rw [ReidemeisterTwoData.edgeCoeff_of_split (by rcases hu with rfl | rfl <;> rfl)
    h.joined h.1 hx, ne_eq, ite_eq_right_iff]
  have hpair : ∀ p, markedCircle p g.state = markedCircle (.inl (a, 0)) g.state ∨
      markedCircle p g.state = markedCircle (.inl (a, 2)) g.state →
      markedCircle p g.state = markedCircle (.inl (a, u)) g.state := fun p hp => by
    rcases hu with rfl | rfl <;> rcases hp with hp | hp <;>
      first
        | exact hp
        | exact hp.trans h.joined.symm
  constructor
  · intro hne p hp
    obtain ⟨hag, hval⟩ := (Classical.not_imp.1 hne).1
    by_cases hg : markedCircle p g.state = markedCircle (.inl (a, u)) g.state
    · rcases ((h.2 p (.inl (a, u))).1 hg) with e | ⟨hpq, -⟩
      · exact absurd e hp
      · rw [hpq.resolve_left hp, hg.trans h.joined]
        exact hval.symm
    · exact (agreeAwayFrom_iff a g k).1 hag p (fun e => hg (hpair p (Or.inl e)))
        fun e => hg (hpair p (Or.inr e))
  · intro hgl
    refine Classical.not_imp.2 ⟨⟨(agreeAwayFrom_iff a g k).2 fun p h₀ h₂ => hgl p fun e => ?_,
      (hgl (.inl (a, u + 2)) h.1.symm).symm⟩, one_ne_zero⟩
    have he := (h.2 p (.inl (a, u))).2 (Or.inl e)
    rcases hu with rfl | rfl
    exacts [h₀ he, h₂ he]

/-- Where the edge at `a` merges a circle at the slot `u` labelled `1`, the coefficient is nonzero
exactly for glued labellings. -/
theorem edgeCoeff_merge_ne_zero_iff
    (h : JoinsCircles k.state g.state (.inl (a, u)) (.inl (a, u + 2))) (hu : u = 0 ∨ u = 2)
    (hone : k.label (D.circleThrough k.state (a, u)) = .one) :
    edgeCoeff (0 : ℤ) 0 a k g ≠ 0 ↔ IsGlued (.inl (a, u)) k g := by
  rw [ReidemeisterTwoData.edgeCoeff_of_merge (by rcases hu with rfl | rfl <;> rfl)
    h.1 h.joined hone, ne_eq, ite_eq_right_iff]
  have hends : ∀ p, markedCircle p k.state = markedCircle (.inl (a, 0)) k.state ∨
      markedCircle p k.state = markedCircle (.inl (a, 2)) k.state →
      markedCircle p k.state = markedCircle (.inl (a, u)) k.state ∨
        markedCircle p k.state = markedCircle (.inl (a, u + 2)) k.state := fun p hp => by
    rcases hu with rfl | rfl
    exacts [hp, hp.symm]
  constructor
  · intro hne p hp
    obtain ⟨hag, hval⟩ := (Classical.not_imp.1 hne).1
    by_cases hq : markedCircle p k.state = markedCircle (.inl (a, u + 2)) k.state
    · rw [hq, (h.2 p (.inl (a, u + 2))).2 (Or.inl hq)]
      exact hval
    · exact ((agreeAwayFrom_iff a k g).1 hag p (fun e => (hends p (Or.inl e)).elim hp hq)
        fun e => (hends p (Or.inr e)).elim hp hq).symm
  · intro hgl
    refine Classical.not_imp.2 ⟨⟨(agreeAwayFrom_iff a k g).2
      fun p h₀ h₂ => (hgl p fun e => ?_).symm,
      hgl (.inl (a, u + 2)) h.1.symm⟩, one_ne_zero⟩
    rcases hu with rfl | rfl
    exacts [h₀ e, h₂ e]

end JoinsCircles

/-- In a planar diagram an edge whose circle at `u` in the upper state avoids `u + 2` splits. -/
theorem joinsCircles_insert (hD : D.IsPlanar) {a : Fin D.numCrossings}
    (ha : a ∉ B) {u : Fin 4} (hu : u = 0 ∨ u = 2)
    (hne : ¬ D.stateSetoid (insert a B) (a, u) (a, u + 2)) :
    JoinsCircles (insert a B) B (.inl (a, u)) (.inl (a, u + 2)) := by
  rcases hD.isMerge_or_isMerge ha with ⟨-, hm⟩ | ⟨-, hm⟩
  · rcases hu with rfl | rfl
    exacts [absurd hm.rel hne, absurd (Setoid.symm' _ hm.rel) hne]
  · rcases hu with rfl | rfl
    exacts [joinsCircles_of_isMerge hm, joinsCircles_of_isMerge hm.symm]

/-- In a planar diagram an edge whose circle at `u` in the lower state avoids `u + 2` merges. -/
theorem joinsCircles_self (hD : D.IsPlanar) {a : Fin D.numCrossings}
    (ha : a ∉ B) {u : Fin 4} (hu : u = 0 ∨ u = 2) (hne : ¬ D.stateSetoid B (a, u) (a, u + 2)) :
    JoinsCircles B (insert a B) (.inl (a, u)) (.inl (a, u + 2)) := by
  rcases hD.isMerge_or_isMerge ha with ⟨-, hm⟩ | ⟨hrel, -⟩
  · rcases hu with rfl | rfl
    exacts [joinsCircles_of_isMerge hm, joinsCircles_of_isMerge hm.symm]
  · rcases hu with rfl | rfl
    exacts [absurd hrel hne, absurd (Setoid.symm' _ hrel) hne]

section Spans

open ColouredSteps

variable {D : LinkDiagram} {J : Set ℤ} {F : BurnsideCubeFunctor D.numCrossings}
  {gen : ∀ v, F.obj v ≃ {g : KhovanovGenerator D.toUnorientedDiagram //
    g.state = vertexState v ∧ g.quantumDegree ∈ J}}
  {u w : CubeVertex D.numCrossings} {i : Fin D.numCrossings}
  {Pr : KhovanovGenerator D.toUnorientedDiagram → Prop}

/-- An element of an edge is determined by the generator at its target and the one at its source:
so a unique next step out of the target gives a unique element. -/
theorem existsUnique_hom_of_tgt (hD : D.IsPlanar) (hedge : EdgeCondition gen) (h : w < u)
    (hu : vertexState u = insert i (vertexState w)) (y : F.obj w)
    (hex : ∃! x, (khovanovSteps D.toUnorientedDiagram).Step i (gen w y).1 x ∧ Pr x) :
    ∃! a : F.hom u w h, F.tgt a = y ∧ Pr (gen u (F.src a)).1 := by
  obtain ⟨x, ⟨hs, hPr⟩, huniq⟩ := hex
  obtain ⟨a, -, hya, hxa⟩ :=
    exists_spells_edge hD hedge h hs (gen w y).2.1 (gen w y).2.2 hu
  have hya' : F.tgt a = y := (gen w).injective (Subtype.ext hya)
  refine ⟨a, ⟨hya', hxa ▸ hPr⟩, fun b ⟨hyb, hb⟩ => ?_⟩
  refine edge_unique hedge h hu ((gen u).injective (Subtype.ext ?_)) (hyb.trans hya'.symm)
  rw [hxa]
  exact huniq _ ⟨hyb ▸ edge_step hedge h hu b, hb⟩

/-- A unique step into the source gives a unique element. -/
theorem existsUnique_hom_of_src (hD : D.IsPlanar) (hedge : EdgeCondition gen) (h : w < u)
    (hu : vertexState u = insert i (vertexState w)) (x : F.obj u)
    (hex : ∃! g, g.state = vertexState w ∧
      (khovanovSteps D.toUnorientedDiagram).Step i g (gen u x).1 ∧ Pr g) :
    ∃! a : F.hom u w h, F.src a = x ∧ Pr (gen w (F.tgt a)).1 := by
  obtain ⟨g, ⟨hg, hs, hPr⟩, huniq⟩ := hex
  have hq : g.quantumDegree ∈ J := (quantumDegree_endPoint hD (l := [(i, (gen u x).1)])
    ⟨hs, trivial⟩) ▸ (gen u x).2.2
  obtain ⟨a, -, hya, hxa⟩ := exists_spells_edge hD hedge h hs hg hq hu
  have hxa' : F.src a = x := (gen u).injective (Subtype.ext hxa)
  refine ⟨a, ⟨hxa', hya ▸ hPr⟩, fun b ⟨hxb, hb⟩ => ?_⟩
  refine edge_unique hedge h hu (hxb.trans hxa'.symm) ((gen w).injective (Subtype.ext ?_))
  rw [hya]
  exact huniq _ ⟨(gen w (F.tgt b)).2.1, hxb ▸ edge_step hedge h hu b, hb⟩

end Spans

end Canon.LinkHomology

end

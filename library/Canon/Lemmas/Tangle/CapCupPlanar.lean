import Canon.Lemmas.Tangle.CapCupCircle
import Canon.Tangle.FramedCategory

/-!
# The framed circle of a cap on top of a cup

A cap and a cup, both with the blackboard framing, compose to one closed component in the plane
of the picture, with the blackboard framing.

* `FramedTangleB.exists_isProduct_cap_cup_planar`: the product and its properties.
* `TangleB.FT.isClassOf_comp_of_isProduct`: a product of members of two morphisms of framed
  tangles is a member of their composite.
-/

open Set

namespace FramedTangleB

/-- A cap on top of a cup, both with the blackboard framing, is a circle with the blackboard
framing in the plane of the picture. -/
theorem exists_isProduct_cap_cup_planar :
    ∃ U : FramedTangleB 0 1, (FramedTangleB.cap true).IsProduct (FramedTangleB.cup false) U ∧
      ∀ t, (U.circle 0 t).2.1 = 0 ∧ U.circleFrame 0 t = (0, -1, 0) := by
  obtain ⟨U, hU⟩ := TangleB.exists_circle_isProduct_cap_cup_true
  have h0 : ∀ j t, (U.circle j t).2.1 = 0 := fun j t => by
    have hm : (U.circle j t, (1 : ℝ) • deriv (U.circle j) t) ∈ U.orientedCarrier :=
      Or.inr ⟨j, t, 1, one_pos, rfl⟩
    rw [hU.2.2.2.2] at hm
    rcases hm with hm | ⟨q, hq, he⟩
    · rcases hm with ⟨i, s, -, k, -, e⟩ | ⟨i, -⟩
      · rw [(Prod.mk.inj e).1]
        rfl
      · exact i.elim0
    · rcases hq with ⟨i, s, -, k, -, e⟩ | ⟨i, -⟩
      · rw [← (Prod.mk.inj he).1, e]
        show (0 : ℝ) + 0 = 0
        simp
      · exact i.elim0
  have hd : ∀ j t, (deriv (U.circle j) t).2.1 = 0 := fun j t => by
    have h := ((U.circle_contDiff j).differentiable (by simp) t).hasDerivAt
    have h' : HasDerivAt (fun s => (U.circle j s).2.1) (deriv (U.circle j) t).2.1 t :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t h :)
    simp only [h0] at h'
    exact h'.unique (hasDerivAt_const t (0 : ℝ))
  refine ⟨{ toTangleB := U
            arcFrame := fun i => i.elim0
            circleFrame := fun _ _ => (0, -1, 0)
            arcFrame_not_tangent := fun i => i.elim0
            arcFrame_zero := fun i => i.elim0
            arcFrame_one := fun i => i.elim0
            arcFrame_contDiff := fun i => i.elim0
            circleFrame_not_tangent := fun j t c e => by
              have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
              simp [hd] at this
            circleFrame_periodic := fun _ _ => rfl
            circleFrame_contDiff := fun _ => contDiff_const }, ⟨hU, ?_⟩,
    fun t => ⟨h0 0 t, rfl⟩⟩
  have hmap : ∀ p : ℝ × ℝ × ℝ, (∃ t, U.circle 0 t = p) ↔
      (∃ s ∈ Icc (0 : ℝ) 1, (TangleB.cup false).arc 0 s = p) ∨
        ∃ s ∈ Icc (0 : ℝ) 1,
          (TangleB.cap true).arc 0 s + (0, 0, (TangleB.cup false).height) = p := by
    intro p
    have h : ∀ {a c : ℕ} (T : TangleB a c), (∃ v, (p, v) ∈ T.orientedCarrier) ↔
        (∃ i, ∃ s ∈ Icc (0 : ℝ) 1, T.arc i s = p) ∨ ∃ j s, T.circle j s = p := by
      intro a c T
      constructor
      · rintro ⟨v, ⟨i, s, hs, k, -, e⟩ | ⟨j, s, k, -, e⟩⟩
        · exact Or.inl ⟨i, s, hs, (Prod.mk.inj e).1.symm⟩
        · exact Or.inr ⟨j, s, (Prod.mk.inj e).1.symm⟩
      · rintro (⟨i, s, hs, rfl⟩ | ⟨j, s, rfl⟩)
        · exact ⟨_, Or.inl ⟨i, s, hs, 1, one_pos, rfl⟩⟩
        · exact ⟨_, Or.inr ⟨j, s, 1, one_pos, rfl⟩⟩
    constructor
    · rintro ⟨t, rfl⟩
      have hm : (U.circle 0 t, (1 : ℝ) • deriv (U.circle 0) t) ∈ U.orientedCarrier :=
        Or.inr ⟨0, t, 1, one_pos, rfl⟩
      rw [hU.2.2.2.2] at hm
      rcases hm with hm | ⟨⟨q, v⟩, hq, he⟩
      · rcases hm with ⟨i, s, hs, k, -, e⟩ | ⟨i, -⟩
        · exact Or.inl ⟨s, hs, (Prod.mk.inj e).1.symm⟩
        · exact i.elim0
      · rcases hq with ⟨i, s, hs, k, -, e⟩ | ⟨i, -⟩
        · refine Or.inr ⟨s, hs, ?_⟩
          rw [← (Prod.mk.inj he).1, (Prod.mk.inj e).1]
          rfl
        · exact i.elim0
    · intro hp
      have hm : ∃ v, (p, v) ∈ U.orientedCarrier := by
        rw [hU.2.2.2.2]
        rcases hp with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
        · exact ⟨_, Or.inl (Or.inl ⟨0, s, hs, 1, one_pos, rfl⟩)⟩
        · exact ⟨_, Or.inr ⟨(_, _), Or.inl ⟨0, s, hs, 1, one_pos, rfl⟩, rfl⟩⟩
      rcases (h U).1 hm with ⟨i, -⟩ | ⟨j, t, e⟩
      · exact i.elim0
      · exact ⟨t, by rw [← e, Subsingleton.elim j 0]⟩
  ext ⟨p, ν⟩
  constructor
  · rintro (⟨i, -⟩ | ⟨j, t, e⟩)
    · exact i.elim0
    obtain ⟨hp, rfl⟩ := Prod.mk.inj e
    rcases (hmap p).1 ⟨t, by rw [hp, Subsingleton.elim j 0]⟩ with ⟨s, hs, e'⟩ | ⟨s, hs, e'⟩
    · exact Or.inl (Or.inl ⟨0, s, hs, by rw [← e']; rfl⟩)
    · exact Or.inr ⟨((TangleB.cap true).arc 0 s, (0, -1, 0)), Or.inl ⟨0, s, hs, rfl⟩,
        by rw [← e']; rfl⟩
  · rintro (h | ⟨⟨q, μ⟩, h, he⟩)
    · rcases h with ⟨i, s, hs, e⟩ | ⟨i, -⟩
      · obtain ⟨hp, rfl⟩ := Prod.mk.inj e
        obtain ⟨t, ht⟩ := (hmap p).2 (Or.inl ⟨s, hs, hp.symm⟩)
        exact Or.inr ⟨0, t, Prod.ext ht.symm rfl⟩
      · exact i.elim0
    · rcases h with ⟨i, s, hs, e⟩ | ⟨i, -⟩
      · obtain ⟨hq, rfl⟩ := Prod.mk.inj e
        obtain ⟨hp, rfl⟩ := Prod.mk.inj he
        obtain ⟨t, ht⟩ := (hmap p).2 (Or.inr ⟨s, hs, by rw [← hp, hq]; rfl⟩)
        exact Or.inr ⟨0, t, Prod.ext ht.symm rfl⟩
      · exact i.elim0

end FramedTangleB

namespace TangleB.FT

open CategoryTheory

/-- A product of members of two morphisms of framed tangles is a member of their composite. -/
theorem isClassOf_comp_of_isProduct {u v w : FT} {f : u ⟶ v} {g : v ⟶ w} {a₁ c₁ a₂ c₂ a c : ℕ}
    {S : FramedTangleB a₁ c₁} {T : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (hS : FramedHom.IsClassOf f S) (hT : FramedHom.IsClassOf g T) (hU : T.IsProduct S U) :
    FramedHom.IsClassOf (f ≫ g) U := by
  have hU' : U.HasEnds u w := ⟨hU.1.botWord_eq.trans hS.1.1, hU.1.topWord_eq.trans hT.1.2⟩
  exact ⟨hU', ((FramedHom.isComp_iff f g (FramedHom.mk U hU')).1
    ⟨_, _, _, _, _, _, S, T, U, hS, hT, FramedHom.isClassOf_mk U hU', hU⟩).symm⟩

end TangleB.FT

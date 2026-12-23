import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.IsNormalCell
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PlanarTurn
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TimePullback

/-!
# Normal cells turned into the plane of two times

A normal cell is pulled back along the change of times of a turn. The tangent spaces of the
pullback are those of the cell turned backwards, so the turn also carries the framing.

## Main definitions

* `Canon.Bordism.IsNormalCell.turned`: a normal cell turned, with its framing.

## Main results

* `Canon.Bordism.IsNormalCell.turned_congr`, `turned_reindex`, `turned_eq_self`.
-/

open CategoryTheory Set Real

noncomputable section

namespace Canon.Bordism

variable {j r : ℕ} {a b : SimplexCategory} {k₀ k k' : Fin (r + 2 + j) → ℕ}
  {σ : StructuredFamily (framingStructure (r + 2 + j)) 1 k₀ a}
  {T : PlanarTurn j r a.len} {J : IntervalGrid k a.len}

namespace IsNormalCell

/-- The turn of a vector differs from the derivative of the change of times by a tangent vector of
the cell. -/
theorem turn_sub_mem (hσ : IsNormalCell (j + 1) σ) (hT : T.IsTurnOn J)
    {p : Point (r + 2 + j) a.len} (hp : p ∈ timePullback T.timeMap J σ.family.total)
    (v : Ambient (r + 2 + j)) :
    T.turnEquiv (timeParam p) (hT.det_pos _ hp.1).ne' v -
        (v.1, fibreDeriv T.timeMap (timeParam p) v.2) ∈
      verticalTangent σ.family.total (timePoint T.timeMap p) := by
  set x := timeParam p
  have e : T.turnEquiv x (hT.det_pos _ hp.1).ne' v - (v.1, fibreDeriv T.timeMap x v.2) =
      (0, (T.turnEquiv x (hT.det_pos _ hp.1).ne' v).2 - fibreDeriv T.timeMap x v.2) :=
    Prod.ext (sub_self _) rfl
  rw [e]
  refine hσ.time_mem_verticalTangent hp.2 fun m ↦ ?_
  rcases lt_trichotomy (m : ℕ) j with h | h | h
  · by_cases hm : x.1 m ∈ Ioo (1 / 3 : ℝ) (2 / 3)
    · left
      have h₁ : m ≠ planarFst j r := fun e ↦ by simp [e, planarFst] at h
      have h₂ : m ≠ planarSnd j r := fun e ↦ by simp [e, planarSnd] at h
      rw [Pi.sub_apply, PlanarTurn.fibreDeriv_timeMap_apply, if_pos h,
        deriv_bandClamp_of_mem (by linarith [hm.1]) (by linarith [hm.2]), one_mul]
      simp [PlanarTurn.turnEquiv, h₁, h₂]
    · refine Or.inr (Or.inr ⟨m, le_rfl, by omega, ?_⟩)
      show T.timeMap x m ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x m
      rw [PlanarTurn.timeMap_of_lt h]
      rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hm
      exact hm.imp bandClamp_le le_bandClamp
  · obtain rfl : m = planarFst j r := Fin.ext h
    by_cases hM : T.IsMiddle x
    · left
      rw [Pi.sub_apply, PlanarTurn.fibreDeriv_timeMap_apply, if_neg (by simp [planarFst]),
        if_pos h]
      simp [PlanarTurn.turnEquiv, PlanarTurn.entryFst, PlanarTurn.entrySnd,
        show T.weight x = 1 from hT.weight_eq_one x hp.1 hM]
    · refine Or.inr (Or.inr ?_)
      rw [PlanarTurn.IsMiddle, not_and_or] at hM
      rcases hM with hM | hM
      · push Not at hM
        obtain ⟨i, hi, hi'⟩ := hM
        refine ⟨i, Fin.le_def.2 hi.le, by omega, ?_⟩
        show T.timeMap x i ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x i
        rw [PlanarTurn.timeMap_of_lt hi]
        rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hi'
        exact hi'.imp bandClamp_le le_bandClamp
      · refine ⟨planarFst j r, le_rfl, by simp [planarFst], ?_⟩
        show T.timeMap x (planarFst j r) ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap x (planarFst j r)
        rw [PlanarTurn.timeMap_planarFst]
        rwa [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hM
  · exact Or.inr (Or.inl h)

/-- The tangent spaces of the pullback are those of the cell, turned backwards. -/
theorem mem_pullTangent_iff (hσ : IsNormalCell (j + 1) σ) (hT : T.IsTurnOn J)
    {p : Point (r + 2 + j) a.len} (hp : p ∈ timePullback T.timeMap J σ.family.total)
    (v : Ambient (r + 2 + j)) :
    v ∈ pullTangent T.timeMap σ.family.total p ↔
      T.turnEquiv (timeParam p) (hT.det_pos _ hp.1).ne' v ∈
        verticalTangent σ.family.total (timePoint T.timeMap p) := by
  have h := hσ.turn_sub_mem hT hp v
  exact ⟨fun h' ↦ by simpa using Submodule.add_mem _ h h',
    fun h' ↦ by simpa [pullTangent] using Submodule.sub_mem _ h' h⟩

/-- A turn is a change of time for a normal cell. -/
theorem isTimeChange (hσ : IsNormalCell (j + 1) σ) (hT : T.IsTurnOn J) :
    IsTimeChange T.timeMap σ.family.intervals J σ.family.total where
  smooth := T.isSmoothAlongFibres_timeMap
  mapsTo x _ := by
    rw [hσ.intervals_eq, mem_box_bandGrid_iff]
    exact fun i ↦ PlanarTurn.timeMap_mem_Ioo i
  transverse p hp w := by
    set e := T.turnEquiv (timeParam p) (hT.det_pos _ hp.1).ne'
    refine ⟨(0, w - fibreDeriv T.timeMap (timeParam p) (e.symm (0, w)).2), ?_, (e.symm (0, w)).2,
      sub_add_cancel _ _⟩
    have := hσ.turn_sub_mem hT hp (e.symm (0, w))
    rw [e.apply_symm_apply] at this
    have h₁ : (e.symm ((0, w) : Ambient (r + 2 + j))).1 = 0 := rfl
    rw [h₁] at this
    simpa using this
  submersive p hp i β hi := by
    intro w
    have hlow : ∀ (u : Fin (r + 2 + j) → ℝ) (m : Fin (r + 2 + j)), (m : ℕ) < j → u m = 0 →
        fibreDeriv T.timeMap (timeParam p) u m = 0 := fun u m hm hu ↦ by
      rw [PlanarTurn.fibreDeriv_timeMap_apply, if_pos hm, hu, mul_zero]
    have hhigh : ∀ (u : Fin (r + 2 + j) → ℝ) (m : Fin (r + 2 + j)), j < (m : ℕ) →
        fibreDeriv T.timeMap (timeParam p) u m = 0 := fun u m hm ↦ by
      rw [PlanarTurn.fibreDeriv_timeMap_apply, if_neg hm.not_gt, if_neg hm.ne']
    suffices ∃ u : Fin (r + 2 + j) → ℝ, (∀ m, i ≤ m → u m = w m) ∧
        ∀ m, fibreDeriv T.timeMap (timeParam p) u m = 0 ∨ j + 1 ≤ (m : ℕ) ∨
          ∃ i' ≤ m, (i' : ℕ) < j + 1 ∧
            (T.timeMap (timeParam p) i' ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap (timeParam p) i') by
      obtain ⟨u, hu, hD⟩ := this
      exact ⟨(0, u), show ((0, fibreDeriv T.timeMap (timeParam p) u) : Ambient (r + 2 + j)) ∈ _
        from hσ.time_mem_verticalTangent hp.2 hD, hu⟩
    rcases lt_trichotomy (i : ℕ) (j + 1) with h | h | h
    · obtain ⟨m₀, hm₀, hm₀'⟩ : ∃ m₀ ≤ i,
          T.timeMap (timeParam p) m₀ ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap (timeParam p) m₀ := by
        have hout : ∀ m : Fin (r + 2 + j), (m : ℕ) < j →
            (p.1.2 m ≤ 1 / 3 ∨ 2 / 3 ≤ p.1.2 m) →
            T.timeMap (timeParam p) m ≤ 1 / 3 ∨ 2 / 3 ≤ T.timeMap (timeParam p) m :=
          fun m hm h' ↦ by
          rw [PlanarTurn.timeMap_of_lt hm]
          exact h'.imp bandClamp_le le_bandClamp
        rcases (Nat.lt_succ_iff.1 h).lt_or_eq with h' | h'
        · obtain ⟨m, hm, hm'⟩ := hT.lower _ hp.1 i h' β hi
          exact ⟨m, hm, hout m (lt_of_le_of_lt (Fin.le_def.1 hm) h') hm'⟩
        · obtain rfl : i = planarFst j r := Fin.ext h'
          have hM := hT.fst _ hp.1 β hi
          rw [PlanarTurn.IsMiddle, not_and_or] at hM
          rcases hM with hM | hM
          · push Not at hM
            obtain ⟨m, hm, hm'⟩ := hM
            rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hm'
            exact ⟨m, Fin.le_def.2 (show (m : ℕ) ≤ j from hm.le), hout m hm hm'⟩
          · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hM
            exact ⟨planarFst j r, le_rfl, by rwa [PlanarTurn.timeMap_planarFst]⟩
      refine ⟨fun m ↦ if i ≤ m then w m else 0, fun m hm ↦ if_pos hm, fun m ↦ ?_⟩
      by_cases hm : i ≤ m
      · exact Or.inr (Or.inr ⟨m₀, hm₀.trans hm,
          lt_of_le_of_lt (Fin.le_def.1 hm₀) h, hm₀'⟩)
      · exact Or.inl (hlow _ m (by
          have := mt Fin.le_def.2 hm
          omega) (if_neg hm))
    · obtain rfl : i = planarSnd j r := Fin.ext h
      by_cases hM : T.IsMiddle (timeParam p)
      · have hne := hT.snd _ hp.1 β hi hM
        refine ⟨fun m ↦ if planarSnd j r ≤ m then w m else if m = planarFst j r then
          -(T.slopeSnd (timeParam p) * w (planarSnd j r)) / T.slopeFst (timeParam p) else 0,
          fun m hm ↦ if_pos hm, fun m ↦ Or.inl ?_⟩
        rcases lt_trichotomy (m : ℕ) j with hm | hm | hm
        · refine hlow _ m hm ((if_neg fun h' ↦ ?_).trans (if_neg fun h' ↦ ?_))
          · have : j + 1 ≤ (m : ℕ) := Fin.le_def.1 h'
            omega
          · simp [h', planarFst] at hm
        · obtain rfl : m = planarFst j r := Fin.ext hm
          rw [PlanarTurn.fibreDeriv_timeMap_apply, if_neg (by simp [planarFst]), if_pos hm,
            if_neg (fun h' ↦ Nat.not_succ_le_self j (Fin.le_def.1 h')), if_pos rfl, if_pos le_rfl]
          field_simp
          ring
        · exact hhigh _ m hm
      · rw [PlanarTurn.IsMiddle, not_and_or] at hM
        refine ⟨fun m ↦ if planarSnd j r ≤ m then w m else 0, fun m hm ↦ if_pos hm, fun m ↦ ?_⟩
        rcases lt_trichotomy (m : ℕ) j with hm | hm | hm
        · exact Or.inl (hlow _ m hm (if_neg fun h' ↦ by
            have : j + 1 ≤ (m : ℕ) := Fin.le_def.1 h'
            omega))
        · refine Or.inr (Or.inr ?_)
          rcases hM with hM | hM
          · push Not at hM
            obtain ⟨i', hi', hi''⟩ := hM
            rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hi''
            refine ⟨i', Fin.le_def.2 (by omega), by omega, ?_⟩
            rw [PlanarTurn.timeMap_of_lt hi']
            exact hi''.imp bandClamp_le le_bandClamp
          · obtain rfl : m = planarFst j r := Fin.ext hm
            rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hM
            exact ⟨planarFst j r, le_rfl, by simp [planarFst],
              by rwa [PlanarTurn.timeMap_planarFst]⟩
        · exact Or.inl (hhigh _ m hm)
    · refine ⟨fun m ↦ if i ≤ m then w m else 0, fun m hm ↦ if_pos hm, fun m ↦ Or.inl ?_⟩
      rcases lt_trichotomy (m : ℕ) j with hm | hm | hm
      · exact hlow _ m hm (if_neg fun h' ↦ by
          have := Fin.le_def.1 h'
          omega)
      · obtain rfl : m = planarFst j r := Fin.ext hm
        rw [PlanarTurn.fibreDeriv_timeMap_apply, if_neg (by simp [planarFst]), if_pos hm,
          if_neg (fun h' ↦ by have : (i : ℕ) ≤ j := Fin.le_def.1 h'; omega),
          if_neg (fun h' ↦ by have : (i : ℕ) ≤ j + 1 := Fin.le_def.1 h'; omega)]
        simp
      · exact hhigh _ m hm

/-- The point of a normal cell over a point of its pullback. -/
theorem timePoint_mem (hσ : IsNormalCell (j + 1) σ) (hT : T.IsTurnOn J)
    {p : Point (r + 2 + j) a.len}
    (hp : p ∈ (σ.family.timePullback T.timeMap J (hσ.isTimeChange hT)).total) :
    timePoint T.timeMap p ∈ σ.family.total :=
  ((σ.family.total_timePullback (hσ.isTimeChange hT)).le hp).2

theorem continuous_turnedVec (hσ : IsNormalCell (j + 1) σ) (hT : T.IsTurnOn J) :
    Continuous fun (p : (σ.family.timePullback T.timeMap J (hσ.isTimeChange hT)).total)
      (i : Fin (r + 2 + j)) ↦ T.unturn (timeParam p.1)
        ((σ.str : Framing _).vec ⟨timePoint T.timeMap p.1, hσ.timePoint_mem hT p.2⟩ i) := by
  set σ' := σ.family.timePullback T.timeMap J (hσ.isTimeChange hT)
  have hx : Continuous fun p : σ'.total ↦ timeParam p.1 :=
    continuous_timeParam.comp continuous_subtype_val
  have hne : ∀ p : σ'.total, T.det (timeParam p.1) ≠ 0 := fun p ↦
    (hT.det_pos _ ((σ.family.total_timePullback (hσ.isTimeChange hT)).le p.2).1).ne'
  refine continuous_pi fun i ↦ ?_
  have hv : Continuous fun p : σ'.total ↦
      (σ.str : Framing _).vec ⟨timePoint T.timeMap p.1, hσ.timePoint_mem hT p.2⟩ i :=
    (continuous_apply i).comp ((σ.str : Framing _).continuous_vec.comp
      (((continuous_timePoint T.isSmoothAlongFibres_timeMap).comp
        continuous_subtype_val).subtype_mk _))
  have hv₂ : ∀ m, Continuous fun p : σ'.total ↦
      ((σ.str : Framing _).vec ⟨timePoint T.timeMap p.1, hσ.timePoint_mem hT p.2⟩ i).2 m :=
    fun m ↦ (continuous_apply m).comp hv.snd
  refine hv.fst.prodMk (continuous_pi fun m ↦ ?_)
  show Continuous fun p : σ'.total ↦ ite _ _ _
  split_ifs
  · exact ((((Real.continuous_cos.comp T.continuous_angle).comp hx).mul (hv₂ _)).sub
      ((T.continuous_entrySnd.comp hx).mul (hv₂ _))).div (T.continuous_det.comp hx) hne
  · exact ((((Real.continuous_sin.comp T.continuous_angle).comp hx).mul (hv₂ _)).add
      ((T.continuous_entryFst.comp hx).mul (hv₂ _))).div (T.continuous_det.comp hx) hne
  · exact hv₂ m

/-- A normal cell turned, with its framing turned. -/
def turned (hσ : IsNormalCell (j + 1) σ) (T : PlanarTurn j r a.len) (J : IntervalGrid k a.len)
    (hT : T.IsTurnOn J) : StructuredFamily (framingStructure (r + 2 + j)) 1 k a :=
  ⟨σ.family.timePullback T.timeMap J (hσ.isTimeChange hT),
    ({ vec := fun p i ↦ T.unturn (timeParam p.1)
         ((σ.str : Framing _).vec ⟨timePoint T.timeMap p.1, hσ.timePoint_mem hT p.2⟩ i)
       continuous_vec := hσ.continuous_turnedVec hT
       linearIndependent := fun p ↦ by
         have hx := (σ.family.total_timePullback (hσ.isTimeChange hT)).le p.2
         exact ((σ.str : Framing _).linearIndependent _).map'
           (T.turnEquiv (timeParam p.1) (hT.det_pos _ hx.1).ne').symm.toLinearMap
           (LinearEquiv.ker _)
       span_eq := fun p ↦ by
         have hp := (σ.family.total_timePullback (hσ.isTimeChange hT)).le p.2
         obtain ⟨p, hp'⟩ := p
         refine Eq.trans ?_ ((congrArg (verticalTangent · p)
           (σ.family.total_timePullback (hσ.isTimeChange hT))).trans
           (σ.family.isBordismFamily_total.verticalTangent_timePullback
             (hσ.isTimeChange hT) hp)).symm
         set e := T.turnEquiv (timeParam p) (hT.det_pos _ hp.1).ne'
         have hr : (range fun i ↦ T.unturn (timeParam p)
             ((σ.str : Framing _).vec ⟨timePoint T.timeMap p, hσ.timePoint_mem hT hp'⟩ i)) =
             e.symm '' range ((σ.str : Framing _).vec
               ⟨timePoint T.timeMap p, hσ.timePoint_mem hT hp'⟩) := by
           rw [← range_comp]
           rfl
         rw [hr, ← LinearEquiv.coe_toLinearMap, Submodule.span_image,
           (σ.str : Framing _).span_eq]
         ext v
         rw [hσ.mem_pullTangent_iff hT hp, Submodule.mem_map_equiv, e.symm_symm] } :
      Framing (σ.family.timePullback T.timeMap J (hσ.isTimeChange hT)).total)⟩

theorem vec_turned (hσ : IsNormalCell (j + 1) σ) (hT : T.IsTurnOn J)
    (p : (hσ.turned T J hT).family.total) (i : Fin (r + 2 + j)) :
    ((hσ.turned T J hT).str : Framing _).vec p i = T.unturn (timeParam p.1)
      ((σ.str : Framing _).vec ⟨timePoint T.timeMap p.1, hσ.timePoint_mem hT p.2⟩ i) := rfl

/-- The only part of a family with one label is the union of the parts. -/
theorem mem_part_iff (τ : BordismFamily (r + 2 + j) 1 k a.len) (β : Fin 1)
    (p : Point (r + 2 + j) a.len) : p ∈ τ.part β ↔ p ∈ τ.total :=
  ⟨fun h ↦ mem_iUnion.2 ⟨β, h⟩, fun h ↦ by
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 h
    rwa [Subsingleton.elim β γ]⟩

/-- Turns with indistinguishable changes of times and the same turn of vectors give the same. -/
theorem turned_congr (hσ : IsNormalCell (j + 1) σ) {T' : PlanarTurn j r a.len}
    (hT : T.IsTurnOn J) (hT' : T'.IsTurnOn J)
    (hrel : ∀ x ∈ J.box, NormalRel (j + 1) (T.timeMap x) (T'.timeMap x))
    (hun : ∀ x ∈ J.box, ∀ v, T.unturn x v = T'.unturn x v) :
    hσ.turned T J hT = hσ.turned T' J hT' := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦
    and_congr_right fun hp ↦ ?_)) fun p hp hp' ↦ funext fun i ↦ ?_
  · show timePoint _ p ∈ _ ↔ timePoint _ p ∈ _
    rw [mem_part_iff, mem_part_iff]
    exact hσ.mem_iff (hrel _ hp)
  · have hb := ((σ.family.total_timePullback (hσ.isTimeChange hT)).le hp).1
    rw [vec_turned, vec_turned, hun _ hb]
    exact congrArg _ (congrFun (hσ.vec_eq_of_rel ⟨_, hσ.timePoint_mem hT hp⟩
      ⟨_, hσ.timePoint_mem hT' hp'⟩ rfl rfl (hrel _ hb)) i)

/-- A normal cell turned by a turn which it does not see is itself. -/
theorem turned_eq_self {T : PlanarTurn j r a.len} (hσ : IsNormalCell (j + 1) σ)
    (hT : T.IsTurnOn (bandGrid k₀ a.len))
    (hrel : ∀ x ∈ (bandGrid k₀ a.len).box, NormalRel (j + 1) (T.timeMap x) x.1)
    (hun : ∀ x ∈ (bandGrid k₀ a.len).box, ∀ v, T.unturn x v = v) :
    hσ.turned T (bandGrid k₀ a.len) hT = σ := by
  refine StructuredFamily.eq_of_vec_eq (BordismFamily.ext hσ.intervals_eq.symm
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun i ↦ ?_
  · show timeParam p ∈ _ ∧ timePoint _ p ∈ _ ↔ p ∈ _
    rw [mem_part_iff, mem_part_iff]
    constructor
    · exact fun ⟨hb, h⟩ ↦ hσ.mem_of_rel _ _ _ _ (hrel _ hb) h
    · intro h
      have hb : timeParam p ∈ (bandGrid k₀ a.len).box :=
        mem_box_bandGrid_iff.2 (hσ.mem_Ioo h)
      exact ⟨hb, hσ.mem_of_rel _ _ _ _ (hrel _ hb).symm h⟩
  · have hb : timeParam p ∈ (bandGrid k₀ a.len).box :=
      mem_box_bandGrid_iff.2 (hσ.mem_Ioo hp')
    rw [vec_turned, hun _ hb]
    exact congrFun (hσ.vec_eq_of_rel ⟨_, hσ.timePoint_mem hT hp⟩ ⟨p, hp'⟩ rfl rfl
      (hrel _ hb)) i

end IsNormalCell

/-- A normal cell restricted to other parameters is normal. -/
theorem IsNormalCell.reindex {n L : ℕ} {k₁ : Fin n → ℕ}
    {σ : StructuredFamily (framingStructure n) 1 k₁ b} (h : IsNormalCell L σ) (u : a ⟶ b) :
    IsNormalCell L (σ.reindex some (fun _ ↦ OrderHom.id) u) where
  intervals_eq := by
    show σ.family.intervals.reindex (fun _ ↦ OrderHom.id) u = _
    rw [h.intervals_eq]
    rfl
  mem_of_rel x s t v htv hp := by
    obtain ⟨β', -, β, hβ, hp⟩ := mem_iUnion.1 hp
    have := h.mem_of_rel x _ t v htv (mem_iUnion.2 ⟨β, hp⟩)
    obtain ⟨γ, hγ⟩ := mem_iUnion.1 this
    refine mem_iUnion.2 ⟨β', ?_, γ, (by rw [Subsingleton.elim γ β]; exact hβ), hγ⟩
    show (v, s) ∈ (σ.family.intervals.reindex (fun _ ↦ OrderHom.id) u).box
    rw [h.intervals_eq]
    exact (mem_box_bandGrid_iff (k := k₁) (q := (v, s))).2 fun i ↦ (htv.1 i).2
  vec_eq_of_rel p q hx hs htv := h.vec_eq_of_rel
    ((σ.family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) u).toBase p)
    ((σ.family.isOpenPullback_reindex some (fun _ ↦ OrderHom.id) u).toBase q) hx
    (congrArg (TopologicalSimplex.map u) hs) htv

/-- Turning commutes with reindexing. -/
theorem IsNormalCell.turned_reindex {σ : StructuredFamily (framingStructure (r + 2 + j)) 1 k₀ b}
    (hσ : IsNormalCell (j + 1) σ) {T : PlanarTurn j r b.len} {J : IntervalGrid k b.len}
    (hT : T.IsTurnOn J) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : a ⟶ b) :
    (hσ.reindex u).turned (T.comap u) (J.reindex g u) (hT.comap g u) =
      (hσ.turned T J hT).reindex some g u :=
  StructuredFamily.eq_of_vec_eq
    (σ.family.timePullback_reindex (hσ.isTimeChange hT) some (fun _ ↦ OrderHom.id) g u
      ((hσ.reindex u).isTimeChange (hT.comap g u)) rfl fun _ _ ↦ rfl)
    fun _ _ _ ↦ rfl

end Canon.Bordism

/-
The quarter turn of `Canon.Models.EndFraming.Basic`, which carries the framings with
the end vector `(1, 0, 0)` to framed tangles, respects stacking and juxtaposition.
-/
import Canon.Models.EndFraming.Basic
import Canon.Lemmas.Tangle.Product
import Canon.Tangle.Category

/-!
# Quarter turns of stacked and of juxtaposed framings

A field along a tangle is described, independently of the parametrisation, by the set of the
pairs of a point of the tangle and the vector there (`TangleB.frameSet`); for a framed tangle
this is its framing (`FramedTangleB.framing`). Turning the field about the vertical axis by an
angle of the height transforms this set pair by pair (`TangleB.frameSet_turn`), and whether an
angle is a turn profile can be read off the oriented image of the tangle and this set
(`TangleB.isTurnProfile_iff`).

## Main results

* `FramedTangleB.exists_isQuarterTurnOf_isProduct`: if a framing with the end vector
  `(1, 0, 0)` is obtained by stacking two such framings, then suitable quarter turns of the
  three form a product of framed tangles.
* `FramedTangleB.exists_isQuarterTurnOf_isTensor`: the same for two framings placed side by
  side.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-- Being flatter than a vector is not affected by a rescaling of that vector. -/
theorem Curve.IsFlatter.smul_right {u v : ℝ × ℝ × ℝ} (h : Curve.IsFlatter u v) {k : ℝ}
    (hk : k ≠ 0) : Curve.IsFlatter u (k • v) := by
  unfold Curve.IsFlatter at h ⊢
  have hk2 : 0 < k ^ 2 := by positivity
  show u.2.2 ^ 2 * ((k * v.1) ^ 2 + (k * v.2.1) ^ 2) < (k * v.2.2) ^ 2 * (u.1 ^ 2 + u.2.1 ^ 2)
  nlinarith [mul_lt_mul_of_pos_left h hk2]

/-- The field `(ν, μ)` along the tangle `T`, as a set: all pairs of a point of the tangle and
the vector of the field there. -/
def frameSet (T : TangleB a c) (ν : Fin a → ℝ → ℝ × ℝ × ℝ) (μ : Fin c → ℝ → ℝ × ℝ × ℝ) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) :=
  {q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, ν i t)} ∪
  {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, μ j t)}

/-- The framing of a framed tangle is the set of its framing fields. -/
theorem _root_.FramedTangleB.framing_eq_frameSet (G : FramedTangleB a c) :
    G.framing = G.toTangleB.frameSet G.arcFrame G.circleFrame :=
  rfl

/-- Turning a field about the vertical axis by an angle of the height turns each pair of its
set. -/
theorem frameSet_turn (T : TangleB a c) (Θ : ℝ → ℝ) (ν : Fin a → ℝ → ℝ × ℝ × ℝ)
    (μ : Fin c → ℝ → ℝ × ℝ × ℝ) :
    T.frameSet (T.turnArc Θ ν) (T.turnCircle Θ μ) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1, Curve.turn (Θ q.1.2.2) q.2)) ''
        T.frameSet ν μ := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨(T.arc i t, ν i t), Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
    · exact ⟨(T.circle j t, μ j t), Or.inr ⟨j, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

/-- The points of a field along a tangle lie between the bottom and the top face. -/
theorem snd_snd_mem_Icc_of_mem_frameSet {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.frameSet ν μ) :
    q.1.2.2 ∈ Icc (0 : ℝ) T.height := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · exact T.arc_snd_snd_mem_Icc i ht
  · exact ⟨(T.circle_snd_snd_mem_Ioo j t).1.le, (T.circle_snd_snd_mem_Ioo j t).2.le⟩

/-- On the bottom and on the top face a framing has its end vector. -/
theorem IsFraming.eq_of_mem_frameSet {T : TangleB a c} {e : ℝ × ℝ × ℝ}
    {ν : Fin a → ℝ → ℝ × ℝ × ℝ} {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming e ν μ)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.frameSet ν μ)
    (hz : q.1.2.2 = 0 ∨ q.1.2.2 = T.height) : q.2 = e := by
  rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
  · have h01 : t = 0 ∨ t = 1 := by
      rcases hz with hz | hz
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht hz
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i ht hz
    rcases h01 with rfl | rfl
    · exact h.2.1 i
    · exact h.2.2.1 i
  · have := T.circle_snd_snd_mem_Ioo j t
    rcases hz with hz | hz
    · exact absurd hz this.1.ne'
    · exact absurd hz this.2.ne

/-- On the bottom and on the top face the directions of a tangle with transversal ends are not
horizontal. -/
theorem HasTransversalEnds.snd_snd_ne_zero {T : TangleB a c} (h : T.HasTransversalEnds)
    {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hq : q ∈ T.orientedCarrier)
    (hz : q.1.2.2 = 0 ∨ q.1.2.2 = T.height) : q.2.2.2 ≠ 0 := by
  rcases hq with ⟨i, t, ht, k, hk, rfl⟩ | ⟨j, t, k, -, rfl⟩
  · have h01 : t = 0 ∨ t = 1 := by
      rcases hz with hz | hz
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht hz
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i ht hz
    rcases h01 with rfl | rfl
    · exact mul_ne_zero hk.ne' (h i).1
    · exact mul_ne_zero hk.ne' (h i).2
  · have := T.circle_snd_snd_mem_Ioo j t
    rcases hz with hz | hz
    · exact absurd hz this.1.ne'
    · exact absurd hz this.2.ne

/-- **Turn profiles in terms of the oriented image.** A smooth angle of the height is a turn
profile of a field along a tangle, of period `1` along the closed components, exactly when at
every point of the tangle at whose height the angle does not vanish the vector of the field is
flatter than the directions of the tangle. -/
theorem isTurnProfile_iff {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (hμ : ∀ j, Function.Periodic (μ j) 1) {Θ : ℝ → ℝ} :
    T.IsTurnProfile ν μ Θ ↔ ContDiff ℝ ∞ Θ ∧ ∀ p v u : ℝ × ℝ × ℝ,
      (p, v) ∈ T.orientedCarrier → (p, u) ∈ T.frameSet ν μ → Θ p.2.2 ≠ 0 →
        Curve.IsFlatter u v := by
  constructor
  · rintro ⟨hΘ, hA, hC⟩
    refine ⟨hΘ, ?_⟩
    rintro p v u (⟨i, t, ht, k, hk, e⟩ | ⟨j, t, k, hk, e⟩) (⟨i', t', ht', e'⟩ | ⟨j', t', e'⟩) hz
    · have hp : p = T.arc i t := congrArg Prod.fst e
      have hv : v = k • deriv (T.arc i) t := congrArg Prod.snd e
      have hp' : p = T.arc i' t' := congrArg Prod.fst e'
      have hu : u = ν i' t' := congrArg Prod.snd e'
      obtain ⟨rfl, rfl⟩ := T.arc_injective i i' t ht t' ht' (hp.symm.trans hp')
      rw [hv, hu]
      exact (hA i t ht (hp ▸ hz)).smul_right hk.ne'
    · have hp : p = T.arc i t := congrArg Prod.fst e
      have hp' : p = T.circle j' t' := congrArg Prod.fst e'
      exact absurd (hp.symm.trans hp') (T.arc_ne_circle i j' t ht t')
    · have hp : p = T.circle j t := congrArg Prod.fst e
      have hp' : p = T.arc i' t' := congrArg Prod.fst e'
      exact absurd (hp'.symm.trans hp) (T.arc_ne_circle i' j t' ht' t)
    · have hp : p = T.circle j t := congrArg Prod.fst e
      have hv : v = k • deriv (T.circle j) t := congrArg Prod.snd e
      have hp' : p = T.circle j' t' := congrArg Prod.fst e'
      have hu : u = μ j' t' := congrArg Prod.snd e'
      have hper : ∀ j, Function.Periodic
          (fun t => (T.circle j t, μ j t, deriv (T.circle j) t)) 1 := fun j t =>
        Prod.ext (T.circle_periodic j t) (Prod.ext (hμ j t) (T.deriv_circle_periodic j t))
      obtain ⟨t₀, ht₀, e₀⟩ := (hper j).exists_mem_Ico₀ one_pos t
      obtain ⟨t₀', ht₀', e₀'⟩ := (hper j').exists_mem_Ico₀ one_pos t'
      have c₀ : T.circle j t = T.circle j t₀ := congrArg Prod.fst e₀
      have c₀' : T.circle j' t' = T.circle j' t₀' := congrArg Prod.fst e₀'
      have m₀ : μ j t = μ j t₀ := congrArg (fun p => p.2.1) e₀
      have m₀' : μ j' t' = μ j' t₀' := congrArg (fun p => p.2.1) e₀'
      obtain ⟨rfl, rfl⟩ := T.circle_injective j j' t₀ ht₀ t₀' ht₀'
        (c₀.symm.trans ((hp.symm.trans hp').trans c₀'))
      rw [hv, hu, m₀', ← m₀]
      exact (hC j t (hp ▸ hz)).smul_right hk.ne'
  · rintro ⟨hΘ, H⟩
    exact ⟨hΘ, fun i t ht hz => H (T.arc i t) (deriv (T.arc i) t) (ν i t)
        (Or.inl ⟨i, t, ht, 1, one_pos, by rw [one_smul]⟩) (Or.inl ⟨i, t, ht, rfl⟩) hz,
      fun j t hz => H (T.circle j t) (deriv (T.circle j) t) (μ j t)
        (Or.inr ⟨j, t, 1, one_pos, by rw [one_smul]⟩) (Or.inr ⟨j, t, rfl⟩) hz⟩

/-- The framing of the framed tangle obtained by a quarter turn is the field, turned pair by
pair. -/
theorem IsFraming.framing_quarterTurn {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming (1, 0, 0) ν μ) {Θ : ℝ → ℝ}
    (hΘ : T.IsTurnProfile ν μ Θ) (h0 : Θ 0 = -(Real.pi / 2))
    (h1 : Θ T.height = -(Real.pi / 2)) :
    (h.quarterTurn hΘ h0 h1).framing =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1, Curve.turn (Θ q.1.2.2) q.2)) ''
        T.frameSet ν μ :=
  frameSet_turn T Θ ν μ

/-- The framed tangle obtained by a quarter turn has the height of the tangle. -/
theorem IsFraming.height_quarterTurn {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming (1, 0, 0) ν μ) {Θ : ℝ → ℝ}
    (hΘ : T.IsTurnProfile ν μ Θ) (h0 : Θ 0 = -(Real.pi / 2))
    (h1 : Θ T.height = -(Real.pi / 2)) : (h.quarterTurn hΘ h0 h1).height = T.height :=
  rfl

/-- The framed tangle obtained by a quarter turn has the width of the tangle. -/
theorem IsFraming.width_quarterTurn {T : TangleB a c} {ν : Fin a → ℝ → ℝ × ℝ × ℝ}
    {μ : Fin c → ℝ → ℝ × ℝ × ℝ} (h : T.IsFraming (1, 0, 0) ν μ) {Θ : ℝ → ℝ}
    (hΘ : T.IsTurnProfile ν μ Θ) (h0 : Θ 0 = -(Real.pi / 2))
    (h1 : Θ T.height = -(Real.pi / 2)) : (h.quarterTurn hΘ h0 h1).width = T.width :=
  rfl

end TangleB

namespace FramedTangleB

open TangleB

/-- **Quarter turns respect stacking.** Let `(νS, μS)`, `(νT, μT)` and `(νU, μU)` be framings
with the end vector `(1, 0, 0)` of tangles `S`, `T` and `U`, where `S` and `T` meet the faces of
their boxes transversally, `U` is `T` put on top of `S`, and the framing of `U` consists of the
framing of `S` and of the framing of `T` moved up by the height of `S`. Then there are quarter
turns of the three framings of which the third is the second put on top of the first, as framed
tangles. -/
theorem exists_isQuarterTurnOf_isProduct {a₁ c₁ a₂ c₂ a c : ℕ} {S : TangleB a₁ c₁}
    {T : TangleB a₂ c₂} {U : TangleB a c} {νS : Fin a₁ → ℝ → ℝ × ℝ × ℝ}
    {μS : Fin c₁ → ℝ → ℝ × ℝ × ℝ} {νT : Fin a₂ → ℝ → ℝ × ℝ × ℝ} {μT : Fin c₂ → ℝ → ℝ × ℝ × ℝ}
    {νU : Fin a → ℝ → ℝ × ℝ × ℝ} {μU : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hS : S.IsFraming (1, 0, 0) νS μS) (hT : T.IsFraming (1, 0, 0) νT μT)
    (hU : U.IsFraming (1, 0, 0) νU μU) (htS : S.HasTransversalEnds)
    (htT : T.HasTransversalEnds) (hP : T.IsProduct S U)
    (hfr : U.frameSet νU μU = S.frameSet νS μS ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (0, 0, S.height), q.2)) ''
        T.frameSet νT μT) :
    ∃ (GS : FramedTangleB a₁ c₁) (GT : FramedTangleB a₂ c₂) (GU : FramedTangleB a c),
      GS.IsQuarterTurnOf S νS μS ∧ GT.IsQuarterTurnOf T νT μT ∧ GU.IsQuarterTurnOf U νU μU ∧
        GT.IsProduct GS GU := by
  obtain ⟨ΘS, hΘS, hS0, hS1⟩ := S.exists_isTurnProfile (fun i => (hS.2.2.2.1 i).continuous)
    (fun j => (hS.2.2.2.2.2.2 j).continuous) hS.2.2.2.2.2.1
    (fun i => by rw [hS.2.1 i]; exact Curve.isFlatter_of_snd_snd_ne_zero (htS i).1)
    (fun i => by rw [hS.2.2.1 i]; exact Curve.isFlatter_of_snd_snd_ne_zero (htS i).2)
    (-(Real.pi / 2))
  obtain ⟨ΘT, hΘT, hT0, hT1⟩ := T.exists_isTurnProfile (fun i => (hT.2.2.2.1 i).continuous)
    (fun j => (hT.2.2.2.2.2.2 j).continuous) hT.2.2.2.2.2.1
    (fun i => by rw [hT.2.1 i]; exact Curve.isFlatter_of_snd_snd_ne_zero (htT i).1)
    (fun i => by rw [hT.2.2.1 i]; exact Curve.isFlatter_of_snd_snd_ne_zero (htT i).2)
    (-(Real.pi / 2))
  have hSpos := S.height_pos
  have hTpos := T.height_pos
  -- the angle of the stacked framing, below and above the junction
  have hlow : ∀ z : ℝ, z ≤ S.height →
      ΘS z + ΘT (z - S.height) + Real.pi / 2 = ΘS z := fun z hz => by
    rw [hT0 _ (by linarith)]
    ring
  have hhigh : ∀ z : ℝ, 0 ≤ z →
      ΘS (z + S.height) + ΘT (z + S.height - S.height) + Real.pi / 2 = ΘT z := fun z hz => by
    rw [hS1 _ (by linarith), add_sub_cancel_right]
    ring
  have hΘU : U.IsTurnProfile νU μU fun z => ΘS z + ΘT (z - S.height) + Real.pi / 2 := by
    refine (isTurnProfile_iff hU.2.2.2.2.2.1).2
      ⟨(hΘS.1.add (hΘT.1.comp (contDiff_id.sub contDiff_const))).add contDiff_const, ?_⟩
    intro p v u hv hu hz
    rw [hP.2.2.2.2] at hv
    rw [hfr] at hu
    rcases hv with hv | ⟨qv, hqv, eqv⟩ <;> rcases hu with hu | ⟨qu, hqu, equ⟩
    · have hpz := (snd_snd_mem_Icc_of_mem_orientedCarrier _ hv).2
      simp only [hlow _ hpz] at hz
      exact ((isTurnProfile_iff hS.2.2.2.2.2.1).1 hΘS).2 p v u hv hu hz
    · have hpz := (snd_snd_mem_Icc_of_mem_orientedCarrier _ hv).2
      have hqz := (snd_snd_mem_Icc_of_mem_frameSet hqu).1
      have e1 : qu.1.2.2 + S.height = p.2.2 := congrArg (fun q => q.1.2.2) equ
      have e2 : qu.2 = u := congrArg Prod.snd equ
      have hq0 : qu.1.2.2 = 0 := le_antisymm (by linarith) hqz
      have hu1 : u = (1, 0, 0) := e2 ▸ hT.eq_of_mem_frameSet hqu (Or.inl hq0)
      rw [hu1]
      exact Curve.isFlatter_of_snd_snd_ne_zero
        (htS.snd_snd_ne_zero hv (Or.inr (by show p.2.2 = S.height; linarith)))
    · have hpz := (snd_snd_mem_Icc_of_mem_frameSet hu).2
      have hqz := (snd_snd_mem_Icc_of_mem_orientedCarrier _ hqv).1
      have e1 : qv.1.2.2 + S.height = p.2.2 := congrArg (fun q => q.1.2.2) eqv
      have e2 : qv.2 = v := congrArg Prod.snd eqv
      have hq0 : qv.1.2.2 = 0 := le_antisymm (by linarith) hqz
      have hu1 : u = (1, 0, 0) :=
        hS.eq_of_mem_frameSet hu (Or.inr (by show p.2.2 = S.height; linarith))
      rw [hu1, ← e2]
      exact Curve.isFlatter_of_snd_snd_ne_zero (htT.snd_snd_ne_zero hqv (Or.inl hq0))
    · have hqz := (snd_snd_mem_Icc_of_mem_orientedCarrier _ hqv).1
      have e1 : qv.1 + (0, 0, S.height) = p := congrArg Prod.fst eqv
      have e2 : qv.2 = v := congrArg Prod.snd eqv
      have e3 : qu.1 + (0, 0, S.height) = p := congrArg Prod.fst equ
      have e4 : qu.2 = u := congrArg Prod.snd equ
      have e5 : qu.1 = qv.1 := add_right_cancel (e3.trans e1.symm)
      have e6 : p.2.2 = qv.1.2.2 + S.height := by rw [← e1]; rfl
      simp only [e6, hhigh _ hqz] at hz
      refine ((isTurnProfile_iff hT.2.2.2.2.2.1).1 hΘT).2 qv.1 v u ?_ ?_ hz
      · rw [← e2]
        exact hqv
      · rw [← e4, ← e5]
        exact hqu
  have hU0 : (fun z => ΘS z + ΘT (z - S.height) + Real.pi / 2) 0 = -(Real.pi / 2) := by
    simp only [hlow 0 hSpos.le]
    exact hS0 0 le_rfl
  have hU1 : (fun z => ΘS z + ΘT (z - S.height) + Real.pi / 2) U.height = -(Real.pi / 2) := by
    have e : U.height = T.height + S.height := hP.2.2.1
    simp only [e, hhigh _ hTpos.le]
    exact hT1 _ le_rfl
  refine ⟨hS.quarterTurn hΘS (hS0 0 le_rfl) (hS1 _ le_rfl),
    hT.quarterTurn hΘT (hT0 0 le_rfl) (hT1 _ le_rfl), hU.quarterTurn hΘU hU0 hU1,
    hS.isQuarterTurnOf_quarterTurn _ _ _, hT.isQuarterTurnOf_quarterTurn _ _ _,
    hU.isQuarterTurnOf_quarterTurn _ _ _, hP, ?_⟩
  rw [hU.framing_quarterTurn hΘU hU0 hU1, hS.framing_quarterTurn hΘS _ _,
    hT.framing_quarterTurn hΘT _ _, hS.height_quarterTurn hΘS _ _, hfr, image_union,
    image_image, image_image]
  congr 1
  · refine image_congr fun q hq => ?_
    simp only [hlow _ (snd_snd_mem_Icc_of_mem_frameSet hq).2]
  · refine image_congr fun q hq => ?_
    have e : (q.1 + ((0, 0, S.height) : ℝ × ℝ × ℝ)).2.2 = q.1.2.2 + S.height := rfl
    simp only [e, hhigh _ (snd_snd_mem_Icc_of_mem_frameSet hq).1]

/-- **Quarter turns respect juxtaposition.** Let `(νS, μS)`, `(νT, μT)` and `(νU, μU)` be
framings with the end vector `(1, 0, 0)` of tangles `S`, `T` and `U`, where `U` meets the faces
of its box transversally and is `S` with `T` placed to its right, and the framing of `U`
consists of the framing of `S` and of the framing of `T` moved to the right by the width of
`S`. Then there are quarter turns of the three framings of which the third is the first with
the second placed to its right, as framed tangles. -/
theorem exists_isQuarterTurnOf_isTensor {a₁ c₁ a₂ c₂ a c : ℕ} {S : TangleB a₁ c₁}
    {T : TangleB a₂ c₂} {U : TangleB a c} {νS : Fin a₁ → ℝ → ℝ × ℝ × ℝ}
    {μS : Fin c₁ → ℝ → ℝ × ℝ × ℝ} {νT : Fin a₂ → ℝ → ℝ × ℝ × ℝ} {μT : Fin c₂ → ℝ → ℝ × ℝ × ℝ}
    {νU : Fin a → ℝ → ℝ × ℝ × ℝ} {μU : Fin c → ℝ → ℝ × ℝ × ℝ}
    (hS : S.IsFraming (1, 0, 0) νS μS) (hT : T.IsFraming (1, 0, 0) νT μT)
    (hU : U.IsFraming (1, 0, 0) νU μU) (htU : U.HasTransversalEnds) (hP : S.IsTensor T U)
    (hfr : U.frameSet νU μU = S.frameSet νS μS ∪
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (S.width, 0, 0), q.2)) ''
        T.frameSet νT μT) :
    ∃ (GS : FramedTangleB a₁ c₁) (GT : FramedTangleB a₂ c₂) (GU : FramedTangleB a c),
      GS.IsQuarterTurnOf S νS μS ∧ GT.IsQuarterTurnOf T νT μT ∧ GU.IsQuarterTurnOf U νU μU ∧
        GS.IsTensor GT GU := by
  obtain ⟨Θ, hΘ, h0, h1⟩ := U.exists_isTurnProfile (fun i => (hU.2.2.2.1 i).continuous)
    (fun j => (hU.2.2.2.2.2.2 j).continuous) hU.2.2.2.2.2.1
    (fun i => by rw [hU.2.1 i]; exact Curve.isFlatter_of_snd_snd_ne_zero (htU i).1)
    (fun i => by rw [hU.2.2.1 i]; exact Curve.isFlatter_of_snd_snd_ne_zero (htU i).2)
    (-(Real.pi / 2))
  have hH := (isTurnProfile_iff hU.2.2.2.2.2.1).1 hΘ
  have hΘS : S.IsTurnProfile νS μS Θ := by
    refine (isTurnProfile_iff hS.2.2.2.2.2.1).2 ⟨hΘ.1, fun p v u hv hu hz => ?_⟩
    refine hH.2 p v u ?_ ?_ hz
    · rw [hP.2.2.2]
      exact Or.inl hv
    · rw [hfr]
      exact Or.inl hu
  have hΘT : T.IsTurnProfile νT μT Θ := by
    refine (isTurnProfile_iff hT.2.2.2.2.2.1).2 ⟨hΘ.1, fun p v u hv hu hz => ?_⟩
    have e : (p + ((S.width, 0, 0) : ℝ × ℝ × ℝ)).2.2 = p.2.2 := add_zero _
    refine hH.2 (p + (S.width, 0, 0)) v u ?_ ?_ (by rw [e]; exact hz)
    · rw [hP.2.2.2]
      exact Or.inr ⟨(p, v), hv, rfl⟩
    · rw [hfr]
      exact Or.inr ⟨(p, u), hu, rfl⟩
  have hSh : S.height = U.height := hP.2.1.symm
  have hTh : T.height = U.height := hP.1.symm.trans hSh
  refine ⟨hS.quarterTurn hΘS (h0 0 le_rfl) (h1 _ hSh.ge),
    hT.quarterTurn hΘT (h0 0 le_rfl) (h1 _ hTh.ge),
    hU.quarterTurn hΘ (h0 0 le_rfl) (h1 _ le_rfl),
    hS.isQuarterTurnOf_quarterTurn _ _ _, hT.isQuarterTurnOf_quarterTurn _ _ _,
    hU.isQuarterTurnOf_quarterTurn _ _ _, hP, ?_⟩
  rw [hU.framing_quarterTurn hΘ _ _, hS.framing_quarterTurn hΘS _ _,
    hT.framing_quarterTurn hΘT _ _, hS.width_quarterTurn hΘS _ _, hfr, image_union,
    image_image, image_image]
  congr 1
  refine image_congr fun q _ => ?_
  have e : (q.1 + ((S.width, 0, 0) : ℝ × ℝ × ℝ)).2.2 = q.1.2.2 := add_zero _
  simp only [e]

end FramedTangleB

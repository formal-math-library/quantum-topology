import Canon.Lemmas.Topology.FundamentalShadowLink.Fibres
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The exchange of the layers of a fundamental shadow link

The 3-manifold of a fundamental shadow link is made of two layers of truncated tetrahedra.  Their
exchange is a homeomorphism that fixes every point of the link and reverses the orientation: near
the middle of a face it is the reflection of `ℝ³` in a plane.  So two links of this kind that are
homeomorphic are so by a homeomorphism that preserves given orientations of the manifolds.

## Main results

* `RefinedNotions.ShadowLink.exists_reflection`: the exchange of the layers.
-/

noncomputable section

open FundamentalShadowLink Metric Set Topology

namespace RefinedNotions.ShadowLink

variable {g : ℕ} (D : FundamentalShadowLink g)

/-- The exchange of the two layers of each block. -/
def exchange : D.Space → D.Space :=
  Quot.map (fun x => (x.1, x.2.1, !x.2.2)) <| by
    rintro x y (h | ⟨i, h1, h2, h3, h4⟩)
    · exact .inl h
    · refine .inr ⟨i, h1, h2, h3, ?_⟩
      rw [h4]
      dsimp only
      split_ifs <;> rfl

theorem involutive_exchange : Function.Involutive (exchange D) := by
  rintro ⟨v, p, b⟩
  exact congrArg (fun b => Quot.mk D.Glued (v, p, b)) (Bool.not_not b)

theorem continuous_exchange : Continuous (exchange D) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (by fun_prop))

/-- The exchange of the layers fixes the faces of the tetrahedra. -/
theorem exchange_mk {v : Fin g} {p : Block} {i : Fin 4} (hp : p.1 i = 0) (b : Bool) :
    exchange D (Quot.mk D.Glued (v, p, b)) = Quot.mk D.Glued (v, p, b) :=
  Quot.sound (.inl ⟨rfl, rfl, i, hp⟩)

theorem abs_lt_one (x : ball (0 : Fin 3 → ℝ) 1) (i : Fin 3) : |x.1 i| < 1 :=
  (norm_le_pi_norm x.1 i).trans_lt (mem_ball_zero_iff.1 x.2)

/-- The points of a tetrahedron near the middle of a face. -/
def nearFace (x : ball (0 : Fin 3 → ℝ) 1) : Block :=
  ⟨![|x.1 0| / 12, 1 / 3 + x.1 1 / 12, 1 / 3 + x.1 2 / 12, 1 / 3 - (|x.1 0| + x.1 1 + x.1 2) / 12],
    by
      have h0 := abs_nonneg (x.1 0)
      have h0' := abs_lt_one x 0
      have h1 := abs_lt.1 (abs_lt_one x 1)
      have h2 := abs_lt.1 (abs_lt_one x 2)
      refine ⟨fun i => ?_, ?_⟩
      · fin_cases i <;> simp <;> constructor <;> linarith
      · simp [Fin.sum_univ_four]
        ring⟩

theorem nearFace_lt (x : ball (0 : Fin 3 → ℝ) 1) (i : Fin 4) : (nearFace x).1 i < 2 / 3 := by
  have h0 := abs_nonneg (x.1 0)
  have h0' := abs_lt_one x 0
  have h1 := abs_lt.1 (abs_lt_one x 1)
  have h2 := abs_lt.1 (abs_lt_one x 2)
  fin_cases i <;> simp [nearFace] <;> linarith

theorem eq_zero_of_nearFace {x : ball (0 : Fin 3 → ℝ) 1} {i : Fin 4} (hi : (nearFace x).1 i = 0) :
    x.1 0 = 0 := by
  have h0 := abs_lt_one x 0
  have h1 := abs_lt.1 (abs_lt_one x 1)
  have h2 := abs_lt.1 (abs_lt_one x 2)
  fin_cases i <;> simp [nearFace] at hi
  · exact hi
  all_goals linarith

/-- The coordinates near the middle of a face, where the layer gives the first one its sign. -/
def coordinates (b : Bool) (p : Block) : Fin 3 → ℝ :=
  ![(if b then 12 else -12) * p.1 0, 12 * p.1 1 - 4, 12 * p.1 2 - 4]

theorem coordinates_not (b : Bool) (p : Block) : coordinates (!b) p =
    ![-coordinates b p 0, coordinates b p 1, coordinates b p 2] := by
  cases b <;> simp [coordinates]

/-- A ball around the middle of a face of the vertex `v`. -/
def chart (v : Fin g) (x : ball (0 : Fin 3 → ℝ) 1) : D.Space :=
  Quot.mk D.Glued (v, nearFace x, decide (0 < x.1 0))

theorem chart_eq_iff {v w : Fin g} {x : ball (0 : Fin 3 → ℝ) 1} {p : Block} {b : Bool} :
    chart D v x = Quot.mk D.Glued (w, p, b) ↔ v = w ∧ coordinates b p = x.1 := by
  refine D.mk_eq_mk_iff.trans ⟨?_, ?_⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨i, hi, -⟩)
    · dsimp only at h1 h2 h3
      subst h1 h2
      refine ⟨rfl, funext fun i => ?_⟩
      fin_cases i
      · rcases h3 with rfl | ⟨i, hi⟩
        · by_cases h : 0 < x.1 0
          · simp [coordinates, nearFace, h, abs_of_pos]
            ring
          · simp [coordinates, nearFace, h, abs_of_nonpos (not_lt.1 h)]
            ring
        · have := eq_zero_of_nearFace hi
          simp [coordinates, nearFace, this]
      all_goals
        simp [coordinates, nearFace]
        ring
    · exact absurd hi (nearFace_lt x i).ne
  · rintro ⟨rfl, h⟩
    have h0 : (if b then 12 else -12) * p.1 0 = x.1 0 := congrFun h 0
    have h1 : 12 * p.1 1 - 4 = x.1 1 := congrFun h 1
    have h2 : 12 * p.1 2 - 4 = x.1 2 := congrFun h 2
    have hp := (p.2.1 0).1
    have habs : |x.1 0| = 12 * p.1 0 := by
      rw [← h0]
      split_ifs
      · exact abs_of_nonneg (by linarith)
      · rw [neg_mul, abs_neg]
        exact abs_of_nonneg (by linarith)
    have hsum := p.2.2
    rw [Fin.sum_univ_four] at hsum
    have hxp : nearFace x = p := Subtype.ext <| funext fun i => by
      fin_cases i <;> simp [nearFace, habs] <;> linarith
    refine .inl ⟨rfl, hxp, ?_⟩
    rcases hp.eq_or_lt with hp | hp
    · exact .inr ⟨0, hxp ▸ hp.symm⟩
    · refine .inl ?_
      rw [← h0]
      cases b <;> simp [hp, hp.le]

theorem continuous_chart (v : Fin g) : Continuous (chart D v) := by
  have hx : ∀ i, Continuous fun x : ball (0 : Fin 3 → ℝ) 1 => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have h : Continuous nearFace := Continuous.subtype_mk (continuous_pi fun i => by
    fin_cases i
    exacts [(hx 0).abs.div_const _, ((hx 1).div_const _).const_add _,
      ((hx 2).div_const _).const_add _,
      continuous_const.sub ((((hx 0).abs.add (hx 1)).add (hx 2)).div_const _)]) _
  have h' : ∀ b, Continuous fun x => (Quot.mk D.Glued (v, nearFace x, b) : D.Space) := fun b =>
    continuous_quot_mk.comp (by fun_prop)
  refine (Continuous.if_le (h' false) (h' true) (f := fun x => x.1 0) (g := fun _ => 0)
    (hx 0) continuous_const fun x hx => ?_).congr fun x => ?_
  · exact Quot.sound (.inl ⟨rfl, rfl, 0, by simp [nearFace, hx]⟩)
  · by_cases hx : x.1 0 ≤ 0
    · simp [chart, hx, not_lt.2 hx]
    · simp [chart, hx, not_le.1 hx]

theorem isOpenEmbedding_chart (v : Fin g) : IsOpenEmbedding (chart D v) := by
  refine .of_continuous_injective_isOpenMap (continuous_chart D v) (fun x y h => Subtype.ext ?_)
    fun V hV => ?_
  · exact ((chart_eq_iff D).1 h).2.symm.trans ((chart_eq_iff D (v := v)).1 rfl).2
  · have h : Continuous fun x : Fin g × Block × Bool => coordinates x.2.2 x.2.1 := by
      have hp : ∀ i, Continuous fun x : Fin g × Block × Bool => x.2.1.1 i := fun i =>
        (continuous_apply i).comp (continuous_subtype_val.comp (by fun_prop))
      refine continuous_pi fun i => ?_
      fin_cases i
      · exact ((continuous_of_discreteTopology (f := fun b => if b then (12 : ℝ) else -12)).comp
          (continuous_snd.comp continuous_snd)).mul (hp 0)
      · exact ((hp 1).const_mul _).sub continuous_const
      · exact ((hp 2).const_mul _).sub continuous_const
    refine isQuotientMap_quot_mk.isOpen_preimage.1 ?_
    convert ((isOpen_discrete {v}).preimage continuous_fst).inter
      ((isOpen_ball.isOpenMap_subtype_val V hV).preimage h) using 1
    ext ⟨w, p, b⟩
    constructor
    · rintro ⟨x, hx, h⟩
      obtain ⟨rfl, h'⟩ := (chart_eq_iff D).1 h
      exact ⟨rfl, x, hx, h'.symm⟩
    · rintro ⟨rfl, x, hx, h⟩
      exact ⟨x, hx, (chart_eq_iff D).2 ⟨rfl, h.symm⟩⟩

/-- **The exchange of the layers** fixes every point of the link and reverses the orientation of the
3-manifold: in a chart it is the reflection in a plane. -/
theorem exists_reflection : ∃ (F : D.Space ≃ₜ D.Space) (ψ : (Fin 3 → ℝ) → D.Space),
    (∀ v p b, F (Quot.mk D.Glued (v, p, b)) = Quot.mk D.Glued (v, p, !b)) ∧
      (∀ x ∈ D.link, F x = x) ∧ IsOpenEmbedding ψ ∧ ∀ a b c, F (ψ ![a, b, c]) = ψ ![-a, b, c] := by
  refine ⟨⟨(involutive_exchange D).toPerm, continuous_exchange D, continuous_exchange D⟩,
    chart D ⟨0, D.pos⟩ ∘ Homeomorph.unitBall, fun _ _ _ => rfl, ?_,
    (isOpenEmbedding_chart D _).comp Homeomorph.unitBall.isOpenEmbedding, fun a b c => ?_⟩
  · rintro _ ⟨⟨v, p, b⟩, ⟨i, -, -, hi, -⟩, rfl⟩
    exact exchange_mk D hi b
  · have h := ((chart_eq_iff D (v := ⟨0, D.pos⟩) (x := Homeomorph.unitBall ![a, b, c])).1 rfl).2
    have h' : ‖![-a, b, c]‖ = ‖![a, b, c]‖ := by
      simp [Pi.norm_def, Fin.univ_succ]
    refine Eq.symm ((chart_eq_iff D).2 ⟨rfl, (coordinates_not _ _).trans ?_⟩)
    rw [h]
    funext i
    fin_cases i <;>
      simp [Homeomorph.unitBall_apply_coe, OpenPartialHomeomorph.univUnitBall_apply, h']

end RefinedNotions.ShadowLink

end

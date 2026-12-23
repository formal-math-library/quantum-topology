import Canon.Models.WeakEquivalence.Defs

open scoped unitInterval Topology

noncomputable section

namespace WeakEquivalence

/-- A function defined by two continuous functions on two closed sets that cover the space and
agree on the overlap is continuous. -/
theorem continuous_dite_of_isClosed {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
    {p q : Z → Prop} [DecidablePred p] (hp : IsClosed {z | p z}) (hq : IsClosed {z | q z})
    (hcov : ∀ z, p z ∨ q z) (g₁ : {z // p z} → W) (g₂ : {z // q z} → W) (h₁ : Continuous g₁)
    (h₂ : Continuous g₂) (hag : ∀ z (h : p z) (h' : q z), g₁ ⟨z, h⟩ = g₂ ⟨z, h'⟩) :
    Continuous fun z => if h : p z then g₁ ⟨z, h⟩ else g₂ ⟨z, (hcov z).resolve_left h⟩ := by
  rw [continuous_iff_isClosed]
  intro C hC
  have e : (fun z => if h : p z then g₁ ⟨z, h⟩ else g₂ ⟨z, (hcov z).resolve_left h⟩) ⁻¹' C =
      Subtype.val '' (g₁ ⁻¹' C) ∪ Subtype.val '' (g₂ ⁻¹' C) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    by_cases h : p z
    · rw [dif_pos h]
      exact ⟨fun hz => Or.inl ⟨h, hz⟩, fun hz => hz.elim (fun ⟨_, hz⟩ => hz)
        fun ⟨h', hz⟩ => by rw [hag z h h']; exact hz⟩
    · rw [dif_neg h]
      exact ⟨fun hz => Or.inr ⟨(hcov z).resolve_left h, hz⟩,
        fun hz => hz.elim (fun ⟨h', _⟩ => absurd h' h) fun ⟨_, hz⟩ => hz⟩
  rw [e]
  exact (hp.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage h₁)).union
    (hq.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage h₂))

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The norm of a point of the ball is at most `1`. -/
theorem Ball.norm_le (x : Ball n) : ‖(x : E)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 x.2

/-- The point `r x` of the ball, for `0 ≤ r` with `r ‖x‖ ≤ 1`. -/
def ballSMul (r : ℝ) (x : Ball n) (hr : 0 ≤ r) (h : r * ‖(x : E)‖ ≤ 1) : Ball n :=
  ⟨r • (x : E), by rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hr]; exact h⟩

/-- The points of the ball of norm at least `1/2`. -/
abbrev Collar (n : ℕ) : Type := {x : Ball n // 1 / 2 ≤ ‖(x : EuclideanSpace ℝ (Fin n))‖}

/-- The points of the ball of norm at most `1/2`. -/
abbrev Core (n : ℕ) : Type := {x : Ball n // ‖(x : EuclideanSpace ℝ (Fin n))‖ ≤ 1 / 2}

/-- A point of the collar is not the centre. -/
theorem Collar.norm_pos (x : Collar n) : 0 < ‖(x.1 : E)‖ := lt_of_lt_of_le (by norm_num) x.2

/-- The radial projection of the collar to the sphere. -/
def collarDir (x : Collar n) : ballSphere n :=
  ⟨ballSMul ‖(x.1 : E)‖⁻¹ x.1 (inv_nonneg.2 x.norm_pos.le) (inv_mul_cancel₀ x.norm_pos.ne').le, by
    change ‖‖(x.1 : E)‖⁻¹ • (x.1 : E)‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ x.norm_pos.ne']⟩

/-- The underlying vector of `collarDir x` is `x / ‖x‖`. -/
theorem coe_collarDir (x : Collar n) :
    (((collarDir x : ballSphere n) : Ball n) : E) = ‖(x.1 : E)‖⁻¹ • (x.1 : E) := rfl

/-- The collar coordinate `2 (1 - ‖x‖)`. -/
def collarTime (x : Collar n) : I :=
  ⟨2 * (1 - ‖(x.1 : E)‖), by have := Ball.norm_le x.1; linarith, by have := x.2; linarith⟩

/-- The value of `collarTime x` is `2 (1 - ‖x‖)`. -/
theorem coe_collarTime (x : Collar n) : (collarTime x : ℝ) = 2 * (1 - ‖(x.1 : E)‖) := rfl

/-- The point `2 x`, for `x` of norm at most `1/2`. -/
def coreDouble (x : Core n) : Ball n :=
  ballSMul 2 x.1 (by norm_num) (by have := x.2; linarith)

/-- The underlying vector of `coreDouble x` is `2 x`. -/
theorem coe_coreDouble (x : Core n) : ((coreDouble x : Ball n) : E) = (2 : ℝ) • (x.1 : E) := rfl

/-- `collarDir` is continuous. -/
theorem continuous_collarDir : Continuous (collarDir (n := n)) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have hc : Continuous fun x : Collar n => (x.1 : E) :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (hc.norm.inv₀ fun x => x.norm_pos.ne').smul hc

/-- `collarTime` is continuous. -/
theorem continuous_collarTime : Continuous (collarTime (n := n)) :=
  Continuous.subtype_mk (continuous_const.mul (continuous_const.sub
    (continuous_subtype_val.comp continuous_subtype_val).norm)) _

/-- `coreDouble` is continuous. -/
theorem continuous_coreDouble : Continuous (coreDouble (n := n)) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_subtype_val).const_smul (2 : ℝ)) _

/-- On the sphere of radius `1/2` the collar coordinate is `1` and the radial projection is
`2 x`. -/
theorem collar_core_agree (x : Ball n) (hx : 1 / 2 ≤ ‖(x : E)‖) (hx' : ‖(x : E)‖ ≤ 1 / 2) :
    collarTime ⟨x, hx⟩ = 1 ∧ (collarDir ⟨x, hx⟩ : Ball n) = coreDouble ⟨x, hx'⟩ := by
  have hn : ‖(x : E)‖ = 1 / 2 := le_antisymm hx' hx
  refine ⟨Subtype.ext ?_, Subtype.ext ?_⟩
  · rw [coe_collarTime, hn]; norm_num
  · rw [coe_collarDir, coe_coreDouble, hn]; norm_num

open Classical in
/-- The map `b` on the ball of radius `1/2`, rescaled, with the homotopy `h` on the collar. -/
def collarMap (b : C(Ball n, Y)) (h : C(ballSphere n × I, Y))
    (h1 : ∀ z : ballSphere n, h (z, 1) = b z) : C(Ball n, Y) where
  toFun x := if hx : 1 / 2 ≤ ‖(x : E)‖ then h (collarDir ⟨x, hx⟩, collarTime ⟨x, hx⟩)
    else b (coreDouble ⟨x, (le_total _ _).resolve_left hx⟩)
  continuous_toFun := by
    refine continuous_dite_of_isClosed (p := fun x : Ball n => 1 / 2 ≤ ‖(x : E)‖)
      (q := fun x : Ball n => ‖(x : E)‖ ≤ 1 / 2)
      (isClosed_le continuous_const continuous_subtype_val.norm)
      (isClosed_le continuous_subtype_val.norm continuous_const) (fun x => le_total _ _)
      (fun x => h (collarDir x, collarTime x)) (fun x => b (coreDouble x))
      (h.continuous.comp (continuous_collarDir.prodMk continuous_collarTime))
      (b.continuous.comp continuous_coreDouble) fun x hx hx' => ?_
    obtain ⟨ht, hd⟩ := collar_core_agree x hx hx'
    change h (collarDir ⟨x, hx⟩, collarTime ⟨x, hx⟩) = b (coreDouble ⟨x, hx'⟩)
    rw [ht, h1, hd]

variable (b : C(Ball n, Y)) (h : C(ballSphere n × I, Y)) (h1 : ∀ z : ballSphere n, h (z, 1) = b z)

/-- On the collar, `collarMap` is `h (x / ‖x‖, 2 (1 - ‖x‖))`. -/
theorem collarMap_of_le (x : Ball n) (hx : 1 / 2 ≤ ‖(x : E)‖) :
    collarMap b h h1 x = h (collarDir ⟨x, hx⟩, collarTime ⟨x, hx⟩) :=
  dif_pos hx

/-- On the ball of radius `1/2`, `collarMap` is `b (2 x)`. -/
theorem collarMap_of_ge (x : Ball n) (hx : ‖(x : E)‖ ≤ 1 / 2) :
    collarMap b h h1 x = b (coreDouble ⟨x, hx⟩) := by
  by_cases hx' : 1 / 2 ≤ ‖(x : E)‖
  · obtain ⟨ht, hd⟩ := collar_core_agree x hx' hx
    rw [collarMap_of_le b h h1 x hx', ht, h1, hd]
  · exact dif_neg hx'

/-- The shrinking `(x, τ) ↦ (1 - τ/2) x` of the ball. -/
def shrink (p : Ball n × I) : Ball n :=
  ballSMul (1 - (p.2 : ℝ) / 2) p.1 (by have := p.2.2.2; linarith) (by
    have h1 := Ball.norm_le p.1
    have h2 := p.2.2.1
    have h4 := norm_nonneg (p.1 : E)
    nlinarith)

/-- The underlying vector of `shrink (x, τ)` is `(1 - τ/2) x`. -/
theorem coe_shrink (p : Ball n × I) : ((shrink p : Ball n) : E) = (1 - (p.2 : ℝ) / 2) • (p.1 : E) :=
  rfl

/-- `shrink` is continuous. -/
theorem continuous_shrink : Continuous (shrink (n := n)) :=
  Continuous.subtype_mk (((continuous_const.sub
    ((continuous_subtype_val.comp continuous_snd).div_const 2))).smul
      (continuous_subtype_val.comp continuous_fst)) _

/-- At time `0`, `shrink` is the identity. -/
theorem shrink_of_eq_zero (x : Ball n) (t : I) (ht : (t : ℝ) = 0) : shrink (x, t) = x :=
  Subtype.ext (by rw [coe_shrink, ht, zero_div, sub_zero, one_smul])

/-- The norm of `shrink (x, t)` is `(1 - t/2) ‖x‖`. -/
theorem norm_shrink (x : Ball n) (t : I) :
    ‖((shrink (x, t) : Ball n) : E)‖ = (1 - (t : ℝ) / 2) * ‖(x : E)‖ := by
  rw [coe_shrink, norm_smul, Real.norm_of_nonneg (by have := t.2.2; linarith)]

/-- The collar map at `x / 2` is `b x`. -/
theorem collarMap_shrink_one (k : Ball n) : collarMap b h h1 (shrink (k, 1)) = b k := by
  have hle : ‖((shrink (k, (1 : I)) : Ball n) : E)‖ ≤ 1 / 2 := by
    rw [norm_shrink, Set.Icc.coe_one]
    have := Ball.norm_le k
    linarith
  rw [collarMap_of_ge b h h1 _ hle]
  refine congrArg b (Subtype.ext ?_)
  rw [coe_coreDouble, coe_shrink, Set.Icc.coe_one, smul_smul]
  norm_num

/-- The collar map at `(1 - t/2) z`, for `z` on the sphere, is `h (z, t)`. -/
theorem collarMap_shrink_sphere (z : ballSphere n) (t : I) :
    collarMap b h h1 (shrink ((z : Ball n), t)) = h (z, t) := by
  have hz : ‖((z : Ball n) : E)‖ = 1 := z.2
  have hr : 0 < 1 - (t : ℝ) / 2 := by have := t.2.2; linarith
  have hnorm : ‖((shrink ((z : Ball n), t) : Ball n) : E)‖ = 1 - (t : ℝ) / 2 := by
    rw [norm_shrink, hz, mul_one]
  have hge : 1 / 2 ≤ ‖((shrink ((z : Ball n), t) : Ball n) : E)‖ := by
    rw [hnorm]; have := t.2.2; linarith
  have hT : collarTime ⟨shrink ((z : Ball n), t), hge⟩ = t :=
    Subtype.ext (by rw [coe_collarTime, hnorm]; ring)
  have hD : collarDir ⟨shrink ((z : Ball n), t), hge⟩ = z :=
    Subtype.ext (Subtype.ext (by
      rw [coe_collarDir, hnorm, coe_shrink, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]))
  rw [collarMap_of_le b h h1 _ hge, hT, hD]

/-- The time `τ / max(τ, 1 - ‖x‖)`, cut to the unit interval. At the corner `‖x‖ = 1`, `τ = 0` the
quotient is `0 / 0 = 0`. -/
def collarClock (p : Ball n × I) : I :=
  Set.projIcc 0 1 zero_le_one ((p.2 : ℝ) / max (p.2 : ℝ) (1 - ‖(p.1 : E)‖))

/-- `collarClock` is continuous away from the corner `‖x‖ = 1`, `τ = 0`. -/
theorem continuousAt_collarClock (p : Ball n × I) (hp : 0 < max (p.2 : ℝ) (1 - ‖(p.1 : E)‖)) :
    ContinuousAt (collarClock (n := n)) p := by
  refine continuous_projIcc.continuousAt.comp (ContinuousAt.div ?_ ?_ hp.ne')
  · exact (continuous_subtype_val.comp continuous_snd).continuousAt
  · exact ((continuous_subtype_val.comp continuous_snd).max (continuous_const.sub
      (continuous_subtype_val.comp continuous_fst).norm)).continuousAt

/-- `collarClock` is `0` at `τ = 0`. -/
theorem collarClock_zero (k : Ball n) : collarClock (k, (0 : I)) = 0 := by
  rw [collarClock, Set.Icc.coe_zero, zero_div]
  exact Set.projIcc_left _

/-- `collarClock` is `1` at `τ = 1`. -/
theorem collarClock_one (k : Ball n) : collarClock (k, (1 : I)) = 1 := by
  have hk0 := norm_nonneg (k : E)
  rw [collarClock, Set.Icc.coe_one, max_eq_left (by linarith), div_one]
  exact Set.projIcc_right _

/-- `collarClock` is `1` on the sphere at every time `t ≠ 0`. -/
theorem collarClock_sphere (z : ballSphere n) (t : I) (ht : (t : ℝ) ≠ 0) :
    collarClock ((z : Ball n), t) = 1 := by
  have hz : ‖((z : Ball n) : E)‖ = 1 := z.2
  rw [collarClock, hz, sub_self, max_eq_left t.2.1, div_self ht]
  exact Set.projIcc_right _

omit b h h1 in
/-- A homotopy relative to the sphere, run at the time `collarClock` on the shrunk ball, is
continuous: at the corner `‖x‖ = 1`, `τ = 0` the homotopy is constant in time. -/
theorem continuous_collarHomotopy {g₀ g₁ : C(Ball n, Y)} (K : g₀.HomotopyRel g₁ (ballSphere n)) :
    Continuous fun p : Ball n × I => K (collarClock p, shrink p) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hp : 0 < max (p.2 : ℝ) (1 - ‖(p.1 : E)‖)
  · exact K.continuous.continuousAt.comp
      ((continuousAt_collarClock p hp).prodMk continuous_shrink.continuousAt)
  · have hmax : max (p.2 : ℝ) (1 - ‖(p.1 : E)‖) ≤ 0 := not_lt.1 hp
    have hτ : (p.2 : ℝ) = 0 := le_antisymm ((le_max_left _ _).trans hmax) p.2.2.1
    have hx : p.1 ∈ ballSphere n :=
      le_antisymm (Ball.norm_le p.1) (by have := (le_max_right _ _).trans hmax; linarith)
    have hs : shrink p = p.1 := shrink_of_eq_zero p.1 p.2 hτ
    rw [ContinuousAt, tendsto_nhds]
    intro V hV hmem
    let K' : C(Ball n, C(I, Y)) := (K.toContinuousMap.comp ContinuousMap.prodSwap).curry
    have hU : IsOpen {x : Ball n | Set.MapsTo (K' x) Set.univ V} :=
      (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hV).preimage K'.continuous
    have hpU : shrink p ∈ {x : Ball n | Set.MapsTo (K' x) Set.univ V} := by
      intro t _
      change K (t, shrink p) ∈ V
      rw [hs, K.eq_fst t hx]
      rw [hs, K.eq_fst _ hx] at hmem
      exact hmem
    exact Filter.mem_of_superset ((hU.preimage continuous_shrink).mem_nhds hpU)
      fun q hq => hq (Set.mem_univ (collarClock q))

omit b h h1 in
/-- On the pair (closed ball, sphere), lifting up to homotopy gives lifting with a prescribed
homotopy on the sphere. -/
theorem Help.helpHomotopy_ball {f : C(X, Y)} (H : Help f (Ball n) (ballSphere n)) :
    HelpHomotopy f (Ball n) (ballSphere n) := by
  intro a b h h0 h1
  have hb' : ∀ z : ballSphere n, f (a z) = collarMap b h h1 z := fun z => by
    have e := collarMap_shrink_sphere b h h1 z 0
    rw [shrink_of_eq_zero _ _ Set.Icc.coe_zero] at e
    rw [e, h0]
  obtain ⟨c, hc, ⟨K⟩⟩ := H a (collarMap b h h1) hb'
  refine ⟨c, ⟨fun p => K (collarClock p, shrink p), continuous_collarHomotopy K⟩, hc,
    fun k => ?_, fun k => ?_, fun z t => ?_⟩
  · change K (collarClock (k, 0), shrink (k, 0)) = f (c k)
    rw [collarClock_zero, shrink_of_eq_zero _ _ Set.Icc.coe_zero]
    exact K.apply_zero k
  · change K (collarClock (k, 1), shrink (k, 1)) = b k
    rw [collarClock_one]
    exact (K.apply_one _).trans (collarMap_shrink_one b h h1 k)
  · change K (collarClock ((z : Ball n), t), shrink ((z : Ball n), t)) = h (z, t)
    by_cases ht0 : (t : ℝ) = 0
    · have ht : t = 0 := Subtype.ext ht0
      rw [shrink_of_eq_zero _ _ ht0, K.eq_fst _ z.2, ht, h0]
      exact congrArg f (hc z)
    · rw [collarClock_sphere z t ht0]
      exact (K.apply_one _).trans (collarMap_shrink_sphere b h h1 z t)

end WeakEquivalence

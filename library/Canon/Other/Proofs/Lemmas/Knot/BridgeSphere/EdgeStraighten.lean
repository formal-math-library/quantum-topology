import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.EdgeField

/-!
# Straightening an edge through both its ends

Radial lines are bent along the field of an edge. Along the bent lines near the edge the function
of the placed sphere never falls, it is constant away from the balls about the ends, and some line
of the edge avoids each ball.

## Main definitions

* `Canon.BridgeSphere.edgeCircle`: the directions of the placed edge at one radius.
* `Canon.BridgeSphere.IsEdgeStraightened`.

## Main results

* `Canon.BridgeSphere.exists_isEdgeStraightened`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The directions of the placed edge on the sphere of radius `a` about the origin. -/
def edgeCircle (φ : AmbientIsotopy) (A : Set E) (a : ℝ) : Set E :=
  {x | ‖x‖ = 1 ∧ ∃ z ∈ A, φ.toFun 1 z = a • x}

/-- A straightening `ψ` of the edge `A` for the function `F`, exact on the open set `O` and
monotone on `W` about it, both without knot: the lines of the edge circle at the radius `a` are in
`O` from `r₁` to `r₂`, and in `W` down to `l` and up to `u`, and in `O` unless their direction is
in `Kl`, resp. in `Ku`, neither of which holds the whole circle. -/
structure IsEdgeStraightened (M : Knot) (φ : AmbientIsotopy) (F : E → ℝ) (σ τ : E) (A : Set E)
    (ψ : AmbientIsotopy) (l r₁ a r₂ u : ℝ) (W O Kl Ku : Set E) : Prop where
  bounds : 0 < l ∧ l < ‖φ.toFun 1 σ‖ ∧ ‖φ.toFun 1 σ‖ < r₁ ∧ r₁ < a ∧ a < r₂ ∧
    r₂ < ‖φ.toFun 1 τ‖ ∧ ‖φ.toFun 1 τ‖ < u
  norm : ∀ x, ‖ψ.toFun 1 x‖ = ‖x‖
  anchor : ∀ x, ‖x‖ = a → ψ.toFun 1 x = x
  isOpen_W : IsOpen W
  isOpen_O : IsOpen O
  knot : ∀ y ∈ W, y ∉ φ.toFun 1 '' range M.curve
  mono : ∀ x, ‖x‖ = 1 → ∀ p ∈ Icc l u, ∀ q ∈ Icc l u, p ≤ q →
    (∀ r ∈ Icc p q, ψ.toFun 1 (r • x) ∈ W) → F (ψ.toFun 1 (p • x)) ≤ F (ψ.toFun 1 (q • x))
  exact : ∀ x, ‖x‖ = 1 → ∀ p ∈ Icc l u, ∀ q ∈ Icc l u, p ≤ q →
    (∀ r ∈ Icc p q, ψ.toFun 1 (r • x) ∈ O) → F (ψ.toFun 1 (p • x)) = F (ψ.toFun 1 (q • x))
  closed : IsClosed Kl ∧ IsClosed Ku
  proper : (edgeCircle φ A a \ Kl).Nonempty ∧ (edgeCircle φ A a \ Ku).Nonempty
  middle : ∀ x ∈ edgeCircle φ A a, ∀ r ∈ Icc r₁ r₂, ψ.toFun 1 (r • x) ∈ O ∩ W
  lower : ∀ x ∈ edgeCircle φ A a, ∀ r ∈ Icc l r₁,
    ψ.toFun 1 (r • x) ∈ W ∧ (x ∉ Kl → ψ.toFun 1 (r • x) ∈ O)
  upper : ∀ x ∈ edgeCircle φ A a, ∀ r ∈ Icc r₂ u,
    ψ.toFun 1 (r • x) ∈ W ∧ (x ∉ Ku → ψ.toFun 1 (r • x) ∈ O)

variable {M : Knot} {φ : AmbientIsotopy} {σ τ : E} {A : Set E} {o : ℝ} {w : E → E} {O : Set E}
  {ρ D l r₁ a r₂ u : ℝ} {ψ : AmbientIsotopy}

/-- A bent line is exact on an interval if it is in `O` there and is on the edge at one radius:
it stays on the edge. -/
lemma IsEdgeField.mem_edge
    (hf : IsEdgeField M φ (fun z => o * insideFun φ z) σ τ A w O ρ D l r₁ a r₂ u)
    (he : IsEdge (radialHeight φ) σ τ A) (ho : o ≠ 0) {c : ℝ → E} {p q : ℝ}
    (h₁ : ‖φ.toFun 1 σ‖ < p) (h₂ : q < ‖φ.toFun 1 τ‖)
    (hc : ∀ r ∈ Icc p q, ‖c r‖ = r ∧ HasDerivAt c (r⁻¹ • c r + w (c r)) r)
    (hO : ∀ r ∈ Icc p q, c r ∈ φ.toFun 1 '' A → c r ∈ O) {r₀ : ℝ} (hr₀ : r₀ ∈ Icc p q)
    (h0 : c r₀ ∈ φ.toFun 1 '' A) : ∀ r ∈ Icc p q, c r ∈ φ.toFun 1 '' A :=
  he.mem_of_follows ho h₁ h₂ (fun r hr => (hc r hr).1) (fun r hr => (hc r hr).2)
    (fun r hr hA => by
      filter_upwards [hf.isOpen.mem_nhds (hO r hr hA)] with y hy
      exact ⟨(hf.exact y hy).1, (hf.exact y hy).2.1⟩) hr₀ h0

/-- A bent line on the edge in the middle is on it all through the middle. -/
lemma IsEdgeField.middle_line
    (hf : IsEdgeField M φ (fun z => o * insideFun φ z) σ τ A w O ρ D l r₁ a r₂ u)
    (he : IsEdge (radialHeight φ) σ τ A) (ho : o ≠ 0) {c : ℝ → E}
    (hc : ∀ r ∈ Icc l u, ‖c r‖ = r ∧ HasDerivAt c (r⁻¹ • c r + w (c r)) r) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Icc r₁ r₂) (h0 : c r₀ ∈ φ.toFun 1 '' A) :
    ∀ r ∈ Icc r₁ r₂, c r ∈ φ.toFun 1 '' A ∧ c r ∈ O := by
  obtain ⟨-, h1, h2, -, -, h5, h6⟩ := hf.bounds
  have hlu : ∀ r ∈ Icc r₁ r₂, r ∈ Icc l u := fun r hr =>
    ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hO : ∀ r ∈ Icc r₁ r₂, c r ∈ φ.toFun 1 '' A → c r ∈ O := fun r hr hA => by
    obtain ⟨z, hz, e⟩ := hA
    rw [← e]
    exact hf.middle z hz (by rwa [e, (hc r (hlu r hr)).1])
  have hm := hf.mem_edge he ho h2 h5 (fun r hr => hc r (hlu r hr)) hO hr₀ h0
  exact fun r hr => ⟨hm r hr, hO r hr (hm r hr)⟩

/-- What the bent lines do in the shell `J` at one end `p` of the edge, whose inner radius is
`e`. -/
lemma IsEdgeField.end_lines
    (hf : IsEdgeField M φ (fun z => o * insideFun φ z) σ τ A w O ρ D l r₁ a r₂ u)
    (he : IsEdge (radialHeight φ) σ τ A) (ho : o ≠ 0) {p : E} {J : Set ℝ} {e : ℝ}
    (hJ : (J = Icc l r₁ ∧ e = r₁ ∧ p = σ) ∨ (J = Icc r₂ u ∧ e = r₂ ∧ p = τ)) {c : ℝ → E}
    (hc : ∀ r ∈ Icc l u, ‖c r‖ = r ∧ HasDerivAt c (r⁻¹ • c r + w (c r)) r) :
    (∀ z ∈ A, ‖φ.toFun 1 z‖ ∈ J → 5 * ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 p) →
      c ‖φ.toFun 1 z‖ = φ.toFun 1 z →
      c e ∈ φ.toFun 1 '' A ∧ 3 * ρ < dist (c e) (φ.toFun 1 p)) ∧
    (c e ∈ φ.toFun 1 '' A → ∀ r ∈ J, (c r ∈ O ∨ c r ∈ ball (φ.toFun 1 p) (4 * ρ)) ∧
      (3 * ρ < dist (c e) (φ.toFun 1 p) → c r ∈ O)) := by
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := hf.bounds
  obtain ⟨hD, hDρ⟩ := hf.radius
  have hJlu : ∀ r ∈ J, r ∈ Icc l u := by
    rcases hJ with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;> exact fun r hr =>
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have heJ : e ∈ J := by
    rcases hJ with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> constructor <;> linarith
  have hdrift := hf.drift c J (hJ.imp (·.1) (·.1)) fun r hr => hc r (hJlu r hr)
  have hthick : ∀ z ∈ closure A, ‖φ.toFun 1 z‖ ∈ J → ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 p) →
      ∀ y, dist y (φ.toFun 1 z) ≤ D → y ∈ O := fun z hz hzn hd => by
    rcases hJ with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
    · exact hf.thick z hz hd ((hf.far _).1 hzn.2)
    · exact hf.thick z hz ((hf.far _).2 hzn.1) hd
  refine ⟨fun z hz hzn hd hcz => ?_, fun hce r hr => ?_⟩
  · set v := ‖φ.toFun 1 z‖
    have hsub : Icc (min v e) (max v e) ⊆ J := by
      rcases hJ with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ <;>
        exact Icc_subset_Icc (le_min hzn.1 heJ.1) (max_le hzn.2 heJ.2)
    have hO : ∀ r ∈ Icc (min v e) (max v e), c r ∈ O := fun r hr =>
      hthick z (subset_closure hz) hzn (by linarith) _ (hcz ▸ hdrift r (hsub hr) v hzn)
    have hlo : ‖φ.toFun 1 σ‖ < v :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (he.of_mem hz).2.1
    have hhi : v < ‖φ.toFun 1 τ‖ :=
      lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (he.of_mem hz).2.2
    have heb : ‖φ.toFun 1 σ‖ < e ∧ e < ‖φ.toFun 1 τ‖ := by
      rcases hJ with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> constructor <;> linarith
    refine ⟨hf.mem_edge he ho (lt_min hlo heb.1) (max_lt hhi heb.2)
      (fun r hr => hc r (hJlu r (hsub hr))) (fun r hr _ => hO r hr)
      ⟨min_le_left _ _, le_max_left _ _⟩ ⟨z, hz, hcz.symm⟩ e
      ⟨min_le_right _ _, le_max_right _ _⟩, ?_⟩
    have := hdrift v hzn e heJ
    rw [hcz] at this
    linarith [dist_triangle (φ.toFun 1 z) (c e) (φ.toFun 1 p)]
  · obtain ⟨z, hz, hze⟩ := hce
    have hzn : ‖φ.toFun 1 z‖ ∈ J := by rwa [hze, (hc e (hJlu e heJ)).1]
    have hO : 3 * ρ < dist (c e) (φ.toFun 1 p) → c r ∈ O := fun h3' =>
      hthick z (subset_closure hz) hzn (by rw [hze]; linarith) _ (hze ▸ hdrift r hr e heJ)
    refine ⟨?_, hO⟩
    rcases lt_or_ge (3 * ρ) (dist (c e) (φ.toFun 1 p)) with h3' | h3'
    · exact Or.inl (hO h3')
    · refine Or.inr ?_
      rw [Metric.mem_ball]
      linarith [dist_triangle (c r) (c e) (φ.toFun 1 p), hdrift r hr e heJ]

/-- An edge free of the knot, with the height rising at both ends into the side where `o` times the
function of the placed sphere is positive, can be straightened through both. -/
theorem exists_isEdgeStraightened (h : IsPosition M φ) (he : IsEdge (radialHeight φ) σ τ A)
    (hσj : IsJoin (radialHeight φ) σ) (hτj : IsJoin (fun x => -radialHeight φ x) τ)
    (hfree : ∀ t, M.curve t ∉ closure A) (ho : o ≠ 0)
    (hσp : 0 < fderiv ℝ (fun z => o * insideFun φ z) (φ.toFun 1 σ) (φ.toFun 1 σ))
    (hτp : 0 < fderiv ℝ (fun z => o * insideFun φ z) (φ.toFun 1 τ) (φ.toFun 1 τ))
    {a : ℝ} (ha1 : ‖φ.toFun 1 σ‖ < a) (ha2 : a < ‖φ.toFun 1 τ‖) :
    ∃ ψ l r₁ r₂ u W O Kl Ku,
      IsEdgeStraightened M φ (fun z => o * insideFun φ z) σ τ A ψ l r₁ a r₂ u W O Kl Ku := by
  obtain ⟨w, O, ρ, D, l, r₁, r₂, u, hf⟩ :=
    exists_isEdgeField h he hσj hτj hfree ho rfl hσp hτp ha1 ha2
  set F : E → ℝ := fun z => o * insideFun φ z
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_insideFun φ)
  obtain ⟨hl, h1, h2, h3, h4, h5, h6⟩ := hf.bounds
  obtain ⟨ψ, hψn, hψa, hψ⟩ := exists_radialFlow hf.smooth hf.perp hl
    (show l ≤ a by linarith) (show a ≤ u by linarith)
  have hc : ∀ x : E, ‖x‖ = 1 → ∀ r ∈ Icc l u, ‖ψ.toFun 1 (r • x)‖ = r ∧
      HasDerivAt (fun r => ψ.toFun 1 (r • x))
        (r⁻¹ • ψ.toFun 1 (r • x) + w (ψ.toFun 1 (r • x))) r := fun x hx r hr =>
    ⟨by rw [hψn, norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (hl.trans_le hr.1)],
      hψ x hx r hr⟩
  have hanchor : ∀ x : E, ‖x‖ = 1 → ψ.toFun 1 (a • x) = a • x := fun x hx =>
    hψa 1 _ (by rw [norm_smul, hx, mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)])
  have hrate : ∀ x : E, ‖x‖ = 1 → ∀ r ∈ Icc l u, HasDerivAt (fun r => F (ψ.toFun 1 (r • x)))
      (fderiv ℝ F (ψ.toFun 1 (r • x))
        (‖ψ.toFun 1 (r • x)‖⁻¹ • ψ.toFun 1 (r • x) + w (ψ.toFun 1 (r • x)))) r :=
    fun x hx r hr => by
      refine ((hF.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r
        (hc x hx r hr).2).congr_deriv ?_
      rw [(hc x hx r hr).1]
  have hcirc : ∀ x ∈ edgeCircle φ A a, ∀ r ∈ Icc r₁ r₂,
      ψ.toFun 1 (r • x) ∈ φ.toFun 1 '' A ∧ ψ.toFun 1 (r • x) ∈ O := fun x hx => by
    obtain ⟨hx1, z, hz, hze⟩ := hx
    exact hf.middle_line he ho (hc x hx1) ⟨h3.le, h4.le⟩
      ⟨z, hz, hze.trans (hanchor x hx1).symm⟩
  have hproper : ∀ {p : E} {J : Set ℝ} {e : ℝ},
      (J = Icc l r₁ ∧ e = r₁ ∧ p = σ) ∨ (J = Icc r₂ u ∧ e = r₂ ∧ p = τ) → ∀ z ∈ A,
      ‖φ.toFun 1 z‖ ∈ J → 5 * ρ ≤ dist (φ.toFun 1 z) (φ.toFun 1 p) →
      ∃ x ∈ edgeCircle φ A a, 3 * ρ < dist (ψ.toFun 1 (e • x)) (φ.toFun 1 p) := by
    intro p J e hJ z hz hzn hd
    set v := ‖φ.toFun 1 z‖
    have hv : 0 < v := norm_pos_iff.2 (h.ne_zero z (he.of_mem hz).1)
    set x := v⁻¹ • ψ.invFun 1 (φ.toFun 1 z)
    have hx : ‖x‖ = 1 := by
      have : ‖ψ.invFun 1 (φ.toFun 1 z)‖ = v := by rw [← hψn 1, ψ.right_inv]
      simp [x, norm_smul, this, abs_of_pos hv, hv.ne']
    obtain ⟨hmem, hfar⟩ := (hf.end_lines he ho hJ (hc x hx)).1 z hz hzn hd
      (show ψ.toFun 1 (v • x) = _ by simp [x, smul_smul, hv.ne', ψ.right_inv])
    have heI : e ∈ Icc r₁ r₂ := by
      rcases hJ with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ <;> constructor <;> linarith
    obtain ⟨y, hy, hye⟩ := (hf.middle_line he ho (hc x hx) heI hmem a ⟨h3.le, h4.le⟩).1
    exact ⟨x, ⟨hx, y, hy, hye.trans (hanchor x hx)⟩, hfar⟩
  have hcont : ∀ r : ℝ, Continuous fun x : E => ψ.toFun 1 (r • x) := fun r =>
    (ψ.smooth_at 1).continuous.comp (continuous_id.const_smul r)
  refine ⟨ψ, l, r₁, r₂, u, O ∪ (ball (φ.toFun 1 σ) (4 * ρ) ∪ ball (φ.toFun 1 τ) (4 * ρ)), O,
    {x | dist (ψ.toFun 1 (r₁ • x)) (φ.toFun 1 σ) ≤ 3 * ρ},
    {x | dist (ψ.toFun 1 (r₂ • x)) (φ.toFun 1 τ) ≤ 3 * ρ}, hf.bounds, fun x => hψn 1 x,
    fun x hx => hψa 1 x hx, hf.isOpen.union (isOpen_ball.union isOpen_ball), hf.isOpen, ?_,
    fun x hx p hp q hq hpq hW => ?_, fun x hx p hp q hq hpq hO => ?_,
    ⟨isClosed_le ((hcont r₁).dist continuous_const) continuous_const,
      isClosed_le ((hcont r₂).dist continuous_const) continuous_const⟩, ⟨?_, ?_⟩,
    fun x hx r hr => ⟨(hcirc x hx r hr).2, Or.inl (hcirc x hx r hr).2⟩, fun x hx r hr => ?_,
    fun x hx r hr => ?_⟩
  · rintro y (hy | hy | hy)
    · exact (hf.exact y hy).2.2
    · exact (hf.balls y (Or.inl (ball_subset_closedBall hy))).2
    · exact (hf.balls y (Or.inr (ball_subset_closedBall hy))).2
  · refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p q)
      (fun r hr => (hrate x hx r ⟨hp.1.trans hr.1, hr.2.trans hq.2⟩).continuousAt.continuousWithinAt)
      (fun r hr => (hrate x hx r ⟨hp.1.trans (interior_subset hr).1,
        (interior_subset hr).2.trans hq.2⟩).hasDerivWithinAt) (fun r hr => ?_)
      (left_mem_Icc.2 hpq) (right_mem_Icc.2 hpq) hpq
    rcases hW r (interior_subset hr) with h7 | h7 | h7
    · obtain ⟨hw, hne, -⟩ := hf.exact _ h7
      have := fderiv_add_crossingField (F := F) (y := ψ.toFun 1 (r • x)) 1 (Or.inr hne)
      rw [one_smul, ← hw] at this
      rw [this, sub_self, zero_mul]
    · exact hf.rate _ (hf.balls _ (Or.inl (ball_subset_closedBall h7))).1.le
    · exact hf.rate _ (hf.balls _ (Or.inr (ball_subset_closedBall h7))).1.le
  · refine (constant_of_has_deriv_right_zero
      (fun r hr => (hrate x hx r ⟨hp.1.trans hr.1, hr.2.trans hq.2⟩).continuousAt.continuousWithinAt)
      (fun r hr => ?_) q (right_mem_Icc.2 hpq)).symm
    obtain ⟨hw, hne, -⟩ := hf.exact _ (hO r (Ico_subset_Icc_self hr))
    have h7 := fderiv_add_crossingField (F := F) (y := ψ.toFun 1 (r • x)) 1 (Or.inr hne)
    rw [one_smul, ← hw, sub_self, zero_mul] at h7
    have := (hrate x hx r ⟨hp.1.trans hr.1, hr.2.le.trans hq.2⟩).hasDerivWithinAt (s := Ici r)
    rwa [h7] at this
  · obtain ⟨z, hz, hzn, hd⟩ := hf.others.1
    obtain ⟨x, hx, hfar⟩ := hproper (Or.inl ⟨rfl, rfl, rfl⟩) z hz
      ⟨by linarith [lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (he.of_mem hz).2.1], hzn.le⟩ hd
    exact ⟨x, hx, fun hK => hfar.not_ge hK⟩
  · obtain ⟨z, hz, hzn, hd⟩ := hf.others.2
    obtain ⟨x, hx, hfar⟩ := hproper (Or.inr ⟨rfl, rfl, rfl⟩) z hz
      ⟨hzn.le, by linarith [lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (he.of_mem hz).2.2]⟩ hd
    exact ⟨x, hx, fun hK => hfar.not_ge hK⟩
  · obtain ⟨h7, h8⟩ := (hf.end_lines he ho (Or.inl ⟨rfl, rfl, rfl⟩) (hc x hx.1)).2
      (hcirc x hx r₁ ⟨le_rfl, by linarith⟩).1 r hr
    exact ⟨h7.imp_right Or.inl, fun hK => h8 (not_le.1 hK)⟩
  · obtain ⟨h7, h8⟩ := (hf.end_lines he ho (Or.inr ⟨rfl, rfl, rfl⟩) (hc x hx.1)).2
      (hcirc x hx r₂ ⟨by linarith, le_rfl⟩).1 r hr
    exact ⟨h7.imp_right Or.inr, fun hK => h8 (not_le.1 hK)⟩

end Canon.BridgeSphere

end

/-
The loops at a finger are the meridians of the two charts which it joins.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.SimplyConnectedFour.Position.FingerCommute
import Canon.Lemmas.SimplyConnectedFour.Position.FingerTip
import Canon.Lemmas.SimplyConnectedFour.Position.PlaneRemoval
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The classes of the loops at a finger

In the chart along a finger from the chart `fA` of `A` to the chart `fB` of `B`, the loop round
`x = y = 0` at the corner is the unit circle of `fA`, carried along a path `δ`.  The circle of
`fB`, carried back along the track of the drag and then along `δ`, is a power of the square round
`x = 1, z = 0`: round its end the finger stays in the second chart off `B`, where loops commute,
and a small circle there is a loop of the half space `x > 0` off that plane, whose group is cyclic.

## Main results

* `SimplyConnectedFour.Finger.mem_zpowers_squareLoop`: the half space off the plane.
* `SimplyConnectedFour.Finger.exists_classes`: the two classes.
-/

open Set Function Filter Topology unitInterval
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

section Squares

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Paths which come from paths with the same ends in a simply connected space are homotopic. -/
theorem homotopic_of_simplyConnected [SimplyConnectedSpace X] (f : C(X, Y)) {x y : X}
    (p q : Path x y) {a b : Y} (P Q : Path a b) (hP : ∀ t, P t = f (p t))
    (hQ : ∀ t, Q t = f (q t)) : P.Homotopic Q := by
  obtain ⟨F⟩ := (SimplyConnectedSpace.paths_homotopic p q).map f
  have ha : a = f x := by rw [← P.source, hP, p.source]
  have hb : b = f y := by rw [← P.target, hP, p.target]
  rw [show P = (p.map f.continuous).cast ha hb from Path.ext (funext hP),
    show Q = (q.map f.continuous).cast ha hb from Path.ext (funext hQ)]
  exact ⟨F.pathCast ha hb⟩

/-- A free homotopy of loops carries the first class to the second along the track of the base
point. -/
theorem transport_eq_of_square (F : C(I × I, Y)) {a b : Y} (δ : Path a b) (p : Path a a)
    (q : Path b b) (hδ : ∀ s, δ s = F (s, 0)) (hδ' : ∀ s, δ s = F (s, 1))
    (hp : ∀ t, p t = F (0, t)) (hq : ∀ t, q t = F (1, t)) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath δ
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) := by
  let pr : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩
  let G : C(ℝ × ℝ, Y) := F.comp (pr.prodMap pr)
  have hG : ∀ s t : I, G ((s : ℝ), (t : ℝ)) = F (s, t) := fun s t => by simp [G, pr, projIcc_val]
  let bot : (t : I) → Path ((0 : ℝ), (t : ℝ)) (1, (t : ℝ)) := fun t =>
    ⟨⟨fun s => ((s : ℝ), (t : ℝ)), by fun_prop⟩, rfl, rfl⟩
  let side : (s : I) → Path ((s : ℝ), (0 : ℝ)) ((s : ℝ), 1) := fun s =>
    ⟨⟨fun t => ((s : ℝ), (t : ℝ)), by fun_prop⟩, rfl, rfl⟩
  have h : (p.trans δ).Homotopic (δ.trans q) := by
    refine homotopic_of_simplyConnected G ((side 0).trans (bot 1)) ((bot 0).trans (side 1)) _ _
      (fun u => ?_) fun u => ?_ <;>
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · first | exact (hp _).trans (hG _ _).symm | exact (hδ _).trans (hG _ _).symm
      · first | exact (hδ' _).trans (hG _ _).symm | exact (hq _).trans (hG _ _).symm
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply]
  show (Path.Homotopic.Quotient.mk δ.symm).trans
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk δ)) =
      Path.Homotopic.Quotient.mk q
  rw [← Path.Homotopic.Quotient.mk_trans p δ, Path.Homotopic.Quotient.eq.2 h,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- The change of base point, as a loop. -/
theorem transport_eq_mk {a b : Y} (p : Path a b) (l : Path a a) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.symm.trans (l.trans p))) := by
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans]

/-- Where loops commute the change of base point does not depend on the path. -/
theorem transport_eq_of_commute {a b : Y} (h : ∀ g g' : FundamentalGroup Y a, g * g' = g' * g)
    (p p' : Path a b) (g : FundamentalGroup Y a) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p g =
      FundamentalGroup.fundamentalGroupMulEquivOfPath p' g := by
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath p'.symm).injective
  rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply,
    ← FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, h, ← mul_assoc,
    inv_mul_cancel, one_mul]

/-- Equal values carry an equation of transported loops along. -/
theorem transport_congr_fun {Z : Type*} [TopologicalSpace Z] {Z' : Type*} [TopologicalSpace Z']
    {g : C(Z, Y)} {g' : C(Z', Y)} {z₀ z₁ : Z} {z' : Z'} {p : Path z₀ z₁} {l : Path z₀ z₀}
    {m : Path z₁ z₁} {m' : Path z' z'} {a : Y} {p' : Path a (g' z')} {l' : Path a a}
    (hp : ∀ t, g (p t) = p' t) (hl : ∀ t, g (l t) = l' t) (hm : ∀ t, g (m t) = g' (m' t))
    (h : FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map g.continuous)
        (FundamentalGroup.map g z₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) =
      FundamentalGroup.map g z₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m))) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath p'
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l')) =
      FundamentalGroup.map g' z' (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m')) := by
  have key : ∀ {a₁ b₁ a₂ b₂ : Y} (P : Path a₁ b₁) (L : Path a₁ a₁) (N : Path b₁ b₁)
      (P' : Path a₂ b₂) (L' : Path a₂ a₂) (N' : Path b₂ b₂), (∀ t, P t = P' t) →
      (∀ t, L t = L' t) → (∀ t, N t = N' t) →
      FundamentalGroup.fundamentalGroupMulEquivOfPath P
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk N) →
      FundamentalGroup.fundamentalGroupMulEquivOfPath P'
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk L')) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk N') := by
    intro a₁ b₁ a₂ b₂ P L N P' L' N' h1 h2 h3 hh
    obtain rfl : a₁ = a₂ := by rw [← P.source, h1, P'.source]
    obtain rfl : b₁ = b₂ := by rw [← P.target, h1, P'.target]
    obtain rfl : P = P' := Path.ext (funext h1)
    obtain rfl : L = L' := Path.ext (funext h2)
    obtain rfl : N = N' := Path.ext (funext h3)
    exact hh
  exact key (p.map g.continuous) (l.map g.continuous) (m.map g.continuous) p' l'
    (m'.map g'.continuous) hp hl hm h

omit [TopologicalSpace Y] in
/-- Two concatenations with equal values. -/
theorem apply_trans_congr {Z Z' : Type*} [TopologicalSpace Z] [TopologicalSpace Z'] {g : Z → Y}
    {g' : Z' → Y} {a b c : Z} {a' b' c' : Z'} {p : Path a b} {q : Path b c} (p' : Path a' b')
    (q' : Path b' c') (hp : ∀ t, g (p t) = g' (p' t)) (hq : ∀ t, g (q t) = g' (q' t)) (t : I) :
    g ((p.trans q) t) = g' ((p'.trans q') t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [hp _, hq _]

end Squares

namespace Finger

/-- The half space `x > 0` off the plane `x = 1, z = 0`. -/
def sideSpace : Set (ℂ × ℂ) := {q | 0 < q.1.re ∧ q ∉ plane}

theorem sideSpace_subset : sideSpace ⊆ offPlanes fun _ _ => 1 := fun q hq =>
  ⟨fun h => by simpa [h] using hq.1, fun hz hx => hq.2 ⟨hz, hx⟩⟩

theorem square_mem_sideSpace (t : ℝ) : square 5 5 (edgeU t) (edgeV t) ∈ sideSpace := by
  have hu : 0 ≤ edgeU t := le_max_left _ _
  refine ⟨?_, fun h => (isProfile_one.square_mem (by norm_num) (Or.inl rfl) t).2 h.1 h.2⟩
  show 0 < 1 / 2 + edgeU t * (5 - 1 / 2)
  positivity

/-- The corner, in the half space. -/
def sideCorner : sideSpace := ⟨pt (1 / 2) 0 1 5, by norm_num [pt], fun h => by
  have := h.1
  norm_num [pt] at this⟩

/-- The square in the half space. -/
def squareLoop : Path sideCorner sideCorner where
  toFun t := ⟨square 5 5 (edgeU t) (edgeV t), square_mem_sideSpace t⟩
  continuous_toFun := (continuous_subtype_val.comp meridianSnd.continuous).subtype_mk _
  source' := Subtype.ext <| by norm_num [sideCorner, square, pt, edgeU, edgeV]
  target' := Subtype.ext <| by norm_num [sideCorner, square, pt, edgeU, edgeV]

/-- Where the sides of the square are. -/
theorem edge_intervals (t : ℝ) :
    (0 ≤ t → t ≤ 1 / 4 → edgeV t = 0) ∧ (1 / 4 ≤ t → t ≤ 1 / 2 → edgeU t = 1) ∧
      (1 / 2 ≤ t → t ≤ 3 / 4 → edgeV t = 1) ∧ (3 / 4 ≤ t → edgeU t = 0) := by
  refine ⟨fun _ h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩
  · exact max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans (by linarith)))
  · rw [edgeU, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  · rw [edgeV, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
  · exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))

/-- **The half space off the plane has the powers of the square as its loops.** -/
theorem mem_zpowers_squareLoop (g : FundamentalGroup sideSpace sideCorner) :
    g ∈ Subgroup.zpowers
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk squareLoop)) := by
  set S₀ := {q : ℂ × ℂ | q.1 = 0 → q.2 ∉ (univ : Set ℂ)}
  have hS₀ : ∀ q, q ∈ S₀ ↔ q.1 ≠ 0 := fun q =>
    ⟨fun h h0 => h h0 (mem_univ _), fun h h0 => absurd h0 h⟩
  -- polar coordinates in `(x, z)`
  let φ : C(S₀, sideSpace) := ⟨fun q => ⟨(⟨Real.exp q.1.1.im, q.1.2.re⟩, ⟨q.1.1.re, q.1.2.im⟩),
      Real.exp_pos _, fun h => (hS₀ q).1 q.2 (Complex.ext h.1 ((Real.exp_eq_one_iff _).1 h.2))⟩,
    ((continuous_mk (by fun_prop) (by fun_prop)).prodMk
      (continuous_mk (by fun_prop) (by fun_prop))).subtype_mk _⟩
  let ψ : C(sideSpace, S₀) := ⟨fun q =>
      ⟨(⟨q.1.2.re, Real.log q.1.1.re⟩, ⟨q.1.1.im, q.1.2.im⟩), (hS₀ _).2 fun h => q.2.2
        ⟨congrArg Complex.re h,
          Real.eq_one_of_pos_of_log_eq_zero q.2.1 (congrArg Complex.im h)⟩⟩,
    ((continuous_mk (by fun_prop) (Continuous.log (by fun_prop) fun q => q.2.1.ne')).prodMk
      (continuous_mk (by fun_prop) (by fun_prop))).subtype_mk _⟩
  have hφψ : ∀ q, φ (ψ q) = q := fun q => Subtype.ext <| by
    refine Prod.ext (Complex.ext ?_ rfl) (Complex.ext rfl rfl)
    exact Real.exp_log q.2.1
  let a₀ : S₀ := ⟨(1, 0), (hS₀ _).2 one_ne_zero⟩
  let μ : Path a₀ a₀ :=
    { toFun := fun t => ⟨(Complex.exp (2 * π * (t : ℝ) * Complex.I), 0),
        (hS₀ _).2 (Complex.exp_ne_zero _)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [a₀])
      target' := Subtype.ext (by simp [a₀, Complex.exp_two_pi_mul_I]) }
  have hgen := (PlaneChart.forall_mem_zpowers_model (E := ℂ) isClosed_univ a₀ rfl).2 μ fun t => rfl
  -- the circle slides onto the square
  let F : C(I × I, sideSpace) :=
    ⟨fun p => ⟨(⟨(1 - (p.1 : ℝ)) * Real.exp (Real.sin (2 * π * p.2)) +
          (p.1 : ℝ) * (1 / 2 + edgeU p.2 * (5 - 1 / 2)), 0⟩,
        ⟨(1 - (p.1 : ℝ)) * Real.cos (2 * π * p.2) + (p.1 : ℝ) * (1 - 2 * edgeV p.2),
          (p.1 : ℝ) * 5⟩), by
      obtain ⟨⟨s, hs0, hs1⟩, ⟨t, ht0, ht1⟩⟩ := p
      have hu : 0 ≤ edgeU t := le_max_left _ _
      have hexp := Real.exp_pos (Real.sin (2 * π * t))
      have hπ := Real.pi_pos
      have hx : (1 : ℝ) / 2 ≤ 1 / 2 + edgeU t * (5 - 1 / 2) :=
        le_add_of_nonneg_right (mul_nonneg hu (by norm_num))
      refine ⟨?_, fun ⟨hz, hx1⟩ => ?_⟩
      · show 0 < (1 - s) * _ + s * _
        rcases hs1.lt_or_eq with h | h
        · nlinarith [mul_pos (sub_pos.2 h) hexp]
        · subst h
          show 0 < (1 - (1 : ℝ)) * _ + 1 * (1 / 2 + edgeU t * (5 - 1 / 2))
          linarith
      · change (1 - s) * Real.cos (2 * π * t) + s * (1 - 2 * edgeV t) = 0 at hz
        change (1 - s) * Real.exp (Real.sin (2 * π * t)) + s * _ = 1 at hx1
        rcases hs0.lt_or_eq with hs | hs
        swap
        · subst hs
          simp only [sub_zero, one_mul, zero_mul, add_zero, Real.exp_eq_one_iff] at hz hx1
          have := Real.sin_sq_add_cos_sq (2 * π * t)
          simp [hz, hx1] at this
        obtain ⟨e1, e2, e3, e4⟩ := edge_intervals t
        have h1s : 0 ≤ 1 - s := sub_nonneg.2 hs1
        rcases le_total t (1 / 4) with h | h
        · have hc : 0 ≤ Real.cos (2 * π * t) :=
            Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
          rw [e1 ht0 h] at hz
          nlinarith [mul_nonneg h1s hc]
        rcases le_total t (1 / 2) with h' | h'
        · have hc : 1 ≤ Real.exp (Real.sin (2 * π * t)) := Real.one_le_exp
            (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
          rw [e2 h h'] at hx1
          nlinarith [mul_nonneg h1s (sub_nonneg.2 hc)]
        rcases le_total t (3 / 4) with h'' | h''
        · have hc : Real.cos (2 * π * t) ≤ 0 :=
            Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
          rw [e3 h' h''] at hz
          nlinarith [mul_nonneg h1s (neg_nonneg.2 hc)]
        · have hc : Real.exp (Real.sin (2 * π * t)) ≤ 1 := by
            refine Real.exp_le_one_iff.2 ?_
            rw [← Real.sin_sub_two_pi]
            exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith) (by nlinarith)
          rw [e4 h''] at hx1
          nlinarith [mul_nonneg h1s (sub_nonneg.2 hc)]⟩,
      by
        refine Continuous.subtype_mk ?_ _
        simp only [edgeU, edgeV]
        exact (continuous_mk (by fun_prop) (by fun_prop)).prodMk
          (continuous_mk (by fun_prop) (by fun_prop))⟩
  have hF0 : ∀ t, φ (μ t) = F (0, t) := fun t => by
    have h : (Complex.exp (2 * π * (t : ℝ) * Complex.I)).im = Real.sin (2 * π * t) ∧
        (Complex.exp (2 * π * (t : ℝ) * Complex.I)).re = Real.cos (2 * π * t) := by
      rw [show (2 * π * (t : ℝ) * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
      exact ⟨Complex.exp_ofReal_mul_I_im _, Complex.exp_ofReal_mul_I_re _⟩
    refine Subtype.ext ?_
    simp [φ, μ, F, h.1, h.2]
  let δ : Path (φ a₀) sideCorner :=
    { toFun := fun s => F (s, 0)
      continuous_toFun := F.continuous.comp (by fun_prop)
      source' := by rw [← hF0, μ.source]
      target' := Subtype.ext <| by norm_num [F, sideCorner, pt, edgeU, edgeV] }
  have hsq : FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.map φ a₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk squareLoop) := by
    refine transport_eq_of_square F δ (μ.map φ.continuous) squareLoop (fun s => rfl)
      (fun s => ?_) (fun t => hF0 t) fun t => Subtype.ext ?_
    · show F (s, 0) = F (s, 1)
      refine Subtype.ext ?_
      norm_num [F, edgeU, edgeV]
    · simp [F, squareLoop, square, pt]
  obtain ⟨g₁, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).surjective g
  obtain ⟨g₀, rfl⟩ : ∃ g₀, FundamentalGroup.map φ a₀ g₀ = g₁ := by
    induction g₁ using Quotient.inductionOn with
    | _ l =>
      have ha : ψ (φ a₀) = a₀ := Subtype.ext <| Prod.ext
        (Complex.ext rfl (Real.log_exp _)) rfl
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((l.map ψ.continuous).cast ha.symm ha.symm)), ?_⟩
      exact congrArg (fun p => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
        (Path.ext (funext fun t => hφψ (l t)))
  obtain ⟨n, rfl⟩ := hgen g₀
  exact ⟨n, by simp only [map_zpow, hsq]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] {A B : Set M}
  {fA fB : ℂ × ℂ → M}

omit [T2Space M] in
/-- Loops commute in the second chart off the surface. -/
theorem commute_image_offAxis {q : ℂ × ℂ → M} (hq : IsEmbedding q) (x : q '' {z | z.1 ≠ 0})
    (g g' : FundamentalGroup (q '' {z : ℂ × ℂ | z.1 ≠ 0}) x) : g * g' = g' * g := by
  let h := hq.homeomorphImage {z : ℂ × ℂ | z.1 ≠ 0}
  refine FundamentalGroup.mul_comm_of_leftInverse ⟨h.symm, h.symm.continuous⟩ ⟨h, h.continuous⟩
    (fun y => h.apply_symm_apply y) ?_ g g'
  exact FundamentalGroup.mul_comm_of_malcev
    (fun a b c => ⟨(a.1.1 * b.1.1⁻¹ * c.1.1, a.1.2 - b.1.2 + c.1.2),
      mul_ne_zero (mul_ne_zero a.2 (inv_ne_zero b.2)) c.2⟩)
    (by
      refine Continuous.subtype_mk ?_ _
      refine Continuous.prodMk (Continuous.mul (Continuous.mul (by fun_prop)
        (Continuous.inv₀ (by fun_prop) fun t => t.2.1.2)) (by fun_prop)) (by fun_prop))
    (fun a b => Subtype.ext (by simp [mul_assoc, inv_mul_cancel₀ b.2]))
    (fun b c => Subtype.ext (by simp [mul_inv_cancel₀ b.2])) _

omit [T2Space M] in
/-- **The circle of the first chart at the corner.**  Where the chart along the finger is that
chart in product coordinates, its loop at the corner is the unit circle, carried in along the
radius and then out to the corner. -/
theorem exists_corner_path (hfA : IsPlaneChart A B fA) {G : ℂ × ℂ → ℂ × ℂ} {a b c : ℝ → ℝ}
    {u : ℂ} {e : ℂ × ℂ → M} (hGc : Continuous G) (ha : StrictMono a) (hb : StrictMono b)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hc0 : c 0 = 0)
    (hGprod : ∀ p, p.1.re < 1 / 2 → G p = (⟨a p.1.re, b p.1.im⟩, u * ⟨c p.2.re, c p.2.im⟩))
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀4 : r₀ ≤ 1 / 4)
    (hsmall : ∀ z : ℂ, ‖z‖ ≤ r₀ → e (z, 0) = fA (G (z, 0)))
    (f : C(offPlanes fun _ _ => 1, ↥(A ∪ B)ᶜ)) (hf : ∀ q, (f q : M) = e q)
    (y₀ : sideSpace) (hy₀ : (y₀ : ℂ × ℂ) = ((r₀ : ℂ), 0))
    {pA : ↥(A ∪ B)ᶜ} (hpA : (pA : M) = fA (1, 0)) (cA : Path pA pA)
    (hcA : ∀ t, (cA t : M) = fA (Complex.exp (2 * π * (t : ℝ) * Complex.I), 0)) :
    ∃ (δ₂ : Path pA ((f.comp (ContinuousMap.inclusion sideSpace_subset)) y₀))
      (σ₁ : Path y₀ sideCorner),
      (∀ s : I, (δ₂ s : M) = fA (((1 - (s : ℝ)) + (s : ℝ) * a r₀ : ℝ), 0)) ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath
          (δ₂.trans (σ₁.map (f.comp (ContinuousMap.inclusion sideSpace_subset)).continuous))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cA)) =
        FundamentalGroup.map f _ (FundamentalGroup.map
          (ContinuousMap.inclusion isProfile_one.offBox_subset) ⟨_, corner_mem⟩
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk meridianFst))) := by
  have hfAC : ∀ z : ℂ × ℂ, z.1 ≠ 0 → fA z ∈ (A ∪ B)ᶜ := fun z hz h =>
    h.elim (fun h => hz ((hfA.mem_iff z).1 h)) (hfA.notMem z)
  have hAc : Continuous fA := hfA.isOpenEmbedding.continuous
  let ι : C(sideSpace, ↥(A ∪ B)ᶜ) := f.comp (ContinuousMap.inclusion sideSpace_subset)
  obtain ⟨y₀, hy₀m⟩ := y₀
  obtain rfl : y₀ = ((r₀ : ℂ), 0) := hy₀
  have hline : ∀ s : I, ((((1 - (s : ℝ)) * r₀ + s * (1 / 2) : ℝ) : ℂ),
      (⟨(s : ℝ), (s : ℝ) * 5⟩ : ℂ)) ∈ sideSpace := fun ⟨s, hs0, hs1⟩ => by
    have hx : 0 < (1 - s) * r₀ + s * (1 / 2) ∧ (1 - s) * r₀ + s * (1 / 2) ≤ 1 / 2 := by
      rcases hs0.lt_or_eq with h | h
      · constructor <;> nlinarith
      · subst h
        constructor <;> linarith
    refine ⟨by simpa using hx.1, fun h => ?_⟩
    have h2 : ((1 - s) * r₀ + s * (1 / 2) : ℝ) = 1 := h.2
    linarith [hx.2]
  let σ₁ : Path (⟨((r₀ : ℂ), 0), hy₀m⟩ : sideSpace) sideCorner :=
    { toFun := fun s => ⟨_, hline s⟩
      continuous_toFun :=
        ((Complex.continuous_ofReal.comp (by fun_prop)).prodMk
          (continuous_mk (by fun_prop) (by fun_prop))).subtype_mk _
      source' := Subtype.ext <| by simp [Complex.ext_iff]
      target' := Subtype.ext <| by simp [sideCorner, pt, Complex.ext_iff] }
  let circ : ℝ → ℂ := fun t => Complex.exp (2 * π * t * Complex.I)
  have hcirc : ∀ t, circ t ≠ 0 := fun t => Complex.exp_ne_zero _
  have hcn : ∀ t, ‖circ t‖ = 1 := fun t => by
    simp only [circ, show (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  let v : ℝ → ℂ := fun t => ⟨a (r₀ * (circ t).re), b (r₀ * (circ t).im)⟩
  have hGv : ∀ t, G ((r₀ : ℂ) * circ t, 0) = (v t, 0) := fun t => by
    have hre : ((r₀ : ℂ) * circ t).re < 1 / 2 := by
      refine ((Complex.re_le_norm _).trans ?_).trans_lt (b := r₀) (by linarith)
      simp [hcn, abs_of_pos hr₀]
    rw [hGprod _ hre]
    simp [v, hc0, Complex.ext_iff]
  have hvc : Continuous v := by
    have : v = fun t => (G ((r₀ : ℂ) * circ t, 0)).1 := funext fun t => by simp [hGv]
    rw [this]
    fun_prop
  have hseg : ∀ s t : I, (1 - (s : ℝ)) • circ t + (s : ℝ) • v t ≠ 0 := by
    intro ⟨s, hs0, hs1⟩ t h
    rcases hs0.lt_or_eq with hs | hs
    swap
    · simp [← hs, hcirc] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp [v] at hre him
    have hsign : ∀ (m : ℝ → ℝ) (x : ℝ), StrictMono m → m 0 = 0 →
        (1 - s) * x + s * m (r₀ * x) = 0 → x = 0 := fun m x hm hm0 hx => by
      rcases lt_trichotomy x 0 with hx' | hx' | hx'
      · nlinarith [hm (show r₀ * x < 0 by nlinarith),
          mul_nonneg (sub_nonneg.2 hs1) (neg_nonneg.2 hx'.le)]
      · exact hx'
      · nlinarith [hm (show 0 < r₀ * x by positivity), mul_nonneg (sub_nonneg.2 hs1) hx'.le]
    exact hcirc t (Complex.ext (hsign a _ ha ha0 hre) (hsign b _ hb hb0 him))
  have hcv : ∀ t, fA (v t, 0) = e ((r₀ : ℂ) * circ t, 0) := fun t => by
    rw [← hGv, hsmall]
    simp [hcn, abs_of_pos hr₀]
  have hc1 : circ 1 = circ 0 := by simp [circ, Complex.exp_two_pi_mul_I]
  have hc0' : circ 0 = 1 := by simp [circ]
  let F₂ : C(I × I, ↥(A ∪ B)ᶜ) := ⟨fun p => ⟨fA ((1 - (p.1 : ℝ)) • circ p.2 + (p.1 : ℝ) • v p.2, 0),
      hfAC _ (hseg p.1 p.2)⟩, by
    refine Continuous.subtype_mk (hAc.comp ?_) _
    fun_prop⟩
  let δ₂ : Path pA (ι ⟨_, hy₀m⟩) :=
    { toFun := fun s => F₂ (s, 0)
      continuous_toFun := F₂.continuous.comp (by fun_prop)
      source' := Subtype.ext <| by simp [F₂, hpA, hc0']
      target' := Subtype.ext <| by
        have := hcv 0
        simp only [hc0', mul_one] at this
        simp [F₂, ι, hf, ContinuousMap.inclusion, ← this] }
  have hrad : ∀ p : I × I, ((((1 - (p.1 : ℝ)) * r₀ + p.1 * (1 / 2) : ℝ) : ℂ) * circ p.2,
      (⟨(p.1 : ℝ), (p.1 : ℝ) * 5⟩ : ℂ)) ∈ offPlanes fun _ _ => 1 := fun ⟨s, t⟩ => by
    have hx := (hline s).1
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt (by simpa using hx)))
      (hcirc t), fun hz h1 => ?_⟩
    have hs : (s : ℝ) = 0 := hz
    have hn := Complex.re_le_norm ((((1 - (s : ℝ)) * r₀ + s * (1 / 2) : ℝ) : ℂ) * circ t)
    rw [norm_mul, hcn, mul_one, Complex.norm_real, Real.norm_eq_abs, h1, hs] at hn
    simp [abs_of_pos hr₀] at hn
    linarith
  let F₁ : C(I × I, ↥(A ∪ B)ᶜ) := f.comp ⟨fun p => ⟨_, hrad p⟩, by
    refine Continuous.subtype_mk ?_ _
    exact ((Complex.continuous_ofReal.comp (by fun_prop)).mul (by fun_prop)).prodMk
      (continuous_mk (by fun_prop) (by fun_prop))⟩
  let m₀ : Path (ι ⟨_, hy₀m⟩) (ι ⟨_, hy₀m⟩) :=
    { toFun := fun t => F₁ (0, t)
      continuous_toFun := F₁.continuous.comp (by fun_prop)
      source' := Subtype.ext <| by
        simp [F₁, ι, hf, ContinuousMap.inclusion, hc0', show (⟨0, 0⟩ : ℂ) = 0 from rfl]
      target' := Subtype.ext <| by
        simp [F₁, ι, hf, ContinuousMap.inclusion, hc1, hc0',
          show (⟨0, 0⟩ : ℂ) = 0 from rfl] }
  refine ⟨δ₂, σ₁, fun s => ?_, ?_⟩
  · simp [δ₂, F₂, v, hc0', hb0]
    congr 2
  · refine (FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _).trans ((congrArg _
      (transport_eq_of_square F₂ δ₂ cA m₀ (fun s => rfl) (fun s => Subtype.ext ?_)
        (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_))).trans ?_)
    rotate_right
    · refine transport_eq_of_square F₁ (σ₁.map ι.continuous) m₀
        ((meridianFst.map (ContinuousMap.inclusion isProfile_one.offBox_subset).continuous).map
          f.continuous) (fun s => Subtype.ext ?_) (fun s => Subtype.ext ?_) (fun t => rfl)
        fun t => Subtype.ext ?_
      · show (ι (σ₁ s) : M) = _
        simp [F₁, σ₁, ι, hf, ContinuousMap.inclusion, hc0']
      · show (ι (σ₁ s) : M) = _
        simp [F₁, σ₁, ι, hf, ContinuousMap.inclusion, hc1, hc0']
      · show (f (ContinuousMap.inclusion isProfile_one.offBox_subset (meridianFst t)) : M) = _
        simp [F₁, hf, meridianFst, ContinuousMap.inclusion, circ]
    · simp [δ₂, F₂, v, hc1]
    · simp [F₂, hcA, circ]
    · simp [m₀, F₁, F₂, hf, hcv, show (⟨0, 0⟩ : ℂ) = 0 from rfl]

omit [T2Space M] in
/-- **The circle of the second chart at the end of the finger.**  Carried along a path in that
chart to a point of the axis it is a loop of the half space. -/
theorem exists_end_class (hfB : IsPlaneChart B A fB) {e : ℂ × ℂ → M}
    (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' ∞ e) (hinj : Injective e)
    (heB : ∀ p, e p ∈ B ↔ p ∈ plane) {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo 0 1)
    (hlate : ∀ x ∈ Icc x₁ (1 : ℝ), e ((x : ℂ), 0) ∈ range fB)
    (f : C(offPlanes fun _ _ => 1, ↥(A ∪ B)ᶜ)) (hf : ∀ q, (f q : M) = e q)
    (s₁ : sideSpace) (hs₁ : (s₁ : ℂ × ℂ) = ((x₁ : ℂ), 0))
    {pB : ↥(A ∪ B)ᶜ} (hpB : (pB : M) = fB (1, 0)) (cB : Path pB pB)
    (hcB : ∀ t, (cB t : M) = fB (Complex.exp (2 * π * (t : ℝ) * Complex.I), 0))
    (PC : Path pB ((f.comp (ContinuousMap.inclusion sideSpace_subset)) s₁))
    (hPC' : ∀ s, (PC s : M) ∈ range fB) :
    ∃ g : FundamentalGroup sideSpace s₁,
      FundamentalGroup.fundamentalGroupMulEquivOfPath PC
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cB)) =
        FundamentalGroup.map (f.comp (ContinuousMap.inclusion sideSpace_subset)) s₁ g := by
  let ι : C(sideSpace, ↥(A ∪ B)ᶜ) := f.comp (ContinuousMap.inclusion sideSpace_subset)
  obtain ⟨s₁, hs₁m⟩ := s₁
  obtain rfl : s₁ = ((x₁ : ℂ), 0) := hs₁
  let s₁ : sideSpace := ⟨((x₁ : ℂ), 0), hs₁m⟩
  let circ : ℝ → ℂ := fun t => Complex.exp (2 * π * t * Complex.I)
  have hcirc : ∀ t, circ t ≠ 0 := fun t => Complex.exp_ne_zero _
  have hcn : ∀ t, ‖circ t‖ = 1 := fun t => by
    simp only [circ, show (2 * π * t * Complex.I : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hc1 : circ 1 = circ 0 := by simp [circ, Complex.exp_two_pi_mul_I]
  have hc0' : circ 0 = 1 := by simp [circ]
  -- the end of the arc, in the second chart off `B`
  have hBmem : ∀ {y}, y ∈ range fB → y ∉ B → y ∈ fB '' {z | z.1 ≠ 0} := by
    rintro _ ⟨z, rfl⟩ h
    exact ⟨z, fun h0 => h ((hfB.mem_iff z).2 h0), rfl⟩
  have hWsub : fB '' {z | z.1 ≠ 0} ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    exact fun h => h.elim (hfB.notMem z) fun h => hz ((hfB.mem_iff z).1 h)
  let κ : C(fB '' {z | z.1 ≠ 0}, ↥(A ∪ B)ᶜ) := ContinuousMap.inclusion hWsub
  have hlateW : ∀ x ∈ Icc x₁ (1 : ℝ), x ≠ 1 → e ((x : ℂ), 0) ∈ fB '' {z | z.1 ≠ 0} :=
    fun x hx hne => hBmem (hlate x hx) fun h => hne ((heB _).1 h).2
  let w₁ : fB '' {z : ℂ × ℂ | z.1 ≠ 0} :=
    ⟨e ((x₁ : ℂ), 0), hlateW x₁ ⟨le_rfl, hx₁.2.le⟩ hx₁.2.ne⟩
  let wB : fB '' {z : ℂ × ℂ | z.1 ≠ 0} := ⟨fB (1, 0), (1, 0), one_ne_zero, rfl⟩
  let Pα : Path wB w₁ :=
    { toFun := fun s => ⟨PC s, hBmem (hPC' s) fun h => (PC s).2 (Or.inr h)⟩
      continuous_toFun := (continuous_subtype_val.comp PC.continuous).subtype_mk _
      source' := Subtype.ext <| by simp [wB, hpB]
      target' := Subtype.ext <| by
        show (PC 1 : M) = _
        rw [PC.target]
        exact hf _ }
  -- a small circle at the end
  obtain ⟨z₁, hz₁⟩ : e (((1 : ℝ) : ℂ), 0) ∈ range fB := hlate 1 ⟨hx₁.2.le, le_rfl⟩
  have hz₁0 : z₁.1 = 0 :=
    (hfB.mem_iff z₁).1 (hz₁ ▸ (heB _).2 ⟨by simp, by simp⟩)
  set Ω : Set (ℂ × ℂ) := fB ⁻¹' (e '' {p | 0 < p.1.re})
  have hΩ : IsOpen Ω := ((he.isLocalHomeomorph.isOpenMap _
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_fst))).preimage
      hfB.isOpenEmbedding.continuous)
  obtain ⟨η, hη, hηΩ⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds (x := z₁)
    ⟨(((1 : ℝ) : ℂ), 0), by simp, hz₁.symm⟩)
  have hball : ∀ z : ℂ × ℂ, ‖z.1‖ < η → ‖z.2 - z₁.2‖ < η → z ∈ Ω := fun z h1 h2 => hηΩ <| by
    rw [Metric.mem_ball, dist_eq_norm, Prod.norm_def]
    exact max_lt (by simpa [hz₁0] using h1) h2
  let inv : M → ℂ × ℂ := invFunOn e univ
  have hinv : ∀ z ∈ Ω, z.1 ≠ 0 → inv (fB z) ∈ sideSpace ∧ e (inv (fB z)) = fB z := by
    rintro z ⟨p, hp, hpz⟩ hz
    rw [show inv (fB z) = p from hpz ▸ invFunOn_apply hinj p]
    exact ⟨⟨hp, fun h => hz ((hfB.mem_iff z).1 (hpz ▸ (heB p).2 h))⟩, hpz⟩
  have hinvc : ∀ z ∈ Ω, ContinuousAt (fun z => inv (fB z)) z := fun z ⟨p, _, hpz⟩ =>
    ContinuousAt.comp (g := inv) (hpz ▸ (contMDiffAt_invFunOn he hinj p).continuousAt)
      hfB.isOpenEmbedding.continuous.continuousAt
  -- a point of the arc in that ball
  obtain ⟨x₂, hx₂, z₂, hz₂, hz₂'⟩ : ∃ x₂ ∈ Ico x₁ 1, ∃ z₂ : ℂ × ℂ,
      (‖z₂.1‖ < η ∧ ‖z₂.2 - z₁.2‖ < η) ∧ fB z₂ = e ((x₂ : ℂ), 0) := by
    have hc : Continuous fun x : ℝ => e ((x : ℂ), 0) :=
      he.contMDiff.continuous.comp (by fun_prop)
    have ho : IsOpen (fB '' {z | ‖z.1‖ < η ∧ ‖z.2 - z₁.2‖ < η}) :=
      hfB.isOpenEmbedding.isOpenMap _ ((isOpen_lt (f := fun z : ℂ × ℂ => ‖z.1‖) (by fun_prop)
        continuous_const).inter (isOpen_lt (f := fun z : ℂ × ℂ => ‖z.2 - z₁.2‖) (by fun_prop)
          continuous_const))
    have hmem : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Ico x₁ 1 ∧
        e ((x : ℂ), 0) ∈ fB '' {z | ‖z.1‖ < η ∧ ‖z.2 - z₁.2‖ < η} := by
      refine Filter.Eventually.and (p := fun x => x ∈ Ico x₁ 1)
        (mem_of_superset (Ioo_mem_nhdsLT hx₁.2) Ioo_subset_Ico_self) ?_
      exact nhdsWithin_le_nhds ((ho.preimage hc).mem_nhds
        ⟨z₁, ⟨by simpa [hz₁0] using hη, by simpa using hη⟩, hz₁⟩)
    obtain ⟨x, hx, z, hz, hze⟩ := hmem.exists
    exact ⟨x, hx, z, hz, hze⟩
  have hz₂0 : z₂.1 ≠ 0 := fun h =>
    hx₂.2.ne ((heB _).1 (hz₂' ▸ (hfB.mem_iff z₂).2 h)).2
  set ε := η / 2
  have hε : 0 < ε := by positivity
  -- in logarithmic coordinates the punctured ball is convex
  have hlog : ∀ s : I, ‖Complex.exp ((1 - (s : ℝ)) • (Real.log ε : ℂ) +
      (s : ℝ) • Complex.log z₂.1)‖ < η ∧ ‖(s : ℝ) • (z₂.2 - z₁.2)‖ < η := fun ⟨s, hs0, hs1⟩ => by
    constructor
    · rw [Complex.norm_exp, ← Real.exp_log hη, Real.exp_lt_exp]
      have h1 : Real.log ε < Real.log η := Real.log_lt_log hε (half_lt_self hη)
      have h2 : Real.log ‖z₂.1‖ < Real.log η := Real.log_lt_log (norm_pos_iff.2 hz₂0) hz₂.1
      simp only [Complex.add_re, Complex.smul_re, Complex.ofReal_re, Complex.log_re, smul_eq_mul]
      rcases hs0.lt_or_eq with h | h
      · nlinarith
      · subst h
        linarith
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt hz₂.2
  let pos : I → ℂ × ℂ := fun s => (Complex.exp ((1 - (s : ℝ)) • (Real.log ε : ℂ) +
      (s : ℝ) • Complex.log z₂.1), z₁.2 + (s : ℝ) • (z₂.2 - z₁.2))
  have hposΩ : ∀ s, pos s ∈ Ω := fun s =>
    hball _ (hlog s).1 (by simpa [pos] using (hlog s).2)
  let wq : fB '' {z : ℂ × ℂ | z.1 ≠ 0} := ⟨fB ((ε : ℂ), z₁.2), _, by simpa using hε.ne', rfl⟩
  let w₂ : fB '' {z : ℂ × ℂ | z.1 ≠ 0} :=
    ⟨e ((x₂ : ℂ), 0), hlateW x₂ ⟨hx₂.1, hx₂.2.le⟩ hx₂.2.ne⟩
  let Q : Path wq w₂ :=
    { toFun := fun s => ⟨fB (pos s), _, Complex.exp_ne_zero _, rfl⟩
      continuous_toFun := (hfB.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext <| by
        simp [pos, wq, ← Complex.ofReal_exp, Real.exp_log hε]
      target' := Subtype.ext <| by
        simp [pos, w₂, ← hz₂', Complex.exp_log hz₂0] }
  have hqΩ : ((ε : ℂ), z₁.2) ∈ Ω := hball _
    (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]; exact half_lt_self hη)
    (by simpa using hη)
  have hq0 : ((ε : ℂ)) ≠ 0 := by simpa using hε.ne'
  let sq : sideSpace := ⟨inv (fB ((ε : ℂ), z₁.2)), (hinv _ hqΩ hq0).1⟩
  have hside : ∀ x : ℝ, 0 < x → x ≠ 1 → (((x : ℂ), 0) : ℂ × ℂ) ∈ sideSpace := fun x hx hne =>
    ⟨by simpa using hx, fun h => hne (by simpa using h.2)⟩
  let s₂ : sideSpace := ⟨((x₂ : ℂ), 0), hside x₂ (hx₁.1.trans_le hx₂.1) hx₂.2.ne⟩
  let Q' : Path sq s₂ :=
    { toFun := fun s => ⟨inv (fB (pos s)), (hinv _ (hposΩ s) (Complex.exp_ne_zero _)).1⟩
      continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun s =>
        ContinuousAt.comp (g := fun z => inv (fB z)) (hinvc _ (hposΩ s))
          (by fun_prop : Continuous pos).continuousAt) _
      source' := Subtype.ext <| by simp [pos, sq, ← Complex.ofReal_exp, Real.exp_log hε]
      target' := Subtype.ext <| hinj <| by
        rw [(hinv _ (hposΩ 1) (Complex.exp_ne_zero _)).2]
        simp [pos, s₂, ← hz₂', Complex.exp_log hz₂0] }
  have hback : ∀ s : I, (1 - (s : ℝ)) * x₂ + s * x₁ ∈ Icc x₁ 1 ∧
      (1 - (s : ℝ)) * x₂ + s * x₁ < 1 := fun ⟨s, hs0, hs1⟩ => by
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith [hx₂.1, hx₂.2, hx₁.2]
  let L : Path w₂ w₁ :=
    { toFun := fun s => ⟨e ((((1 - (s : ℝ)) * x₂ + s * x₁ : ℝ) : ℂ), 0),
        hlateW _ (hback s).1 (hback s).2.ne⟩
      continuous_toFun := (he.contMDiff.continuous.comp (by fun_prop)).subtype_mk _
      source' := Subtype.ext <| by simp [w₂]
      target' := Subtype.ext <| by simp [w₁] }
  let L' : Path s₂ s₁ :=
    { toFun := fun s => ⟨((((1 - (s : ℝ)) * x₂ + s * x₁ : ℝ) : ℂ), 0),
        hside _ (hx₁.1.trans_le (hback s).1.1) (hback s).2.ne⟩
      continuous_toFun := (by fun_prop : Continuous fun s : I =>
        (((((1 - (s : ℝ)) * x₂ + s * x₁ : ℝ) : ℂ), 0) : ℂ × ℂ)).subtype_mk _
      source' := Subtype.ext <| by simp [s₂]
      target' := Subtype.ext <| by simp [s₁] }
  -- the circles
  have hbig : ∀ p : I × I, (((1 - (p.1 : ℝ)) + p.1 * ε : ℝ) : ℂ) * circ p.2 ≠ 0 := fun ⟨s, t⟩ => by
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt ?_)) (hcirc t)
    rcases s.2.2.lt_or_eq with h | h
    · nlinarith [s.2.1]
    · simp [show (s : ℝ) = 1 from h, hε]
  let FB : C(I × I, fB '' {z : ℂ × ℂ | z.1 ≠ 0}) :=
    ⟨fun p => ⟨fB ((((1 - (p.1 : ℝ)) + p.1 * ε : ℝ) : ℂ) * circ p.2, (p.1 : ℝ) • z₁.2), _,
      hbig p, rfl⟩, (hfB.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  let cW : Path wB wB :=
    { toFun := fun t => FB (0, t)
      continuous_toFun := FB.continuous.comp (by fun_prop)
      source' := Subtype.ext <| by simp [FB, wB, hc0']
      target' := Subtype.ext <| by simp [FB, wB, hc1, hc0'] }
  let d : Path wB wq :=
    { toFun := fun s => FB (s, 0)
      continuous_toFun := FB.continuous.comp (by fun_prop)
      source' := Subtype.ext <| by simp [FB, wB, hc0']
      target' := Subtype.ext <| by simp [FB, wq, hc0'] }
  let cε : Path wq wq :=
    { toFun := fun t => FB (1, t)
      continuous_toFun := FB.continuous.comp (by fun_prop)
      source' := Subtype.ext <| by simp [FB, wq, hc0']
      target' := Subtype.ext <| by simp [FB, wq, hc1, hc0'] }
  have hεΩ : ∀ t : I, (((ε : ℂ) * circ t, z₁.2) : ℂ × ℂ) ∈ Ω := fun t => hball _
    (by rw [norm_mul, hcn, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
        exact half_lt_self hη) (by simpa using hη)
  let cε' : Path sq sq :=
    { toFun := fun t => ⟨inv (fB ((ε : ℂ) * circ t, z₁.2)),
        (hinv _ (hεΩ t) (mul_ne_zero hq0 (hcirc t))).1⟩
      continuous_toFun := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun t =>
        ContinuousAt.comp (g := fun z => inv (fB z))
          (f := fun t : I => (((ε : ℂ) * circ t, z₁.2) : ℂ × ℂ)) (hinvc _ (hεΩ t))
          (by fun_prop)) _
      source' := Subtype.ext <| by simp [sq, hc0']
      target' := Subtype.ext <| by simp [sq, hc1, hc0'] }
  let mW : Path w₁ w₁ := (Q.trans L).symm.trans (cε.trans (Q.trans L))
  have hcW : FundamentalGroup.fundamentalGroupMulEquivOfPath Pα
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cW)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk mW) := by
    rw [transport_eq_of_commute (commute_image_offAxis hfB.isOpenEmbedding.isEmbedding wB) Pα
      (d.trans (Q.trans L)), FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      transport_eq_of_square FB d cW cε (fun s => rfl)
        (fun s => Subtype.ext (by simp [d, FB, hc1])) (fun t => rfl) (fun t => rfl),
      transport_eq_mk]
  let m' : Path s₁ s₁ := (Q'.trans L').symm.trans (cε'.trans (Q'.trans L'))
  -- the same paths in the half space
  have hQ : ∀ t, κ ((Q.trans L) t) = ι ((Q'.trans L') t) := apply_trans_congr _ _
    (fun t => Subtype.ext <| by
      simp [κ, ι, Q, Q', hf, ContinuousMap.inclusion, (hinv _ (hposΩ t) (Complex.exp_ne_zero _)).2])
    fun t => Subtype.ext <| by simp [κ, ι, L, L', hf, ContinuousMap.inclusion]
  have hm : ∀ t, κ (mW t) = ι (m' t) := apply_trans_congr _ _ (fun t => hQ _)
    (apply_trans_congr _ _ (fun t => Subtype.ext <| by
      simp [κ, ι, cε, cε', FB, hf, ContinuousMap.inclusion,
        (hinv _ (hεΩ t) (mul_ne_zero hq0 (hcirc t))).2]) hQ)
  have hPC : FundamentalGroup.fundamentalGroupMulEquivOfPath PC
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cB)) =
      FundamentalGroup.map ι s₁ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m')) := by
    have := congrArg (FundamentalGroup.map κ w₁) hcW
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath] at this
    refine transport_congr_fun (fun t => rfl) (fun t => Subtype.ext ?_) hm this
    simp [κ, cW, FB, hcB, circ, ContinuousMap.inclusion]
  exact ⟨_, hPC⟩

/-- **The classes at the finger.**  The chart is that of `exists_tipChart`. -/
theorem exists_classes (hfA : IsPlaneChart A B fA) (hfB : IsPlaneChart B A fB)
    {Φ Ξ : ℝ → M ≃ₘ⟮I', I'⟯ M} (hΦ : Manifold.IsSupportedIn (A ∪ B)ᶜ Φ)
    (hΞ : Manifold.IsSupportedIn (range fB) Ξ) {G : ℂ × ℂ → ℂ × ℂ} {a b c : ℝ → ℝ} {u : ℂ}
    {e : ℂ × ℂ → M} (he : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I' ∞ e) (hinj : Injective e)
    (heq : ∀ p, e p = (Ξ 1).symm (Φ 1 (fA (G p)))) (hGc : Continuous G)
    (heB : ∀ p, e p ∈ B ↔ p ∈ plane)
    (ha : StrictMono a) (hb : StrictMono b) (ha0 : a 0 = 0) (ha1 : a 1 = 1) (hb0 : b 0 = 0)
    (hc0 : c 0 = 0) (hGax : ∀ x : ℝ, G ((x : ℂ), 0) = ((a x : ℂ), 0))
    (hGprod : ∀ p, p.1.re < 1 / 2 → G p = (⟨a p.1.re, b p.1.im⟩, u * ⟨c p.2.re, c p.2.im⟩))
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioo 0 1)
    (hearly : ∀ r ∈ Icc 0 r₁, ∀ t, Ξ t (Φ 1 (fA ((r : ℂ), 0))) = Φ 1 (fA ((r : ℂ), 0)))
    (hlate : ∀ r ∈ Icc r₁ 1, Φ 1 (fA ((r : ℂ), 0)) ∈ range fB)
    (f : C(offPlanes fun _ _ => 1, ↥(A ∪ B)ᶜ)) (hf : ∀ q, (f q : M) = e q)
    {pA pB : ↥(A ∪ B)ᶜ} (hpA : (pA : M) = fA (1, 0)) (hpB : (pB : M) = fB (1, 0))
    (γ : Path pA pB) (hend : Φ 1 pA = pB)
    (hγ : ((hΦ.track pA).cast rfl (Subtype.ext hend.symm)).Homotopic γ)
    (cA : Path pA pA)
    (hcA : ∀ t, (cA t : M) = fA (Complex.exp (2 * π * (t : ℝ) * Complex.I), 0))
    (cB : Path pB pB)
    (hcB : ∀ t, (cB t : M) = fB (Complex.exp (2 * π * (t : ℝ) * Complex.I), 0)) :
    ∃ δ : Path pA (f ⟨_, isProfile_one.offBox_subset corner_mem⟩),
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cA)) =
        FundamentalGroup.map f _ (FundamentalGroup.map
          (ContinuousMap.inclusion isProfile_one.offBox_subset) ⟨_, corner_mem⟩
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk meridianFst))) ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath (γ.symm.trans δ)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk cB)) ∈
        Subgroup.zpowers (FundamentalGroup.map f _ (FundamentalGroup.map
          (ContinuousMap.inclusion isProfile_one.offBox_subset) ⟨_, corner_mem⟩
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk meridianSnd)))) := by
  have hAinj := hfA.isOpenEmbedding.injective
  have hBinj := hfB.isOpenEmbedding.injective
  have hfAC : ∀ z : ℂ × ℂ, z.1 ≠ 0 → fA z ∈ (A ∪ B)ᶜ := fun z hz h =>
    h.elim (fun h => hz ((hfA.mem_iff z).1 h)) (hfA.notMem z)
  have hAc : Continuous fA := hfA.isOpenEmbedding.continuous
  -- near `A` nothing moves
  obtain ⟨K₁, hK₁, hK₁O, hfix₁⟩ := hΦ.2.2
  obtain ⟨K₂, hK₂, hK₂O, hfix₂⟩ := hΞ.2.2
  set N : Set M := (K₁ ∪ K₂)ᶜ
  have hN : IsOpen N := (hK₁.union hK₂).isClosed.isOpen_compl
  have h0N : fA 0 ∈ N := by
    have hA0 : fA 0 ∈ A := (hfA.mem_iff 0).2 rfl
    rintro (h | h)
    · exact hK₁O h (Or.inl hA0)
    · obtain ⟨z, hz⟩ := hK₂O h
      exact hfB.notMem z (hz ▸ hA0)
  have hNΦ : ∀ t, ∀ y ∈ N, Φ t y = y := fun t y hy => hfix₁ t y fun h => hy (Or.inl h)
  have hNe : ∀ p, fA (G p) ∈ N → e p = fA (G p) := fun p hp => by
    rw [heq, hNΦ 1 _ hp]
    conv_lhs => rw [← hfix₂ 1 (fA (G p)) fun h => hp (Or.inr h)]
    exact (Ξ 1).symm_apply_apply _
  have hG0 : G 0 = 0 := by simpa [ha0, Prod.mk_zero_zero] using hGax 0
  obtain ⟨ρ, hρ, hρN⟩ := Metric.mem_nhds_iff.1 ((hN.preimage (hAc.comp hGc)).mem_nhds
    (show (0 : ℂ × ℂ) ∈ (fun p => fA (G p)) ⁻¹' N by simpa [hG0] using h0N))
  -- the arc
  have hac : Continuous a := by
    have : a = fun x : ℝ => (G ((x : ℂ), 0)).1.re := funext fun x => by simp [hGax]
    rw [this]
    fun_prop
  have hpos : ∀ {x}, 0 < x → 0 < a x := fun hx => ha0 ▸ ha hx
  obtain ⟨x₁, hx₁, hax₁⟩ : ∃ x₁ ∈ Ioo (0 : ℝ) 1, a x₁ = r₁ :=
    intermediate_value_Ioo zero_le_one hac.continuousOn (by rwa [ha0, ha1])
  have heα : ∀ x : ℝ, e ((x : ℂ), 0) = (Ξ 1).symm (Φ 1 (fA ((a x : ℂ), 0))) := fun x => by
    rw [heq, hGax]
  have heα' : ∀ x ∈ Icc (0 : ℝ) x₁, e ((x : ℂ), 0) = Φ 1 (fA ((a x : ℂ), 0)) := fun x hx => by
    rw [heα]
    conv_lhs => rw [← hearly (a x) ⟨ha0 ▸ ha.monotone hx.1, hax₁ ▸ ha.monotone hx.2⟩ 1]
    exact (Ξ 1).symm_apply_apply _
  set r₀ := min (min (ρ / 2) (1 / 4)) x₁
  have hr₀ : 0 < r₀ := lt_min (lt_min (by linarith) (by norm_num)) hx₁.1
  have hr₀x : r₀ ≤ x₁ := min_le_right _ _
  have hr₀4 : r₀ ≤ 1 / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀ρ : r₀ < ρ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (by linarith)
  have hsmall : ∀ z : ℂ, ‖z‖ ≤ r₀ → fA (G (z, 0)) ∈ N := fun z hz => hρN (by
    simpa [Prod.norm_def, hρ] using hz.trans_lt hr₀ρ)
  let ι : C(sideSpace, ↥(A ∪ B)ᶜ) := f.comp (ContinuousMap.inclusion sideSpace_subset)
  let y₀ : sideSpace := ⟨((r₀ : ℂ), 0), by simpa using hr₀, fun h => by
    have h2 : (r₀ : ℝ) = 1 := h.2
    linarith⟩
  obtain ⟨δ₂, σ₁, hδ₂, hfst⟩ := exists_corner_path hfA hGc ha hb ha0 hb0 hc0 hGprod hr₀ hr₀4
    (fun z hz => hNe _ (hsmall z hz)) f hf y₀ rfl hpA cA hcA
  refine ⟨δ₂.trans (σ₁.map ι.continuous), hfst, ?_⟩
  have hkB : ∀ y ∈ range fB, (Ξ 1).symm y ∈ range fB := fun y hy => by
    by_contra h
    have h' := hΞ.eq_of_notMem 1 h
    rw [(Ξ 1).apply_symm_apply] at h'
    exact h (h' ▸ hy)
  have hside : ∀ x : ℝ, 0 < x → x ≠ 1 → (((x : ℂ), 0) : ℂ × ℂ) ∈ sideSpace := fun x hx hne =>
    ⟨by simpa using hx, fun h => hne (by simpa using h.2)⟩
  let s₁ : sideSpace := ⟨((x₁ : ℂ), 0), hside x₁ hx₁.1 hx₁.2.ne⟩
  let σ₀ : Path s₁ y₀ :=
    { toFun := fun s => ⟨((((1 - (s : ℝ)) * x₁ + s * r₀ : ℝ) : ℂ), 0), hside _
        (by rcases s.2.2.lt_or_eq with h | h
            · nlinarith [s.2.1, hx₁.1]
            · simp [show (s : ℝ) = 1 from h, hr₀])
        (by nlinarith [s.2.1, s.2.2, hx₁.2, hr₀x])⟩
      continuous_toFun := (by fun_prop : Continuous fun s : I =>
        (((((1 - (s : ℝ)) * x₁ + s * r₀ : ℝ) : ℂ), 0) : ℂ × ℂ)).subtype_mk _
      source' := Subtype.ext <| by simp [s₁]
      target' := Subtype.ext <| by simp [y₀] }
  -- back along the track is the arc
  have harc : ∀ s : I, r₁ ≤ 1 - (s : ℝ) * (1 - r₁) ∧ 1 - (s : ℝ) * (1 - r₁) ≤ 1 := fun s => by
    constructor <;> nlinarith [hr₁.2, s.2.1, s.2.2]
  let PC : Path pB (ι s₁) :=
    { toFun := fun s => ⟨Φ 1 (fA (((1 - (s : ℝ) * (1 - r₁) : ℝ) : ℂ), 0)),
        hΦ.mem 1 (hfAC _ (Complex.ofReal_ne_zero.2 (hr₁.1.trans_le (harc s).1).ne'))⟩
      continuous_toFun := ((Φ 1).continuous.comp (hAc.comp (by fun_prop))).subtype_mk _
      source' := Subtype.ext <| by simp [← hend, hpA]
      target' := Subtype.ext <| by
        simp [ι, s₁, hf, ContinuousMap.inclusion, heα' x₁ ⟨hx₁.1.le, le_rfl⟩, hax₁] }
  have hw : ∀ p : ℝ × ℝ, 0 < max (a r₀) p.2 := fun p => (hpos hr₀).trans_le (le_max_left _ _)
  let F : C(ℝ × ℝ, ↥(A ∪ B)ᶜ) := ⟨fun p => ⟨Φ p.1 (fA ((max (a r₀) p.2 : ℝ), 0)),
      hΦ.mem p.1 (hfAC _ (by simpa using (hw p).ne'))⟩,
    (hΦ.1.continuous.comp (continuous_fst.prodMk (hAc.comp (by fun_prop)))).subtype_mk _⟩
  have hA1 : a r₀ ≤ 1 := (ha.monotone (hr₀x.trans hx₁.2.le)).trans_eq ha1
  have hfix0 : ∀ t, Φ t (fA ((a r₀ : ℂ), 0)) = fA ((a r₀ : ℂ), 0) := fun t => hNΦ t _ <| by
    rw [← hGax]
    exact hsmall _ (by simp [abs_of_pos hr₀])
  let tr : Path ((1 : ℝ), (1 : ℝ)) (0, 1) :=
    ⟨⟨fun s => (1 - (s : ℝ), 1), by fun_prop⟩, by simp, by simp⟩
  let down : Path ((0 : ℝ), (1 : ℝ)) (0, a r₀) :=
    ⟨⟨fun s => (0, (1 - (s : ℝ)) + s * a r₀), by fun_prop⟩, by simp, by simp⟩
  let up : Path ((0 : ℝ), a r₀) (1, a r₀) :=
    ⟨⟨fun s => ((s : ℝ), a r₀), by fun_prop⟩, by simp, by simp⟩
  let arc : Path ((1 : ℝ), (1 : ℝ)) (1, r₁) :=
    ⟨⟨fun s => (1, 1 - (s : ℝ) * (1 - r₁)), by fun_prop⟩, by simp, by simp⟩
  let arc' : Path ((1 : ℝ), r₁) (1, a r₀) :=
    ⟨⟨fun s => (1, a ((1 - (s : ℝ)) * x₁ + s * r₀)), by fun_prop⟩, by simp [hax₁], by simp⟩
  let τ := (hΦ.track pA).cast rfl (Subtype.ext hend.symm)
  have h1 : ((τ.symm.trans δ₂).trans (Path.refl _)).Homotopic (PC.trans (σ₀.map ι.continuous)) := by
    refine homotopic_of_simplyConnected F ((tr.trans down).trans up) (arc.trans arc') _ _
      (fun s => ?_) fun s => ?_
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs
      · rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        · exact Subtype.ext <| by
            simp [F, τ, tr, Manifold.IsSupportedIn.track, max_eq_right hA1, ← hpA]
        · refine Subtype.ext ?_
          set w := (2 * (2 * (s : ℝ)) - 1)
          have hle : a r₀ ≤ 1 - w + w * a r₀ := by
            have : w ≤ 1 := by simp only [w]; linarith
            nlinarith
          simp [F, down, hδ₂, w, hΦ.2.1, max_eq_right hle]
      · refine Subtype.ext ?_
        show (ι y₀ : M) = _
        simp [F, up, hfix0, ι, hf, y₀, ContinuousMap.inclusion, heα' r₀ ⟨hr₀.le, hr₀x⟩]
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs with hs
      · have hle : a r₀ ≤ 1 - 2 * (s : ℝ) * (1 - r₁) := by
          have h3 : a r₀ ≤ r₁ := hax₁ ▸ ha.monotone hr₀x
          nlinarith [hr₁.2, s.2.1]
        exact Subtype.ext <| by
          simp [F, arc, PC, max_eq_right hle]
      · refine Subtype.ext ?_
        set w : ℝ := 2 * (s : ℝ) - 1
        have hx : (1 - w) * x₁ + w * r₀ ∈ Icc r₀ x₁ := by
          have : 0 ≤ w ∧ w ≤ 1 := ⟨by simp only [w]; linarith [not_le.1 hs],
            by simp only [w]; linarith [s.2.2]⟩
          constructor <;> nlinarith
        show (ι (σ₀ _) : M) = _
        have he' := heα' _ ⟨hr₀.le.trans hx.1, hx.2⟩
        simp only [w, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sub,
          Complex.ofReal_one] at he'
        simp [F, arc', ι, hf, σ₀, ContinuousMap.inclusion, w, max_eq_right (ha.monotone hx.1)]
        simpa using he'
  have hpath : (γ.symm.trans (δ₂.trans (σ₁.map ι.continuous))).Homotopic
      (PC.trans ((σ₀.trans σ₁).map ι.continuous)) := by
    rw [Path.map_trans, ← Path.Homotopic.Quotient.eq]
    have e1 := Path.Homotopic.Quotient.eq.2 h1
    have e2 : Path.Homotopic.Quotient.mk τ = Path.Homotopic.Quotient.mk γ :=
      Path.Homotopic.Quotient.eq.2 hγ
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl, e2] at e1 ⊢
    rw [← Path.Homotopic.Quotient.trans_assoc, e1, Path.Homotopic.Quotient.trans_assoc]
  erw [FundamentalGroup.fundamentalGroupMulEquivOfPath_congr hpath,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_trans]
  obtain ⟨g, hg⟩ := exists_end_class hfB he hinj heB hx₁ (fun x hx => by
      rw [heα]
      exact hkB _ (hlate _ ⟨hax₁ ▸ ha.monotone hx.1, ha1 ▸ ha.monotone hx.2⟩)) f hf s₁ rfl hpB cB
    hcB PC fun s => hlate _ (harc s)
  erw [hg, ← FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_squareLoop
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (σ₀.trans σ₁) g))
  rw [← hn, map_zpow]
  exact Subgroup.zpow_mem_zpowers _ n

end Finger

end SimplyConnectedFour

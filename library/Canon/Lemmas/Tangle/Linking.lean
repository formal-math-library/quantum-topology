/-
Linking numbers of the components of a tangle, as integrals: of two closed components, of a closed
component with an arc, and of two arcs; and the framing number of an arc of a framed tangle, the
linking integral of the arc with its push-off along the framing.  They are unchanged by changes
of parametrisation, along smooth families of tangles, and by rescalings of the box: they are
invariants of all the isotopy relations on tangles and on framed tangles.  The file does not use
the isotopy relations themselves, only the clauses they are made of.
-/
import Canon.Tangle.Framed
import Canon.Lemmas.Tangle.Reparam
import Canon.Lemmas.Tangle.Box
import Canon.Lemmas.Analysis.GaussLinking.PushOff

/-!
# Linking of the components of a tangle

For a tangle `T` and two distinct closed components `j`, `k`, the number
`GaussLinking.gaussLinking 1 (T.circle j) (T.circle k)` is `4π` times the linking number of the two
components.  This file shows that it does not change under the three operations from which the
isotopy relations of tangles are built:

* `TangleB.IsReparamVia.gaussLinking_eq`: a change of parametrisation (which may permute the
  components);
* `TangleB.gaussLinking_eq_of_contDiff_family`: a family of tangles whose closed components are
  jointly smooth in the parameter of the family and the parameter of the curve;
* `TangleB.gaussLinking_eq_of_rescale`: a rescaling `(x, y, z) ↦ (f x, y, g z)`.

`TangleB.exists_perm_gaussLinking_eq` and `TangleB.exists_perm_gaussLinking_eq_of_rescale` chain
these.  The only property of tangles that enters, besides smoothness, is that distinct closed
components are disjoint.

Arcs are closed up outside the box.  `TangleB.arcLinkingWith T j β` is the linking integral of a
closed curve `β` with the `j`-th arc of `T` closed up by the two vertical half-lines that leave
the box at its end points (`GaussLinking.arcLinking`); it is defined for closed curves that are
clear of the arc (`TangleB.ArcClear`).  It gives

* `TangleB.arcCircleLinking T j k`, for `β` the `k`-th closed component, and
* `TangleB.arcArcLinking T i j`, for `β` the `i`-th arc closed up by its translate by `(0, 2, 0)`,
  which lies outside the box (`GaussLinking.closeUp`).

Both are unchanged by the three operations above, the end points of the arcs being allowed to
move along the top and bottom lines in a family: `TangleB.exists_perm_arcLinking_eq` and
`TangleB.exists_perm_arcLinking_eq_of_rescale`.

For a framed tangle `T`, `FramedTangleB.framingNumber T i` is the number of full turns of the
framing around the `i`-th arc, right-handed turns counted positively: the limit, as `ε` decreases
to `0`, of the linking integral of the arc with its push-off by `ε` along the framing
(`GaussLinking.pushLinking`), divided by `4π`.  It is unchanged by changes of parametrisation
which the framing follows (`FramedTangleB.framingNumber_eq_of_isReparamVia`), along smooth
families of framed tangles, with fixed or with moving end points
(`FramedTangleB.framingNumber_eq_of_family`), and by rescalings that carry the framing by their
differential (`FramedTangleB.framingNumber_eq_of_rescale`);
`FramedTangleB.exists_perm_framingNumber_eq_of_family` and
`FramedTangleB.exists_perm_framingNumber_eq` chain these.  For a vertical arc with the framing
`(-sin θ, -cos θ, 0)` it is the increase of `θ` divided by `2π`, up to the sign given by the
direction of the arc: `FramedTangleB.framingNumber_of_vertical_down` and
`FramedTangleB.framingNumber_of_vertical_up`.  The framing number is an integer
(`FramedTangleB.exists_int_framingNumber`), and it vanishes for an arc in the blackboard framing
whose diagram has no double point (`FramedTangleB.framingNumber_eq_zero_of_blackboard`,
`FramedTangleB.framingNumber_eq_zero_of_planar`).
-/

open Set
open scoped ContDiff Topology

namespace TangleB

open GaussLinking

variable {a c : ℕ}

/-- A change of parametrisation of a tangle does not change the Gauss linking integral of two
distinct closed components. -/
theorem IsReparamVia.gaussLinking_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) {j k : Fin c} (hjk : j ≠ k) :
    gaussLinking 1 (T'.circle (τ j)) (T'.circle (τ k)) =
      gaussLinking 1 (T.circle j) (T.circle k) := by
  have e1 : T'.circle (τ j) = fun t => T.circle j (ψ j t) := funext (h.circle_eq j)
  have e2 : T'.circle (τ k) = fun t => T.circle k (ψ k t) := funext (h.circle_eq k)
  rw [e1, e2]
  exact gaussLinking_comp_reparam (contDiff_infty.1 (T.circle_contDiff j) 2)
    (contDiff_infty.1 (T.circle_contDiff k) 2) (T.circle_periodic j) (T.circle_periodic k)
    (fun _ _ e => hjk (T.circle_eq_imp e).1) (contDiff_infty.1 (h.circle_diffeo j).contDiff 2)
    (contDiff_infty.1 (h.circle_diffeo k).contDiff 2) (h.circle_add_one j) (h.circle_add_one k)

/-- Along a family of tangles whose closed components depend smoothly on the parameter, the Gauss
linking integral of two distinct closed components is constant. -/
theorem gaussLinking_eq_of_contDiff_family (F : ℝ → TangleB a c)
    (hF : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) {j k : Fin c} (hjk : j ≠ k)
    (u u' : ℝ) :
    gaussLinking 1 ((F u).circle j) ((F u).circle k) =
      gaussLinking 1 ((F u').circle j) ((F u').circle k) :=
  gaussLinking_eq_of_smooth_family (g₁ := fun u s => (F u).circle j s)
    (g₂ := fun u t => (F u).circle k t) (contDiff_infty.1 (hF j) 2) (contDiff_infty.1 (hF k) 2)
    (fun u s => (F u).circle_periodic j s) (fun u t => (F u).circle_periodic k t)
    (fun u _ _ e => hjk ((F u).circle_eq_imp e).1) u u'

/-- A rescaling `(x, y, z) ↦ (f x, y, g z)` of the closed components of a tangle by increasing
diffeomorphisms does not change the Gauss linking integral of two distinct closed components. -/
theorem gaussLinking_eq_of_rescale {T T' : TangleB a c} {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g)
    (h : ∀ j t, T'.circle j t = (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2))
    {j k : Fin c} (hjk : j ≠ k) :
    gaussLinking 1 (T'.circle j) (T'.circle k) = gaussLinking 1 (T.circle j) (T.circle k) := by
  have e1 : T'.circle j =
      fun t => (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2) := funext (h j)
  have e2 : T'.circle k =
      fun t => (f (T.circle k t).1, (T.circle k t).2.1, g (T.circle k t).2.2) := funext (h k)
  rw [e1, e2]
  exact gaussLinking_rescale (contDiff_infty.1 hf.contDiff 2) (contDiff_infty.1 hg.contDiff 2)
    hf.strictMono hg.strictMono (contDiff_infty.1 (T.circle_contDiff j) 2)
    (contDiff_infty.1 (T.circle_contDiff k) 2) (T.circle_periodic j) (T.circle_periodic k)
    (fun _ _ e => hjk (T.circle_eq_imp e).1)

/-- If a tangle `T` is carried to a tangle `T'` by a change of parametrisation, a family of
tangles whose closed components depend smoothly on the parameter, and a second change of
parametrisation, then, after a permutation of the closed components, the Gauss linking integrals
of the pairs of distinct closed components of `T` and of `T'` agree. -/
theorem exists_perm_gaussLinking_eq {T T' : TangleB a c} {F : ℝ → TangleB a c}
    (h0 : T.IsReparam (F 0)) (hF : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2)
    (h1 : (F 1).IsReparam T') :
    ∃ τ : Equiv.Perm (Fin c), ∀ j k, j ≠ k →
      gaussLinking 1 (T'.circle (τ j)) (T'.circle (τ k)) =
        gaussLinking 1 (T.circle j) (T.circle k) := by
  obtain ⟨σ₀, τ₀, φ₀, ψ₀, h0⟩ := h0
  obtain ⟨σ₁, τ₁, φ₁, ψ₁, h1⟩ := h1
  refine ⟨τ₀.trans τ₁, fun j k hjk => ?_⟩
  have hjk' : τ₀ j ≠ τ₀ k := fun e => hjk (τ₀.injective e)
  rw [Equiv.trans_apply, Equiv.trans_apply, h1.gaussLinking_eq hjk',
    ← gaussLinking_eq_of_contDiff_family F hF hjk' 0 1, h0.gaussLinking_eq hjk]

/-- If a tangle `T` is carried to a tangle `T'` by a rescaling `(x, y, z) ↦ (f x, y, g z)` of its
closed components, followed by a change of parametrisation, a family of tangles whose closed
components depend smoothly on the parameter, and a second change of parametrisation, then, after
a permutation of the closed components, the Gauss linking integrals of the pairs of distinct
closed components of `T` and of `T'` agree. -/
theorem exists_perm_gaussLinking_eq_of_rescale {T T₁ T' : TangleB a c} {f g : ℝ → ℝ}
    {F : ℝ → TangleB a c} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g)
    (h : ∀ j t, T₁.circle j t = (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2))
    (h0 : T₁.IsReparam (F 0)) (hF : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2)
    (h1 : (F 1).IsReparam T') :
    ∃ τ : Equiv.Perm (Fin c), ∀ j k, j ≠ k →
      gaussLinking 1 (T'.circle (τ j)) (T'.circle (τ k)) =
        gaussLinking 1 (T.circle j) (T.circle k) := by
  obtain ⟨τ, hτ⟩ := exists_perm_gaussLinking_eq h0 hF h1
  exact ⟨τ, fun j k hjk => (hτ j k hjk).trans (gaussLinking_eq_of_rescale hf hg h hjk)⟩

/-! ### Linking with an arc -/

/-- The unit vertical vector pointing into the box at a point of its bottom or top face: upwards
at the height `0`, downwards at any other height. -/
noncomputable def inwardDir (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, if p.2.2 = 0 then 1 else -1)

/-- The inward vertical vector is a unit vector. -/
theorem dot3_inwardDir_self (p : ℝ × ℝ × ℝ) : dot3 (inwardDir p) (inwardDir p) = 1 := by
  unfold inwardDir
  split_ifs <;> simp [dot3]

/-- The inward vertical vector only depends on whether the height of the point is `0`. -/
theorem inwardDir_congr {p q : ℝ × ℝ × ℝ} (h : p.2.2 = 0 ↔ q.2.2 = 0) :
    inwardDir p = inwardDir q := by
  unfold inwardDir
  simp only [h]

/-- The linking integral of a closed curve `β` of period `1` with the `j`-th arc of a tangle,
closed up by the two vertical half-lines that leave the box at its end points. -/
noncomputable def arcLinkingWith (T : TangleB a c) (j : Fin a) (β : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  arcLinking (inwardDir (T.arc j 0)) (inwardDir (T.arc j 1)) 1 β (T.arc j)

/-- A point is clear of the `j`-th arc of a tangle when it lies between the levels of the bottom
and of the top face of the box and not on the arc. -/
def ArcClear (T : TangleB a c) (j : Fin a) (q : ℝ × ℝ × ℝ) : Prop :=
  0 ≤ q.2.2 ∧ q.2.2 ≤ T.height ∧ ∀ v ∈ Icc (0 : ℝ) 1, q ≠ T.arc j v

/-- The height of an end point of an arc is `0` or the height of the box. -/
theorem arc_end_snd_snd (T : TangleB a c) (j : Fin a) {e : ℝ} (he : e = 0 ∨ e = 1) :
    (T.arc j e).2.2 = 0 ∨ (T.arc j e).2.2 = T.height := by
  rcases he with rfl | rfl
  · exact (T.arc_zero_mem j).2.2.2
  · exact (T.arc_one_mem j).2.2.2

/-- A point clear of an arc is off the vertical half-lines that leave the box at the end points
of the arc. -/
theorem ArcClear.sqrt_add_dot3_pos {T : TangleB a c} {j : Fin a} {q : ℝ × ℝ × ℝ}
    (hq : T.ArcClear j q) {e : ℝ} (he : e = 0 ∨ e = 1) :
    0 < Real.sqrt (dot3 (q - T.arc j e) (q - T.arc j e)) +
      dot3 (inwardDir (T.arc j e)) (q - T.arc j e) := by
  have hmem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
  refine sqrt_add_dot3_pos_of_nonneg (sub_ne_zero.2 (hq.2.2 e hmem)) ?_
  have hd : dot3 (inwardDir (T.arc j e)) (q - T.arc j e) =
      (if (T.arc j e).2.2 = 0 then 1 else -1) * (q.2.2 - (T.arc j e).2.2) := by
    simp [dot3, inwardDir]
  rw [hd]
  split_ifs with h0
  · rw [h0]; linarith [hq.1]
  · rcases T.arc_end_snd_snd j he with h | h
    · exact absurd h h0
    · rw [h]; linarith [hq.2.1]

/-- The points of the closed components of a tangle are clear of its arcs. -/
theorem arcClear_circle (T : TangleB a c) (j : Fin a) (k : Fin c) (s : ℝ) :
    T.ArcClear j (T.circle k s) :=
  ⟨(T.circle_snd_snd_mem_Ioo k s).1.le, (T.circle_snd_snd_mem_Ioo k s).2.le,
    fun v hv e => T.arc_ne_circle j k v hv s e.symm⟩

/-- The second coordinate of a point of an arc lies strictly between `-1` and `1`. -/
theorem arc_snd_fst_mem_Ioo (T : TangleB a c) (i : Fin a) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (T.arc i t).2.1 ∈ Ioo (-1 : ℝ) 1 := by
  rcases eq_zero_or_eq_one_or_mem_Ioo ht with rfl | rfl | h
  · rw [(T.arc_zero_mem i).2.2.1]; simp
  · rw [(T.arc_one_mem i).2.2.1]; simp
  · exact ⟨(T.arc_mem_openBox i t h).2.2.1, (T.arc_mem_openBox i t h).2.2.2.1⟩

/-- The points of the closed-up curve of an arc of a tangle, pushed off by `2` in the direction of
the second coordinate, are clear of the other arcs: this holds for the points of the arc, for
those of its translate, and for those of the two segments joining their end points. -/
theorem arcClear_arc_add (T : TangleB a c) {i j : Fin a} (hij : i ≠ j) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {y : ℝ} (hy : y = 0 ∨ y = 2 ∨ t = 0 ∨ t = 1) :
    T.ArcClear j (T.arc i t + (0, y, 0)) := by
  have hz := T.arc_snd_snd_mem_Icc i ht
  refine ⟨by simpa using hz.1, by simpa using hz.2, fun v hv e => ?_⟩
  have e2 : (T.arc i t).2.1 + y = (T.arc j v).2.1 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
  have e3 : (T.arc i t).2.2 = (T.arc j v).2.2 := by
    simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
  have hy0 : y = 0 → False := by
    intro h0
    rw [h0] at e
    simp only [Prod.mk_zero_zero, add_zero] at e
    exact hij (T.arc_injective i j t ht v hv e).1
  -- a point of the arc `j` at the level of a face is an end point, in the plane `y = 0`
  have hend : (t = 0 ∨ t = 1) → y = 0 := by
    intro h01
    have hzt := T.arc_end_snd_snd i h01
    have hyt : (T.arc i t).2.1 = 0 := by
      rcases h01 with rfl | rfl
      · exact (T.arc_zero_mem i).2.2.1
      · exact (T.arc_one_mem i).2.2.1
    have hv01 : v = 0 ∨ v = 1 := by
      rcases hzt with h | h
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero j hv (e3 ▸ h)
      · exact T.eq_zero_or_eq_one_of_arc_snd_snd_eq_height j hv (e3 ▸ h)
    have hyv : (T.arc j v).2.1 = 0 := by
      rcases hv01 with rfl | rfl
      · exact (T.arc_zero_mem j).2.2.1
      · exact (T.arc_one_mem j).2.2.1
    linarith
  rcases hy with h | h | h | h
  · exact hy0 h
  · have h1 := (T.arc_snd_fst_mem_Ioo i ht).1
    have h2 := (T.arc_snd_fst_mem_Ioo j hv).2
    linarith
  · exact hy0 (hend (Or.inl h))
  · exact hy0 (hend (Or.inr h))

/-- In a family of tangles of constant height whose arcs depend continuously on the parameter,
the end points of an arc stay on the same face of the box. -/
theorem arc_end_snd_snd_eq_of_family (F : ℝ → TangleB a c)
    (hh : ∀ u, (F u).height = (F 0).height)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) (j : Fin a) {e : ℝ}
    (he : e = 0 ∨ e = 1) (u u' : ℝ) : ((F u).arc j e).2.2 = ((F u').arc j e).2.2 := by
  have hc : Continuous fun u => ((F u).arc j e).2.2 := by
    have h1 : Continuous fun u : ℝ => (F u).arc j e :=
      (hF j).continuous.comp (continuous_id.prodMk continuous_const)
    exact (continuous_snd.comp continuous_snd).comp h1
  refine eq_of_continuous_of_forall_exists_int hc (F 0).height_pos (fun u => ?_) u u'
  rcases (F u).arc_end_snd_snd j he with h | h
  · exact ⟨0, by rw [h]; simp⟩
  · exact ⟨1, by rw [h, hh u]; simp⟩

/-- **Linking with an arc along a family.** Let `F u` be a family of tangles of constant height
whose arcs are jointly smooth, and `B u` a continuously differentiable family of closed curves of
period `1` that stay clear of the `j`-th arc of `F u`.  Then the linking integral of `B u` with
that arc does not depend on `u`. -/
theorem arcLinkingWith_eq_of_family (F : ℝ → TangleB a c) (hh : ∀ u, (F u).height = (F 0).height)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) (j : Fin a)
    {B : ℝ → ℝ → ℝ × ℝ × ℝ} (hB : ContDiff ℝ 1 fun p : ℝ × ℝ => B p.1 p.2)
    (hper : ∀ u s, B u (s + 1) = B u s) (hclear : ∀ u s, (F u).ArcClear j (B u s)) (u u' : ℝ) :
    (F u).arcLinkingWith j (B u) = (F u').arcLinkingWith j (B u') := by
  have hdir : ∀ {e : ℝ}, e = 0 ∨ e = 1 → ∀ u,
      inwardDir ((F u).arc j e) = inwardDir ((F 0).arc j e) := fun he u =>
    inwardDir_congr (by rw [arc_end_snd_snd_eq_of_family F hh hF j he u 0])
  have key := arcLinking_eq_of_family (T := 1) one_pos (g₁ := B)
    (g₂ := fun u v => (F u).arc j v) (n₀ := inwardDir ((F 0).arc j 0))
    (n₁ := inwardDir ((F 0).arc j 1)) hB (contDiff_infty.1 (hF j) 1) hper
    (fun u s v hv => (hclear u s).2.2 v hv) (dot3_inwardDir_self _) (dot3_inwardDir_self _)
    (fun u s => by
      rw [← hdir (Or.inl rfl) u]
      exact (hclear u s).sqrt_add_dot3_pos (Or.inl rfl))
    (fun u s => by
      rw [← hdir (Or.inr rfl) u]
      exact (hclear u s).sqrt_add_dot3_pos (Or.inr rfl)) u u'
  unfold arcLinkingWith
  rw [hdir (Or.inl rfl) u, hdir (Or.inr rfl) u, hdir (Or.inl rfl) u', hdir (Or.inr rfl) u']
  exact key

/-- **Linking with an arc and changes of parametrisation.** A change of parametrisation of a
tangle does not change the linking integral of a closed curve with an arc, as long as the closed
curve is off the arc. -/
theorem IsReparamVia.arcLinkingWith_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) (j : Fin a) {β : ℝ → ℝ × ℝ × ℝ}
    (hβ : ∀ s, ∀ v ∈ Icc (0 : ℝ) 1, β s ≠ T.arc j v) :
    T'.arcLinkingWith (σ j) β = T.arcLinkingWith j β := by
  have hφ := h.arc_diffeo j
  have h0 : T'.arc (σ j) 0 = T.arc j 0 := by
    rw [h.arc_eq j (left_mem_Icc.2 zero_le_one), h.arc_zero]
  have h1 : T'.arc (σ j) 1 = T.arc j 1 := by
    rw [h.arc_eq j (right_mem_Icc.2 zero_le_one), h.arc_one]
  have hα : ContDiff ℝ ∞ (T.arc j) := T.arc_contDiff j
  have hα' : ContDiff ℝ ∞ (T'.arc (σ j)) := T'.arc_contDiff (σ j)
  have hcomp : ContDiff ℝ ∞ fun v => T.arc j (φ j v) := hα.comp hφ.contDiff
  unfold arcLinkingWith
  rw [h0, h1, arcLinking_congr (α := fun v => T.arc j (φ j v)) (α' := T'.arc (σ j))
    (hcomp.differentiable (by simp)) (hα'.differentiable (by simp))
    (fun v hv => h.arc_eq j hv)]
  exact arcLinking_comp_arc (contDiff_infty.1 hα 1) (contDiff_infty.1 hφ.contDiff 1)
    (fun v hv => hφ.mem_Icc (h.arc_zero j) (h.arc_one j) hv) (h.arc_zero j) (h.arc_one j) hβ _ _ 1

/-- **Linking with an arc and rescalings.** A rescaling `(x, y, z) ↦ (f x, y, g z)` of a tangle
and of a closed curve of period `1` clear of one of its arcs, by increasing diffeomorphisms with
`g 0 = 0`, does not change the linking integral of the closed curve with the arc. -/
theorem arcLinkingWith_rescale {T T' : TangleB a c} {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hg0 : g 0 = 0)
    (harc : ∀ i t, T'.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2))
    (j : Fin a) {β : ℝ → ℝ × ℝ × ℝ} (hβ : ContDiff ℝ 1 β) (hper : Function.Periodic β 1)
    (hclear : ∀ s, T.ArcClear j (β s)) :
    T'.arcLinkingWith j (fun s => (f (β s).1, (β s).2.1, g (β s).2.2)) =
      T.arcLinkingWith j β := by
  have hdir : ∀ t, inwardDir (T'.arc j t) = inwardDir (T.arc j t) := by
    intro t
    refine inwardDir_congr ?_
    rw [harc j t]
    constructor
    · intro h
      exact hg.strictMono.injective (h.trans hg0.symm)
    · intro h
      show g (T.arc j t).2.2 = 0
      rw [h, hg0]
  have hε : ∀ p : ℝ × ℝ × ℝ, (if p.2.2 = 0 then (1 : ℝ) else -1) = 1 ∨
      (if p.2.2 = 0 then (1 : ℝ) else -1) = -1 := by
    intro p
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hside : ∀ {e : ℝ}, e = 0 ∨ e = 1 → ∀ s,
      0 ≤ (if (T.arc j e).2.2 = 0 then (1 : ℝ) else -1) * ((β s).2.2 - (T.arc j e).2.2) := by
    intro e he s
    split_ifs with h0
    · rw [h0]; linarith [(hclear s).1]
    · rcases T.arc_end_snd_snd j he with h | h
      · exact absurd h h0
      · rw [h]; linarith [(hclear s).2.1]
  have key := arcLinking_rescale (contDiff_infty.1 hf.contDiff 1) (contDiff_infty.1 hg.contDiff 1)
    hf.strictMono hg.strictMono one_pos hβ (contDiff_infty.1 (T.arc_contDiff j) 1) hper
    (fun s v hv => (hclear s).2.2 v hv) (hε (T.arc j 0)) (hε (T.arc j 1))
    (hside (Or.inl rfl)) (hside (Or.inr rfl))
  unfold arcLinkingWith
  rw [hdir 0, hdir 1, funext (harc j)]
  exact key

/-! ### Linking of an arc with a closed component -/

/-- The linking integral of the `k`-th closed component of a tangle with its `j`-th arc, closed up
by the vertical half-lines that leave the box at its end points: `4π` times their linking
number. -/
noncomputable def arcCircleLinking (T : TangleB a c) (j : Fin a) (k : Fin c) : ℝ :=
  T.arcLinkingWith j (T.circle k)

/-- A change of parametrisation of a tangle does not change the linking integrals of its closed
components with its arcs. -/
theorem IsReparamVia.arcCircleLinking_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) (j : Fin a) (k : Fin c) :
    T'.arcCircleLinking (σ j) (τ k) = T.arcCircleLinking j k := by
  have e : T'.circle (τ k) = fun s => T.circle k (ψ k s) := funext (h.circle_eq k)
  have hclear := T.arcClear_circle j k
  unfold arcCircleLinking
  rw [h.arcLinkingWith_eq j (fun s v hv => by rw [e]; exact (hclear _).2.2 v hv), e]
  exact arcLinking_comp_closed one_pos (contDiff_infty.1 (T.circle_contDiff k) 1)
    (contDiff_infty.1 (T.arc_contDiff j) 1) (T.circle_periodic k)
    (fun s v hv => (hclear s).2.2 v hv) (contDiff_infty.1 (h.circle_diffeo k).contDiff 1)
    (h.circle_add_one k) (dot3_inwardDir_self _) (dot3_inwardDir_self _)
    (fun s => (hclear s).sqrt_add_dot3_pos (Or.inl rfl))
    (fun s => (hclear s).sqrt_add_dot3_pos (Or.inr rfl))

/-- Along a family of tangles of constant height whose components depend smoothly on the
parameter, the linking integral of a closed component with an arc is constant. -/
theorem arcCircleLinking_eq_of_family (F : ℝ → TangleB a c)
    (hh : ∀ u, (F u).height = (F 0).height)
    (hFa : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hFc : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle k p.2) (j : Fin a) (k : Fin c)
    (u u' : ℝ) : (F u).arcCircleLinking j k = (F u').arcCircleLinking j k :=
  arcLinkingWith_eq_of_family F hh hFa j (B := fun u s => (F u).circle k s)
    (contDiff_infty.1 (hFc k) 1) (fun u s => (F u).circle_periodic k s)
    (fun u s => (F u).arcClear_circle j k s) u u'

/-- A rescaling `(x, y, z) ↦ (f x, y, g z)` of a tangle by increasing diffeomorphisms with
`g 0 = 0` does not change the linking integrals of its closed components with its arcs. -/
theorem arcCircleLinking_eq_of_rescale {T T' : TangleB a c} {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hg0 : g 0 = 0)
    (harc : ∀ i t, T'.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2))
    (hcirc : ∀ k t,
      T'.circle k t = (f (T.circle k t).1, (T.circle k t).2.1, g (T.circle k t).2.2))
    (j : Fin a) (k : Fin c) : T'.arcCircleLinking j k = T.arcCircleLinking j k := by
  unfold arcCircleLinking
  rw [funext (hcirc k)]
  exact arcLinkingWith_rescale hf hg hg0 harc j (contDiff_infty.1 (T.circle_contDiff k) 1)
    (T.circle_periodic k) (T.arcClear_circle j k)

/-! ### Linking of two arcs -/

/-- The linking integral of the `i`-th arc of a tangle, closed up by its translate by `(0, 2, 0)`
outside the box, with the `j`-th arc, closed up by the vertical half-lines that leave the box at
its end points.  For `i ≠ j` it is an integer multiple of `4π` that does not change under
isotopies of the tangle. -/
noncomputable def arcArcLinking (T : TangleB a c) (i j : Fin a) : ℝ :=
  T.arcLinkingWith j (closeUp 2 (T.arc i))

/-- The points of the closed-up curve of an arc of a tangle are clear of the other arcs. -/
theorem arcClear_closeUp (T : TangleB a c) {i j : Fin a} (hij : i ≠ j) (s : ℝ) :
    T.ArcClear j (closeUp 2 (T.arc i) s) := by
  refine T.arcClear_arc_add hij (closeParam_mem_Icc s) ?_
  rcases closeOffset_or_closeParam s with h | h | h | h
  · exact Or.inl (by rw [h, mul_zero])
  · exact Or.inr (Or.inl (by rw [h, mul_one]))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

/-- A change of parametrisation of a tangle does not change the linking integrals of its
arcs. -/
theorem IsReparamVia.arcArcLinking_eq {T T' : TangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) {i j : Fin a} (hij : i ≠ j) :
    T'.arcArcLinking (σ i) (σ j) = T.arcArcLinking i j := by
  have hφ := h.arc_diffeo i
  have hst : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  -- the closed-up curves of the arc, as its parametrisation moves from one to the other
  set B : ℝ → ℝ → ℝ × ℝ × ℝ := fun u s =>
    T.arc i (closeParam s + Real.smoothTransition u * (φ i (closeParam s) - closeParam s)) +
      (0, 2 * closeOffset s, 0) with hB
  have hmem : ∀ u s, closeParam s + Real.smoothTransition u * (φ i (closeParam s) - closeParam s)
      ∈ Icc (0 : ℝ) 1 := by
    intro u s
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have ha := closeParam_mem_Icc s
    have hb := hφ.mem_Icc (h.arc_zero i) (h.arc_one i) ha
    constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]
  have hclear : ∀ u s, T.ArcClear j (B u s) := by
    intro u s
    refine T.arcClear_arc_add hij (hmem u s) ?_
    rcases closeOffset_or_closeParam s with h' | h' | h' | h'
    · exact Or.inl (by rw [h', mul_zero])
    · exact Or.inr (Or.inl (by rw [h', mul_one]))
    · exact Or.inr (Or.inr (Or.inl (by rw [h', h.arc_zero]; simp)))
    · exact Or.inr (Or.inr (Or.inr (by rw [h', h.arc_one]; simp)))
  have hBc : ContDiff ℝ 1 fun p : ℝ × ℝ => B p.1 p.2 := by
    have hP : ContDiff ℝ 1 fun p : ℝ × ℝ => closeParam p.2 :=
      (contDiff_infty.1 contDiff_closeParam 1).comp contDiff_snd
    have hO : ContDiff ℝ 1 fun p : ℝ × ℝ => closeOffset p.2 :=
      (contDiff_infty.1 contDiff_closeOffset 1).comp contDiff_snd
    have hu : ContDiff ℝ 1 fun p : ℝ × ℝ => Real.smoothTransition p.1 := hst.comp contDiff_fst
    have h1 : ContDiff ℝ 1 fun p : ℝ × ℝ => closeParam p.2 +
        Real.smoothTransition p.1 * (φ i (closeParam p.2) - closeParam p.2) :=
      hP.add (hu.mul (((contDiff_infty.1 hφ.contDiff 1).comp hP).sub hP))
    have h2 : ContDiff ℝ 1 fun p : ℝ × ℝ => ((0, 2 * closeOffset p.2, 0) : ℝ × ℝ × ℝ) :=
      contDiff_const.prodMk ((contDiff_const.mul hO).prodMk contDiff_const)
    exact ((contDiff_infty.1 (T.arc_contDiff i) 1).comp h1).add h2
  have key := arcLinkingWith_eq_of_family (fun _ => T) (fun _ => rfl)
    (fun i => (T.arc_contDiff i).comp contDiff_snd) j hBc
    (fun u s => by simp only [hB, closeParam_periodic s, closeOffset_periodic s]) hclear 1 0
  have e1 : B 1 = closeUp 2 (T'.arc (σ i)) := by
    funext s
    simp only [hB, Real.smoothTransition.one, one_mul, add_sub_cancel, closeUp]
    rw [h.arc_eq i (closeParam_mem_Icc s)]
  have e0 : B 0 = closeUp 2 (T.arc i) := by
    funext s
    simp only [hB, Real.smoothTransition.zero, zero_mul, add_zero, closeUp]
  unfold arcArcLinking
  rw [h.arcLinkingWith_eq j (fun s v hv => by rw [← e1]; exact (hclear 1 s).2.2 v hv), ← e1,
    ← e0]
  exact key

/-- Along a family of tangles of constant height whose arcs depend smoothly on the parameter, the
linking integral of two distinct arcs is constant. -/
theorem arcArcLinking_eq_of_family (F : ℝ → TangleB a c) (hh : ∀ u, (F u).height = (F 0).height)
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) {i j : Fin a} (hij : i ≠ j)
    (u u' : ℝ) : (F u).arcArcLinking i j = (F u').arcArcLinking i j :=
  arcLinkingWith_eq_of_family F hh hF j (B := fun u s => closeUp 2 ((F u).arc i) s)
    (contDiff_closeUp_family (n := 1) 2 (g := fun u s => (F u).arc i s)
      (contDiff_infty.1 (hF i) 1))
    (fun _ s => closeUp_periodic 2 _ s) (fun u s => (F u).arcClear_closeUp hij s) u u'

/-- A rescaling `(x, y, z) ↦ (f x, y, g z)` of a tangle by increasing diffeomorphisms with
`g 0 = 0` does not change the linking integrals of its arcs. -/
theorem arcArcLinking_eq_of_rescale {T T' : TangleB a c} {f g : ℝ → ℝ} (hf : IsIncrDiffeo f)
    (hg : IsIncrDiffeo g) (hg0 : g 0 = 0)
    (harc : ∀ i t, T'.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2))
    {i j : Fin a} (hij : i ≠ j) : T'.arcArcLinking i j = T.arcArcLinking i j := by
  have e : closeUp 2 (T'.arc i) = fun s => (f (closeUp 2 (T.arc i) s).1,
      (closeUp 2 (T.arc i) s).2.1, g (closeUp 2 (T.arc i) s).2.2) := by
    funext s
    rw [funext (harc i), closeUp_rescale]
  unfold arcArcLinking
  rw [e]
  exact arcLinkingWith_rescale hf hg hg0 harc j
    (contDiff_closeUp 2 (contDiff_infty.1 (T.arc_contDiff i) 1)) (closeUp_periodic 2 _)
    (T.arcClear_closeUp hij)

/-! ### Invariance under the moves of an isotopy -/

/-- If a tangle `T` is carried to a tangle `T'` by a change of parametrisation, a family of
tangles of constant height whose components depend smoothly on the parameter, and a second change
of parametrisation, then, after a permutation of the arcs and one of the closed components, the
linking integrals of the pairs of distinct arcs and those of the closed components with the arcs
agree for `T` and `T'`. -/
theorem exists_perm_arcLinking_eq {T T' : TangleB a c} {F : ℝ → TangleB a c}
    (h0 : T.IsReparam (F 0)) (hh : ∀ u, (F u).height = (F 0).height)
    (hFa : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hFc : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle k p.2)
    (h1 : (F 1).IsReparam T') :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)),
      (∀ i j, i ≠ j → T'.arcArcLinking (σ i) (σ j) = T.arcArcLinking i j) ∧
        ∀ j k, T'.arcCircleLinking (σ j) (τ k) = T.arcCircleLinking j k := by
  obtain ⟨σ₀, τ₀, φ₀, ψ₀, h0⟩ := h0
  obtain ⟨σ₁, τ₁, φ₁, ψ₁, h1⟩ := h1
  refine ⟨σ₀.trans σ₁, τ₀.trans τ₁, fun i j hij => ?_, fun j k => ?_⟩
  · have hij' : σ₀ i ≠ σ₀ j := fun e => hij (σ₀.injective e)
    rw [Equiv.trans_apply, Equiv.trans_apply, h1.arcArcLinking_eq hij',
      ← arcArcLinking_eq_of_family F hh hFa hij' 0 1, h0.arcArcLinking_eq hij]
  · rw [Equiv.trans_apply, Equiv.trans_apply, h1.arcCircleLinking_eq,
      ← arcCircleLinking_eq_of_family F hh hFa hFc _ _ 0 1, h0.arcCircleLinking_eq]

/-- If a tangle `T` is carried to a tangle `T'` by a rescaling `(x, y, z) ↦ (f x, y, g z)` with
`g 0 = 0`, followed by a change of parametrisation, a family of tangles of constant height whose
components depend smoothly on the parameter, and a second change of parametrisation, then, after
a permutation of the arcs and one of the closed components, the linking integrals of the pairs of
distinct arcs and those of the closed components with the arcs agree for `T` and `T'`. -/
theorem exists_perm_arcLinking_eq_of_rescale {T T₁ T' : TangleB a c} {f g : ℝ → ℝ}
    {F : ℝ → TangleB a c} (hf : IsIncrDiffeo f) (hg : IsIncrDiffeo g) (hg0 : g 0 = 0)
    (harc : ∀ i t, T₁.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2))
    (hcirc : ∀ k t,
      T₁.circle k t = (f (T.circle k t).1, (T.circle k t).2.1, g (T.circle k t).2.2))
    (h0 : T₁.IsReparam (F 0)) (hh : ∀ u, (F u).height = (F 0).height)
    (hFa : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hFc : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle k p.2)
    (h1 : (F 1).IsReparam T') :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)),
      (∀ i j, i ≠ j → T'.arcArcLinking (σ i) (σ j) = T.arcArcLinking i j) ∧
        ∀ j k, T'.arcCircleLinking (σ j) (τ k) = T.arcCircleLinking j k := by
  obtain ⟨σ, τ, hσ, hτ⟩ := exists_perm_arcLinking_eq h0 hh hFa hFc h1
  exact ⟨σ, τ, fun i j hij => (hσ i j hij).trans (arcArcLinking_eq_of_rescale hf hg hg0 harc hij),
    fun j k => (hτ j k).trans (arcCircleLinking_eq_of_rescale hf hg hg0 harc hcirc j k)⟩

end TangleB

/-! ### The framing number of an arc of a framed tangle -/

namespace FramedTangleB

open GaussLinking

variable {a c : ℕ}

/-- An arc of a framed tangle, with the framing along it, is a framed arc between the planes of
the bottom and of the top face of the box. -/
theorem isFramedArc (T : FramedTangleB a c) (i : Fin a) :
    IsFramedArc (T.arc i) (T.arcFrame i) := by
  have hy : ∀ {s : ℝ}, s = 0 ∨ s = 1 → (T.arc i s).2.1 = 0 := by
    rintro s (rfl | rfl)
    · exact (T.arc_zero_mem i).2.2.1
    · exact (T.arc_one_mem i).2.2.1
  refine ⟨fun s hs t ht hst => (T.arc_injective i i s hs t ht hst).2, fun t ht => ?_,
    T.arcFrame_zero i, T.arcFrame_one i, hy (Or.inl rfl), hy (Or.inr rfl),
    fun t ht => abs_lt.2 (T.toTangleB.arc_snd_fst_mem_Ioo i ht), fun t ht e he e1 e3 => ?_⟩
  · exact (LinearIndependent.pair_iff' (T.arc_deriv_ne_zero i t ht)).2 fun r hr =>
      T.arcFrame_not_tangent i t ht r hr.symm
  · have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have ht01 : t = 0 ∨ t = 1 := by
      rcases T.toTangleB.arc_end_snd_snd i he with h | h
      · exact T.toTangleB.eq_zero_or_eq_one_of_arc_snd_snd_eq_zero i ht (e3.trans h)
      · exact T.toTangleB.eq_zero_or_eq_one_of_arc_snd_snd_eq_height i ht (e3.trans h)
    exact (T.arc_injective i i t ht e hem
      (Prod.ext e1 (Prod.ext ((hy ht01).trans (hy he).symm) e3))).2

/-- The linking integral of the `i`-th arc of a framed tangle with its push-off by `ε` along the
framing, divided by `4π`; the push-off is closed up outside the box and the arc by two
half-lines that leave the box behind the plane of the diagram. -/
noncomputable def framingIntegral (T : FramedTangleB a c) (i : Fin a) (ε : ℝ) : ℝ :=
  pushLinking (T.arc i) (T.arcFrame i) ε / (4 * Real.pi)

/-- The framing number of the `i`-th arc of a framed tangle: the limit, as `ε` decreases to `0`,
of the linking integral of the arc with its push-off by `ε` along the framing, divided by `4π`.
The integral is in fact constant for small `ε`; the framing number counts the full turns of the
framing around the arc, right-handed turns positively. -/
noncomputable def framingNumber (T : FramedTangleB a c) (i : Fin a) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ)) (T.framingIntegral i)

/-- If the linking integral of an arc with its push-offs by all small amounts, divided by `4π`,
has the value `L`, then `L` is the framing number of the arc. -/
theorem framingNumber_eq_of_forall {T : FramedTangleB a c} {i : Fin a} {ε₀ L : ℝ} (hε₀ : 0 < ε₀)
    (h : ∀ ε ∈ Ioc (0 : ℝ) ε₀, T.framingIntegral i ε = L) : T.framingNumber i = L := by
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), L = T.framingIntegral i ε :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT hε₀) fun ε hε => (h ε hε).symm
  exact (tendsto_const_nhds.congr' hev).limUnder_eq

/-- **The framing number along a family of framed arcs.** If two arcs of framed tangles are the
two ends of a family of framed arcs that is continuously differentiable in the parameter of the
family and the parameter of the arc, then they have the same framing number. -/
theorem framingNumber_eq_of_arc_family {T T' : FramedTangleB a c} {i i' : Fin a}
    {γ ν : ℝ → ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ 1 fun p : ℝ × ℝ => γ p.1 p.2)
    (hν : ContDiff ℝ 1 fun p : ℝ × ℝ => ν p.1 p.2)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedArc (γ u) (ν u))
    (h0 : EqOn (γ 0) (T.arc i) (Icc 0 1)) (h0' : EqOn (ν 0) (T.arcFrame i) (Icc 0 1))
    (h1 : EqOn (γ 1) (T'.arc i') (Icc 0 1)) (h1' : EqOn (ν 1) (T'.arcFrame i') (Icc 0 1)) :
    T'.framingNumber i' = T.framingNumber i := by
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_pos_forall_pushLinking_eq hγ hν h
  have hd : ∀ u, Differentiable ℝ (γ u) := fun u =>
    (hγ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have hT : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have hT' : Differentiable ℝ (T'.arc i') := (T'.arc_contDiff i').differentiable (by simp)
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have e : T.framingNumber i = pushLinking (γ 0) (ν 0) ε₀ / (4 * Real.pi) :=
    framingNumber_eq_of_forall hε₀ fun ε hε => by
      rw [framingIntegral, ← pushLinking_congr hT (hd 0) h0 h0' ε,
        hmain 0 m0 0 m0 ε hε ε₀ ⟨hε₀, le_rfl⟩]
  have e' : T'.framingNumber i' = pushLinking (γ 0) (ν 0) ε₀ / (4 * Real.pi) :=
    framingNumber_eq_of_forall hε₀ fun ε hε => by
      rw [framingIntegral, ← pushLinking_congr hT' (hd 1) h1 h1' ε,
        hmain 1 m1 0 m0 ε hε ε₀ ⟨hε₀, le_rfl⟩]
  rw [e, e']

/-- The linking integral of an arc of a framed tangle with its push-off along the framing,
divided by `4π`, is the framing number for all small amounts of the push-off. -/
theorem exists_pos_forall_framingIntegral_eq (T : FramedTangleB a c) (i : Fin a) :
    ∃ ε₀ > 0, ∀ ε ∈ Ioc (0 : ℝ) ε₀, T.framingIntegral i ε = T.framingNumber i := by
  have hγ : ContDiff ℝ 1 fun p : ℝ × ℝ => T.arc i p.2 :=
    ((T.arc_contDiff i).of_le (by exact_mod_cast le_top)).comp contDiff_snd
  have hν : ContDiff ℝ 1 fun p : ℝ × ℝ => T.arcFrame i p.2 :=
    ((T.arcFrame_contDiff i).of_le (by exact_mod_cast le_top)).comp contDiff_snd
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_pos_forall_pushLinking_eq (c := fun _ => T.arc i)
    (v := fun _ => T.arcFrame i) hγ hν fun _ _ => T.isFramedArc i
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  refine (framingNumber_eq_of_forall hε₀ fun ε' hε' => ?_).symm
  rw [framingIntegral, framingIntegral, hmain 0 m0 0 m0 ε' hε' ε hε]

/-- **The framing number is constant along a smooth family of framed tangles.** If the `i`-th
arcs and the framings along them are jointly smooth in the parameter of the family and the
parameter of the arc, then the framing number of the `i`-th arc is the same for all members of
the family.  The end points of the arc may move. -/
theorem framingNumber_eq_of_family (F : ℝ → FramedTangleB a c) (i : Fin a)
    (hF : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hFν : ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arcFrame i p.2) (u u' : ℝ) :
    (F u').framingNumber i = (F u).framingNumber i := by
  have hπ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (u + p.1 * (u' - u), p.2) :=
    (contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk contDiff_snd
  refine framingNumber_eq_of_arc_family
    (γ := fun s => (F (u + s * (u' - u))).arc i)
    (ν := fun s => (F (u + s * (u' - u))).arcFrame i)
    ((hF.comp hπ).of_le (by exact_mod_cast le_top))
    ((hFν.comp hπ).of_le (by exact_mod_cast le_top)) (fun s _ => (F _).isFramedArc i)
    ?_ ?_ ?_ ?_
  · intro t _
    simp
  · intro t _
    simp
  · intro t _
    simp
  · intro t _
    simp

/-- **The framing number and changes of parametrisation.** If a framed tangle is obtained from
another by a change of parametrisation which the framing follows, then corresponding arcs have
the same framing number. -/
theorem framingNumber_eq_of_isReparamVia {T T' : FramedTangleB a c} {σ : Equiv.Perm (Fin a)}
    {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.toTangleB.IsReparamVia T'.toTangleB σ τ φ ψ)
    (hframe : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arcFrame (σ i) t = T.arcFrame i (φ i t))
    (i : Fin a) : T'.framingNumber (σ i) = T.framingNumber i := by
  have hφ := h.arc_diffeo i
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hπ : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + Real.smoothTransition p.1 * (φ i p.2 - p.2) :=
    contDiff_snd.add ((hs.comp contDiff_fst).mul ((hφ.contDiff.comp contDiff_snd).sub contDiff_snd))
  have hT : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  refine framingNumber_eq_of_arc_family
    (γ := fun u t => T.arc i (t + Real.smoothTransition u * (φ i t - t)))
    (ν := fun u t => T.arcFrame i (t + Real.smoothTransition u * (φ i t - t)))
    (((T.arc_contDiff i).comp hπ).of_le (by exact_mod_cast le_top))
    (((T.arcFrame_contDiff i).comp hπ).of_le (by exact_mod_cast le_top)) (fun u _ => ?_)
    ?_ ?_ ?_ ?_
  · have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hd : ∀ t, HasDerivAt (fun t => t + Real.smoothTransition u * (φ i t - t))
        (1 + Real.smoothTransition u * (deriv (φ i) t - 1)) t := fun t =>
      (hasDerivAt_id t).add (((hφ.hasDerivAt t).sub (hasDerivAt_id t)).const_mul _)
    refine (T.isFramedArc i).comp hT (fun t => (hd t).differentiableAt) (fun t => ?_)
      (by simp [h.arc_zero i]) (by simp [h.arc_one i])
    rw [(hd t).deriv]
    rcases h0.eq_or_lt with h' | h'
    · rw [← h']
      norm_num
    · have := mul_pos h' (hφ.deriv_pos t)
      nlinarith
  · intro t _
    simp
  · intro t _
    simp
  · intro t ht
    simp only [Real.smoothTransition.one, one_mul, add_sub_cancel]
    exact (h.arc_eq i ht).symm
  · intro t ht
    simp only [Real.smoothTransition.one, one_mul, add_sub_cancel]
    exact (hframe i t ht).symm

/-- **The framing number and rescalings.** If the `i`-th arc of a framed tangle is the image of
the `i`-th arc of another under a rescaling `(x, y, z) ↦ (f x, y, g z)` by increasing
diffeomorphisms, and its framing is the image of the framing under the differential of the
rescaling, then the two arcs have the same framing number. -/
theorem framingNumber_eq_of_rescale {T T' : FramedTangleB a c} {f g : ℝ → ℝ}
    (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g) (i : Fin a)
    (harc : ∀ t ∈ Icc (0 : ℝ) 1,
      T'.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2))
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, T'.arcFrame i t =
      (deriv f (T.arc i t).1 * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
        deriv g (T.arc i t).2.2 * (T.arcFrame i t).2.2)) :
    T'.framingNumber i = T.framingNumber i := by
  have hT : Differentiable ℝ (T.arc i) := (T.arc_contDiff i).differentiable (by simp)
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.arc i p.2 := (T.arc_contDiff i).comp contDiff_snd
  have hN : ContDiff ℝ ∞ fun p : ℝ × ℝ => T.arcFrame i p.2 :=
    (T.arcFrame_contDiff i).comp contDiff_snd
  have hx : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T.arc i p.2).1 := contDiff_fst.comp hA
  have hy : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T.arc i p.2).2.1 :=
    contDiff_fst.comp (contDiff_snd.comp hA)
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T.arc i p.2).2.2 :=
    contDiff_snd.comp (contDiff_snd.comp hA)
  have hνx : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T.arcFrame i p.2).1 := contDiff_fst.comp hN
  have hνy : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T.arcFrame i p.2).2.1 :=
    contDiff_fst.comp (contDiff_snd.comp hN)
  have hνz : ContDiff ℝ ∞ fun p : ℝ × ℝ => (T.arcFrame i p.2).2.2 :=
    contDiff_snd.comp (contDiff_snd.comp hN)
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf.contDiff).2
  have hdg : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg.contDiff).2
  have hone : ContDiff ℝ ∞ fun _ : ℝ × ℝ => (1 : ℝ) := contDiff_const
  refine framingNumber_eq_of_arc_family
    (γ := fun u t => ((T.arc i t).1 + Real.smoothTransition u * (f (T.arc i t).1 - (T.arc i t).1),
      (T.arc i t).2.1,
      (T.arc i t).2.2 + Real.smoothTransition u * (g (T.arc i t).2.2 - (T.arc i t).2.2)))
    (ν := fun u t => ((1 + Real.smoothTransition u * (deriv f (T.arc i t).1 - 1)) *
        (T.arcFrame i t).1, (T.arcFrame i t).2.1,
      (1 + Real.smoothTransition u * (deriv g (T.arc i t).2.2 - 1)) * (T.arcFrame i t).2.2))
    (((hx.add (hs.mul ((hf.contDiff.comp hx).sub hx))).prodMk
      (hy.prodMk (hz.add (hs.mul ((hg.contDiff.comp hz).sub hz))))).of_le
        (by exact_mod_cast le_top))
    ((((hone.add (hs.mul ((hdf.comp hx).sub hone))).mul hνx).prodMk
      (hνy.prodMk ((hone.add (hs.mul ((hdg.comp hz).sub hone))).mul hνz))).of_le
        (by exact_mod_cast le_top))
    (fun u _ => ?_) ?_ ?_ ?_ ?_
  · have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    have hd : ∀ {k : ℝ → ℝ}, TangleB.IsIncrDiffeo k → ∀ x,
        HasDerivAt (fun x => x + Real.smoothTransition u * (k x - x))
          (1 + Real.smoothTransition u * (deriv k x - 1)) x := fun hk x =>
      (hasDerivAt_id x).add (((hk.hasDerivAt x).sub (hasDerivAt_id x)).const_mul _)
    have hpos : ∀ {k : ℝ → ℝ}, TangleB.IsIncrDiffeo k → ∀ x,
        0 < deriv (fun x => x + Real.smoothTransition u * (k x - x)) x := by
      intro k hk x
      rw [(hd hk x).deriv]
      rcases h0.eq_or_lt with h' | h'
      · rw [← h']
        norm_num
      · have := mul_pos h' (hk.deriv_pos x)
        nlinarith
    have key := (T.isFramedArc i).rescale hT (fun x => (hd hf x).differentiableAt)
      (fun x => (hd hg x).differentiableAt) (hpos hf) (hpos hg)
    have hdF : ∀ x, deriv (fun x => x + Real.smoothTransition u * (f x - x)) x =
        1 + Real.smoothTransition u * (deriv f x - 1) := fun x => (hd hf x).deriv
    have hdG : ∀ x, deriv (fun x => x + Real.smoothTransition u * (g x - x)) x =
        1 + Real.smoothTransition u * (deriv g x - 1) := fun x => (hd hg x).deriv
    simp only [hdF, hdG] at key
    exact key
  · intro t _
    simp
  · intro t _
    simp
  · intro t ht
    rw [harc t ht]
    simp
  · intro t ht
    rw [hframe t ht]
    simp

/-- **The framing number of a vertical arc run downwards.** If the `i`-th arc of a framed tangle
is the vertical segment from the height `h` to the height `0` over `(x₀, 0)`, and its framing is
the horizontal unit field `(-sin θ, -cos θ, 0)`, then its framing number is the number of
right-handed full turns of the framing: the increase of the angle `θ` divided by `2π`. -/
theorem framingNumber_of_vertical_down (T : FramedTangleB a c) (i : Fin a) {x₀ h : ℝ}
    (hh : 0 < h) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (harc : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = (x₀, 0, h * (1 - t)))
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = (-Real.sin (θ t), -Real.cos (θ t), 0)) :
    T.framingNumber i = (θ 1 - θ 0) / (2 * Real.pi) := by
  have hends : ∀ e : ℝ, e = 0 ∨ e = 1 → Real.sin (θ e) = 0 ∧ Real.cos (θ e) = 1 := by
    intro e he
    have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have h1 := hframe e hem
    rw [(T.isFramedArc i).frame_end he] at h1
    have e1 : (0 : ℝ) = -Real.sin (θ e) := congrArg Prod.fst h1
    have e2 : (-1 : ℝ) = -Real.cos (θ e) := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h1
    exact ⟨by linarith, by linarith⟩
  refine framingNumber_eq_of_forall one_pos fun ε hε => ?_
  have hc : Differentiable ℝ fun t : ℝ => ((x₀, 0, h * (1 - t)) : ℝ × ℝ × ℝ) := by fun_prop
  rw [framingIntegral,
    pushLinking_congr hc ((T.arc_contDiff i).differentiable (by simp)) harc hframe ε]
  rw [pushLinking_vertical_down hθ x₀ hh hε.1 (by linarith [hε.2]) (hends 0 (Or.inl rfl)).1
    (hends 0 (Or.inl rfl)).2 (hends 1 (Or.inr rfl)).1 (hends 1 (Or.inr rfl)).2]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- **The framing number of a vertical arc run upwards.** If the `i`-th arc of a framed tangle
is the vertical segment from the height `0` to the height `h` over `(x₀, 0)`, and its framing is
the horizontal unit field `(-sin θ, -cos θ, 0)`, then its framing number is minus the increase
of the angle `θ` divided by `2π`. -/
theorem framingNumber_of_vertical_up (T : FramedTangleB a c) (i : Fin a) {x₀ h : ℝ}
    (hh : 0 < h) {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (harc : ∀ t ∈ Icc (0 : ℝ) 1, T.arc i t = (x₀, 0, h * t))
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = (-Real.sin (θ t), -Real.cos (θ t), 0)) :
    T.framingNumber i = -(θ 1 - θ 0) / (2 * Real.pi) := by
  have hends : ∀ e : ℝ, e = 0 ∨ e = 1 → Real.sin (θ e) = 0 ∧ Real.cos (θ e) = 1 := by
    intro e he
    have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
    have h1 := hframe e hem
    rw [(T.isFramedArc i).frame_end he] at h1
    have e1 : (0 : ℝ) = -Real.sin (θ e) := congrArg Prod.fst h1
    have e2 : (-1 : ℝ) = -Real.cos (θ e) := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) h1
    exact ⟨by linarith, by linarith⟩
  refine framingNumber_eq_of_forall one_pos fun ε hε => ?_
  have hc : Differentiable ℝ fun t : ℝ => ((x₀, 0, h * t) : ℝ × ℝ × ℝ) := by fun_prop
  rw [framingIntegral,
    pushLinking_congr hc ((T.arc_contDiff i).differentiable (by simp)) harc hframe ε]
  rw [pushLinking_vertical_up hθ x₀ hh hε.1 (by linarith [hε.2]) (hends 0 (Or.inl rfl)).1
    (hends 0 (Or.inl rfl)).2 (hends 1 (Or.inr rfl)).1 (hends 1 (Or.inr rfl)).2]
  have hpi := Real.pi_pos
  field_simp
  ring

/-- **The framing number is an invariant of the isotopy of framed tangles in a box.** Let `F`
be a smooth family of framed tangles, and let `F 0` be `T` and `T'` be `F 1` up to changes of
parametrisation which the framings follow.  Then, for a suitable numbering of the arcs of `T'`,
corresponding arcs of `T` and `T'` have the same framing number.  The end points may move in the
family. -/
theorem exists_perm_framingNumber_eq_of_family {T T' : FramedTangleB a c}
    {F : ℝ → FramedTangleB a c} (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hFν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arcFrame i p.2)
    {σ₀ σ₁ : Equiv.Perm (Fin a)} {τ₀ τ₁ : Equiv.Perm (Fin c)} {φ₀ φ₁ : Fin a → ℝ → ℝ}
    {ψ₀ ψ₁ : Fin c → ℝ → ℝ} (h₀ : T.toTangleB.IsReparamVia (F 0).toTangleB σ₀ τ₀ φ₀ ψ₀)
    (h₀' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F 0).arcFrame (σ₀ i) t = T.arcFrame i (φ₀ i t))
    (h₁ : (F 1).toTangleB.IsReparamVia T'.toTangleB σ₁ τ₁ φ₁ ψ₁)
    (h₁' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arcFrame (σ₁ i) t = (F 1).arcFrame i (φ₁ i t)) :
    ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.framingNumber (σ i) = T.framingNumber i := by
  refine ⟨σ₀.trans σ₁, fun i => ?_⟩
  rw [Equiv.trans_apply, framingNumber_eq_of_isReparamVia h₁ h₁' (σ₀ i),
    framingNumber_eq_of_family F (σ₀ i) (hF _) (hFν _) 0 1]
  exact framingNumber_eq_of_isReparamVia h₀ h₀' i

/-- **The framing number is an invariant of the isotopy of framed tangles.** Let the framed
tangle `T₁` be a rescaling of `T`, with the framing carried by the differential, let `F` be a
smooth family of framed tangles, and let `F 0` be `T₁` and `T'` be `F 1` up to changes of
parametrisation which the framings follow.  Then, for a suitable numbering of the arcs of `T'`,
corresponding arcs of `T` and `T'` have the same framing number. -/
theorem exists_perm_framingNumber_eq {T T₁ T' : FramedTangleB a c} {F : ℝ → FramedTangleB a c}
    {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f) (hg : TangleB.IsIncrDiffeo g)
    (harc : ∀ i t, T₁.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2))
    (hframe : ∀ i t, T₁.arcFrame i t =
      (deriv f (T.arc i t).1 * (T.arcFrame i t).1, (T.arcFrame i t).2.1,
        deriv g (T.arc i t).2.2 * (T.arcFrame i t).2.2))
    (hF : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2)
    (hFν : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arcFrame i p.2)
    {σ₀ σ₁ : Equiv.Perm (Fin a)} {τ₀ τ₁ : Equiv.Perm (Fin c)} {φ₀ φ₁ : Fin a → ℝ → ℝ}
    {ψ₀ ψ₁ : Fin c → ℝ → ℝ} (h₀ : T₁.toTangleB.IsReparamVia (F 0).toTangleB σ₀ τ₀ φ₀ ψ₀)
    (h₀' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (F 0).arcFrame (σ₀ i) t = T₁.arcFrame i (φ₀ i t))
    (h₁ : (F 1).toTangleB.IsReparamVia T'.toTangleB σ₁ τ₁ φ₁ ψ₁)
    (h₁' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arcFrame (σ₁ i) t = (F 1).arcFrame i (φ₁ i t)) :
    ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.framingNumber (σ i) = T.framingNumber i := by
  obtain ⟨σ, hσ⟩ := exists_perm_framingNumber_eq_of_family hF hFν h₀ h₀' h₁ h₁'
  exact ⟨σ, fun i => (hσ i).trans
    (framingNumber_eq_of_rescale hf hg i (fun t _ => harc i t) fun t _ => hframe i t)⟩

/-! ### Integrality, and the blackboard framing -/

/-- **The framing number is an integer.** The linking integral of an arc of a framed tangle with
its small push-offs along the framing is an integer multiple of `4π`; so the framing number is
an integer, the self-linking number of the framed arc. -/
theorem exists_int_framingNumber (T : FramedTangleB a c) (i : Fin a) :
    ∃ k : ℤ, T.framingNumber i = k := by
  have hc : ContDiff ℝ 1 (T.arc i) := (T.arc_contDiff i).of_le (by exact_mod_cast le_top)
  have hv : ContDiff ℝ 1 (T.arcFrame i) :=
    (T.arcFrame_contDiff i).of_le (by exact_mod_cast le_top)
  obtain ⟨ε₁, hε₁, hcl⟩ := exists_pos_forall_pushClear (c := fun _ => T.arc i)
    (v := fun _ => T.arcFrame i) (hc.comp contDiff_snd) (hv.comp contDiff_snd)
    fun _ _ => T.isFramedArc i
  obtain ⟨ε₂, hε₂, hval⟩ := T.exists_pos_forall_framingIntegral_eq i
  have hε : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  obtain ⟨k, hk⟩ := exists_int_pushLinking hc hv
    (hcl 0 (by simp) (min ε₁ ε₂) ⟨hε, min_le_left _ _⟩)
  refine ⟨k, ?_⟩
  rw [← hval (min ε₁ ε₂) ⟨hε, min_le_right _ _⟩, framingIntegral, hk]
  have hpi := Real.pi_pos
  field_simp

/-- **The blackboard framing of a plane arc does not turn.** If the `i`-th arc of a framed
tangle lies in the plane `y = 0` and carries the blackboard framing `(0, -1, 0)`, its framing
number is `0`. -/
theorem framingNumber_eq_zero_of_planar (T : FramedTangleB a c) (i : Fin a)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.1 = 0)
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = (0, -1, 0)) : T.framingNumber i = 0 := by
  have hc : ContDiff ℝ 1 (T.arc i) := (T.arc_contDiff i).of_le (by exact_mod_cast le_top)
  have hd : Differentiable ℝ (T.arc i) := hc.differentiable one_ne_zero
  refine framingNumber_eq_of_forall one_pos fun ε hε => ?_
  rw [framingIntegral, pushLinking_congr (v := fun _ => (0, -1, 0)) hd hd (fun _ _ => rfl)
    (fun t ht => hframe t ht) ε, pushLinking_eq_zero_of_planar hc hy hε.1, zero_div]

/-- **The blackboard framing of an arc without crossings does not turn.** If the `i`-th arc of
a framed tangle carries the blackboard framing `(0, -1, 0)` and its diagram, the projection to
the coordinates `x` and `z`, has no double point, then its framing number is `0`: the arc can be
flattened into the plane of the diagram. -/
theorem framingNumber_eq_zero_of_blackboard (T : FramedTangleB a c) (i : Fin a)
    (hframe : ∀ t ∈ Icc (0 : ℝ) 1, T.arcFrame i t = (0, -1, 0))
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (T.arc i t).1 = (T.arc i t').1 →
      (T.arc i t).2.2 = (T.arc i t').2.2 → t = t') : T.framingNumber i = 0 := by
  have hc : ContDiff ℝ 1 (T.arc i) := (T.arc_contDiff i).of_le (by exact_mod_cast le_top)
  have hd : Differentiable ℝ (T.arc i) := hc.differentiable one_ne_zero
  set γ : ℝ → ℝ → ℝ × ℝ × ℝ :=
    fun u t => ((T.arc i t).1, (1 - u) * (T.arc i t).2.1, (T.arc i t).2.2) with hγ
  have hγc : ContDiff ℝ 1 fun p : ℝ × ℝ => γ p.1 p.2 := by
    have h2 : ContDiff ℝ 1 fun p : ℝ × ℝ => T.arc i p.2 := hc.comp contDiff_snd
    exact (contDiff_fst.comp h2).prodMk
      (((contDiff_const.sub contDiff_fst).mul (contDiff_fst.comp (contDiff_snd.comp h2))).prodMk
        (contDiff_snd.comp (contDiff_snd.comp h2)))
  have hνc : ContDiff ℝ 1 fun _ : ℝ × ℝ => ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) := contDiff_const
  have hy0 : ∀ {s : ℝ}, s = 0 ∨ s = 1 → (T.arc i s).2.1 = 0 := by
    rintro s (rfl | rfl)
    · exact (T.arc_zero_mem i).2.2.1
    · exact (T.arc_one_mem i).2.2.1
  have hfam : ∀ u ∈ Icc (0 : ℝ) 1, IsFramedArc (γ u) fun _ => (0, -1, 0) := by
    intro u hu
    refine ⟨fun s hs t ht hst => ?_, fun t ht => ?_, rfl, rfl, ?_, ?_, fun t ht => ?_,
      fun t ht e he e1 e3 => ?_⟩
    · have e1 : (γ u s).1 = (γ u t).1 := by rw [hst]
      have e3 : (γ u s).2.2 = (γ u t).2.2 := by rw [hst]
      exact hinj s hs t ht e1 e3
    · -- the velocity of the flattened arc is not parallel to the blackboard vector
      have hder := (hd t).hasDerivAt
      have hγd : HasDerivAt (γ u) ((deriv (T.arc i) t).1, (1 - u) * (deriv (T.arc i) t).2.1,
          (deriv (T.arc i) t).2.2) t :=
        (hasDerivAt_c1 hder).prodMk (((hasDerivAt_c2 hder).const_mul (1 - u)).prodMk
          (hasDerivAt_c3 hder))
      rw [hγd.deriv]
      have hxz : (deriv (T.arc i) t).1 ≠ 0 ∨ (deriv (T.arc i) t).2.2 ≠ 0 := by
        by_contra hcon
        rw [not_or, not_not, not_not] at hcon
        have hne := T.arc_deriv_ne_zero i t ht
        have hy' : (deriv (T.arc i) t).2.1 ≠ 0 := fun h0 =>
          hne (Prod.ext hcon.1 (Prod.ext h0 hcon.2))
        refine T.arcFrame_not_tangent i t ht (-((deriv (T.arc i) t).2.1)⁻¹) ?_
        rw [hframe t ht]
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [hcon.1]
        · simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
          field_simp
        · simp [hcon.2]
      refine LinearIndependent.pair_iff.2 fun p q hpq => ?_
      have e1 := congrArg Prod.fst hpq
      have e2 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.1) hpq
      have e3 := congrArg (fun w : ℝ × ℝ × ℝ => w.2.2) hpq
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        mul_zero, add_zero, Prod.fst_zero, Prod.snd_zero] at e1 e2 e3
      have hp0 : p = 0 := by
        rcases hxz with h | h
        · exact (mul_eq_zero.1 e1).resolve_right h
        · exact (mul_eq_zero.1 e3).resolve_right h
      rw [hp0] at e2
      exact ⟨hp0, by linarith⟩
    · show (1 - u) * (T.arc i 0).2.1 = 0
      rw [hy0 (Or.inl rfl), mul_zero]
    · show (1 - u) * (T.arc i 1).2.1 = 0
      rw [hy0 (Or.inr rfl), mul_zero]
    · show |(1 - u) * (T.arc i t).2.1| < 1
      have h1 := (T.isFramedArc i).abs_snd_lt t ht
      rw [abs_mul, abs_of_nonneg (by linarith [hu.2] : (0 : ℝ) ≤ 1 - u)]
      nlinarith [abs_nonneg (T.arc i t).2.1, hu.1]
    · have hem : e ∈ Icc (0 : ℝ) 1 := by rcases he with rfl | rfl <;> simp
      exact hinj t ht e hem e1 e3
  obtain ⟨ε₀, hε₀, hmain⟩ := exists_pos_forall_pushLinking_eq hγc hνc hfam
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hγ1 : ContDiff ℝ 1 (γ 1) := hγc.comp (contDiff_const.prodMk contDiff_id)
  have hγ0 : Differentiable ℝ (γ 0) :=
    (hγc.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  refine framingNumber_eq_of_forall hε₀ fun ε hε => ?_
  rw [framingIntegral, pushLinking_congr (c := γ 0) (v := fun _ => (0, -1, 0)) hγ0 hd
    (fun t _ => by simp [hγ]) (fun t ht => hframe t ht) ε, hmain 0 m0 1 m1 ε hε ε hε,
    pushLinking_eq_zero_of_planar hγ1 (fun t _ => by simp [hγ]) hε.1, zero_div]

end FramedTangleB

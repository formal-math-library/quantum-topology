import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.RimLink
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.Straighten.Polar
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Degenerations

/-!
# A static rim beside a moving link

A round circle that a moving link crosses transversally, at single points only, is added to it
above these points as one more component that rests. The events of the larger moving link are
those of the smaller one.

## Main definitions

* `Canon.CurveFamily.CrossesCleanly`, `Canon.CurveFamily.withRim`.

## Main results

* `Canon.CurveFamily.isInGeneralPosition_withRim`.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon.CurveFamily

private theorem link_ext {L M : Link} (h : L.numComponents = M.numComponents)
    (hc : ∀ i, L.curve i = M.curve (Fin.cast h i)) : L = M := by
  obtain ⟨n, cu, _, _, _, _⟩ := L
  obtain ⟨n', cu', _, _, _, _⟩ := M
  dsimp only at h
  subst h
  obtain rfl : cu = cu' := funext hc
  rfl

variable (G : CurveFamily) {c : ℝ × ℝ} {r H τ : ℝ}

/-- The square of the distance of the moving shadow from a place. -/
def sqDist (c : ℝ × ℝ) (i : Fin G.numComponents) (z : ℝ × ℝ) : ℝ :=
  ((G.plane i z).1 - c.1) ^ 2 + ((G.plane i z).2 - c.2) ^ 2

/-- The speed along the parameter away from a place, up to a positive factor. -/
def radialSpeed (c : ℝ × ℝ) (i : Fin G.numComponents) (z : ℝ × ℝ) : ℝ :=
  ((G.plane i z).1 - c.1) * (partialParam (G.plane i) z).1 +
    ((G.plane i z).2 - c.2) * (partialParam (G.plane i) z).2

theorem radialSpeed_link (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin G.numComponents) (s : ℝ) :
    (G.link hτ).radialSpeed c i s = G.radialSpeed c i (τ, s) := by
  show _ + _ = _
  rw [deriv_link_shadow, link_shadow]
  rfl

/-- The heights of a moving link are bounded above. -/
theorem exists_height_lt : ∃ H, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, G.height i (τ, s) < H := by
  obtain ⟨B, hB⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (f := fun z : ℝ × ℝ => ∑ i, |G.height i z|)
    (Continuous.continuousOn (continuous_finsetSum _ fun i _ =>
      (G.contDiff_height i).continuous.abs))).bddAbove
  refine ⟨B + 1, fun τ hτ i s => ?_⟩
  have := hB (mem_image_of_mem _ (mk_mem_prod hτ
    (⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ : Int.fract s ∈ Icc (0 : ℝ) 1)))
  rw [← Int.fract_add_floor s, G.height_add_int]
  exact (((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |G.height i (τ, Int.fract s)|)
    (fun i _ => abs_nonneg _) (Finset.mem_univ i))).trans this).trans_lt (lt_add_one B)

/-- At all times the moving link crosses the circle transversally and at single points. -/
structure CrossesCleanly (c : ℝ × ℝ) (r : ℝ) : Prop where
  speed_ne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, G.sqDist c i (τ, s) = r ^ 2 →
    G.radialSpeed c i (τ, s) ≠ 0
  alone : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, G.sqDist c i (τ, s) = r ^ 2 →
    ∀ q : Fin G.numComponents × ℝ, G.plane i (τ, s) = G.plane q.1 (τ, q.2) → SameParam (i, s) q

/-- A moving link with one more component, the resting circle at the height `H` above the points
over it, run anticlockwise. -/
def withRim (c : ℝ × ℝ) (r H : ℝ) (hr : 0 < r)
    (hH : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, G.sqDist c i (τ, s) = r ^ 2 → G.height i (τ, s) < H) :
    CurveFamily where
  numComponents := G.numComponents + 1
  plane := Fin.snoc G.plane fun z => circlePlanePoint c r (2 * π * z.2)
  height := Fin.snoc G.height fun _ => H
  contDiff_plane i := by
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      unfold circlePlanePoint
      fun_prop
    | cast i => simpa using G.contDiff_plane i
  contDiff_height i := by
    induction i using Fin.lastCases with
    | last => simpa using contDiff_const
    | cast i => simpa using G.contDiff_height i
  periodic_plane i τ t := by
    induction i using Fin.lastCases with
    | last => simp [circlePlanePoint, mul_add, cos_add_two_pi, sin_add_two_pi]
    | cast i => simpa using G.periodic_plane i τ t
  periodic_height i τ t := by
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using G.periodic_height i τ t
  injective τ hτ i j s t hp hz := by
    have hmixed : ∀ (i : Fin G.numComponents) (s u : ℝ),
        G.plane i (τ, s) = circlePlanePoint c r u → G.height i (τ, s) ≠ H := fun i s u h =>
      (hH τ hτ i s (by rw [sqDist, h, sqDist_circlePlanePoint])).ne
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        refine ⟨rfl, ?_⟩
        simp only [Fin.snoc_last, circlePlanePoint, Prod.mk.injEq, add_right_inj,
          mul_right_inj' hr.ne'] at hp
        obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
          (Real.Angle.cos_sin_inj hp.1.symm hp.2.symm :
            ((2 * π * t : ℝ) : Real.Angle) = ((2 * π * s : ℝ) : Real.Angle))
        exact ⟨k, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hp hz
        exact absurd hz.symm (hmixed j t _ hp.symm)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hp hz
        exact absurd hz (hmixed i s _ hp)
      | cast j =>
        simp only [Fin.snoc_castSucc] at hp hz
        obtain ⟨h, hk⟩ := G.injective τ hτ i j s t hp hz
        exact ⟨congrArg Fin.castSucc h, hk⟩
  immersed τ hτ i t := by
    induction i using Fin.lastCases with
    | last =>
      refine .inl ?_
      simp only [Fin.snoc_last]
      rw [← (hasDerivAt_param (f := fun z : ℝ × ℝ => circlePlanePoint c r (2 * π * z.2))
          (by unfold circlePlanePoint; fun_prop)).deriv]
      show deriv (fun u => circlePlanePoint c r (2 * π * id u)) t ≠ 0
      rw [(hasDerivAt_circlePlanePoint (c := c) (hasDerivAt_const t r)
          ((hasDerivAt_id t).const_mul (2 * π))).deriv]
      intro h
      simp only [id, zero_mul, zero_sub, zero_add, mul_one, Prod.mk_eq_zero, neg_eq_zero,
        mul_eq_zero, hr.ne', two_pi_pos.ne', false_or] at h
      nlinarith [cos_sq_add_sin_sq (2 * π * t)]
    | cast i => simpa using G.immersed τ hτ i t

variable {G} {hr : 0 < r}
  {hH : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ i s, G.sqDist c i (τ, s) = r ^ 2 → G.height i (τ, s) < H}

@[simp] theorem withRim_plane_castSucc (i : Fin G.numComponents) :
    (G.withRim c r H hr hH).plane i.castSucc = G.plane i :=
  Fin.snoc_castSucc (α := fun _ => ℝ × ℝ → ℝ × ℝ) ..

@[simp] theorem withRim_height_castSucc (i : Fin G.numComponents) :
    (G.withRim c r H hr hH).height i.castSucc = G.height i :=
  Fin.snoc_castSucc (α := fun _ => ℝ × ℝ → ℝ) ..

@[simp] theorem withRim_plane_last :
    (G.withRim c r H hr hH).plane (Fin.last G.numComponents) =
      fun z => circlePlanePoint c r (2 * π * z.2) :=
  Fin.snoc_last (α := fun _ => ℝ × ℝ → ℝ × ℝ) ..

@[simp] theorem withRim_height_last :
    (G.withRim c r H hr hH).height (Fin.last G.numComponents) = fun _ => H :=
  Fin.snoc_last (α := fun _ => ℝ × ℝ → ℝ) ..

/-- The links of the moving link with the rim. -/
theorem withRim_link_curve (hτ : τ ∈ Icc (0 : ℝ) 1) (i : Fin G.numComponents) :
    ((G.withRim c r H hr hH).link hτ).curve i.castSucc = (G.link hτ).curve i := by
  funext t
  simp [link]

/-- The rim in the links. -/
theorem withRim_link_curve_last (hτ : τ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ((G.withRim c r H hr hH).link hτ).curve (Fin.last G.numComponents) t =
      !₂[c.1 + r * cos (2 * π * t), c.2 + r * sin (2 * π * t), H] := by
  simp [link, circlePlanePoint]

/-- The links of the moving link with the rim are the links with the rim drawn on them. -/
theorem withRim_link_eq (hτ : τ ∈ Icc (0 : ℝ) 1) (C : (G.link hτ).RimData Unit)
    (hc : C.centre () = c) (hr' : C.radius () = r) (hH' : C.height = H) :
    (G.withRim c r H hr hH).link hτ = C.link := by
  have hin : ∀ i : Fin G.numComponents, C.inner i = i.castSucc := fun i => rfl
  have hrim : C.rim () = Fin.last G.numComponents := by
    apply Fin.ext
    show G.numComponents + ((Fintype.equivFin Unit ()) : ℕ) = G.numComponents
    have h0 := (Fintype.equivFin Unit ()).isLt
    simp only [Fintype.card_unique] at h0
    omega
  have key : ∀ i : Fin (G.numComponents + 1),
      ((G.withRim c r H hr hH).link hτ).curve i = C.link.curve i := fun i => by
    induction i using Fin.lastCases with
    | last =>
      funext t
      rw [withRim_link_curve_last hτ t, ← hrim, C.curve_rim, Link.RimData.rimCurve, hc, hr', hH']
    | cast i =>
      exact (withRim_link_curve hτ i).trans ((C.curve_inner i).symm.trans (by rw [hin i]))
  exact link_ext rfl key

theorem sameParam_castSucc_iff {n : ℕ} {p q : Fin n × ℝ} :
    SameParam (p.1.castSucc, p.2) (q.1.castSucc, q.2) ↔ SameParam p q :=
  and_congr_left' Fin.castSucc_inj

/-- A parameter is one of the moving link or one of the rim. -/
theorem withRim_cases (p : Fin (G.withRim c r H hr hH).numComponents × ℝ) :
    (∃ p' : Fin G.numComponents × ℝ, p = (p'.1.castSucc, p'.2)) ∨
      ∃ s, p = (Fin.last G.numComponents, s) := by
  obtain ⟨i, s⟩ := p
  rcases Fin.eq_castSucc_or_eq_last (i : Fin (G.numComponents + 1)) with ⟨j, rfl⟩ | rfl
  exacts [.inl ⟨(j, s), rfl⟩, .inr ⟨s, rfl⟩]

theorem isMeeting_withRim {p q : Fin G.numComponents × ℝ} :
    (G.withRim c r H hr hH).IsMeeting τ (p.1.castSucc, p.2) (q.1.castSucc, q.2) ↔
      G.IsMeeting τ p q := by
  refine and_congr ?_ (not_congr sameParam_castSucc_iff)
  simp

theorem cross_withRim (p q : Fin G.numComponents × ℝ) :
    (G.withRim c r H hr hH).cross τ (p.1.castSucc, p.2) (q.1.castSucc, q.2) = G.cross τ p q := by
  simp [cross]

/-- A point with the place of one of the circle is on it. -/
theorem sqDist_of_meet_rim {p : Fin G.numComponents × ℝ} {u : ℝ}
    (h : G.plane p.1 (τ, p.2) = circlePlanePoint c r u) :
    G.sqDist c p.1 (τ, p.2) = r ^ 2 := by
  rw [sqDist, h]
  exact sqDist_circlePlanePoint c r _

/-- Two points of the rim over one point are one. -/
theorem sameParam_of_rim_eq (hτ : τ ∈ Icc (0 : ℝ) 1) {s t : ℝ}
    (h : (G.withRim c r H hr hH).plane (Fin.last G.numComponents) (τ, s) =
      (G.withRim c r H hr hH).plane (Fin.last G.numComponents) (τ, t)) :
    SameParam (n := G.numComponents + 1) (Fin.last G.numComponents, s)
      (Fin.last G.numComponents, t) :=
  (G.withRim c r H hr hH).injective τ hτ _ _ s t h (by simp)

variable (hG : G.CrossesCleanly c r) (hτ : τ ∈ Icc (0 : ℝ) 1)
include hG hτ

theorem cross_rim_ne {p : Fin G.numComponents × ℝ} {s : ℝ}
    (h : G.plane p.1 (τ, p.2) = (G.withRim c r H hr hH).plane (Fin.last _) (τ, s)) :
    (G.withRim c r H hr hH).cross τ (p.1.castSucc, p.2) (Fin.last G.numComponents, s) ≠ 0 ∧
      (G.withRim c r H hr hH).cross τ (Fin.last G.numComponents, s) (p.1.castSucc, p.2) ≠ 0 := by
  suffices key : (G.withRim c r H hr hH).cross τ (Fin.last G.numComponents, s)
      (p.1.castSucc, p.2) = -(2 * π) * G.radialSpeed c p.1 (τ, p.2) by
    have hne : (G.withRim c r H hr hH).cross τ (Fin.last G.numComponents, s)
        (p.1.castSucc, p.2) ≠ 0 := key ▸ mul_ne_zero (neg_ne_zero.2 two_pi_pos.ne')
      (hG.speed_ne τ hτ _ _ (sqDist_of_meet_rim (by simpa using h)))
    exact ⟨by rw [cross_swap]; exact neg_ne_zero.2 hne, hne⟩
  have hd : partialParam ((G.withRim c r H hr hH).plane (Fin.last _)) (τ, s) =
      (-(r * (2 * π) * sin (2 * π * s)), r * (2 * π) * cos (2 * π * s)) := by
    refine ((hasDerivAt_param (((G.withRim c r H hr hH).contDiff_plane _).differentiable
      (by simp) _)).unique ?_).trans rfl
    rw [withRim_plane_last]
    exact (hasDerivAt_circlePlanePoint (c := c) (hasDerivAt_const s r)
      ((hasDerivAt_id s).const_mul (2 * π))).congr_deriv (by simp)
  simp only [cross, withRim_plane_castSucc, hd, radialSpeed, h]
  simp only [withRim_plane_last, circlePlanePoint, Link.planeCross]
  ring

/-- Of three parameters over one point, two are one or all three are of the moving link. -/
theorem withRim_triple {p q r' : Fin (G.withRim c r H hr hH).numComponents × ℝ}
    (hpq : (G.withRim c r H hr hH).IsMeeting τ p q)
    (hpr : (G.withRim c r H hr hH).IsMeeting τ p r') :
    SameParam q r' ∨ ∃ p' q' r'' : Fin G.numComponents × ℝ, p = (p'.1.castSucc, p'.2) ∧
      q = (q'.1.castSucc, q'.2) ∧ r' = (r''.1.castSucc, r''.2) ∧
      G.IsMeeting τ p' q' ∧ G.IsMeeting τ p' r'' := by
  rcases withRim_cases p with ⟨p', rfl⟩ | ⟨s, rfl⟩ <;>
    rcases withRim_cases q with ⟨q', rfl⟩ | ⟨u, rfl⟩ <;>
    rcases withRim_cases r' with ⟨r'', rfl⟩ | ⟨v, rfl⟩
  · exact .inr ⟨p', q', r'', rfl, rfl, rfl, isMeeting_withRim.1 hpq, isMeeting_withRim.1 hpr⟩
  · have hm := isMeeting_withRim.1 hpq
    exact absurd (hG.alone τ hτ _ _ (sqDist_of_meet_rim (by simpa using hpr.1)) q' hm.1) hm.2
  · have hm := isMeeting_withRim.1 hpr
    exact absurd (hG.alone τ hτ _ _ (sqDist_of_meet_rim (by simpa using hpq.1)) r'' hm.1) hm.2
  · exact .inl (sameParam_of_rim_eq hτ (hpq.1.symm.trans hpr.1))
  · refine .inl (sameParam_castSucc_iff.2 (hG.alone τ hτ _ _
      (sqDist_of_meet_rim (by simpa using hpq.1.symm)) r'' ?_))
    simpa using hpq.1.symm.trans hpr.1
  · exact absurd (sameParam_of_rim_eq hτ hpr.1) hpr.2
  · exact absurd (sameParam_of_rim_eq hτ hpq.1) hpq.2
  · exact absurd (sameParam_of_rim_eq hτ hpq.1) hpq.2

theorem cross_withRim_ne {p q : Fin (G.withRim c r H hr hH).numComponents × ℝ}
    (hm : (G.withRim c r H hr hH).IsMeeting τ p q) :
    (∃ p' q' : Fin G.numComponents × ℝ, p = (p'.1.castSucc, p'.2) ∧ q = (q'.1.castSucc, q'.2)) ∨
      (G.withRim c r H hr hH).cross τ p q ≠ 0 := by
  rcases withRim_cases p with ⟨p', rfl⟩ | ⟨s, rfl⟩ <;>
    rcases withRim_cases q with ⟨q', rfl⟩ | ⟨u, rfl⟩
  · exact .inl ⟨p', q', rfl, rfl⟩
  · exact .inr (cross_rim_ne hG hτ (by simpa using hm.1)).1
  · exact .inr (cross_rim_ne hG hτ (by simpa using hm.1.symm)).2
  · exact absurd (sameParam_of_rim_eq hτ hm.1) hm.2

theorem hasNoTriple_withRim (h : G.HasNoTriple τ) :
    (G.withRim c r H hr hH).HasNoTriple τ := fun p q r' hpq hpr => by
  rcases withRim_triple hG hτ hpq hpr with h' | ⟨p', q', r'', rfl, rfl, rfl, h₁, h₂⟩
  exacts [h', sameParam_castSucc_iff.2 (h p' q' r'' h₁ h₂)]

theorem transversal_withRim (h : ∀ p q, G.IsMeeting τ p q → G.cross τ p q ≠ 0)
    {p q : Fin (G.withRim c r H hr hH).numComponents × ℝ}
    (hm : (G.withRim c r H hr hH).IsMeeting τ p q) :
    (G.withRim c r H hr hH).cross τ p q ≠ 0 := by
  rcases cross_withRim_ne hG hτ hm with ⟨p', q', rfl, rfl⟩ | h'
  exacts [cross_withRim (hr := hr) (hH := hH) p' q' ▸ h _ _ (isMeeting_withRim.1 hm), h']

omit hG in
theorem immersed_withRim (h : ∀ i t, partialParam (G.plane i) (τ, t) ≠ 0) (i)
    (t : ℝ) : partialParam ((G.withRim c r H hr hH).plane i) (τ, t) ≠ 0 := by
  rcases withRim_cases (hr := hr) (hH := hH) (i, t) with ⟨p, hp⟩ | ⟨s, hs⟩
  · obtain rfl : i = p.1.castSucc := congrArg Prod.fst hp
    rw [withRim_plane_castSucc]
    exact h _ _
  · obtain rfl : i = Fin.last G.numComponents := congrArg Prod.fst hs
    refine ((G.withRim c r H hr hH).immersed τ hτ _ t).resolve_right fun h0 => h0 ?_
    refine (hasDerivAt_param (((G.withRim c r H hr hH).contDiff_height _).differentiable
      (by simp) _)).unique ?_
    rw [withRim_height_last]
    exact hasDerivAt_const t H

omit hG hτ

/-- **A static rim keeps general position.** With a rim that it crosses cleanly, a moving link in
general position is in general position. -/
theorem isInGeneralPosition_withRim (hG : G.CrossesCleanly c r) (hGP : G.IsInGeneralPosition) :
    (G.withRim c r H hr hH).IsInGeneralPosition := fun τ hτ => by
  rcases hGP τ hτ with hgen | ⟨hτ', ⟨x, hx⟩ | ⟨a, b, hab⟩ | ⟨a, b, e, habe⟩⟩
  · refine .inl (isGeneric_link_of_hasNoTriple hτ
      (immersed_withRim hτ fun i t => deriv_link_shadow hτ i t ▸ hgen.immersed i t)
      (fun p q => transversal_withRim hG hτ (cross_ne_zero_of_isGeneric hgen))
      (hasNoTriple_withRim hG hτ fun p q r' hpq hpr => ?_))
    rcases hgen.sameParam_or ((link_shadow_eq_iff hτ p q).2 hpq.1)
      ((link_shadow_eq_iff hτ p r').2 hpr.1) with h | h | h
    exacts [absurd h hpq.2, absurd h hpr.2, h]
  · refine .inr ⟨hτ', .inl ⟨(x.1.castSucc, x.2), ⟨by simpa using hx.eq_zero, fun p hp => ?_,
      by simpa using hx.third_ne, by simpa using hx.speed_ne, fun q hq => ?_,
      fun p q => transversal_withRim hG hτ hx.cross_ne, hasNoTriple_withRim hG hτ hx.noTriple⟩⟩⟩
    · rcases withRim_cases p with ⟨p', rfl⟩ | ⟨s, rfl⟩
      · exact sameParam_castSucc_iff.2 (hx.sameParam p' (by simpa using hp))
      · refine absurd hp (((G.withRim c r H hr hH).immersed τ hτ _ s).resolve_right
          fun h0 => h0 ?_)
        refine (hasDerivAt_param (((G.withRim c r H hr hH).contDiff_height _).differentiable
          (by simp) _)).unique ?_
        rw [withRim_height_last]
        exact hasDerivAt_const s H
    · rcases withRim_cases q with ⟨q', rfl⟩ | ⟨u, rfl⟩
      · exact hx.not_isMeeting q' (isMeeting_withRim.1 hq)
      · refine hG.speed_ne τ hτ _ _ (sqDist_of_meet_rim (by simpa using hq.1)) ?_
        simp [radialSpeed, hx.eq_zero]
  · refine .inr ⟨hτ', .inr (.inl ⟨(a.1.castSucc, a.2), (b.1.castSucc, b.2),
      ⟨immersed_withRim hτ hab.immersed, isMeeting_withRim.2 hab.isMeeting,
      (cross_withRim a b).trans hab.cross_eq_zero, fun p q hpq h0 => ?_,
      fun k => by simpa using hab.curvature_ne k, by simpa using hab.speed_ne,
      hasNoTriple_withRim hG hτ hab.noTriple⟩⟩)⟩
    rcases cross_withRim_ne hG hτ hpq with ⟨p', q', rfl, rfl⟩ | h
    · exact (hab.sameParam p' q' (isMeeting_withRim.1 hpq) (cross_withRim p' q' ▸ h0)).imp
        (And.imp sameParam_castSucc_iff.2 sameParam_castSucc_iff.2)
        (And.imp sameParam_castSucc_iff.2 sameParam_castSucc_iff.2)
    · exact absurd h0 h
  · refine .inr ⟨hτ', .inr (.inr ⟨(a.1.castSucc, a.2), (b.1.castSucc, b.2),
      (e.1.castSucc, e.2), ⟨immersed_withRim hτ habe.immersed,
      fun p q => transversal_withRim hG hτ habe.cross_ne,
      isMeeting_withRim.2 habe.isMeeting_top_middle, isMeeting_withRim.2 habe.isMeeting_top_bottom,
      isMeeting_withRim.2 habe.isMeeting_middle_bottom, by simpa using habe.middle_lt_top,
      by simpa using habe.bottom_lt_middle, fun p q r' hpq hpr hqr => ?_, fun q hq => ?_,
      by simpa using habe.speed_ne⟩⟩)⟩
    · rcases withRim_triple hG hτ hpq hpr with h | ⟨p', q', r'', rfl, rfl, rfl, h₁, h₂⟩
      · exact absurd h hqr
      · exact (habe.sameParam p' q' r'' h₁ h₂ (mt sameParam_castSucc_iff.2 hqr)).imp
          sameParam_castSucc_iff.2 (Or.imp sameParam_castSucc_iff.2 sameParam_castSucc_iff.2)
    · rcases withRim_cases q with ⟨q', rfl⟩ | ⟨u, rfl⟩
      · exact (habe.sameParam_of_isMeeting q' (isMeeting_withRim.1 hq)).imp
          sameParam_castSucc_iff.2 sameParam_castSucc_iff.2
      · exact absurd (hG.alone τ hτ _ _ (sqDist_of_meet_rim (by simpa using hq.1)) b
          habe.isMeeting_top_middle.1) habe.isMeeting_top_middle.2

end Canon.CurveFamily

end

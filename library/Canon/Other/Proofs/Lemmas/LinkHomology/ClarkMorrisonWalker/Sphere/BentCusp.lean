import Canon.Other.Proofs.Lemmas.Knot.Cobordism.ElementaryExamples
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.CuspMove
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentCurlWindow
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.BentEvents
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.SweepPlan
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Curls of bent arcs

When the factor of a moving bend passes simply through zero over a turn of the arc, and has no
other zero off the ball, the projection has a cusp there. If the bend changes only over a small
disc about the place of the turn, a short time round the cusp is a curl stretch, and the signs of
the two slopes of the factor and of the turn say whether the curl is made or undone.

## Main results

* `Link.FarArc.isCuspAt_bentFamily`;
* `Link.FarArc.IsTurnPair.eventually_isCurlStretch`, `Link.FarArc.IsTurnPair.hasCurls`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (sin cos)

namespace Canon

open LinkHomology

/-- Derivatives of `P (x s) * y s` where `x` is stationary and `P` vanishes. -/
private theorem derivs_mul_comp {P x y : ℝ → ℝ} (hP : ContDiff ℝ ∞ P) (hx : ContDiff ℝ ∞ x)
    (hy : ContDiff ℝ ∞ y) {u : ℝ} (h₀ : deriv x u = 0) (hP₀ : P (x u) = 0) :
    deriv (deriv fun s => P (x s) * y s) u = deriv P (x u) * deriv (deriv x) u * y u ∧
      deriv (deriv (deriv fun s => P (x s) * y s)) u =
        deriv P (x u) * deriv (deriv (deriv x)) u * y u +
          3 * deriv P (x u) * deriv (deriv x) u * deriv y u := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ v, HasDerivAt f (deriv f v) v := fun hf v =>
    (hf.differentiable (by simp) v).hasDerivAt
  have hP' := hP.iterate_deriv 1
  have hP'' := hP.iterate_deriv 2
  have hx' := hx.iterate_deriv 1
  have hx'' := hx.iterate_deriv 2
  have hy' := hy.iterate_deriv 1
  have hy'' := hy.iterate_deriv 2
  simp only [iterate_succ, iterate_zero, comp_apply, id_eq] at hP' hP'' hx' hx'' hy' hy''
  have e₁ : (deriv fun s => P (x s) * y s) =
      fun s => deriv P (x s) * deriv x s * y s + P (x s) * deriv y s := funext fun s =>
    (((hd hP (x s)).comp s (hd hx s)).mul (hd hy s)).deriv
  have e₂ : (deriv fun s => deriv P (x s) * deriv x s * y s + P (x s) * deriv y s) =
      fun s => ((deriv (deriv P) (x s) * deriv x s) * deriv x s +
          deriv P (x s) * deriv (deriv x) s) * y s + deriv P (x s) * deriv x s * deriv y s +
        ((deriv P (x s) * deriv x s) * deriv y s + P (x s) * deriv (deriv y) s) := funext fun s =>
    (((((hd hP' (x s)).comp s (hd hx s)).mul (hd hx' s)).mul (hd hy s)).add
      (((hd hP (x s)).comp s (hd hx s)).mul (hd hy' s))).deriv
  constructor
  · rw [e₁, e₂]
    simp only [h₀, hP₀]
    ring
  · rw [e₁, e₂]
    have hA := (hd hP'' (x u)).comp u (hd hx u)
    have hB := (hd hP' (x u)).comp u (hd hx u)
    have hC := (hd hP (x u)).comp u (hd hx u)
    refine ((((((hA.mul (hd hx' u)).mul (hd hx' u)).add (hB.mul (hd hx'' u))).mul (hd hy u)).add
      ((hB.mul (hd hx' u)).mul (hd hy' u))).add
        (((hB.mul (hd hx' u)).mul (hd hy' u)).add (hC.mul (hd hy'' u)))).deriv.trans ?_
    simp only [Pi.mul_apply, Pi.add_apply, comp_apply, h₀, hP₀]
    ring

namespace Link.FarArc

variable {L : Link} {F : L.FarArc} {a b : ℝ}

/-- A turn is alone over its place on the axis. -/
theorem IsTurnPair.eq_of_apply_zero_eq (hT : F.IsTurnPair a b) {u t : ℝ}
    (hu : u = a ∨ u = b) (ht : t ∈ Ioo F.first F.last)
    (he : L.curve F.component t 0 = L.curve F.component u 0) : t = u := by
  have ha := hT.radius_lt_abs_left ⟨hT.first_lt, le_rfl⟩
  have hb := hT.radius_lt_abs_right ⟨le_rfl, hT.lt_last⟩
  rcases le_or_gt t a with hta | hta
  · rcases hu with rfl | rfl
    · rcases hT.mono_left with hm | hm <;>
        exact hm.injOn ⟨ht.1.le, hta⟩ ⟨hT.first_lt.le, le_rfl⟩ he
    · have h₁ := (hT.radius_lt_abs_left ⟨ht.1, hta⟩).2
      have h₂ := hb.2
      rw [F.apply_zero_last] at h₂
      rw [he] at h₁
      nlinarith
  rcases le_or_gt b t with hbt | hbt
  · rcases hu with rfl | rfl
    · have h₁ := (hT.radius_lt_abs_right ⟨hbt, ht.2⟩).2
      rw [F.apply_zero_last, he] at h₁
      nlinarith [ha.2]
    · rcases hT.mono_right with hm | hm <;>
        exact hm.injOn ⟨hbt, ht.2.le⟩ ⟨le_rfl, hT.lt_last.le⟩ he
  · have hu' : u ∈ Icc a b := by rcases hu with rfl | rfl <;> simp [hT.lt.le]
    rcases hT.strictMonoOn_or_strictAntiOn (p := a) (q := b) hT.first_lt.le hT.lt_last.le
      (fun h => lt_irrefl _ h.1) (fun h => lt_irrefl _ h.2) with hm | hm <;>
      exact hm.injOn ⟨hta.le, hbt.le⟩ hu' he

theorem IsTurnPair.radius_lt_abs (hT : F.IsTurnPair a b) {u : ℝ} (hu : u = a ∨ u = b) :
    F.radius < |L.curve F.component u 0| := by
  rcases hu with rfl | rfl
  exacts [(hT.radius_lt_abs_left ⟨hT.first_lt, le_rfl⟩).1,
    (hT.radius_lt_abs_right ⟨le_rfl, hT.lt_last⟩).1]

theorem IsTurnPair.mem_Ioo (hT : F.IsTurnPair a b) {u : ℝ} (hu : u = a ∨ u = b) :
    u ∈ Ioo F.first F.last := by
  rcases hu with rfl | rfl
  exacts [⟨hT.first_lt, hT.lt.trans hT.lt_last⟩, ⟨hT.first_lt.trans hT.lt, hT.lt_last⟩]

variable {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} {hθ : ContDiff ℝ ∞ θ} {hd : ContDiff ℝ ∞ (uncurry d)}
  {hf : ∀ s, F.Fits (θ s) (d s)}

theorem plane_bentFamily_of_onArc {i : Fin L.numComponents} {t : ℝ} (h : F.OnArc i t) (τ : ℝ) :
    (F.bentFamily hθ hd hf).plane i (τ, t) =
      (L.curve i t 0, (cos (θ τ) + d τ (L.curve i t 0)) * L.curve i t 1) :=
  F.shadow_bentLink_of_onArc (hd := hd.comp (contDiff_const.prodMk contDiff_id)) (hf := hf τ) h

theorem plane_bentFamily_of_not_onArc {i : Fin L.numComponents} {t : ℝ} (h : ¬F.OnArc i t)
    (τ : ℝ) : (F.bentFamily hθ hd hf).plane i (τ, t) = L.shadow i t :=
  F.shadow_bentLink_of_not_onArc (hd := hd.comp (contDiff_const.prodMk contDiff_id)) (hf := hf τ) h

theorem partialParam_plane_bentFamily_of_not_onArc {i : Fin L.numComponents} {t : ℝ}
    (h : ¬F.OnArc i t) (τ : ℝ) :
    partialParam ((F.bentFamily hθ hd hf).plane i) (τ, t) = deriv (L.shadow i) t :=
  ((F.bentFamily hθ hd hf).hasDerivAt_plane i τ t).deriv.symm.trans
    (F.deriv_shadow_bentLink_of_not_onArc (hd := hd.comp (contDiff_const.prodMk contDiff_id))
      (hf := hf τ) h)

variable {u τ₀ : ℝ}

/-- Where the factor vanishes over the turn alone no two points of the arc have one shadow. -/
private theorem sameParam_of_onArc (hT : F.IsTurnPair a b) (hu : u = a ∨ u = b)
    (hzero : ∀ t ∈ Ioo F.first F.last, F.radius < |L.curve F.component t 0| →
      cos (θ τ₀) + d τ₀ (L.curve F.component t 0) = 0 →
        L.curve F.component t 0 = L.curve F.component u 0)
    {p q : Fin L.numComponents × ℝ} (hp : F.OnArc p.1 p.2) (hq : F.OnArc q.1 q.2)
    (he : (F.bentLink (θ τ₀) (d τ₀) (hd.comp (contDiff_const.prodMk contDiff_id))
      (hf τ₀)).shadow p.1 p.2 = (F.bentLink (θ τ₀) (d τ₀)
        (hd.comp (contDiff_const.prodMk contDiff_id)) (hf τ₀)).shadow q.1 q.2) :
    SameParam p q := by
  by_contra hne
  obtain ⟨e0, hA, hx, -⟩ := hT.zero_of_meets hp hq hne he
  obtain ⟨hp₁, k, hk, hpc⟩ := F.exists_eq_of_onArc hp
  obtain ⟨hq₁, m, hm, hqc⟩ := F.exists_eq_of_onArc hq
  rw [hpc] at e0 hA hx
  rw [hqc] at e0
  have h₁ := hzero _ hk hx hA
  have h₂ : p.2 + k = q.2 + m := (hT.eq_of_apply_zero_eq hu hk h₁).trans
    (hT.eq_of_apply_zero_eq hu hm (e0.symm.trans h₁)).symm
  exact hne ⟨hp₁.trans hq₁.symm, k - m, by push_cast; linarith⟩

/-- **A cusp of a bent arc.** If the factor has a simple zero over a turn, moving through it with
non-zero speed, and no other off the ball, and the image of the top meets the rest transversally
away from its double points, then the projection has a cusp at the turn. -/
theorem isCuspAt_bentFamily (hT : F.IsTurnPair a b) (hL : L.IsGeneric) (hu : u = a ∨ u = b)
    (h₀ : cos (θ τ₀) + d τ₀ (L.curve F.component u 0) = 0)
    (h₁ : deriv (fun x => cos (θ τ₀) + d τ₀ x) (L.curve F.component u 0) ≠ 0)
    (h₂ : deriv (fun τ => cos (θ τ) + d τ (L.curve F.component u 0)) τ₀ ≠ 0)
    (hzero : ∀ t ∈ Ioo F.first F.last, F.radius < |L.curve F.component t 0| →
      cos (θ τ₀) + d τ₀ (L.curve F.component t 0) = 0 →
        L.curve F.component t 0 = L.curve F.component u 0)
    (hrest : ∀ i t, ¬F.OnArc i t →
      L.curve i t 1 = F.height * (cos (θ τ₀) + d τ₀ (L.curve i t 0)) →
      deriv (fun s => L.curve i s 1) t -
          F.height * deriv (fun x => cos (θ τ₀) + d τ₀ x) (L.curve i t 0) *
            deriv (fun s => L.curve i s 0) t ≠ 0 ∧
        ∀ j t', ¬F.OnArc j t' → L.shadow j t' = L.shadow i t → i = j ∧ ∃ k : ℤ, t' = t + k) :
    (F.bentFamily hθ hd hf).IsCuspAt τ₀ (F.component, u) := by
  have hmem := hT.mem_Ioo hu
  have hR := hT.radius_lt_abs hu
  have hon : F.OnArc F.component u := ⟨rfl, 0, by simpa using hmem⟩
  set x : ℝ → ℝ := fun t => L.curve F.component t 0 with hxdef
  set y : ℝ → ℝ := fun t => L.curve F.component t 1 with hydef
  have hx : ContDiff ℝ ∞ x := contDiff_euclidean.1 (L.smooth F.component) 0
  have hy : ContDiff ℝ ∞ y := contDiff_euclidean.1 (L.smooth F.component) 1
  have hx₀ : deriv x u = 0 := (hT.deriv_eq_zero_iff u hmem).2 hu
  have hx₂ : deriv (deriv x) u ≠ 0 := by
    rcases hu with rfl | rfl
    exacts [hT.second_left, hT.second_right]
  have hz : ∀ t, F.OnArc F.component t → deriv (fun s => L.curve F.component s 2) t = 0 :=
    fun t ht => ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      ((F.eventually_onArc ht).mono fun s hs => F.apply_two_of_onArc hs)).deriv
  -- on the arc the two coordinates in the plane do not stop together
  have himm : ∀ t, F.OnArc F.component t → deriv x t = 0 → deriv y t ≠ 0 := fun t ht e0 e1 => by
    have hc := ((L.smooth F.component).differentiable (by simp) t).hasDerivAt
    refine L.deriv_ne_zero F.component t ?_
    ext l
    have hl : deriv (fun r => L.curve F.component r l) t = deriv (L.curve F.component) t l :=
      ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t hc).deriv
    fin_cases l
    exacts [hl ▸ e0, hl ▸ e1, hl ▸ hz t ht]
  have hy₁ := himm u hon hx₀
  have hA : ∀ τ, ContDiff ℝ ∞ fun v => cos (θ τ) + d τ v := fun τ =>
    contDiff_const.add (hd.comp (contDiff_const.prodMk contDiff_id))
  set P : ℝ → ℝ := fun v => cos (θ τ₀) + d τ₀ v with hPdef
  set G := F.bentFamily hθ hd hf with hG
  -- the jets of the projection at the turn
  have hd₁ : ∀ τ t, F.OnArc F.component t → partialParam (G.plane F.component) (τ, t) =
      (deriv x t, deriv (fun s => (cos (θ τ) + d τ (x s)) * y s) t) := fun τ t ht => by
    refine (G.hasDerivAt_plane F.component τ t).unique
      (((hx.differentiable (by simp) t).hasDerivAt.prodMk
        ((((hA τ).comp hx).mul hy).differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq
        ?_)
    filter_upwards [F.eventually_onArc ht] with s hs
    exact plane_bentFamily_of_onArc hs τ
  have hs : ContDiff ℝ ∞ fun s => P (x s) * y s := ((hA τ₀).comp hx).mul hy
  obtain ⟨e₂, e₃⟩ := derivs_mul_comp (hA τ₀) hx hy hx₀ h₀
  have hd₂ : ∀ t, F.OnArc F.component t →
      partialParam (partialParam (G.plane F.component)) (τ₀, t) =
      (deriv (deriv x) t, deriv (deriv fun s => P (x s) * y s) t) := fun t ht => by
    refine (hasDerivAt_param ((contDiff_partialParam (G.contDiff_plane _)).differentiable
      (by simp) _)).unique ((((hx.iterate_deriv 1).differentiable (by simp) t).hasDerivAt.prodMk
        ((hs.iterate_deriv 1).differentiable (by simp) t).hasDerivAt).congr_of_eventuallyEq ?_)
    filter_upwards [F.eventually_onArc ht] with s hs'
    exact hd₁ τ₀ s hs'
  have hd₃ : partialParam (partialParam (partialParam (G.plane F.component))) (τ₀, u) =
      (deriv (deriv (deriv x)) u, deriv (deriv (deriv fun s => P (x s) * y s)) u) := by
    refine (hasDerivAt_param ((contDiff_partialParam (contDiff_partialParam
      (G.contDiff_plane _))).differentiable (by simp) _)).unique
      ((((hx.iterate_deriv 2).differentiable (by simp) u).hasDerivAt.prodMk
        ((hs.iterate_deriv 2).differentiable (by simp) u).hasDerivAt).congr_of_eventuallyEq ?_)
    filter_upwards [F.eventually_onArc hon] with s hs'
    exact hd₂ s hs'
  have hy₂ : ∀ τ, deriv (fun s => (cos (θ τ) + d τ (x s)) * y s) u =
      (cos (θ τ) + d τ (x u)) * deriv y u := fun τ => by
    have hcomp : HasDerivAt (fun s => cos (θ τ) + d τ (x s))
        (deriv (fun v => cos (θ τ) + d τ v) (x u) * deriv x u) u :=
      ((hA τ).differentiable (by simp) _).hasDerivAt.comp u
        (hx.differentiable (by simp) u).hasDerivAt
    refine (hcomp.mul (hy.differentiable (by simp) u).hasDerivAt).deriv.trans ?_
    rw [hx₀]
    ring
  have hdt : partialTime (partialParam (G.plane F.component)) (τ₀, u) =
      (0, deriv (fun τ => cos (θ τ) + d τ (x u)) τ₀ * deriv y u) := by
    have h := hasDerivAt_along (f := partialParam (G.plane F.component)) (hasDerivAt_const τ₀ u)
      ((contDiff_partialParam (G.contDiff_plane _)).differentiable (by simp) _)
    rw [zero_smul, add_zero] at h
    have hτ : HasDerivAt (fun τ => cos (θ τ) + d τ (x u))
        (deriv (fun τ => cos (θ τ) + d τ (x u)) τ₀) τ₀ :=
      ((((Real.contDiff_cos.comp hθ).add
        (hd.comp (contDiff_id.prodMk contDiff_const)))).differentiable (by simp) τ₀).hasDerivAt
    exact h.unique (((hasDerivAt_const τ₀ (0 : ℝ)).prodMk (hτ.mul_const (deriv y u))
      ).congr_of_eventuallyEq (.of_forall fun τ => by
        show partialParam _ (τ, u) = _
        rw [hd₁ τ u hon, hx₀, hy₂ τ]))
  have hmeet : ∀ p q, G.IsMeeting τ₀ p q →
      ¬(F.OnArc (L := L) p.1 p.2 ∧ F.OnArc (L := L) q.1 q.2) := fun p q hm hpq =>
    hm.2 (sameParam_of_onArc (hd := hd) (hf := hf) hT hu hzero hpq.1 hpq.2 hm.1)
  have hcross : ∀ p q, G.IsMeeting τ₀ p q → F.OnArc (L := L) p.1 p.2 → G.cross τ₀ p q ≠ 0 := by
    intro p q hm hp
    have hq : ¬F.OnArc (L := L) q.1 q.2 := fun hq => hmeet p q hm ⟨hp, hq⟩
    have he : (F.bentLink (θ τ₀) (d τ₀) (hd.comp (contDiff_const.prodMk contDiff_id))
        (hf τ₀)).shadow p.1 p.2 = (F.bentLink (θ τ₀) (d τ₀)
          (hd.comp (contDiff_const.prodMk contDiff_id)) (hf τ₀)).shadow q.1 q.2 := hm.1
    erw [CurveFamily.cross, partialParam_bentFamily, partialParam_bentFamily,
      F.planeCross_top hp hq he]
    exact mul_ne_zero (F.top_of_meets hp hq he).2.2.2.1
      (hrest _ _ hq (F.top_of_meets hp hq he).2.1).1
  refine
    { eq_zero := ?_
      sameParam := fun p hp0 => ?_
      third_ne := ?_
      speed_ne := ?_
      not_isMeeting := fun q hm => ?_
      cross_ne := fun p q hm => ?_
      noTriple := fun p q r hpq hpr => ?_ }
  · show partialParam (G.plane F.component) (τ₀, u) = 0
    rw [hd₁ τ₀ u hon, hx₀, hy₂, h₀, zero_mul]
    rfl
  · obtain ⟨i, t⟩ := p
    by_cases hp : F.OnArc (L := L) i t
    swap
    · exact absurd ((partialParam_plane_bentFamily_of_not_onArc hp τ₀).symm.trans hp0)
        (hL.immersed i t)
    obtain ⟨rfl, k, hk, -⟩ := F.exists_eq_of_onArc hp
    have hp' : F.OnArc F.component (t + k) := ⟨rfl, 0, by simpa using hk⟩
    have hp1 : partialParam (G.plane F.component) (τ₀, t + k) = 0 :=
      (G.partialParam_add_int _ _ _ _).trans hp0
    rw [hd₁ τ₀ _ hp'] at hp1
    obtain ⟨hxk, hyk⟩ := Prod.mk_eq_zero.1 hp1
    have hxA : (deriv fun s => (cos (θ τ₀) + d τ₀ (x s)) * y s) (t + k) =
        deriv P (x (t + k)) * deriv x (t + k) * y (t + k) + P (x (t + k)) * deriv y (t + k) :=
      ((((hA τ₀).differentiable (by simp) _).hasDerivAt.comp (t + k)
        (hx.differentiable (by simp) _).hasDerivAt).mul
          (hy.differentiable (by simp) _).hasDerivAt).deriv
    rw [hxA, hxk, mul_zero, zero_mul, zero_add] at hyk
    have hP0 := (mul_eq_zero.1 hyk).resolve_right (himm _ hp' hxk)
    have hturn := (hT.deriv_eq_zero_iff _ hk).1 hxk
    have huk := hT.eq_of_apply_zero_eq hu hk (hzero _ hk (hT.radius_lt_abs hturn) hP0)
    exact ⟨rfl, -k, by push_cast; linarith⟩
  · show planeCross _ _ ≠ 0
    rw [hd₂ u hon, hd₃, e₂, e₃]
    simp only [planeCross]
    rw [show ∀ A B C D E : ℝ, A * (B * C * D + 3 * B * A * E) - B * A * D * C =
      3 * B * A ^ 2 * E from fun A B C D E => by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero h₁) (pow_ne_zero 2 hx₂)) hy₁
  · show planeCross _ _ ≠ 0
    rw [hd₂ u hon, hdt]
    simp only [planeCross, mul_zero, sub_zero]
    exact mul_ne_zero hx₂ (mul_ne_zero h₂ hy₁)
  · by_cases hq : F.OnArc (L := L) q.1 q.2
    · exact hmeet _ _ hm ⟨hon, hq⟩
    · have := (F.top_of_meets (hd := hd.comp (contDiff_const.prodMk contDiff_id)) (hf := hf τ₀)
        hon hq hm.1).1 ▸ F.abs_apply_zero_le hq
      linarith
  · by_cases hp : F.OnArc (L := L) p.1 p.2
    · exact hcross p q hm hp
    by_cases hq : F.OnArc (L := L) q.1 q.2
    · rw [CurveFamily.cross_swap]
      exact neg_ne_zero.2 (hcross q p hm.symm hq)
    · have he := hm.1
      rw [plane_bentFamily_of_not_onArc hp, plane_bentFamily_of_not_onArc hq] at he
      have hs := L.sameParam_fract'
      show planeCross _ _ ≠ 0
      rw [partialParam_plane_bentFamily_of_not_onArc hp τ₀,
        partialParam_plane_bentFamily_of_not_onArc hq τ₀,
        L.deriv_shadow_eq_of_sameParam (hs p), L.deriv_shadow_eq_of_sameParam (hs q)]
      refine hL.transverse (p.1, Int.fract p.2) (q.1, Int.fract q.2)
        ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩ ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        (fun e => hm.2 ((hs p).symm.trans (e ▸ hs q))) ?_
      exact (L.shadow_eq_of_sameParam (hs p)).symm.trans
        (he.trans (L.shadow_eq_of_sameParam (hs q)))
  · by_contra hqr
    have htop : ∀ {i j : Fin L.numComponents} {s t : ℝ}, F.OnArc i s → ¬F.OnArc j t →
        G.plane i (τ₀, s) = G.plane j (τ₀, t) →
          L.curve j t 1 = F.height * (cos (θ τ₀) + d τ₀ (L.curve j t 0)) := fun hi hj e =>
      (F.top_of_meets (hd := hd.comp (contDiff_const.prodMk contDiff_id)) (hf := hf τ₀)
        hi hj e).2.1
    have he := hpq.1
    have he' := hpr.1
    by_cases hp : F.OnArc (L := L) p.1 p.2
    · have hq : ¬F.OnArc (L := L) q.1 q.2 := fun h => hmeet _ _ hpq ⟨hp, h⟩
      have hr : ¬F.OnArc (L := L) r.1 r.2 := fun h => hmeet _ _ hpr ⟨hp, h⟩
      refine hqr ((hrest _ _ hq (htop hp hq he)).2 _ _ hr ?_)
      rw [← plane_bentFamily_of_not_onArc (hθ := hθ) (hd := hd) (hf := hf) hr τ₀,
        ← plane_bentFamily_of_not_onArc (hθ := hθ) (hd := hd) (hf := hf) hq τ₀]
      exact he'.symm.trans he
    by_cases hq : F.OnArc (L := L) q.1 q.2 <;> by_cases hr : F.OnArc (L := L) r.1 r.2
    · exact hqr (sameParam_of_onArc (hd := hd) (hf := hf) hT hu hzero hq hr (he.symm.trans he'))
    · refine hpr.2 ((hrest _ _ hp (htop hq hp he.symm)).2 _ _ hr ?_)
      rw [← plane_bentFamily_of_not_onArc (hθ := hθ) (hd := hd) (hf := hf) hr τ₀,
        ← plane_bentFamily_of_not_onArc (hθ := hθ) (hd := hd) (hf := hf) hp τ₀]
      exact he'.symm
    · refine hpq.2 ((hrest _ _ hp (htop hr hp he'.symm)).2 _ _ hq ?_)
      rw [← plane_bentFamily_of_not_onArc (hθ := hθ) (hd := hd) (hf := hf) hq τ₀,
        ← plane_bentFamily_of_not_onArc (hθ := hθ) (hd := hd) (hf := hf) hp τ₀]
      exact he.symm
    · rw [plane_bentFamily_of_not_onArc hp, plane_bentFamily_of_not_onArc hq] at he
      rw [plane_bentFamily_of_not_onArc hp, plane_bentFamily_of_not_onArc hr] at he'
      rcases hL.sameParam_or he he' with h | h | h
      exacts [hpq.2 h, hpr.2 h, hqr h]

/-- The mean value theorem between two numbers in either order. -/
private theorem exists_sub_eq_deriv_mul {f : ℝ → ℝ} (hf : Differentiable ℝ f) (p q : ℝ) :
    ∃ c ∈ uIcc p q, f q - f p = deriv f c * (q - p) := by
  rcases lt_trichotomy p q with h | rfl | h
  · obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    exact ⟨c, Icc_subset_uIcc (Ioo_subset_Icc_self hc),
      by rw [e, div_mul_cancel₀ _ (sub_pos.2 h).ne']⟩
  · exact ⟨p, left_mem_uIcc, by ring⟩
  · obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn hf.differentiableOn
    refine ⟨c, Icc_subset_uIcc' (Ioo_subset_Icc_self hc), ?_⟩
    rw [e, ← neg_sub p q, mul_neg, div_mul_cancel₀ _ (sub_pos.2 h).ne', neg_sub]

/-- At a turn the place on the axis has a strict extremum. -/
theorem IsTurnPair.eventually_apply_zero_lt (hT : F.IsTurnPair a b) (hu : u = a ∨ u = b) :
    ∀ᶠ t in 𝓝 u, t ≠ u → 0 < (L.curve F.component t 0 - L.curve F.component u 0) *
      deriv (deriv fun s => L.curve F.component s 0) u := by
  have hmem := hT.mem_Ioo hu
  have hx := (contDiff_euclidean.1 (L.smooth F.component) 0).continuous.continuousAt (x := u)
  have hx₀ := (hT.deriv_eq_zero_iff u hmem).2 hu
  have hne : deriv (deriv fun s => L.curve F.component s 0) u ≠ 0 := by
    rcases hu with rfl | rfl
    exacts [hT.second_left, hT.second_right]
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · filter_upwards [isLocalMax_of_deriv_deriv_neg hneg hx₀ hx, Ioo_mem_nhds hmem.1 hmem.2]
      with t hle ht htu
    exact mul_pos_of_neg_of_neg (sub_neg.2 (hle.lt_of_ne fun e =>
      htu (hT.eq_of_apply_zero_eq hu ht e))) hneg
  · filter_upwards [isLocalMin_of_deriv_deriv_pos hpos hx₀ hx, Ioo_mem_nhds hmem.1 hmem.2]
      with t hle ht htu
    exact mul_pos (sub_pos.2 (hle.lt_of_ne fun e =>
      htu (hT.eq_of_apply_zero_eq hu ht e.symm))) hpos

/-- Two parameters near a turn over one place of the axis are on its two sides. -/
theorem IsTurnPair.lt_and_lt_of_apply_zero_eq (hT : F.IsTurnPair a b) (hu : u = a ∨ u = b)
    {p q : ℝ} (hp : p ∈ Ioo F.first F.last) (hq : q ∈ Ioo F.first F.last) (hpq : p < q)
    (hp' : |p - u| < b - a) (hq' : |q - u| < b - a)
    (he : L.curve F.component p 0 = L.curve F.component q 0) : p < u ∧ u < q := by
  rw [abs_lt] at hp' hq'
  have key : ∀ l r, F.first ≤ l → r ≤ F.last → a ∉ Ioo l r → b ∉ Ioo l r →
      l ≤ p → q ≤ r → False := fun l r hl hr ha hb hlp hqr => by
    rcases hT.strictMonoOn_or_strictAntiOn hl hr ha hb with hm | hm <;>
      exact hpq.ne (hm.injOn ⟨hlp, hpq.le.trans hqr⟩ ⟨hlp.trans hpq.le, hqr⟩ he)
  have h₁ := hT.first_lt
  have h₂ := hT.lt
  have h₃ := hT.lt_last
  constructor <;> by_contra hle <;> rw [not_lt] at hle <;> rcases hu with rfl | rfl
  · exact key u b h₁.le h₃.le (by simp) (by simp) hle (by linarith)
  · exact key u F.last (h₁.trans h₂).le le_rfl (fun h => (h.1.trans h₂).false) (by simp) hle
      hq.2.le
  · exact key F.first u le_rfl (h₂.trans h₃).le (by simp) (fun h => (h.2.trans h₂).false) hp.1.le
      hle
  · exact key a u h₁.le h₃.le (by simp) (by simp) (by linarith) hle

/-- **The curl of a bent arc.** Let the bend, at a right angle, change over a time only over a
small disc about the place of a turn and pass simply through zero there at `τ`, with no other
zero off the ball then and the image of the top in general position with the rest. Then a short
time round `τ` is a curl stretch, in which the curl is undone exactly when the two slopes of the
bend and the second derivative of the place at the turn have positive product. -/
theorem IsTurnPair.eventually_isCurlStretch (hT : F.IsTurnPair a b) (hL : L.IsGeneric)
    (hu : u = a ∨ u = b) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {β : ℝ} {θ : ℝ → ℝ} {d : ℝ → ℝ → ℝ} (h : F.IsBend β θ d)
      {s₀ s₁ τ : ℝ}, τ ∈ Ioo s₀ s₁ → 0 ≤ s₀ → s₁ ≤ 1 → (∀ s ∈ Icc s₀ s₁, θ s = Real.pi / 2) →
      (∀ s ∈ Icc s₀ s₁, ∀ t ∈ Ioo F.first F.last,
        d s (L.curve F.component t 0) = d τ (L.curve F.component t 0) ∨
          (L.curve F.component t 0, d s (L.curve F.component t 0) * L.curve F.component t 1) ∈
              openRoundDisc (L.curve F.component u 0, 0) r ∧
            (L.curve F.component t 0, d τ (L.curve F.component t 0) * L.curve F.component t 1) ∈
              openRoundDisc (L.curve F.component u 0, 0) r) →
      d τ (L.curve F.component u 0) = 0 →
      deriv (d τ) (L.curve F.component u 0) ≠ 0 →
      deriv (fun s => d s (L.curve F.component u 0)) τ ≠ 0 →
      (∀ t ∈ Ioo F.first F.last, F.radius < |L.curve F.component t 0| →
        d τ (L.curve F.component t 0) = 0 →
          L.curve F.component t 0 = L.curve F.component u 0) →
      (∀ i t, ¬F.OnArc i t → L.curve i t 1 = F.height * (cos (θ τ) + d τ (L.curve i t 0)) →
        deriv (fun s => L.curve i s 1) t -
            F.height * deriv (fun x => cos (θ τ) + d τ x) (L.curve i t 0) *
              deriv (fun s => L.curve i s 0) t ≠ 0 ∧
          ∀ j t', ¬F.OnArc j t' → L.shadow j t' = L.shadow i t → i = j ∧ ∃ k : ℤ, t' = t + k) →
      ∃ c c', s₀ ≤ c ∧ c < τ ∧ τ < c' ∧ c' ≤ s₁ ∧
        F.IsCurlStretch a b h c c' u (decide (0 < deriv (fun s => d s (L.curve F.component u 0)) τ *
          deriv (d τ) (L.curve F.component u 0) *
          deriv (deriv fun s => L.curve F.component s 0) u)) := by
  set x₀ := L.curve F.component u 0 with hx₀
  have hmem := hT.mem_Ioo hu
  have hR := hT.radius_lt_abs hu
  have hon : F.OnArc F.component u := ⟨rfl, 0, by simpa using hmem⟩
  set ρ := min (1 / 4) (min (u - F.first) (F.last - u) / 2) with hρ
  have hρ₁ := min_le_left (1 / 4 : ℝ) (min (u - F.first) (F.last - u) / 2)
  have hρ₂ := min_le_right (1 / 4 : ℝ) (min (u - F.first) (F.last - u) / 2)
  have hρ₃ := min_le_left (u - F.first) (F.last - u)
  have hρ₄ := min_le_right (u - F.first) (F.last - u)
  have hρ0 : 0 < ρ := lt_min (by norm_num)
    (div_pos (lt_min (sub_pos.2 hmem.1) (sub_pos.2 hmem.2)) two_pos)
  have hside : ∀ t, |t - u| = ρ →
      t ∈ Ioo F.first F.last ∧ 0 < |L.curve F.component t 0 - x₀| := fun t ht => by
    have ht' := abs_le.1 ht.le
    have hI : t ∈ Ioo F.first F.last := by constructor <;> linarith [hmem.1, hmem.2]
    refine ⟨hI, abs_pos.2 (sub_ne_zero.2 fun e => ?_)⟩
    rw [hT.eq_of_apply_zero_eq hu hI e, sub_self, abs_zero] at ht
    linarith
  obtain ⟨hIlo, hlo⟩ := hside (u - ρ) (by simp [abs_of_pos hρ0])
  obtain ⟨hIhi, hhi⟩ := hside (u + ρ) (by simp [abs_of_pos hρ0])
  filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hR) (lt_min hlo hhi))] with r hr
  intro β θ d h s₀ s₁ τ hτ hs₀ hs₁ hθ hsmall h₀ h₁ h₂ hzero hrest
  obtain ⟨hr₀, hr₁⟩ := hr
  simp only [lt_min_iff] at hr₁
  have hcos : ∀ s ∈ Icc s₀ s₁, cos (θ s) = 0 := fun s hs => by rw [hθ s hs, Real.cos_pi_div_two]
  have hτ' := Ioo_subset_Icc_self hτ
  have hτI : τ ∈ Ioo (0 : ℝ) 1 := ⟨hs₀.trans_lt hτ.1, hτ.2.trans_le hs₁⟩
  set G := F.bentFamily h.contDiff_angle h.contDiff_bend h.fits with hG
  have hnhds : Icc s₀ s₁ ∈ 𝓝 τ := Icc_mem_nhds hτ.1 hτ.2
  have hcusp : G.IsCuspAt τ (F.component, u) := by
    refine isCuspAt_bentFamily hT hL hu (by rw [hcos τ hτ', zero_add]; exact h₀) ?_ ?_
      (fun t ht hR e => hzero t ht hR (by rwa [hcos τ hτ', zero_add] at e)) hrest
    · simpa [hcos τ hτ'] using h₁
    · rwa [EventuallyEq.deriv_eq (show (fun s => cos (θ s) + d s x₀) =ᶠ[𝓝 τ] fun s => d s x₀ by
        filter_upwards [hnhds] with s hs
        rw [hcos s hs, zero_add])]
  -- points near the place of the turn are of the arc
  have harc : ∀ s i t, G.plane i (s, t) ∈ closure (openRoundDisc (x₀, 0) r) →
      F.OnArc (L := L) i t := fun s i t hc => by
    by_contra hn
    rw [plane_bentFamily_of_not_onArc hn] at hc
    have hsq : (L.curve i t 0 - x₀) ^ 2 + (L.curve i t 1 - 0) ^ 2 ≤ r ^ 2 :=
      closure_openRoundDisc_subset _ _ hc
    have hd := abs_le_of_sq_le_sq (le_of_add_le_of_nonneg_left hsq (sq_nonneg _)) hr₀.le
    have := abs_sub_abs_le_abs_sub x₀ (L.curve i t 0)
    rw [abs_sub_comm] at this
    linarith [F.abs_apply_zero_le hn, hr₁.1]
  have hout : ∀ s (i : Fin L.numComponents),
      ∃ t, G.plane i (s, t) ∉ closure (openRoundDisc (x₀, 0) r) := fun s i => by
    obtain ⟨t, ht⟩ : ∃ t, ¬F.OnArc (L := L) i t := by
      by_cases hi : i = F.component
      · subst hi
        exact ⟨F.first, F.not_onArc_ends (Or.inl rfl)⟩
      · exact ⟨0, fun h => hi h.1⟩
    exact ⟨t, fun hc => ht (harc s i t hc)⟩
  -- only points over the disc move
  have hmove : ∀ s ∈ Icc s₀ s₁, ∀ c ∈ Icc s₀ s₁, ∀ (i : Fin L.numComponents) t,
      F.bentCurve (θ s) (d s) i t = F.bentCurve (θ c) (d c) i t ∨
        G.plane i (s, t) ∈ openRoundDisc (x₀, 0) r ∧
          G.plane i (c, t) ∈ openRoundDisc (x₀, 0) r := fun s hs c hc i t => by
    by_cases hi : F.OnArc (L := L) i t
    swap
    · exact .inl (by rw [bentCurve, bentCurve, if_neg hi, if_neg hi])
    obtain ⟨rfl, k, hk, hck⟩ := F.exists_eq_of_onArc hi
    have hw : ∀ e ∈ Icc s₀ s₁,
        (L.curve F.component t 0, d e (L.curve F.component t 0) * L.curve F.component t 1) ∈
            openRoundDisc (x₀, 0) r → G.plane F.component (e, t) ∈ openRoundDisc (x₀, 0) r :=
      fun e he hm => by rwa [plane_bentFamily_of_onArc hi, hcos e he, zero_add]
    have hs' := hsmall s hs _ hk
    have hc' := hsmall c hc _ hk
    rw [← hck] at hs' hc'
    rcases hs' with es | ⟨hs₁', hs₂'⟩ <;> rcases hc' with ec | ⟨hc₁', hc₂'⟩
    · refine .inl ?_
      rw [bentCurve, bentCurve, if_pos hi, if_pos hi]
      ext l
      fin_cases l <;> simp [bendPoint, hθ s hs, hθ c hc, es, ec]
    · exact .inr ⟨hw s hs (by rw [es]; exact hc₂'), hw c hc hc₁'⟩
    · exact .inr ⟨hw s hs hs₁', hw c hc (by rw [ec]; exact hs₂')⟩
    · exact .inr ⟨hw s hs hs₁', hw c hc hc₁'⟩
  have hstage : ∀ {s} (hs : s ∈ Icc (0 : ℝ) 1), G.link hs = h.stage s := fun hs =>
    link_bentFamily F _ _ _ hs
  have himage : ∀ᶠ s in 𝓝 τ, ∀ hs : s ∈ Icc (0 : ℝ) 1,
      (G.link hs).image \ cylinderOver (openRoundDisc (x₀, 0) r) =
        (G.link (Ioo_subset_Icc_self hτI)).image \ cylinderOver (openRoundDisc (x₀, 0) r) := by
    filter_upwards [hnhds] with s hs hsI
    have key : ∀ {e c} (he : e ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1), e ∈ Icc s₀ s₁ →
        c ∈ Icc s₀ s₁ → (G.link he).image \ cylinderOver (openRoundDisc (x₀, 0) r) ⊆
          (G.link hc).image \ cylinderOver (openRoundDisc (x₀, 0) r) := by
      intro e c he hc he' hc'
      rw [hstage he, hstage hc]
      rintro p ⟨hp, hpo⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      rcases hmove e he' c hc' i t with heq | hin
      · exact ⟨mem_iUnion.2 ⟨i, t, heq.symm⟩, hpo⟩
      · exact absurd hin.1 hpo
    exact (key hsI _ hs hτ').antisymm (key _ hsI hτ' hs)
  -- the slopes keep their signs near the cusp
  set X₂ := deriv (deriv fun s => L.curve F.component s 0) u with hX₂
  set T₀ := deriv (fun s => d s x₀) τ with hT₀
  set V₀ := deriv (d τ) x₀ with hV₀
  have hdx : ∀ s v, HasDerivAt (d s) (partialParam (uncurry d) (s, v)) v := fun s v =>
    hasDerivAt_param (h.contDiff_bend.differentiable (by simp) (s, v))
  have hsd : ContDiff ℝ ∞ fun s => d s x₀ :=
    h.contDiff_bend.comp (contDiff_id.prodMk contDiff_const)
  have hV : ∀ᶠ w : ℝ × ℝ in 𝓝 (τ, x₀), 0 < partialParam (uncurry d) w * V₀ := by
    refine ((contDiff_partialParam h.contDiff_bend).continuous.mul
      continuous_const).continuousAt.eventually (eventually_gt_nhds ?_)
    show 0 < partialParam (uncurry d) (τ, x₀) * deriv (d τ) x₀
    rw [← (hdx τ x₀).deriv]
    exact mul_self_pos.2 h₁
  obtain ⟨ε, hε, hVε⟩ := Metric.eventually_nhds_iff.1 hV
  obtain ⟨δ₁, hδ₁, hU⟩ := Metric.eventually_nhds_iff.1
    ((hT.eventually_apply_zero_lt hu).and
      ((eventually_mem_set.2 (Ioo_mem_nhds hmem.1 hmem.2)).and
      ((show ∀ᶠ t in 𝓝 u, |L.curve F.component t 0 - x₀| < ε from
        ((contDiff_euclidean.1 (L.smooth F.component) 0).continuous.sub
          continuous_const).abs.continuousAt.eventually (eventually_lt_nhds (by simp [hε]))).and
        (show ∀ᶠ t in 𝓝 u, |t - u| < b - a from
          (continuous_id.sub continuous_const).abs.continuousAt.eventually
            (eventually_lt_nhds (by simpa using sub_pos.2 hT.lt))))))
  obtain ⟨δ₂, hδ₂, hS⟩ := Metric.eventually_nhds_iff.1
    ((eventually_mem_set.2 hnhds).and
      ((show ∀ᶠ s in 𝓝 τ, |s - τ| < ε from
        (continuous_id.sub continuous_const).abs.continuousAt.eventually
          (eventually_lt_nhds (by simpa using hε))).and
        (show ∀ᶠ s in 𝓝 τ, 0 < deriv (fun s => d s x₀) s * T₀ from
          ((hsd.continuous_deriv (by simp)).mul continuous_const).continuousAt.eventually
            (eventually_gt_nhds (mul_self_pos.2 h₂)))))
  set δ := min (min δ₁ δ₂) (1 / 4) / 2 with hδ
  have hδ' : 0 < δ ∧ δ < δ₁ ∧ δ < δ₂ ∧ δ < 1 / 4 := by
    have h₀ : 0 < min (min δ₁ δ₂) (1 / 4) := by positivity
    have h₁ := min_le_left (min δ₁ δ₂) (1 / 4 : ℝ)
    have h₂ := min_le_right (min δ₁ δ₂) (1 / 4 : ℝ)
    have h₃ := min_le_left δ₁ δ₂
    have h₄ := min_le_right δ₁ δ₂
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  -- the loop is round the turn, and the factor vanishes over it
  have hloop : ∀ {e} (he : e ∈ Icc (0 : ℝ) 1) {D D' : LinkDiagram} (W : D'.Drawing (G.link he))
      (M : ReidemeisterOneData D D') {p q : ℝ}, |e - τ| < δ₂ →
      u - δ ≤ p → p < q → q ≤ u + δ →
      W.IsLoopBetween (M.crossing, M.s) F.component p q →
      F.CurlsAt a b u W M ∧ (e - τ) * (T₀ * V₀ * X₂) < 0 := by
    intro e he D D' W M p q heτ hup hpq hqu hl
    obtain ⟨hes, heε, heT⟩ := hS (by rwa [Real.dist_eq])
    have hnear : ∀ v, u - δ ≤ v → v ≤ u + δ → dist v u < δ₁ := fun v h₁ h₂ => by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hδ'.2.1]
    obtain ⟨hpx, hpI, hpε, hpw⟩ := hU (hnear p hup (by linarith))
    obtain ⟨-, hqI, -, hqw⟩ := hU (hnear q (by linarith) hqu)
    obtain ⟨⟨β', hbp, hbq⟩, hlies⟩ := hl
    have hpa : F.OnArc F.component p := ⟨rfl, 0, by simpa using hpI⟩
    have hqa : F.OnArc F.component q := ⟨rfl, 0, by simpa using hqI⟩
    have hcross : (F.bentLink (θ e) (d e) (h.contDiff_bend.comp
        (contDiff_const.prodMk contDiff_id)) (h.fits e)).shadow F.component p =
        (F.bentLink (θ e) (d e) (h.contDiff_bend.comp
          (contDiff_const.prodMk contDiff_id)) (h.fits e)).shadow F.component q := by
      have hm := W.meets M.crossing
      have ep := (G.link he).shadow_eq_of_sameParam hbp
      have eq' := (G.link he).shadow_eq_of_sameParam hbq
      have : (G.link he).shadow F.component p = (G.link he).shadow F.component q := by
        cases β'
        · exact ep.trans (hm.symm.trans eq'.symm)
        · exact ep.trans (hm.trans eq'.symm)
      exact ((congrFun (CurveFamily.link_shadow he _) p).symm.trans this).trans
        (congrFun (CurveFamily.link_shadow he _) q)
    have hne : ¬(F.component = F.component ∧ ∃ k : ℤ, q = p + k) := by
      rintro ⟨-, k, hk⟩
      have h₁ : ((0 : ℤ) : ℝ) < k := by push_cast; linarith
      have h₂ : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hδ'.2.2.2]
      rw [Int.cast_lt] at h₁ h₂
      omega
    obtain ⟨hxpq, hA, -, -⟩ := hT.zero_of_meets hpa hqa hne hcross
    obtain ⟨hpu, huq⟩ := hT.lt_and_lt_of_apply_zero_eq hu hpI hqI hpq hpw hqw hxpq
    refine ⟨⟨?_, F.component, rfl, hlies u ⟨hpu, huq⟩⟩, ?_⟩
    · rw [abs_lt] at hpw hqw
      have hwin : ∀ {v β''}, SameParam (W.strand (M.crossing, β'')) (F.component, v) →
          v ∈ Ioo a b → F.IsTopCrossing a b W M.crossing := fun {v β''} hv hvI => by
        obtain ⟨hv₁, k, hk⟩ := hv
        exact ⟨β'', congrArg Fin.val hv₁, k, by rw [← hk]; exact hvI⟩
      rcases hu with rfl | rfl
      · exact hwin hbq ⟨huq, by linarith⟩
      · exact hwin hbp ⟨by linarith, hpu⟩
    rw [hcos e hes, zero_add] at hA
    obtain ⟨ξ, hξ, eξ⟩ := exists_sub_eq_deriv_mul (fun v => (hdx e v).differentiableAt) x₀
      (L.curve F.component p 0)
    obtain ⟨η, hη, eη⟩ := exists_sub_eq_deriv_mul (hsd.differentiable (by simp)) τ e
    rw [hA, zero_sub, (hdx e ξ).deriv] at eξ
    rw [h₀, sub_zero] at eη
    obtain ⟨-, -, hηT⟩ := hS (show dist η τ < δ₂ from
      (Real.dist_eq η τ).symm ▸ (abs_sub_left_of_mem_uIcc hη).trans_lt heτ)
    have hξV : 0 < partialParam (uncurry d) (e, ξ) * V₀ := hVε (by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨heε, (abs_sub_left_of_mem_uIcc hξ).trans_lt hpε⟩)
    have hx : 0 < (L.curve F.component p 0 - x₀) * X₂ := hpx hpu.ne
    have hsum : 0 < T₀ ^ 2 * (partialParam (uncurry d) (e, ξ) * V₀) *
        ((L.curve F.component p 0 - x₀) * X₂) :=
      mul_pos (mul_pos (by positivity) hξV) hx
    have hmul : deriv (fun s => d s x₀) η * T₀ * ((e - τ) * (T₀ * V₀ * X₂)) =
        -(T₀ ^ 2 * (partialParam (uncurry d) (e, ξ) * V₀) *
          ((L.curve F.component p 0 - x₀) * X₂)) := by
      linear_combination (T₀ ^ 2 * V₀ * X₂) * (-eξ - eη)
    exact neg_of_mul_neg_right (hmul ▸ neg_lt_zero.2 hsum) hηT.le
  have hends : ∀ t, t ∈ Ioo F.first F.last → r < |L.curve F.component t 0 - x₀| →
      G.plane F.component (τ, t) ∉ closure (openRoundDisc (x₀, 0) r) := fun t ht hrt hc => by
    rw [plane_bentFamily_of_onArc ⟨rfl, 0, by simpa using ht⟩] at hc
    exact hrt.not_ge (abs_le_of_sq_le_sq
      (le_of_add_le_of_nonneg_left (closure_openRoundDisc_subset _ _ hc) (sq_nonneg _)) hr₀.le)
  have hplace : G.plane F.component (τ, u) = (x₀, 0) := by
    rw [plane_bentFamily_of_onArc hon, ← hx₀, hcos τ hτ', h₀, add_zero, zero_mul]
  obtain ⟨c, c', hc, hc', D, D', V, V', h₃, h₄, h₅, h₆, hM⟩ :=
    hcusp.exists_drawn_move hτI (isOpen_openRoundDisc _ r)
      (by
        rw [hplace]
        show (x₀ - x₀) ^ 2 + ((0 : ℝ) - 0) ^ 2 < r ^ 2
        simpa using pow_pos hr₀ 2)
      (fun p q hm hcl => hm.2 (sameParam_of_onArc (hd := h.contDiff_bend) (hf := h.fits) hT hu
        (fun t ht hR e => hzero t ht hR (by rwa [hcos τ hτ', zero_add] at e))
        (harc τ p.1 p.2 hcl) (harc τ q.1 q.2 (hm.1 ▸ hcl)) hm.1))
      (hout τ) hρ0 hρ₁ ⟨hends _ hIlo hr₁.2.1, hends _ hIhi hr₁.2.2⟩ himage δ hδ'.1
  have hcI : c ∈ Icc s₀ s₁ := (hS (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
  have hcI' : c' ∈ Icc s₀ s₁ := (hS (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)).1
  refine ⟨c, c', hcI.1, h₄, h₅, hcI'.2, fun s hs => hθ s ⟨hcI.1.trans hs.1, hs.2.trans hcI'.2⟩,
    (x₀, 0), r, hr₀, fun s hs i t => hmove s ⟨hcI.1.trans hs.1, hs.2.trans hcI'.2⟩ c hcI i t,
    hout c, ?_⟩
  suffices hmoves : ∃ (D D' : LinkDiagram) (V : D.Drawing (G.link hc))
      (V' : D'.Drawing (G.link hc')),
      (∀ p ∈ openRoundDisc (x₀, 0) r, F.radius < |p.1|) ∧
      if decide (0 < T₀ * V₀ * X₂) then ∃ M, (ReidemeisterMove.one M).IsDrawnOver V' V
          (openRoundDisc (x₀, 0) r) ∧ F.CurlsAt a b u V M
      else ∃ M, (ReidemeisterMove.one M).IsDrawnOver V V' (openRoundDisc (x₀, 0) r) ∧
          F.CurlsAt a b u V' M by
    rw [hstage hc, hstage hc'] at hmoves
    exact hmoves
  refine ⟨D, D', V, V', ?_⟩
  refine ⟨fun p hp => ?_, ?_⟩
  · have hd := abs_lt.1 (abs_lt_of_sq_lt_sq
      ((le_add_of_nonneg_right (sq_nonneg (p.2 - 0))).trans_lt hp) hr₀.le)
    have := abs_sub_abs_le_abs_sub x₀ p.1
    have : |x₀ - p.1| < r := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith [hr₁.1]
  rcases hM with ⟨M, p, q, hM, hp, hpq, hq, hl⟩ | ⟨M, p, q, hM, hp, hpq, hq, hl⟩
  · obtain ⟨hcurl, hsign⟩ := hloop hc' V' M
      (by rw [abs_of_pos (sub_pos.2 h₅)]; linarith [hδ'.2.2.1]) hp hpq hq hl
    rw [if_neg (by simpa using (neg_of_mul_neg_right hsign (sub_pos.2 h₅).le).le)]
    exact ⟨M, hM, hcurl⟩
  · obtain ⟨hcurl, hsign⟩ := hloop hc V M
      (by rw [abs_of_neg (sub_neg.2 h₄)]; linarith [hδ'.2.2.1]) hp hpq hq hl
    rw [if_pos (by simpa using pos_of_mul_neg_right hsign (sub_neg.2 h₄).le)]
    exact ⟨M, hM, hcurl⟩

/-- Both turns are outward: the second derivative of the place has the sign opposite to it. -/
theorem IsTurnPair.second_mul_apply_zero_neg (hT : F.IsTurnPair a b) (hu : u = a ∨ u = b) :
    deriv (deriv fun s => L.curve F.component s 0) u * L.curve F.component u 0 < 0 := by
  have hR := hT.radius_lt_abs hu
  have hmem := hT.mem_Ioo hu
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1 (hT.eventually_apply_zero_lt hu)
  -- some point beside the turn on its outer branch and the end of that branch
  obtain ⟨t, f, ht, hbetween, hf, hsame⟩ : ∃ t f, 0 < (L.curve F.component t 0 -
        L.curve F.component u 0) * deriv (deriv fun s => L.curve F.component s 0) u ∧
      (L.curve F.component f 0 < L.curve F.component t 0 ∧
          L.curve F.component t 0 < L.curve F.component u 0 ∨
        L.curve F.component u 0 < L.curve F.component t 0 ∧
          L.curve F.component t 0 < L.curve F.component f 0) ∧
      |L.curve F.component f 0| = F.radius ∧
      0 < L.curve F.component u 0 * L.curve F.component f 0 := by
    rcases hu with rfl | rfl
    · set t := max ((F.first + u) / 2) (u - δ / 2)
      have h₁ : t < u := max_lt (by linarith [hmem.1]) (by linarith)
      have h₂ : F.first < t := lt_max_of_lt_left (by linarith [hmem.1])
      have h₃ : u - δ / 2 ≤ t := le_max_right _ _
      refine ⟨t, F.first, hev (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) h₁.ne, ?_,
        F.abs_apply_zero_ends (.inl rfl), (hT.radius_lt_abs_left ⟨hT.first_lt, le_rfl⟩).2⟩
      rcases hT.mono_left with hm | hm
      · exact .inl ⟨hm ⟨le_rfl, hmem.1.le⟩ ⟨h₂.le, h₁.le⟩ h₂,
          hm ⟨h₂.le, h₁.le⟩ ⟨hmem.1.le, le_rfl⟩ h₁⟩
      · exact .inr ⟨hm ⟨h₂.le, h₁.le⟩ ⟨hmem.1.le, le_rfl⟩ h₁,
          hm ⟨le_rfl, hmem.1.le⟩ ⟨h₂.le, h₁.le⟩ h₂⟩
    · set t := min ((F.last + u) / 2) (u + δ / 2)
      have h₁ : u < t := lt_min (by linarith [hmem.2]) (by linarith)
      have h₂ : t < F.last := min_lt_of_left_lt (by linarith [hmem.2])
      have h₃ : t ≤ u + δ / 2 := min_le_right _ _
      refine ⟨t, F.last, hev (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) h₁.ne', ?_,
        F.abs_apply_zero_ends (.inr rfl), (hT.radius_lt_abs_right ⟨le_rfl, hT.lt_last⟩).2⟩
      rcases hT.mono_right with hm | hm
      · exact .inr ⟨hm ⟨le_rfl, hmem.2.le⟩ ⟨h₁.le, h₂.le⟩ h₁,
          hm ⟨h₁.le, h₂.le⟩ ⟨hmem.2.le, le_rfl⟩ h₂⟩
      · exact .inl ⟨hm ⟨h₁.le, h₂.le⟩ ⟨hmem.2.le, le_rfl⟩ h₂,
          hm ⟨le_rfl, hmem.2.le⟩ ⟨h₁.le, h₂.le⟩ h₁⟩
  have hR₀ := F.radius_pos
  rcases lt_or_gt_of_ne (abs_pos.1 (hR₀.trans hR)) with hneg | hpos
  · rw [abs_of_neg hneg] at hR
    rw [abs_of_neg (neg_of_mul_pos_right hsame hneg.le)] at hf
    rcases hbetween with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · linarith
    · exact mul_neg_of_pos_of_neg (pos_of_mul_pos_right ht (sub_pos.2 h₁).le) hneg
  · rw [abs_of_pos hpos] at hR
    rw [abs_of_pos (pos_of_mul_pos_right hsame hpos.le)] at hf
    rcases hbetween with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact mul_neg_of_neg_of_pos (neg_of_mul_pos_right ht (sub_neg.2 h₂).le) hpos
    · linarith

/-- A passage of a turn by a falling line makes a curl on the positive side of the axis and loses
one on the negative side. -/
theorem IsTurnPair.hasCurls (hT : F.IsTurnPair a b) (hL : L.IsGeneric) (hu : u = a ∨ u = b)
    {e : ℝ} (he : 0 < e) : F.HasCurls a b e u := by
  intro C
  obtain ⟨Y, hY⟩ := (isCompact_Icc (a := F.first) (b := F.last)).exists_bound_of_continuousOn
    (contDiff_euclidean.1 (L.smooth F.component) 1).continuous.continuousOn
  set K := 2 + |C| * (|Y| + 1) with hK
  have hK0 : 0 < K := by positivity
  have hscale : Tendsto (fun r : ℝ => K * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero _)).mono_left
        nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun r hr => mul_pos hK0 hr)
  filter_upwards [hscale.eventually (hT.eventually_isCurlStretch hL hu),
    self_mem_nhdsWithin] with r hev (hr : 0 < r)
  intro θ d h s₀ s₁ τ hP
  set x₀ := L.curve F.component u 0 with hx₀
  have h₀ : d τ x₀ = 0 := by simpa using hP.line.self_of_nhds
  have hV : deriv (d τ) x₀ = -e := by
    rw [EventuallyEq.deriv_eq hP.line]
    simp
  have hτ := Ioo_subset_Icc_self hP.mem
  obtain ⟨c, c', h₁, h₂, h₃, h₄, hcs⟩ := hev h hP.mem hP.nonneg hP.le_one hP.angle
    (fun s hs t ht => (hP.moves s hs _).imp_right fun ⟨hx, hs', hτ'⟩ => by
      have key : ∀ v, |v| ≤ C * r → (L.curve F.component t 0, v * L.curve F.component t 1) ∈
          openRoundDisc (x₀, 0) (K * r) := fun v hv => by
        have hvy : |v * L.curve F.component t 1| ≤ |C| * r * (|Y| + 1) := by
          rw [abs_mul]
          refine mul_le_mul (hv.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hr.le)) ?_
            (abs_nonneg _) (by positivity)
          exact ((Real.norm_eq_abs _).symm.le.trans (hY _ (Ioo_subset_Icc_self ht))).trans
            ((le_abs_self Y).trans (by linarith))
        show (L.curve F.component t 0 - x₀) ^ 2 + (v * L.curve F.component t 1 - 0) ^ 2 <
          (K * r) ^ 2
        rw [sub_zero]
        have e₁ := sq_lt_sq.2 (hx.trans_le (le_abs_self r))
        have e₂ := sq_le_sq.2 (hvy.trans (le_abs_self _))
        have : 0 ≤ |C| * (|Y| + 1) := by positivity
        nlinarith
      exact ⟨key _ hs', key _ hτ'⟩)
    h₀ (by rw [hV]; exact neg_ne_zero.2 he.ne') hP.speed.ne
    (fun t _ hR hz => hP.unique _ hR hz) fun i t ht hy => by
      exfalso
      have hyR := abs_apply_one_le ht
      rw [hy, abs_mul, abs_of_pos (F.radius_pos.trans F.radius_lt_height), hP.angle τ hτ,
        Real.cos_pi_div_two, zero_add] at hyR
      exact hyR.not_gt (hP.above τ hτ _ (F.abs_apply_zero_le ht))
  refine ⟨c, c', h₁, h₂, h₃, h₄, ?_⟩
  have hX := hT.second_mul_apply_zero_neg hu
  have hT₀ := mul_pos_of_neg_of_neg hP.speed (neg_neg_of_pos he)
  convert hcs using 2
  rw [hV, mul_pos_iff_of_pos_left hT₀]
  exact ⟨fun hn => pos_of_mul_neg_left hX hn.le, fun hp => neg_of_mul_neg_right hX hp.le⟩

end Link.FarArc

end Canon

end

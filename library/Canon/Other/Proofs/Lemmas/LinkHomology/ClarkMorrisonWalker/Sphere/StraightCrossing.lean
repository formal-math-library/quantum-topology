import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.WindowMotion
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.LineJumps
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Sphere.FingerProfile
import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.Lemmas.Knot.CapMoves

/-!
# Straight crossings of a line

A plain crossing of a vertical segment is moved to the origin of the plane, and the strand there
is made straight and higher than the rest of the link. A meridian of the crossing stays off all
stages, so it is forgotten when the meridians of straight crossings are.

## Main definitions

* `SphereIsotopy.ofAmbient`, `Link.IsStraightCrossing`.

## Main results

* `ClarkMorrisonWalker.isForgotten_meridianLoop_of_straight`.
-/

noncomputable section

open Set Function Filter
open scoped ContDiff Topology
open Real (smoothTransition sin cos)
open scoped Real

namespace Canon

open SphereTurn SphereIsotopy FingerProfile

namespace SphereIsotopy

/-- The isotopy that an ambient isotopy of space gives. -/
def ofAmbient (A : Link) (ψ : AmbientIsotopy) :
    SphereIsotopy A.toSphereLink (A.move ψ).toSphereLink :=
  SphereIsotopy.ofFamily (A := A) (B := A.move ψ) (Equiv.refl _)
    (fun i s t => ψ.toFun (smoothTransition s) (A.curve i t))
    (fun i => (ψ.smooth.comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
      ((A.smooth i).comp contDiff_snd)) :))
    (fun i s t => congrArg (ψ.toFun _) (A.periodic i t))
    (fun i s t h => by
      refine A.deriv_ne_zero i t ?_
      have hd : DifferentiableAt ℝ (fun u => ψ.toFun (smoothTransition s) (A.curve i u)) t :=
        ((ψ.smooth_at _).comp (A.smooth i)).differentiable (by simp) t
      have hc := (((ψ.smooth_inv.comp (contDiff_const (c := smoothTransition s) |>.prodMk
        contDiff_id)).differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      rw [h, map_zero] at hc
      simpa [Function.comp_def, ψ.left_inv] using hc.deriv)
    (fun i j s t t' h => A.eq_imp i j t t' (ψ.injective_at _ h))
    (fun i s hs => funext fun t => by rw [smoothTransition.zero_of_nonpos hs, ψ.map_zero])
    (fun i s t hs => by
      rw [smoothTransition.one_of_one_le hs]
      rfl)

theorem ofAmbient_curve (A : Link) (ψ : AmbientIsotopy) (i : Fin A.numComponents) (s t : ℝ) :
    (ofAmbient A ψ).curve i s t = (toSphereThree (ψ.toFun (smoothTransition s) (A.curve i t))).1 :=
  rfl

theorem avoidsPole_ofAmbient (A : Link) (ψ : AmbientIsotopy) : (ofAmbient A ψ).AvoidsPole :=
  fun _ _ _ => toSphereThree_ne_pole _

end SphereIsotopy

namespace SphereTurn

theorem meridianLoop_eq (x a b : ℝ) : meridianLoop x a b = fun s =>
    lineLoop (x, a) (2 * s) + lineLoop (x, b) (2 - 2 * s) - pole := by
  rw [meridianLoop, joinLoops_eq_add_sub (isRestingPath_lineLoop _).eq_of_one_le fun s hs =>
    (isRestingPath_lineLoop _).eq_of_one_le _ (by linarith)]
  funext s
  rw [show 1 - (2 * s - 1) = 2 - 2 * s by ring]

theorem toSphereThree_ne_meridianLoop {x a b : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (ha : (p 0, p 1) ≠ (x, a)) (hb : (p 0, p 1) ≠ (x, b)) (s : ℝ) :
    (toSphereThree p).1 ≠ meridianLoop x a b s := by
  rw [meridianLoop, joinLoops]
  split_ifs
  exacts [toSphereThree_ne_vertPoint ha _, toSphereThree_ne_vertPoint hb _]

theorem contDiff_meridianLoop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {fx fa fb fs : E → ℝ} (hx : ContDiff ℝ ∞ fx) (ha : ContDiff ℝ ∞ fa) (hb : ContDiff ℝ ∞ fb)
    (hs : ContDiff ℝ ∞ fs) : ContDiff ℝ ∞ fun z => meridianLoop (fx z) (fa z) (fb z) (fs z) := by
  simp only [meridianLoop_eq]
  have h : ∀ {fy ft : E → ℝ}, ContDiff ℝ ∞ fy → ContDiff ℝ ∞ ft →
      ContDiff ℝ ∞ fun z => lineLoop (fx z, fy z) (ft z) := fun hy ht =>
    (contDiff_vertPoint.comp ((hx.prodMk hy).prodMk
      ((contDiff_const (c := π)).mul (smoothTransition.contDiff.comp ht))) :)
  exact ((h ha (contDiff_const.mul hs)).add
    (h hb (contDiff_const.sub (contDiff_const.mul hs)))).sub contDiff_const

theorem isRestingPath_meridianLoop (x a b : ℝ) : IsRestingPath (meridianLoop x a b) := by
  refine ⟨contDiff_meridianLoop contDiff_const contDiff_const contDiff_const contDiff_id,
    fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · rw [meridianLoop, joinLoops]
    split_ifs <;> exact norm_vertPoint _ _
  · rw [meridianLoop, joinLoops, if_pos (by linarith)]
    exact (isRestingPath_lineLoop _).eq_of_nonpos _ (by linarith)
  · rw [meridianLoop, joinLoops, if_neg (by linarith)]
    exact (isRestingPath_lineLoop _).eq_of_nonpos _ (by linarith)

end SphereTurn

namespace Link

/-- The origin of the plane is a plain crossing of the segment `{0} × [a, b]`, the strand there
is straight at the height `-1`, and nothing is higher. -/
structure IsStraightCrossing (A : Link) (k : Fin A.numComponents) (t₀ d a b : ℝ) : Prop where
  width_pos : 0 < d
  width_lt : d < 1 / 2
  lt_zero : a < 0
  zero_lt : 0 < b
  curve_eq : ∀ o ∈ Icc (-d) d, A.curve k (t₀ + o) = !₂[A.curve k (t₀ + o) 0, 0, -1]
  deriv_ne_zero : ∀ o ∈ Icc (-d) d, deriv (fun t => A.curve k t 0) (t₀ + o) ≠ 0
  apply_zero : A.curve k t₀ 0 = 0
  apply_two_le : ∀ i t, A.curve i t 2 ≤ -1
  eq_of_mem : ∀ i t, A.curve i t 0 = 0 → A.curve i t 1 ∈ Icc a b →
    i = k ∧ ∃ m : ℤ, t = t₀ + m

variable {A : Link}

theorem IsPlainCrossing.shadow_ne_end {i : Fin A.numComponents} {t₀ a b : ℝ}
    (h : A.IsPlainCrossing i t₀ a b) (j : Fin A.numComponents) (t : ℝ) :
    A.shadow j t ≠ ((A.shadow i t₀).1, a) ∧ A.shadow j t ≠ ((A.shadow i t₀).1, b) :=
  ⟨h.shadow_ne ⟨le_rfl, (h.lt_snd.trans h.snd_lt).le⟩ h.lt_snd.ne j t,
    h.shadow_ne ⟨(h.lt_snd.trans h.snd_lt).le, le_rfl⟩ h.snd_lt.ne' j t⟩

theorem exists_apply_two_bound (A : Link) : ∃ C, ∀ i t, A.curve i t 2 ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_iUnion fun i => (A.periodic i).compact_of_continuous one_ne_zero
    (A.smooth i).continuous).isBounded.exists_norm_le
  exact ⟨C, fun i t => (le_abs_self _).trans ((PiLp.norm_apply_le _ 2).trans
    (hC _ (mem_iUnion.2 ⟨i, t, rfl⟩)))⟩

theorem not_isOutside_add {k : Fin A.numComponents} {r w o : ℝ} (hw : w < 1) (ho : o ∈ Icc 0 w)
    {t : ℝ} (m : ℤ) (ht : t = r + o + m) : ¬A.IsOutside k r w k t := fun h => by
  have hf : Int.fract (t - r) = o := by
    rw [ht, show r + o + (m : ℝ) - r = o + m by ring, Int.fract_add_intCast,
      Int.fract_eq_self.2 ⟨ho.1, ho.2.trans_lt hw⟩]
  linarith [h rfl, ho.2]

/-- Where the derivative does not vanish the function is injective. -/
theorem injOn_of_deriv_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ}
    (h : ∀ t ∈ Icc p q, deriv f t ≠ 0) : InjOn f (Icc p q) := fun u hu v hv e => by
  by_contra hne
  obtain ⟨x, y, hxy, hx, hy, e'⟩ : ∃ x y, x < y ∧ x ∈ Icc p q ∧ y ∈ Icc p q ∧ f x = f y := by
    rcases lt_or_gt_of_ne hne with h' | h'
    exacts [⟨u, v, h', hu, hv, e⟩, ⟨v, u, h', hv, hu, e.symm⟩]
  obtain ⟨z, hz, hz'⟩ := exists_deriv_eq_zero hxy hf.continuousOn e'
  exact h z ⟨hx.1.trans hz.1.le, hz.2.le.trans hy.2⟩ hz'

/-- Around a plain crossing at the origin of the plane the shadow of the strand is regular across
the axis and met by nothing else. -/
theorem IsPlainCrossing.exists_window {k : Fin A.numComponents} {t₀ a b : ℝ}
    (h : A.IsPlainCrossing k t₀ a b) :
    ∃ d ∈ Ioo (0 : ℝ) (1 / 2), (∀ o ∈ Icc (-d) d, deriv (fun t => A.curve k t 0) (t₀ + o) ≠ 0) ∧
      InjOn (fun o => A.curve k (t₀ + o) 0) (Icc (-d) d) ∧
      ∀ o ∈ Icc (-d) d, ∀ j t, A.shadow j t = A.shadow k (t₀ + o) →
        j = k ∧ ∃ m : ℤ, t = t₀ + o + m := by
  have hx : ContDiff ℝ ∞ fun t => A.curve k t 0 := contDiff_euclidean.1 (A.smooth k) 0
  obtain ⟨ε, hε, hne⟩ := Metric.eventually_nhds_iff.1
    (((contDiff_infty_iff_deriv.1 hx).2.continuous).continuousAt.eventually_ne h.deriv_ne_zero)
  obtain ⟨d₁, hd₁, hd₁', hd₁''⟩ : ∃ d₁, 0 < d₁ ∧ d₁ < ε ∧ d₁ < 1 / 2 :=
    ⟨min ε (1 / 2) / 2, by positivity, by linarith [min_le_left ε (1 / 2 : ℝ)],
      by linarith [min_le_right ε (1 / 2 : ℝ)]⟩
  have hd : ∀ o ∈ Icc (-d₁) d₁, deriv (fun t => A.curve k t 0) (t₀ + o) ≠ 0 := fun o ho =>
    hne (by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact (abs_le.2 ⟨ho.1, ho.2⟩).trans_lt hd₁')
  have hinj : InjOn (fun o => A.curve k (t₀ + o) 0) (Icc (-d₁) d₁) := fun u hu v hv e =>
    add_left_cancel (injOn_of_deriv_ne_zero hx.continuous (p := t₀ - d₁) (q := t₀ + d₁)
      (fun t ht => by simpa using hd (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      ⟨by linarith [hu.1], by linarith [hu.2]⟩ ⟨by linarith [hv.1], by linarith [hv.2]⟩ e)
  -- the rest of the shadow is away from the crossing
  let D : Fin A.numComponents → Set ℝ := fun j =>
    if j = k then Icc (t₀ + d₁) (t₀ + 1 - d₁) else Icc t₀ (t₀ + 1)
  have hK : IsClosed (⋃ j, A.shadow j '' D j) :=
    (isCompact_iUnion fun j => (show IsCompact (D j) by
      simp only [D]; split_ifs <;> exact isCompact_Icc).image
        (A.contDiff_shadow j).continuous).isClosed
  have hmem : A.shadow k t₀ ∉ ⋃ j, A.shadow j '' D j := fun hm => by
    obtain ⟨j, t, ht, e⟩ := mem_iUnion.1 hm
    obtain ⟨rfl, m, rfl⟩ := h.eq_of_mem j t (by rw [e])
      (by rw [e]; exact ⟨h.lt_snd.le, h.snd_lt.le⟩)
    simp only [D, if_true, mem_Icc] at ht
    have h1 : (0 : ℝ) < m := by linarith
    have h2 : (m : ℝ) < 1 := by linarith
    have h3 : 0 < m := by exact_mod_cast h1
    have h4 : m < 1 := by exact_mod_cast h2
    omega
  obtain ⟨ε', hε', hball⟩ := Metric.eventually_nhds_iff.1
    (((A.contDiff_shadow k).continuous.continuousAt (x := t₀)).eventually
      (hK.isOpen_compl.mem_nhds hmem))
  refine ⟨min d₁ (ε' / 2), ⟨lt_min hd₁ (by linarith), (min_le_left _ _).trans_lt hd₁''⟩,
    fun o ho => hd o (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _) ho),
    hinj.mono (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)),
    fun o ho j t e => ?_⟩
  set f := Int.fract (t - t₀)
  have ht : A.shadow j (t₀ + f) = A.shadow j t := by
    rw [show t₀ + f = t + ((-⌊t - t₀⌋ : ℤ) : ℝ) by simp only [f, Int.fract]; push_cast; ring]
    exact A.shadow_add_int j t _
  have hf0 := Int.fract_nonneg (t - t₀)
  have hf1 := Int.fract_lt_one (t - t₀)
  have hout : A.shadow k (t₀ + o) ∉ ⋃ j, A.shadow j '' D j := hball (y := t₀ + o) (by
    rw [Real.dist_eq, add_sub_cancel_left]
    exact (abs_le.2 ⟨ho.1, ho.2⟩).trans_lt (by linarith [min_le_right d₁ (ε' / 2)]))
  obtain rfl : j = k := by
    by_contra hj
    refine hout (mem_iUnion.2 ⟨j, t₀ + f, ?_, ht.trans e⟩)
    simp only [D, if_neg hj]
    exact ⟨by linarith, by linarith⟩
  refine ⟨rfl, ?_⟩
  have hnot : ¬(d₁ ≤ f ∧ f ≤ 1 - d₁) := fun hh => hout (mem_iUnion.2 ⟨j, t₀ + f, by
    simp only [D, if_true]
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩, ht.trans e⟩)
  have ho' := Icc_subset_Icc (neg_le_neg (min_le_left d₁ (ε' / 2))) (min_le_left _ _) ho
  obtain ⟨o', ho'', m, hm⟩ : ∃ o' ∈ Icc (-d₁) d₁, ∃ m : ℤ, t = t₀ + o' + m := by
    rcases lt_or_ge f d₁ with h' | h'
    · exact ⟨f, ⟨by linarith, h'.le⟩, ⌊t - t₀⌋, by simp only [f, Int.fract]; ring⟩
    · exact ⟨f - 1, ⟨by linarith [lt_of_not_ge fun h'' => hnot ⟨h', h''⟩], by linarith⟩,
        ⌊t - t₀⌋ + 1, by simp only [f, Int.fract]; push_cast; ring⟩
  refine ⟨m, ?_⟩
  rw [hm, A.shadow_add_int] at e
  rw [hm, hinj ho'' ho' (congrArg Prod.fst e)]

end Link

namespace ClarkMorrisonWalker

variable {R : Type} [CommRing R] {u : Rˣ}
  {hsq : ∀ X : DrawnDiagram, IsSquareZero R u X.diagram}
  {cls : ∀ X Y : DrawnDiagram, (X.link ⟶ Y.link) →
    (X.disorientedKh (hsq X) ⟶ Y.disorientedKh (hsq Y))}
  {A : Link}

/-- A plain crossing at the origin of the plane, with the link below the height `-1`, is made
straight. -/
theorem isForgotten_meridianLoop_of_straight_at_origin {k : Fin A.numComponents} {t₀ a b : ℝ}
    (h : A.IsPlainCrossing k t₀ a b) (hc : A.shadow k t₀ = 0) (hz : ∀ i t, A.curve i t 2 < -1)
    (H : ∀ (B : Link) k t₀ d a b, B.IsStraightCrossing k t₀ d a b →
      IsForgotten cls B (meridianLoop 0 a b)) :
    IsForgotten cls A (meridianLoop 0 a b) := by
  obtain ⟨d, ⟨hd0, hd1⟩, hd, hinj, huniq⟩ := h.exists_window
  let α : ℝ → ℝ := fun o => rise (-d / 2) (-d / 4) (o - d)
  let β : ℝ → ℝ := fun o => rise (-3 * d / 4) (-d / 2) (o - d)
  let l : ℝ → ℝ := fun s => smoothTransition (2 * s)
  let m : ℝ → ℝ := fun s => smoothTransition (2 * s - 1)
  let c : ℝ → EuclideanSpace ℝ (Fin 3) := fun o => A.curve k (t₀ - d + o)
  let G : ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun s o =>
    !₂[c o 0, (1 - α o * m s) * c o 1, (1 - β o * l s) * c o 2 - β o * l s]
  have ha : a < 0 := by simpa [hc] using h.lt_snd
  have hb : 0 < b := by simpa [hc] using h.snd_lt
  have hmem : ∀ {o}, o ∈ Icc 0 (2 * d) → o - d ∈ Icc (-d) d := fun ho =>
    ⟨by linarith [ho.1], by linarith [ho.2]⟩
  have hαβ : ∀ {o}, d * (3 / 4) ≤ |o - d| → α o = 0 ∧ β o = 0 := fun ho =>
    ⟨rise_of_le_abs (by linarith) (by linarith) (by linarith),
      rise_of_le_abs (by linarith) (by linarith) (by linarith)⟩
  have hG0 : ∀ s o, α o * m s = 0 → β o * l s = 0 → G s o = c o := fun s o e₁ e₂ => by
    ext j
    fin_cases j <;> simp [G, e₁, e₂]
  have hsm : ContDiff ℝ ∞ (uncurry G) := by
      have hc' : ContDiff ℝ ∞ fun z : ℝ × ℝ => c z.2 :=
        (A.smooth k).comp (contDiff_const.add contDiff_snd)
      have hα : ContDiff ℝ ∞ fun z : ℝ × ℝ => α z.2 * m z.1 :=
        ((contDiff_rise _ _).comp (contDiff_snd.sub contDiff_const)).mul
          (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const))
      have hβ : ContDiff ℝ ∞ fun z : ℝ × ℝ => β z.2 * l z.1 :=
        ((contDiff_rise _ _).comp (contDiff_snd.sub contDiff_const)).mul
          (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_fst))
      have hcj := contDiff_euclidean.1 hc'
      refine contDiff_euclidean.2 fun j => ?_
      fin_cases j <;> simp [uncurry_def, G]
      exacts [hcj 0, (contDiff_const.sub hα).mul (hcj 1),
        ((contDiff_const.sub hβ).mul (hcj 2)).sub hβ]
  have hw : A.IsWindowMotion k (t₀ - d) (2 * d) (d / 4) G := by
    refine ⟨by linarith, by linarith, by linarith, hsm, fun s o ho hδ => ?_, fun s o ho hG => ?_,
      fun s o₁ ho₁ o₂ ho₂ e => ?_, fun s o ho i t ht e => ?_⟩
    · have habs : d * (3 / 4) ≤ |o - d| := by
        rcases hδ with hδ | hδ
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      exact hG0 s o (by rw [(hαβ habs).1, zero_mul]) (by rw [(hαβ habs).2, zero_mul])
    · have hdiff : DifferentiableAt ℝ (G s) o :=
        ((hsm.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) o :)
      have h0 : HasDerivAt (fun o => G s o 0) (deriv (G s) o 0) o :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt o
          hdiff.hasDerivAt :)
      refine hd (o - d) (hmem (Ioo_subset_Icc_self ho)) ?_
      have h1 : deriv (fun o => A.curve k (t₀ - d + o) 0) o = 0 :=
        h0.deriv.trans (by rw [hG]; rfl)
      rw [deriv_comp_const_add (fun t => A.curve k t 0)] at h1
      rwa [show t₀ + (o - d) = t₀ - d + o by ring]
    · have e₀ : c o₁ 0 = c o₂ 0 := congrArg (fun v => v 0) e
      have := hinj (hmem ho₁) (hmem ho₂) (by
        simp only [c] at e₀
        simpa [show t₀ + (o₁ - d) = t₀ - d + o₁ by ring,
          show t₀ + (o₂ - d) = t₀ - d + o₂ by ring] using e₀)
      linarith
    · rcases eq_or_ne (α o * m s) 0 with h0 | h0
      · obtain ⟨rfl, n, hn⟩ := huniq (o - d) (hmem ho) i t (by
          rw [Link.shadow, ← e, show t₀ + (o - d) = t₀ - d + o by ring]
          simp [G, h0, c, Link.shadow])
        exact Link.not_isOutside_add (by linarith) ho n (by rw [hn]; ring) ht
      · obtain ⟨hα, hm⟩ := mul_ne_zero_iff.1 h0
        have hβ : β o = 1 := by
          refine rise_of_abs_le (by linarith) (by linarith) (le_of_lt ?_)
          by_contra hcon
          exact hα (rise_of_le_abs (by linarith) (by linarith) (by linarith [not_lt.1 hcon]))
        have hl : l s = 1 := smoothTransition.one_of_one_le (by
          by_contra hcon
          exact hm (smoothTransition.zero_of_nonpos (by linarith [not_le.1 hcon])))
        have e₂ : G s o 2 = A.curve i t 2 := congrArg (fun v => v 2) e
        simp [G, hβ, hl] at e₂
        linarith [hz i t]
  have h0 : ∀ s, s ≤ 0 → ∀ o ∈ Icc 0 (2 * d), G s o = A.curve k (t₀ - d + o) := fun s hs o _ =>
    hG0 s o (by simp [m, smoothTransition.zero_of_nonpos (show 2 * s - 1 ≤ 0 by linarith)])
      (by simp [l, smoothTransition.zero_of_nonpos (show 2 * s ≤ 0 by linarith)])
  have h1 : ∀ s, 1 ≤ s → ∀ o ∈ Icc 0 (2 * d), G s o = G 1 o := fun s hs o _ => by
    simp only [G, m, l, smoothTransition.one_of_one_le (show 1 ≤ 2 * s - 1 by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * s by linarith),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 - 1 by norm_num),
      smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 2 * 1 by norm_num)]
  -- the meridian misses all stages
  have hcenter : c d = !₂[0, 0, c d 2] := by
    have e : A.shadow k t₀ = 0 := hc
    simp only [Link.shadow, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at e
    ext j
    fin_cases j <;> simp [c, e]
  have hc0 : A.curve k t₀ 0 = 0 := congrArg Prod.fst hc
  have hzero : ∀ {o}, o ∈ Icc 0 (2 * d) → c o 0 = 0 → o = d := fun {o} ho e => by
    have h' := hinj (hmem ho) (show (0 : ℝ) ∈ Icc (-d) d from ⟨by linarith, hd0.le⟩) (by
      simp only [c] at e
      simp only [add_zero, show t₀ + (o - d) = t₀ - d + o by ring, e, hc0])
    linarith
  have hoff : ∀ i s t, ((hw.curve i s t 0, hw.curve i s t 1) : ℝ × ℝ) ≠ (0, a) ∧
      ((hw.curve i s t 0, hw.curve i s t 1) : ℝ × ℝ) ≠ (0, b) := by
    intro i s t
    rcases hw.curve_cases i s t with ⟨-, hm, e⟩ | ⟨-, e⟩
    · simp only [e, G, ne_eq, Prod.mk.injEq]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      constructor <;> rintro ⟨e₀, e₁⟩
      all_goals rw [hzero hm e₀, hcenter] at e₁
      all_goals simp at e₁
      all_goals linarith
    · rw [e]
      simpa [Link.shadow, hc0] using h.shadow_ne_end i t
  have hg : (hw.isotopy h0 h1).AvoidsPole := hw.avoidsPole_isotopy
  refine (isForgotten_iff_of_isotopy hg (isRestingPath_meridianLoop 0 a b) fun i τ s t => ?_).1 ?_
  · refine (hw.isotopy_apply i τ t).trans_ne ?_
    exact toSphereThree_ne_meridianLoop (hoff i τ t).1 (hoff i τ t).2 s
  -- the last stage is straight
  have hl1 : l 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hm1 : m 1 = 1 := smoothTransition.one_of_one_le (by norm_num)
  have hnear : ∀ o ∈ Icc (-(d / 4)) (d / 4),
      hw.curve k 1 (t₀ + o) = !₂[A.curve k (t₀ + o) 0, 0, -1] := fun o ho => by
    rw [show t₀ + o = t₀ - d + (o + d) by ring,
      hw.curve_window 1 ⟨by linarith [ho.1], by linarith [ho.2]⟩]
    have h₁ : rise (-d / 2) (-d / 4) o = 1 :=
      rise_of_abs_le (by linarith) (by linarith) ((abs_le.2 ho).trans (by linarith))
    have h₂ : rise (-(3 * d) / 4) (-d / 2) o = 1 :=
      rise_of_abs_le (by linarith) (by linarith) ((abs_le.2 ho).trans (by linarith))
    simp [G, c, hl1, hm1, α, β, h₁, h₂]
  have hx1 : ∀ t, hw.curve k 1 t 0 = A.curve k t 0 := fun t => by
    rcases hw.curve_cases k 1 t with ⟨-, hm, e⟩ | ⟨-, e⟩ <;> rw [e]
    simp [G, c, apply_add_fract (A.periodic k)]
  refine H (hw.stage 1) k t₀ (d / 4) a b ⟨by linarith, by linarith, ha, hb, fun o ho => ?_,
    fun o ho => ?_, ?_, fun i t => ?_, fun i t e₀ e₁ => ?_⟩
  · show hw.curve k 1 (t₀ + o) = !₂[hw.curve k 1 (t₀ + o) 0, 0, -1]
    rw [hx1, hnear o ho]
  · show deriv (fun t => hw.curve k 1 t 0) (t₀ + o) ≠ 0
    simp only [hx1]
    exact hd o ⟨by linarith [ho.1], by linarith [ho.2]⟩
  · show hw.curve k 1 t₀ 0 = 0
    rw [hx1]
    exact congrArg Prod.fst hc
  · show hw.curve i 1 t 2 ≤ -1
    rcases hw.curve_cases i 1 t with ⟨-, -, e⟩ | ⟨-, e⟩ <;> rw [e]
    · simp only [G, hl1, mul_one]
      have := rise_mem (-3 * d / 4) (-d / 2) (Int.fract (t - (t₀ - d)) - d)
      simp only [Matrix.cons_val]
      nlinarith [hz k (t₀ - d + Int.fract (t - (t₀ - d))), this.1, this.2]
    · exact (hz i t).le
  · change hw.curve i 1 t 0 = 0 at e₀
    change hw.curve i 1 t 1 ∈ Icc a b at e₁
    rcases hw.curve_cases i 1 t with ⟨hi, hm, e⟩ | ⟨-, e⟩ <;> rw [e] at e₀ e₁
    · have := hzero hm (by simpa [G] using e₀)
      refine ⟨hi, ⌊t - (t₀ - d)⌋, ?_⟩
      rw [Int.fract] at this
      linarith
    · exact h.eq_of_mem i t (by simpa [Link.shadow, hc0] using e₀) e₁

/-- The meridians of plain crossings are forgotten when those of straight crossings are. -/
theorem isForgotten_meridianLoop_of_straight {i : Fin A.numComponents} {t₀ a b : ℝ}
    (h : A.IsPlainCrossing i t₀ a b)
    (H : ∀ (B : Link) k t₀ d a b, B.IsStraightCrossing k t₀ d a b →
      IsForgotten cls B (meridianLoop 0 a b)) :
    IsForgotten cls A (meridianLoop (A.shadow i t₀).1 a b) := by
  obtain ⟨C, hC⟩ := A.exists_apply_two_bound
  set p := A.shadow i t₀ with hp
  let v : EuclideanSpace ℝ (Fin 3) := !₂[-p.1, -p.2, -C - 2]
  let B := A.move (CapMoves.translate v)
  let P : ℝ → ℝ → EuclideanSpace ℝ (Fin 4) := fun τ s => meridianLoop
    (p.1 - smoothTransition τ * p.1) (a - smoothTransition τ * p.2) (b - smoothTransition τ * p.2) s
  have hcur : ∀ j t, B.curve j t = A.curve j t + v := fun j t => CapMoves.translate_apply _ _
  have hsh : ∀ j t, B.shadow j t = A.shadow j t - p := fun j t => by
    rw [Link.shadow, hcur]
    simp [v, Link.shadow, Prod.ext_iff, sub_eq_add_neg]
  have hsh₀ : B.shadow i t₀ = 0 := (hsh i t₀).trans (sub_self p)
  have hB : B.IsPlainCrossing i t₀ (a - p.2) (b - p.2) := by
    refine ⟨?_, ?_, ?_, fun j t e₀ e₁ => h.eq_of_mem j t ?_ ?_⟩
    · refine (congrArg (deriv · t₀) (show (fun t => (B.shadow i t).1) =
        fun t => (A.shadow i t).1 - p.1 from
          funext fun t => congrArg Prod.fst (hsh i t))).trans_ne ?_
      rw [deriv_sub_const]
      exact h.deriv_ne_zero
    · exact (sub_neg.2 h.lt_snd).trans_eq (congrArg Prod.snd hsh₀).symm
    · exact (congrArg Prod.snd hsh₀).trans_lt (sub_pos.2 h.snd_lt)
    · have := ((congrArg Prod.fst (hsh j t)).symm.trans e₀).trans (congrArg Prod.fst hsh₀)
      simpa [sub_eq_zero] using this
    · rw [show (B.shadow j t).2 = (A.shadow j t).2 - p.2 from congrArg Prod.snd (hsh j t)] at e₁
      exact ⟨by linarith [e₁.1], by linarith [e₁.2]⟩
  have key := isForgotten_iff_transport (cls := cls) (A := A) (B := B)
    (avoidsPole_ofAmbient A _) (P := P) ?_ (fun τ s => ?_) (fun τ s hs => ?_) (fun τ s hs => ?_)
    (fun j τ s t => ?_) (fun τ hτ => ?_) (fun τ hτ => ?_)
  · have e0 : P 0 = meridianLoop p.1 a b := by
      simp [P, smoothTransition.zero]
    have e1 : P 1 = meridianLoop 0 (a - p.2) (b - p.2) := by
      simp [P, smoothTransition.one]
    rw [e0, e1] at key
    exact key.1 (isForgotten_meridianLoop_of_straight_at_origin hB
      hsh₀ (fun j t => by
        rw [hcur]
        simp only [v, PiLp.add_apply]
        linarith [hC j t, show (!₂[-p.1, -p.2, -C - 2] : EuclideanSpace ℝ (Fin 3)) 2 = -C - 2
          from rfl]) H)
  · have hσ : ContDiff ℝ ∞ fun z : ℝ × ℝ => smoothTransition z.1 :=
      smoothTransition.contDiff.comp contDiff_fst
    exact contDiff_meridianLoop (contDiff_const.sub (hσ.mul contDiff_const))
      (contDiff_const.sub (hσ.mul contDiff_const)) (contDiff_const.sub (hσ.mul contDiff_const))
      contDiff_snd
  · exact (isRestingPath_meridianLoop _ _ _).norm_eq s
  · exact (isRestingPath_meridianLoop _ _ _).eq_of_nonpos s hs
  · exact (isRestingPath_meridianLoop _ _ _).eq_of_one_le s hs
  · refine (ofAmbient_curve A _ j τ t).trans_ne ?_
    have hn := h.shadow_ne_end j t
    rw [← hp] at hn
    simp only [Link.shadow, ne_eq, Prod.mk.injEq] at hn
    refine toSphereThree_ne_meridianLoop ?_ ?_ s <;>
      simp [CapMoves.translate, AmbientIsotopy.ofFlow, v, Prod.mk.injEq] <;> intro e
    · exact fun e' => hn.1 ⟨by linarith, by linarith⟩
    · exact fun e' => hn.2 ⟨by linarith, by linarith⟩
  · funext s; simp [P, smoothTransition.zero_of_nonpos hτ, smoothTransition.zero]
  · funext s; simp [P, smoothTransition.one_of_one_le hτ, smoothTransition.one]

end ClarkMorrisonWalker

end Canon

end

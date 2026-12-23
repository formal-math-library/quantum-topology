import Canon.Other.Proofs.FiniteType.Vassiliev
import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.CancellingLayers
import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic
import Canon.Other.Proofs.Lemmas.Knot.SameImage

/-!
# Layers put into a knot

A knot that sees a braid in the box lets other strands take its place. Layers with double points
give singular knots, whose resolutions are the layers with signs; so an invariant of order `n`
is, as a function of the layers, of order `n`, and lets layers cancel their inverses.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function
open Real (smoothTransition)

namespace Canon.BraidWord

private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {w : BraidWord m} {K : Knot}

/-- The curve of the knot with other strands in the box. -/
def relinked (K : Knot) (w : BraidWord m) (P : Fin m → ℝ → V) (t : ℝ) : V :=
  relink id (strand w) P (K.curve t)

variable (h : SeesBraid id w fun _ : Fin 1 => K.curve) {P : Fin m → ℝ → V}

include h

lemma relinked_strand (P : Fin m → ℝ → V) (p : Fin m) {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : K.curve t = strand w p z) : relinked K w P t = P p z := by
  rw [relinked, ht]
  exact h.relink_strand P p hz

omit h in
lemma relinked_outside (P : Fin m → ℝ → V) {t : ℝ} (ht : K.curve t ∉ box m) :
    relinked K w P t = K.curve t :=
  SeesBraid.relink_of_notMem (e := id) P (by simpa using ht)

lemma strand_or_outside (t : ℝ) :
    (∃ p z, z ∈ Icc (0 : ℝ) 1 ∧ K.curve t = strand w p z) ∨ K.curve t ∉ box m := by
  simpa using h.inside_or_outside 0 t

lemma eventually_strand {p : Fin m} {z₀ t₀ : ℝ} (ht₀ : K.curve t₀ = strand w p z₀) :
    ∀ᶠ t in 𝓝 t₀, (K.curve t ∈ box m → K.curve t = strand w p (K.curve t 2)) ∧
      (K.curve t ∉ box m → K.curve t 2 ∉ Ioo (0 : ℝ) 1) := by
  obtain ⟨y, -, -, hev⟩ := h.exists_chart (i := 0) (by simpa using ht₀)
  filter_upwards [hev] with t ⟨e, a, b⟩
  have e' : K.curve t = y t := e
  rw [e']
  exact ⟨a, b⟩

lemma eventually_relinked (hP : IsGraphs P) {p : Fin m} {z₀ t₀ : ℝ}
    (ht₀ : K.curve t₀ = strand w p z₀) : relinked K w P =ᶠ[𝓝 t₀]
      fun t => K.curve t + (P p (K.curve t 2) - strand w p (K.curve t 2)) := by
  filter_upwards [eventually_strand h ht₀] with t ⟨hin, hout⟩
  by_cases hb : K.curve t ∈ box m
  · rw [relinked_strand h P p hb.2.2 (hin hb), ← hin hb, add_sub_cancel]
  · rw [relinked_outside P hb, hP.straight p _ (hout hb),
      strand_eq_nil w h.isPure p (hout hb), sub_self, add_zero]

lemma eventually_relinked_inside (P : Fin m → ℝ → V) {p : Fin m} {z₀ t₀ : ℝ}
    (hz : z₀ ∈ Ioo (0 : ℝ) 1) (ht₀ : K.curve t₀ = strand w p z₀) :
    relinked K w P =ᶠ[𝓝 t₀] fun t => P p (K.curve t 2) := by
  have hh : ∀ᶠ t in 𝓝 t₀, K.curve t 2 ∈ Ioo (0 : ℝ) 1 :=
    ((PiLp.continuous_apply 2 _ 2).comp K.contDiff_curve.continuous).continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simp only [Function.comp_apply, ht₀, strand_two]; exact hz))
  filter_upwards [eventually_strand h ht₀, hh] with t ⟨hin, hout⟩ ht
  have hb : K.curve t ∈ box m := by_contra fun hb => hout hb ht
  exact relinked_strand h P p hb.2.2 (hin hb)

lemma contDiff_relinked {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => relinked K w (P x.1) x.2 :=
  h.contDiff_relink hP hout 0

lemma contDiff_relinked_single (hP : IsGraphs P) : ContDiff ℝ ∞ (relinked K w P) := by
  have := contDiff_relinked h (P := fun _ => P)
    (fun p => (hP.contDiff p).comp contDiff_snd) fun _ => hP.straight
  exact this.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)

lemma deriv_relinked_ne_zero (hP : IsGraphs P) (t₀ : ℝ) : deriv (relinked K w P) t₀ ≠ 0 := by
  rcases strand_or_outside h t₀ with ⟨p, z, -, ht₀⟩ | ht₀
  · have hK := (K.contDiff_curve.differentiable (by simp) t₀).hasDerivAt
    have hz : HasDerivAt (fun t => K.curve t 2) (deriv K.curve t₀ 2) t₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t₀ hK
    set S : ℝ → V := fun z => P p z - strand w p z with hS
    have hSd := (((hP.contDiff p).sub (contDiff_strand w p)).differentiable (by simp)
      (K.curve t₀ 2)).hasDerivAt
    have hd := hK.add (hSd.scomp t₀ hz)
    rw [(eventually_relinked h hP ht₀).deriv_eq]
    have he : deriv (fun t => K.curve t + (P p (K.curve t 2) - strand w p (K.curve t 2))) t₀ =
        deriv K.curve t₀ + deriv K.curve t₀ 2 • deriv (P p - strand w p) (K.curve t₀ 2) := hd.deriv
    rw [he]
    intro e
    by_cases h2 : deriv K.curve t₀ 2 = 0
    · rw [h2, zero_smul, add_zero] at e
      exact K.deriv_curve_ne_zero t₀ e
    · have hS2 : deriv (P p - strand w p) (K.curve t₀ 2) 2 = 0 := by
        have h₁ := ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt
          (K.curve t₀ 2) hSd)
        have h₀ : HasDerivAt (fun z : ℝ => (P p z - strand w p z) 2) 0 (K.curve t₀ 2) := by
          simpa [hP.height, strand_two] using hasDerivAt_const (K.curve t₀ 2) (0 : ℝ)
        exact h₁.unique h₀
      exact h2 (by simpa [hS2] using congrArg (fun v : V => v 2) e)
  · have hev : ∀ᶠ t in 𝓝 t₀, K.curve t ∉ box m :=
      K.contDiff_curve.continuous.continuousAt.eventually
        ((isCompact_box m).isClosed.isOpen_compl.mem_nhds ht₀)
    rw [EventuallyEq.deriv_eq (hev.mono fun t ht => relinked_outside P ht :
      relinked K w P =ᶠ[𝓝 t₀] K.curve)]
    exact K.deriv_curve_ne_zero t₀

omit h in
lemma periodic_relinked (P : Fin m → ℝ → V) : Periodic (relinked K w P) 1 :=
  fun t => by simp [relinked, K.periodic_curve t]

lemma eq_or_meet (hP : IsGraphs P) {s t : ℝ} (e : relinked K w P s = relinked K w P t) :
    (s : UnitAddCircle) = t ∨ ∃ p q z, p ≠ q ∧ z ∈ Icc (0 : ℝ) 1 ∧ K.curve s = strand w p z ∧
      K.curve t = strand w q z ∧ P p z = P q z := by
  rcases strand_or_outside h s with ⟨p, y, hy, hs⟩ | hs <;>
    rcases strand_or_outside h t with ⟨q, z, hz, ht⟩ | ht
  · rw [relinked_strand h P p hy hs, relinked_strand h P q hz ht] at e
    have hyz : y = z := by rw [← hP.height p y, ← hP.height q z, e]
    subst hyz
    by_cases hpq : p = q
    · subst hpq
      exact Or.inl (K.coe_eq_of_curve_eq (hs.trans ht.symm))
    · exact Or.inr ⟨p, q, y, hpq, hy, hs, ht, e⟩
  · rw [relinked_strand h P p hy hs, relinked_outside P ht] at e
    exact absurd (e ▸ hP.mem p y hy) ht
  · rw [relinked_strand h P q hz ht, relinked_outside P hs] at e
    exact absurd (e ▸ hP.mem q z hz) hs
  · rw [relinked_outside P hs, relinked_outside P ht] at e
    exact Or.inl (K.coe_eq_of_curve_eq e)

/-- The knot with other strands in the box. -/
def relinkKnot (hP : IsStrands P) : Knot :=
  Knot.ofCurve (relinked K w P) (contDiff_relinked_single h hP.toIsGraphs) (periodic_relinked P)
    (deriv_relinked_ne_zero h hP.toIsGraphs) fun _ _ e =>
      (eq_or_meet h hP.toIsGraphs e).resolve_right fun ⟨p, q, z, hpq, hz, _, _, e'⟩ =>
        hpq (hP.injective p q z hz e')

open Classical in
/-- The type of the knot with other strands in the box. -/
def relinkType (P : Fin m → ℝ → V) : KnotType :=
  if hP : IsStrands P then (relinkKnot h hP).type else K.type

lemma relinkType_eq (hP : IsStrands P) : relinkType h P = (relinkKnot h hP).type := dif_pos hP

lemma relinkType_family {P : ℝ → Fin m → ℝ → V}
    (hP : ∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => P x.1 p x.2)
    (hs : ∀ s ∈ Icc (0 : ℝ) 1, IsStrands (P s))
    (hout : ∀ s p, ∀ z ∉ Ioo (0 : ℝ) 1, P s p z = strand ([] : BraidWord m) p z) :
    relinkType h (P 0) = relinkType h (P 1) := by
  rw [relinkType_eq h (hs 0 (by simp)), relinkType_eq h (hs 1 (by simp))]
  exact Knot.type_eq_of_family (H := fun s t => relinked K w (P s) t)
    (contDiff_relinked h hP hout) (fun u hu => ⟨relinkKnot h (hs u (by simpa using hu)), rfl⟩)
    rfl rfl

lemma exists_outside : ∃ t, K.curve t ∉ box m := by
  by_contra hall
  push Not at hall
  obtain ⟨t₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (((PiLp.continuous_apply 2 _ 2).comp K.contDiff_curve.continuous).continuousOn
      (s := Icc (0 : ℝ) 1))
  have hglob : IsLocalMax (fun t => K.curve t 2) t₀ := Eventually.of_forall fun t => by
    have h1 : K.curve (Int.fract t) = K.curve t := by
      rw [← Int.self_sub_floor]
      simpa using (K.periodic_curve.int_mul ⌊t⌋).sub_eq t
    show K.curve t 2 ≤ K.curve t₀ 2
    rw [← h1]
    exact hmax ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  rcases strand_or_outside h t₀ with ⟨p, z, -, ht₀⟩ | ht₀
  · have e : K.curve =ᶠ[𝓝 t₀] fun t => strand w p (K.curve t 2) :=
      (eventually_strand h ht₀).mono fun t ht => ht.1 (hall t)
    refine K.deriv_curve_ne_zero t₀ ?_
    have hK := (K.contDiff_curve.differentiable (by simp) t₀).hasDerivAt
    have hz : HasDerivAt (fun t => K.curve t 2) (deriv K.curve t₀ 2) t₀ :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t₀ hK
    rw [e.deriv_eq]
    exact ((((contDiff_strand w p).differentiable (by simp) _).hasDerivAt).scomp t₀ hz).deriv.trans
      (by rw [← hz.deriv, hglob.deriv_eq_zero, zero_smul])
  · exact ht₀ (hall t₀)

end Canon.BraidWord

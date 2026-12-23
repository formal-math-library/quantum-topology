import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericStability
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MorseForm
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.WindowIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A window about a Morse event in normal form

A vertical isotopy, switched on during a short window about a Morse event, puts the surface into
normal form over a disc about the origin. Then all pictures at the other times of the window are
in general position.

## Main definitions

* `LinkCobordism.HasMorseForm`.

## Main results

* `LinkCobordism.exists_morseWindow`.
-/

noncomputable section

open Set Filter Function Topology Module
open scoped ContDiff

namespace Canon

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

namespace LinkCobordism

variable {L₀ L₁ : Link} {S T : LinkCobordism L₀ L₁}

/-- Over the disc of radius `r` and within `δ` of the time `t` the surface is the graph of the
height `h` at times that are `t` plus the signed squares of the coordinates. -/
def HasMorseForm (T : LinkCobordism L₀ L₁) (t σ σ' r δ : ℝ) (h : ℝ × ℝ → ℝ) : Prop :=
  ∀ (y : EuclideanSpace ℝ (Fin 3)) (τ : ℝ), |τ - t| ≤ δ → y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
    ((y, τ) ∈ T.carrier ↔ y 2 = h (y 0, y 1) ∧ τ = t + σ * y 0 ^ 2 + σ' * y 1 ^ 2)

namespace HasMorseForm

variable {t σ σ' r δ : ℝ} {h : ℝ × ℝ → ℝ}

/-- In normal form the picture over the open disc is in general position at the other times. -/
theorem isGenericOver (hf : T.HasMorseForm t σ σ' r δ h) (hh : ContDiff ℝ ∞ h) {τ : ℝ}
    (hτ : |τ - t| < δ) (hne : τ ≠ t) :
    T.IsGenericOver τ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < r ^ 2} := by
  let q : ℝ × ℝ → ℝ := fun v => σ * v.1 ^ 2 + σ' * v.2 ^ 2
  let φ : ℝ × ℝ → SpaceTime := fun v => (!₂[v.1, v.2, h v], t + q v)
  have hφ : ContDiff ℝ ∞ φ := by
    refine ContDiff.prodMk (contDiff_euclidean.2 fun i => ?_) (by fun_prop)
    fin_cases i <;> simp <;> fun_prop
  let π : SpaceTime →L[ℝ] ℝ × ℝ :=
    ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))).comp
      (ContinuousLinearMap.fst ℝ R3 ℝ)
  have key : ∀ p ∈ T.carrier, p.2 = τ → shadowPoint p ∈ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < r ^ 2} →
      φ (shadowPoint p) = p ∧ q (shadowPoint p) = τ - t := by
    rintro ⟨x, u⟩ hp (rfl : u = τ) hU
    replace hU : x 0 ^ 2 + x 1 ^ 2 < r ^ 2 := hU
    obtain ⟨h2, hu⟩ := (hf x u hτ.le hU.le).1 hp
    refine ⟨Prod.ext (PiLp.ext fun i => ?_) ?_, ?_⟩
    · fin_cases i <;> simp [φ, shadowPoint, h2]
    · simp only [φ, q, shadowPoint]
      linarith
    · simp only [q, shadowPoint]
      linarith
  have htan : ∀ p ∈ T.carrier, p.2 = τ → shadowPoint p ∈ {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < r ^ 2} →
      (∀ u, fderiv ℝ φ (shadowPoint p) u ∈ tangentSpan T.carrier p ∧
        shadowPoint (fderiv ℝ φ (shadowPoint p) u) = u) ∧
      ∀ v ∈ tangentSpan T.carrier p, ∃ u, fderiv ℝ φ (shadowPoint p) u = v := by
    intro p hp hpτ hpU
    obtain ⟨hφp, hqp⟩ := key p hp hpτ hpU
    set v₀ := shadowPoint p
    have hd := (hφ.differentiable (by simp) v₀).hasFDerivAt
    have hmem : ∀ u, fderiv ℝ φ v₀ u ∈ tangentSpan T.carrier p := fun u => by
      have hline : HasDerivAt (fun s : ℝ => v₀ + s • u) u 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
      have hev : ∀ᶠ v in 𝓝 v₀, φ v ∈ T.carrier := by
        have h1 : ∀ᶠ v in 𝓝 v₀, v.1 ^ 2 + v.2 ^ 2 < r ^ 2 :=
          (by fun_prop : Continuous fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2).continuousAt
            |>.eventually_lt continuousAt_const hpU
        have h2 : ∀ᶠ v in 𝓝 v₀, |q v| < δ :=
          (by fun_prop : Continuous fun v : ℝ × ℝ => |q v|).continuousAt
            |>.eventually_lt continuousAt_const (by rwa [hqp])
        filter_upwards [h1, h2] with v hv hv'
        exact (hf _ _ (by simpa [φ] using hv'.le) (by simpa [φ] using hv.le)).2
          ⟨by simp, by simp [q]; ring⟩
      have h := mem_tangentSpan_of_eventually (S := T.carrier)
        (hd.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
        ((Continuous.tendsto' (f := fun s : ℝ => v₀ + s • u) (by fun_prop) 0 v₀
          (by simp)).eventually hev)
      simpa [tangentSpan, hφp] using h
    have hπ : ∀ u, shadowPoint (fderiv ℝ φ v₀ u) = u := fun u => by
      have h1 := π.hasFDerivAt.comp v₀ hd
      rw [show ⇑π ∘ φ = id from funext fun v => by simp [π, φ]] at h1
      exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L u) (h1.unique (hasFDerivAt_id v₀))
    refine ⟨fun u => ⟨hmem u, hπ u⟩, fun v hv => ?_⟩
    obtain ⟨a₀, a₁, hli, heq, -⟩ := T.exists_curves hp
    let D : (ℝ × ℝ) →ₗ[ℝ] tangentSpan T.carrier p :=
      (fderiv ℝ φ v₀).toLinearMap.codRestrict _ hmem
    have hinj : Injective D := fun u u' e => by
      rw [← hπ u, ← hπ u']
      exact congrArg shadowPoint (congrArg Subtype.val e)
    have hsurj : Surjective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [heq, ← Matrix.range_cons_cons_empty, finrank_span_eq_card hli]
      simp)).1 hinj
    obtain ⟨u, hu⟩ := hsurj ⟨v, hv⟩
    exact ⟨u, congrArg Subtype.val hu⟩
  refine ⟨fun p ⟨hp, hpτ, hpU⟩ => ⟨fun hc => ?_, fun v hv _ hv0 => ?_⟩,
    fun p ⟨hp, hpτ, hpU⟩ p' ⟨hp', hpτ', hpU'⟩ hs hne' => absurd
      (by rw [← (key p hp hpτ hpU).1, hs, (key p' hp' hpτ' hpU').1]) hne',
    fun p ⟨hp, hpτ, hpU⟩ p' ⟨hp', hpτ', hpU'⟩ p'' _ hs _ => Or.inl
      (by rw [← (key p hp hpτ hpU).1, hs, (key p' hp' hpτ' hpU').1])⟩
  · -- along the ray through the point the time changes
    set v₀ := shadowPoint p with hv₀
    have hline : HasDerivAt (fun s : ℝ => v₀ + s • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add v₀
    have h1 := (ContinuousLinearMap.snd ℝ R3 ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hφ.differentiable (by simp) v₀).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp))
    have hsq : HasDerivAt (fun s : ℝ => t + q v₀ * (1 + s) ^ 2) (2 * q v₀) 0 :=
      (((((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).const_mul (q v₀)).const_add t).congr_deriv
        (by simp; ring)
    have h2 := h1.unique (hsq.congr_of_eventuallyEq (Eventually.of_forall fun s => by
      simp [φ, q]; ring))
    have h0 := hc.2 _ (((htan p hp hpτ hpU).1 v₀).1)
    simp only [ContinuousLinearMap.coe_snd'] at h2
    rw [(key p hp hpτ hpU).2] at h2
    exact hne (by linarith)
  · obtain ⟨u, rfl⟩ := (htan p hp hpτ hpU).2 v hv
    rw [((htan p hp hpτ hpU).1 u).2] at hv0
    rw [hv0, map_zero]

/-- Near the time of the event the pictures at all other times are in general position, if at that
time only the point over the origin is special. -/
theorem exists_isGenericOver_near (hf : T.HasMorseForm t σ σ' r δ h) (hh : ContDiff ℝ ∞ h)
    (hr : 0 < r) (hδ : 0 < δ) (hgen : T.IsGenericOver t {(0 : ℝ × ℝ)}ᶜ) :
    ∃ δ' > 0, ∀ τ, τ ≠ t → |τ - t| ≤ δ' → T.IsGenericOver τ univ := by
  set U : Set (ℝ × ℝ) := {v | (r / 2) ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2}
  have hU : IsClosed U := isClosed_le continuous_const (by fun_prop)
  have hU0 : U ⊆ {(0 : ℝ × ℝ)}ᶜ := fun v hv h0 => by
    replace hv : (r / 2) ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := hv
    rw [mem_singleton_iff.1 h0] at hv
    simp only [Prod.fst_zero, Prod.snd_zero] at hv
    nlinarith
  obtain ⟨η, hη, hstab⟩ := T.exists_isGenericOver_of_small hU (hgen.mono hU0)
  refine ⟨min η (δ / 2), by positivity, fun τ hne hτ => ?_⟩
  have h1 : T.IsGenericOver τ U := hstab T (fun _ => 0) (differentiable_const _) (by simp) τ
    fun x _ => ⟨by simpa using hτ.trans (min_le_left _ _), fun v => by
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, abs_zero]
      positivity⟩
  refine (h1.union (hf.isGenericOver hh (lt_of_le_of_lt (hτ.trans (min_le_right _ _))
    (by linarith)) hne)).mono fun v _ => ?_
  rcases le_or_gt ((r / 2) ^ 2) (v.1 ^ 2 + v.2 ^ 2) with e | e
  · exact Or.inl e
  · exact Or.inr (show _ < r ^ 2 by nlinarith)

end HasMorseForm

/-- General position is carried along by one member of a vertical isotopy. -/
theorem IsGenericOver.image_vertical {τ : ℝ} {U : Set (ℝ × ℝ)} (h : S.IsGenericOver τ U)
    (P : VerticalIsotopy) (s : ℝ) {e : SpaceTime ≃ SpaceTime} (he : Differentiable ℝ e)
    (he' : Differentiable ℝ e.symm) (htime : ∀ z, (e z).2 = z.2)
    (hat : ∀ x, e (x, τ) = (P.toEquiv s x, τ)) (hT : T.carrier = e '' S.carrier) :
    T.IsGenericOver τ
      ((fun v : ℝ × ℝ => (P.toEquiv s !₂[v.1, v.2, 0] 0, P.toEquiv s !₂[v.1, v.2, 0] 1)) '' U) := by
  let lift : ℝ × ℝ → R3 := fun v => !₂[v.1, v.2, 0]
  have hlift : ContDiff ℝ ∞ lift := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [lift] <;> fun_prop
  let act : (R3 → R3) → ℝ × ℝ → ℝ × ℝ := fun f v => (f (lift v) 0, f (lift v) 1)
  have hact : ∀ (Q : VerticalIsotopy) (x : R3),
      (Q.toEquiv s x 0, Q.toEquiv s x 1) = act (Q.toEquiv s) (x 0, x 1) := fun Q x =>
    Prod.ext (Q.shadow s x _ (by simp [lift]) (by simp [lift])).1
      (Q.shadow s x _ (by simp [lift]) (by simp [lift])).2
  have hsm : ∀ (Q : VerticalIsotopy), Differentiable ℝ (act (Q.toEquiv s)) := fun Q => by
    have h1 : ContDiff ℝ ∞ fun v : ℝ × ℝ => Q.toEquiv s (lift v) :=
      Q.smooth.comp (contDiff_const.prodMk hlift)
    exact ((contDiff_euclidean.1 h1 0).prodMk (contDiff_euclidean.1 h1 1)).differentiable (by simp)
  let g : ℝ × ℝ ≃ ℝ × ℝ :=
    { toFun := act (P.toEquiv s)
      invFun := act (P.symm.toEquiv s)
      left_inv := fun v => by
        have := hact P.symm (P.toEquiv s (lift v))
        simpa [VerticalIsotopy.symm, lift, act] using this.symm
      right_inv := fun v => by
        have := hact P (P.symm.toEquiv s (lift v))
        simpa [VerticalIsotopy.symm, lift, act] using this.symm }
  refine h.image he he' htime (g := g) (hsm P) (hsm P.symm) (fun z hz => ?_) hT
  rw [show z = (z.1, τ) from Prod.ext rfl hz, hat]
  exact hact P z.1

/-- A vertical isotopy switched on during a short window. -/
theorem exists_isWindowIsotopy_vertical (P : VerticalIsotopy) (t : ℝ) {δ δ₀ : ℝ} (hδ : 0 < δ)
    (hδ₀ : δ < δ₀) :
    ∃ F, IsWindowIsotopy (t - δ₀) (t + δ₀) F ∧
      (∀ x τ, |τ - t| ≤ δ → F 1 (x, τ) = (P.toEquiv 1 x, τ)) ∧
      ∀ τ, ∃ s, ∀ x, F 1 (x, τ) = (P.toEquiv s x, τ) := by
  let χ : ContDiffBump t := ⟨δ, δ₀, hδ, hδ₀⟩
  let F : ℝ → SpaceTime ≃ SpaceTime := fun s =>
    { toFun := fun z => (P.toEquiv (s * χ z.2) z.1, z.2)
      invFun := fun z => ((P.toEquiv (s * χ z.2)).symm z.1, z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp }
  have hpar : ContDiff ℝ ∞ fun q : ℝ × SpaceTime => (q.1 * χ q.2.2, q.2.1) :=
    (contDiff_fst.mul (χ.contDiff.comp contDiff_snd.snd)).prodMk contDiff_snd.fst
  refine ⟨F, ⟨(P.smooth.comp hpar).prodMk contDiff_snd.snd,
    (P.smooth_symm.comp hpar).prodMk contDiff_snd.snd, Equiv.ext fun z => ?_, fun _ _ => rfl,
    fun s z hz => ?_⟩, fun x τ hτ => ?_, fun τ => ⟨χ τ, fun x => ?_⟩⟩
  · simp [F, P.apply_zero]
  · have h0 : χ z.2 = 0 := χ.zero_of_le_dist (by
      rw [Real.dist_eq]
      simp only [mem_Ioo, not_and, not_lt] at hz
      by_contra hlt
      push Not at hlt
      rw [abs_lt] at hlt
      linarith [hz (by linarith [hlt.1])])
    simp [F, h0, P.apply_zero]
  · have h1 : χ τ = 1 := χ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hτ)
    simp [F, h1]
  · simp [F]

/-- At a Morse event some isotopy of any short window puts the surface into one of the three normal
forms over a disc about the origin, with pictures in general position at the other times of the
window and, at the time of the event, off the origin. -/
theorem exists_morseWindow {p : SpaceTime} (hcrit : T.IsNondegenerateCriticalPoint p)
    (hvert : T.HasNoVerticalTangent p)
    (halone : ∀ q ∈ T.carrier, q.2 = p.2 → shadowPoint q = shadowPoint p → q = p)
    (hgen : T.IsGenericOver p.2 {shadowPoint p}ᶜ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (F : ℝ → SpaceTime ≃ SpaceTime) (T₁ : LinkCobordism L₀ L₁) (σ σ' r δ δ₀ : ℝ)
      (h : ℝ × ℝ → ℝ),
      0 < δ ∧ δ < δ₀ ∧ δ₀ < ε ∧ 0 ≤ p.2 - δ₀ ∧ p.2 + δ₀ ≤ 1 ∧
      IsWindowIsotopy (p.2 - δ₀) (p.2 + δ₀) F ∧ T₁.carrier = F 1 '' T.carrier ∧
      (∀ q u v, T.IsPositiveFrame q u v →
        T₁.IsPositiveFrame (F 1 q) (fderiv ℝ (F 1) q u) (fderiv ℝ (F 1) q v)) ∧
      (σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1) ∧ 0 < r ∧ ContDiff ℝ ∞ h ∧
      T₁.HasMorseForm p.2 σ σ' r δ h ∧ T₁.IsGenericOver p.2 {(0 : ℝ × ℝ)}ᶜ ∧
      ∀ τ, τ ≠ p.2 → |τ - p.2| ≤ δ₀ → T₁.IsGenericOver τ univ := by
  obtain ⟨P, σ, σ', r, δ, h, hr, hδ, hh, hP0, hP1, hsig, hform⟩ :
      ∃ (P : VerticalIsotopy) (σ σ' r δ : ℝ) (h : ℝ × ℝ → ℝ), 0 < r ∧ 0 < δ ∧
        ContDiff ℝ ∞ h ∧ P.toEquiv 1 p.1 0 = 0 ∧ P.toEquiv 1 p.1 1 = 0 ∧
        (σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1) ∧
        ∀ (y : R3) (τ : ℝ), |τ - p.2| ≤ δ → y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 →
          (((P.toEquiv 1).symm y, τ) ∈ T.carrier ↔
            y 2 = h (y 0, y 1) ∧ τ = p.2 + σ * y 0 ^ 2 + σ' * y 1 ^ 2) := by
    obtain ⟨P, σ, σ', r, δ, h, hσ, hσ', hr, hδ, hh, hP0, hP1, hform⟩ :=
      T.exists_morseForm hcrit hvert halone
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl
    · exact ⟨P, 1, 1, r, δ, h, hr, hδ, hh, hP0, hP1, Or.inl ⟨rfl, rfl⟩, hform⟩
    · exact ⟨P, 1, -1, r, δ, h, hr, hδ, hh, hP0, hP1, Or.inr (Or.inr ⟨rfl, rfl⟩), hform⟩
    · have hrot : ∀ x : R3, (VerticalIsotopy.rotation (Real.pi / 2)).toEquiv 1 x =
          !₂[-x 1, x 0, x 2] := fun x => by simp [VerticalIsotopy.rotation]
      refine ⟨P.trans (VerticalIsotopy.rotation (Real.pi / 2)), 1, -1, r, δ,
        fun v => h (v.2, -v.1), hr, hδ, hh.comp (contDiff_snd.prodMk contDiff_fst.neg), ?_, ?_,
        Or.inr (Or.inr ⟨rfl, rfl⟩), fun y τ hτ hy => ?_⟩
      · simp [VerticalIsotopy.trans, hrot, hP1]
      · simp [VerticalIsotopy.trans, hrot, hP0]
      · have hz : ((P.trans (VerticalIsotopy.rotation (Real.pi / 2))).toEquiv 1).symm y =
            (P.toEquiv 1).symm !₂[y 1, -y 0, y 2] := by
          simp [VerticalIsotopy.trans, VerticalIsotopy.rotation]
        rw [hz, hform _ τ hτ (by simp; linarith)]
        simp
        intro _
        constructor <;> intro e <;> linarith
    · exact ⟨P, -1, -1, r, δ, h, hr, hδ, hh, hP0, hP1, Or.inr (Or.inl ⟨rfl, rfl⟩), hform⟩
  have hint : p.2 ∈ Ioo (0 : ℝ) 1 := hcrit.2.1
  set g := fun v : ℝ × ℝ => (P.toEquiv 1 !₂[v.1, v.2, 0] 0, P.toEquiv 1 !₂[v.1, v.2, 0] 1)
  have hgp : g (shadowPoint p) = 0 := Prod.ext
    ((P.shadow 1 _ _ (by simp [shadowPoint]) (by simp [shadowPoint])).1.trans hP0)
    ((P.shadow 1 _ _ (by simp [shadowPoint]) (by simp [shadowPoint])).2.trans hP1)
  have hgsurj : ∀ w : ℝ × ℝ, ∃ v, g v = w := fun w => by
    set x := (P.toEquiv 1).symm (!₂[w.1, w.2, 0] : R3) with hx
    obtain ⟨e₀, e₁⟩ := P.shadow 1 !₂[x 0, x 1, 0] x (by simp) (by simp)
    exact ⟨(x 0, x 1), Prod.ext (e₀.trans (by simp [hx])) (e₁.trans (by simp [hx]))⟩
  have hoff : {(0 : ℝ × ℝ)}ᶜ ⊆ g '' {shadowPoint p}ᶜ := fun w hw => by
    obtain ⟨v, rfl⟩ := hgsurj w
    exact ⟨v, fun e => hw (by rw [mem_singleton_iff.1 e, hgp]; rfl), rfl⟩
  have main : ∀ δ₁ δ₂ : ℝ, 0 < δ₁ → δ₁ < δ₂ → 0 ≤ p.2 - δ₂ → p.2 + δ₂ ≤ 1 → δ₁ ≤ δ →
      ∃ F, IsWindowIsotopy (p.2 - δ₂) (p.2 + δ₂) F ∧
        (∀ τ, ∃ s, ∀ x, F 1 (x, τ) = (P.toEquiv s x, τ)) ∧
        (∀ x τ, |τ - p.2| ≤ δ₁ → F 1 (x, τ) = (P.toEquiv 1 x, τ)) ∧
        ∃ T₁ : LinkCobordism L₀ L₁, T₁.carrier = F 1 '' T.carrier ∧
          (∀ q u v, T.IsPositiveFrame q u v →
            T₁.IsPositiveFrame (F 1 q) (fderiv ℝ (F 1) q u) (fderiv ℝ (F 1) q v)) ∧
          T₁.HasMorseForm p.2 σ σ' r δ₁ h ∧ T₁.IsGenericOver p.2 {(0 : ℝ × ℝ)}ᶜ := by
    intro δ₁ δ₂ h₁ h₁₂ h0 h1 hle
    obtain ⟨F, hF, hone, hsome⟩ := exists_isWindowIsotopy_vertical P p.2 h₁ h₁₂
    obtain ⟨T₁, hT₁, hpos⟩ := hF.exists_image h0 h1 T
    refine ⟨F, hF, hsome, hone, T₁, hT₁, hpos, fun y τ hτ hy => ?_, ?_⟩
    · rw [← hform y τ (hτ.trans hle) hy, hT₁]
      have hback : (F 1).symm (y, τ) = ((P.toEquiv 1).symm y, τ) := by
        rw [Equiv.symm_apply_eq, hone _ τ hτ, Equiv.apply_symm_apply]
      rw [mem_image_equiv, hback]
    · exact (hgen.image_vertical P 1 ((contDiff_apply_one hF.contDiff).differentiable (by simp))
        ((contDiff_symm_apply_one hF.contDiff_symm).differentiable (by simp)) (hF.snd_eq 1)
        (fun x => hone x _ (by simp [h₁.le])) hT₁).mono hoff
  -- first: near the event the surface itself is in general position at the other times
  obtain ⟨δ₂, hδ₂, hδ₂0, hδ₂1, hδ₂δ⟩ : ∃ δ₂, 0 < δ₂ ∧ 0 ≤ p.2 - δ₂ ∧ p.2 + δ₂ ≤ 1 ∧ δ₂ ≤ δ :=
    ⟨min δ (min p.2 (1 - p.2)), lt_min hδ (lt_min hint.1 (by linarith [hint.2])),
      by linarith [min_le_right δ (min p.2 (1 - p.2)), min_le_left p.2 (1 - p.2)],
      by linarith [min_le_right δ (min p.2 (1 - p.2)), min_le_right p.2 (1 - p.2)],
      min_le_left _ _⟩
  obtain ⟨F₀, hF₀, -, hone₀, T₀, hT₀, -, hform₀, hgen₀⟩ :=
    main (δ₂ / 2) δ₂ (by linarith) (by linarith) hδ₂0 hδ₂1 (by linarith)
  obtain ⟨δ₃, hδ₃, hnear⟩ := hform₀.exists_isGenericOver_near hh hr (by linarith) hgen₀
  set δ₀ := min (ε / 2) (min δ₃ (δ₂ / 2)) with hδ₀
  have hpos₀ : 0 < δ₀ := by positivity
  have hTgen : ∀ τ, τ ≠ p.2 → |τ - p.2| ≤ δ₀ → T.IsGenericOver τ univ := fun τ hne hτ => by
    have h1 := hnear τ hne (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : T.carrier = (F₀ 1).symm '' T₀.carrier := by
      rw [hT₀, ← image_comp]; simp
    refine (h1.image_vertical P.symm 1
      ((contDiff_symm_apply_one hF₀.contDiff_symm).differentiable (by simp))
      ((contDiff_apply_one hF₀.contDiff).differentiable (by simp))
      (fun z => by rw [← hF₀.snd_eq 1 ((F₀ 1).symm z), Equiv.apply_symm_apply])
      (fun x => ?_) h2).mono ?_
    · rw [Equiv.symm_apply_eq, hone₀ _ τ (hτ.trans ((min_le_right _ _).trans (min_le_right _ _)))]
      simp [VerticalIsotopy.symm]
    · intro w _
      set x := P.toEquiv 1 (!₂[w.1, w.2, 0] : R3) with hx
      obtain ⟨e₀, e₁⟩ := P.symm.shadow 1 !₂[x 0, x 1, 0] x (by simp) (by simp)
      exact ⟨(x 0, x 1), trivial, Prod.ext (e₀.trans (by simp [hx, VerticalIsotopy.symm]))
        (e₁.trans (by simp [hx, VerticalIsotopy.symm]))⟩
  obtain ⟨hδ₀0, hδ₀1, hδ₀δ⟩ : 0 ≤ p.2 - δ₀ ∧ p.2 + δ₀ ≤ 1 ∧ δ₀ ≤ δ := by
    have : δ₀ ≤ δ₂ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith, by linarith⟩
  obtain ⟨F, hF, hsome, -, T₁, hT₁, hpos₁, hform₁, hgen₁⟩ :=
    main (δ₀ / 2) δ₀ (by linarith) (by linarith) hδ₀0 hδ₀1 (by linarith)
  refine ⟨F, T₁, σ, σ', r, δ₀ / 2, δ₀, h, by linarith, by linarith,
    by linarith [min_le_left (ε / 2) (min δ₃ (δ₂ / 2))], hδ₀0, hδ₀1, hF, hT₁, hpos₁, hsig, hr,
    hh, hform₁, hgen₁, fun τ hne hτ => ?_⟩
  obtain ⟨s, hs⟩ := hsome τ
  refine ((hTgen τ hne hτ).image_vertical P s
    ((contDiff_apply_one hF.contDiff).differentiable (by simp))
    ((contDiff_symm_apply_one hF.contDiff_symm).differentiable (by simp)) (hF.snd_eq 1) hs
    hT₁).mono ?_
  intro w _
  set x := (P.toEquiv s).symm (!₂[w.1, w.2, 0] : R3) with hx
  obtain ⟨e₀, e₁⟩ := P.shadow s !₂[x 0, x 1, 0] x (by simp) (by simp)
  exact ⟨(x 0, x 1), trivial, Prod.ext (e₀.trans (by simp [hx])) (e₁.trans (by simp [hx]))⟩

end LinkCobordism

end Canon

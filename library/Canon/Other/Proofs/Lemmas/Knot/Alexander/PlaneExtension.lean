import Canon.Other.Proofs.Lemmas.Analysis.DiffeomorphStep
import Canon.Other.Proofs.Lemmas.Analysis.AlexanderFamily
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Germs along a disc in the plane that are ends of plane-preserving diffeomorphisms

A map near a compact subset of the horizontal plane of `ℂ × ℝ` extends when it agrees there with
a diffeomorphism of space that keeps the plane and is the identity outside a compact part of a
thin slab. A map which is reached from an extendable one through a smooth family of maps keeping
the plane, each with a local inverse, extends too. Hence affine maps keeping the plane extend, up
to a conjugation of the first factor, and so do embeddings of a disc about the origin keeping the
plane.

## Main definitions

* `Canon.Alexander.PlaneExtends`

## Main results

* `Canon.Alexander.PlaneExtends.of_family`
* `Canon.Alexander.planeExtends_affine`
-/

noncomputable section

open Set Function Filter Metric
open scoped Manifold ContDiff Topology ComplexConjugate

namespace Canon.Alexander

/-- The map agrees near `K` with a diffeomorphism of space that keeps the horizontal plane and
moves points of a compact part of the slab of half-height one half only. -/
def PlaneExtends (K : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℂ × ℝ) : Prop :=
  ∃ (H : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ)) (R : ℝ), (∀ᶠ y in 𝓝ˢ K, H y = g y) ∧
    (∀ y, (H y).2 = 0 ↔ y.2 = 0) ∧ ∀ y, 1 / 2 ≤ |y.2| ∨ R ≤ ‖y‖ → H y = y

/-- The identity extends. -/
lemma planeExtends_id (K : Set (ℂ × ℝ)) : PlaneExtends K id :=
  ⟨Diffeomorph.refl _ _ _, 0, Eventually.of_forall fun _ => rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩

/-- Extension depends on the germ along `K` only. -/
lemma PlaneExtends.congr {K : Set (ℂ × ℝ)} {g g' : ℂ × ℝ → ℂ × ℝ} (h : PlaneExtends K g)
    (he : ∀ᶠ y in 𝓝ˢ K, g y = g' y) : PlaneExtends K g' := by
  obtain ⟨H, R, h1, h2, h3⟩ := h
  exact ⟨H, R, by filter_upwards [h1, he] with y e e' using e.trans e', h2, h3⟩

/-- Images of nearby points are near the image. -/
lemma eventually_nhdsSet_comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    {K : Set X} (hf : ∀ y ∈ K, ContinuousAt f y) {p : Y → Prop} (h : ∀ᶠ z in 𝓝ˢ (f '' K), p z) :
    ∀ᶠ y in 𝓝ˢ K, p (f y) := by
  rw [eventually_nhdsSet_iff_forall] at h ⊢
  exact fun y hy => (hf y hy).eventually (h _ (mem_image_of_mem f hy))

/-- A step from an extendable map to a nearby one. -/
lemma exists_planeExtends_step {K V O : Set (ℂ × ℝ)} {φ : ℝ × (ℂ × ℝ) → ℂ × ℝ} {t₀ : ℝ}
    {ψ : ℂ × ℝ → ℂ × ℝ} (hK : IsCompact K) (hKp : ∀ y ∈ K, y.2 = 0) (hV : IsOpen V)
    (hKV : K ⊆ V) (hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ V)) (hO : IsOpen O)
    (hψ : ContDiffOn ℝ ∞ ψ O) (hψV : MapsTo ψ O V) (hinv : ∀ x ∈ O, φ (t₀, ψ x) = x)
    (hKO : ∀ y ∈ K, φ (t₀, y) ∈ O) (hleft : ∀ᶠ y in 𝓝ˢ K, ψ (φ (t₀, y)) = y)
    (hψp : ∀ x ∈ O, x.2 = 0 → (ψ x).2 = 0) (hplane : ∀ y ∈ V, y.2 = 0 → (φ (t₀, y)).2 = 0) :
    ∀ᶠ t in 𝓝 t₀, (∀ y ∈ V, y.2 = 0 → (φ (t, y)).2 = 0) →
      (PlaneExtends K (fun y => φ (t₀, y)) ↔ PlaneExtends K fun y => φ (t, y)) := by
  have hcont : ∀ y ∈ V, ContinuousAt (fun y => φ (t₀, y)) y := fun y hy => by
    have h1 : ContinuousAt φ (t₀, y) :=
      hφ.continuousOn.continuousAt ((isOpen_univ.prod hV).mem_nhds ⟨trivial, hy⟩)
    exact ContinuousAt.comp' h1 (Continuous.prodMk_right t₀).continuousAt
  set O' : Set (ℂ × ℝ) := O ∩ {x | |x.2| < 1 / 2}
  have hL : IsCompact ((fun y => φ (t₀, y)) '' K) :=
    hK.image_of_continuousOn fun y hy => (hcont y (hKV hy)).continuousWithinAt
  obtain ⟨R, hR⟩ := hL.isBounded.subset_ball 0
  have hOo : IsOpen (O' ∩ ball 0 R) :=
    (hO.inter (isOpen_lt (continuous_snd.abs) continuous_const)).inter isOpen_ball
  have hLO : (fun y => φ (t₀, y)) '' K ⊆ O' ∩ ball 0 R := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨⟨hKO y hy, ?_⟩, hR (mem_image_of_mem _ hy)⟩
    show |(φ (t₀, y)).2| < 1 / 2
    rw [hplane y (hKV hy) (hKp y hy), abs_zero]
    norm_num
  have hW : IsOpen (univ ×ˢ O : Set (ℝ × (ℂ × ℝ))) := isOpen_univ.prod hO
  have hf : ContDiffOn ℝ ∞ (fun q : ℝ × (ℂ × ℝ) => φ (q.1, ψ q.2) - q.2) (univ ×ˢ O) :=
    (hφ.comp (contDiffOn_fst.prodMk (hψ.comp contDiffOn_snd fun q hq => hq.2))
      fun q hq => ⟨trivial, hψV hq.2⟩).sub contDiffOn_snd
  have hstep := exists_diffeomorph_step hW hf (t₀ := t₀) hL hOo hLO
    (fun x hx => ⟨trivial, hx.1.1⟩) (fun x hx => sub_eq_zero.2 (hinv x hx.1.1))
    (ContinuousLinearMap.snd ℝ ℂ ℝ)
  filter_upwards [hstep] with t ht hpt
  obtain ⟨H, hH, hfix, hker⟩ := ht fun x hx hx0 => by
    show (φ (t, ψ x) - x).2 = 0
    rw [Prod.snd_sub, hpt _ (hψV hx.2) (hψp x hx.2 hx0), show x.2 = 0 from hx0, sub_zero]
  have hnear : ∀ᶠ y in 𝓝ˢ K, H (φ (t₀, y)) = φ (t, y) := by
    filter_upwards [hleft, eventually_nhdsSet_comp (fun y hy => hcont y (hKV hy)) hH]
      with y h1 h2
    rw [h2, h1, add_sub_cancel]
  have hfix' : ∀ y, 1 / 2 ≤ |y.2| ∨ R ≤ ‖y‖ → H y = y := fun y hy => hfix y fun h => by
    rcases hy with hy | hy
    · exact absurd h.1.2 (not_lt.2 hy)
    · exact absurd (mem_ball_zero_iff.1 h.2) (not_lt.2 hy)
  constructor
  · rintro ⟨G, S, hG, hGp, hGf⟩
    refine ⟨G.trans H, max R S, ?_, fun y => (hker (G y)).trans (hGp y), fun y hy => ?_⟩
    · filter_upwards [hG, hnear] with y h1 h2
      show H (G y) = _
      rw [h1, h2]
    · have hy' : 1 / 2 ≤ |y.2| ∨ S ≤ ‖y‖ := hy.imp_right (le_trans (le_max_right _ _))
      show H (G y) = y
      rw [hGf y hy', hfix' y (hy.imp_right (le_trans (le_max_left _ _)))]
  · rintro ⟨G, S, hG, hGp, hGf⟩
    refine ⟨G.trans H.symm, max R S, ?_, fun y => ?_, fun y hy => ?_⟩
    · filter_upwards [hG, hnear] with y h1 h2
      show H.symm (G y) = _
      rw [h1, ← h2, H.symm_apply_apply]
    · show (H.symm (G y)).2 = 0 ↔ _
      have h : (H (H.symm (G y))).2 = 0 ↔ (H.symm (G y)).2 = 0 := hker (H.symm (G y))
      rw [H.apply_symm_apply] at h
      exact h.symm.trans (hGp y)
    · have hy' : 1 / 2 ≤ |y.2| ∨ S ≤ ‖y‖ := hy.imp_right (le_trans (le_max_right _ _))
      show H.symm (G y) = y
      rw [hGf y hy']
      conv_lhs => rw [← hfix' y (hy.imp_right (le_trans (le_max_left _ _)))]
      exact H.symm_apply_apply y

/-- An extendable map at time zero of a smooth family keeping the plane, whose members at positive
times have smooth local inverses keeping the plane, gives an extendable map at time one. -/
theorem PlaneExtends.of_family {K V : Set (ℂ × ℝ)} {φ : ℝ × (ℂ × ℝ) → ℂ × ℝ}
    (hK : IsCompact K) (hKp : ∀ y ∈ K, y.2 = 0) (hV : IsOpen V) (hKV : K ⊆ V)
    (hφ : ContDiffOn ℝ ∞ φ (univ ×ˢ V))
    (hplane : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ V, y.2 = 0 → (φ (t, y)).2 = 0)
    (h0 : PlaneExtends K fun y => φ (0, y))
    (hinv : ∀ t ∈ Ioc (0 : ℝ) 1, ∃ (O : Set (ℂ × ℝ)) (ψ : ℂ × ℝ → ℂ × ℝ), IsOpen O ∧
      ContDiffOn ℝ ∞ ψ O ∧ MapsTo ψ O V ∧ (∀ x ∈ O, φ (t, ψ x) = x) ∧ (∀ y ∈ K, φ (t, y) ∈ O) ∧
      (∀ᶠ y in 𝓝ˢ K, ψ (φ (t, y)) = y) ∧ ∀ x ∈ O, x.2 = 0 → (ψ x).2 = 0) :
    PlaneExtends K fun y => φ (1, y) := by
  let S : Icc (0 : ℝ) 1 → Prop := fun t => PlaneExtends K fun y => φ (t, y)
  have hloc : ∀ t : Icc (0 : ℝ) 1, ∀ᶠ s : Icc (0 : ℝ) 1 in 𝓝 t, S s = S t := by
    intro t
    obtain ⟨O, ψ, hO, hψ, hψV, hi, hKO, hl, hp⟩ : ∃ (O : Set (ℂ × ℝ)) (ψ : ℂ × ℝ → ℂ × ℝ),
        IsOpen O ∧ ContDiffOn ℝ ∞ ψ O ∧ MapsTo ψ O V ∧ (∀ x ∈ O, φ (t, ψ x) = x) ∧
        (∀ y ∈ K, φ (t, y) ∈ O) ∧ (∀ᶠ y in 𝓝ˢ K, ψ (φ (t, y)) = y) ∧
        ∀ x ∈ O, x.2 = 0 → (ψ x).2 = 0 := by
      rcases t.2.1.lt_or_eq with ht | ht
      · exact hinv t ⟨ht, t.2.2⟩
      · obtain ⟨H, R, hH, hHp, -⟩ := h0
        obtain ⟨U, hU, hKU, hUe⟩ := eventually_nhdsSet_iff_exists.1 hH
        rw [← ht]
        refine ⟨H '' (U ∩ V), H.symm, H.toHomeomorph.isOpenMap _ (hU.inter hV),
          H.symm.contDiff.contDiffOn, ?_, ?_, fun y hy => ?_, ?_, ?_⟩
        · rintro _ ⟨y, hy, rfl⟩
          rw [H.symm_apply_apply]
          exact hy.2
        · rintro _ ⟨y, hy, rfl⟩
          rw [H.symm_apply_apply]
          exact (hUe y hy.1).symm
        · exact ⟨y, ⟨hKU hy, hKV hy⟩, hUe y (hKU hy)⟩
        · filter_upwards [hH] with y hy
          rw [← hy, H.symm_apply_apply]
        · rintro _ ⟨y, hy, rfl⟩ hy0
          rw [H.symm_apply_apply]
          exact (hHp y).1 hy0
    have h := exists_planeExtends_step (φ := φ) (t₀ := (t : ℝ)) hK hKp hV hKV hφ hO hψ hψV hi
      hKO hl hp (hplane t t.2)
    filter_upwards [continuous_subtype_val.continuousAt.eventually h] with s hs
    exact propext (hs (hplane s s.2)).symm
  have := ((IsLocallyConstant.iff_eventually_eq S).2 hloc).apply_eq_of_preconnectedSpace
    ⟨0, left_mem_Icc.2 zero_le_one⟩ ⟨1, right_mem_Icc.2 zero_le_one⟩
  exact this.mp (h0 : S ⟨0, left_mem_Icc.2 zero_le_one⟩)

/-- An affine map keeping the plane, with the plane part `z ↦ α z + β conj z` orientation
preserving and the upward side kept, extends along every compact subset of the plane. -/
theorem planeExtends_affine {α β b c : ℂ} {γ : ℝ} (hαβ : ‖β‖ < ‖α‖) (hγ : 0 < γ)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKp : ∀ y ∈ K, y.2 = 0) :
    PlaneExtends K fun y => (c + α * y.1 + β * conj y.1 + y.2 * b, γ * y.2) := by
  have hα : α ≠ 0 := norm_pos_iff.1 ((norm_nonneg β).trans_lt hαβ)
  set μ : ℂ := β / α
  have hμ : ‖μ‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hα)]
    exact hαβ
  set a : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * Complex.log α)
  set G : ℝ → ℝ := fun t => Real.exp (t * Real.log γ)
  have ha : ContDiff ℝ ∞ a :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)
  have hG : ContDiff ℝ ∞ G := Real.contDiff_exp.comp (contDiff_id.mul contDiff_const)
  have ha0 : ∀ t, a t ≠ 0 := fun t => Complex.exp_ne_zero _
  set φ : ℝ × (ℂ × ℝ) → ℂ × ℝ := fun q =>
    ((q.1 : ℂ) * c + a q.1 * (q.2.1 + (q.1 : ℂ) * μ * conj q.2.1) + (q.1 : ℂ) * q.2.2 * b,
      G q.1 * q.2.2) with hφdef
  have ht1 : ContDiff ℝ ∞ fun q : ℝ × (ℂ × ℝ) => (q.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hφ : ContDiff ℝ ∞ φ :=
    (((ht1.mul contDiff_const).add ((ha.comp contDiff_fst).mul
      ((contDiff_fst.comp contDiff_snd).add ((ht1.mul contDiff_const).mul
        (Complex.conjCLE.toContinuousLinearMap.contDiff.comp
          (contDiff_fst.comp contDiff_snd)))))).add
      ((ht1.mul (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd))).mul
        contDiff_const)).prodMk ((hG.comp contDiff_fst).mul (contDiff_snd.comp contDiff_snd))
  have h1 : (fun y => φ (1, y)) =
      fun y => (c + α * y.1 + β * conj y.1 + y.2 * b, γ * y.2) := funext fun y => by
    have e : α * μ = β := mul_div_cancel₀ _ hα
    simp only [hφdef, a, G, one_mul, Real.exp_log hγ, Complex.ofReal_one, Complex.exp_log hα,
      mul_add, ← mul_assoc]
    rw [mul_one, e, ← add_assoc c]
  rw [← h1]
  refine PlaneExtends.of_family hK hKp isOpen_univ (subset_univ K) hφ.contDiffOn
    (fun t _ y _ hy => by simp [hφdef, hy]) ?_ fun t ht => ?_
  · exact (planeExtends_id K).congr (Eventually.of_forall fun y => by simp [hφdef, a, G])
  set d : ℂ := 1 - (t : ℂ) ^ 2 * (μ * conj μ)
  have hd : d ≠ 0 := by
    have hlt : t ^ 2 * ‖μ‖ ^ 2 < 1 := by
      have h1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1.le ht.2
      have h2 : ‖μ‖ ^ 2 < 1 := by nlinarith [norm_nonneg μ]
      nlinarith [sq_nonneg ‖μ‖, sq_nonneg t]
    have : d = ((1 - t ^ 2 * ‖μ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [d, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast; ring
    rw [this, Complex.ofReal_ne_zero]
    linarith
  set w : ℂ × ℝ → ℂ := fun x => (x.1 - t * c - t * ((x.2 / G t : ℝ) : ℂ) * b) / a t
  set ψ : ℂ × ℝ → ℂ × ℝ := fun x => ((w x - t * μ * conj (w x)) / d, x.2 / G t) with hψdef
  have hG0 : G t ≠ 0 := Real.exp_ne_zero _
  have hw : ContDiff ℝ ∞ w :=
    ((contDiff_fst.sub contDiff_const).sub
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_snd.div_const _))).mul
        contDiff_const)).div_const _
  have hψ : ContDiff ℝ ∞ ψ :=
    ((hw.sub (contDiff_const.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hw))).div_const
      _).prodMk (contDiff_snd.div_const _)
  have hinv : ∀ x, φ (t, ψ x) = x := fun x => by
    refine Prod.ext ?_ ?_
    · have e : (w x - t * μ * conj (w x)) / d + t * μ * conj ((w x - t * μ * conj (w x)) / d)
          = w x := by
        have hdc : conj d = d := by simp [d, mul_comm (conj μ) μ]
        generalize w x = v
        rw [map_div₀, hdc, map_sub, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
        field_simp
        simp only [d]
        ring
      simp only [hφdef, hψdef]
      rw [e]
      simp only [w]
      field_simp [ha0 t]
      ring
    · simp only [hφdef, hψdef]
      field_simp
  have hleft : ∀ y, ψ (φ (t, y)) = y := fun y => by
    have hw' : w (φ (t, y)) = y.1 + t * μ * conj y.1 := by
      simp only [w, hφdef, mul_div_cancel_left₀ y.2 hG0]
      field_simp [ha0 t]
      ring
    refine Prod.ext ?_ (by simp [hφdef, hψdef, mul_div_cancel_left₀ y.2 hG0])
    simp only [hψdef, hw', map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    field_simp
    simp only [d]
    ring
  exact ⟨univ, ψ, isOpen_univ, hψ.contDiffOn, mapsTo_univ _ _, fun x _ => hinv x,
    fun y _ => trivial, Eventually.of_forall hleft, fun x _ hx => by simp [hψdef, hx]⟩

end Canon.Alexander

end

/-
Thin tubes about the push-offs of a band on a surface, and the linking numbers of push-offs.
-/
import Canon.Knot.SeifertMatrix
import Canon.Knot.Tube
import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.FactorizationHomology.IntervalSqueeze
import Canon.Lemmas.Knot.HalfSolvable.LinkingMove
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.MeridianLinking

/-!
# Tubes in a band about a surface

An immersed band `σ` on an oriented surface with normal `ν`, over which a normal push is
one-to-one, has at every small height `c` a tube whose core is the middle circle pushed by `c` and
which is a product in the coordinates of the band: abscissa on the surface, height along the
normal, within `r` of `c`.  Two closed curves pushed to different heights link as one of them
links a small push-off of the other, according to which of them is higher.

## Main results

* `FarTopology.Rank.Base.exists_bandTube`: the tubes.
* `FarTopology.Rank.Base.curveLinkingNumber_push`: the linking numbers of push-offs.
-/

open Set Filter Topology Knot Knot.IsSeifertMatrix
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.Rank.Base

/-- The arc tangent, scaled by half, has absolute value below one. -/
theorem abs_arctan_div_two_lt (x : ℝ) : |Real.arctan x / 2| < 1 := by
  have := Real.pi_le_four
  rw [abs_lt]
  constructor <;>
    linarith [Real.arctan_lt_pi_div_two x, Real.neg_pi_div_two_lt_arctan x]

/-- Scaling the bounded coordinate by `a` keeps it below `a`. -/
theorem abs_mul_arctan_div_two_lt {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |a * (Real.arctan x / 2)| < a := by
  rw [abs_mul, abs_of_pos ha]
  exact mul_lt_of_lt_one_right ha (abs_arctan_div_two_lt x)

/-- **Tubes in a band.**  At each height `c` near zero there is a tube that is
`σ (t, ρ x) + υ y • ν` at the disc coordinate `x + y i`, with `υ` within `r` of `c`; the
orientation of its frame depends on neither `c` nor `r`. -/
theorem exists_bandTube {n : ℕ} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hF : IsOrientedSurface L F ν)
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {b : ℝ} (hb : 0 < b)
    (hσs : ∀ t w, |w| < b → ContDiffAt ℝ ∞ σ (t, w))
    (hσd : ∀ t w, |w| < b → Function.Injective (fderiv ℝ σ (t, w)))
    (hσF : ∀ t w, |w| < b → σ (t, w) ∈ F)
    (hσp : ∀ t w, |w| < b → σ (t + 2 * Real.pi, w) = σ (t, w))
    (hσi : ∀ t t' w w', |w| < b → |w'| < b → σ (t, w) = σ (t', w') →
      w = w' ∧ ∃ m : ℤ, t - t' = m * (2 * Real.pi))
    {δ : ℝ} (hδ : 0 < δ)
    (hpush : ∀ t t' w w' u v, |w| < b → |w'| < b → |u| < δ → |v| < δ →
      σ (t, w) + u • ν (σ (t, w)) = σ (t', w') + v • ν (σ (t', w')) →
        σ (t, w) = σ (t', w') ∧ u = v) :
    ∃ η > 0, η ≤ δ ∧ ∃ s : SignType, ∀ c r, 0 < r → |c| + r < η →
      ∃ (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (T : Tube K) (ρ υ : ℝ → ℝ),
        IsOpenEmbedding ρ ∧ StrictMono ρ ∧ ρ 0 = 0 ∧ (∀ x, |ρ x| < b) ∧
        IsOpenEmbedding υ ∧ StrictMono υ ∧ υ 0 = c ∧ (∀ y, |υ y - c| < r) ∧
        (∀ t z, T 0 (t, z) = σ (t, ρ z.re) + υ z.im • ν (σ (t, ρ z.re))) ∧
        SignType.sign (T.coreFrameDet 0) = s := by
  obtain ⟨-, -, -, hν, hunit, ho⟩ := hF
  -- the band, made global
  let h : ℝ → ℝ := fun x => b * (Real.arctan (2 * x / b) / 2)
  have hh0 : h 0 = 0 := by simp [h]
  have hhb : ∀ x, |h x| < b := fun x => abs_mul_arctan_div_two_lt hb _
  have hhd : HasDerivAt h 1 0 := by
    have := ((((hasDerivAt_id (0 : ℝ)).const_mul 2).div_const b).arctan.div_const 2).const_mul b
    have e : b * (2 / b / 2) = 1 := by field_simp
    simpa [e] using this
  have hhm : StrictMono h := fun x y hxy =>
    mul_lt_mul_of_pos_left (div_lt_div_of_pos_right (Real.arctan_strictMono (by gcongr)) two_pos) hb
  have hhs : ContDiff ℝ ∞ h := contDiff_const.mul
    ((Real.contDiff_arctan.comp ((contDiff_const.mul contDiff_id).div_const b)).div_const 2)
  let S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => σ (q.1, h q.2)
  have hSs : ContDiff ℝ ∞ S := contDiff_iff_contDiffAt.2 fun q =>
    (hσs q.1 _ (hhb q.2)).comp q
      (contDiffAt_fst.prodMk (hhs.comp contDiff_snd).contDiffAt)
  have hSF : ∀ q, S q ∈ F := fun q => hσF _ _ (hhb q.2)
  let G : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q =>
    S (q.1, q.2.1) + q.2.2 • ν (S (q.1, q.2.1))
  have hS3 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => S (q.1, q.2.1) :=
    hSs.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have hGs : ContDiff ℝ ∞ G :=
    hS3.add ((contDiff_snd.comp contDiff_snd).smul (hν.comp hS3))
  have hGp : ∀ t x, G (t + 2 * Real.pi, x) = G (t, x) := fun t x => by
    simp only [G, S, hσp t _ (hhb x.1)]
  -- the differential along the middle circle
  have hGd : ∀ t, ∃ e : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (e : ℝ × ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) = fderiv ℝ G (t, 0) := by
    intro t
    have h0 : |(0 : ℝ)| < b := by simpa using hb
    set Dσ := fderiv ℝ σ (t, 0)
    have hσd' : HasFDerivAt σ Dσ (t, 0) :=
      ((hσs t 0 h0).differentiableAt (by simp)).hasFDerivAt
    have hS : HasFDerivAt S Dσ (t, 0) := by
      have hin : HasFDerivAt (fun q : ℝ × ℝ => (q.1, h q.2)) (ContinuousLinearMap.id ℝ (ℝ × ℝ))
          (t, 0) := by
        have e : HasFDerivAt (fun q : ℝ × ℝ => h q.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, 0) := by
          simpa [Function.comp_def] using hhd.comp_hasFDerivAt (t, (0 : ℝ))
            (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (t, 0)))
        exact hasFDerivAt_fst.prodMk e
      exact (show HasFDerivAt σ Dσ ((fun q : ℝ × ℝ => (q.1, h q.2)) (t, 0)) by
        simpa [hh0] using hσd').comp (t, (0 : ℝ)) hin
    have htan : ∀ v, inner ℝ (ν (S (t, 0))) (Dσ v) = (0 : ℝ) := fun v => by
      have hc : HasDerivAt (fun x : ℝ => ((t, 0) : ℝ × ℝ) + x • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ((t, 0) : ℝ × ℝ)
      have hcomp := (show HasFDerivAt S Dσ (((t, 0) : ℝ × ℝ) + (0 : ℝ) • v) by
        simpa using hS).comp_hasDerivAt 0 hc
      simpa using (ho _ _ (fun x _ => hSF (((t, 0) : ℝ × ℝ) + x • v))
        hcomp.hasDerivWithinAt).1
    have hin : HasFDerivAt (fun q : ℝ × ℝ × ℝ => S (q.1, q.2.1))
        (Dσ.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))) (t, 0) :=
      HasFDerivAt.comp (g := S) (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (t, (0 : ℝ × ℝ))
        (by simpa using hS)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))).hasFDerivAt
    have hG := hin.fun_add
      ((((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt (x := (t, (0 : ℝ × ℝ)))).fun_smul
        (((hν.differentiable (by simp)) _).hasFDerivAt.comp (t, (0 : ℝ × ℝ)) hin))
    set D := fderiv ℝ G (t, 0) with hD
    have hDv : ∀ v, D v = Dσ (v.1, v.2.1) + v.2.2 • ν (S (t, 0)) := fun v => by
      rw [hD, show fderiv ℝ G (t, 0) = _ from hG.fderiv]
      simp
    have hDinj : Function.Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      rw [hDv] at hv
      have h2 : v.2.2 = 0 := by
        have := congrArg (fun x => inner ℝ (ν (S (t, 0))) x) hv
        simpa [inner_add_right, htan, real_inner_smul_right, hunit _ (hSF (t, 0))] using this
      rw [h2, zero_smul, add_zero] at hv
      have h01 := Prod.ext_iff.1
        (hσd t 0 h0 (hv.trans (map_zero Dσ).symm) : (v.1, v.2.1) = (0, 0))
      exact Prod.ext h01.1 (Prod.ext h01.2 h2)
    exact ⟨(LinearMap.linearEquivOfInjective D.toLinearMap hDinj
      (by simp)).toContinuousLinearEquiv, ContinuousLinearMap.ext fun v => rfl⟩
  obtain ⟨η, hη, hηinv⟩ :=
    ThinTube.exists_pos_forall_fderiv_invertible (hGs.of_le (by norm_cast)) hGp hGd
  -- the orientation of the frame
  let D : ℝ → ℝ := fun u => GaussLinking.det3 (coords3 (fderiv ℝ G (0, 0, u) (1, 0, 0)))
    (coords3 (fderiv ℝ G (0, 0, u) (0, 1, 0))) (coords3 (fderiv ℝ G (0, 0, u) (0, 0, 1)))
  have hDc : Continuous D := by
    have hc : ∀ v : ℝ × ℝ × ℝ,
        Continuous fun u : ℝ => coords3 (fderiv ℝ G (0, 0, u) v) := fun v =>
      coords3.continuous.comp (((hGs.continuous_fderiv (by simp)).comp
        (by fun_prop : Continuous fun u : ℝ => ((0 : ℝ), (0 : ℝ), u))).clm_apply continuous_const)
    have := hc (1, 0, 0)
    have := hc (0, 1, 0)
    have := hc (0, 0, 1)
    simp only [D, GaussLinking.det3]
    fun_prop
  have hD0 : ∀ u, |u| < η → D u ≠ 0 := fun u hu => by
    obtain ⟨e, he⟩ := hηinv 0 (0, u) (by
      rwa [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs])
    let E : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := (e : ℝ × ℝ × ℝ →L[ℝ] _).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((Complex.reCLM.prod Complex.imCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))
    have hE : Function.Injective (fderiv ℝ E (0, 0)) := by
      rw [E.fderiv]
      exact e.injective.comp fun x y hxy => Prod.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.1) hxy)
        (Complex.ext (congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) hxy)
          (congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) hxy))
    have := det3_fderiv_ne_zero hE
    rw [E.fderiv] at this
    simpa [D, E, ← he] using this
  refine ⟨min δ η, lt_min hδ hη, min_le_left _ _, SignType.sign (D 0), fun c r hr hcr => ?_⟩
  have hsign : SignType.sign (D c) = SignType.sign (D 0) := by
    have hη' : ∀ u ∈ uIcc c 0, D u ≠ 0 := fun u hu => hD0 u (by
      have hu' := abs_sub_left_of_mem_uIcc (uIcc_comm c 0 ▸ hu)
      rw [sub_zero, sub_zero] at hu'
      linarith [min_le_right δ η])
    rcases (hη' c left_mem_uIcc).lt_or_gt with h | h <;>
      rcases (hη' 0 right_mem_uIcc).lt_or_gt with h' | h' <;>
      try first
        | rw [sign_pos h, sign_pos h']
        | rw [sign_neg h, sign_neg h']
    all_goals
      obtain ⟨u, hu, hu0⟩ := intermediate_value_uIcc hDc.continuousOn
        (mem_uIcc.2 (by first | exact Or.inl ⟨h.le, h'.le⟩ | exact Or.inr ⟨h'.le, h.le⟩) :
          (0 : ℝ) ∈ uIcc (D c) (D 0))
      exact absurd hu0 (hη' u hu)
  -- the tube
  let χ : ℂ → ℝ × ℝ := fun z =>
    (η / 2 * (Real.arctan z.re / 2), c + r * (Real.arctan z.im / 2))
  have hχη : ∀ z, ‖χ z‖ < η := fun z => by
    have h1 := abs_mul_arctan_div_two_lt (half_pos hη) z.re
    have h2 := abs_mul_arctan_div_two_lt hr z.im
    have h3 := abs_add_le c (r * (Real.arctan z.im / 2))
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_lt (h1.trans (half_lt_self hη))
      (h3.trans_lt (by linarith [min_le_right δ η]))
  have hχδ : ∀ z, |(χ z).2| < δ := fun z => by
    have h2 := abs_mul_arctan_div_two_lt hr z.im
    exact (abs_add_le c (r * (Real.arctan z.im / 2))).trans_lt (by linarith [min_le_left δ η])
  have hχs : ContDiff ℝ ∞ χ :=
    (contDiff_const.mul ((Real.contDiff_arctan.comp Complex.reCLM.contDiff).div_const 2)).prodMk
      (contDiff_const.add (contDiff_const.mul
        ((Real.contDiff_arctan.comp Complex.imCLM.contDiff).div_const 2)))
  have hmono : ∀ {a : ℝ}, 0 < a → StrictMono fun x : ℝ => a * (Real.arctan x / 2) :=
    fun ha x y hxy => mul_lt_mul_of_pos_left
      (div_lt_div_of_pos_right (Real.arctan_strictMono hxy) two_pos) ha
  have hχi : Function.Injective χ := fun z z' he => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact Complex.ext ((hmono (half_pos hη)).injective h1)
      ((hmono hr).injective (add_left_cancel h2))
  let Φ : ℝ × ℂ → EuclideanSpace ℝ (Fin 3) := fun q => G (q.1, χ q.2)
  have hΦs : ContDiff ℝ ∞ Φ := hGs.comp (contDiff_fst.prodMk (hχs.comp contDiff_snd))
  have hΦm : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Φ := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_iff_contDiff.2 hΦs
  have hΦeq : ∀ {s t : ℝ} {w w' : ℂ}, Φ (s, w) = Φ (t, w') →
      w = w' ∧ ∃ m : ℤ, s - t = m * (2 * Real.pi) := fun {s t w w'} he => by
    obtain ⟨hp, huv⟩ :=
      hpush s t _ _ _ _ (hhb (χ w).1) (hhb (χ w').1) (hχδ w) (hχδ w') he
    obtain ⟨hw, hm⟩ := hσi _ _ _ _ (hhb _) (hhb _) hp
    exact ⟨hχi (Prod.ext (hhm.injective hw) huv), hm⟩
  let A : ℂ → ℂ →L[ℝ] ℝ × ℝ := fun w =>
    (((η / 2 * (1 / (1 + w.re ^ 2) / 2))) • Complex.reCLM).prod
      ((r * (1 / (1 + w.im ^ 2) / 2)) • Complex.imCLM)
  have hΦd : ∀ q : ℝ × ℂ, HasFDerivAt Φ ((fderiv ℝ G (q.1, χ q.2)).comp
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
        ((A q.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)))) q := fun q => by
    have hA : HasFDerivAt χ (A q.2) q.2 :=
      ((((Real.hasDerivAt_arctan q.2.re).div_const 2).const_mul (η / 2)).comp_hasFDerivAt q.2
          Complex.reCLM.hasFDerivAt).prodMk
        (((((Real.hasDerivAt_arctan q.2.im).div_const 2).const_mul r).const_add c).comp_hasFDerivAt
          q.2 Complex.imCLM.hasFDerivAt)
    exact HasFDerivAt.comp (f := fun p : ℝ × ℂ => (p.1, χ p.2)) q
      (hGs.differentiable (by simp) _).hasFDerivAt
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).prodMk
        (HasFDerivAt.comp (f := fun p : ℝ × ℂ => p.2) q hA hasFDerivAt_snd))
  have hΦinj : ∀ q, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Φ q) := by
    intro q
    have hm : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) Φ q = fderiv ℝ Φ q := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact mfderiv_eq_fderiv
    obtain ⟨e, he⟩ := hηinv q.1 (χ q.2) (hχη q.2)
    rw [hm, (hΦd q).fderiv, ← he]
    refine e.injective.comp fun x y hxy => ?_
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hxy
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    exact Prod.ext h1 (Complex.ext (mul_left_cancel₀ (by positivity) h3)
      (mul_left_cancel₀ (by positivity) h4))
  have hΦp : ∀ t w, Φ (t + 2 * Real.pi, w) = Φ (t, w) := fun t w => hGp t _
  let K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
    { toFun := fun _ t => Φ (t, 0)
      contMDiff' := fun _ =>
        contMDiff_iff_contDiff.2 (hΦs.comp (contDiff_id.prodMk contDiff_const))
      periodic' := fun _ t => hΦp t 0
      mfderiv_ne_zero' := fun _ t => Tube.mfderiv_comp_ne_zero hΦm
        (hasDerivAt_id t) (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (hΦinj _)
      injective' := fun _ _ s t he => ⟨Subsingleton.elim _ _, (hΦeq he).2⟩ }
  let T : Tube K :=
    { toFun := fun _ => Φ
      contMDiff' := fun _ => hΦm
      periodic' := fun _ => hΦp
      mfderiv_injective' := fun _ => hΦinj
      injective' := fun _ _ s t w w' he => ⟨Subsingleton.elim _ _, hΦeq he⟩
      core' := fun _ t => rfl }
  have hρ : StrictMono fun x : ℝ => h (η / 2 * (Real.arctan x / 2)) :=
    hhm.comp (hmono (half_pos hη))
  have hυ : StrictMono fun y : ℝ => c + r * (Real.arctan y / 2) :=
    (hmono hr).const_add c
  refine ⟨K, T, _, _, IntervalSqueeze.isOpenEmbedding_of_strictMono
      (hhs.continuous.comp (by fun_prop)) hρ, hρ, by simp [hh0], fun x => hhb _,
    IntervalSqueeze.isOpenEmbedding_of_strictMono (by fun_prop) hυ, hυ, by simp,
    fun y => ?_, fun t z => rfl, ?_⟩
  · rw [add_sub_cancel_left]
    exact abs_mul_arctan_div_two_lt hr y
  · have hχ0 : χ 0 = (0, c) := by simp [χ]
    have hdet : T.coreFrameDet 0 = η / 4 * (r / 2) * D c := by
      show GaussLinking.det3 (coords3 (fderiv ℝ Φ (0, 0) (1, 0)))
        (coords3 (fderiv ℝ Φ (0, 0) (0, 1))) (coords3 (fderiv ℝ Φ (0, 0) (0, Complex.I))) = _
      rw [(hΦd (0, 0)).fderiv, hχ0]
      simp only [D, A]
      have e2 : ∀ a : ℝ, ((0, a, 0) : ℝ × ℝ × ℝ) = a • (0, 1, 0) := fun a => by simp
      have e3 : ∀ a : ℝ, ((0, 0, a) : ℝ × ℝ × ℝ) = a • (0, 0, 1) := fun a => by simp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, Complex.zero_re, Complex.zero_im, Complex.one_re,
        Complex.one_im, Complex.I_re, Complex.I_im, smul_eq_mul, mul_zero, mul_one,
        map_zero]
      generalize fderiv ℝ G (0, 0, c) = L
      rw [e2, e3, show ((1, 0) : ℝ × ℝ × ℝ) = (1, 0, 0) from rfl]
      simp only [map_smul, GaussLinking.det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [hdet, sign_mul, sign_pos (by positivity), one_mul, hsign]

/-- The linking number of two closed curves pushed to different heights, the second the higher,
is that of the first with small push-offs of the second. -/
theorem curveLinkingNumber_push_of_lt
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : ContDiff ℝ ∞ c₁) (h₂ : ContDiff ℝ ∞ c₂)
    (p₁ : Function.Periodic c₁ (2 * Real.pi)) (p₂ : Function.Periodic c₂ (2 * Real.pi)) {δ : ℝ}
    (hpush : ∀ s t u v, |u| < δ → |v| < δ →
      c₁ s + u • ν (c₁ s) = c₂ t + v • ν (c₂ t) → u = v)
    {l : ℤ} (hl : ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber c₁ (pushOff ν ε c₂) = l)
    {u v : ℝ} (hu : |u| < δ) (hv : |v| < δ) (huv : u < v) :
    curveLinkingNumber (pushOff ν u c₁) (pushOff ν v c₂) = l := by
  obtain ⟨ε, hlε, hε, hεδ⟩ :=
    (hl.and (Ioo_mem_nhdsGT (show (0 : ℝ) < δ by linarith [abs_nonneg u]))).exists
  have hs : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)} (f : ℝ → ℝ), ContDiff ℝ ∞ c → ContDiff ℝ ∞ f →
      ContDiff ℝ 2 fun p : ℝ × ℝ => pushOff ν (f p.1) c p.2 := fun f hc hf =>
    ((hc.comp contDiff_snd).add ((hf.comp contDiff_fst).smul
      (hν.comp (hc.comp contDiff_snd)))).of_le (by norm_cast)
  have hp : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)} (a t : ℝ), Function.Periodic c (2 * Real.pi) →
      pushOff ν a c (t + 2 * Real.pi) = pushOff ν a c t := fun a t hc => by
    simp only [pushOff, hc t]
  have hkey := linkingIntegral_eq_of_disjoint_on_uIcc
    (g₁ := fun s => pushOff ν ((1 - s) * u) c₁)
    (g₂ := fun s => pushOff ν ((1 - s) * v + s * ε) c₂)
    (hs (fun s => (1 - s) * u) h₁ (by fun_prop))
    (hs (fun s => (1 - s) * v + s * ε) h₂ (by fun_prop))
    (fun s t => hp _ t p₁) (fun s t => hp _ t p₂) (u := 0) (u' := 1) fun s hs' a b he => ?_
  · rw [← hlε, curveLinkingNumber, curveLinkingNumber]
    have e : pushOff ν 0 c₁ = c₁ := funext fun t => by simp [pushOff]
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add, e] at hkey
    rw [hkey]
  · rw [uIcc_of_le zero_le_one] at hs'
    obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
    obtain ⟨hv1, hv2⟩ := abs_lt.1 hv
    have h01 : 0 ≤ 1 - s := by linarith [hs'.2]
    refine absurd (hpush a b _ _ ?_ ?_ he) (ne_of_lt ?_)
    · rw [abs_lt]
      constructor <;> nlinarith [hs'.1]
    · rcases eq_or_lt_of_le hs'.1 with h | h
      · subst h
        simpa using hv
      · have := mul_lt_mul_of_pos_left hεδ h
        have := mul_le_mul_of_nonneg_left hv2.le h01
        have := mul_le_mul_of_nonneg_left hv1.le h01
        have := mul_pos h hε
        have := mul_pos h (hε.trans hεδ)
        rw [abs_lt]
        constructor <;> linarith
    · rcases eq_or_lt_of_le hs'.1 with h | h
      · subst h
        linarith
      · nlinarith [mul_pos h hε]

/-- **Linking numbers of push-offs.**  Closed curves pushed along `ν` to different heights link
as one links a small push-off of the other, the higher one in the place of the push-off. -/
theorem curveLinkingNumber_push
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : ContDiff ℝ ∞ ν)
    {c₁ c₂ : ℝ → EuclideanSpace ℝ (Fin 3)} (h₁ : ContDiff ℝ ∞ c₁) (h₂ : ContDiff ℝ ∞ c₂)
    (p₁ : Function.Periodic c₁ (2 * Real.pi)) (p₂ : Function.Periodic c₂ (2 * Real.pi)) {δ : ℝ}
    (hpush : ∀ s t u v, |u| < δ → |v| < δ →
      c₁ s + u • ν (c₁ s) = c₂ t + v • ν (c₂ t) → u = v)
    {l₁₂ l₂₁ : ℤ} (h₁₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber c₁ (pushOff ν ε c₂) = l₁₂)
    (h₂₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), curveLinkingNumber c₂ (pushOff ν ε c₁) = l₂₁)
    {u v : ℝ} (hu : |u| < δ) (hv : |v| < δ) :
    (u < v → curveLinkingNumber (pushOff ν u c₁) (pushOff ν v c₂) = l₁₂) ∧
      (v < u → curveLinkingNumber (pushOff ν u c₁) (pushOff ν v c₂) = l₂₁) := by
  refine ⟨curveLinkingNumber_push_of_lt hν h₁ h₂ p₁ p₂ hpush h₁₂ hu hv, fun hvu => ?_⟩
  have hs : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)} (a : ℝ), ContDiff ℝ ∞ c →
      ContDiff ℝ 1 (pushOff ν a c) := fun a hc =>
    (hc.add ((hν.comp hc).const_smul a)).of_le (by norm_cast)
  rw [Knot.HalfSolvable.curveLinkingNumber_symm (hs u h₁) (hs v h₂)
    fun s t he => hvu.ne' (hpush s t u v hu hv he)]
  exact curveLinkingNumber_push_of_lt hν h₂ h₁ p₂ p₁
    (fun s t a b ha hb he => (hpush t s b a hb ha he.symm).symm) h₂₁ hv hu hvu

end FarTopology.Rank.Base

end

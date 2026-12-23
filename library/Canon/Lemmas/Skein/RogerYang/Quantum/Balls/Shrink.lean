/-
Shrinking a standard ball around a puncture across the surface.
-/
import Canon.Lemmas.Skein.RogerYang.Quantum.Balls.Resolves
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureEnds
import Canon.Lemmas.Tangle.TensorIsotopy

/-!
# Shrinking a standard ball

A resolution of two standard strands in a standard ball around a puncture has the class of the
resolutions in all the balls shrunk towards the axis: the ball is first squeezed outside the
middle, which changes neither the strands nor their resolutions as sets, and then shrunk, the
two strands staying the standard strands.

## Main definitions and statements

* `Skein.RogerYang.Quantum.squeeze`: the two horizontal coordinates changed.
* `Skein.RogerYang.Quantum.resolvesTo_squeeze`: the classes in the shrunk balls.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein.RogerYang.Quantum

open Straighten Merge

/-- Both horizontal coordinates multiplied by `s` and then changed by `ξ`. -/
def squeeze (ξ : ℝ → ℝ) (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[ξ (s * p 0), ξ (s * p 1), p 2]

theorem contDiff_squeeze {ξ : ℝ → ℝ} (hξ : ContDiff ℝ ∞ ξ) :
    ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => squeeze ξ q.1 q.2 := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 k := fun k =>
    (contDiff_euclidean.1 contDiff_id k).comp contDiff_snd
  refine (contDiff_piLp 2).2 fun k => ?_
  fin_cases k
  · simpa [squeeze, comp_def] using hξ.comp (contDiff_fst.mul (hk 0))
  · simpa [squeeze, comp_def] using hξ.comp (contDiff_fst.mul (hk 1))
  · simpa [squeeze] using hk 2

theorem preserves_squeeze {ξ : ℝ → ℝ} (hξ : TangleB.IsIncrDiffeo ξ) {s : ℝ} (hs : 0 < s) :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
      (squeeze ξ s) := by
  intro p
  have hG : ContDiff ℝ ∞ (squeeze ξ s) :=
    (contDiff_squeeze hξ.1).comp (contDiff_const.prodMk contDiff_id)
  have hd : ∀ k : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ξ (s * q k))
      ((deriv ξ (s * p k)) • (s • EuclideanSpace.proj (𝕜 := ℝ) k)) p := fun k =>
    (hξ.1.differentiable (by simp) (s * p k)).hasDerivAt.comp_hasFDerivAt
      (f := fun q : EuclideanSpace ℝ (Fin 3) => s * q k) p ((hasFDerivAt_coord k p).const_mul s)
  have g0 := (hasFDerivAt_apply hG 0 p).unique ((hd 0).congr_of_eventuallyEq
    (Eventually.of_forall fun q => by simp [squeeze]))
  have g1 := (hasFDerivAt_apply hG 1 p).unique ((hd 1).congr_of_eventuallyEq
    (Eventually.of_forall fun q => by simp [squeeze]))
  have g2 := (hasFDerivAt_apply hG 2 p).unique ((hasFDerivAt_coord 2 p).congr_of_eventuallyEq
    (Eventually.of_forall fun q => by simp [squeeze]))
  have h0 := fun w => DFunLike.congr_fun g0 w
  have h1 := fun w => DFunLike.congr_fun g1 w
  have h2 := fun w => DFunLike.congr_fun g2 w
  simp only [ContinuousLinearMap.comp_apply, PiLp.proj_apply] at h0 h1 h2
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, h0, h1, h2]
  simp
  exact mul_pos (mul_pos (hξ.2.1 _) hs) (mul_pos (hξ.2.1 _) hs)

/-- An increasing diffeomorphism of the line which is the identity on `[-1, 1]` and carries
`[-3, 3]` into `[-2, 2]`. -/
theorem exists_squeezeLine :
    ∃ ξ : ℝ → ℝ, TangleB.IsIncrDiffeo ξ ∧ (∀ x, |x| ≤ 1 → ξ x = x) ∧
      ξ (-3) = -2 ∧ ξ 3 = 2 := by
  have hlin : TangleB.IsIncrDiffeo fun x : ℝ => 2 / 3 * x :=
    ⟨contDiff_const.mul contDiff_id, fun x => by
      rw [show deriv (fun x : ℝ => 2 / 3 * x) x = 2 / 3 * 1 from
        ((hasDerivAt_id x).const_mul (2 / 3 : ℝ)).deriv]
      norm_num, fun y => ⟨3 / 2 * y, by ring⟩⟩
  have hid : TangleB.IsIncrDiffeo (id : ℝ → ℝ) :=
    ⟨contDiff_id, fun x => by simp, fun y => ⟨y, rfl⟩⟩
  obtain ⟨f, hf, hfl, hfr⟩ := hlin.exists_glue hid (a := -3) (b := -1) (by norm_num) (by norm_num)
  have hf1 : f 1 = 1 := hfr 1 (by norm_num)
  obtain ⟨ξ, hξ, hξl, hξr⟩ := hf.exists_glue hlin (a := 1) (b := 3) (by norm_num)
    (by rw [hf1]; norm_num)
  refine ⟨ξ, hξ, fun x hx => ?_, ?_, ?_⟩
  · rw [hξl x (abs_le.1 hx).2, hfr x (abs_le.1 hx).1]
    rfl
  · rw [hξl _ (by norm_num), hfl _ le_rfl]; norm_num
  · rw [hξr _ le_rfl]; norm_num

variable {ξ : ℝ → ℝ} (hξ : TangleB.IsIncrDiffeo ξ) (hone : ∀ x, |x| ≤ 1 → ξ x = x)
  (hneg : ξ (-3) = -2) (hpos : ξ 3 = 2)

section
include hξ hneg hpos

/-- The squeezed standard ball is in the standard ball. -/
theorem squeeze_mem_standardBall {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ standardBall) : squeeze ξ s p ∈ standardBall := by
  have hm := strictMono_of_deriv_pos hξ.2.1
  have hb : ∀ x, |x| ≤ 3 → |ξ (s * x)| ≤ 2 := fun x hx => by
    obtain ⟨x0, x1⟩ := abs_le.1 hx
    refine abs_le.2 ⟨hneg ▸ hm.monotone ?_, hpos ▸ hm.monotone ?_⟩ <;> nlinarith [hs.1, hs.2]
  intro k
  fin_cases k
  · simpa [squeeze] using (hb _ (hp 0)).trans (by norm_num)
  · simpa [squeeze] using (hb _ (hp 1)).trans (by norm_num)
  · simpa [squeeze] using hp 2

end

section
include hξ hone

theorem squeeze_eq_zero_iff {s : ℝ} (hs : 0 < s) (p : EuclideanSpace ℝ (Fin 3)) :
    (squeeze ξ s p 0 = 0 ∧ squeeze ξ s p 1 = 0) ↔ (p 0 = 0 ∧ p 1 = 0) := by
  have h0 : ξ 0 = 0 := hone 0 (by norm_num)
  have hz : ∀ x, ξ (s * x) = 0 ↔ x = 0 := fun x =>
    ⟨fun h => by
      have := (strictMono_of_deriv_pos hξ.2.1).injective (h.trans h0.symm)
      simpa [hs.ne'] using this,
      fun h => by rw [h, mul_zero, h0]⟩
  simp [squeeze, hz]

theorem squeeze_mem_punctureStrands_iff {s : ℝ} (hs : 0 < s) (p : EuclideanSpace ℝ (Fin 3)) :
    squeeze ξ s p ∈ punctureStrands ↔ p ∈ punctureStrands := by
  have hm := strictMono_of_deriv_pos hξ.2.1
  have h0 : ξ 0 = 0 := hone 0 (by norm_num)
  have e0 : ∀ x, ξ (s * x) = 0 ↔ x = 0 := fun x =>
    ⟨fun h => by simpa [hs.ne'] using hm.injective (h.trans h0.symm),
      fun h => by rw [h, mul_zero, h0]⟩
  have e1 : ∀ x, ξ (s * x) ≤ 0 ↔ x ≤ 0 := fun x => by
    have h := hm.le_iff_le (a := s * x) (b := 0)
    rw [h0] at h
    rw [h]
    constructor <;> intro <;> nlinarith
  have e2 : ∀ x, 0 ≤ ξ (s * x) ↔ 0 ≤ x := fun x => by
    have h := hm.le_iff_le (a := 0) (b := s * x)
    rw [h0] at h
    rw [h]
    constructor <;> intro <;> nlinarith
  simp [punctureStrands, squeeze, e0, e1, e2]

theorem squeeze_mem_punctureResolution_iff {e : ℝ} (he : |e| = 1)
    (p : EuclideanSpace ℝ (Fin 3)) :
    squeeze ξ 1 p ∈ punctureResolution e ↔ p ∈ punctureResolution e := by
  have hm := strictMono_of_deriv_pos hξ.2.1
  simp only [punctureResolution, mem_ofPred_eq, squeeze, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  -- `ξ` fixes the middle, where the resolution turns, and keeps the two outer parts
  have key : ∀ x, hill (ξ x) = hill x ∧ resHeight (ξ x) = resHeight x := fun x => by
    rcases le_or_gt |x| 1 with hx | hx
    · rw [hone x hx]; exact ⟨rfl, rfl⟩
    · rcases lt_abs.1 hx with h | h
      · have hξx : 1 ≤ ξ x := (hone 1 (by norm_num)) ▸ hm.monotone h.le
        rw [hill_eq_zero_of_one_le_abs (le_abs.2 (Or.inl hξx)),
          hill_eq_zero_of_one_le_abs hx.le, resHeight_of_ge hξx, resHeight_of_ge h.le]
        exact ⟨rfl, rfl⟩
      · have hξx : ξ x ≤ -1 := (hone (-1) (by norm_num)) ▸ hm.monotone (by linarith)
        rw [hill_eq_zero_of_one_le_abs (le_abs.2 (Or.inr (le_neg.2 hξx))),
          hill_eq_zero_of_one_le_abs hx.le, resHeight_of_le hξx, resHeight_of_le (by linarith)]
        exact ⟨rfl, rfl⟩
  obtain ⟨kh, kr⟩ := key (p 0)
  change (ξ (p 1) = e * hill (ξ (p 0)) ∧ |p 2 - resHeight (ξ (p 0))| ≤ 1 / 4) ↔
    (p 1 = e * hill (p 0) ∧ |p 2 - resHeight (p 0)| ≤ 1 / 4)
  rw [kh, kr]
  have hb : |e * hill (p 0)| ≤ 1 := by
    rw [abs_mul, he, one_mul, hill, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => by rw [h, hone _ hb]⟩
  exact hm.injective (h.trans (hone _ hb).symm)

end

/-- A short change of time which runs as `g` at the speed `τ` up to the time `3 / τ`. -/
theorem exists_shortReparam {g : ℝ → ℝ} (hg : TangleB.IsIncrDiffeo g) (h0 : g 0 = 0)
    (h3 : g 3 = 2) {τ : ℝ} (hτ : 10 ≤ τ) :
    ∃ T : ℝ → ℝ, IsRectReparam (fun p => (T p.1, p.2)) ∧
      (∀ t, t ≤ 3 / τ → T t = g (τ * t) / τ) ∧ ∀ t, 1 / 2 ≤ t → T t = t := by
  have hτ0 : 0 < τ := by linarith
  have hf : TangleB.IsIncrDiffeo fun t => g (τ * t) / τ := by
    refine ⟨(hg.1.comp (contDiff_const.mul contDiff_id)).div_const τ, fun t => ?_, fun y => ?_⟩
    · have hd := ((hg.1.differentiable (by simp) (τ * t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul τ)).div_const τ
      rw [show deriv (fun t => g (τ * t) / τ) t = _ from hd.deriv]
      simp only [mul_one]
      exact div_pos (mul_pos (hg.2.1 _) hτ0) hτ0
    · obtain ⟨x, hx⟩ := hg.2.2 (τ * y)
      exact ⟨x / τ, by simp only [mul_div_cancel₀ x hτ0.ne', hx, mul_div_cancel_left₀ y hτ0.ne']⟩
  have hid : TangleB.IsIncrDiffeo (id : ℝ → ℝ) :=
    ⟨contDiff_id, fun x => by simp, fun y => ⟨y, rfl⟩⟩
  obtain ⟨T, hT, hl, hr⟩ := hf.exists_glue hid (a := 3 / τ) (b := 1 / 2)
    (by rw [div_lt_iff₀ hτ0]; linarith)
    (by
      simp only [mul_div_cancel₀ (3 : ℝ) hτ0.ne', h3, id_eq]
      rw [div_lt_iff₀ hτ0]
      linarith)
  refine ⟨T, ?_, hl, hr⟩
  have hm := strictMono_of_deriv_pos hT.2.1
  have t0 : T 0 = 0 := by rw [hl 0 (by positivity)]; simp [h0]
  have t1 : T 1 = 1 := hr 1 (by norm_num)
  have hI : ∀ x ∈ Icc (0 : ℝ) 1, T x ∈ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨t0 ▸ hm.monotone hx.1, t1 ▸ hm.monotone hx.2⟩
  refine ⟨((hT.1.comp contDiff_fst).prodMk contDiff_snd).contDiffOn,
    fun p hp => ⟨hI _ hp.1, hp.2⟩, fun p _ q _ e => ?_, fun q hq => ?_, fun p hp => ?_,
    fun p hp => ?_, fun t _ s _ => rfl, fun t _ s _ s' _ h => h⟩
  · simp only [Prod.mk.injEq] at e
    exact Prod.ext (hm.injective e.1) e.2
  · obtain ⟨x, hx⟩ := hT.2.2 q.1
    exact ⟨(x, q.2), ⟨⟨hm.le_iff_le.1 (by rw [t0, hx]; exact hq.1.1),
      hm.le_iff_le.1 (by rw [t1, hx]; exact hq.1.2)⟩, hq.2⟩, Prod.ext hx rfl⟩
  · have hd : HasFDerivAt (fun p : ℝ × ℝ => (T p.1, p.2))
        (((deriv T p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      ((hT.1.differentiable (by simp) p.1).hasDerivAt.comp_hasFDerivAt
        (f := fun p : ℝ × ℝ => p.1) p hasFDerivAt_fst).prodMk hasFDerivAt_snd
    rw [hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_bandRect p hp)]
    intro x y e
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp [(hT.2.1 p.1).ne'] at e1 e2
    exact Prod.ext e1 e2
  · constructor <;> rintro (h | h)
    · exact Or.inl (hm.injective (h.trans t0.symm))
    · exact Or.inr (hm.injective (h.trans t1.symm))
    · exact Or.inl (by simp [h, t0])
    · exact Or.inr (by simp [h, t1])

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {V : Set Sbar} {v : Sbar}
  {o : Manifold.Orientation (𝓡 2) Sbar} {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ} {n m : ℕ}
  {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

/-- **The classes in the shrunk balls.**  In every small enough shrunk ball the resolution of a
pair of standard strands has the class of the resolution in the ball itself. -/
theorem resolvesTo_squeeze (hB : IsPunctureBall o V v φ) (hP : IsLinkParam V c a) {L K : Link V}
    (hL : L.1 = bandSystemSet c a)
    (hset : L.1 ∩ φ '' standardBall = φ '' (punctureStrands ∩ standardBall))
    {j₁ j₂ : Fin m} {η₁ η₂ : Bool} (hne : (j₁, η₁) ≠ (j₂, η₂)) {lam : ℝ}
    (hlam : lam ∈ Ioc (0 : ℝ) (1 / 4)) (h₁ : IsStrandEnd φ 1 lam (a j₁ ∘ endFlip η₁))
    (h₂ : IsStrandEnd φ (-1) lam (a j₂ ∘ endFlip η₂)) {e : ℝ} (he : |e| = 1)
    (hKin : K.1 ∩ φ '' standardBall = φ '' (punctureResolution e ∩ standardBall))
    (hKout : L.1 \ φ '' standardBall = K.1 \ φ '' standardBall) :
    ResolvesTo (fun s p => φ (squeeze id s p)) L.1 e (LinkClass.mk K) := by
  obtain ⟨ξ, hξ, hone, hneg, hpos⟩ := exists_squeezeLine
  have hξm := strictMono_of_deriv_pos hξ.2.1
  have hξ0 : ξ 0 = 0 := hone 0 (by norm_num)
  set τ := 5 / 2 / lam with hτdef
  have hτ : 10 ≤ τ := by rw [hτdef, le_div_iff₀ hlam.1]; linarith [hlam.2]
  have hτ0 : 0 < τ := by linarith
  have hξ' : TangleB.IsIncrDiffeo fun x => -ξ (-x) := by
    refine ⟨(hξ.1.comp contDiff_neg).neg, fun x => ?_, fun y => ?_⟩
    · have hd := ((hξ.1.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg).neg
      rw [show deriv (fun x => -ξ (-x)) x = _ from hd.deriv]
      simpa using hξ.2.1 (-x)
    · obtain ⟨x, hx⟩ := hξ.2.2 (-y)
      exact ⟨-x, by simp [hx]⟩
  obtain ⟨T₁, hT₁, hT₁l, hT₁r⟩ := exists_shortReparam hξ' (by simp [hξ0]) (by simp [hneg]) hτ
  obtain ⟨T₂, hT₂, hT₂l, hT₂r⟩ := exists_shortReparam hξ hξ0 hpos hτ
  -- the parameters
  have hR₁ := isRectReparam_comp (isRectReparam_endFlip η₁)
    (isRectReparam_comp hT₁ (isRectReparam_endFlip η₁))
  have hR₂ := isRectReparam_comp (isRectReparam_endFlip η₂)
    (isRectReparam_comp hT₂ (isRectReparam_endFlip η₂))
  set R₁ := endFlip η₁ ∘ (fun p : ℝ × ℝ => (T₁ p.1, p.2)) ∘ endFlip η₁ with hR₁def
  set R₂ := endFlip η₂ ∘ (fun p : ℝ × ℝ => (T₂ p.1, p.2)) ∘ endFlip η₂ with hR₂def
  obtain ⟨hP₁, es₁⟩ := hP.update_reparam j₁ hR₁
  obtain ⟨hP₂, es₂⟩ := hP₁.update_reparam j₂ hR₂
  set a₁ := update a j₁ (a j₁ ∘ R₁) with ha₁
  set a₂ := update a₁ j₂ (a₁ j₂ ∘ R₂) with ha₂
  have hg : ∀ {g : ℝ → ℝ}, StrictMono g → g 0 = 0 → g 3 = 2 → ∀ {T : ℝ → ℝ},
      (∀ t, t ≤ 3 / τ → T t = g (τ * t) / τ) → ∀ {t : ℝ}, t ∈ Icc 0 (3 / τ) →
      T t ∈ Icc 0 lam ∧ τ * T t = g (τ * t) := fun {g} hm h0 h3 {T} hT {t} ht => by
    have ht' := (le_div_iff₀' hτ0).1 ht.2
    rw [hT t ht.2, mul_div_cancel₀ _ hτ0.ne']
    refine ⟨⟨div_nonneg (h0 ▸ hm.monotone (mul_nonneg hτ0.le ht.1)) hτ0.le, ?_⟩, rfl⟩
    calc g (τ * t) / τ ≤ 2 / τ := div_le_div_of_nonneg_right (h3 ▸ hm.monotone ht') hτ0.le
      _ ≤ lam := by rw [div_le_iff₀ hτ0, hτdef, mul_div_cancel₀ _ hlam.1.ne']; norm_num
  have hother : ∀ (η η' : Bool), η' = !η → ∀ p : ℝ × ℝ,
      endFlip η' (endFlip η p) = (1 - p.1, p.2) := by
    rintro η _ rfl p
    cases η <;> simp [endFlip]
  have hbool : j₁ = j₂ → η₂ = !η₁ := fun e' => by
    cases η₁ <;> cases η₂ <;> first | rfl | exact absurd (by rw [e']) hne
  have hthree : ∀ t : ℝ, t ≤ 3 / τ → t ≤ 1 / 2 := fun t ht => by
    refine ht.trans ?_
    rw [div_le_iff₀ hτ0]
    linarith
  have hup : ∀ t ∈ Icc (0 : ℝ) (3 / τ), ∀ s ∈ Icc (-1 : ℝ) 1,
      a₂ j₁ (endFlip η₁ (t, s)) = φ !₂[ξ (-(τ * t)), 0, 1 + s / 4] := by
    intro t ht s hs
    obtain ⟨hTI, hTv⟩ := hg (strictMono_of_deriv_pos hξ'.2.1) (by simp [hξ0]) (by simp [hneg])
      hT₁l ht
    have hstep : a₂ j₁ (endFlip η₁ (t, s)) = a j₁ (endFlip η₁ (T₁ t, s)) := by
      rw [ha₂]
      rcases eq_or_ne j₁ j₂ with e' | e'
      · subst e'
        rw [update_self, comp_apply, ha₁, update_self, comp_apply, hR₂def, comp_apply, comp_apply,
          hother η₁ η₂ (hbool rfl), hT₂r _ (by linarith [hthree t ht.2]),
          ← hother η₁ η₂ (hbool rfl) (t, s), endFlip_endFlip]
        simp [hR₁def, endFlip_endFlip]
      · rw [update_of_ne e', ha₁, update_self]
        simp [hR₁def, endFlip_endFlip]
    rw [hstep]
    refine (h₁ (T₁ t, s) ⟨⟨hTI.1, by linarith [hTI.2, hlam.2]⟩, hs⟩ hTI.2).trans
      (congrArg φ ?_)
    ext k
    fin_cases k <;> simp [← hτdef, hTv]
  have hdown : ∀ t ∈ Icc (0 : ℝ) (3 / τ), ∀ s ∈ Icc (-1 : ℝ) 1,
      a₂ j₂ (endFlip η₂ (t, s)) = φ !₂[ξ (τ * t), 0, -1 + s / 4] := by
    intro t ht s hs
    obtain ⟨hTI, hTv⟩ := hg hξm hξ0 hpos hT₂l ht
    have hstep : a₂ j₂ (endFlip η₂ (t, s)) = a j₂ (endFlip η₂ (T₂ t, s)) := by
      rw [ha₂, update_self, comp_apply, hR₂def]
      simp only [comp_apply, endFlip_endFlip]
      rw [ha₁]
      rcases eq_or_ne j₂ j₁ with e' | e'
      · subst e'
        have hη : η₁ = !η₂ := by rw [hbool rfl, Bool.not_not]
        rw [update_self, comp_apply, hR₁def, comp_apply, comp_apply, hother η₂ η₁ hη,
          hT₁r _ (by linarith [hTI.2, hlam.2]), ← hother η₂ η₁ hη (T₂ t, s), endFlip_endFlip]
      · rw [update_of_ne e']
    rw [hstep]
    refine (h₂ (T₂ t, s) ⟨⟨hTI.1, by linarith [hTI.2, hlam.2]⟩, hs⟩ hTI.2).trans
      (congrArg φ ?_)
    ext k
    fin_cases k <;> simp [← hτdef, hTv]
  set f : Fin m → Bool := fun k => if k = j₁ then !η₁ else if k = j₂ then η₂ else false
  have hf₂ : f j₂ = η₂ := by
    by_cases hj : j₂ = j₁
    · simp only [f, if_pos hj]
      exact (hbool hj.symm).symm
    · simp [f, hj]
  set b : Fin m → ℝ × ℝ → Sbar × ℝ := fun k => a₂ k ∘ endFlip (f k)
  have hbset : bandSystemSet c b = L.1 := by
    rw [bandSystemSet_comp_endFlip, es₂, es₁, hL]
  have hbP : IsLinkParam V c b := hP₂.comp_endFlip f
  have hφinj := hB.1.2.2
  have hmem := fun s hs p hp => squeeze_mem_standardBall hξ hneg hpos (s := s) hs (p := p) hp
  -- the resolution in the squeezed ball is `K`
  have hK : (L.1 \ (fun p => φ (squeeze ξ 1 p)) '' standardBall) ∪
      (fun p => φ (squeeze ξ 1 p)) '' (punctureResolution e ∩ standardBall) = K.1 := by
    have hres := squeeze_mem_punctureResolution_iff hξ hone he
    have hstr := squeeze_mem_punctureStrands_iff hξ hone (s := (1 : ℝ)) one_pos
    -- outside the squeezed ball the strands are the resolution
    have houter : ∀ q ∈ standardBall, (∀ p ∈ standardBall, squeeze ξ 1 p ≠ q) →
        (q ∈ punctureStrands ↔ q ∈ punctureResolution e) := by
      intro q hq hno
      obtain ⟨x, hx⟩ := hξ.2.2 (q 0)
      obtain ⟨y, hy⟩ := hξ.2.2 (q 1)
      have hout : (1 < |q 0|) ∨ (1 < |q 1|) := by
        by_contra hcon
        rw [not_or, not_lt, not_lt] at hcon
        refine hno q hq ?_
        ext k
        fin_cases k <;> simp [squeeze, hone _ hcon.1, hone _ hcon.2]
      constructor
      · rintro (⟨hq1, hq0, hz⟩ | ⟨hq1, hq0, hz⟩) <;> rcases hout with h | h
        · have hx' : q 0 ≤ -1 := by rw [abs_of_nonpos hq0] at h; linarith
          refine ⟨by rw [hq1, hill_eq_zero_of_one_le_abs h.le, mul_zero], ?_⟩
          change |q 2 - resHeight (q 0)| ≤ 1 / 4
          rwa [resHeight_of_le hx']
        · simp [hq1] at h; linarith
        · have hx' : 1 ≤ q 0 := by rw [abs_of_nonneg hq0] at h; linarith
          refine ⟨by rw [hq1, hill_eq_zero_of_one_le_abs h.le, mul_zero], ?_⟩
          change |q 2 - resHeight (q 0)| ≤ 1 / 4
          rw [resHeight_of_ge hx']
          simpa using hz
        · simp [hq1] at h; linarith
      · rintro ⟨hq1, hz⟩
        change |q 2 - resHeight (q 0)| ≤ 1 / 4 at hz
        rcases hout with h | h
        · rcases lt_abs.1 h with h' | h'
          · rw [resHeight_of_ge h'.le] at hz
            exact Or.inr ⟨by rw [hq1, hill_eq_zero_of_one_le_abs h.le, mul_zero],
              by linarith, by simpa using hz⟩
          · rw [resHeight_of_le (by linarith)] at hz
            exact Or.inl ⟨by rw [hq1, hill_eq_zero_of_one_le_abs h.le, mul_zero],
              by linarith, hz⟩
        · rw [hq1, abs_mul, he, one_mul, hill, abs_of_nonneg (Real.smoothTransition.nonneg _)] at h
          exact absurd (Real.smoothTransition.le_one _) (not_le.2 h)
    ext x
    by_cases hxb : x ∈ φ '' standardBall
    · obtain ⟨q, hq, rfl⟩ := hxb
      have iL : φ q ∈ L.1 ↔ q ∈ punctureStrands := by
        refine ⟨fun h => ?_, fun h => (hset.symm.subset ⟨q, ⟨h, hq⟩, rfl⟩).1⟩
        obtain ⟨q', ⟨hs', hq'⟩, e'⟩ := hset.subset ⟨h, q, hq, rfl⟩
        rwa [← hφinj hq' hq e']
      have iK : φ q ∈ K.1 ↔ q ∈ punctureResolution e := by
        refine ⟨fun h => ?_, fun h => (hKin.symm.subset ⟨q, ⟨h, hq⟩, rfl⟩).1⟩
        obtain ⟨q', ⟨hs', hq'⟩, e'⟩ := hKin.subset ⟨h, q, hq, rfl⟩
        rwa [← hφinj hq' hq e']
      have hcan : ∀ p ∈ standardBall, φ (squeeze ξ 1 p) = φ q → squeeze ξ 1 p = q :=
        fun p hp e' => hφinj (hmem 1 (by norm_num) p hp) hq e'
      simp only [mem_union, Set.mem_sdiff, mem_image, iL, iK]
      by_cases hin : ∃ p ∈ standardBall, squeeze ξ 1 p = q
      · obtain ⟨p, hp, rfl⟩ := hin
        constructor
        · rintro (⟨-, hn⟩ | ⟨p', ⟨hp', hpb⟩, e'⟩)
          · exact absurd ⟨p, hp, rfl⟩ hn
          · rw [← hcan p' hpb e']
            exact (hres p').2 hp'
        · exact fun h => Or.inr ⟨p, ⟨(hres p).1 h, hp⟩, rfl⟩
      · push Not at hin
        constructor
        · rintro (⟨hs', -⟩ | ⟨p', ⟨-, hpb⟩, e'⟩)
          · exact (houter q hq hin).1 hs'
          · exact absurd (hcan p' hpb e') (hin p' hpb)
        · exact fun h => Or.inl ⟨(houter q hq hin).2 h,
            fun ⟨p', hp', e'⟩ => hin p' hp' (hcan p' hp' e')⟩
    · have hsub : ∀ p ∈ standardBall, φ (squeeze ξ 1 p) ≠ x := fun p hp e' =>
        hxb ⟨_, hmem 1 (by norm_num) p hp, e'⟩
      have hKL : x ∈ L.1 ↔ x ∈ K.1 :=
        ⟨fun h => (hKout.subset ⟨h, hxb⟩).1, fun h => (hKout.symm.subset ⟨h, hxb⟩).1⟩
      simp only [mem_union, Set.mem_sdiff, mem_image, hKL]
      constructor
      · rintro (⟨h, -⟩ | ⟨p, ⟨-, hp⟩, e'⟩)
        · exact h
        · exact absurd e' (hsub p hp)
      · exact fun h => Or.inl ⟨h, fun ⟨p, hp, e'⟩ => hsub p hp e'⟩
  -- shrinking
  filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 3 by norm_num)] with s hs
  set sp : ℝ → ℝ := fun u => 1 + (s - 1) * Real.smoothTransition u with hspdef
  have hsp : ContDiff ℝ ∞ sp :=
    contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)
  have hspI : ∀ u, sp u ∈ Ioc (0 : ℝ) 1 := fun u => by
    have h0 := Real.smoothTransition.nonneg u
    have h1 := Real.smoothTransition.le_one u
    constructor <;> simp only [sp] <;> nlinarith [hs.1, hs.2]
  have hψ : ∀ u, IsOrientedBall (thickenedOrientation o) fun p => φ (squeeze ξ (sp u) p) := by
    intro u
    refine hB.1.comp_euclidean ⟨((contDiff_squeeze hξ.1).comp
      (contDiff_const.prodMk contDiff_id)).contMDiff, preserves_squeeze hξ (hspI u).1,
      fun p _ q _ e' => ?_⟩ (image_subset_iff.2 fun p hp => hmem _ (hspI u) p hp)
    have hk : ∀ k, squeeze ξ (sp u) p k = squeeze ξ (sp u) q k := fun k => by rw [e']
    have k0 := hk 0
    have k1 := hk 1
    have k2 := hk 2
    simp [squeeze, hξm.injective.eq_iff, (hspI u).1.ne'] at k0 k1 k2
    ext k
    fin_cases k
    exacts [k0, k1, k2]
  have hF : IsStrandFamily o V v (fun u p => φ (squeeze ξ (sp u) p)) (fun _ => c) (fun _ => b)
      j₁ j₂ (fun u => sp u / τ) (fun u => sp u / τ) (fun u x => x / (sp u / τ)) := by
    have hc0 : ∀ u, 0 < sp u / τ := fun u => div_pos (hspI u).1 hτ0
    have hc6 : ∀ u, sp u / τ < 1 / 6 := fun u => by
      rw [div_lt_iff₀ hτ0]; linarith [(hspI u).2]
    refine ⟨hbP.isSmoothBandDeformation_const, hB.1.1.comp ((contDiff_squeeze hξ.1).comp
        ((hsp.comp contDiff_fst).prodMk contDiff_snd)).contMDiff,
      hsp.continuous.div_const τ, hsp.continuous.div_const τ,
      contDiff_snd.div ((hsp.comp contDiff_fst).div_const τ) fun q => (hc0 q.1).ne',
      fun u => ⟨hbP, hψ u, fun p hp => ?_, ?_, ?_, ⟨hc0 u, hc6 u⟩, ⟨hc0 u, hc6 u⟩,
        fun x hx t ht => ?_, fun x hx t ht => ?_⟩, fun u => isWindowScale_div (hc0 u)⟩
    · rw [IsPunctureBall.fst_mem_iff hB (hmem _ (hspI u) p hp)]
      exact squeeze_eq_zero_iff hξ hone (hspI u).1 p
    · obtain ⟨ψ, h, -, hψ0, hval, -⟩ := hB.2
      simp [hval, squeeze, hξ0, hψ0]
    · rw [hbset]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨hxL, p, hp, rfl⟩
        obtain ⟨q, ⟨hqs, hq⟩, e'⟩ := hset.subset ⟨hxL, _, hmem _ (hspI u) p hp, rfl⟩
        rw [hφinj hq (hmem _ (hspI u) p hp) e'] at hqs
        exact ⟨p, ⟨(squeeze_mem_punctureStrands_iff hξ hone (hspI u).1 p).1 hqs, hp⟩, rfl⟩
      · rintro _ ⟨p, ⟨hps, hp⟩, rfl⟩
        exact ⟨(hset.symm.subset ⟨_, ⟨(squeeze_mem_punctureStrands_iff hξ hone
          (hspI u).1 p).2 hps, hmem _ (hspI u) p hp⟩, rfl⟩).1, p, hp, rfl⟩
    · have hT : -(sp u / τ * x) ∈ Icc (0 : ℝ) (3 / τ) := by
        refine ⟨by nlinarith [hc0 u, hx.2], ?_⟩
        rw [div_mul_eq_mul_div, ← neg_div, div_le_div_iff_of_pos_right hτ0]
        nlinarith [(hspI u).1, (hspI u).2, hx.1, hx.2]
      have hflip : endFlip (f j₁) (1 + sp u / τ * x, t) = endFlip η₁ (-(sp u / τ * x), t) := by
        simp only [f, if_pos]
        cases η₁ <;> simp [endFlip]
      simp only [b, comp_apply, hflip, hup _ hT t ht]
      refine congrArg φ ?_
      ext k
      fin_cases k <;> simp [squeeze, hξ0]
      congr 1
      field_simp
    · have hT : sp u / τ * x ∈ Icc (0 : ℝ) (3 / τ) := by
        refine ⟨mul_nonneg (hc0 u).le hx.1, ?_⟩
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hτ0]
        nlinarith [(hspI u).1, (hspI u).2, hx.1, hx.2]
      simp only [b, comp_apply, hf₂, hdown _ hT t ht]
      refine congrArg φ ?_
      ext k
      fin_cases k <;> simp [squeeze, hξ0]
      congr 1
      field_simp
  choose n' m' c' b' hP' hm' hS using fun u => (hF.isStrandPair u).exists_isLinkParam_join he
  refine ⟨linkOf (hP' 1), ?_, ?_⟩
  · change bandSystemSet (c' 1) (b' 1) = _
    rw [hS 1, hbset]
    have h1 : sp 1 = s := by simp [sp]
    have hEq : EqOn (fun p => φ (squeeze ξ (sp 1) p)) (fun p => φ (squeeze id s p))
        standardBall := fun p hp => by
      have hb : ∀ k : Fin 3, |s * p k| ≤ 1 := fun k => by
        rw [abs_mul, abs_of_pos hs.1]; nlinarith [hp k, abs_nonneg (p k), hs.2]
      simp [h1, squeeze, hone _ (hb 0), hone _ (hb 1)]
    rw [hEq.image_eq, (hEq.mono inter_subset_right).image_eq]
  · rw [← hF.mk_eq e he (fun u => linkOf (hP' u)) hS]
    refine congrArg LinkClass.mk (Subtype.ext ?_)
    change bandSystemSet (c' 0) (b' 0) = K.1
    rw [hS 0, hbset, show sp 0 = 1 by simp [sp]]
    exact hK

end Skein.RogerYang.Quantum

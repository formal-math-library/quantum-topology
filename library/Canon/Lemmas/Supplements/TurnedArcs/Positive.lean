/-
Pushes which move a rectangle to its positive side: mixtures and families.
-/
import Canon.Lemmas.Supplements.TurnedArcs.Basic
import Canon.Lemmas.Supplements.TurnedArcs.OrientationFamily
import Canon.Lemmas.Manifold.Orientation.EuclideanDet
import Canon.Lemmas.Skein.RelTwist.Frame

/-!
# Mixtures and families of positive pushes

Two pushes which move a rectangle to its positive side are joined by a path of such pushes: for the
part `ψ` of the time the one push acts, and for the rest of the time the other one.  A push which
moves a rectangle to its positive side along its centre line moves the nearby rectangles of a family
to their positive sides.

## Main results

* `Supplements.TurnedArcs.isPositiveAt_mixPush`: mixtures of positive pushes are positive.
* `Supplements.TurnedArcs.IsPush.eventually_isPositiveAt`: positive pushes in a family.
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace Supplements.TurnedArcs

section Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- Preserving orientation at a point depends on the value and the differential there only. -/
theorem preservesAt_of_mfderiv_eq {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
    {f g : M → M'} {x : M} (hf : o.PreservesAt o' f x) (hx : f x = g x)
    (hd : ∀ v : E, (mfderiv I I' f x v : E') = mfderiv I I' g x v) : o.PreservesAt o' g x := by
  have key : ∀ (y : M') (_ : f x = y) (D : E →L[ℝ] E')
      (_ : ∀ v : E, (mfderiv I I' f x v : E') = D v),
      ∃ A : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' y, (∀ v, A v = D v) ∧
        _root_.Orientation.reindex ℝ (TangentSpace I' y) (finCongr A.finrank_eq)
          (_root_.Orientation.map (Fin (Module.finrank ℝ E)) A (o.toFun x)) = o'.toFun y := by
    rintro y rfl D hD
    obtain ⟨A, hA, hAo⟩ := hf
    exact ⟨A, fun v => (hA v).trans (hD v), hAo⟩
  exact key (g x) hx (mfderiv I I' g x) hd

end Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {D D₀ D₁ : ℝ × ℝ × W → W} {ψ : ℝ → ℝ}

/-- The mixture of two pushes: for the part `ψ` of the time the push `D₁` acts, after the push `D₀`
has acted for the rest of the time. -/
def mixPush (ψ : ℝ → ℝ) (D₀ D₁ : ℝ × ℝ × W → W) (p : ℝ × ℝ × W) : W :=
  D₁ (p.1, ψ p.1 * p.2.1, D₀ (p.1, (1 - ψ p.1) * p.2.1, p.2.2))

/-- The mixture in which the second push does not act. -/
theorem mixPush_zero (h₁ : IsPush I D₁) : mixPush (fun _ => 0) D₀ D₁ = D₀ := by
  funext p
  simp [mixPush, h₁.zero]

/-- The mixture in which the first push does not act. -/
theorem mixPush_one (h₀ : IsPush I D₀) : mixPush (fun _ => 1) D₀ D₁ = D₁ := by
  funext p
  simp [mixPush, h₀.zero]

/-- A mixture of pushes is a push. -/
theorem IsPush.mixPush (h₀ : IsPush I D₀) (h₁ : IsPush I D₁) (hψ : ContDiff ℝ ∞ ψ) :
    IsPush I (mixPush ψ D₀ D₁) := by
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × W => ψ p.1 :=
    hψ.contMDiff.comp contMDiff_fst
  have hτ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × ℝ × W => p.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  have hx : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I ∞ fun p : ℝ × ℝ × W => p.2.2 :=
    contMDiff_snd.comp contMDiff_snd
  refine ⟨h₁.contMDiff.comp (contMDiff_fst.prodMk ((hs.mul hτ).prodMk
    (h₀.contMDiff.comp (contMDiff_fst.prodMk (((contMDiff_const.sub hs).mul hτ).prodMk hx))))),
    fun s x => ?_⟩
  simp [TurnedArcs.mixPush, h₀.zero, h₁.zero]

/-- The differentials of the rectangles thickened by all mixtures of two pushes, at a point of the
centre line, factor over one linear map. -/
theorem exists_mfderiv_thicken_mixPush (h₀ : IsPush I D₀) (h₁ : IsPush I D₁) {a : ℝ × ℝ → W} {s : ℝ}
    (ha : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a (s, 0)) :
    ∃ L : ℝ × ℝ × ℝ × ℝ →L[ℝ] E, ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → ∀ v : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) I (thicken (mixPush ψ D₀ D₁) a) !₂[s, 0, 0] v : E) =
        L (v 0, ψ s * v 2, (1 - ψ s) * v 2, v 1) := by
  let Ψ : ℝ × ℝ × ℝ × ℝ → W := fun p => D₁ (p.1, p.2.1, D₀ (p.1, p.2.2.1, a (p.1, p.2.2.2)))
  have hΨ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ Ψ (s, 0, 0, 0) := by
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I ∞ (fun p : ℝ × ℝ × ℝ × ℝ => a (p.1, p.2.2.2))
        (s, 0, 0, 0) :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ)) (g := a)
        (f := fun p : ℝ × ℝ × ℝ × ℝ => ((p.1, p.2.2.2) : ℝ × ℝ)) _ ha
        (ContDiff.contMDiff (by fun_prop)).contMDiffAt
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.1 := contDiff_fst
    have hc' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => p.2 := contDiff_snd
    have h2 := h₀.contMDiff.contMDiffAt.comp (s, 0, 0, 0) (hc.contMDiff.contMDiffAt.prodMk
      (hc'.snd.fst.contMDiff.contMDiffAt.prodMk h3))
    exact h₁.contMDiff.contMDiffAt.comp (s, 0, 0, 0) (hc.contMDiff.contMDiffAt.prodMk
      (hc'.fst.contMDiff.contMDiffAt.prodMk h2))
  refine ⟨mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I Ψ (s, 0, 0, 0), fun ψ hψ v => ?_⟩
  let κ : EuclideanSpace ℝ (Fin 3) → ℝ × ℝ × ℝ × ℝ := fun q =>
    (q 0, ψ (q 0) * q 2, (1 - ψ (q 0)) * q 2, q 1)
  have hκ0 : κ !₂[s, 0, 0] = (s, 0, 0, 0) := by simp [κ]
  have hp : ∀ j : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) !₂[s, 0, 0] := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hψ' : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => ψ (q 0)) !₂[s, 0, 0] :=
    DifferentiableAt.comp (g := ψ) _ ((hψ.differentiable (by simp)) _) (hp 0).differentiableAt
  obtain ⟨K, hκ, hK⟩ : ∃ K : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ × ℝ,
      HasFDerivAt κ K !₂[s, 0, 0] ∧ ∀ v, K v = (v 0, ψ s * v 2, (1 - ψ s) * v 2, v 1) := by
    refine ⟨_, (hp 0).prodMk ((hψ'.hasFDerivAt.mul (hp 2)).prodMk
      (((hψ'.hasFDerivAt.const_sub 1).mul (hp 2)).prodMk (hp 1))), fun v => ?_⟩
    simp
  have hΨd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) I Ψ (κ !₂[s, 0, 0]) := by
    rw [hκ0]
    exact hΨ.mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)) (I'' := I)
    (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) (g := Ψ) (f := κ) hΨd
    hκ.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, hκ.fderiv, hκ0] at hcomp
  change (mfderiv (𝓡 3) I (Ψ ∘ κ) !₂[s, 0, 0] v : E) = _
  rw [hcomp, ← hK v]
  rfl

variable [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- **Mixtures of positive pushes are positive.**  A push which does not take part in the mixture at
the parameter `s` need not be positive there. -/
theorem isPositiveAt_mixPush (h₀ : IsPush I D₀) (h₁ : IsPush I D₁) (hψ : ContDiff ℝ ∞ ψ)
    {a : ℝ × ℝ → W} {s : ℝ} (ha : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a (s, 0))
    (hs : ψ s ∈ Icc (0 : ℝ) 1) (hp₀ : ψ s ≠ 1 → IsPositiveAt o D₀ a s)
    (hp₁ : ψ s ≠ 0 → IsPositiveAt o D₁ a s) : IsPositiveAt o (mixPush ψ D₀ D₁) a s := by
  obtain ⟨L, hL⟩ := exists_mfderiv_thicken_mixPush h₀ h₁ ha
  have hval : ∀ {D : ℝ × ℝ × W → W}, IsPush I D → thicken D a !₂[s, 0, 0] = a (s, 0) := fun hD => by
    simp [thicken, hD.zero]
  have hm := h₀.mixPush h₁ hψ
  have hL₀ := hL (fun _ => 0) contDiff_const
  have hL₁ := hL (fun _ => 1) contDiff_const
  rw [mixPush_zero h₁] at hL₀
  rw [mixPush_one h₀] at hL₁
  by_cases e0 : ψ s = 0
  · refine preservesAt_of_mfderiv_eq (hp₀ (by rw [e0]; norm_num)) ((hval h₀).trans (hval hm).symm)
      fun v => (hL₀ v).trans ((hL ψ hψ v).trans ?_).symm
    rw [e0]
  by_cases e1 : ψ s = 1
  · refine preservesAt_of_mfderiv_eq (hp₁ e0) ((hval h₁).trans (hval hm).symm)
      fun v => (hL₁ v).trans ((hL ψ hψ v).trans ?_).symm
    rw [e1]
  have hP₀ := hp₀ e1
  obtain ⟨C, hC, hdet⟩ := hP₀.exists_linearEquiv_det_pos (hp₁ e0) ((hval h₀).trans (hval h₁).symm)
  have hinj : ∀ v v' : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) I (thicken D₀ a) !₂[s, 0, 0] v : E) =
        mfderiv (𝓡 3) I (thicken D₀ a) !₂[s, 0, 0] v' → v = v' := by
    obtain ⟨B, hB, -⟩ := hP₀
    exact fun v v' h => B.injective ((hB v).trans (h.trans (hB v').symm))
  -- the two differentials agree on the plane of the rectangle
  have hL' : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 →
      L (v 0, 1 * v 2, (1 - 1) * v 2, v 1) = L (v 0, 0 * v 2, (1 - 0) * v 2, v 1) := fun v hv => by
    simp [hv]
  have hfix : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → C v = v := fun v hv =>
    hinj _ _ ((hC v).trans ((hL₁ v).trans ((hL' v hv).trans (hL₀ v).symm)))
  let Q : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearMap.toContinuousLinearMap ((1 - ψ s) • LinearMap.id +
      ψ s • (C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)))
  have hQ : ∀ v, Q v = (1 - ψ s) • v + ψ s • C v := fun v => rfl
  have h20 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
  have h21 : (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) 2 = 0 := by simp
  have hQfix : ∀ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 → Q v = v := fun v hv => by
    rw [hQ, hfix v hv, ← add_smul, sub_add_cancel, one_smul]
  have hQdet : 0 < Q.det := by
    have h1 := RelTwist.det_eq_apply_two_of_fix (C := (Q : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3))) (hQfix _ h20) (hQfix _ h21)
    have h2 := RelTwist.det_eq_apply_two_of_fix (C := (C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3))) (hfix _ h20) (hfix _ h21)
    have h3 : (Q (EuclideanSpace.single 2 1)) 2 = (1 - ψ s) +
        ψ s * LinearMap.det (C : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rw [h2, hQ]
      simp
    have h4 : Q.det = (Q (EuclideanSpace.single 2 1)) 2 := h1
    rw [h4, h3]
    have h5 : 0 < ψ s := lt_of_le_of_ne hs.1 (Ne.symm e0)
    have h6 := mul_pos h5 hdet
    linarith [hs.2]
  let μ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[s, 0, 0] + Q (q - !₂[s, 0, 0])
  have hμ0 : μ !₂[s, 0, 0] = !₂[s, 0, 0] := by simp [μ]
  have hμ : HasFDerivAt μ Q !₂[s, 0, 0] :=
    (Q.hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const _)).const_add _
  have hd₀ : MDifferentiableAt (𝓡 3) I (thicken D₀ a) (μ !₂[s, 0, 0]) := by
    rw [hμ0]
    exact (contMDiffAt_thicken h₀ ha).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (I := 𝓡 3) (I' := 𝓡 3) (I'' := I)
    (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) (g := thicken D₀ a) (f := μ) hd₀
    hμ.differentiableAt.mdifferentiableAt
  have hP : (Manifold.Orientation.euclidean 3).PreservesAt o (thicken D₀ a ∘ μ) !₂[s, 0, 0] := by
    refine Manifold.Orientation.PreservesAt.comp (o' := Manifold.Orientation.euclidean 3) ?_
      (Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 (by rwa [hμ.fderiv])) hd₀
      hμ.differentiableAt.mdifferentiableAt
    rw [hμ0]
    exact hP₀
  refine preservesAt_of_mfderiv_eq hP ?_ fun v => ?_
  · rw [Function.comp_apply, hμ0, hval h₀, hval hm]
  · rw [hcomp, mfderiv_eq_fderiv, hμ.fderiv, hμ0]
    change (mfderiv (𝓡 3) I (thicken D₀ a) !₂[s, 0, 0] (Q v) : E) = _
    have e : ((v 0, ψ s * v 2, (1 - ψ s) * v 2, v 1) : ℝ × ℝ × ℝ × ℝ) =
        (1 - ψ s) • ((v 0, 0 * v 2, (1 - 0) * v 2, v 1) : ℝ × ℝ × ℝ × ℝ) +
          ψ s • ((v 0, 1 * v 2, (1 - 1) * v 2, v 1) : ℝ × ℝ × ℝ × ℝ) := by
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.mk.injEq]
      exact ⟨by ring, by ring, by ring, by ring⟩
    refine Eq.trans ?_ (hL ψ hψ v).symm
    rw [e, map_add, map_smul, map_smul, hQ]
    exact (map_add _ _ _).trans (congrArg₂ (fun x y : E => x + y)
      ((map_smul _ _ _).trans (congrArg (fun x : E => (1 - ψ s) • x) (hL₀ v)))
      ((map_smul _ _ _).trans (congrArg (fun x : E => ψ s • x) ((hC v).trans (hL₁ v)))))

/-- **Changes of parameters.**  If a thickened rectangle is another one after a change of the
parameters which preserves orientation at a point of the centre line, then the one push is positive
where the other one is. -/
theorem IsPositiveAt.of_comp (hD : IsPush I D) {a a' : ℝ × ℝ → W} {D' : ℝ × ℝ × W → W}
    {ρ μ ν : ℝ → ℝ} {ρ' s : ℝ} (ha : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ a (ρ s, 0))
    (h : IsPositiveAt o D a (ρ s)) (hρ : HasDerivAt ρ ρ' s) (hμ : DifferentiableAt ℝ μ s)
    (hν : DifferentiableAt ℝ ν s) (hpos : 0 < ρ' * μ s * ν s)
    (heq : ∀ᶠ q in 𝓝 (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)),
      thicken D' a' q = thicken D a !₂[ρ (q 0), μ (q 0) * q 1, ν (q 0) * q 2]) :
    IsPositiveAt o D' a' s := by
  let κ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
    !₂[ρ (q 0), μ (q 0) * q 1, ν (q 0) * q 2]
  have hκ0 : κ !₂[s, 0, 0] = !₂[ρ s, 0, 0] := by simp [κ]
  have hp : ∀ j : Fin 3, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) !₂[s, 0, 0] := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hcomp : ∀ {f : ℝ → ℝ}, DifferentiableAt ℝ f s →
      DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => f (q 0)) !₂[s, 0, 0] := fun {f} hf =>
    DifferentiableAt.comp (g := f) _ hf (hp 0).differentiableAt
  obtain ⟨K, hK, hKv⟩ : ∃ K : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasFDerivAt κ K !₂[s, 0, 0] ∧ ∀ v, K v = !₂[ρ' * v 0, μ s * v 1, ν s * v 2] := by
    have h0 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => ρ (q 0))
        (ρ' • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) !₂[s, 0, 0] :=
      HasDerivAt.comp_hasFDerivAt _ (by simpa using hρ) (hp 0)
    refine ⟨(EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi ![ρ' • EuclideanSpace.proj 0, μ s • EuclideanSpace.proj 1,
        ν s • EuclideanSpace.proj 2]), ?_, fun v => ?_⟩
    · rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
      intro j
      rw [hasFDerivWithinAt_univ]
      fin_cases j
      · exact h0
      · exact ((hcomp hμ).hasFDerivAt.mul (hp 1)).congr_fderiv (by ext v; simp)
      · exact ((hcomp hν).hasFDerivAt.mul (hp 2)).congr_fderiv (by ext v; simp)
    · ext j
      fin_cases j <;> rfl
  have hdet : 0 < K.det := by
    have h1 : K.det = ρ' * μ s * ν s := by
      change LinearMap.det (K : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = _
      rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
        Matrix.det_fin_three]
      simp [LinearMap.toMatrix_apply, hKv]
    rwa [h1]
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (f := thicken D a ∘ κ) ?_
    (heq.mono fun q hq => hq.symm)
  refine Manifold.Orientation.PreservesAt.comp (o' := Manifold.Orientation.euclidean 3) ?_
    (Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos.2 (by rwa [hK.fderiv])) ?_
    hK.differentiableAt.mdifferentiableAt
  · rw [hκ0]
    exact h
  · rw [hκ0]
    exact (contMDiffAt_thicken hD ha).mdifferentiableAt (by simp)

/-- **Positive pushes in a family.**  A push which moves the rectangle `a u₀` of a smooth family to
its positive side along a compact part of the centre line does so for the nearby rectangles. -/
theorem IsPush.eventually_isPositiveAt (hD : IsPush I D) {a : ℝ → ℝ × ℝ → W}
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ => a q.1 q.2)
      (univ ×ˢ (Icc 0 1 ×ˢ Icc (-1) 1))) {u₀ η : ℝ} (hη : 0 < η)
    (h : ∀ s ∈ Icc η (1 - η), IsPositiveAt o D (a u₀) s) :
    ∀ᶠ u in 𝓝 u₀, ∀ s ∈ Icc η (1 - η), IsPositiveAt o D (a u) s := by
  have key : ∀ s₀ ∈ Icc η (1 - η), ∀ᶠ q : ℝ × ℝ in 𝓝 (u₀, s₀), IsPositiveAt o D (a q.1) q.2 := by
    intro s₀ hs₀
    let f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) → W := fun v q => thicken D (a v.1) (q + !₂[v.2, 0, 0])
    have hq : ∀ j : Fin 3, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => p.2 j := fun j =>
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff.comp
        contMDiff_snd
    have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
        fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => p.2 0 + p.1.2 :=
      (hq 0).add (contDiff_snd.contMDiff.comp contMDiff_fst)
    have hn : (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈ 𝓝 ((u₀, s₀, 0) : ℝ × ℝ × ℝ) :=
      prod_mem_nhds Filter.univ_mem (prod_mem_nhds
        (Icc_mem_nhds (by linarith [hs₀.1]) (by linarith [hs₀.2]))
        (Icc_mem_nhds (by norm_num) (by norm_num)))
    have hf : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) I ∞ (Function.uncurry f) ((u₀, s₀), 0) := by
      have h1 : ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) I ∞
          (fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => a p.1.1 (p.2 0 + p.1.2, p.2 1))
          ((u₀, s₀), 0) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (g := fun q : ℝ × ℝ × ℝ => a q.1 q.2)
          (f := fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) =>
            ((p.1.1, p.2 0 + p.1.2, p.2 1) : ℝ × ℝ × ℝ)) _
          (by simpa using ha.contMDiffAt hn)
          ((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk_space
            (hs.prodMk_space (hq 1))).contMDiffAt
      refine (hD.contMDiff.contMDiffAt.comp _ (hs.contMDiffAt.prodMk ((hq 2).contMDiffAt.prodMk
        h1))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun p => ?_)
      simp [f, thicken, Function.uncurry]
    have hshift : ∀ v : ℝ × ℝ, v ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 →
        ((Manifold.Orientation.euclidean 3).PreservesAt o (f v) 0 ↔
          IsPositiveAt o D (a v.1) v.2) := by
      intro v hv
      have hn : (univ : Set ℝ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) ∈
          𝓝 ((v.1, v.2, 0) : ℝ × ℝ × ℝ) :=
        prod_mem_nhds Filter.univ_mem (prod_mem_nhds (Icc_mem_nhds hv.2.1 hv.2.2)
          (Icc_mem_nhds (by norm_num) (by norm_num)))
      have hav : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (a v.1) (v.2, 0) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (g := fun q : ℝ × ℝ × ℝ => a q.1 q.2)
          (f := fun p : ℝ × ℝ => ((v.1, p) : ℝ × ℝ × ℝ)) _ (ha.contMDiffAt hn)
          (ContDiff.contMDiff (by fun_prop)).contMDiffAt
      have hd : MDifferentiableAt (𝓡 3) I (thicken D (a v.1)) (0 + !₂[v.2, 0, 0]) := by
        rw [zero_add]
        exact (contMDiffAt_thicken hD hav).mdifferentiableAt (by simp)
      have hc : MDifferentiableAt (𝓡 3) (𝓡 3)
          (fun q : EuclideanSpace ℝ (Fin 3) => q + !₂[v.2, 0, 0]) 0 :=
        (differentiableAt_id.add_const _).mdifferentiableAt
      have ht := CoreTube.preservesAt_add_const !₂[v.2, 0, 0] 0
      constructor
      · intro h
        have h' := Manifold.Orientation.PreservesAt.of_comp_right ht h hd hc
        rwa [zero_add] at h'
      · intro h
        refine Manifold.Orientation.PreservesAt.comp (g := thicken D (a v.1)) ?_ ht hd hc
        rw [zero_add]
        exact h
    have hv₀ : ((u₀, s₀) : ℝ × ℝ) ∈ (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 :=
      ⟨mem_univ _, by linarith [hs₀.1], by linarith [hs₀.2]⟩
    filter_upwards [eventually_preservesAt (hf.of_le (by simp))
      ((hshift _ hv₀).2 (h s₀ hs₀)), (isOpen_univ.prod isOpen_Ioo).mem_nhds hv₀] with v hv hv'
    exact (hshift v hv').1 hv
  exact (isCompact_Icc (a := η) (b := 1 - η)).eventually_forall_of_forall_eventually key

end Supplements.TurnedArcs

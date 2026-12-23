/-
Metrics of cone angle π carried to a larger manifold.
-/
import Canon.Manifold.ConeAnglePiMetric
import Canon.Lemmas.Manifold.PullbackBilinearSection

/-!
# Carrying a metric of cone angle `π` along an open embedding

A metric of cone angle `π` of a manifold `N` gives one of a manifold `M` that contains `N` as an
open set: any field of forms on `M` that is a metric off the singular set and is the given one
near it.  Such fields are made by blending the given metric with one of an ambient space of `M`.

## Main definitions and results

* `Manifold.inducedForm`: the forms that a field of forms on a normed space induces on `M`.
* `Manifold.blendForm`: the convex combination of a pulled-back field and a constant form.
* `Manifold.IsConeAnglePiMetric.of_isOpenEmbedding`: the transported metric.
-/

open Set Filter Bundle Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (I) in
/-- The form that the field `β` on `F` induces on `M` under `f : M → F`. -/
def inducedForm (f : M → F) (β : F → F →L[ℝ] F →L[ℝ] ℝ) (z : M) :
    TangentSpace I z →L[ℝ] TangentSpace I z →L[ℝ] ℝ :=
  show E →L[ℝ] E →L[ℝ] ℝ from (β (f z)).bilinearComp (mfderiv I 𝓘(ℝ, F) f z : E →L[ℝ] F)
    (mfderiv I 𝓘(ℝ, F) f z : E →L[ℝ] F)

/-- An induced form on two vectors. -/
theorem inducedForm_apply (f : M → F) (β : F → F →L[ℝ] F →L[ℝ] ℝ) (z : M)
    (v w : TangentSpace I z) :
    inducedForm I f β z v w =
      β (f z) (mfderiv I 𝓘(ℝ, F) f z v : F) (mfderiv I 𝓘(ℝ, F) f z w : F) := rfl

/-- An induced form is smooth where the field is. -/
theorem contMDiffAt_inducedForm [IsManifold I ∞ M] {f : M → F}
    {β : F → F →L[ℝ] F →L[ℝ] ℝ} {z : M} (hf : ContMDiffAt I 𝓘(ℝ, F) ∞ f z)
    (hβ : ContDiffAt ℝ ∞ β (f z)) :
    ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞ (fun x : M =>
      TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x
        (inducedForm I f β x)) z :=
  contMDiffAt_bilinearComp_mfderiv (β := fun x => β (f x)) (hβ.contMDiffAt.comp z hf) hf

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The blend of the field `g`, pulled to `F` by `P` and `D`, with the form `h`, by the weight
`χ`. -/
def blendForm (χ : F → ℝ) (P : F → W) (D : F → F →L[ℝ] W) (g : W → W →L[ℝ] W →L[ℝ] ℝ)
    (h : F →L[ℝ] F →L[ℝ] ℝ) (y : F) : F →L[ℝ] F →L[ℝ] ℝ :=
  χ y • (g (P y)).bilinearComp (D y) (D y) + (1 - χ y) • h

variable {χ : F → ℝ} {P : F → W} {D : F → F →L[ℝ] W} {g : W → W →L[ℝ] W →L[ℝ] ℝ}
  {h : F →L[ℝ] F →L[ℝ] ℝ} {y : F}

/-- A blend on two vectors. -/
theorem blendForm_apply (v w : F) :
    blendForm χ P D g h y v w = χ y * g (P y) (D y v) (D y w) + (1 - χ y) * h v w := rfl

/-- A blend is symmetric where the given forms are. -/
theorem blendForm_symm {v w : F} (hg : χ y ≠ 0 → g (P y) (D y v) (D y w) = g (P y) (D y w) (D y v))
    (hh : h v w = h w v) : blendForm χ P D g h y v w = blendForm χ P D g h y w v := by
  rw [blendForm_apply, blendForm_apply, hh]
  rcases eq_or_ne (χ y) 0 with h0 | h0
  · rw [h0, zero_mul, zero_mul]
  · rw [hg h0]

/-- A blend with a weight in `[0, 1]` is positive where the given forms are. -/
theorem blendForm_pos {v : F} (h0 : 0 ≤ χ y) (h1 : χ y ≤ 1)
    (hg : χ y ≠ 0 → 0 < g (P y) (D y v) (D y v)) (hh : 0 < h v v) :
    0 < blendForm χ P D g h y v v := by
  rw [blendForm_apply]
  rcases h0.eq_or_lt with hc | hc
  · rw [← hc, zero_mul, zero_add, sub_zero, one_mul]
    exact hh
  · exact add_pos_of_pos_of_nonneg (mul_pos hc (hg hc.ne')) (mul_nonneg (sub_nonneg.2 h1) hh.le)

/-- A blend is smooth where the weight vanishes. -/
theorem contDiffAt_blendForm_of_eventually_eq_zero (hχ : ∀ᶠ z in 𝓝 y, χ z = 0) :
    ContDiffAt ℝ ∞ (blendForm χ P D g h) y :=
  (contDiffAt_const (c := h)).congr_of_eventuallyEq <| hχ.mono fun z hz =>
    ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by
      simp [blendForm_apply, hz]

/-- A blend is smooth where its ingredients are. -/
theorem contDiffAt_blendForm (hχ : ContDiffAt ℝ ∞ χ y) (hP : ContDiffAt ℝ ∞ P y)
    (hD : ContDiffAt ℝ ∞ D y) (hg : ContDiffAt ℝ ∞ g (P y)) :
    ContDiffAt ℝ ∞ (blendForm χ P D g h) y :=
  haveI : IsBoundedSMul ℝ (F →L[ℝ] F →L[ℝ] ℝ) :=
    @NormedSpace.toIsBoundedSMul ℝ _ _ ContinuousLinearMap.toSeminormedAddCommGroup
      ContinuousLinearMap.toNormedSpace
  (hχ.smul ((contDiff_bilinearComp_self (E := F) (F := W)).contDiffAt.comp y
    ((hg.comp y hP).prodMk hD))).add ((contDiffAt_const.sub hχ).smul contDiffAt_const)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- **Transport of a metric of cone angle `π`.**  Let `Φ : N → M` be an open smooth embedding with
bijective differentials and `g` a metric of cone angle `π` along `S`.  A field of forms on `M`
that is a metric off `Φ '' S` and pulls back to `g` on an open set around `S` has cone angle `π`
along `Φ '' S`. -/
theorem IsConeAnglePiMetric.of_isOpenEmbedding [IsManifold I ∞ M] [IsManifold J ∞ N]
    [BoundarylessManifold I M] [BoundarylessManifold J N] {k : ℕ} {S : Set N}
    {g : ∀ x : N, TangentSpace J x →L[ℝ] TangentSpace J x →L[ℝ] ℝ}
    (hg : IsConeAnglePiMetric k J S g) {Φ : N → M} (hΦ : ContMDiff J I ∞ Φ)
    (hemb : Topology.IsOpenEmbedding Φ) (hbij : ∀ x, Function.Bijective (mfderiv J I Φ x))
    {G : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ}
    (hsmooth : ∀ z ∉ Φ '' S, ContMDiffAt I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) x (G x)) z)
    (hsymm : ∀ z ∉ Φ '' S, ∀ v w : TangentSpace I z, G z v w = G z w v)
    (hpos : ∀ z ∉ Φ '' S, ∀ v : TangentSpace I z, v ≠ 0 → 0 < G z v v)
    {O : Set N} (hO : IsOpen O) (hSO : S ⊆ O)
    (hpull : ∀ x ∈ O, ∀ a b : TangentSpace J x,
      G (Φ x) (mfderiv J I Φ x a) (mfderiv J I Φ x b) = g x a b) :
    IsConeAnglePiMetric k I (Φ '' S) G := by
  refine ⟨fun z hz => (hsmooth z hz.2).contMDiffWithinAt, fun z hz => hsymm z hz.2,
    fun z hz => hpos z hz.2, ?_⟩
  rintro _ ⟨-, x, hx, rfl⟩
  obtain ⟨V, ψ, Q, hV, h0, hψ0, -, hop, hinj, hsm, hbijψ, hmem, hQ, hQp, hpl⟩ :=
    hg.exists_chart x ⟨by rw [J.interior_eq_univ]; trivial, hx⟩
  have hd : ∀ q ∈ V, MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) J ψ q := fun q hq =>
    (hsm.contMDiffAt (hV.mem_nhds hq)).mdifferentiableAt (by simp)
  have hdΦ : ∀ y, MDifferentiableAt J I Φ y := fun y => (hΦ y).mdifferentiableAt (by simp)
  refine ⟨V ∩ ψ ⁻¹' O, Φ ∘ ψ, Q, hsm.continuousOn.isOpen_inter_preimage hV hO,
    ⟨h0, show ψ 0 ∈ O from hψ0.symm ▸ hSO hx⟩, congrArg Φ hψ0,
    by rw [I.interior_eq_univ]; exact mapsTo_univ _ _, ?_,
    fun a ha b hb e => hinj ha.1 hb.1 (hemb.injective e),
    hΦ.comp_contMDiffOn (hsm.mono inter_subset_left), fun q hq => ?_, fun q hq => ?_,
    hQ.mono (preimage_mono inter_subset_left), fun q hq => hQp q hq.1, fun q hq hq0 v w => ?_⟩
  · rw [image_comp, image_inter_preimage]
    exact hemb.isOpenMap _ (hop.inter hO)
  · have e : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) I (Φ ∘ ψ) q) =
        mfderiv J I Φ (ψ q) ∘ mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) J ψ q :=
      funext fun v => mfderiv_comp_apply q (hdΦ _) (hd q hq.1) v
    rw [e]
    exact (hbij _).comp (hbijψ q hq.1)
  · exact hemb.injective.mem_set_image.trans (hmem q hq.1)
  · have hb : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × ℂ) J
        (fun y => ψ (branchedSquare k y)) q :=
      (hd _ hq.1).comp q ((contDiff_fst.prodMk (contDiff_snd.pow 2) :
        ContDiff ℝ ∞ (branchedSquare k)).differentiable (by simp) q).mdifferentiableAt
    have e := fun u => mfderiv_comp_apply q (hdΦ (ψ (branchedSquare k q))) hb u
    refine (hpl q hq.1 hq0 v w).trans ?_
    refine (hpull _ hq.2 _ _).symm.trans ?_
    rw [← e v, ← e w]
    rfl

end Manifold

import Canon.Lemmas.Manifold.LocalDiffeomorphFibres
import Canon.Lemmas.Manifold.LocalFramePull
import Canon.Lemmas.Manifold.VectorBundle.SmoothExtension
import Canon.QuantumRep.SUn.Prequantum.LineBundle

/-!
# One-forms along surjective local diffeomorphisms

A one-form descends along a surjective local diffeomorphism when it takes the same value at vectors
with the same image.  The descended form is smooth, and its curvature form is the descended one.

## Main results

* `Supplements.exists_descended`, `Supplements.contMDiff_descended`: the descended one-form.
* `Supplements.isHorizontalAt_descended`: its horizontal curves.
* `Supplements.hasCurvatureForm_descended_iff`: its curvature form.
-/

open QuantumRep.SUn Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Supplements

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P] {P' : Type*}
  [TopologicalSpace P'] [ChartedSpace H P'] {f : P → P'} {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ}
  {θ' : Π p : P', TangentSpace I p →L[ℝ] ℝ} {c : ℝ}

/-- A one-form descends along a surjective local diffeomorphism if it has the same values at
vectors with the same image. -/
theorem exists_descended (hf : IsLocalDiffeomorph I I ∞ f) (hs : Surjective f)
    (h : ∀ p p', f p = f p' → ∀ (v : TangentSpace I p) (v' : TangentSpace I p'),
      (mfderiv I I f p v : E) = mfderiv I I f p' v' → θ p v = θ p' v') (c : ℝ) :
    ∃ θ' : Π q : P', TangentSpace I q →L[ℝ] ℝ, ∀ p v, θ' (f p) (mfderiv I I f p v) = c * θ p v := by
  have key (q : P') : ∃ l : TangentSpace I q →L[ℝ] ℝ, ∀ p (hp : f p = q) (v : TangentSpace I p),
      l (show E from mfderiv I I f p v) = c * θ p v := by
    obtain ⟨p, rfl⟩ := hs q
    let L := (hf p).mfderivToContinuousLinearEquiv (by simp)
    refine ⟨c • (θ p).comp (L.symm : TangentSpace I (f p) →L[ℝ] TangentSpace I p),
      fun p' hp' v => congrArg (c * ·) (h p p' hp'.symm _ _ ?_)⟩
    exact L.apply_symm_apply _
  choose θ' hθ' using key
  exact ⟨θ', fun p v => hθ' (f p) p rfl v⟩

/-- Whether a curve is horizontal at a time depends on the curve near this time. -/
theorem isHorizontalAt_congr {q q' : ℝ → P} {t : ℝ} (h : IsHorizontalAt I θ q t)
    (hq : q' =ᶠ[𝓝 t] q) : IsHorizontalAt I θ q' t := by
  refine ⟨h.1.congr_of_eventuallyEq hq, ?_⟩
  have h1 : ∀ (p : P) (v : E), p = q t → v = mfderiv 𝓘(ℝ) I q t (1 : ℝ) → θ p v = 0 := by
    rintro _ _ rfl rfl
    exact h.2
  exact h1 _ _ hq.self_of_nhds (congrArg (fun l : ℝ →L[ℝ] E => l 1) hq.mfderiv_eq)

/-- The image of a horizontal curve is horizontal for the descended form. -/
theorem isHorizontalAt_descended (hf : IsLocalDiffeomorph I I ∞ f)
    (h : ∀ p v, θ' (f p) (mfderiv I I f p v) = c * θ p v) {q : ℝ → P} {t : ℝ}
    (hq : IsHorizontalAt I θ q t) : IsHorizontalAt I θ' (f ∘ q) t := by
  have hf := (hf (q t)).mdifferentiableAt (by simp)
  refine ⟨hf.comp t hq.1, ?_⟩
  refine (congrArg (θ' _) (mfderiv_comp_apply t hf hq.1 (1 : ℝ))).trans ?_
  exact (h _ _).trans ((congrArg _ hq.2).trans (mul_zero _))

/-- The value of the descended form at the velocity of the image of a slower curve. -/
theorem descended_velocity (hf : IsLocalDiffeomorph I I ∞ f)
    (h : ∀ p v, θ' (f p) (mfderiv I I f p v) = c * θ p v) (hc : c ≠ 0) {γ : ℝ → P}
    (hγ : MDifferentiableAt 𝓘(ℝ) I γ 0) {γ' : ℝ → P'} (hγ' : ∀ t, γ' t = f (γ (t / c))) {p : P}
    (hp : γ 0 = p) :
    θ' (f p) (mfderiv 𝓘(ℝ) I γ' 0 (1 : ℝ) : E) = θ p (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ) : E) := by
  subst hp
  obtain rfl := funext hγ'
  have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => t / c) 0 (c⁻¹ • .id ℝ ℝ) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).const_smul c⁻¹).hasMFDerivAt.congr_of_eventuallyEq
      (.of_forall fun t => div_eq_inv_mul t c)
  have h2 : ∀ s : ℝ, s = 0 → HasMFDerivAt 𝓘(ℝ) I (f ∘ γ) s
      (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ) I (f ∘ γ) 0) := by
    rintro _ rfl
    exact (((hf _).mdifferentiableAt (by simp)).comp 0 hγ).hasMFDerivAt
  have h3 := (HasMFDerivAt.comp (f := fun t : ℝ => t / c) 0 (h2 _ (zero_div _)) h1).mfderiv
  have h4 : (mfderiv 𝓘(ℝ) I (fun t => f (γ (t / c))) 0 (1 : ℝ) : E) =
      c⁻¹ • (mfderiv I I f (γ 0) (mfderiv 𝓘(ℝ) I γ 0 (1 : ℝ)) : E) :=
    (congrArg (fun l : ℝ →L[ℝ] E => l 1) h3).trans <|
      (map_smul (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ) I (f ∘ γ) 0) c⁻¹ 1).trans <|
        congrArg (c⁻¹ • ·) (mfderiv_comp_apply 0 ((hf _).mdifferentiableAt (by simp)) hγ (1 : ℝ))
  rw [h4]
  refine ((θ' (f (γ 0))).map_smul c⁻¹ _).trans ?_
  exact (congrArg (c⁻¹ * ·) (h _ _)).trans (inv_mul_cancel_left₀ hc _)

/-- The value of `dθ` at two vector fields. -/
def exteriorValue (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (X Y : Π p : P, TangentSpace I p)
    (p : P) : ℝ :=
  (id (mfderiv I 𝓘(ℝ) (fun q => θ q (Y q)) p (X p)) : ℝ) -
    (id (mfderiv I 𝓘(ℝ) (fun q => θ q (X q)) p (Y p)) : ℝ) - θ p (VectorField.mlieBracket I X Y p)

theorem exteriorValue_congr {X Y X' Y' : Π p : P, TangentSpace I p} {p : P} (hX : X =ᶠ[𝓝 p] X')
    (hY : Y =ᶠ[𝓝 p] Y') : exteriorValue θ X Y p = exteriorValue θ X' Y' p := by
  have h1 {Z Z' : Π p : P, TangentSpace I p} (hZ : Z =ᶠ[𝓝 p] Z') :
      (fun q => θ q (Z q)) =ᶠ[𝓝 p] fun q => θ q (Z' q) :=
    hZ.mono fun q hq => congrArg (θ q) hq
  exact congrArg₂ (· - ·) (congrArg₂ (· - ·)
    (congrArg₂ (fun (l : E →L[ℝ] ℝ) v => l v) (h1 hY).mfderiv_eq hX.self_of_nhds)
    (congrArg₂ (fun (l : E →L[ℝ] ℝ) v => l v) (h1 hX).mfderiv_eq hY.self_of_nhds))
    (congrArg (θ p) (hX.mlieBracket_vectorField_eq hY))

theorem mpullback_of_eventuallyEq_id {F : P → P} {p : P} (h : F =ᶠ[𝓝 p] id)
    (X : Π p : P, TangentSpace I p) : VectorField.mpullback I I F X p = X p := by
  have h1 : ∀ (x : P) (l : E →L[ℝ] E), x = p → l = .id ℝ E → l.inverse (X x : E) = X p := by
    rintro _ _ rfl rfl
    exact congrArg (fun l : E →L[ℝ] E => l _) ContinuousLinearMap.inverse_id
  exact h1 _ _ h.self_of_nhds (h.mfderiv_eq.trans mfderiv_id)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ P] [IsManifold I ∞ P']

/-- The descended one-form is smooth. -/
theorem contMDiff_descended (hf : IsLocalDiffeomorph I I ∞ f) (hs : Surjective f)
    (h : ∀ p v, θ' (f p) (mfderiv I I f p v) = c * θ p v)
    (hθ : ∀ X : Π p : P, TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p)) {X : Π p : P', TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P'))) :
    ContMDiff I 𝓘(ℝ) ∞ fun p => θ' p (X p) := by
  refine hf.contMDiff_of_comp hs ?_
  have h1 := hX.mpullback_vectorField hf.contMDiff
    (fun x => ⟨(hf x).mfderivToContinuousLinearEquiv (by simp), rfl⟩) (by simp)
  refine ((contDiff_const (c := c).mul contDiff_id).contMDiff.comp (hθ _ h1)).congr fun p => ?_
  exact (congrArg (θ' (f p)) ((hf p).mfderiv_mpullback X)).symm.trans (h p _)

/-- The exterior derivative descends with the one-form. -/
theorem exteriorValue_descended (hf : IsLocalDiffeomorph I I ∞ f)
    (h : ∀ p v, θ' (f p) (mfderiv I I f p v) = c * θ p v)
    (hθ : ∀ X : Π p : P', TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P')) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ' p (X p))
    (hθ' : ∀ X : Π p : P, TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p)) {X Y : Π p : P', TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P')))
    (hY : ContMDiff I I.tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle I P'))) (p : P) :
    exteriorValue θ' X Y (f p) = c * exteriorValue θ (VectorField.mpullback I I f X)
      (VectorField.mpullback I I f Y) p := by
  have h2 : minSmoothness ℝ 2 ≤ ∞ := minSmoothness_of_isRCLikeNormedField.le.trans (by norm_cast)
  have : IsManifold I (minSmoothness ℝ 2) P := .of_le h2
  have : IsManifold I (minSmoothness ℝ 2) P' := .of_le h2
  have hi := fun x => (⟨(hf x).mfderivToContinuousLinearEquiv (by simp), rfl⟩ :
    (mfderiv I I f x).IsInvertible)
  have h1 (Z : Π p : P', TangentSpace I p) := (hf p).mfderiv_mpullback Z
  have h3 {Z : Π p : P', TangentSpace I p}
      (hZ : ContMDiff I I.tangent ∞ (fun p => (⟨p, Z p⟩ : TangentBundle I P')))
      (v : TangentSpace I p) : (id (mfderiv I 𝓘(ℝ) (fun q => θ' q (Z q)) (f p)
        (mfderiv I I f p v)) : ℝ) =
      c * (id (mfderiv I 𝓘(ℝ) (fun q => θ q (VectorField.mpullback I I f Z q)) p v) : ℝ) := by
    have h3 : (fun q => θ' q (Z q)) ∘ f = fun q => c * θ q (VectorField.mpullback I I f Z q) :=
      funext fun q => (congrArg (θ' (f q)) ((hf q).mfderiv_mpullback Z)).symm.trans (h q _)
    have h4 := mfderiv_comp_apply p ((hθ Z hZ).mdifferentiable (by simp) (f p))
      ((hf p).mdifferentiableAt (by simp)) v
    rw [h3] at h4
    exact h4.symm.trans (congrArg (fun l : TangentSpace I p →L[ℝ] ℝ => l v)
      (const_smul_mfderiv ((hθ' _ (hZ.mpullback_vectorField hf.contMDiff hi
        (by simp))).mdifferentiable (by simp) p) c))
  have h4 : θ' (f p) (VectorField.mlieBracket I X Y (f p)) = c * θ p (VectorField.mlieBracket I
      (VectorField.mpullback I I f X) (VectorField.mpullback I I f Y) p) := by
    rw [← VectorField.mpullback_mlieBracket (n := ∞) (hX.mdifferentiable (by simp) _)
      (hY.mdifferentiable (by simp) _) hf.contMDiff.contMDiffAt h2]
    exact (congrArg (θ' (f p)) (h1 _)).symm.trans (h p _)
  have h5 := h3 hY (VectorField.mpullback I I f X p)
  have h6 := h3 hX (VectorField.mpullback I I f Y p)
  rw [h1] at h5 h6
  rw [exteriorValue, h5, h6, h4, exteriorValue]
  ring

/-- A smooth vector field is near a point the pullback of a smooth vector field on the target of a
local diffeomorphism. -/
theorem exists_mpullback_eventuallyEq [T2Space P'] (hf : IsLocalDiffeomorph I I ∞ f) (p : P)
    {X : Π p : P, TangentSpace I p}
    (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P))) :
    ∃ X' : Π q : P', TangentSpace I q,
      ContMDiff I I.tangent ∞ (fun q => (⟨q, X' q⟩ : TangentBundle I P')) ∧
        VectorField.mpullback I I f X' =ᶠ[𝓝 p] X := by
  let g := (hf p).localInverse
  have hg (q : P') (hq : q ∈ g.source) : (mfderiv I I g q).IsInvertible :=
    ⟨(g.isLocalDiffeomorphAt _ _ _ hq).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  have h1 : ContMDiffOn I I.tangent ∞
      (fun q => (⟨q, VectorField.mpullback I I g X q⟩ : TangentBundle I P')) g.source :=
    fun q hq => (ContMDiffAt.mpullback_vectorField_preimage (hX _)
      (g.isLocalDiffeomorphAt _ _ _ hq).contMDiffAt (hg q hq) (by simp)).contMDiffWithinAt
  obtain ⟨X', hX', h2⟩ := FiberBundle.exists_contMDiff_section_eventuallyEq I E g.open_source h1
    (hf p).localInverse_mem_source
  refine ⟨X', hX', ?_⟩
  have h3 := (hf p).contMDiffAt.continuousAt.eventually
    (h2.and (g.open_source.mem_nhds (hf p).localInverse_mem_source))
  filter_upwards [h3, (hf p).localInverse_eventuallyEq_left.eventuallyEq_nhds] with u hu hu'
  rw [VectorField.mpullback_apply, hu.1, ← VectorField.mpullback_apply]
  refine Eq.trans ?_ (mpullback_of_eventuallyEq_id hu' X)
  simp_rw [← VectorField.mpullbackWithin_univ]
  refine (VectorField.mpullbackWithin_comp_of_left (t := .univ)
    ((hf u).mdifferentiableAt (by simp)).mdifferentiableWithinAt (Set.mapsTo_univ _ _)
    (uniqueMDiffWithinAt_univ I) ?_).symm
  rw [mfderivWithin_univ]
  exact hg _ hu.2

/-- The curvature form descends with the one-form. -/
theorem hasCurvatureForm_descended_iff [T2Space P'] (hf : IsLocalDiffeomorph I I ∞ f)
    (hs : Surjective f)
    (h : ∀ p v, θ' (f p) (mfderiv I I f p v) = c * θ p v) (hc : c ≠ 0)
    (hθ : ∀ X : Π p : P', TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P')) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ' p (X p))
    (hθ' : ∀ X : Π p : P, TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p))
    {F : Π p : P, TangentSpace I p → TangentSpace I p → ℝ}
    {F' : Π p : P', TangentSpace I p → TangentSpace I p → ℝ}
    (hF : ∀ p v w, F' (f p) (mfderiv I I f p v) (mfderiv I I f p w) = c * F p v w) :
    HasCurvatureForm I θ' F' ↔ HasCurvatureForm I θ F := by
  have h1 {X Y : Π p : P', TangentSpace I p}
      (hX : ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P')))
      (hY : ContMDiff I I.tangent ∞ (fun p => (⟨p, Y p⟩ : TangentBundle I P'))) (p : P) :
      exteriorValue θ' X Y (f p) = -(2 * π) * F' (f p) (X (f p)) (Y (f p)) ↔
        exteriorValue θ (VectorField.mpullback I I f X) (VectorField.mpullback I I f Y) p =
          -(2 * π) * F p (VectorField.mpullback I I f X p) (VectorField.mpullback I I f Y p) := by
    have h2 := hF p (VectorField.mpullback I I f X p) (VectorField.mpullback I I f Y p)
    rw [(hf p).mfderiv_mpullback, (hf p).mfderiv_mpullback] at h2
    rw [exteriorValue_descended hf h hθ hθ' hX hY, h2, mul_left_comm, mul_right_inj' hc]
  refine ⟨fun h2 X Y hX hY p => ?_, fun h2 X Y hX hY q => ?_⟩
  · obtain ⟨X', hX', h3⟩ := exists_mpullback_eventuallyEq hf p hX
    obtain ⟨Y', hY', h4⟩ := exists_mpullback_eventuallyEq hf p hY
    have h5 := (h1 hX' hY' p).1 (h2 X' Y' hX' hY' (f p))
    rw [exteriorValue_congr h3 h4, h3.self_of_nhds, h4.self_of_nhds] at h5
    exact h5
  · obtain ⟨p, rfl⟩ := hs q
    have hi := fun x => (⟨(hf x).mfderivToContinuousLinearEquiv (by simp), rfl⟩ :
      (mfderiv I I f x).IsInvertible)
    exact (h1 hX hY p).2 (h2 _ _ (hX.mpullback_vectorField hf.contMDiff hi (by simp))
      (hY.mpullback_vectorField hf.contMDiff hi (by simp)) p)

end Supplements

/-
Framings standard at infinity under orientation-preserving diffeomorphisms.
-/
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Manifold.Propagator
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framings standard at infinity under diffeomorphisms

An orientation-preserving diffeomorphism `Φ : M → N` of oriented three-manifolds carries a
parametrisation `e` of an end of `M` to the parametrisation `Φ ∘ e` and a framing `τ` of `M` to
the framing `dΦ ∘ τ ∘ Φ⁻¹` of `N`; if `τ` is standard at infinity, so is the image.

## Main results

* `Manifold.IsEndParametrisation.image`, `Manifold.IsStandardAtInfinity.image`.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The differential of the composite of a map with a diffeomorphism, with no hypothesis on the
map: both sides vanish where it is not differentiable. -/
theorem mfderiv_diffeomorph_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
    (Φ : X ≃ₘ^∞⟮I, I'⟯ Y) (f : P → X) (q : P) :
    mfderiv 𝓘(ℝ, P) I' (Φ ∘ f) q = (mfderiv I I' Φ (f q)).comp (mfderiv 𝓘(ℝ, P) I f q) := by
  by_cases hf : MDifferentiableAt 𝓘(ℝ, P) I f q
  · exact mfderiv_comp q (Φ.mdifferentiable (by simp) _) hf
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf, mfderiv_zero_of_not_mdifferentiableAt ?_,
      ContinuousLinearMap.comp_zero]
    intro h
    refine hf ?_
    have h2 := (Φ.symm.mdifferentiable (by simp) _).comp q h
    have e : (Φ.symm ∘ (Φ ∘ f) : P → X) = f := funext fun x => Φ.symm_apply_apply (f x)
    rwa [e] at h2

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A carried framing at any point: the differential at the preimage after the framing there. -/
theorem mapFraming_eq_mfderiv (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (q : N) (v : E₃) :
    (mapFraming Φ (by simp) τ q v : E₃) =
      mfderiv (𝓡 3) (𝓡 3) Φ (Φ.symm q) (τ (Φ.symm q) v) := by
  obtain ⟨x, rfl⟩ : ∃ x, Φ x = q := ⟨Φ.symm q, Φ.apply_symm_apply q⟩
  exact (mapFraming_apply Φ _ τ x v).trans
    (congrArg (fun y : M => (mfderiv (𝓡 3) (𝓡 3) Φ y (τ y v) : E₃)) (Φ.symm_apply_apply x).symm)

/-- The image of an end parametrisation under an orientation-preserving diffeomorphism is an end
parametrisation. -/
theorem IsEndParametrisation.image {o : Orientation (𝓡 3) M} {o' : Orientation (𝓡 3) N}
    {e : E₃ → M} (h : IsEndParametrisation o e) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    (hΦ : o.Preserves o' Φ) : IsEndParametrisation o' (Φ ∘ e) := by
  refine ⟨fun x => Φ.isLocalDiffeomorphAt_diffeomorph_comp_iff.2 (h.1 x),
    fun a ha b hb hab => h.2.1 ha hb (Φ.injective hab), fun w hw => ?_⟩
  exact ((Orientation.preserves_neg_neg_iff.2 hΦ) (e w)).comp (h.2.2 w hw)
    (Φ.mdifferentiable (by simp) _)
    ((h.1 ⟨w, hw⟩).mdifferentiableAt (by simp))

/-- The image of a smooth frame on an open set is a smooth frame on its image. -/
theorem isLocalFrameOn_mapFraming_preimage (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N)
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {U : Set M}
    (h : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => τ p (EuclideanSpace.single i 1)) U) :
    IsLocalFrameOn (𝓡 3) E₃ ∞
      (fun i q => mapFraming Φ (by simp) τ q (EuclideanSpace.single i 1)) (Φ.symm ⁻¹' U) := by
  have hb : ∀ q, (fun i => mapFraming Φ (by simp) τ q (EuclideanSpace.single i 1)) =
      ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (mapFraming Φ (by simp) τ q)) := fun q => by
    funext i
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine ⟨fun {q} _ => ?_, fun {q} _ => ?_, fun i => ?_⟩
  · show LinearIndependent ℝ fun i => mapFraming Φ (by simp) τ q (EuclideanSpace.single i 1)
    rw [hb]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
      (mapFraming Φ (by simp) τ q)).linearIndependent
  · show ⊤ ≤ Submodule.span ℝ
      (Set.range fun i => mapFraming Φ (by simp) τ q (EuclideanSpace.single i 1))
    rw [hb]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (mapFraming Φ (by simp) τ q)).span_eq.ge
  · have ht : ContMDiff (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) Φ) :=
      Φ.contMDiff.contMDiff_tangentMap (by simp)
    have hs := ht.comp_contMDiffOn
      ((h.contMDiffOn i).comp Φ.symm.contMDiff.contMDiffOn fun q hq => hq)
    refine hs.congr fun q _ => ?_
    show (⟨q, mapFraming Φ (by simp) τ q (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) N) = _
    simp only [Function.comp_apply, tangentMap]
    exact Bundle.TotalSpace.ext (Φ.apply_symm_apply q).symm
      (heq_of_eq (mapFraming_eq_mfderiv Φ τ q _))

/-- The image of a positive frame under an orientation-preserving diffeomorphism is positive. -/
theorem orientation_map_mapFraming {o : Orientation (𝓡 3) M} {o' : Orientation (𝓡 3) N}
    (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ)
    {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p : M}
    (hp : _root_.Orientation.map (Fin (finrank ℝ E₃)) (τ p)
      ((Orientation.euclidean 3).toFun 0) = o.toFun p) :
    _root_.Orientation.map (Fin (finrank ℝ E₃)) (mapFraming Φ (by simp) τ (Φ p))
      ((Orientation.euclidean 3).toFun 0) = o'.toFun (Φ p) := by
  obtain ⟨A, hA, hAo⟩ := hΦ p
  have e : mapFraming Φ (by simp) τ (Φ p) = (τ p).trans A := LinearEquiv.ext fun v => by
    rw [mapFraming_apply, LinearEquiv.trans_apply, hA]
  rw [e]
  have hAo' : _root_.Orientation.map (Fin (finrank ℝ E₃)) A (o.toFun p) = o'.toFun (Φ p) :=
    (Orientation.reindex_finCongr_self _ _).symm.trans hAo
  rw [← hAo', ← hp]
  exact Orientation.map_trans_apply _ _ _

/-- The image of a framing standard at infinity is standard at infinity. -/
theorem IsStandardAtInfinity.image {o : Orientation (𝓡 3) M} {o' : Orientation (𝓡 3) N}
    {e : E₃ → M} {r : ℝ} {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (h : IsStandardAtInfinity o e r τ) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N) (hΦ : o.Preserves o' Φ) :
    IsStandardAtInfinity o' (Φ ∘ e) r (mapFraming Φ (by simp) τ) := by
  obtain ⟨he, hr, hr1, hfr, hpos, hstd⟩ := h
  have hU : Φ.symm ⁻¹' ({e 0}ᶜ : Set M) = {(Φ ∘ e) 0}ᶜ := by
    ext q
    simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, Function.comp_apply]
    constructor
    · rintro h rfl
      exact h (Φ.symm_apply_apply _)
    · intro h h'
      exact h (by rw [← h', Φ.apply_symm_apply])
  refine ⟨he.image Φ hΦ, hr, hr1, hU ▸ isLocalFrameOn_mapFraming_preimage Φ hfr, fun q hq => ?_,
    fun w hw hwr v => ?_⟩
  · obtain ⟨p, rfl⟩ := Φ.surjective q
    exact orientation_map_mapFraming Φ hΦ (hpos p fun h => hq (by rw [h]; rfl))
  · have hwb : w ∈ Metric.ball (0 : E₃) 1 := by
      simpa using hwr.trans_le hr1
    rw [Function.comp_apply, mapFraming_apply, hstd w hw hwr v,
      mfderiv_comp w (Φ.mdifferentiable (by simp) _)
        ((he.1 ⟨w, hwb⟩).mdifferentiableAt (by simp))]
    rfl

end Manifold

end

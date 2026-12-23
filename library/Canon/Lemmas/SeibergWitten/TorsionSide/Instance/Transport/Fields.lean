/-
Fields and monopoles of pieces with torus ends carried along diffeomorphisms.
-/
import Canon.Lemmas.SeibergWitten.Pullback.Configuration
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Datum

/-!
# Fields and monopoles along a diffeomorphism of pieces

A diffeomorphism `F : E → M` of pieces carries fields to fields.  If it carries the frame `e'` of
`E` to the frame `e` of `M`, composition with it carries the monopoles asymptotic to a reference
to such monopoles and conjugate pairs to conjugate pairs.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold.pushField`: the field carried by a diffeomorphism.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.isEndField_pushField_symm`,
  `isConjugate_pushField_symm`, `isEndMonopole_pushField_symm`: the three correspondences.
-/

open scoped Manifold ContDiff Quaternion
open Set Quaternion Manifold MeasureTheory

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {E M : TorusManifold} {F : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier}

/-- The field carried by a diffeomorphism. -/
def pushField (F : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (u : E.Field) : M.Field := fun y =>
  (mfderiv (𝓡 3) (𝓡 3) F (F.symm y) (u (F.symm y)) : EuclideanSpace ℝ (Fin 3))

theorem mfderiv_mfderiv_symm (F : E.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M.carrier) (x : E.carrier)
    (w : TangentSpace (𝓡 3) (F x)) :
    mfderiv (𝓡 3) (𝓡 3) F x (mfderiv (𝓡 3) (𝓡 3) F.symm (F x) w) = w := by
  have h : F ∘ F.symm = id := funext F.apply_symm_apply
  have h' := mfderiv_comp (I' := 𝓡 3) (F x) (F.contMDiff.mdifferentiableAt (by simp))
    (F.symm.contMDiff.mdifferentiableAt (by simp))
  rw [h, mfderiv_id, F.symm_apply_apply] at h'
  exact (congrArg (fun L : TangentSpace (𝓡 3) (F x) →L[ℝ] TangentSpace (𝓡 3) (F x) => L w) h').symm

/-- The differential carries the field pulled back to the field. -/
theorem mfderiv_pushField_symm (v : M.Field) (x : E.carrier) :
    mfderiv (𝓡 3) (𝓡 3) F x (pushField F.symm v x) = v (F x) :=
  mfderiv_mfderiv_symm F x _

/-- Pulling back and carrying forth gives the field. -/
@[simp]
theorem pushField_pushField_symm (v : M.Field) : pushField F (pushField F.symm v) = v :=
  funext fun y => by
    obtain ⟨x, rfl⟩ : ∃ x, F x = y := ⟨F.symm y, F.apply_symm_apply y⟩
    show (mfderiv (𝓡 3) (𝓡 3) F (F.symm (F x)) (pushField F.symm v (F.symm (F x))) :
      EuclideanSpace ℝ (Fin 3)) = v (F x)
    rw [F.symm_apply_apply]
    exact mfderiv_pushField_symm v x

/-- Carrying forth and pulling back gives the field. -/
@[simp]
theorem pushField_symm_pushField (u : E.Field) : pushField F.symm (pushField F u) = u :=
  pushField_pushField_symm (F := F.symm) u

variable {e : Fin 3 → M.Field} {e' : Fin 3 → E.Field}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  (hF : ∀ x i, mfderiv (𝓡 3) (𝓡 3) F x (e' i x) = e i (F x))
include hF

/-- The direction of the field pulled back is the direction. -/
theorem direction_pushField_symm (v : M.Field) (x : E.carrier) :
    direction he' (pushField F.symm v) x = direction he v (F x) :=
  direction_eq_of_diffeomorph hF (mfderiv_pushField_symm v) x

/-- Fields of structures are pulled back to fields of structures. -/
theorem isEndField_pushField_symm {v₀ v : M.Field} (h : IsEndField he v₀ v) :
    IsEndField he' (pushField F.symm v₀) (pushField F.symm v) := by
  obtain ⟨hs, h0⟩ := (contMDiff_ne_zero_iff_of_diffeomorph hF (mfderiv_pushField_symm v)).2
    ⟨h.contMDiff, h.ne_zero⟩
  obtain ⟨K, hK, hKd⟩ := h.exists_compact
  refine ⟨hs, h0, F ⁻¹' K, F.toHomeomorph.isCompact_preimage.2 hK, fun x hx => ?_⟩
  rw [direction_pushField_symm (he := he) hF, direction_pushField_symm (he := he) hF]
  exact hKd _ hx

/-- Derivatives along the frames correspond. -/
theorem frameDeriv_comp_diffeomorph {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M.carrier → V} {x : E.carrier} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (F x))
    (i : Fin 3) : frameDeriv e' i (f ∘ F) x = frameDeriv e i f (F x) :=
  (isFrameIdentification_of_diffeomorph hF).frameDeriv_comp (mem_univ x) i hf

/-- Conjugate pairs are pulled back to conjugate pairs. -/
theorem isConjugate_pushField_symm
    {p q : M.Field × (M.carrier → ℍ[ℝ] × (Fin 3 → ℝ))} (h : IsConjugate he p q) :
    IsConjugate he' (pushField F.symm p.1, p.2 ∘ F) (pushField F.symm q.1, q.2 ∘ F) := by
  obtain ⟨g, hg, hn, hq, hf⟩ := h
  refine ⟨g ∘ F, hg.comp F.contMDiff, fun x => hn _, fun x => ?_, fun x => ?_⟩
  · rw [direction_pushField_symm (he := he) hF, direction_pushField_symm (he := he) hF]
    exact hq _
  · have hθ : conjugationForm he' (pushField F.symm p.1) (g ∘ F) x =
        conjugationForm he p.1 g (F x) := funext fun i => by
      simp only [conjugationForm, mulFrameVec, Function.comp_apply,
        direction_pushField_symm (he := he) hF,
        frameDeriv_comp_diffeomorph hF (hg.mdifferentiableAt (by simp) (x := F x))]
    simp only [Function.comp_apply, hθ]
    exact hf _

/-- Monopoles asymptotic to a reference are pulled back to such monopoles. -/
theorem isEndMonopole_pushField_symm {u : M.Field} (hu : ∃ u₀, IsEndField he u₀ u)
    {η : M.TwoForm} {η' : E.TwoForm}
    (hη : ∀ x i j, η' x ![e' i x, e' j x] = η (F x) ![e i (F x), e j (F x)])
    {R f : M.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hR : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ R) (h : IsEndMonopole he u η R f) :
    IsEndMonopole he' (pushField F.symm u) η' (R ∘ F) (f ∘ F) := by
  obtain ⟨u₀, hu⟩ := hu
  have hd : ∀ {g : M.carrier → ℍ[ℝ] × (Fin 3 → ℝ)},
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ g → ∀ x i,
        frameDeriv e' i (g ∘ F) x = frameDeriv e i g (F x) := fun hg x i =>
    frameDeriv_comp_diffeomorph hF (hg.mdifferentiableAt (by simp)) i
  have hmp := measurePreserving_of_diffeomorph hF
  refine ⟨h.contMDiff.comp F.contMDiff, fun x => ?_,
    h.memLp_sub.comp_measurePreserving hmp, fun i => ?_⟩
  · rw [seibergWittenAt_of_diffeomorph (he := he) hF (mfderiv_pushField_symm u)
      ⟨hu.contMDiff, hu.ne_zero⟩ hη, show (fun i => frameDeriv e' i (f ∘ F) x) =
        fun i => frameDeriv e i f (F x) from funext (hd h.contMDiff x)]
    exact h.equation _
  · simp only [hd h.contMDiff, hd hR]
    exact (h.memLp_frameDeriv_sub i).comp_measurePreserving hmp

end SeibergWitten.TorsionSide.TorusManifold

end

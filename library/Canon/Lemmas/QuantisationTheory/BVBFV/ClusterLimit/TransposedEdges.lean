/-
The image edge with normal of either sign, and transposed, at a collapsed pair.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.PairSwap

/-!
# Image forms of either sign at a collapsed pair

With height and normal of the other sign the image forms have, at a collapsed pair, kernels in the
coordinates with the height multiplied by the sign.  Kernels composed with such a change of
coordinates stay odd and round, the round vector only changing its function of the heights.  So
image forms of either sign have flat parts in the data of the pair; read in the other order this
gives the transposed image forms, whose normal has the other sign.

## Main definitions

* `QuantisationTheory.BVBFV.ClusterLimit.heightScaling`, `scaledKernel`: the change of coordinates
  and the kernel in them.

## Main results

* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_signedImage`
* `QuantisationTheory.BVBFV.ClusterLimit.SeamCentring.hasFlatParts_image_transpose`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Matrix BVBFV
open scoped Manifold ContDiff Topology RealInnerProductSpace
open QuantisationTheory.BVBFV.SeamRegularisation

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.ClusterLimit

section Kernel

variable {n N : ℕ}

/-- The coordinates of a pair with the height multiplied by `κ`. -/
def heightScaling (n : ℕ) (κ : ℝ) : PairSpace n →L[ℝ] PairSpace n :=
  (ContinuousLinearMap.fst ℝ (Coord (n + 2)) ℝ).prod
    (κ • ContinuousLinearMap.snd ℝ (Coord (n + 2)) ℝ)

theorem heightScaling_apply (κ : ℝ) (p : PairSpace n) :
    heightScaling n κ p = (p.1, κ * p.2) :=
  rfl

/-- A kernel in the coordinates with the height multiplied by `κ`. -/
def scaledKernel (κ : ℝ) (F : PairKernel n N) : PairKernel n N := fun p =>
  (F (heightScaling n κ p)).compContinuousLinearMap
    ((ContinuousLinearMap.id ℝ (NormalMotions n N)).prodMap (heightScaling n κ))

variable {A : Coord (n + 2) →L[ℝ] Coord N} {l : Coord (n + 2) →L[ℝ] ℝ} {κ : ℝ}
  {F : PairKernel n N}

/-- With the height multiplied an odd kernel is odd. -/
theorem IsReflectionOdd.scaled (h : IsReflectionOdd A (κ • l) F) :
    IsReflectionOdd A l (scaledKernel κ F) := by
  intro a hla ha p
  refine ContinuousAlternatingMap.ext fun u => ?_
  have := DFunLike.congr_fun (h a (by simp [hla]) ha (heightScaling n κ p))
    fun i => ((u i).1, heightScaling n κ (u i).2)
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.neg_apply] at this
  simp only [scaledKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ContinuousAlternatingMap.neg_apply]
  exact this

/-- With the height multiplied a round kernel is round. -/
theorem IsRoundKernel.scaled (h : IsRoundKernel A (κ • l) F) :
    IsRoundKernel A l (scaledKernel κ F) := by
  intro hn a₀ a₁ h₀ h₁ g₀ g₁ g₂
  obtain ⟨c, τ, τ', hτ, hF⟩ := h hn a₀ a₁ (by simp [h₀]) (by simp [h₁]) g₀ g₁ g₂
  refine ⟨c, fun s => τ (κ * s.1, κ * s.2), fun s => (τ' (κ * s.1, κ * s.2)).comp
      (κ • ContinuousLinearMap.id ℝ (ℝ × ℝ)), hτ.comp (by fun_prop), fun p β i j hi hj => ?_⟩
  have hh : ∀ q : PairSpace n, ((κ • l) (heightScaling n κ q).1 + (heightScaling n κ q).2,
      (heightScaling n κ q).2) = (κ * (l q.1 + q.2), κ * q.2) := fun q => by
    simp [heightScaling_apply, mul_add]
  simp only [scaledKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply]
  refine (congrArg _ (funext fun k => by simp : (fun k => ((ContinuousLinearMap.id ℝ
    (NormalMotions n N)).prodMap (heightScaling n κ)) (0, β k)) =
      fun k => (0, heightScaling n κ (β k)))).trans
    ((hF (heightScaling n κ p) _ i j hi hj).trans ?_)
  simp only [roundVector, hh]
  rfl

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {q : ℕ} {R : Z →L[ℝ] Z} {x : Z}
  {p p' : Z →L[ℝ] PairSpace n} {M : Z →L[ℝ] NormalMotions n N}
  {S : Coord (n + 2) →L[ℝ] Z →L[ℝ] Coord (n + 2)} {f : Z → (Z × ℝ) [⋀^Fin q]→L[ℝ] ℝ}

/-- A pair part is one in the coordinates with the height multiplied. -/
theorem IsPairPart.scaled (h : IsPairPart R x p' M S F f)
    (hp : ∀ y, p' y = heightScaling n κ (p y)) :
    IsPairPart R x p M S (scaledKernel κ F) f := by
  obtain ⟨hk, hF⟩ := h
  refine ⟨hk, fun y hy u => (hF y hy u).trans ?_⟩
  simp only [scaledKernel, ContinuousAlternatingMap.compContinuousLinearMap_apply, hp y]
  refine congrArg _ (funext fun i => Prod.ext rfl ?_)
  simp [heightScaling_apply, hp]

end Kernel

variable {n k m N : ℕ} {P : PolarisedManifold (n + 1)} {seam W : Set P.M} {t : P.M → ℝ}
  {c : Fin k → P.M} {e : Fin m → P.N} {s : Set (ConfigurationVector (n + 1) k m)}
  {K : SeamCentring P seam W t c e s} {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N}
  {es : P.M → Coord N} {ν : Coord N} {z : ConfigurationVector (n + 1) k m} {a b : Fin k}

/-- The image forms with the height negated: the profile is even. -/
theorem imageWidthForm_neg_height (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N) (es : P.M → Coord N)
    (t : P.M → ℝ) (ν : Coord N) :
    imageWidthForm A es (fun x => -t x) ν = imageWidthForm A es t ν := by
  have h : familyMap es (fun x => -t x) ν = familyMap es t ν := by
    funext p
    have hp : ∀ μ τ, profileMap es (fun x => -t x) μ τ = profileMap es t μ τ := fun μ τ => by
      funext x
      rw [profileMap, profileMap, profile_neg]
    rw [familyMap, familyMap, hp, hp]
  rw [imageWidthForm, imageWidthForm, familyPullback, familyPullback, h]

variable (hW : IsSeamHeight P seam W t) (hfr : IsSeamFrame A es t ν W)
  (heW : ∀ x ∈ W, A.e x = es x + t x • ν) (hs : ∀ x, A.s x = 0)
  (hgr : ∀ u v : Coord N, ‖u‖ = ‖v‖ → A.g u = A.g v) (hz : z ∈ K.coords '' s)
  (hab : (a, b) ∈ collapsedPairs (coordsHeight n) (fun v => K.base (Sum.inl v)) z)

include hW hfr heW hs hgr hz hab

/-- **Image forms with height and normal of either sign have flat parts at a collapsed pair.** -/
theorem SeamCentring.hasFlatParts_signedImage {κ : ℝ} (hκ : |κ| = 1) : ∃ S ∈ 𝓝 z,
    HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
      seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
      (K.seamShearing es ν z) (a, b)
      (K.pairReading (imageWidthForm A es (fun x => κ * t x) (κ • ν)) (Sum.inl a) (Sum.inl b)) := by
  obtain ⟨S, hS, flat, hfam, hlim, hpart⟩ :=
    SeamCentring.exists_imagePart hW hfr heW hs hgr hz hab hκ
  refine ⟨S, hS, 1, one_pos, fun _ => flat, fun _ => hfam, by simpa using hlim,
    fun x hx hx0 _ => Or.inr ⟨hab, ?_⟩⟩
  obtain ⟨F, hodd, hround, hF⟩ := hpart x hx hx0
  exact ⟨scaledKernel κ F, hodd.scaled, hround.scaled, hF.scaled fun y => rfl⟩

/-- **The transposed image forms have flat parts at a collapsed pair.** -/
theorem SeamCentring.hasFlatParts_image_transpose : ∃ S ∈ 𝓝 z,
    HasFlatParts (coordsHeight n) (EuclideanSpace.single 0 1) (fun v => K.base (Sum.inl v)) z
      seamHeights pointSeparations (S ∩ K.coords '' s) (K.seamField es ν) (K.seamMotion es ν z)
      (K.seamShearing es ν z) (a, b)
      (K.pairReading (imageWidthForm A es t (-ν)) (Sum.inl b) (Sum.inl a)) := by
  obtain ⟨hne, ha, hb, hc, hp⟩ := mem_collapsedPairs.1 hab
  obtain ⟨S, hS, h⟩ := SeamCentring.hasFlatParts_signedImage hW hfr heW hs hgr hz
    (mem_collapsedPairs.2 ⟨hne.symm, hb, ha, hc.symm, hp.symm⟩) (κ := -1) (by simp)
  simp only [neg_one_mul, neg_one_smul, imageWidthForm_neg_height] at h
  exact ⟨S, hS, h.swap fun x _ _ _ d u => K.seamShearing_horizontal hfr heW x _ d u⟩

end QuantisationTheory.BVBFV.ClusterLimit

end

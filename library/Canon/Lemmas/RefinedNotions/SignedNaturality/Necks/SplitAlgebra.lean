/-
Structures on a sum of two spaces read in frames that come from the summands.
-/
import Canon.FloerApplications.ContactIndependence.TriangleOperator
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.NeckScaling
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.PairEnds

/-!
# Structures in split frames

A linear map of a sum of two spaces makes a frame of frames of the summands.  A structure that is in
it a product is block diagonal in that frame, and scaled towards `i` it remains a product if the map
is complex linear.

## Main results

* `RefinedNotions.SignedNecks.conj_splitMap`: the structure in the frame.
* `RefinedNotions.SignedNecks.isUnit_half_one_sub_mul`,
  `RefinedNotions.SignedNecks.mul_half_one_sub_mul`: the part of the identity that carries one
  structure to another.
* `RefinedNotions.SignedNecks.scaleToI_product`: scaled products.
-/

open Set HeegaardFloer SingularInstanton FarFloer.Signs
open FloerAnalysis.Scaling (scaleToI mulI deviation)
open FarFloer.ContactIndependence (scaleBy)

noncomputable section

namespace RefinedNotions.SignedNecks

section Algebra

variable {d n m : ℕ} {e : FibreSplitting d n m}
  {D : (Fin d → ℂ) × (Fin n → ℂ) →L[ℝ] (Fin m → ℂ)} {f g J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {f₂ g₂ J₂ : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)} {g' J' : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}

/-- A structure that is a product in the frame `D` is block diagonal in the frame `D` makes of
frames of the factors. -/
theorem conj_splitMap (hf : f.comp g = ContinuousLinearMap.id ℝ _)
    (hf₂ : f₂.comp g₂ = ContinuousLinearMap.id ℝ _)
    (hg' : g'.comp (splitMap e D f f₂) = ContinuousLinearMap.id ℝ _)
    (hJ : ∀ v w, J' (D (v, w)) = D (J v, J₂ w)) :
    g'.comp (J'.comp (splitMap e D f f₂)) =
      blockMap e (g.comp (J.comp f)) (g₂.comp (J₂.comp f₂)) := by
  ext w : 1
  have h : J' (splitMap e D f f₂ w) =
      splitMap e D f f₂ (blockMap e (g.comp (J.comp f)) (g₂.comp (J₂.comp f₂)) w) := by
    rw [splitMap_apply, splitMap_apply, hJ, fst_blockMap, snd_blockMap]
    congr 2
    · exact (DFunLike.congr_fun hf _).symm
    · exact (DFunLike.congr_fun hf₂ _).symm
  exact (congrArg g' h).trans (DFunLike.congr_fun hg' _)

/-- A map of a product that makes a frame of frames of the factors is bijective. -/
theorem bijective_of_splitMap (hf : f.comp g = ContinuousLinearMap.id ℝ _)
    (hf₂ : f₂.comp g₂ = ContinuousLinearMap.id ℝ _)
    (hg : (splitMap e D f f₂).comp g' = ContinuousLinearMap.id ℝ _)
    (hg' : g'.comp (splitMap e D f f₂) = ContinuousLinearMap.id ℝ _) : Function.Bijective D := by
  have hD : ∀ u, D u = splitMap e D f f₂ (e.inl (g u.1) + e.inr (g₂ u.2)) := fun u => by
    rw [splitMap_apply]
    simp only [map_add, e.fst_inl, e.fst_inr, e.snd_inl, e.snd_inr, add_zero, zero_add]
    rw [show f (g u.1) = u.1 from DFunLike.congr_fun hf _,
      show f₂ (g₂ u.2) = u.2 from DFunLike.congr_fun hf₂ _]
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu => ?_, fun y => ?_⟩
  · have h := DFunLike.congr_fun hg' (e.inl (g u.1) + e.inr (g₂ u.2))
    rw [ContinuousLinearMap.comp_apply, ← hD, hu, map_zero, ContinuousLinearMap.id_apply] at h
    have h₁ := congrArg (fun z => f (e.fst z)) h
    have h₂ := congrArg (fun z => f₂ (e.snd z)) h
    simp only [map_add, e.fst_inl, e.fst_inr, e.snd_inl, e.snd_inr, add_zero, zero_add,
      map_zero] at h₁ h₂
    exact Prod.ext ((DFunLike.congr_fun hf _).symm.trans h₁.symm)
      ((DFunLike.congr_fun hf₂ _).symm.trans h₂.symm)
  · exact ⟨_, DFunLike.congr_fun hg y⟩

/-- Scaling by a complex number for a structure is block diagonal. -/
theorem scaleBy_blockMap (z : ℂ) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (C : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    scaleBy z (blockMap e A C) = blockMap e (scaleBy z A) (scaleBy z C) := by
  ext w : 1
  have hw := e.inl_add_inr w
  simp only [scaleBy, blockMap, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul]
  rw [show z.re • w = z.re • (e.inl (e.fst w) + e.inr (e.snd w)) by rw [hw]]
  module

/-- Two structures that square to minus one and one of which tames what the other does. -/
theorem isUnit_half_one_sub_mul {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : A * A = -1)
    (h : ∀ v, A v = -B v → v = 0) : IsUnit ((1 / 2 : ℝ) • (1 - A * B)) := by
  set M : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := (1 / 2 : ℝ) • (1 - A * B)
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  suffices hinj : Function.Injective M from
    ⟨hinj, (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1 hinj⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => h v ?_
  have h1 : v = A (B v) := by
    have h' : (1 / 2 : ℝ) • (v - A (B v)) = 0 := hv
    rw [smul_eq_zero] at h'
    exact sub_eq_zero.1 (h'.resolve_left (by norm_num))
  conv_lhs => rw [h1]
  exact DFunLike.congr_fun hA (B v)

/-- The common part of the identity for two structures carries one to the other. -/
theorem mul_half_one_sub_mul {A B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hA : A * A = -1)
    (hB : B * B = -1) :
    A * ((1 / 2 : ℝ) • (1 - A * B)) = ((1 / 2 : ℝ) • (1 - A * B)) * B := by
  ext w : 1
  have h₁ : A (A (B w)) = -B w := DFunLike.congr_fun hA (B w)
  have h₂ : B (B w) = -w := DFunLike.congr_fun hB w
  show A ((1 / 2 : ℝ) • (w - A (B w))) = (1 / 2 : ℝ) • (B w - A (B (B w)))
  rw [map_smul, map_sub, h₁, h₂, map_neg]
  module

end Algebra

variable {d m : ℕ} {e : FibreSplitting d 1 m}

/-- Scaling a structure that is in a complex linear frame of a product the product of `J` with `i`
scales `J`. -/
theorem scaleToI_product {D : (Fin d → ℂ) × (Fin 1 → ℂ) →L[ℝ] (Fin m → ℂ)}
    (hD : Function.Bijective D)
    (hDI : ∀ v w, D (Complex.I • v, Complex.I • w) = Complex.I • D (v, w))
    {J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {J' : (Fin m → ℂ) →L[ℝ] (Fin m → ℂ)}
    (hJ : ∀ v w, J' (D (v, w)) = D (J v, Complex.I • w)) {t : ℝ}
    (hu : IsUnit (J + mulI (Fin d → ℂ))) (hu' : IsUnit (1 + t • deviation J)) (v : Fin d → ℂ)
    (w : Fin 1 → ℂ) :
    scaleToI t J' (D (v, w)) = D (scaleToI t J v, Complex.I • w) := by
  let E : ℂ →L[ℝ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℂ
  have hE : ∀ w : Fin 1 → ℂ, E (w 0) = w := fun w => funext fun i => by
    rw [Subsingleton.elim i 0]; rfl
  have hEI : ∀ a : ℂ, E (Complex.I * a) = Complex.I • E a := fun a => rfl
  set T : (Fin d → ℂ) × ℂ →L[ℝ] (Fin m → ℂ) :=
    D.comp ((ContinuousLinearMap.id ℝ (Fin d → ℂ)).prodMap E) with hT
  have hTD : ∀ v a, T (v, a) = D (v, E a) := fun _ _ => rfl
  have hb : Function.Bijective T := hD.comp (Function.bijective_id.prodMap
    ⟨fun a b h => congrFun h 0, fun w => ⟨w 0, hE w⟩⟩)
  have h := scaleToI_pair (t := t) hb (fun v a => by rw [hTD, hTD, hEI, hDI])
    (fun v a => by rw [hTD, hTD, hJ, hEI]) hu hu' v (w 0)
  rwa [hTD, hTD, hEI, hE] at h

end RefinedNotions.SignedNecks

end

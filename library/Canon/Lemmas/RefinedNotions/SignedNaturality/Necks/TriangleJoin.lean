/-
Normal forms on the triangle with one component added.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledSigns
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.FieldFraming
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SystemSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.TriangleBlock

/-!
# Normal forms on the triangle with one component added

A potential on the triangle is joined to one with values in `ℂ`.  If the operator of the latter is
bijective, orientations of the joined normal forms restrict to orientations of the former.

## Main definitions

* `RefinedNotions.SignedNecks.joinPotential`: a potential with one component added.

## Main results

* `RefinedNotions.SignedNecks.isTrianglePotential_join`: its ends.
* `RefinedNotions.SignedNecks.isTriangleModelSign_join`: the restricted orientations.
-/

open scoped ContDiff ComplexConjugate
open Set HeegaardFloer SingularInstanton FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight cornerPoint cornerDerivative
  scaleBy triangleSections triangleTargets triangleForms)
open Supplements.ContactIndependence (withAngle isGeneric_withAngle diagI_withAngle)

noncomputable section

namespace RefinedNotions.SignedNecks

section Block

variable {d n m : ℕ} (e : FibreSplitting d n m)

/-- The inclusion of the first factor is complex linear. -/
theorem inl_smul (z : ℂ) (v : Fin d → ℂ) : e.inl (z • v) = z • e.inl v :=
  map_smul (e.equiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℂ (Fin d → ℂ) (Fin n → ℂ))) z v

/-- The inclusion of the second factor is complex linear. -/
theorem inr_smul (z : ℂ) (w : Fin n → ℂ) : e.inr (z • w) = z • e.inr w :=
  map_smul (e.equiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℂ (Fin d → ℂ) (Fin n → ℂ))) z w

/-- Block maps depend smoothly on the blocks. -/
theorem contDiff_blockMap_pair : ContDiff ℝ ∞ fun z : ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) ×
    ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) => blockMap e z.1 z.2 :=
  (contDiff_const.clm_comp (contDiff_fst.clm_comp contDiff_const)).add
    (contDiff_const.clm_comp (contDiff_snd.clm_comp contDiff_const))

/-- Block maps are bounded by their blocks. -/
theorem exists_norm_blockMap_le : ∃ C, 0 < C ∧ ∀ (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)), ‖blockMap e A c‖ ≤ C * (‖A‖ + ‖c‖) := by
  refine ⟨‖e.inl‖ * ‖e.fst‖ + ‖e.inr‖ * ‖e.snd‖ + 1, by positivity, fun A c => ?_⟩
  have h₁ : ‖e.inl.comp (A.comp e.fst)‖ ≤ ‖e.inl‖ * ‖e.fst‖ * ‖A‖ :=
    (e.inl.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left (A.opNorm_comp_le _)
      (norm_nonneg _)).trans_eq (by ring))
  have h₂ : ‖e.inr.comp (c.comp e.snd)‖ ≤ ‖e.inr‖ * ‖e.snd‖ * ‖c‖ :=
    (e.inr.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left (c.opNorm_comp_le _)
      (norm_nonneg _)).trans_eq (by ring))
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  have p₁ : 0 ≤ ‖e.inl‖ * ‖e.fst‖ := by positivity
  have p₂ : 0 ≤ ‖e.inr‖ * ‖e.snd‖ := by positivity
  nlinarith [norm_nonneg A, norm_nonneg c, mul_nonneg p₁ (norm_nonneg c),
    mul_nonneg p₂ (norm_nonneg A)]

/-- Scaling by a complex number is block diagonal. -/
theorem scaleBy_comp_blockMap (z : ℂ) (A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (c : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) :
    (scaleBy z (FloerAnalysis.Gauge.mulI m)).comp (blockMap e A c) =
      blockMap e ((scaleBy z (FloerAnalysis.Gauge.mulI d)).comp A)
        ((scaleBy z (FloerAnalysis.Gauge.mulI n)).comp c) := by
  ext v : 1
  simp only [ContinuousLinearMap.comp_apply, scaleBy_mulI_apply, blockMap, add_apply, smul_add,
    inl_smul, inr_smul]

end Block

variable {d : ℕ} {p q r : ℝ} {a b c : Fin d → ℝ}
  {S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {P : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}

/-- The potential `S` with the component `P` added. -/
def joinPotential (S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))
    (P : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)) (x : ℝ × ℝ) :
    (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) :=
  blockMap (lastSplitting d) (S x) (P x)

/-- A joined potential is joined in the coordinates of the middle corner. -/
theorem cornerPotential_join : cornerPotential (joinPotential S P) =
    joinPotential (cornerPotential S) (cornerPotential P) :=
  funext fun _ => scaleBy_comp_blockMap _ _ _ _

/-- Joined potentials with constant limits at an end have the joined limit. -/
theorem convergesAtEnd_join {σ : ℤˣ} {R : ℝ} (hS : ContDiffOn ℝ ∞ S (endRegion σ R))
    (hP : ContDiffOn ℝ ∞ P (endRegion σ R)) (h : ConvergesAtEnd S (fun _ => diagI a) σ)
    (h' : ConvergesAtEnd P (fun _ => diagI fun _ => p) σ) :
    ConvergesAtEnd (joinPotential S P) (fun _ => diagI (withAngle p a)) σ := by
  have e := ((endLimit_of_convergesAtEnd hS contDiffOn_const h).prodMk
    (endLimit_of_convergesAtEnd hP contDiffOn_const h')).comp_contDiff
      (contDiff_blockMap_pair (lastSplitting d))
  exact (e.congr_limit fun _ _ => diagI_withAngle a).convergesAtEnd

/-- **The ends of a joined potential.** -/
theorem isTrianglePotential_join (hS : IsTrianglePotential a b c S)
    (hP : IsTrianglePotential (fun _ => p) (fun _ => q) (fun _ => r) P) :
    IsTrianglePotential (withAngle p a) (withAngle q b) (withAngle r c) (joinPotential S P) where
  contDiffOn := by
    have h := (contDiff_blockMap_pair (lastSplitting d)).comp_contDiffOn
      (hS.contDiffOn.prodMk hP.contDiffOn)
    exact h
  left := convergesAtEnd_join (hS.contDiffOn.mono (endRegion_one_subset_triangleStrip _))
    (hP.contDiffOn.mono (endRegion_one_subset_triangleStrip _)) hS.left hP.left
  corner := by
    rw [cornerPotential_join]
    exact convergesAtEnd_join
      ((contDiffOn_cornerPotential hS.contDiffOn).mono endRegion_subset_corner)
      ((contDiffOn_cornerPotential hP.contDiffOn).mono endRegion_subset_corner) hS.corner hP.corner
  right := convergesAtEnd_join (hS.contDiffOn.mono (endRegion_one_subset_triangleStrip _))
    (hP.contDiffOn.mono (endRegion_one_subset_triangleStrip _)) hS.right hP.right

/-- Joined families are continuous. -/
theorem isTriangleSupContinuous_join {T : Type*} [TopologicalSpace T] {K : Set T}
    {S : T → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {P : T → ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hS : IsTriangleSupContinuous S K) (hP : IsTriangleSupContinuous P K) :
    IsTriangleSupContinuous (fun τ => joinPotential (S τ) (P τ)) K := by
  obtain ⟨C, hC, hle⟩ := exists_norm_blockMap_le (lastSplitting d)
  intro τ₀ hτ₀ ε hε
  filter_upwards [hS τ₀ hτ₀ (ε / (2 * C)) (by positivity), hP τ₀ hτ₀ (ε / (2 * C)) (by positivity)]
    with τ h h' x hx
  have e : triangleWeight x • (joinPotential (S τ) (P τ) x - joinPotential (S τ₀) (P τ₀) x) =
      blockMap (lastSplitting d) (triangleWeight x • (S τ x - S τ₀ x))
        (triangleWeight x • (P τ x - P τ₀ x)) := by
    ext v : 1
    simp only [joinPotential, blockMap, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      sub_apply, map_smul, map_sub]
    module
  rw [e]
  calc _ ≤ C * (ε / (2 * C) + ε / (2 * C)) :=
        (hle _ _).trans (mul_le_mul_of_nonneg_left (add_le_add (h x hx) (h' x hx)) hC.le)
    _ = ε := by field_simp; ring

variable (hb : BijOn (triangleModelOperator P) (triangleSections 1) (triangleTargets 1))
include hb

/-- A lifted framing frames the joined normal form. -/
theorem isTriangleFraming_join {f : StripBorder d} (hf : IsTriangleFraming f S) :
    IsTriangleFraming (liftBorder (lastSplitting d) f) (joinPotential S P) :=
  isFraming_liftBorder_triangle _ (C := fun _ => FloerAnalysis.Gauge.mulI 1) hb
    (A := fun _ => FloerAnalysis.Gauge.mulI d)
    (A' := fun _ => FloerAnalysis.Gauge.mulI (d + 1)) (fun x _ => mulI_eq_block x)
    (fun _ _ => rfl) hf

/-- **Orientations of joined normal forms** restrict to orientations. -/
theorem isTriangleModelSign_join {σ : SignFunction (d + 1)}
    (hP : IsTrianglePotential (fun _ => p) (fun _ => q) (fun _ => r) P)
    (h : IsTriangleModelSign (withAngle p a) (withAngle q b) (withAngle r c) σ) :
    IsTriangleModelSign a b c fun S f =>
      σ (joinPotential S P) (liftBorder (lastSplitting d) f) := by
  refine ⟨fun S f hS hf => h.eq_one_or _ _ (isTrianglePotential_join hS hP)
    (isTriangleFraming_join hb hf), fun S f g hS hf hg => ?_, fun S f g σ hS hc hf hg hσ => ?_⟩
  · refine (h.mul_relSign _ _ _ (isTrianglePotential_join hS hP) (isTriangleFraming_join hb hf)
      (isTriangleFraming_join hb hg)).trans (congrArg _ ?_)
    exact relSign_liftBorder_triangle _ (C := fun _ => FloerAnalysis.Gauge.mulI 1) hb
      (A := fun _ => FloerAnalysis.Gauge.mulI d)
      (A' := fun _ => FloerAnalysis.Gauge.mulI (d + 1)) (fun x _ => mulI_eq_block x)
      (fun _ _ => rfl) hf hg
  · exact h.transport (fun τ => joinPotential (S τ) P) _ _ σ
      (fun τ hτ => isTrianglePotential_join (hS τ hτ) hP)
      (isTriangleSupContinuous_join hc fun _ _ ε hε => Filter.Eventually.of_forall fun _ x _ => by
        rw [sub_self, smul_zero, norm_zero]; exact hε.le)
      (isTriangleFraming_join hb hf) (isTriangleFraming_join hb hg)
      (transportSign_liftBorder_triangle _ (C := fun _ => FloerAnalysis.Gauge.mulI 1) hb
        (A := fun _ _ => FloerAnalysis.Gauge.mulI d)
        (A' := fun _ _ => FloerAnalysis.Gauge.mulI (d + 1)) (fun _ _ x _ => mulI_eq_block x)
        (fun _ _ _ _ => rfl) hf hg hσ)

end RefinedNotions.SignedNecks

end

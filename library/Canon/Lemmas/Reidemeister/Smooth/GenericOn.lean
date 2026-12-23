/-
Generic jets of a perturbed family of closed plane curves which is in general position where the
perturbation is switched off.
-/
import Canon.Lemmas.Reidemeister.Smooth.Generic
import Canon.Lemmas.Reidemeister.GenericOpen

/-!
# Generic jets of a family which is perturbed only in part

A family `c` of closed plane curves is perturbed, as in
`Canon/Lemmas/Reidemeister/Smooth/MultiJet.lean`, with a damping function `θ` which vanishes at
some parameter points.  Almost every perturbation is generic at the families of parameter points
where `θ` does not vanish (`Reidemeister.Smooth.ae_genericJetsOn`).  This file adds the
parameter points where `θ` vanishes: if `θ` is flat at its zeros, the perturbed curves have
there the positions and the velocities of the curves `c`; if moreover the curves `c` are in
general position at these parameter points, and no perturbed point is a point at a zero of `θ`,
then the perturbed family has the generic properties `Reidemeister.Smooth.GenericJets`.

The reason is that the parameter points of a cusp, of a tangency, of a triple point all have the
same image, so that they are all perturbed, or all at zeros of `θ`, where general position
excludes the event.

## Main results

* `Reidemeister.Smooth.pertCurve_of_eq_zero`, `Reidemeister.Smooth.deriv_pertCurve_of_eq_zero`:
  position and velocity of the perturbed curves at a flat zero of the damping function.
* `Reidemeister.Smooth.GenericJetsOn.genericJets_of_isGenericOn`: the generic properties at the
  families of parameter points outside given sets, general position on these sets, and no
  coincidence between the points of the sets and the others, give the generic properties.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter
open Diagram (planeDet)

noncomputable section

namespace Reidemeister.Smooth

section Perturbed

variable {ι : Type*} {S D : ℕ} {θ : ℝ → ι → ℝ → ℝ} {F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3)}
  {c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2)}

/-! ### The perturbed curves at the zeros of the damping function -/

/-- At a zero of the damping function the perturbed curve passes through the point of the given
curve. -/
theorem pertCurve_of_eq_zero (S D : ℕ) (F : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 3))
    (c : ℝ → ι → ℝ → EuclideanSpace ℝ (Fin 2))
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {u : ℝ} {i : ι} {t : ℝ}
    (h0 : θ u i t = 0) : pertCurve S D θ F c p u i t = c u i t := by
  simp [pertCurve, h0]

/-- At a zero of the damping function at which the derivative of the damping function along the
curve vanishes as well, the perturbed curve has the velocity of the given curve. -/
theorem deriv_pertCurve_of_eq_zero (S D : ℕ)
    (hθ : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => θ q.1 i q.2)
    (hF : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => F q.1 i q.2)
    (hc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => c q.1 i q.2)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) {u : ℝ} {i : ι} {t : ℝ}
    (h0 : θ u i t = 0) (h1 : deriv (θ u i) t = 0) :
    deriv (pertCurve S D θ F c p u i) t = deriv (c u i) t := by
  have hθu : DifferentiableAt ℝ (θ u i) t :=
    ((contDiff_of_contDiff_uncurry (f := fun u t => θ u i t) (hθ i) u).differentiable
      (by simp)).differentiableAt
  have hcu : DifferentiableAt ℝ (c u i) t :=
    ((contDiff_of_contDiff_uncurry (f := fun u t => c u i t) (hc i) u).differentiable
      (by simp)).differentiableAt
  have hpu : DifferentiableAt ℝ (fun t => pertField S D p (F u i t)) t :=
    ((contDiff_pertField_comp S D hF p u i).differentiable (by simp)).differentiableAt
  have hd := hcu.hasDerivAt.add (hθu.hasDerivAt.smul hpu.hasDerivAt)
  rw [h0, h1, zero_smul, zero_smul, add_zero, add_zero] at hd
  exact hd.deriv

/-! ### Events lie outside the sets of general position -/

section TwoClasses

variable {R : ι → Set ℝ} {u : ℝ}

/-- A parameter point with vanishing velocity does not lie in sets on which the curves are in
general position. -/
theorem notMem_of_cuspSys_eq_zero (hR : IsGenericOn (2 * Real.pi) (c u) R) {κ : Fin 1 → ι}
    {τ : Fin 1 → ℝ} (h0 : cuspSys (jets c κ (u, τ)) = 0) (l : Fin 1) : τ l ∉ R (κ l) := by
  rw [Subsingleton.elim l 0]
  intro hmem
  rw [cuspSys, jetCoord_apply, jets_apply_one] at h0
  exact hR.deriv_ne_zero (κ 0) (τ 0) hmem h0

/-- The two parameter points of a tangency do not lie in sets on which the curves are in general
position, if no point of these sets has the image of a point outside them. -/
theorem notMem_of_tangency (hR : IsGenericOn (2 * Real.pi) (c u) R)
    (hsep : ∀ i j s t, s ∉ R i → t ∈ R j → c u i s ≠ c u j t) {κ : Fin 2 → ι} {τ : Fin 2 → ℝ}
    (hd : PtsDistinct κ τ) (h0 : detSystem doubleSys tanA tanB (jets c κ (u, τ)) = 0)
    (l : Fin 2) : τ l ∉ R (κ l) := by
  rw [detSystem_eq_zero_iff] at h0
  obtain ⟨h1, h2⟩ := h0
  have h3 := h2 0
  simp only [doubleSys, sub_apply, jetCoord_apply, jets_apply_zero, sub_eq_zero] at h1
  simp only [tanA, tanB, jetCoord_apply, jets_apply_one] at h3
  have key : τ 0 ∉ R (κ 0) := by
    intro hm0
    have hm1 : τ 1 ∈ R (κ 1) := by
      by_contra hm1
      exact hsep (κ 1) (κ 0) (τ 1) (τ 0) hm1 hm0 h1.symm
    exact hR.transversal (κ 0) (κ 1) (τ 0) hm0 (τ 1) hm1 h1 (hd 0 1 (by decide)) h3
  fin_cases l
  · exact key
  · exact fun hm1 => hsep (κ 0) (κ 1) (τ 0) (τ 1) key hm1 h1

/-- The three parameter points of a triple point do not lie in sets on which the curves are in
general position, if no point of these sets has the image of a point outside them. -/
theorem notMem_of_triple (hR : IsGenericOn (2 * Real.pi) (c u) R)
    (hsep : ∀ i j s t, s ∉ R i → t ∈ R j → c u i s ≠ c u j t) {κ : Fin 3 → ι} {τ : Fin 3 → ℝ}
    (hd : PtsDistinct κ τ) (h0 : tripleSys (jets c κ (u, τ)) = 0) (l : Fin 3) :
    τ l ∉ R (κ l) := by
  simp only [tripleSys, ContinuousLinearMap.prod_apply, sub_apply, jetCoord_apply,
    jets_apply_zero, Prod.mk_eq_zero, sub_eq_zero] at h0
  obtain ⟨h1, h2⟩ := h0
  have key : τ 0 ∉ R (κ 0) := by
    intro hm0
    have hm1 : τ 1 ∈ R (κ 1) := by
      by_contra hm1
      exact hsep (κ 1) (κ 0) (τ 1) (τ 0) hm1 hm0 h1.symm
    have hm2 : τ 2 ∈ R (κ 2) := by
      by_contra hm2
      exact hsep (κ 2) (κ 1) (τ 2) (τ 1) hm2 hm1 h2.symm
    rcases hR.no_triple (κ 0) (κ 1) (κ 2) (τ 0) hm0 (τ 1) hm1 (τ 2) hm2 h1 h2 with h | h | h
    · exact hd 0 1 (by decide) h
    · exact hd 1 2 (by decide) h
    · exact hd 0 2 (by decide) h
  have key1 : τ 1 ∉ R (κ 1) := fun hm1 => hsep (κ 0) (κ 1) (τ 0) (τ 1) key hm1 h1
  fin_cases l
  · exact key
  · exact key1
  · exact fun hm2 => hsep (κ 1) (κ 2) (τ 1) (τ 2) key1 hm2 h2

/-- If the points of two families lie outside given sets, so do the points of the concatenated
family. -/
theorem forall_append_notMem {k₁ k₂ : ℕ} {κ₁ : Fin k₁ → ι} {κ₂ : Fin k₂ → ι} {τ₁ : Fin k₁ → ℝ}
    {τ₂ : Fin k₂ → ℝ} (h₁ : ∀ l, τ₁ l ∉ R (κ₁ l)) (h₂ : ∀ l, τ₂ l ∉ R (κ₂ l))
    (l : Fin (k₁ + k₂)) : Fin.append τ₁ τ₂ l ∉ R (Fin.append κ₁ κ₂ l) := by
  induction l using Fin.addCases with
  | left l => simpa only [Fin.append_left] using h₁ l
  | right l => simpa only [Fin.append_right] using h₂ l

end TwoClasses

/-- **Generic jets from two classes of parameter points.**  Let a family of closed plane curves
have the generic properties at all families of pairwise distinct parameter points outside the
sets `B u i`, at the times `u` of `U`; let its curves be in general position, at these times, on
the sets `B u i`; and let no point of these sets have the image of a point outside them.  Then
the family has the generic properties at the times of `U`: the parameter points of a cusp, a
tangency or a triple point have one image, so they all lie outside the sets, since general
position excludes the event on the sets. -/
theorem GenericJetsOn.genericJets_of_isGenericOn
    {P : ∀ k : ℕ, (Fin k → ι) → ℝ × (Fin k → ℝ) → Prop} {U : Set ℝ} {B : ℝ → ι → Set ℝ}
    (h : GenericJetsOn c P) (hB : ∀ u ∈ U, IsGenericOn (2 * Real.pi) (c u) (B u))
    (hsep : ∀ u ∈ U, ∀ i j s t, s ∉ B u i → t ∈ B u j → c u i s ≠ c u j t)
    (hP : ∀ (k : ℕ) (κ : Fin k → ι) (x : ℝ × (Fin k → ℝ)), x.1 ∈ U → PtsDistinct κ x.2 →
      (∀ l, x.2 l ∉ B x.1 (κ l)) → P k κ x) : GenericJets c U where
  cusp := fun κ x hx h0 =>
    h.cusp κ x (hP 1 κ x hx (ptsDistinct_one κ x.2)
      (notMem_of_cuspSys_eq_zero (hB x.1 hx) h0)) h0
  flat := fun κ x hx h0 => by
    have h1 : cuspSys (jets c κ x) = 0 := by
      rw [flatSys, ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at h0
      exact h0.1
    exact h.flat κ x (hP 1 κ x hx (ptsDistinct_one κ x.2)
      (notMem_of_cuspSys_eq_zero (hB x.1 hx) h1)) h0
  cuspDet := fun κ x hx hW h0 => by
    have h1 : cuspSys (jets c κ x) = 0 := ((detSystem_eq_zero_iff _ _ _ _).1 h0).1
    exact h.cuspDet κ x (hP 1 κ x hx (ptsDistinct_one κ x.2)
      (notMem_of_cuspSys_eq_zero (hB x.1 hx) h1)) hW h0
  cuspBranch := fun κ x hx hd h0 => by
    have h0' := h0
    simp only [cuspBranchSys, ContinuousLinearMap.prod_apply, sub_apply, jetCoord_apply,
      jets_apply_zero, jets_apply_one, Prod.mk_eq_zero, sub_eq_zero] at h0'
    obtain ⟨h1, h2⟩ := h0'
    have key : x.2 0 ∉ B x.1 (κ 0) := fun hm =>
      (hB x.1 hx).deriv_ne_zero (κ 0) (x.2 0) hm h1
    refine h.cuspBranch κ x (hP 2 κ x hx hd fun l => ?_) h0
    fin_cases l
    · exact key
    · exact fun hm1 => hsep x.1 hx (κ 0) (κ 1) (x.2 0) (x.2 1) key hm1 h2
  tangency := fun κ x hx hd hW h0 =>
    h.tangency κ x (hP 2 κ x hx hd
      (notMem_of_tangency (hB x.1 hx) (hsep x.1 hx) hd h0)) hW h0
  triple := fun κ x hx hd h0 =>
    h.triple κ x (hP 3 κ x hx hd (notMem_of_triple (hB x.1 hx) (hsep x.1 hx) hd h0)) h0
  tripleTangency := fun κ x hx hd hW h0 => by
    have h1 : tripleSys (jets c κ x) = 0 := ((detSystem_eq_zero_iff _ _ _ _).1 h0).1
    exact h.tripleTangency κ x (hP 3 κ x hx hd
      (notMem_of_triple (hB x.1 hx) (hsep x.1 hx) hd h1)) hW h0
  quad := fun κ x hx hd h0 => by
    have h0' := h0
    simp only [quadSys, ContinuousLinearMap.prod_apply, sub_apply, jetCoord_apply,
      jets_apply_zero, Prod.mk_eq_zero, sub_eq_zero] at h0'
    obtain ⟨h1, h2, h3⟩ := h0'
    have key : x.2 0 ∉ B x.1 (κ 0) := by
      intro hm0
      have hm1 : x.2 1 ∈ B x.1 (κ 1) := by
        by_contra hm1
        exact hsep x.1 hx (κ 1) (κ 0) (x.2 1) (x.2 0) hm1 hm0 h1.symm
      have hm2 : x.2 2 ∈ B x.1 (κ 2) := by
        by_contra hm2
        exact hsep x.1 hx (κ 2) (κ 1) (x.2 2) (x.2 1) hm2 hm1 h2.symm
      rcases (hB x.1 hx).no_triple (κ 0) (κ 1) (κ 2) (x.2 0) hm0 (x.2 1) hm1 (x.2 2) hm2 h1 h2
        with h' | h' | h'
      · exact hd 0 1 (by decide) h'
      · exact hd 1 2 (by decide) h'
      · exact hd 0 2 (by decide) h'
    have key1 : x.2 1 ∉ B x.1 (κ 1) := fun hm =>
      hsep x.1 hx (κ 0) (κ 1) (x.2 0) (x.2 1) key hm h1
    have key2 : x.2 2 ∉ B x.1 (κ 2) := fun hm =>
      hsep x.1 hx (κ 1) (κ 2) (x.2 1) (x.2 2) key1 hm h2
    refine h.quad κ x (hP 4 κ x hx hd fun l => ?_) h0
    fin_cases l
    · exact key
    · exact key1
    · exact key2
    · exact fun hm => hsep x.1 hx (κ 2) (κ 3) (x.2 2) (x.2 3) key2 hm h3
  cusp_cusp := fun κ₁ κ₂ u τ₁ τ₂ hu hdj h0 h0' =>
    h.cusp_cusp κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
      (ptsDistinct_append (ptsDistinct_one κ₁ τ₁) (ptsDistinct_one κ₂ τ₂) hdj)
      (forall_append_notMem (notMem_of_cuspSys_eq_zero (hB u hu) h0)
        (notMem_of_cuspSys_eq_zero (hB u hu) h0'))) h0 h0'
  cusp_tangency := fun κ₁ κ₂ u τ₁ τ₂ hu hd hdj hW h0 h0' =>
    h.cusp_tangency κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
      (ptsDistinct_append (ptsDistinct_one κ₁ τ₁) hd hdj)
      (forall_append_notMem (notMem_of_cuspSys_eq_zero (hB u hu) h0)
        (notMem_of_tangency (hB u hu) (hsep u hu) hd h0'))) hW h0 h0'
  cusp_triple := fun κ₁ κ₂ u τ₁ τ₂ hu hd hdj h0 h0' =>
    h.cusp_triple κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
      (ptsDistinct_append (ptsDistinct_one κ₁ τ₁) hd hdj)
      (forall_append_notMem (notMem_of_cuspSys_eq_zero (hB u hu) h0)
        (notMem_of_triple (hB u hu) (hsep u hu) hd h0'))) h0 h0'
  tangency_tangency := fun κ₁ κ₂ u τ₁ τ₂ hu hd₁ hd₂ hdj hW₁ hW₂ h0 h0' =>
    h.tangency_tangency κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
      (ptsDistinct_append hd₁ hd₂ hdj)
      (forall_append_notMem (notMem_of_tangency (hB u hu) (hsep u hu) hd₁ h0)
        (notMem_of_tangency (hB u hu) (hsep u hu) hd₂ h0'))) hW₁ hW₂ h0 h0'
  tangency_triple := fun κ₁ κ₂ u τ₁ τ₂ hu hd₁ hd₂ hdj hW₁ h0 h0' =>
    h.tangency_triple κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
      (ptsDistinct_append hd₁ hd₂ hdj)
      (forall_append_notMem (notMem_of_tangency (hB u hu) (hsep u hu) hd₁ h0)
        (notMem_of_triple (hB u hu) (hsep u hu) hd₂ h0'))) hW₁ h0 h0'
  triple_triple := fun κ₁ κ₂ u τ₁ τ₂ hu hd₁ hd₂ hdj h0 h0' =>
    h.triple_triple κ₁ κ₂ u τ₁ τ₂ (hP _ _ (u, Fin.append τ₁ τ₂) hu
      (ptsDistinct_append hd₁ hd₂ hdj)
      (forall_append_notMem (notMem_of_triple (hB u hu) (hsep u hu) hd₁ h0)
        (notMem_of_triple (hB u hu) (hsep u hu) hd₂ h0'))) h0 h0'

end Perturbed

end Reidemeister.Smooth

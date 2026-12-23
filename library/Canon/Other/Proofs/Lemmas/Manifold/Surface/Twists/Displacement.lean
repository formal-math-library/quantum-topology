import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth families of diffeomorphisms of a vector space

A smooth family of bijections of a finite-dimensional space with bijective derivatives has a
smooth family of inverses.

## Main results

* `exists_inverse_family`: the inverses of a smooth family form a smooth family.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The inverses of a smooth family of bijections with bijective derivatives form a smooth
family. -/
theorem exists_inverse_family {φ : ℝ → P → P} (hφ : ContDiff ℝ ∞ fun p : ℝ × P => φ p.1 p.2)
    (hb : ∀ t, Bijective (φ t)) (hd : ∀ t q, Injective (fderiv ℝ (φ t) q)) :
    ∃ ψ : ℝ → P → P, ContDiff ℝ ∞ (fun p : ℝ × P => ψ p.1 p.2) ∧
      (∀ t q, ψ t (φ t q) = q) ∧ ∀ t q, φ t (ψ t q) = q := by
  set G : ℝ × P → ℝ × P := fun p => (p.1, φ p.1 p.2) with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_fst.prodMk hφ
  have hGb : Bijective G := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      refine Prod.ext h₁ ((hb a.1).1 ?_)
      change φ a.1 a.2 = φ b.1 b.2 at h₂
      rw [h₂, show a.1 = b.1 from h₁]
    · obtain ⟨q, hq⟩ := (hb y.1).2 y.2
      exact ⟨(y.1, q), Prod.ext rfl hq⟩
  have hGd : ∀ p, Bijective (fderiv ℝ G p) := by
    intro p
    have hdp : HasFDerivAt (fun x : ℝ × P => φ x.1 x.2)
        (fderiv ℝ (fun x : ℝ × P => φ x.1 x.2) p) p :=
      (hφ.differentiable (by simp) p).hasFDerivAt
    have hGp : HasFDerivAt G ((ContinuousLinearMap.fst ℝ ℝ P).prod
        (fderiv ℝ (fun x : ℝ × P => φ x.1 x.2) p)) p := hasFDerivAt_fst.prodMk hdp
    have hsl : fderiv ℝ (φ p.1) p.2 =
        (fderiv ℝ (fun x : ℝ × P => φ x.1 x.2) p).comp (ContinuousLinearMap.inr ℝ ℝ P) := by
      have hc := hdp.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
      exact hc.fderiv
    have hinj : Injective (fderiv ℝ G p) := by
      rw [hGp.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
      simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', Prod.fst_zero,
        Prod.snd_zero] at h₁ h₂
      have : fderiv ℝ (φ p.1) p.2 v.2 = 0 := by
        rw [hsl, ← h₂]
        change _ = fderiv ℝ (fun x : ℝ × P => φ x.1 x.2) p v
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← h₁]
      exact Prod.ext h₁ ((injective_iff_map_eq_zero _).1 (hd _ _) _ this)
    exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ G p).toLinearMap) hinj⟩
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × P) 𝓘(ℝ, ℝ × P) ∞ G := fun p =>
    isLocalDiffeomorphAt_of_injOn isOpen_univ hGs.contMDiff.contMDiffOn hGb.1.injOn
      (fun q _ => by rw [mfderiv_eq_fderiv]; exact hGd q) (mem_univ p)
  set D := hloc.diffeomorphOfBijective hGb with hD
  refine ⟨fun t q => (D.symm (t, q)).2, (contMDiff_iff_contDiff.1 D.symm.contMDiff).snd.comp
    (contDiff_id (E := ℝ × P)), fun t q => ?_, fun t q => ?_⟩
  · change (D.symm (G (t, q))).2 = q
    exact congrArg Prod.snd (D.symm_apply_apply (t, q))
  · have h : G (D.symm (t, q)) = (t, q) := D.apply_symm_apply (t, q)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    change φ (D.symm (t, q)).1 (D.symm (t, q)).2 = q at h₂
    rwa [show (D.symm (t, q)).1 = t from h₁] at h₂

end Canon

/-
The chambers under changes of frame and field.
-/
import Canon.Lemmas.SeibergWitten.Chambers.Wall
import Canon.Lemmas.SeibergWitten.Invariance.Path
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.SeibergWitten.RestrictedPerturbationsOrientation

/-!
# The positive chamber depends only on the orientation and the spin-c structure

The chambers are made from the closed forms and the restricted perturbations, which depend only
on the orientation of the frame and the class of the field.  So the invariance of the count in a
chamber reduces to frames related by positive definite matrices, and there two perturbations of
one chamber are joined by a path of data off the wall.

## Main results

* `SeibergWitten.Chambers.restrictedPerturbations_eq_of_homologous`: the wall of a spin-c
  structure.
* `SeibergWitten.Chambers.positiveChamber_eq_of_homologous`: its positive chamber.
* `SeibergWitten.Chambers.exists_count_eq_of_mem_positiveChamber`: the reduction.
* `SeibergWitten.Chambers.exists_pathData_of_mem_positiveChamber`: the path of data.
-/

universe u

open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Module
open scoped Manifold ContDiff

noncomputable section

namespace SeibergWitten.Chambers

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x} {u u' : (x : M) → TangentSpace I x} {k : ℕ}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  (o : Manifold.Orientation I M)
  {t : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}

/-- Equal closed forms and equal restricted perturbations give equal positive chambers. -/
theorem positiveChamber_congr (hc : closedTwoForms he k = closedTwoForms he' k)
    (hP : restrictedPerturbations he u k = restrictedPerturbations he' u' k) :
    IsChamberInvariant.positiveChamber o he u k t =
      IsChamberInvariant.positiveChamber o he' u' k t := by
  unfold IsChamberInvariant.positiveChamber chamber chamber.SameComponent
  simp only [hc, hP]

/-- **The wall depends only on the orientation and the spin-c structure.** -/
theorem restrictedPerturbations_eq_of_homologous (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle I M))) (hu'0 : ∀ x, u' x ≠ 0)
    (h : SmoothEulerStructure.Homologous I u u') (k : ℕ) :
    restrictedPerturbations he u k = restrictedPerturbations he' u' k := by
  obtain ⟨g, hg, hg1, hgc⟩ := exists_conjugating_of_homologous he hu hu0 hu' hu'0 h
  exact (restrictedPerturbations_eq_of_conjugation ⟨hu, hu0⟩ hg hg1 hgc k).trans
    (restrictedPerturbations_eq_of_det_pos he he' hdet hu' hu'0 k)

/-- **The positive chamber depends only on the orientation and the spin-c structure.** -/
theorem positiveChamber_eq_of_homologous (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle I M))) (hu'0 : ∀ x, u' x ≠ 0)
    (h : SmoothEulerStructure.Homologous I u u') (k : ℕ) :
    IsChamberInvariant.positiveChamber o he u k t =
      IsChamberInvariant.positiveChamber o he' u' k t :=
  positiveChamber_congr o (closedTwoForms_eq_of_frames he he' k)
    (restrictedPerturbations_eq_of_homologous hdet hu hu0 hu' hu'0 h k)

/-- **The reduction of the invariance of the count in a chamber.**  If the counts of `(e, u, η)`
and `(e'', u, η'')` agree for the frames `e''` with positive definite matrix in `e` and the
suitable `η''` of the positive chamber, then the counts of the chamber agree for all frames of
the orientation and all homologous fields. -/
theorem exists_count_eq_of_mem_positiveChamber (hdet : ∀ x, 0 < (frameMatrix he e' x).det)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle I M))) (hu'0 : ∀ x, u' x ≠ 0)
    (huu' : SmoothEulerStructure.Homologous I u u')
    {η η' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSuitable he u k η)
    (hη' : IsSuitable he' u' k η')
    (hp' : η' ∈ IsChamberInvariant.positiveChamber o he' u' k t)
    (hcount : ∀ (e'' : Fin 3 → (x : M) → TangentSpace I x)
      (he'' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e'' univ)
      (η'' : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ x, (frameMatrix he e'' x).PosDef) → IsSuitable he'' u k η'' →
      η'' ∈ IsChamberInvariant.positiveChamber o he u k t →
      ∀ n n' : ℤ, IsMonopoleCount he u η n → IsMonopoleCount he'' u η'' n' → n = n') :
    ∃ n : ℤ, (∀ m : ℤ, IsMonopoleCount he u η m ↔ m = n) ∧
      ∀ m : ℤ, IsMonopoleCount he' u' η' m ↔ m = n := by
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨n, hn⟩ := hη.exists_isMonopoleCount_iff hE
  obtain ⟨n', hn'⟩ := hη'.exists_isMonopoleCount_iff hE
  refine ⟨n, hn, fun m => ?_⟩
  obtain ⟨e'', he'', hpos, horth, hdet''⟩ := exists_posDef_rotated_frame he he' hdet
  obtain ⟨h1, h2⟩ := isSuitable_and_isMonopoleCount_iff_of_homologous (he := he') hE hu hu0 hu'
    hu'0 huu' k η'
  obtain ⟨h3, h4⟩ :=
    isSuitable_and_isMonopoleCount_iff_of_rotation he' he'' horth hdet'' hu hu0 k η'
  have h := hcount e'' he'' η' hpos (h3.1 (h1.2 hη'))
    (by rwa [positiveChamber_eq_of_homologous o hdet hu hu0 hu' hu'0 huu' k]) n n'
    ((hn n).2 rfl) ((h4 n').1 ((h2 n').2 ((hn' n').2 rfl)))
  rw [hn' m, h]

/-- **The path of data in a chamber.** -/
theorem exists_pathData_of_mem_positiveChamber [ConnectedSpace M]
    (hb : bettiNumber 1 M = 1) (ht : ¬ IsOfFinAddOrder t)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hpos : ∀ x, (frameMatrix he e' x).PosDef)
    (hu' : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle I M))) (hu'0 : ∀ x, u' x ≠ 0)
    (hdir : direction he' u' = direction he u)
    {η₀ η₁ : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (h₀ : η₀ ∈ IsChamberInvariant.positiveChamber o he u k t)
    (h₁ : η₁ ∈ IsChamberInvariant.positiveChamber o he' u' k t) :
    ∃ P : PathData he u,
      (∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
        fun p : ℝ × M => frameMatrix he (P.frame p.1) p.2 i j) ∧
      (∀ s x, (frameMatrix he (P.frame s) x).PosDef) ∧
      (∀ s, P.pert s ∈ restrictedPerturbations (P.isFrame s) (P.field s) k) ∧
      P.frame 0 = e ∧ P.field 0 = u ∧ P.pert 0 = η₀ ∧
      P.frame 1 = e' ∧ P.field 1 = u' ∧ P.pert 1 = η₁ := by
  obtain ⟨L⟩ := nonempty_chamberLine he hb ht
  rw [← positiveChamber_congr o (closedTwoForms_eq_of_frames he he' k)
    (restrictedPerturbations_eq_of_direction_eq he he' hdir k).symm] at h₁
  obtain ⟨ζ, hζ, hpath⟩ := exists_perturbationPath_of_mem_positiveChamber hu hu0 L o ho h₀ h₁
  exact exists_pathData_of_perturbationPath finrank_euclideanSpace_fin he hu hu0 he' hpos hu' hu'0
    hdir ((mem_positiveChamber_iff hu hu0 L o ho).1 h₀).1
    ((mem_positiveChamber_iff hu hu0 L o ho).1 h₁).1 hζ hpath

end SeibergWitten.Chambers

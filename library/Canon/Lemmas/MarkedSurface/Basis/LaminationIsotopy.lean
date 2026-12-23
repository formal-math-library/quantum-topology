/-
Isotopic weighted collections of curves have the same bangle, band, bracelet and total weight.
-/
import Canon.Lemmas.MarkedSurface.Basis.Weight
import Canon.Lemmas.MarkedSurface.SkeinBasic
import Canon.Lemmas.MarkedSurface.IrreducibleDiagrams
import Canon.MarkedSurface.LaminationIsotopy

/-!
# Isotopic laminations label the same elements of the skein algebra

Let `μ` and `ν` be weighted collections of subsets of a marked surface `(S, M)` that are
isotopic: an isotopy `h` of the marked surface has `ν (h 1 '' C) = μ C` for every subset `C`.
Then `ν` is `μ` with every curve replaced by its image under the homeomorphism `h 1`
(`MarkedSurface.eq_equivMapDomain_of_forall_image`), the class of the image of a subset in
the skein algebra is the class of the subset (`MarkedSurface.SkeinAlgebra.mk_image_eq`), and the
image contains the same marked points.  Hence the bangles, the bands, the bracelets and the
total weights of `μ` and `ν` agree.
-/

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- The stage `h 1` of an isotopy of the marked surface maps the set of marked points onto
itself. -/
theorem image_marked_eq_of_forall_eq (g : S ≃ₜ S) (hg : ∀ x ∈ M, g x = x) : g '' M = M := by
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    rwa [hg m hm]
  · intro hx
    exact ⟨x, hx, hg x hx⟩

/-- The class in the skein algebra of the image of a subset under the last stage of an isotopy
of the marked surface is the class of the subset: both are curve diagrams and they are ambient
isotopic, or neither is a curve diagram and both classes vanish. -/
theorem SkeinAlgebra.mk_image_eq (h : unitInterval → S ≃ₜ S)
    (hc : Continuous (fun x : unitInterval × S => h x.1 x.2)) (h0 : h 0 = Homeomorph.refl S)
    (hM : ∀ t, ∀ x ∈ M, h t x = x) (C : Set S) :
    SkeinAlgebra.mk M (h 1 '' C) = SkeinAlgebra.mk M C := by
  have hM1 : h 1 '' M = M := image_marked_eq_of_forall_eq (h 1) (hM 1)
  have hM1' : (h 1).symm '' M = M := by
    conv_lhs => rw [← hM1]
    rw [← Set.image_comp]
    simp
  by_cases hC : IsCurveDiagram M C
  · have hC' : IsCurveDiagram M (h 1 '' C) := by
      have := hC.image (h 1)
      rwa [hM1] at this
    exact (SkeinAlgebra.mk_eq_of_ambientIsotopic hC hC' ⟨h, hc, h0, hM, rfl⟩).symm
  · have hC' : ¬ IsCurveDiagram M (h 1 '' C) := fun hC' => hC (by
      have := hC'.image (h 1).symm
      rw [hM1', ← Set.image_comp] at this
      simpa using this)
    rw [SkeinAlgebra.mk_of_not_isCurveDiagram hC, SkeinAlgebra.mk_of_not_isCurveDiagram hC']

/-- The image of a subset under the last stage of an isotopy of the marked surface contains the
same marked points. -/
theorem image_inter_marked_eq (h : unitInterval → S ≃ₜ S)
    (hc : Continuous (fun x : unitInterval × S => h x.1 x.2)) (h0 : h 0 = Homeomorph.refl S)
    (hM : ∀ t, ∀ x ∈ M, h t x = x) (C : Set S) : h 1 '' C ∩ M = C ∩ M :=
  (AmbientIsotopic.inter_marked_eq (M := M) (K := C) (K' := h 1 '' C) ⟨h, hc, h0, hM, rfl⟩).symm

/-- If `ν (g '' C) = μ C` for every subset `C`, for a homeomorphism `g`, then `ν` is `μ` with
every subset replaced by its image under `g`. -/
theorem eq_equivMapDomain_of_forall_image {μ ν : Set S →₀ ℕ} (g : S ≃ₜ S)
    (h : ∀ C : Set S, ν (g '' C) = μ C) :
    ν = Finsupp.equivMapDomain (Equiv.Set.congr g.toEquiv) μ := by
  ext D
  rw [Finsupp.equivMapDomain_apply]
  have hD : g '' ((Equiv.Set.congr g.toEquiv).symm D) = D :=
    (Equiv.Set.congr g.toEquiv).apply_symm_apply D
  rw [← h, hD]

namespace LaminationIsotopic

variable {μ ν : Set S →₀ ℕ}

/-- Isotopic weighted collections have the same bangle. -/
theorem bangle_eq (h : LaminationIsotopic M μ ν) : bangle M μ = bangle M ν := by
  obtain ⟨H, hc, h0, hM, hν⟩ := h
  rw [eq_equivMapDomain_of_forall_image (H 1) hν]
  unfold bangle
  rw [Finsupp.prod_equivMapDomain]
  refine Finsupp.prod_congr fun C _ => ?_
  change _ = SkeinAlgebra.mk M (H 1 '' C) ^ _
  rw [SkeinAlgebra.mk_image_eq H hc h0 hM]

/-- Isotopic weighted collections have the same band. -/
theorem band_eq (h : LaminationIsotopic M μ ν) : band M μ = band M ν := by
  obtain ⟨H, hc, h0, hM, hν⟩ := h
  rw [eq_equivMapDomain_of_forall_image (H 1) hν]
  unfold band
  rw [Finsupp.prod_equivMapDomain]
  refine Finsupp.prod_congr fun C _ => ?_
  change _ = if H 1 '' C ∩ M = ∅ then
      Polynomial.aeval (SkeinAlgebra.mk M (H 1 '' C)) (Polynomial.Chebyshev.S ℤ (μ C))
    else SkeinAlgebra.mk M (H 1 '' C) ^ μ C
  rw [SkeinAlgebra.mk_image_eq H hc h0 hM, image_inter_marked_eq H hc h0 hM]

/-- Isotopic weighted collections have the same bracelet. -/
theorem bracelet_eq (h : LaminationIsotopic M μ ν) : bracelet M μ = bracelet M ν := by
  obtain ⟨H, hc, h0, hM, hν⟩ := h
  rw [eq_equivMapDomain_of_forall_image (H 1) hν]
  unfold bracelet
  rw [Finsupp.prod_equivMapDomain]
  refine Finsupp.prod_congr fun C _ => ?_
  change _ = if H 1 '' C ∩ M = ∅ then
      Polynomial.aeval (SkeinAlgebra.mk M (H 1 '' C)) (Polynomial.Chebyshev.C ℤ (μ C))
    else SkeinAlgebra.mk M (H 1 '' C) ^ μ C
  rw [SkeinAlgebra.mk_image_eq H hc h0 hM, image_inter_marked_eq H hc h0 hM]

end LaminationIsotopic

end MarkedSurface

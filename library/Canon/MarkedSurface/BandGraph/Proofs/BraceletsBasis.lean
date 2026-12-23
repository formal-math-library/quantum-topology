/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.BandGraph.BraceletProducts
import Canon.MarkedSurface.BandGraph.Proofs.Laurent
import Canon.MarkedSurface.BandGraph.Proofs.Triangle
import Canon.MarkedSurface.BandGraph.Statements
import Canon.FurtherTheorems.SurfaceBases.Proofs

/-!
# The bracelets basis

The proof of `MarkedSurface.bracelets_basis`.

## Main results

* `MarkedSurface.bracelets_basis_proved`
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace MarkedSurface

open ClusterAlgebra Cluster FurtherTheorems.SurfaceBases

universe u v

/-- The vectors of a basis of a subalgebra lie in it, are independent and span it. -/
theorem mem_and_linearIndependent_and_span_eq {ι K F : Type*} [CommRing K] [CommRing F]
    [Algebra K F] {A : Subalgebra K F} {f : ι → F} {b : Module.Basis ι K A}
    (hb : ∀ i, (b i : F) = f i) :
    (∀ i, f i ∈ A) ∧ LinearIndependent K f ∧ Submodule.span K (range f) = A.toSubmodule := by
  obtain rfl : A.val ∘ b = f := funext hb
  refine ⟨fun i => (b i).2, b.linearIndependent.map' A.val.toLinearMap
    (LinearMap.ker_eq_bot.2 Subtype.val_injective), ?_⟩
  have h := Submodule.map_span A.val.toLinearMap (range b)
  rw [b.span_eq, Submodule.map_top] at h
  rw [range_comp]
  refine h.symm.trans ?_
  ext z
  simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- **The bracelets basis.**

Route: Musiker, Schiffler and Williams prove spanning and independence for bracelets as for
bangles, the elements of bracelets being Chebyshev polynomials of those of loops.  Here only the
last fact is used: a bracelet is a bangle plus smaller bangles, so the bracelets are a basis as
soon as the bangles are.  For the elements of the closed loops this is
`FurtherTheorems.SurfaceBases.exists_bases_and_mem_positiveLaurent_proved`, for the polynomials `T k`
of the elements of the loops it is `MarkedSurface.braceletElement_basis`.  The bangles are one by
`MarkedSurface.bangles_basis_at`, as in `MarkedSurface.bangles_basis_proved`: there the source's
skein relations are replaced by `MarkedSurface.Realisation.prod_mem_span_curveProduct`, its theorem
on g-vectors by `MarkedSurface.Realisation.linearIndependent_curveProduct`, and the change of
coefficients after Fomin and Zelevinsky by `MarkedSurface.bangles_basis_of_weights`.  So neither
Propp's lattice of perfect matchings nor D. Thurston's lemma on smoothings, which the theorem on
g-vectors rests on in the source, is needed; independence comes from Thurston's own theorem on the
skein algebra, `MarkedSurface.bangles_bands_bracelets_basis_proved`.  The theorem
of Fomin, Shapiro and Thurston that the cluster variables are labelled by the arcs is
`FurtherTheory.MarkedSurface.exists_correspondence`, the authors' earlier expansion over perfect
matchings `MarkedSurface.clusterVariable_eq_snakeGraph_sum_proved`, and the Laurent phenomenon is
read off from positivity (`MarkedSurface.clusterAlgebra_le_laurentRing`).  The disc
with three marked points, which the source leaves out, is one triangle
(`MarkedSurface.nonempty_realisation_of_triangle`), and its cluster algebra has no variables. -/
theorem bracelets_basis_proved {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S}
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hM : 2 ≤ M.card) {n : ℕ}
    (T : Fin n → Arc (𝓡∂ 2) M) (hT : Function.Injective T)
    (hTri : IsIdealTriangulation (Set.range T)) :
    (∀ hS : IsBordered o M, Nonempty (Realisation o T) ∧
      ∀ (R : Realisation o T) {m : ℕ} {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F]
        [Algebra (MonoidAlgebra ℤ P) F] (S₀ : SemifieldSeed P F (Fin n)) (gen : Fin m → P)
        (E : Matrix (Fin n ⊕ Fin m) (Fin n) ℤ), S₀.IsGeometricType gen E →
        ∀ hB₀ : S₀.B = R.matrix, (E.map (fun z : ℤ => (z : ℚ))).rank = n →
        let x := curveElement hS hbd hT hTri R hB₀
        let xC := fun C : CompatibleCollection (𝓡∂ 2) M =>
          (∏ᶠ γ : Arc (𝓡∂ 2) M, x (Sum.inl γ) ^ C (Sum.inl γ)) *
            ∏ᶠ (ℓ) (_ : C (Sum.inr ℓ) ≠ 0), Kauffman.quantumBracelet (x (Sum.inr ℓ)) (C (Sum.inr ℓ))
        S₀.clusterAlgebra ≤ S₀.laurentRing ∧
        (∃ φ, IsClusterArcCorrespondence T S₀ φ ∧ Function.Bijective fun z => (φ z).arc) ∧
        (∀ c, ∃! z, IsCurveElement R S₀ c z) ∧
          (∀ φ, IsClusterArcCorrespondence T S₀ φ → ∀ z, x (Sum.inl (φ z).arc) = z.1) ∧
          ∀ B ∈ ({xC, braceletProduct hS hbd hT hTri R hB₀} :
              Set (CompatibleCollection (𝓡∂ 2) M → F)),
            (∀ C, B C ∈ S₀.clusterAlgebra) ∧ LinearIndependent (MonoidAlgebra ℤ P) B ∧
              Submodule.span (MonoidAlgebra ℤ P) (Set.range B) = S₀.clusterAlgebra.toSubmodule) ∧
    (Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) → M.card = 3 →
      Nonempty (Realisation o T) ∧ IsEmpty (Arc (𝓡∂ 2) M) ∧ IsEmpty (EssentialLoop (𝓡∂ 2) M) ∧
      ∀ {P : Type u} [CoefficientSemifield P] {F : Type v} [Field F] [Algebra (MonoidAlgebra ℤ P) F]
        (S₀ : SemifieldSeed P F (Fin n)),
        let B := fun _ : CompatibleCollection (𝓡∂ 2) M => (1 : F)
        LinearIndependent (MonoidAlgebra ℤ P) B ∧
          Submodule.span (MonoidAlgebra ℤ P) (Set.range B) = S₀.clusterAlgebra.toSubmodule) := by
  refine ⟨fun hS => ?_, fun hd hM3 => ?_⟩
  · obtain ⟨hne, hbases⟩ := exists_bases_and_mem_positiveLaurent_proved.{u, v} hS hbd hM T hT hTri
    refine ⟨hne, fun R m P _ F _ _ S₀ gen E hE hB₀ hrank => ?_⟩
    obtain ⟨⟨b, hb⟩, ⟨b', hb'⟩, -⟩ := hbases R S₀ gen E hE hB₀ hrank
    obtain ⟨φ, hφ⟩ :=
      FurtherTheory.MarkedSurface.exists_isClusterArcCorrespondence hS ⟨R, hB₀.symm⟩
    refine ⟨clusterAlgebra_le_laurentRing hS hT hTri ⟨R, hB₀.symm⟩,
      ⟨φ, hφ, hφ.bijective_arc hbd⟩, existsUnique_isCurveElement hS hbd hT hTri R hB₀,
      (curveElement_spec hS hbd hT hTri R hB₀).1, ?_⟩
    rintro B (rfl | rfl)
    · obtain ⟨-, hind, hspan⟩ := mem_and_linearIndependent_and_span_eq hb
      simp only [← CompatibleCollection.braceletProd_one]
      exact braceletElement_basis _ _ _ (fun _ => rfl) hind hspan
    · exact mem_and_linearIndependent_and_span_eq hb'
  · have hA := isEmpty_arc_of_triangle o hd hbd hM3
    have hL := isEmpty_essentialLoop_of_disc hd hbd
    obtain rfl : n = 0 := Nat.eq_zero_of_not_pos fun h => hA.false (T ⟨0, h⟩)
    refine ⟨nonempty_realisation_of_triangle o hd hbd hM3 T, hA, hL, fun S₀ => ?_⟩
    have : Unique (CompatibleCollection (𝓡∂ 2) M) :=
      ⟨⟨0, by simp⟩, fun C => Subtype.ext (Finsupp.ext fun c => isEmptyElim c)⟩
    refine ⟨linearIndependent_iff.2 fun l hl => ?_, ?_⟩
    · rw [Finsupp.linearCombination_unique, Algebra.smul_def, mul_one,
        map_eq_zero_iff _ S₀.algebraicIndependent.algebraMap_injective] at hl
      exact Finsupp.ext fun c => by rw [Unique.eq_default c, hl, Finsupp.zero_apply]
    · have h : S₀.clusterVariables = ∅ := by simp [SemifieldSeed.clusterVariables]
      rw [SemifieldSeed.clusterAlgebra, h, Algebra.adjoin_empty, Algebra.toSubmodule_bot,
        range_const, Submodule.one_eq_span]

end MarkedSurface

end

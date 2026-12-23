/-
Kauffman's theorem for the 3-sphere reduced to Euclidean 3-space.
-/
import Canon.Lemmas.Skein.Kauffman.Free
import Canon.Lemmas.Skein.Kauffman.Transport
import Canon.Lemmas.Skein.SphereIsotopy
import Canon.Lemmas.Skein.SphereProjection

/-!
# Kauffman's theorem for the 3-sphere reduced to Euclidean 3-space

The 3-sphere minus a point is `ℝ³`, and framed links and their isotopies can be pushed off a
point.  Hence the two geometric inputs of Kauffman's theorem on the Kauffman skein module of the
3-sphere need only be proved in `ℝ³` with its standard orientation:

* the existence of the Kauffman polynomial of framed links, multiplied by `(a + a⁻¹) x⁻¹ - 1` when
  a trivial framed knot is added to a nonempty link
  (`Skein.exists_isKauffmanPolynomial_sphere_of_euclidean`);
* the fact that the class of the empty link spans the module modulo the relations removing a
  trivial component (`Skein.KauffmanLinkModule.mkQ_mem_span_empty_sphere_of_euclidean`).
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- **The Kauffman polynomial of framed links of the 3-sphere from that of `ℝ³`.**  If the framed
links of `ℝ³` with its standard orientation have a Kauffman polynomial which is multiplied by
`(a + a⁻¹) x⁻¹ - 1` when a trivial framed knot is added to a nonempty link, then so have the
framed links of the 3-sphere with any orientation. -/
theorem exists_isKauffmanPolynomial_sphere_of_euclidean {R : Type*} [CommRing R]
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (a x : Rˣ)
    (hK : ∃ F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → R,
      IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F ∧
        ∀ L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L ≠ ∅ →
          IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
            F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L) :
    ∃ F : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → R,
      IsKauffmanPolynomial o a x F ∧
        ∀ L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), L ≠ ∅ →
          IsTrivialUnion o L L' →
            F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ε, hε, hεo⟩ := exists_sign_preserves o
  exact (hasProjections_sphere hε hεo).exists_isKauffmanPolynomial a x
    (contMDiff_signedStereoInv ε) (signedStereoInv_injective hε) hεo finrank_euclideanSpace_fin
    (fun _ _ h => FramedLink.isotopic_of_isotopic_map_signedStereoInv hε hεo h) hK

/-- **Spanning by the empty link in the 3-sphere from `ℝ³`.**  If, modulo the relations removing
a trivial component, the class of every framed link of `ℝ³` is a multiple of the class of the
empty link, then the same holds in the 3-sphere with any orientation. -/
theorem KauffmanLinkModule.mkQ_mem_span_empty_sphere_of_euclidean {R : Type*} [CommRing R]
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (a x : Rˣ)
    (hSp : ∀ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      (trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x).mkQ
          (mk (Manifold.Orientation.euclidean 3) R a x L) ∈
        Submodule.span R {(trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x).mkQ
          (mk (Manifold.Orientation.euclidean 3) R a x ∅)})
    (L : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    (trivialComponentRelations o R a x).mkQ (mk o R a x L) ∈
      Submodule.span R {(trivialComponentRelations o R a x).mkQ (mk o R a x ∅)} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ε, hε, hεo⟩ := exists_sign_preserves o
  exact mkQ_mem_span_empty_of_map R a x (contMDiff_signedStereoInv ε)
    (signedStereoInv_injective hε) hεo
    (fun L' => (hasProjections_sphere hε hεo).exists_isotopic_map finrank_euclideanSpace_fin L')
    hSp L

end Skein

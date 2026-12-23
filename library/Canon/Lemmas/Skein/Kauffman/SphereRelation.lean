/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.TrivialUnionRelation
import Canon.Lemmas.Skein.Kauffman.Sphere

/-!
# The module of the skein and framing relations of the 3-sphere

The module of the 3-sphere defined by the Kauffman relation and the framing relation alone
(`Skein.KauffmanLinkModule`, before the trivial component is removed) is free of rank two, on the
classes of the empty link and of a trivial framed knot, over every commutative ring, at all units
`a`, `x` and for either orientation.  The relation `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` removing a
trivial component holds in it for every nonempty framed link `L`, so the submodule of all these
relations is spanned by the single element `T₁ - ((a + a⁻¹) x⁻¹ - 1) ∅`: dividing by it imposes the
value `T₁ = ((a + a⁻¹ - x) / x) ∅` of the trivial framed knot and nothing else.

Everything is carried over from `ℝ³` along the inverse of a stereographic projection: every
framed link of the sphere is isotopic to the image of one of `ℝ³`.

## Main results

* `Skein.KauffmanLinkModule.mk_mem_span_pair_sphere`: the empty link and a trivial framed knot
  span.
* `Skein.KauffmanLinkModule.mk_trivialUnion_of_nonempty_sphere`: the relation removing a trivial
  component from a nonempty framed link.
* `Skein.KauffmanLinkModule.trivialComponentRelations_eq_span_sphere`: the relations removing a
  trivial component are spanned by the one for the empty link.
* `Skein.KauffmanLinkModule.exists_basis_sphere`: freeness of rank two.
* `Skein.IsKauffmanPolynomial.eq_of_ne_empty_threeSphere`: uniqueness of the Kauffman polynomial
  of framed links on the nonempty links.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanLinkModule

variable (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  {R : Type*} [CommRing R] (a x : Rˣ)

/-- In the module of the skein and framing relations of the 3-sphere the classes of the empty link
and of some trivial framed knot span: the image of the flat annulus of `ℝ³` under the inverse of a
stereographic projection is such a knot. -/
theorem exists_isTrivialKnot_mem_span_pair_sphere :
    ∃ T : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsTrivialKnot o T ∧
      ∀ L : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        mk o R a x L ∈ Submodule.span R {mk o R a x ∅, mk o R a x T} := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ε, hε, hεo⟩ := exists_sign_preserves o
  have hj := contMDiff_signedStereoInv ε
  have hinj := signedStereoInv_injective hε
  obtain ⟨f, hf⟩ := exists_map R a x hj hinj hεo
  refine ⟨(KauffmanSphere.Unlink.annulusLink 1).map (signedStereoInv ε), ?_, fun L => ?_⟩
  · have h := KauffmanSphere.Unlink.isTrivialUnion_annulusLink 0
    rw [KauffmanSphere.Unlink.annulusLink_zero] at h
    refine isTrivialUnion_empty_iff.1 (h.of_image_union hj hinj hεo (U := ∅) (disjoint_empty _)
      ?_ ?_)
    · rw [FramedLink.coe_empty, FramedLink.coe_empty, Set.image_empty, Set.union_empty]
    · rw [FramedLink.coe_map hj hinj hεo, Set.union_empty]
  · obtain ⟨K, hK⟩ :=
      (hasProjections_sphere hε hεo).exists_isotopic_map finrank_euclideanSpace_fin L
    have h1 := Submodule.mem_map_of_mem (f := f) (KauffmanSphere.mk_mem_span_pair a x K)
    rw [Submodule.map_span, Set.image_pair, hf, hf, hf, FramedLink.map_empty] at h1
    rw [mk_eq_mk_of_isotopic o R a x hK]
    exact h1

variable {o}

/-- **The empty link and a trivial framed knot span** the module of the skein and framing relations
of the 3-sphere. -/
theorem mk_mem_span_pair_sphere {T : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hT : IsTrivialKnot o T) (L : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    mk o R a x L ∈ Submodule.span R {mk o R a x ∅, mk o R a x T} := by
  obtain ⟨T₀, hT₀, hspan⟩ := exists_isTrivialKnot_mem_span_pair_sphere o a x
  obtain ⟨F, hF, -⟩ := exists_isKauffmanPolynomial_sphere_of_euclidean o a x
    (KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x)
  rw [mk_eq_mk_of_isTrivialKnot hT₀ hF hT (hspan T)]
  exact hspan L

/-- **A trivial component beside a nonempty link is removed by the two relations.**  In the
module of the skein and framing relations of the 3-sphere the union of a nonempty framed link `L`
with a trivial framed knot is `((a + a⁻¹) x⁻¹ - 1)` times `L`. -/
theorem mk_trivialUnion_of_nonempty_sphere
    {L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : (L : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)).Nonempty)
    (h : IsTrivialUnion o L L') :
    mk o R a x L' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x L := by
  obtain ⟨T₀, hT₀, hspan⟩ := exists_isTrivialKnot_mem_span_pair_sphere o a x
  obtain ⟨F, hF, hloop⟩ := exists_isKauffmanPolynomial_sphere_of_euclidean o a x
    (KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x)
  exact mk_trivialUnion_of_mem_span_pair hT₀ hF hloop hspan hL h

/-- **The relations removing a trivial component are spanned by the one for the empty link.**  In
the module of the skein and framing relations of the 3-sphere the submodule of the relations
`L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` is spanned by the single element
`T - ((a + a⁻¹) x⁻¹ - 1) ∅`, for any trivial framed knot `T`. -/
theorem trivialComponentRelations_eq_span_sphere
    {T : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hT : IsTrivialKnot o T) :
    trivialComponentRelations o R a x =
      Submodule.span R {mk o R a x T -
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x ∅} := by
  obtain ⟨F, hF, hloop⟩ := exists_isKauffmanPolynomial_sphere_of_euclidean o a x
    (KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x)
  exact trivialComponentRelations_eq_span_of_mem_span_pair hT hF hloop
    (mk_mem_span_pair_sphere a x hT)

/-- **The module of the skein and framing relations of the 3-sphere is free of rank two**, on the
classes of the empty link and of a trivial framed knot, over every commutative ring and at all units
`a`, `x`. -/
theorem exists_basis_sphere
    {T : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hT : IsTrivialKnot o T) :
    ∃ b : Module.Basis (Fin 2) R (KauffmanLinkModule o R a x),
      b 0 = mk o R a x ∅ ∧ b 1 = mk o R a x T := by
  obtain ⟨F, hF, -⟩ := exists_isKauffmanPolynomial_sphere_of_euclidean o a x
    (KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x)
  exact exists_basis_of_mem_span_pair hT hF (mk_mem_span_pair_sphere a x hT)

variable {a x}

/-- **The Kauffman polynomial of framed links of the 3-sphere is unique on the nonempty links**,
over every commutative ring and at all units `a`, `x`. -/
theorem _root_.Skein.IsKauffmanPolynomial.eq_of_ne_empty_threeSphere
    {F F' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → R}
    (hF : IsKauffmanPolynomial o a x F) (hF' : IsKauffmanPolynomial o a x F')
    {L : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hL : L ≠ ∅) :
    F L = F' L := by
  obtain ⟨T₀, hT₀, hspan⟩ := exists_isTrivialKnot_mem_span_pair_sphere o a x
  exact hF.eq_of_mem_span_pair hF' hT₀ hL (hspan L)

end KauffmanLinkModule

end Skein

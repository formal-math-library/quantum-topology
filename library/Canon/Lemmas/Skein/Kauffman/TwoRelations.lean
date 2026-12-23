/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Kauffman.Basic
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.EmptyClass

/-!
# The module of the skein and framing relations

The module of the skein and framing relations is defined by the Kauffman relation
`L₊ + L₋ = x (L₀ + L∞)` and the framing relation `L⁽¹⁾ = a L`.  This file collects what follows
for this module, before any relation removing a trivial component is imposed, in a manifold where

* a trivial framed knot `T` and the empty link span the module, and
* there is a Kauffman polynomial `F` of framed links.

Then the module is free of rank two on the classes of `∅` and `T`, a nonempty framed link `L` is
`F(L)` times `T`, and, if a trivial component multiplies `F` by `(a + a⁻¹) x⁻¹ - 1` on nonempty
links, the relation `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` holds for every nonempty link, so that the
submodule of all these relations is spanned by the one for the empty link.

## Main results

* `Skein.KauffmanLinkModule.exists_linearMap_empty`: the coefficient of the empty link, a linear
  form on the module of the skein and framing relations of any manifold.
* `Skein.KauffmanLinkModule.exists_map`: the linear map induced by a smooth injective
  orientation-preserving map.
* `Skein.KauffmanLinkModule.mk_eq_smul_mk_of_mem_span_pair`,
  `Skein.KauffmanLinkModule.mk_trivialUnion_of_mem_span_pair`,
  `Skein.KauffmanLinkModule.trivialComponentRelations_eq_span_of_mem_span_pair`,
  `Skein.KauffmanLinkModule.exists_basis_of_mem_span_pair`: the consequences listed above.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein

namespace KauffmanLinkModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  (o : Manifold.Orientation I M) {o' : Manifold.Orientation I' M'}
  (R : Type*) [CommRing R] (a x : Rˣ)

/-! ### Linear forms and induced maps -/

/-- **The coefficient of the empty link.**  The module of the skein and framing relations of any
manifold has a linear form which is `1` on the class of the empty link and `0` on the class of every
nonempty framed link: the links of the two relations are all nonempty. -/
theorem exists_linearMap_empty [T2Space M] [IsManifold I ∞ M] :
    ∃ ε : KauffmanLinkModule o R a x →ₗ[R] R, ε (mk o R a x ∅) = 1 ∧
      ∀ L : FramedLink I M, L ≠ ∅ → ε (mk o R a x L) = 0 := by
  classical
  obtain ⟨ε, hε, -⟩ := existsUnique_linearMap o R a x
    (fun L : FramedLink I M => if L = ∅ then (1 : R) else 0)
    (fun L L' h => by simp only [h.eq_empty_iff])
    (fun Lp Lm L0 Li h => by
      obtain ⟨hp, hm, h0, hi⟩ := h.coe_nonempty
      rw [if_neg (FramedLink.ne_empty_of_coe_nonempty hp),
        if_neg (FramedLink.ne_empty_of_coe_nonempty hm),
        if_neg (FramedLink.ne_empty_of_coe_nonempty h0),
        if_neg (FramedLink.ne_empty_of_coe_nonempty hi), add_zero, smul_zero])
    (fun L L' h => by
      rw [if_neg (FramedLink.ne_empty_of_coe_nonempty h.coe_nonempty.1),
        if_neg (FramedLink.ne_empty_of_coe_nonempty h.coe_nonempty.2), smul_zero])
  exact ⟨ε, by rw [hε, if_pos rfl], fun L hL => by rw [hε, if_neg hL]⟩

variable {o}

/-- A smooth injective orientation-preserving map `j` induces a linear map between the modules of
the skein and framing relations, with `[L] ↦ [j(L)]`. -/
theorem exists_map [T2Space M'] {j : M → M'} (hj : ContMDiff I I' ∞ j) (hinj : Injective j)
    (ho : o.Preserves o' j) :
    ∃ f : KauffmanLinkModule o R a x →ₗ[R] KauffmanLinkModule o' R a x,
      ∀ L : FramedLink I M, f (mk o R a x L) = mk o' R a x (L.map j) := by
  obtain ⟨m, c, hc, hce⟩ := (∅ : FramedLink I' M').exists_bands
  have hce : (∅ : Set M') = bandSet c := hce
  have hdisj : Disjoint (range j) (bandSet c) := by
    rw [← hce]
    exact disjoint_empty _
  have hcoe : ∀ L : FramedLink I M,
      ((L.map j : FramedLink I' M') : Set M') = j '' (L : Set M) ∪ bandSet c := fun L => by
    rw [FramedLink.coe_map hj hinj ho, ← hce, Set.union_empty]
  obtain ⟨f, hf, -⟩ := existsUnique_linearMap o R a x
    (fun L : FramedLink I M => mk o' R a x (L.map j))
    (fun L L' h => mk_eq_mk_of_isotopic o' R a x (FramedLink.IsotopicB.map hj hinj ho h))
    (fun Lp Lm L0 Li h => mk_add_mk_eq o' R a x
      (h.image_union hj hinj ho hc hdisj (hcoe Lp) (hcoe Lm) (hcoe L0) (hcoe Li)))
    (fun L L' h => mk_eq_smul_mk o' R a x (h.image_union hj hinj ho hc hdisj (hcoe L) (hcoe L')))
  exact ⟨f, hf⟩

variable (o) {R} {a x}

/-- A Kauffman polynomial of framed links is a linear form on the module of the skein and framing
relations. -/
theorem exists_linearMap_of_isKauffmanPolynomial {F : FramedLink I M → R}
    (hF : IsKauffmanPolynomial o a x F) :
    ∃ Φ : KauffmanLinkModule o R a x →ₗ[R] R, ∀ L, Φ (mk o R a x L) = F L := by
  obtain ⟨hiso, -, htwist, hquad⟩ := hF
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_linearMap o R a x F hiso
    (fun Lp Lm L0 Li h => by rw [smul_eq_mul]; exact hquad Lp Lm L0 Li h)
    (fun L L' h => by rw [smul_eq_mul]; exact htwist L L' h)
  exact ⟨Φ, hΦ⟩

/-! ### When the empty link and a trivial framed knot span -/

variable {o} {T : FramedLink I M} {F : FramedLink I M → R}

/-- **A nonempty framed link is its Kauffman polynomial times the trivial framed knot.**  If, in
the module of the skein and framing relations, the class of the nonempty framed link `L` is a
combination of the classes of the empty link and of a trivial framed knot `T`, then it is `F(L)`
times the class of `T`, for every Kauffman polynomial `F` of framed links. -/
theorem mk_eq_smul_mk_of_mem_span_pair [T2Space M] [IsManifold I ∞ M] (hT : IsTrivialKnot o T)
    (hF : IsKauffmanPolynomial o a x F) {L : FramedLink I M} (hL : L ≠ ∅)
    (h : mk o R a x L ∈ Submodule.span R {mk o R a x ∅, mk o R a x T}) :
    mk o R a x L = F L • mk o R a x T := by
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 h
  obtain ⟨ε, hε0, hε⟩ := exists_linearMap_empty o R a x
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_of_isKauffmanPolynomial o hF
  have hT0 : T ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty (isTrivialUnion_empty_iff.2 hT).nonempty
  have hα : α = 0 := by
    have h1 := congrArg ε hαβ
    rw [map_add, map_smul, map_smul, hε0, hε _ hT0, hε _ hL, smul_zero, add_zero, smul_eq_mul,
      mul_one] at h1
    exact h1
  have hβ : β = F L := by
    have h1 := congrArg Φ hαβ
    rw [hα, zero_smul, zero_add, map_smul, hΦ, hΦ, hF.2.1 _ hT, smul_eq_mul, mul_one] at h1
    exact h1
  rw [← hαβ, hα, hβ, zero_smul, zero_add]

/-- If the class of a trivial framed knot `T'` is a combination of the classes of the empty link
and of a trivial framed knot `T`, and a Kauffman polynomial of framed links exists, then `T'` and
`T` have the same class in the module of the skein and framing relations. -/
theorem mk_eq_mk_of_isTrivialKnot [T2Space M] (hT : IsTrivialKnot o T)
    (hF : IsKauffmanPolynomial o a x F)
    {T' : FramedLink I M} (hT' : IsTrivialKnot o T')
    (h : mk o R a x T' ∈ Submodule.span R {mk o R a x ∅, mk o R a x T}) :
    mk o R a x T' = mk o R a x T := by
  rw [mk_eq_smul_mk_of_mem_span_pair hT hF
    (FramedLink.ne_empty_of_coe_nonempty (isTrivialUnion_empty_iff.2 hT').nonempty) h,
    hF.2.1 T' hT', one_smul]

/-- **Uniqueness of the Kauffman polynomial on a nonempty link.**  Two Kauffman polynomials of
framed links agree on every nonempty framed link whose class in the module of the skein and framing
relations is a combination of the classes of the empty link and of a trivial framed knot. -/
theorem _root_.Skein.IsKauffmanPolynomial.eq_of_mem_span_pair [T2Space M] [IsManifold I ∞ M]
    {F' : FramedLink I M → R}
    (hF : IsKauffmanPolynomial o a x F) (hF' : IsKauffmanPolynomial o a x F')
    (hT : IsTrivialKnot o T) {L : FramedLink I M} (hL : L ≠ ∅)
    (h : mk o R a x L ∈ Submodule.span R {mk o R a x ∅, mk o R a x T}) : F L = F' L := by
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_of_isKauffmanPolynomial o hF
  have h1 := congrArg Φ (mk_eq_smul_mk_of_mem_span_pair hT hF' hL h)
  rw [hΦ, map_smul, hΦ, hF.2.1 _ hT, smul_eq_mul, mul_one] at h1
  exact h1

/-- **A trivial component beside a nonempty link is removed by the two relations.**  Suppose
that the classes of the empty link and of a trivial framed knot span the module of the skein and
framing relations, and that a Kauffman polynomial of framed links is multiplied by
`(a + a⁻¹) x⁻¹ - 1` when a trivial framed knot is added to a nonempty link.  Then in the module of
the skein and framing relations the union of a nonempty framed link `L` with a trivial framed knot
is `((a + a⁻¹) x⁻¹ - 1)` times `L`. -/
theorem mk_trivialUnion_of_mem_span_pair [T2Space M] [IsManifold I ∞ M] (hT : IsTrivialKnot o T)
    (hF : IsKauffmanPolynomial o a x F)
    (hloop : ∀ L L' : FramedLink I M, L ≠ ∅ → IsTrivialUnion o L L' →
      F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L)
    (hspan : ∀ L : FramedLink I M,
      mk o R a x L ∈ Submodule.span R {mk o R a x ∅, mk o R a x T})
    {L L' : FramedLink I M} (hL : (L : Set M).Nonempty) (h : IsTrivialUnion o L L') :
    mk o R a x L' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x L := by
  have hL0 : L ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty hL
  rw [mk_eq_smul_mk_of_mem_span_pair hT hF (FramedLink.ne_empty_of_coe_nonempty h.nonempty)
      (hspan L'),
    mk_eq_smul_mk_of_mem_span_pair hT hF hL0 (hspan L), hloop L L' hL0 h, smul_smul]

/-- **The relations removing a trivial component are spanned by the one for the empty link.**
Under the hypotheses of `Skein.KauffmanLinkModule.mk_trivialUnion_of_mem_span_pair` the
submodule of the relations `L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` is spanned by the single element
`T - ((a + a⁻¹) x⁻¹ - 1) ∅`: the relations for the nonempty links hold already. -/
theorem trivialComponentRelations_eq_span_of_mem_span_pair [T2Space M] [IsManifold I ∞ M]
    (hT : IsTrivialKnot o T)
    (hF : IsKauffmanPolynomial o a x F)
    (hloop : ∀ L L' : FramedLink I M, L ≠ ∅ → IsTrivialUnion o L L' →
      F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L)
    (hspan : ∀ L : FramedLink I M,
      mk o R a x L ∈ Submodule.span R {mk o R a x ∅, mk o R a x T}) :
    trivialComponentRelations o R a x =
      Submodule.span R {mk o R a x T -
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x ∅} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro r ⟨L, L', h, rfl⟩
    rcases Set.eq_empty_or_nonempty (L : Set M) with h0 | h0
    · obtain rfl : L = ∅ := (FramedLink.eq_empty_iff L).2 h0
      rw [mk_eq_mk_of_isTrivialKnot hT hF (isTrivialUnion_empty_iff.1 h) (hspan L')]
      exact Submodule.mem_span_singleton_self _
    · rw [mk_trivialUnion_of_mem_span_pair hT hF hloop hspan h0 h, sub_self]
      exact Submodule.zero_mem _
  · rw [Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨∅, T, isTrivialUnion_empty_iff.2 hT, rfl⟩

/-- **Freeness of rank two.**  If the classes of the empty link and of a trivial framed knot `T`
span the module of the skein and framing relations, and a Kauffman polynomial of framed links
exists, then these two classes form a basis of the module. -/
theorem exists_basis_of_mem_span_pair [T2Space M] [IsManifold I ∞ M] (hT : IsTrivialKnot o T)
    (hF : IsKauffmanPolynomial o a x F)
    (hspan : ∀ L : FramedLink I M,
      mk o R a x L ∈ Submodule.span R {mk o R a x ∅, mk o R a x T}) :
    ∃ b : Module.Basis (Fin 2) R (KauffmanLinkModule o R a x),
      b 0 = mk o R a x ∅ ∧ b 1 = mk o R a x T := by
  obtain ⟨ε, hε0, hε⟩ := exists_linearMap_empty o R a x
  obtain ⟨Φ, hΦ⟩ := exists_linearMap_of_isKauffmanPolynomial o hF
  have hT0 : T ≠ ∅ := FramedLink.ne_empty_of_coe_nonempty (isTrivialUnion_empty_iff.2 hT).nonempty
  have hli : LinearIndependent R ![mk o R a x ∅, mk o R a x T] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ?_
    have hs : s = 0 := by
      have h1 := congrArg ε hst
      rw [map_add, map_smul, map_smul, hε0, hε _ hT0, smul_zero, add_zero, smul_eq_mul, mul_one,
        map_zero] at h1
      exact h1
    refine ⟨hs, ?_⟩
    have h1 := congrArg Φ hst
    rw [hs, zero_smul, zero_add, map_smul, hΦ, hF.2.1 _ hT, smul_eq_mul, mul_one, map_zero] at h1
    exact h1
  have hsp : ⊤ ≤ Submodule.span R (Set.range ![mk o R a x ∅, mk o R a x T]) := by
    rw [← span_range_mk_eq_top, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      Set.union_empty]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨L, rfl⟩
    exact hspan L
  refine ⟨Module.Basis.mk hli hsp, ?_, ?_⟩
  · rw [Module.Basis.mk_apply]
    rfl
  · rw [Module.Basis.mk_apply]
    rfl

end KauffmanLinkModule

end Skein

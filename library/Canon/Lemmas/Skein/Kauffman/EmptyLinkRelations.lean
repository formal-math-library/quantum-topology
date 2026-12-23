/-
The Kauffman skein module: the empty-link relation and the relations removing a trivial component.
-/
import Canon.Lemmas.Skein.Kauffman.SphereRelation

/-!
# The empty-link relation and the relations removing a trivial component

The Kauffman skein module is the module of the skein and framing relations divided by the
empty-link relations `(a + a⁻¹ - x) ∅ = x T₁`, one for each trivial framed knot `T₁`.  The lemmas
on `ℝ³` and on the 3-sphere are about the quotient of the same module by the relations
`L ⊔ T₁ = ((a + a⁻¹) x⁻¹ - 1) L` removing a trivial component from every framed link `L`.  This
file compares the two submodules and carries the results to the Kauffman skein module.

The empty-link relations always lie among the relations removing a trivial component, as the
multiples by `-x` of those for the empty link.  In `ℝ³` and in the 3-sphere the two submodules
coincide, because there the relations for the nonempty links hold already in the module of the
skein and framing relations.

## Main results

* `Skein.KauffmanLinkModule.emptyLinkRelations_le_trivialComponentRelations`: the inclusion.
* `Skein.KauffmanLinkModule.emptyLinkRelations_eq_trivialComponentRelations_euclidean`,
  `Skein.KauffmanLinkModule.emptyLinkRelations_eq_trivialComponentRelations_sphere`: equality in
  `ℝ³` and in the 3-sphere.
* `Skein.KauffmanLinkModule.emptyLinkRelations_eq_span_euclidean`,
  `Skein.KauffmanLinkModule.emptyLinkRelations_eq_span_sphere`: there the empty-link relations
  are spanned by the one of a single trivial framed knot.
* `Skein.KauffmanSkeinModule.trivialComponentRelations_eq_bot_iff`: the relations removing a
  trivial component hold in the Kauffman skein module exactly when the two submodules coincide.
* `Skein.KauffmanSkeinModule.kauffman_euclidean`, `Skein.KauffmanSkeinModule.kauffman_sphere`:
  Kauffman's theorem for `ℝ³` and for the 3-sphere, over every commutative ring.
-/

open Set Function Metric
open scoped Manifold ContDiff

noncomputable section

namespace Skein

namespace KauffmanLinkModule

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The generator of the empty-link relations for a framed link `T` is `-x` times the element
`[T] - ((a + a⁻¹) x⁻¹ - 1) [∅]`. -/
theorem emptyLink_eq_neg_smul [T2Space M] (T : FramedLink I M) :
    ((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o R a x ∅ - (x : R) • mk o R a x T =
      (-(x : R)) • (mk o R a x T -
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x ∅) := by
  have hx : (x : R) * ((x⁻¹ : Rˣ) : R) = 1 := Units.mul_inv x
  have h : (-(x : R)) * (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) =
      -((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) := by
    linear_combination (-((a : R) + ((a⁻¹ : Rˣ) : R))) * hx
  rw [smul_sub, smul_smul, h]
  module

/-- The element `[T] - ((a + a⁻¹) x⁻¹ - 1) [∅]` is `-x⁻¹` times the generator of the empty-link
relations for the framed link `T`. -/
theorem mk_sub_smul_mk_empty_eq_neg_inv_smul [T2Space M] (T : FramedLink I M) :
    mk o R a x T - (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x ∅ =
      (-((x⁻¹ : Rˣ) : R)) •
        (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o R a x ∅ - (x : R) • mk o R a x T) := by
  have hx : ((x⁻¹ : Rˣ) : R) * (x : R) = 1 := Units.inv_mul x
  rw [emptyLink_eq_neg_smul, smul_smul, neg_mul_neg, hx, one_smul]

/-- The empty-link relations lie among the relations removing a trivial component. -/
theorem emptyLinkRelations_le_trivialComponentRelations [T2Space M] :
    emptyLinkRelations o R a x ≤ trivialComponentRelations o R a x := by
  refine Submodule.span_le.2 ?_
  rintro r ⟨T, hT, rfl⟩
  rw [SetLike.mem_coe, emptyLink_eq_neg_smul]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨∅, T, isTrivialUnion_empty_iff.2 hT, rfl⟩)

/-- The relation removing a trivial framed knot from the empty link lies among the empty-link
relations. -/
theorem mk_sub_smul_mk_empty_mem_emptyLinkRelations [T2Space M] {T : FramedLink I M}
    (hT : IsTrivialKnot o T) :
    mk o R a x T - (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x ∅ ∈
      emptyLinkRelations o R a x := by
  rw [mk_sub_smul_mk_empty_eq_neg_inv_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨T, hT, rfl⟩)

variable {o R a x}

/-- If the relations removing a trivial component are spanned by the one which removes a trivial
framed knot from the empty link, then they are the empty-link relations. -/
theorem emptyLinkRelations_eq_of_eq_span [T2Space M] {T : FramedLink I M} (hT : IsTrivialKnot o T)
    (h : trivialComponentRelations o R a x =
      Submodule.span R {mk o R a x T -
        (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • mk o R a x ∅}) :
    emptyLinkRelations o R a x = trivialComponentRelations o R a x := by
  refine le_antisymm (emptyLinkRelations_le_trivialComponentRelations o R a x) ?_
  rw [h, Submodule.span_le, Set.singleton_subset_iff]
  exact mk_sub_smul_mk_empty_mem_emptyLinkRelations o R a x hT

/-- If all trivial framed knots have the class of the trivial framed knot `T` in the module of
the skein and framing relations, then the empty-link relations are spanned by the one of `T`. -/
theorem emptyLinkRelations_eq_span_of_forall_mk_eq [T2Space M] {T : FramedLink I M}
    (hT : IsTrivialKnot o T)
    (h : ∀ T' : FramedLink I M, IsTrivialKnot o T' → mk o R a x T' = mk o R a x T) :
    emptyLinkRelations o R a x =
      Submodule.span R {((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o R a x ∅ -
        (x : R) • mk o R a x T} := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro r ⟨T', hT', rfl⟩
    rw [h T' hT']
    exact Submodule.mem_span_singleton_self _
  · rw [Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨T, hT, rfl⟩

end General

variable {R : Type*} [CommRing R] (a x : Rˣ)

/-- **In `ℝ³` the empty-link relations are spanned by the one of a single trivial framed knot**,
whichever it is, over every commutative ring and at all units `a`, `x`. -/
theorem emptyLinkRelations_eq_span_euclidean {T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hT : IsTrivialKnot (Manifold.Orientation.euclidean 3) T) :
    emptyLinkRelations (Manifold.Orientation.euclidean 3) R a x =
      Submodule.span R
        {((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk (Manifold.Orientation.euclidean 3) R a x ∅ -
          (x : R) • mk (Manifold.Orientation.euclidean 3) R a x T} :=
  emptyLinkRelations_eq_span_of_forall_mk_eq hT fun T' hT' => by
    rw [KauffmanSphere.mk_eq_mk_annulusLink_one_of_isTrivialKnot a x hT',
      KauffmanSphere.mk_eq_mk_annulusLink_one_of_isTrivialKnot a x hT]

/-- **In the 3-sphere the empty-link relations are spanned by the one of a single trivial framed
knot**, whichever it is, for every orientation, over every commutative ring and at all units
`a`, `x`. -/
theorem emptyLinkRelations_eq_span_sphere
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {T : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hT : IsTrivialKnot o T) :
    emptyLinkRelations o R a x =
      Submodule.span R {((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) • mk o R a x ∅ -
        (x : R) • mk o R a x T} := by
  obtain ⟨F, hF, -⟩ := exists_isKauffmanPolynomial_sphere_of_euclidean o a x
    (KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x)
  exact emptyLinkRelations_eq_span_of_forall_mk_eq hT fun T' hT' =>
    mk_eq_mk_of_isTrivialKnot hT hF hT' (mk_mem_span_pair_sphere a x hT T')

/-- **In `ℝ³` the empty-link relations are all the relations removing a trivial component**, over
every commutative ring and at all units `a`, `x`. -/
theorem emptyLinkRelations_eq_trivialComponentRelations_euclidean :
    emptyLinkRelations (Manifold.Orientation.euclidean 3) R a x =
      trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x :=
  emptyLinkRelations_eq_of_eq_span KauffmanSphere.isTrivialKnot_annulusLink_one
    (KauffmanSphere.trivialComponentRelations_eq_span a x)

/-- **In the 3-sphere the empty-link relations are all the relations removing a trivial
component**, for every orientation, over every commutative ring and at all units `a`, `x`. -/
theorem emptyLinkRelations_eq_trivialComponentRelations_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    emptyLinkRelations o R a x = trivialComponentRelations o R a x := by
  obtain ⟨T, hT, -⟩ := exists_isTrivialKnot_mem_span_pair_sphere (R := R) o a x
  exact emptyLinkRelations_eq_of_eq_span hT (trivialComponentRelations_eq_span_sphere a x hT)

end KauffmanLinkModule

namespace KauffmanSkeinModule

open kauffmanSkeinModule (toReduced)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (o : Manifold.Orientation I M) (R : Type*) [CommRing R] (a x : Rˣ)

/-- The relations removing a trivial component in the Kauffman skein module are the image of
those in the module of the skein and framing relations. -/
theorem trivialComponentRelations_eq_map [T2Space M] :
    trivialComponentRelations o R a x =
      (KauffmanLinkModule.trivialComponentRelations o R a x).map
        (KauffmanLinkModule.emptyLinkRelations o R a x).mkQ := by
  unfold KauffmanSkeinModule.trivialComponentRelations
    KauffmanLinkModule.trivialComponentRelations
  rw [Submodule.map_span]
  congr 1
  ext r
  constructor
  · rintro ⟨L, L', h, rfl⟩
    exact ⟨_, ⟨L, L', h, rfl⟩, by rw [map_sub, map_smul]; rfl⟩
  · rintro ⟨_, ⟨L, L', h, rfl⟩, rfl⟩
    exact ⟨L, L', h, by rw [map_sub, map_smul]; rfl⟩

/-- **When a trivial component can be removed.**  The relations removing a trivial component hold
in the Kauffman skein module exactly when, in the module of the skein and framing relations,
they lie among the empty-link relations. -/
theorem trivialComponentRelations_eq_bot_iff [T2Space M] :
    trivialComponentRelations o R a x = ⊥ ↔
      KauffmanLinkModule.trivialComponentRelations o R a x ≤
        KauffmanLinkModule.emptyLinkRelations o R a x := by
  rw [trivialComponentRelations_eq_map]
  exact LinearMap.le_ker_iff_map.symm.trans (by rw [Submodule.ker_mkQ])

/-- The relation removing a trivial component in the Kauffman skein module, where the relations
removing a trivial component vanish: `[L ⊔ T₁] = ((a + a⁻¹) x⁻¹ - 1) [L]`. -/
theorem toReduced_of_isTrivialUnion [T2Space M] (h0 : trivialComponentRelations o R a x = ⊥)
    {L L' : FramedLink I M} (h : IsTrivialUnion o L L') :
    toReduced o R a x L' =
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • toReduced o R a x L := by
  have h1 : toReduced o R a x L' -
      (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) • toReduced o R a x L ∈
      trivialComponentRelations o R a x := Submodule.subset_span ⟨L, L', h, rfl⟩
  rw [h0, Submodule.mem_bot, sub_eq_zero] at h1
  exact h1

variable {o R a x}

/-- **The algebraic half of Kauffman's theorem, for the Kauffman skein module.**  Let `F` be a
Kauffman polynomial of framed links of `M` which is multiplied by `(a + a⁻¹) x⁻¹ - 1` when a
trivial framed knot is added to a nonempty link; suppose that modulo the relations removing a
trivial component every class is a multiple of the class of the empty link, and that these
relations are the empty-link relations.  Then the Kauffman skein module is free of rank one on
the class of the empty link, the class of a trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times it,
and the class of a nonempty framed link `L` is `F L` times the class of a trivial framed knot. -/
theorem free_of_isKauffmanPolynomial [T2Space M] {F : FramedLink I M → R}
    (hF : IsKauffmanPolynomial o a x F)
    (hFtriv : ∀ L L' : FramedLink I M, L ≠ ∅ → IsTrivialUnion o L L' →
      F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L)
    (hspan : ∀ L : FramedLink I M,
      (KauffmanLinkModule.trivialComponentRelations o R a x).mkQ
          (KauffmanLinkModule.mk o R a x L) ∈
        Submodule.span R {(KauffmanLinkModule.trivialComponentRelations o R a x).mkQ
          (KauffmanLinkModule.mk o R a x ∅)})
    (hS : KauffmanLinkModule.emptyLinkRelations o R a x =
      KauffmanLinkModule.trivialComponentRelations o R a x) :
    (∃ b : Module.Basis (Fin 1) R (KauffmanSkeinModule o R a x), b 0 = toReduced o R a x ∅) ∧
    (∀ T : FramedLink I M, IsTrivialKnot o T →
      toReduced o R a x T =
        (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) • toReduced o R a x ∅) ∧
    ∀ L T : FramedLink I M, L ≠ ∅ → IsTrivialKnot o T →
      toReduced o R a x L = F L • toReduced o R a x T := by
  have h := KauffmanLinkModule.free_of_isKauffmanPolynomial o a x F hF hFtriv hspan
  rw [← hS] at h
  exact h

end General

variable {R : Type*} [CommRing R] (a x : Rˣ)

/-- **In `ℝ³` a trivial component can be removed from every framed link**: the relations
removing a trivial component vanish in the Kauffman skein module of `ℝ³`, over every commutative
ring and at all units `a`, `x`. -/
theorem trivialComponentRelations_eq_bot_euclidean :
    trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x = ⊥ :=
  (trivialComponentRelations_eq_bot_iff _ R a x).2
    (KauffmanLinkModule.emptyLinkRelations_eq_trivialComponentRelations_euclidean a x).ge

/-- **In the 3-sphere a trivial component can be removed from every framed link**: the relations
removing a trivial component vanish in the Kauffman skein module of the 3-sphere, for every
orientation, over every commutative ring and at all units `a`, `x`. -/
theorem trivialComponentRelations_eq_bot_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    trivialComponentRelations o R a x = ⊥ :=
  (trivialComponentRelations_eq_bot_iff o R a x).2
    (KauffmanLinkModule.emptyLinkRelations_eq_trivialComponentRelations_sphere a x o).ge

/-- **Kauffman's theorem for `ℝ³`**, over every commutative ring and at all units `a`, `x`.  In
the Kauffman skein module of `ℝ³` a trivial component can be removed from every framed link; the
module is free of rank one on the class of the empty link; the class of a trivial framed knot is
`(a + a⁻¹ - x) x⁻¹` times that class; and there is a Kauffman polynomial `F` of framed links,
multiplied by `(a + a⁻¹) x⁻¹ - 1` when a trivial framed knot is added to a nonempty link, such
that the class of every nonempty framed link `L` is `F L` times the class of a trivial framed
knot. -/
theorem kauffman_euclidean :
    trivialComponentRelations (Manifold.Orientation.euclidean 3) R a x = ⊥ ∧
    (∃ b : Module.Basis (Fin 1) R (KauffmanSkeinModule (Manifold.Orientation.euclidean 3) R a x),
      b 0 = toReduced (Manifold.Orientation.euclidean 3) R a x ∅) ∧
    (∀ T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      IsTrivialKnot (Manifold.Orientation.euclidean 3) T →
        toReduced (Manifold.Orientation.euclidean 3) R a x T =
          (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) •
            toReduced (Manifold.Orientation.euclidean 3) R a x ∅) ∧
    ∃ F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) → R,
      IsKauffmanPolynomial (Manifold.Orientation.euclidean 3) a x F ∧
      (∀ L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L ≠ ∅ →
        IsTrivialUnion (Manifold.Orientation.euclidean 3) L L' →
          F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L) ∧
      ∀ L T : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)), L ≠ ∅ →
        IsTrivialKnot (Manifold.Orientation.euclidean 3) T →
          toReduced (Manifold.Orientation.euclidean 3) R a x L =
            F L • toReduced (Manifold.Orientation.euclidean 3) R a x T := by
  obtain ⟨F, hF, hFtriv⟩ := KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x
  obtain ⟨h1, h2, h3⟩ := free_of_isKauffmanPolynomial hF hFtriv
    (KauffmanSphere.mkQ_mem_span_empty_euclidean a x)
    (KauffmanLinkModule.emptyLinkRelations_eq_trivialComponentRelations_euclidean a x)
  exact ⟨trivialComponentRelations_eq_bot_euclidean a x, h1, h2, F, hF, hFtriv, h3⟩

/-- **Kauffman's theorem for the 3-sphere**, for every orientation, over every commutative ring
and at all units `a`, `x`.  In the Kauffman skein module of the 3-sphere a trivial component can
be removed from every framed link; the module is free of rank one on the class of the empty
link; the class of a trivial framed knot is `(a + a⁻¹ - x) x⁻¹` times that class; and there is a
Kauffman polynomial `F` of framed links, multiplied by `(a + a⁻¹) x⁻¹ - 1` when a trivial framed
knot is added to a nonempty link, such that the class of every nonempty framed link `L` is `F L`
times the class of a trivial framed knot. -/
theorem kauffman_sphere
    (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    trivialComponentRelations o R a x = ⊥ ∧
    (∃ b : Module.Basis (Fin 1) R (KauffmanSkeinModule o R a x), b 0 = toReduced o R a x ∅) ∧
    (∀ T : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), IsTrivialKnot o T →
      toReduced o R a x T =
        (((a : R) + ((a⁻¹ : Rˣ) : R) - (x : R)) * ((x⁻¹ : Rˣ) : R)) • toReduced o R a x ∅) ∧
    ∃ F : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → R,
      IsKauffmanPolynomial o a x F ∧
      (∀ L L' : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), L ≠ ∅ →
        IsTrivialUnion o L L' →
          F L' = (((a : R) + ((a⁻¹ : Rˣ) : R)) * ((x⁻¹ : Rˣ) : R) - 1) * F L) ∧
      ∀ L T : FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), L ≠ ∅ →
        IsTrivialKnot o T → toReduced o R a x L = F L • toReduced o R a x T := by
  obtain ⟨F, hF, hFtriv⟩ := exists_isKauffmanPolynomial_sphere_of_euclidean o a x
    (KauffmanSphere.exists_isKauffmanPolynomial_euclidean a x)
  obtain ⟨h1, h2, h3⟩ := free_of_isKauffmanPolynomial hF hFtriv
    (KauffmanLinkModule.mkQ_mem_span_empty_sphere_of_euclidean o a x
      (KauffmanSphere.mkQ_mem_span_empty_euclidean a x))
    (KauffmanLinkModule.emptyLinkRelations_eq_trivialComponentRelations_sphere a x o)
  exact ⟨trivialComponentRelations_eq_bot_sphere a x o, h1, h2, F, hF, hFtriv, h3⟩

end KauffmanSkeinModule

end Skein

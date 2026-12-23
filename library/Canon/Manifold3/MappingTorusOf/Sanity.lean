/-
Tests for the mapping torus of a diffeomorphism as a relation.
-/
import Canon.Manifold3.MappingTorusOf
import Canon.Manifold3.MappingTorusQuotient.Sanity
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for `Manifold3.IsMappingTorusOf`

* Link with `Manifold3.IsMappingTorusQuotient`, and the form of the source: the mapping tori of
  `f` are the targets of the surjective local diffeomorphisms of `S × ℝ` whose fibres are the
  orbits of the integers, and they are the manifolds diffeomorphic to the quotient space
  with the smooth structure pushed forward from `S × ℝ`.  The powers of `f` that occur are its
  iterates and the iterates of its inverse.
* Properties: uniqueness up to diffeomorphism, invariance under diffeomorphisms, dimension
  (three for a surface), compactness, connectedness and the Hausdorff property, the inverse and
  the conjugates of the diffeomorphism, and the fundamental group: a mapping torus of a
  path-connected manifold is not simply connected.
* Examples: `S × Circle` for the identity, the three-torus, the quotient of `S × Circle` by a
  free involution, torus bundles of integer matrices of determinant one, the mapping torus of
  an orientation-preserving diffeomorphism of a compact oriented surface as a compact
  three-manifold, and the real line for the shift of the integers.
* Non-examples: Euclidean three-space for any diffeomorphism of a path-connected manifold; the
  line and the circle for the identity of the integers; the disjoint union of circles
  `ℤ × Circle` for the shift of the integers.
* Link with the oriented relation `Manifold3.IsMappingTorus`.
-/

namespace Manifold3

open scoped Manifold ContDiff Topology
open Module

section Properties

variable {E₂ H₂ E H E' H' : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {f : S ≃ₘ^∞⟮J, J⟯ S}

/-- Link. The manifold `M` is the mapping torus of `f` exactly when some map `S × ℝ → M` is a
projection onto the mapping torus of `f` in the sense of `Manifold3.IsMappingTorusQuotient`. -/
theorem isMappingTorusOf_iff_exists_isMappingTorusQuotient :
    IsMappingTorusOf I f M ↔ ∃ q : S × ℝ → M, IsMappingTorusQuotient I f q :=
  Iff.rfl

omit [IsManifold J ∞ S] in
/-- Value, the powers of the diffeomorphism. The power of `f` with exponent a natural number `n`
is the `n`-fold iterate of `f`, the power with exponent `-n` is the `n`-fold iterate of the
inverse of `f`, and the power with exponent zero is the identity. -/
theorem zpow_toHomeomorph_apply (f : S ≃ₘ^∞⟮J, J⟯ S) (n : ℕ) (x : S) :
    (f.toHomeomorph ^ (n : ℤ)) x = f^[n] x ∧ (f.toHomeomorph ^ (-(n : ℤ))) x = f.symm^[n] x ∧
      (f.toHomeomorph ^ (0 : ℤ)) x = x := by
  refine ⟨?_, ?_, by simp⟩
  · induction n generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, zpow_add_one, Function.iterate_succ_apply]
      exact ih (f x)
  · induction n generalizing x with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, neg_add, zpow_add, zpow_neg_one, Function.iterate_succ_apply]
      exact ih (f.symm x)

/-- Property, the form of the source. The manifold `M` is the mapping torus of `f` exactly when
it is the quotient of `S × ℝ` by the integers, the integer `n` sending `(x, t)` to
`(f ^ n x, t + n)`: some surjective local diffeomorphism `S × ℝ → M` sends two points to the
same point exactly when an integer carries the first to the second. -/
theorem isMappingTorusOf_iff_exists_fibres :
    IsMappingTorusOf I f M ↔ ∃ q : S × ℝ → M, IsLocalDiffeomorph (J.prod 𝓘(ℝ, ℝ)) I ∞ q ∧
      Function.Surjective q ∧ ∀ (x y : S) (t s : ℝ),
        q (x, t) = q (y, s) ↔ ∃ n : ℤ, y = (f.toHomeomorph ^ n) x ∧ s = t + n := by
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨hs, hfib⟩ := isMappingTorusQuotient_surjective_and_apply_eq_iff hq
    exact ⟨q, hq.2, hs, fun x y t s => (hfib (x, t) (y, s)).trans
      (exists_congr fun n => Prod.ext_iff)⟩
  · rintro ⟨q, hq, hs, hfib⟩
    exact ⟨q, isMappingTorusQuotient_iff_fibres.2 ⟨⟨hq.contMDiff.continuous, hq.isOpenMap, hs,
      fun a b => (hfib a.1 b.1 a.2 b.2).trans (exists_congr fun n =>
        ⟨fun h => Prod.ext h.1 h.2, fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩)⟩, hq⟩⟩

/-- Example, existence. Every diffeomorphism `f` of a manifold `S` has a mapping torus: the
quotient space of `S × ℝ` by the action of the integers, with the smooth structure pushed
forward from `S × ℝ`. -/
theorem isMappingTorusOf_quotient (f : S ≃ₘ^∞⟮J, J⟯ S) :
    IsMappingTorusOf (J.prod 𝓘(ℝ, ℝ)) f (MappingTorusB f.toHomeomorph) :=
  ⟨_, isMappingTorusQuotient_mk f⟩

/-- Property, uniqueness. Two mapping tori of the same diffeomorphism are diffeomorphic. -/
theorem IsMappingTorusOf.nonempty_diffeomorph (h : IsMappingTorusOf I f M)
    (h' : IsMappingTorusOf I' f M') : Nonempty (M ≃ₘ^∞⟮I, I'⟯ M') := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨q', hq'⟩ := h'
  obtain ⟨d, -⟩ := isMappingTorusQuotient_exists_diffeomorph hq hq'
  exact ⟨d⟩

/-- Property. A manifold diffeomorphic to a mapping torus of `f` is a mapping torus of `f`. -/
theorem IsMappingTorusOf.of_diffeomorph (h : IsMappingTorusOf I f M) (d : M ≃ₘ^∞⟮I, I'⟯ M') :
    IsMappingTorusOf I' f M' := by
  obtain ⟨q, hq⟩ := h
  exact ⟨_, isMappingTorusQuotient_comp_diffeomorph hq d⟩

/-- Property, the form of the source. The mapping tori of `f` are exactly the manifolds
diffeomorphic to the quotient space of `S × ℝ` by the action of the integers, with the smooth
structure pushed forward from `S × ℝ`. -/
theorem isMappingTorusOf_iff_nonempty_diffeomorph :
    IsMappingTorusOf I f M ↔
      Nonempty (MappingTorusB f.toHomeomorph ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), I⟯ M) :=
  ⟨fun h => (isMappingTorusOf_quotient f).nonempty_diffeomorph h,
    fun ⟨d⟩ => (isMappingTorusOf_quotient f).of_diffeomorph d⟩

/-- Property, dimension. The mapping torus of a diffeomorphism of a manifold of dimension `n`
has dimension `n + 1`. -/
theorem IsMappingTorusOf.finrank_eq [FiniteDimensional ℝ E₂] [Nonempty S]
    (h : IsMappingTorusOf I f M) : finrank ℝ E = finrank ℝ E₂ + 1 := by
  obtain ⟨q, hq⟩ := h
  exact isMappingTorusQuotient_finrank_eq hq

/-- Property, the case of the source. The mapping torus of a diffeomorphism of a surface is a
three-manifold. -/
theorem IsMappingTorusOf.finrank_eq_three [FiniteDimensional ℝ E₂] [Nonempty S]
    (h : IsMappingTorusOf I f M) (hS : finrank ℝ E₂ = 2) : finrank ℝ E = 3 := by
  rw [h.finrank_eq, hS]

/-- Property. The mapping torus of a diffeomorphism of a compact connected Hausdorff manifold is
compact, connected and Hausdorff: that of a diffeomorphism of a closed surface is a closed
three-manifold. -/
theorem IsMappingTorusOf.compactSpace_connectedSpace_t2Space [CompactSpace S]
    [ConnectedSpace S] [T2Space S] (h : IsMappingTorusOf I f M) :
    CompactSpace M ∧ ConnectedSpace M ∧ T2Space M := by
  obtain ⟨q, hq⟩ := h
  exact isMappingTorusQuotient_compactSpace_connectedSpace_t2Space hq

/-- Property. A diffeomorphism and its inverse have the same mapping tori: the relation does
not see the direction in which the two ends of the cylinder `S × [0, 1]` are glued. -/
theorem isMappingTorusOf_symm_iff : IsMappingTorusOf I f.symm M ↔ IsMappingTorusOf I f M := by
  constructor
  · rintro ⟨q, hq⟩
    have h := isMappingTorusQuotient_symm hq
    have hf : f.symm.symm = f := Diffeomorph.ext fun _ => rfl
    rw [hf] at h
    exact ⟨_, h⟩
  · rintro ⟨q, hq⟩
    exact ⟨_, isMappingTorusQuotient_symm hq⟩

/-- Property. The mapping torus depends only on the conjugacy class of the diffeomorphism: a
mapping torus of `f` is a mapping torus of `g ∘ f ∘ g⁻¹`. -/
theorem IsMappingTorusOf.conj (h : IsMappingTorusOf I f M) (g : S ≃ₘ^∞⟮J, J⟯ S) :
    IsMappingTorusOf I ((g.symm.trans f).trans g) M := by
  obtain ⟨q, hq⟩ := h
  let ρ : (S × ℝ) ≃ₘ^∞⟮J.prod 𝓘(ℝ, ℝ), J.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    g.symm.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have hρ : (fun a : S × ℝ => q (g.toHomeomorph.symm a.1, a.2)) = q ∘ ρ := rfl
  have hg : ((g.symm.trans f).trans g).toHomeomorph =
      g.toHomeomorph * f.toHomeomorph * g.toHomeomorph⁻¹ := Homeomorph.ext fun _ => rfl
  refine ⟨fun a => q (g.toHomeomorph.symm a.1, a.2), ?_, ?_⟩
  · rw [hg]
    exact MappingTorusB.isPresentation_iff_exists_homeomorph.1
      ((isMappingTorusQuotient_isPresentation hq).conj g.toHomeomorph)
  · rw [hρ]
    exact fun a => IsLocalDiffeomorphAt.comp (K := I) (P := M) (ρ.isLocalDiffeomorph a)
      (hq.2 (ρ a))

/-- Property, the fundamental group. A mapping torus of a path-connected manifold is not simply
connected: its fundamental group maps onto the integers. -/
theorem IsMappingTorusOf.not_simplyConnectedSpace [PathConnectedSpace S]
    (h : IsMappingTorusOf I f M) : ¬ SimplyConnectedSpace M := by
  obtain ⟨q, hq⟩ := h
  exact (isMappingTorusQuotient_isPresentation hq).not_simplyConnectedSpace

/-- Non-example. Euclidean three-space is not the mapping torus of any diffeomorphism of a
path-connected manifold, in particular of a connected surface. -/
theorem not_isMappingTorusOf_euclideanSpace [PathConnectedSpace S] (f : S ≃ₘ^∞⟮J, J⟯ S) :
    ¬ IsMappingTorusOf (𝓡 3) f (EuclideanSpace ℝ (Fin 3)) := fun h =>
  h.not_simplyConnectedSpace inferInstance

/-- Example. The mapping tori of the identity of `S` are the manifolds diffeomorphic to
`S × Circle`. -/
theorem isMappingTorusOf_refl_iff :
    IsMappingTorusOf I (Diffeomorph.refl J S ∞) M ↔
      Nonempty ((S × Circle) ≃ₘ^∞⟮J.prod (𝓡 1), I⟯ M) :=
  exists_isMappingTorusQuotient_refl_iff

/-- Example, the quotient by a free involution. Let `τ` be a diffeomorphism of `S` with
`τ ∘ τ = id`, and let `π : S × Circle → M` present `M` as the quotient of `S × Circle` by the
involution `(m, z) ↦ (τ m, -z)`: a surjective local diffeomorphism whose fibres are its orbits.
Then `M` is the mapping torus of `τ`. -/
theorem isMappingTorusOf_involution {τ : S ≃ₘ^∞⟮J, J⟯ S} (hτ : ∀ x, τ (τ x) = x)
    {π : S × Circle → M} (hπ : IsLocalDiffeomorph (J.prod (𝓡 1)) I ∞ π)
    (hs : Function.Surjective π)
    (hfib : ∀ a b : S × Circle, π a = π b ↔
      b = a ∨ (b.1 = τ a.1 ∧ (b.2 : ℂ) = -(a.2 : ℂ))) :
    IsMappingTorusOf I τ M :=
  ⟨_, isMappingTorusQuotient_involution hτ hπ hs hfib⟩

end Properties

section Surfaces

/-- Example, the case of the source. Every orientation-preserving diffeomorphism of a compact
Hausdorff oriented surface has a mapping torus that is a compact Hausdorff three-manifold
modelled on Euclidean three-space. -/
theorem exists_isMappingTorusOf_surface.{u} {S : Type u} [TopologicalSpace S]
    [CompactSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) (f : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S)
    (hf : oS.Preserves oS f) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) ∞ M), CompactSpace M ∧ T2Space M ∧ IsMappingTorusOf (𝓡 3) f M := by
  obtain ⟨M, tM, cM, mM, -, p, hc, ht, hp, -⟩ := exists_isMappingTorusQuotient_euclidean oS f hf
  exact ⟨M, tM, cM, mM, hc, ht, p, hp⟩

/-- Example, torus bundles. For an integer matrix of determinant one with rows `(a, b)` and
`(c, d)`, the diffeomorphism `(z, w) ↦ (z ^ a * w ^ b, z ^ c * w ^ d)` of the torus
`Circle × Circle` has a compact mapping torus. -/
theorem exists_isMappingTorusOf_torus {a b c d : ℤ} (h : a * d - b * c = 1) :
    ∃ f : (Circle × Circle) ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle),
      (∀ z w : Circle, f (z, w) = (z ^ a * w ^ b, z ^ c * w ^ d)) ∧
        IsMappingTorusOf (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) f (MappingTorusB f.toHomeomorph) ∧
        CompactSpace (MappingTorusB f.toHomeomorph) := by
  obtain ⟨f, -, hf, hq, -, hc⟩ := exists_isMappingTorusQuotient_torus h
  exact ⟨f, hf, ⟨_, hq⟩, hc⟩

/-- Example. The three-torus `(Circle × Circle) × Circle` is the mapping torus of the identity
of the torus. -/
theorem isMappingTorusOf_threeTorus :
    IsMappingTorusOf (((𝓡 1).prod (𝓡 1)).prod (𝓡 1))
      (Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) (Circle × Circle) ∞) ((Circle × Circle) × Circle) :=
  ⟨_, isMappingTorusQuotient_threeTorus⟩

end Surfaces

section IntegerModel

open IntegerModel

attribute [local instance] IntegerModel.chartedSpace IntegerModel.isManifold

/-- Example, computed. The real line is the mapping torus of the shift `n ↦ n + 1` of the
integers, a manifold of dimension zero. -/
theorem isMappingTorusOf_integerShift : IsMappingTorusOf 𝓘(ℝ, ℝ) IntegerModel.shift ℝ :=
  ⟨_, isMappingTorusQuotient_integerShift⟩

/-- Non-example. The real line is not the mapping torus of the identity of the integers, which
is a disjoint union of circles. -/
theorem not_isMappingTorusOf_integerRefl :
    ¬ IsMappingTorusOf 𝓘(ℝ, ℝ) (Diffeomorph.refl (𝓡 0) ℤ ∞) ℝ := fun ⟨q, hq⟩ =>
  not_isMappingTorusQuotient_integerRefl q hq

/-- The product of the integers and the circle is not connected. -/
theorem not_connectedSpace_int_prod_circle : ¬ ConnectedSpace (ℤ × Circle) := fun h =>
  zero_ne_one (PreconnectedSpace.constant h.toPreconnectedSpace
    (continuous_fst : Continuous (Prod.fst : ℤ × Circle → ℤ))
    (x := ((0 : ℤ), (1 : Circle))) (y := ((1 : ℤ), (1 : Circle))))

/-- Non-example. The circle is not the mapping torus of the identity of the integers: that
mapping torus is `ℤ × Circle`, which is not connected, although `(n, t) ↦ exp (2πit)` is a
surjective local diffeomorphism onto the circle that respects the gluing. -/
theorem not_isMappingTorusOf_integerRefl_circle :
    ¬ IsMappingTorusOf (𝓡 1) (Diffeomorph.refl (𝓡 0) ℤ ∞) Circle := fun h => by
  obtain ⟨d⟩ := isMappingTorusOf_refl_iff.1 h
  exact not_connectedSpace_int_prod_circle
    (d.toHomeomorph.symm.surjective.connectedSpace d.toHomeomorph.symm.continuous)

/-- Non-example, the monodromy matters. The mapping torus `ℤ × Circle` of the identity of the
integers is not the mapping torus of their shift, which is the line. -/
theorem not_isMappingTorusOf_integerShift_prod_circle :
    ¬ IsMappingTorusOf ((𝓡 0).prod (𝓡 1)) IntegerModel.shift (ℤ × Circle) := fun h => by
  obtain ⟨d⟩ := isMappingTorusOf_integerShift.nonempty_diffeomorph h
  exact not_connectedSpace_int_prod_circle
    (d.toHomeomorph.surjective.connectedSpace d.toHomeomorph.continuous)

end IntegerModel

section Orientation

variable {E₂ H₂ E H : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [TopologicalSpace H₂] {J : ModelWithCorners ℝ E₂ H₂}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H₂ S] [IsManifold J ∞ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {oS : Manifold.Orientation J S} {oM : Manifold.Orientation I M} {f : S ≃ₘ^∞⟮J, J⟯ S}

/-- Link. An oriented manifold that is the mapping torus of `f` in the sense of
`Manifold3.IsMappingTorus`, which takes the orientations into account, is a mapping torus of
`f`. -/
theorem IsMappingTorus.isMappingTorusOf (h : IsMappingTorus oS f oM) :
    IsMappingTorusOf I f M := by
  obtain ⟨q, hq, -⟩ := isMappingTorus_iff_exists_isMappingTorusQuotient.1 h
  exact ⟨q, hq⟩

/-- Link. If `f` preserves an orientation of `S`, a mapping torus of `f` has an orientation
with which it is the mapping torus of `f` in the sense of `Manifold3.IsMappingTorus`. -/
theorem IsMappingTorusOf.exists_isMappingTorus (h : IsMappingTorusOf I f M)
    (hf : oS.Preserves oS f) : ∃ o : Manifold.Orientation I M, IsMappingTorus oS f o := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨o, ho, -⟩ := isMappingTorusQuotient_existsUnique_orientation hq hf
  exact ⟨o, isMappingTorus_iff_exists_isMappingTorusQuotient.2 ⟨q, hq, ho⟩⟩

end Orientation

end Manifold3

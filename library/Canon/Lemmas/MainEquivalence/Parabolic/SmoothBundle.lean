import Canon.Lemmas.MainEquivalence.DeepBundles.UniversalBundle
import Canon.Lemmas.MainEquivalence.Parabolic.Groups
import Canon.Lemmas.MainEquivalence.Parabolic.SmoothInduced
import Canon.Lemmas.MainEquivalence.Reduction.SmoothBundle

/-!
# The universal parabolic bundle is smooth over the stack of bundles

Let `P` be the attractor of a one-parameter group of automorphisms of a reductive group `G` in
characteristic zero, with Levi subgroup `M`, and let a family `F` of `M`-bundles on a curve be
smooth over the stack of `M`-bundles. If the part of negative degree of the adjoint bundle of `F`
has no first cohomology, then the `G`-bundle of the universal `P`-bundle with the `M`-bundle `F` is
smooth over the stack of `G`-bundles.

## Main results

* `MainEquivalence.hasInfinitesimalLifting_of_isInitial`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra

namespace MainEquivalence

open ClassicalLanglands ClassicalLanglands.BunG LanglandsTheory.BunPicard LanglandsSpectral
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

section

variable {k H L : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [CommRing L]
  [HopfAlgebra k L] [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {r : L →ₐc[k] H} [IsAffineHom ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  {F : BunPoint X ((Spec (.of L)).asOver (Spec (.of k)))} (A : Restriction C F)

/-- The family of the universal bundle with a given bundle for the quotient group is universal. -/
theorem exists_mapAlong_of_isInitial {E : StructuredArrow F (inducedFunctor X (groupMap r))}
    (hE : Limits.IsInitial E) (B : Restriction C E.right) :
    ∃ κ : ChartFamily.MapAlong r ⟨F.algebra, A.family⟩ ⟨E.right.algebra, B.family⟩,
      ∀ (D : ChartFamily H C.toTwoChartCurve)
        (κ' : ChartFamily.MapAlong r ⟨F.algebra, A.family⟩ D), ∃! f, κ.comp f = κ' := by
  obtain ⟨κ, hκ⟩ := exists_isRestrictionAlong A B E.hom
  refine ⟨κ, fun D κ' ↦ ?_⟩
  obtain ⟨E', q₀, q₁, h⟩ := exists_isRealisation_torsor D.family
  let b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k))) := ⟨D.base, E'⟩
  let B' : Restriction C b := ⟨D.family, q₀, q₁, h⟩
  obtain ⟨m, hm⟩ := exists_isRestrictionAlong_of_mapAlong A B' κ'
  let S : StructuredArrow F (inducedFunctor X (groupMap r)) := StructuredArrow.mk m
  have key (g : E ⟶ S) : κ.comp ⟨g.right.map, B.hom B' g.right⟩ = κ' := by
    have h' := hκ.comp (B' := B') g.right
    rw [StructuredArrow.w g] at h'
    exact h'.right_unique hm
  refine ⟨⟨(hE.to S).right.map, B.hom B' (hE.to S).right⟩, key _, fun f hf ↦ ?_⟩
  obtain ⟨t, ht⟩ := B.exists_hom_eq B' f.map
  have h' := hκ.comp (B' := B') ⟨f.base, t⟩
  rw [ht] at h'
  let g : E ⟶ S := StructuredArrow.homMk ⟨f.base, t⟩ ((hf ▸ h').left_unique hm)
  rw [hE.hom_ext (hE.to S) g]
  exact (congrArg (ChartFamily.Map.mk f.base) ht).symm

omit [Algebra.FinitePresentation k H] [Algebra.FinitePresentation k L]
  [IsAffineHom ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of L)).asOver (Spec (CommRingCat.of k))).hom] in
/-- A map of families along a map of groups over the identity is a reduction. -/
theorem nonempty_familyAlong_of_eq_id {R : Type u} [CommRing R] [Algebra k R] {f : R →ₐ[k] R}
    {V : TwoChartTorsor L C.toTwoChartCurve R} {E : TwoChartTorsor H C.toTwoChartCurve R}
    (κ : FamilyHomAlong r f V E) (hf : f = AlgHom.id k R) : Nonempty (FamilyAlong r V E) := by
  subst hf
  exact ⟨⟨⟨κ.hom₀.toAlgHom, κ.hom₀.coact_apply, fun b ↦ by simp [κ.hom₀.map_algebraMap]⟩,
    ⟨κ.hom₁.toAlgHom, κ.hom₁.coact_apply, fun b ↦ by simp [κ.hom₁.map_algebraMap]⟩,
    ⟨κ.hom.toAlgHom, κ.hom.coact_apply, fun b ↦ by simp [κ.hom.map_algebraMap]⟩,
    κ.comm₀, κ.comm₁⟩⟩

/-- The family of a bundle is a reduction of the family of its induced bundle. -/
theorem nonempty_familyAlong_inducedFunctor
    {b : BunPoint X ((Spec (.of H)).asOver (Spec (.of k)))} (B : Restriction C b)
    (V : Restriction C ((inducedFunctor X (groupMap r)).obj b)) :
    Nonempty (FamilyAlong r V.family B.family) := by
  obtain ⟨κ, hκ⟩ := exists_isRestrictionAlong V B (𝟙 _)
  exact nonempty_familyAlong_of_eq_id κ.map (congrArg CommAlgCat.Hom.hom hκ.base)

end

open PositiveGradedBialgebra RightComodule SatakeTheory.Parabolic
open scoped TensorProduct

variable {k H Y : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [AddCommGroup Y] {T : CharacterAction k H Y} {l : Y →+ ℤ}

instance finitePresentation_fixedIdeal : Algebra.FinitePresentation k (H ⧸ fixedIdeal T l) :=
  Algebra.FinitePresentation.of_finiteType.1 inferInstance

instance finitePresentation_attractorIdeal :
    Algebra.FinitePresentation k (H ⧸ attractorIdeal T l) :=
  Algebra.FinitePresentation.of_finiteType.1 inferInstance

variable [IsAlgClosed k] [CharZero k]
  [IsAffineHom ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (.of H)).asOver (Spec (CommRingCat.of k))).hom]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {F : BunPoint X (leviGroup T l)} (A : Restriction C F) {n m : ℕ}
  {b : Module.Basis (Fin n) k (PointDerivation k H)} {y : Fin n → Y}
  (hb : ∀ j, IsHomogeneous T (b j) (y j)) {c : Fin n → Fin n → H}
  (hc : ∀ j, adjointCoact k H (b j) = ∑ i, b i ⊗ₜ c i j) {s : Fin m → Fin n}
  (hcm : FDComod.IsComatrix (k := k) c) (hs : Function.Injective s)
  (hr : ∀ i, i ∈ Set.range s ↔ l (y i) < 0) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ)
include hb hc hcm hs hr hμ

/-- **The universal parabolic bundle is smooth over the stack of bundles.** -/
theorem hasInfinitesimalLifting_of_isInitial
    (hF : (bunStack X (leviGroup T l)).HasInfinitesimalLifting F)
    (h : Function.Surjective (A.family.cech (fun i j ↦
      inclusionHom (k := k) (attractorIdeal_le_fixedIdeal T l) (normalComatrix T l c s i j)) 0))
    {E : Reductions F} (hE : Limits.IsInitial E) :
    (bunStack X ((Spec (.of H)).asOver (Spec (.of k)))).HasInfinitesimalLifting
      ((LanglandsTheory.BunPicard.inducedFunctor X (parabolicInclusion T l)).obj E.right) := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  let B : Restriction C E.right := restriction C E.right
  obtain ⟨κ, hκ⟩ := exists_mapAlong_of_isInitial A hE B
  let W : Restriction C ((LanglandsTheory.BunPicard.inducedFunctor X (groupMap
    (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal T l)))).obj E.right) := restriction C _
  obtain ⟨w⟩ := nonempty_familyAlong_inducedFunctor B W
  exact W.hasInfinitesimalLifting_iff.2 (hasThickeningLifts_of_universal hb hc hcm hs hr hμ
    (A.hasInfinitesimalLifting_iff.1 hF) h κ hκ w)

end MainEquivalence

end

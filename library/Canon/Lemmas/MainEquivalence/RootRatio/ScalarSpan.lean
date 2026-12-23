import Canon.Lemmas.LanglandsTheory.DetRatio.BaseCutMap
import Canon.Lemmas.MainEquivalence.RootRatio.ScalarChange

/-!
# Spans of values of a line over the algebra of the discs

Maps between the values of a line at two bundles on the curve extend to the values over the algebra
of the discs, and the extensions span all maps there.  So the scalars of the extensions in two
frames have no common zero.

## Main results

* `MainEquivalence.RootRatio.span_range_baseCut`: the extensions span all maps.
* `MainEquivalence.RootRatio.ideal_span_range_frameScalar`: the scalars of a spanning set.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

section Extension

variable {k : Type u} [Field k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R₀ R : CommAlgCat.{u} k} {P P₁ : SchemeTorsor G (X ⊗ testScheme R₀)} (φ : R₀ ⟶ R)
  (L : StackLine (bunStack X G))

/-- **The extensions of maps of values span all maps** over a larger algebra. -/
theorem span_range_extension
    {b : (L.module (⟨R₀, P⟩ : BunPoint X G) →ₗ[R₀] L.module (⟨R₀, P₁⟩ : BunPoint X G)) →
      L.module (pulledPoint (O := (⟨R₀, P⟩ : BunPoint X G)) φ) →ₗ[R]
        L.module (pulledPoint (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ)}
    (hb : ∀ a : L.module (⟨R₀, P⟩ : BunPoint X G) →ₗ[R₀] L.module (⟨R₀, P₁⟩ : BunPoint X G),
      L.Carries (toPulled (O := (⟨R₀, P⟩ : BunPoint X G)) φ)
        (toPulled (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ) a (b a)) :
    Submodule.span R (Set.range b) = ⊤ := by
  have : Module.Invertible R₀ (L.module (⟨R₀, P⟩ : BunPoint X G)) :=
    L.invertible (⟨R₀, P⟩ : BunPoint X G)
  have : Module.Invertible R₀ (L.module (⟨R₀, P₁⟩ : BunPoint X G)) :=
    L.invertible (⟨R₀, P₁⟩ : BunPoint X G)
  have : Module.Invertible R (L.module (pulledPoint (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ)) :=
    L.invertible (pulledPoint (O := (⟨R₀, P₁⟩ : BunPoint X G)) φ)
  obtain ⟨ι, _, α, β, hαβ⟩ := exists_sum_comp_eq_id (R := R₀) (L.module (⟨R₀, P⟩ : BunPoint X G))
    (L.module (⟨R₀, P₁⟩ : BunPoint X G))
  choose β' hβ' _ using fun i => existsUnique_carries_toPulled φ L (β i)
  have e : ∑ i, β' i ∘ₗ b (α i) = LinearMap.id := by
    refine (existsUnique_carries_toPulled φ L (LinearMap.id)).unique (fun x => ?_) fun x => rfl
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    have e := congrArg (L.map (toPulled (O := (⟨R₀, P⟩ : BunPoint X G)) φ))
      (LinearMap.congr_fun hαβ x)
    rw [LinearMap.sum_apply, map_sum] at e
    refine (Finset.sum_congr rfl fun i _ => ?_).trans e
    rw [LinearMap.comp_apply, hb, hβ']
    rfl
  refine Submodule.eq_top_iff'.2 fun a => ?_
  choose s hs using fun i => exists_eq_smul_id (a ∘ₗ β' i)
  have e' : ∑ i, s i • b (α i) = a := LinearMap.ext fun z => by
    conv_rhs => rw [← LinearMap.id_apply (R := R) z, ← e, LinearMap.sum_apply, map_sum]
    rw [LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hs i) (b (α i) z)
  rw [← e']
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

end Extension

/-- The extensions of the maps of values at two nodes span all maps over the algebra of the
discs. -/
theorem span_range_baseCut {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
    {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) {n n₁ : ChainNode B.chain.operation} {hn : n.punctured = ∅}
    {hn₁ : n₁.punctured = ∅} (L : StackLine (bunStack X (hopfGroup k H)))
    {b : f.LineRatio L n n₁ hn hn₁ →
      L.module (baseCutPoint f n hn) →ₗ[B.chain.algebra] L.module (baseCutPoint f n₁ hn₁)}
    (hb : ∀ a : f.LineRatio L n n₁ hn hn₁,
      L.Carries (toBaseCut f n hn) (toBaseCut f n₁ hn₁) a (b a)) :
    Submodule.span B.chain.algebra (Set.range b) = ⊤ :=
  span_range_extension (R₀ := A.algebra) (P := BunPoint.torsor (f.cutPoint n hn))
    (P₁ := BunPoint.torsor (f.cutPoint n₁ hn₁)) f.map L hb

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)} {E F G : c.Side}
  {V : FDComod.{u, u} k H} {M M₁ M₂ p q : ℕ} {U₀ U₁ : X.left.affineOpens}
  {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {T : DiscTwist c g} {hcov : U₀.1 ⊔ U₁.1 = ⊤}
  {hF : E.IsLattice F V M M₁} {hG : E.IsLattice G V M M₂}
  {L : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V g L}
  {v : Fin p → SideSections F V} {u : Fin q → SideSections G V}

/-- **The scalars of a spanning set of maps have no common zero.** -/
theorem ideal_span_range_frameScalar {ι : Type*}
    {b : ι → L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
    (hb : Submodule.span R (Set.range b) = ⊤) (hv : IsFrame E M v) (hu : IsFrame E M u) {s : ι → R}
    (hs : ∀ i, IsFrameScalar T hcov hF hG ev v u (b i) (s i)) : Ideal.span (Set.range s) = ⊤ := by
  obtain ⟨τ, hτ, h⟩ := exists_frameScalar (T := T) (hcov := hcov) ev hF hG hv hu
  obtain rfl : s = τ ∘ b := funext fun i =>
    (existsUnique_isFrameScalar T hcov hF hG ev (b i) hv hu).unique (hs i) (h _)
  rw [Set.range_comp, Ideal.span, ← Submodule.map_span, hb, Submodule.map_top]
  exact LinearMap.range_eq_top.2 hτ

end MainEquivalence.RootRatio

end

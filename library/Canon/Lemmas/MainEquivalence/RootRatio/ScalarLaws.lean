import Canon.Lemmas.MainEquivalence.RootRatio.FrameScalar

/-!
# Laws of the scalars of maps of determinant lines

The scalar of a map between the values of a determinant line at two bundles that agree off a disc is
linear in the map and multiplicative in composites.

## Main results

* `MainEquivalence.RootRatio.IsFrameScalar.comp`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom] {R : CommAlgCat.{u} k}
  {c : DiscSquare H (X ⊗ testScheme R)} {E F G K : c.Side} {V : FDComod.{u, u} k H}
  {M M₁ M₂ M₃ p q r : ℕ} {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)}
  {T : DiscTwist c g} {hcov : U₀.1 ⊔ U₁.1 = ⊤} {hF : E.IsLattice F V M M₁}
  {hG : E.IsLattice G V M M₂} {hK : E.IsLattice K V M M₃}
  {L : StackLine (bunStack X (hopfGroup k H))} {ev : TwistedEval V g L}
  {v : Fin p → SideSections F V} {u : Fin q → SideSections G V} {w : Fin r → SideSections K V}
  {a a' : L.module (sideObj F) →ₗ[R] L.module (sideObj G)}
  {b : L.module (sideObj G) →ₗ[R] L.module (sideObj K)} {s t : R}

/-- The equation of a scalar at the resolutions of the lattice. -/
theorem isScalarAt_iff {W : (testScheme R).left.affineOpens}
    {β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)}
    {β' : Basis (Fin q) Γ((testScheme R).left, W.1) (ClassModule c E G V M W)}
    {z : Γ((testScheme R).left, W.1)} : IsScalarAt T hcov hF hG ev β β' a z ↔
      ∀ r x, frameValue T hcov hG ev β' r (a x) = z * frameValue T hcov hF ev β r x :=
  ⟨fun h r x => congrArg (fun y => y.1 r) (h x), fun h x => Subtype.ext (funext fun r => h r x)⟩

/-- Scalars are additive. -/
theorem IsFrameScalar.add (h : IsFrameScalar T hcov hF hG ev v u a s)
    (h' : IsFrameScalar T hcov hF hG ev v u a' t) :
    IsFrameScalar T hcov hF hG ev v u (a + a') (s + t) := fun W β β' hβ hβ' => by
  refine isScalarAt_iff.2 fun r x => ?_
  rw [LinearMap.add_apply, map_add, map_add (openParam R W), add_mul,
    isScalarAt_iff.1 (h W β β' hβ hβ') r x, isScalarAt_iff.1 (h' W β β' hβ hβ') r x]

/-- Scalars are homogeneous. -/
theorem IsFrameScalar.smul (h : IsFrameScalar T hcov hF hG ev v u a s) (t : R) :
    IsFrameScalar T hcov hF hG ev v u (t • a) (t * s) := fun W β β' hβ hβ' => by
  refine isScalarAt_iff.2 fun r x => ?_
  rw [LinearMap.smul_apply, frameValue_smul, map_mul (openParam R W), mul_assoc,
    isScalarAt_iff.1 (h W β β' hβ hβ') r x]

/-- **Scalars are multiplicative** in composites. -/
theorem IsFrameScalar.comp (hu : IsFrame E M u) (h : IsFrameScalar T hcov hF hG ev v u a s)
    (h' : IsFrameScalar T hcov hG hK ev u w b t) :
    IsFrameScalar T hcov hF hK ev v w (b ∘ₗ a) (t * s) := fun W β β' hβ hβ' => by
  obtain ⟨δ, hδ⟩ := hu W
  refine isScalarAt_iff.2 fun r x => ?_
  rw [LinearMap.comp_apply, isScalarAt_iff.1 (h' W δ β' hδ hβ') r (a x),
    isScalarAt_iff.1 (h W β δ hβ hδ) r x, map_mul (openParam R W), mul_assoc]

/-- The identity has scalar one. -/
theorem isFrameScalar_id :
    IsFrameScalar T hcov hF hF ev v v (LinearMap.id : L.module (sideObj F) →ₗ[R] _) 1 :=
  fun W β β' hβ hβ' => by
    obtain rfl : β = β' := Basis.eq_of_apply_eq fun i => (hβ i).trans (hβ' i).symm
    refine isScalarAt_iff.2 fun r x => ?_
    rw [LinearMap.id_apply, map_one (openParam R W), one_mul]

end MainEquivalence.RootRatio

end

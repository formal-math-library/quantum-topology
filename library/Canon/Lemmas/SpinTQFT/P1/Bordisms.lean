/-
Gluings, cylinders and disjoint unions of spin bordisms with p₁-structure.
-/
import Canon.Bordism.SpinP1TQFT
import Canon.Lemmas.Bordism.P1.Bend
import Canon.Lemmas.Bordism.P1.Scalars
import Canon.Lemmas.SpinTQFT.P1.CanonicalMaps
import Canon.Lemmas.SpinTQFT.Rigid.BordismSum
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds
import Canon.Lemmas.SpinTQFT.Rigid.CylinderSpin
import Canon.Lemmas.SpinTQFT.Rigid.SpinGluing

/-!
# Spin bordisms with `p₁`-structure: gluings, cylinders and disjoint unions

These exist, as they exist for spin bordisms and for bordisms with `p₁`-structure.

## Main definitions

* `BordismB.SpinP1Surface.ext`, `BordismB.SpinP1Bordism.ext`: Lagrangian subspaces and weights in
  place of the `p₁`-structures.
* `BordismB.SpinP1Bordism.cylinder`: a product cylinder.

## Main results

* `BordismB.SpinP1Bordism.exists_isGluing`, `BordismB.SpinP1Bordism.exists_isSum`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- The spin surface with the Lagrangian subspace `L` in place of the `p₁`-structure. -/
abbrev SpinP1Surface.ext (S : SpinP1Surface) (L : S.manifold.Lagr) : ExtendedSpinSurface :=
  ⟨⟨S.manifold, L.1, L.2⟩, S.spin⟩

namespace SpinP1Bordism

variable {S T U S' T' : SpinP1Surface}

/-- The spin bordism with Lagrangian subspaces of its ends and a weight in place of the
`p₁`-structure. -/
abbrev ext (W : SpinP1Bordism S T) (L : S.manifold.Lagr) (M : T.manifold.Lagr) (n : ℤ) :
    ExtendedSpinBordism (S.ext L) (T.ext M) :=
  ⟨⟨W.bordism, n⟩, W.spin, W.spin_inCollar, W.spin_outCollar⟩

/-- A product cylinder. -/
def cylinder (S : SpinP1Surface) : SpinP1Bordism S S :=
  .ofP1Cobordism (P1Cobordism.cylinder S.toP1Surface) _
    (exists_isProductSpin S.spin).choose_spec.isSpinRestriction_inCollar
    (exists_isProductSpin S.spin).choose_spec.isSpinRestriction_outCollar

/-- It is the mapping cylinder of the identity. -/
theorem isMappingCylinder_cylinder (S : SpinP1Surface) :
    (cylinder S).IsMappingCylinder (Diffeomorph.refl _ _ _) (preserves_refl S.manifold) :=
  ⟨_, _, _, _, _, _, fun _ _ => rfl, (exists_isProductSpin S.spin).choose_spec, rfl⟩

/-- Composable bordisms have a gluing. -/
theorem exists_isGluing (W₁ : SpinP1Bordism S T) (W₂ : SpinP1Bordism T U) :
    ∃ X j₁ j₂, W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨X, j₁, j₂, hg⟩ := BordismB.exists_isGluing W₁.bordism W₂.bordism
  obtain ⟨β, hin, hout, h⟩ := P1Cobordism.exists_isGluing W₁.toP1Cobordism W₂.toP1Cobordism hg
  obtain ⟨q, h₀, h₁, hq⟩ := W₁.toSpinBordism.exists_isGluing_of W₂.toSpinBordism X hg
  exact ⟨⟨X, β, hin, hout, q, h₀, h₁⟩, j₁, j₂, isGluing_iff.2 ⟨h, hq⟩⟩

/-- Disjoint unions exist. -/
theorem exists_isSum (W : SpinP1Bordism S T) (W' : SpinP1Bordism S' T') {σ₀ α₀}
    (h₀ : S.IsSum S' σ₀ α₀) {σ₁ α₁} (h₁ : T.IsSum T' σ₁ α₁) :
    ∃ X : SpinP1Bordism (S.union S' σ₀ α₀) (T.union T' σ₁ α₁), W.IsSum W' X := by
  obtain ⟨q, k₀, k₁, hq, hq'⟩ := W.toSpinBordism.exists_sum W'.toSpinBordism h₀.1 h₁.1
  obtain rfl := h₀.p1Structure_eq
  obtain rfl := h₁.p1Structure_eq
  exact ⟨.ofP1Cobordism (W.toP1Cobordism.sum W'.toP1Cobordism) q k₀ k₁, _, q, _, _, k₀, k₁,
    ⟨Manifold.P1Lift.isPullback_sum_inl _ _, Manifold.P1Lift.isPullback_sum_inr _ _⟩,
    ⟨hq.mono (Set.subset_univ _), hq'.mono (Set.subset_univ _)⟩, rfl⟩

end SpinP1Bordism

end BordismB

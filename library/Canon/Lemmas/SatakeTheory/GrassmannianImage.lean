import Canon.LanglandsStatement.Satake.PinnedEquivalence
import Canon.Lemmas.SatakeTheory.ClosedCohomology.PairedGrassmannian
import Canon.Lemmas.SatakeTheory.PinnedDerivations

/-!
# Images of classes in the Lie algebra

The image of a family of classes in the Lie algebra is unique as soon as its action is, and under
a pinned equivalence a family that acts as the pinned endomorphism has the pinned vector as its
image, and no other.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Theorem 5.3.23.

## Main results

* `SatakeTheory.Paired.IsLieAlgebraImage.eq`: uniqueness.
* `SatakeTheory.isLieAlgebraImage_of_isPinnedEquivalence`: the image of the pinned endomorphism.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
open DerivedGeometry ClassicalLanglands LanglandsStatement

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {a : ℕ} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {S : FDComod k A ⥤ ρ.SatakeCategory P} {β : S ⋙ ρ.cohomology P γ ≅ FDComod.forgetModule}

/-- The image is unique when the action is. -/
theorem Paired.IsLieAlgebraImage.eq {x : Paired.LevelClasses ρ a}
    {ξ ξ' : HopfAlgebra.PointDerivation k A}
    (h : Paired.IsLieAlgebraImage ρ γ P S β x ξ) (h' : Paired.IsLieAlgebraImage ρ γ P S β x ξ')
    (huniq : ∀ η η', Paired.IsActionOf ρ γ P x η → Paired.IsActionOf ρ γ P x η' → η =
        η') : ξ = ξ' := by
  obtain ⟨η, hη, hξ⟩ := h
  obtain ⟨η', hη', hξ'⟩ := h'
  obtain rfl := huniq η η' hη hη'
  refine eq_of_differential_eq fun V => ?_
  exact ModuleCat.hom_ext_iff.1 ((cancel_epi (β.hom.app V)).1 ((hξ V).symm.trans (hξ' V)))

/-- A family acting as the endomorphism of a pinned equivalence has its vector as image. -/
theorem isLieAlgebraImage_of_isPinnedEquivalence {Λ : Type u} [AddCommMonoid Λ]
    [MonoidalCategory (ρ.SatakeCategory P)] [BraidedCategory (ρ.SatakeCategory P)]
    [(ρ.cohomology P γ).Monoidal] [S.Braided]
    {W : ∀ Y : ρ.SatakeCategory P, Λ → Submodule k ((ρ.cohomology P γ).obj Y)}
    {c : ρ.cohomology P γ ⟶ ρ.cohomology P γ} {φ : A →ₐc[k] AddMonoidAlgebra k Λ}
    {e : HopfAlgebra.PointDerivation k A}
    (hp : IsPinnedEquivalence (ρ.cohomology P γ) W c φ e S β) {x : Paired.LevelClasses ρ a}
    (hc : Paired.IsActionOf ρ γ P x c) : Paired.IsLieAlgebraImage ρ γ P S β x e :=
  ⟨c, hc, hp.map_endomorphism⟩

/-- So such a family has no other image, when its action is unique. -/
theorem not_isLieAlgebraImage_of_ne {Λ : Type u} [AddCommMonoid Λ]
    [MonoidalCategory (ρ.SatakeCategory P)] [BraidedCategory (ρ.SatakeCategory P)]
    [(ρ.cohomology P γ).Monoidal] [S.Braided]
    {W : ∀ Y : ρ.SatakeCategory P, Λ → Submodule k ((ρ.cohomology P γ).obj Y)}
    {c : ρ.cohomology P γ ⟶ ρ.cohomology P γ} {φ : A →ₐc[k] AddMonoidAlgebra k Λ}
    {e : HopfAlgebra.PointDerivation k A}
    (hp : IsPinnedEquivalence (ρ.cohomology P γ) W c φ e S β) {x : Paired.LevelClasses ρ a}
    (hc : Paired.IsActionOf ρ γ P x c)
    (huniq : ∀ η η', Paired.IsActionOf ρ γ P x η → Paired.IsActionOf ρ γ P x η' → η = η')
    {ξ : HopfAlgebra.PointDerivation k A} (hne : ξ ≠ e) :
    ¬ Paired.IsLieAlgebraImage ρ γ P S β x ξ :=
  fun h => hne (h.eq (isLieAlgebraImage_of_isPinnedEquivalence hp hc) huniq)

end SatakeTheory

end

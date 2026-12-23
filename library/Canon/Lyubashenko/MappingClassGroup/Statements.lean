import Canon.BraidRep.AtFactor
import Canon.LinearAlgebra.ProjectiveGeneralLinearGroup
import Canon.Surface.ClosedOriented
import Canon.Surface.CrossOnce
import Canon.Surface.DehnTwist
import Canon.TensorCat.CoendComul
import Canon.TensorCat.CoendHopfPairing
import Canon.TensorCat.FiniteTensorCategory
import Canon.TensorCat.Ribbon
import Canon.TensorCat.ThreeModular
import Mathlib.CategoryTheory.Monoidal.Hopf_
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Modular

/-!
# Lyubashenko's projective representations of mapping class groups

The mapping class group of the closed surface of genus `g` acts projectively on `Hom(f^{⊗g}, 𝟙)`,
for the coend `f` of a factorizable finite ribbon category and for the quotient `f` of the coend
of a 2-modular category by the annihilator of its pairing.
-/

open scoped Manifold ContDiff MatrixGroups
open CategoryTheory MonoidalCategory

universe v w u

namespace Lyubashenko

/-- **Lyubashenko's projective representations of mapping class groups.** Let `C` be a `k`-linear
ribbon category with twist `θ` and `End(𝟙) = k`. An object `f` of `C` with a multiplication `m`, a
counit `ε`, a coproduct `Δ`, a pairing `w` and an automorphism `T` is said here to be acted on by
the mapping class groups when `m`, `ε` and `Δ` make it a Hopf algebra; it has a two-sided integral
`Λ ≠ 0`, unique up to a scalar; the map `S = (f ⊗ w) ∘ (Δ Λ ⊗ f)` is invertible; and for `g ≥ 1` the
mapping class group of a closed oriented surface of genus `g` has a homomorphism to
`PGL (Hom(f^{⊗g}, 𝟙))`, of finite dimension, that takes the twists about suitable curves `α_j`,
`β_j`, crossing once and otherwise disjoint, to the classes of `T^{(j)}` and `(S⁻¹ T S)^{(j)}`, an
automorphism `A` acting by `φ ↦ φ ∘ A⁻¹`. In genus one this group is `SL(2, ℤ)`, its two standard
generators acting by `S` and `T`.

* Let `C` be a finite tensor category. Then its coend `F` exists, and if the Hopf pairing of `F` is
  non-degenerate, the groups act on `F` with its Hopf algebra structure, its pairing and the twist
  on each component.
* Let `C` be 2-modular, with the coend `F` in a cocompletion of `C`, its pairing `ω` and the
  quotient `f = F / Ann ω`, an object of `C`. Then the Hopf algebra structure, the pairing and the
  twist of `F` descend to `f`, and the groups act on `f` with these.

Catalogue: qt-thm-w-lyubashenko-s-projective-mapping-class-group-rep
First proved or stated (we believe): Lyubashenko (1996), Ribbon abelian categories as modular categories; Lyubashenko (1995), Modular transformations for tensor categories.
See more: lyubashenko-invariants-mcg p.40
See more: lyubashenko-invariants-mcg p.48
Convention: clause 1 is the text's, clause 2 the source's for any 2-modular category (p. 40); coend of `X ⊗ ᘁX`: the text's under `X ↦ X∨`; mapping classes: diffeomorphisms up to smooth isotopy, the same group; right-handed twists; positions from 0; objects in `Type (v + 1)`, the rest in `Type v`, no loss. -/
theorem projective_mapping_class_group_rep {k : Type v} [Field k]
    {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C] [RigidCategory C]
    (h1 : Function.Bijective (algebraMap k (End (𝟙_ C)))) {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsRibbon θ) :
    let I := 𝟙_ C
    let Acts (f : C) (m : f ⊗ f ⟶ f) (ε : f ⟶ I) (Δ : f ⟶ f ⊗ f) (w : f ⊗ f ⟶ I) (T : f ≅ f) :=
      (∃ _ : HopfObj f, MonObj.mul = m ∧ ComonObj.counit = ε ∧ ComonObj.comul = Δ) ∧
      (∃ Λ : I ⟶ f, Λ ≠ 0 ∧ TensorCat.IsTwoSidedIntegral m ε Λ) ∧
      (∀ Λ Λ' : I ⟶ f, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
        TensorCat.IsTwoSidedIntegral m ε Λ' → ∃ c : k, Λ' = c • Λ) ∧
      ∀ Λ : I ⟶ f, Λ ≠ 0 → TensorCat.IsTwoSidedIntegral m ε Λ →
        ∃ S : f ≅ f,
          S.hom = (λ_ f).inv ≫ ((Λ ≫ Δ) ▷ f) ≫ (α_ f f f).hom ≫ (f ◁ w) ≫ (ρ_ f).hom ∧
          ∀ (g : ℕ) (hg : 1 ≤ g),
            let V := BraidRep.tensorPow f g ⟶ I
            let op (M : f ≅ f) (j : Fin g) : LinearEquiv.ProjGenLinGroup k V :=
              QuotientGroup.mk (Linear.homCongr k (BraidRep.atFactor M g j) (Iso.refl I))
            FiniteDimensional k V ∧
            ∀ (Sf : Type) [TopologicalSpace Sf] [T2Space Sf]
              [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sf] [IsManifold (𝓡 2) ∞ Sf]
              (Sg : Surface.ClosedOriented Sf g),
              ∃ (ρ : Surface.Mod Sg.orientation (∅ : Set Sf) →* LinearEquiv.ProjGenLinGroup k V)
                (a b : Fin g → Set Sf),
                (∀ j, Surface.CrossOnce (a j) (b j)) ∧
                (∀ j j', j ≠ j' →
                  Disjoint (a j) (a j') ∧ Disjoint (a j) (b j') ∧ Disjoint (b j) (b j')) ∧
                (∀ j, (∃ t, Surface.IsDehnTwist Sg.orientation ∅ (a j) t) ∧
                  ∀ t, Surface.IsDehnTwist Sg.orientation ∅ (a j) t → ρ t = op T j) ∧
                (∀ j, (∃ t, Surface.IsDehnTwist Sg.orientation ∅ (b j) t) ∧
                  ∀ t, Surface.IsDehnTwist Sg.orientation ∅ (b j) t →
                    ρ t = op (S ≪≫ T ≪≫ S.symm) j) ∧
                (g = 1 → ∃ ψ : SL(2, ℤ) ≃* Surface.Mod Sg.orientation (∅ : Set Sf),
                  ρ (ψ ModularGroup.T) = op T ⟨0, hg⟩ ∧ ρ (ψ ModularGroup.S) = op S ⟨0, hg⟩)
    (TensorCat.IsFiniteTensorCategory k C →
      (∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ I),
        TensorCat.IsLeftCoendPairing F i w) ∧
      ∀ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) (w : F ⊗ F ⟶ I)
        (hF : TensorCat.IsDualCoend (𝟭 C) F i),
        TensorCat.IsLeftCoendPairing F i w → TensorCat.IsNondegeneratePairing w →
        ∃ (m : F ⊗ F ⟶ F) (ε : F ⟶ I) (Δ : F ⟶ F ⊗ F) (T : F ≅ F),
          TensorCat.IsDualCoendMul (𝟭 C) hF m ∧ TensorCat.IsCoendCounit (𝟭 C) F i ε ∧
          TensorCat.IsCoendComul (𝟭 C) F i Δ ∧
          (∀ X : C, i X ≫ T.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X) ∧
          Acts F m ε Δ w T) ∧
    ∀ {D : Type u} [Category.{w} D] [Abelian D] [MonoidalCategory D] (ι : C ⥤ D) [ι.Monoidal]
      (F : D) (i : ∀ X : C, ι.obj (X ⊗ (ᘁX : C)) ⟶ F) (wF : F ⊗ F ⟶ 𝟙_ D) (f : C)
      (π : F ⟶ ι.obj f), TensorCat.IsTwoModular k ι θ F i wF π →
      let π₂ : F ⊗ F ⟶ ι.obj (f ⊗ f) := (π ⊗ₘ π) ≫ Functor.LaxMonoidal.μ ι f f
      ∃ (hF : TensorCat.IsDualCoend ι F i) (mF : F ⊗ F ⟶ F) (εF : F ⟶ 𝟙_ D) (ΔF : F ⟶ F ⊗ F)
        (m : f ⊗ f ⟶ f) (ε : f ⟶ I) (Δ : f ⟶ f ⊗ f) (w : f ⊗ f ⟶ I) (T : f ≅ f),
        TensorCat.IsDualCoendMul ι hF mF ∧ π₂ ≫ ι.map m = mF ≫ π ∧
        TensorCat.IsCoendCounit ι F i εF ∧ π ≫ ι.map ε = εF ≫ Functor.LaxMonoidal.ε ι ∧
        TensorCat.IsCoendComul ι F i ΔF ∧ π ≫ ι.map Δ = ΔF ≫ π₂ ∧
        π₂ ≫ ι.map w = wF ≫ Functor.LaxMonoidal.ε ι ∧
        (∀ X : C, i X ≫ π ≫ ι.map T.hom = ι.map ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X ≫ π) ∧
        Acts f m ε Δ w T := by
  sorry

end Lyubashenko

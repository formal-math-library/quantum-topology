import Mathlib.RingTheory.LocalRing.Defs
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.SupportedEssImage
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ClosedImmersionAdjunction.Devissage

/-!
# The adjoint of a closed direct image keeps holonomic complexes

Let `g : X ⟶ Y` be a closed immersion of smooth separated schemes of finite type over a field of
characteristic zero. The derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)` kills direct images from the
complement, so sees only sections supported on `X`, and takes a holonomic module supported there,
which is a direct image, to the module it comes from. By dévissage it keeps bounded complexes with
holonomic cohomology.

## Main results

* `ClassicalLanglands.holonomicComplexes_kInjectiveDerived_embeddingRestriction`
-/

noncomputable section

universe w w' v u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace Opposite
  DerivedGeometry

namespace SatakePackage

/-- A property of the value of a functor, for the same functor written in another way. -/
private theorem prop_obj_of_heq {C C' : Type w} {D D' : Type w'} [cC : Category.{u} C]
    [cC' : Category.{u} C'] [cD : Category.{v} D] [cD' : Category.{v} D'] {Q : ObjectProperty D}
    {Q' : ObjectProperty D'} {F : C ⥤ D} {F' : C' ⥤ D'} {N : C} {N' : C'} (h : Q (F.obj N))
    (hC : C = C') (hc : HEq cC cC') (hD : D = D') (hd : HEq cD cD') (hQ : HEq Q Q')
    (hF : HEq F F') (hN : HEq N N') : Q' (F'.obj N') := by
  subst hC hD
  cases hc
  cases hd
  cases hQ
  cases hF
  cases hN
  exact h

end SatakePackage

namespace SatakePackage.ClassicalLanglands

open _root_.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [IsSeparated Y.hom] [QuasiCompact Y.hom]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (g : X ⟶ Y) [IsClosedImmersion g.left]
  [(DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf Y))).IsLeftAdjoint]

/-- **The derived functor of `M ↦ Hom(D_{Y←X}, g⁻¹M)` keeps bounded complexes with holonomic
cohomology**, given that `D_{Y←X}` is flat from the right, in the situation of Kashiwara's unit,
with tensor products killed by equations of `X`, and that holonomic modules supported on `X` are
direct images. -/
theorem holonomicComplexes_kInjectiveDerived_embeddingRestriction
    (hflat : (transferBimoduleLeft g).IsStalkFlat)
    (hdata : (transferBimoduleLeft g).IsKashiwaraNear)
    (hT : ∀ N, IsAnnihilated ((transferBimoduleLeft g).sheafTensorOnSheaves.obj N))
    (hess : ∀ M, IsHolonomicDModule M → (∀ y, y ∉ Set.range g.left.base →
        IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj M)) →
      (transferBimoduleLeft g).embeddingImage.essImage M)
    {N : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y))}
    (hN : holonomicComplexes Y N) :
    holonomicComplexes X ((DerivedCategory.kInjectiveDerived
      (transferBimoduleLeft g).embeddingRestriction).obj N) := by
  have hf : Topology.IsClosedEmbedding g.left.base := g.left.isClosedEmbedding
  obtain ⟨_, _⟩ := hflat.preservesFiniteLimits_colimits_embeddingImage hf
  have : CompactSpace Y.left := compactSpace_of_quasiCompact (X := Y)
  have : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsNoetherian Y.left := ⟨⟩
  have : Y.left.IsSeparated := ⟨by
    rw [terminal.hom_ext (terminal.from Y.left) (Y.hom ≫ terminal.from _)]; infer_instance⟩
  let D : Y.left.Opens := ⟨(Set.range g.left.base)ᶜ, hf.isClosed_range.isOpen_compl⟩
  let := HasDerivedCategory.standard
    (SheafOfModules.{u} (restrictSheafRing D (differentialOperatorSheaf Y)))
  let P : ObjectProperty (SheafOfModules.{u}
      (J := Opens.grothendieckTopology X.left.toTopCat) (differentialOperatorSheaf X)) :=
    IsHolonomicDModule (X := X)
  have : P.IsClosedUnderIsomorphisms := isClosedUnderIsomorphisms_isHolonomicDModule
  have : P.ContainsZero := containsZero_isHolonomicDModule
  have : P.IsClosedUnderKernels := isClosedUnderKernels_isHolonomicDModule
  have : P.IsClosedUnderCokernels := isClosedUnderCokernels_isHolonomicDModule
  have : P.IsClosedUnderExtensions := isClosedUnderExtensions_isHolonomicDModule
  have h := RelativeBimodule.boundedHomologyIn_kInjectiveDerived_embeddingRestriction
    (X := X.left.toTopCat) (R := differentialOperatorSheaf Y) (R' := differentialOperatorSheaf X)
    (f := g.left.base)
    (transferBimoduleLeft g) hf hT hflat hdata (D := D) rfl
    (IsHolonomicDModule (X := Y)) P
    (fun J adj _ _ _ _ hΔ hN => boundedHomologyIn_of_distTriang_unit D adj
      (NoetherianSpace.isCompact _) hΔ hN)
    (fun M hM hsupp => exists_isHolonomic_iso_embeddingImage g hM (hess M hM hsupp)) hN
  exact prop_obj_of_heq h rfl HEq.rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

end SatakePackage.ClassicalLanglands

end

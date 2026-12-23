import Canon.ClassicalLanglands.VectorBundle
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Generator
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Multiplicative.Natural

/-!
# Multiplicativity of the determinant of cohomology

For a sequence `E' → E → E''` on `X × S` whose Čech complexes over affine opens of `S` are short
exact, with resolutions for the outer terms near every point, the product of sections is an
isomorphism `D(E') ⊗ D(E'') ≅ D(E)`, natural in isomorphisms of sequences.

## Main statements

* `AlgebraicGeometry.DetCohomology.productHom`, `isIso_productHom`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory TensorProduct

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

namespace Scheme.Modules

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}}

/-- A map from a presheaf of modules into a sheaf that is bijective on all small enough opens
extends to an isomorphism of the associated sheaf. -/
theorem isIso_sheafifyLift {P : Presheaves Y} {M : Y.Modules} (φ : P ⟶ M.val)
    (h : ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ ∀ V ≤ U, Function.Bijective (φ.app (op V))) :
    IsIso (Modules.sheafifyLift φ) := by
  set g := (_root_.PresheafOfModules.toPresheaf _).map φ
  have hcov : ∀ (W : Y.Opens) (x : Y), x ∈ W → ∃ V : Y.Opens, V ≤ W ∧ x ∈ V ∧
      Function.Bijective (g.app (op V)) := fun W x hx => by
    obtain ⟨U, hxU, hU⟩ := h x
    exact ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, hU _ inf_le_right⟩
  have hinj : Presheaf.IsLocallyInjective (Opens.grothendieckTopology Y) g :=
    ⟨fun {W} s t hst x hx => by
      obtain ⟨V, hVW, hxV, hV⟩ := hcov W.unop x hx
      refine ⟨V, homOfLE hVW, hV.1 ?_, hxV⟩
      rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hst]⟩
  have hsurj : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) g :=
    ⟨fun {W} s x hx => by
      obtain ⟨V, hVW, hxV, hV⟩ := hcov W x hx
      exact ⟨V, homOfLE hVW, hV.2 _, hxV⟩⟩
  have hW : (Opens.grothendieckTopology Y).W g :=
    GrothendieckTopology.W_of_isLocallyBijective (J := Opens.grothendieckTopology Y) g
  have hT : IsIso ((SheafOfModules.toSheaf Y.ringCatSheaf).map (Modules.sheafifyLift φ)) := by
    erw [_root_.PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm,
      Adjunction.homEquiv_counit]
    have := (GrothendieckTopology.W_iff (Opens.grothendieckTopology Y) g).1 hW
    exact IsIso.comp_isIso' this inferInstance
  exact (isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf Y.ringCatSheaf)).1 hT

end Scheme.Modules

namespace DetCohomology

open _root_.AlgebraicGeometry.DetCohomology
open _root_.DetCohomology _root_.AlgebraicGeometry.Scheme.Modules
  SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)} {S : Over (Spec (.of k))}
  {T : ShortComplex (DetCohomology.Total f S).Modules}
  (hT : ∀ V : S.left.affineOpens, IsShortExact (cechMap V.1 T.f) (cechMap V.1 T.g))
  (h' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₁ V))
  (h'' : ∀ x : S.left, ∃ V : S.left.affineOpens, x ∈ V.1 ∧ Nonempty (Resolution T.X₃ V))

/-- The multiplicativity map `D(E') ⊗ D(E'') → D(E)`. -/
def productHom : Scheme.Modules.tensorObj (detCohomology f S T.X₁) (detCohomology f S T.X₃) ⟶
    detCohomology f S T.X₂ :=
  tensorDesc (fun U => productPairing hT U h' h'')
    fun _ _ h ω' ω'' => restrictSections_productPairing hT ω' ω'' h' h'' h

/-- The multiplicativity map is an isomorphism. -/
theorem isIso_productHom : IsIso (productHom hT h' h'') := by
  refine isIso_sheafifyLift _ fun x => ?_
  obtain ⟨W, hxW, -, a', a'', ⟨A⟩⟩ :=
    exists_frameExtension_nhds hT h' h'' ⊤ (show x ∈ (⊤ : S.left.Opens) from trivial)
  refine ⟨W.1, hxW, fun V hV => ?_⟩
  exact bijective_lift_productPairing hT h' h'' A hV

end DetCohomology

end SatakeTheory.RankOne.AlgebraicGeometry

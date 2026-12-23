/-
Products of derived extensions over the chains on moduli spaces and over the cellular category.
-/
import Canon.Lemmas.ChainFactorization.DerivedExtension.Caps
import Canon.Lemmas.ChainFactorization.DerivedExtension.OpenExtension
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.DiscValues
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Inverse
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Comparison

/-!
# Caps of surfaces

Let the chains on the moduli spaces of open surfaces be a full subcategory of a category `B`.  A cap
of an object `b` of `B` identifies the morphisms into `b` with the chains on surfaces with given
rims.  If an object of the cellular category of open–closed surfaces has a cap with the same rims,
the derived extensions to both categories have the same values at the two objects.

## Main definitions

* `StatementNotions.OpenModuli.IsModuliCap`, `StatementNotions.OpenModuli.IsCellCap`

## Main results

* `StatementNotions.OpenModuli.isHSplit_homPairing`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceFamily (detOrientationTheory orientationTheory)

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u} {β β' : OpenBoundary L}
  {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B] [ChainDGCategory K B]
  [DGSymmetricMonoidalCategory K B] {i : DGSymmetricMonoidalFunctor K (ModuliChains K d L) B}
  {b b' : B} {e e' : OpenClosed K d L} {J : Set (Fin β.1.numOpen)} {J' : Set (Fin β'.1.numOpen)}
  {k k' : ℤ}

variable (K d) in
/-- The object of the cellular category of open surfaces with a boundary type. -/
abbrev openObj (β : OpenBoundary L) : Open K d L := ⟨⟨β.1⟩, β.2⟩

/-- Composition with `α` identifies the morphisms into `b` with chains on surfaces that have the
rims `J`. -/
abbrev IsModuliCap (J : Set (Fin β.1.numOpen)) (k : ℤ) (α : b ⟶ i.obj ⟨β⟩) : Prop :=
  IsCap i (ModuliChains.toClasses K d L)
    ((surfaceRims (detOrientationTheory L) J).classes.summand (.id K _)) k α (𝟙 _)

/-- Composition with `ε` identifies the morphisms into `e` with chains of filling systems of
surfaces that have the rims `J`. -/
abbrev IsCellCap (J : Set (Fin β.1.numOpen)) (k : ℤ)
    (ε : e ⟶ (openInclusion K d L).obj (openObj K d β)) : Prop :=
  IsCap (openInclusion K d L) (Universal.contraction L K d).discSystem.functor
    ((fillingRims (orientationTheory L) J).summand (.id K _)) k ε (𝟙 _)

/-- The push-forwards of flat theories to `B` have quasi-isomorphisms as products at objects with
caps, if tensor products of the caps are caps and the same is so in the cellular category. -/
theorem isHSplit_homPairing (s : Splitting i)
    (hi : ∀ a a' : ModuliChains K d L, Function.Bijective (i.map : (a ⟶ a') → _))
    {α : b ⟶ i.obj ⟨β⟩} {α' : b' ⟶ i.obj ⟨β'⟩} (h : IsModuliCap J k α) (h' : IsModuliCap J' k' α')
    (h'' : IsModuliCap (b := tensorObj b b') (β := β.union β') (unionRims J J') (k + k')
      (tensorHom α α' ≫ i.μ ⟨β⟩ ⟨β'⟩))
    {ε : e ⟶ (openInclusion K d L).obj (openObj K d β)}
    {ε' : e' ⟶ (openInclusion K d L).obj (openObj K d β')} (g : IsCellCap J k ε)
    (g' : IsCellCap J' k' ε')
    (g'' : IsCellCap (e := tensorObj e e') (β := β.union β') (unionRims J J') (k + k')
      (tensorHom ε ε' ≫ (openInclusion K d L).μ (openObj K d β) (openObj K d β'))) :
    (homPairing s b b').IsHSplit := by
  have hcell : (homPairing (openSplitting K d L) e e').IsHSplit :=
    isHSplit_homPairing_iff (openSplitting K d L) |>.2 (fun P _ hP =>
      AnnulusFreeness.isHSplit_inducedModule (openNormalForm (openSplitting K d L))
        P hP) e e'
  refine (IsCap.isHSplit_iff s (ModuliChains.toClassesSplitting K d L) h h' h'' ?_ hi ?_ ?_
    (barFlatResolution K _) (ModuliChains.surjective_toClasses_obj K d L)
    (ModuliChains.isQuasiFullyFaithful_toClasses K d L) ?_).2
    ((isHSplit_surfaceRims_iff K d J J' k k').2 ((IsCap.isHSplit_iff (openSplitting K d L)
      (Universal.contraction L K d).discSystem.splitting g g' g'' ?_
      (bijective_map_openInclusion K d L) ?_ ?_ (barFlatResolution K _)
      (Universal.contraction L K d).discSystem.surjective_functor_obj
      isQuasiFullyFaithful_discSystem ?_).1 hcell))
  · exact (Category.id_comp _).trans (tensorHom_id _ _) |>.symm
  · exact ChainDGCategory.id_mem _
  · exact ChainDGCategory.id_mem _
  · exact OrientedCategory.Sieve.proj_mul (hasUnions_surfaceRims _ J J')
  · exact (Category.id_comp _).trans (tensorHom_id _ _) |>.symm
  · exact ChainDGCategory.id_mem _
  · exact ChainDGCategory.id_mem _
  · exact OrientedCategory.Sieve.proj_mul (hasUnions_fillingRims _ J J')

end StatementNotions.OpenModuli

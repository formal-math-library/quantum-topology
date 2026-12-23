import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.DerivedBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.Dual.Flip
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.PoincarePushforward

/-!
# The derived direct image of the Poincaré bundle to the abelian variety

For a dual `(B, P)` of an abelian variety `A`, both of dimension `g`, in characteristic zero, the
derived direct image of `P` to `A` is the structure sheaf of the origin placed in degree `g`: with
the factors exchanged `P` is a family over `A` in `Pic⁰` trivial only at the origin.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_derivedPushforward_precomp_iso`
* `AlgebraicGeometry.nonempty_derivedPushforward_fst_poincare_iso`
-/

universe w w' w'' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules

variable {X X' Y : Scheme.{u}} {f : X ⟶ Y} {f' : X' ⟶ Y} {e : X' ⟶ X} [IsIso e]
  [QuasiCompact f] [QuasiSeparated f] [QuasiCompact f'] [QuasiSeparated f']
  {κ : Type} [LinearOrder κ] [Fintype κ] (U : κ → X.Opens) {U' : κ → X'.Opens}
  [∀ s : Finset κ, QuasiCompact (s.inf U).ι] [∀ s : Finset κ, QuasiCompact (s.inf U').ι]
  [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp X').FullSubcategory]
  [HasDerivedCategory.{w''} (qcProp Y).FullSubcategory]
  (hUf : ∀ s : Finset κ, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
  (hUf' : ∀ s : Finset κ, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U' ⊓ f' ⁻¹ᵁ W))

/-- A derived direct image with one cohomology sheaf is not changed by an isomorphism of the
source, for a cover with affine inclusions of intersections. -/
theorem nonempty_derivedPushforward_precomp_iso (he : e ≫ f = f') (hU : ⨆ i, U i = ⊤)
    (hUi : ∀ s : Finset κ, s.Nonempty → IsAffineHom (s.inf U).ι) (hU' : U' = fun i ↦ e ⁻¹ᵁ U i)
    {M : (qcProp X).FullSubcategory} {M' : (qcProp X').FullSubcategory}
    (θ : (qcPullback e).obj M ≅ M') {n : ℤ} {N : (qcProp Y).FullSubcategory}
    (i : (derivedPushforward f U hUf).obj ((DerivedCategory.singleFunctor _ 0).obj M) ≅
      (DerivedCategory.singleFunctor _ n).obj N) :
    Nonempty ((derivedPushforward f' U' hUf').obj ((DerivedCategory.singleFunctor _ 0).obj M') ≅
      (DerivedCategory.singleFunctor _ n).obj N) := by
  subst hU'
  have H : IsPullback f' e (𝟙 Y) f :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, he]⟩
  have := isIso_derivedPushforwardExchange H U hUf hU hUi
  let a : (qcPullback (𝟙 Y)).obj N ≅ N :=
    (qcProp Y).fullyFaithfulι.preimageIso ((pullbackId Y).app N.obj)
  exact ⟨(derivedPushforward f' _ hUf').mapIso
      ((DerivedCategory.singleFunctor _ 0).mapIso θ.symm ≪≫
        ((qcPullback e).mapDerivedCategorySingleFunctor 0).symm.app M) ≪≫
    ((asIso (derivedPushforwardExchange H U hUf hU)).app _).symm ≪≫
    (qcPullback (𝟙 Y)).mapDerivedCategory.mapIso i ≪≫
    ((qcPullback (𝟙 Y)).mapDerivedCategorySingleFunctor n).app N ≪≫
    (DerivedCategory.singleFunctor _ n).mapIso a⟩

end Scheme.Modules

open _root_.AlgebraicGeometry.Scheme Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] (P : RigidifiedLineBundle η[A] B)
  [A.left.IsSeparated] [QuasiCompact (fst A B).left] [QuasiSeparated (fst A B).left]
  [IsClosedImmersion (η[A]).left] {κ : Type} [LinearOrder κ] [Fintype κ]
  {U : κ → (A ⊗ B).left.Opens} [∀ s : Finset κ, QuasiCompact (s.inf U).ι]
  [HasDerivedCategory.{w} (qcProp (A ⊗ B).left).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp A.left).FullSubcategory]
  (hUf : ∀ s : Finset κ, s.Nonempty → ∀ W : A.left.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ (fst A B).left ⁻¹ᵁ W))
  {g : ℕ} (hg : topologicalKrullDim A.left = g) (hB : topologicalKrullDim B.left = g)
  (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw) (hU : ⨆ i, U i = ⊤)
  (haff : ∀ i, IsAffineOpen (U i))

include hP hT hg hB hU haff in
/-- **The cohomology of the Poincaré bundle along the dual.** Its derived direct image to the
abelian variety is the structure sheaf of the origin in degree `g`. -/
theorem nonempty_derivedPushforward_fst_poincare_iso
    (P' : (qcProp (A ⊗ B).left).FullSubcategory) (hP' : P'.obj = P.bundle.1) :
    Nonempty ((derivedPushforward (fst A B).left U hUf).obj
        ((DerivedCategory.singleFunctor _ 0).obj P') ≅
      (DerivedCategory.singleFunctor _ (g : ℤ)).obj ((qcPushforward (η[A]).left).obj
        ⟨SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf,
          isQuasicoherent_unit (Spec (CommRingCat.of k))⟩)) := by
  obtain ⟨Q, ⟨θ⟩, hpic, -, htriv, hone⟩ := hP.exists_flip hT
  obtain ⟨P₀, hP₀⟩ := P'
  subst hP'
  have : IsProper A.hom := IsAbelianVariety.toIsProper
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  have : IsProper (snd B A).left := inferInstanceAs (IsProper (pullback.snd B.hom A.hom))
  have : (B ⊗ A).left.IsSeparated := ⟨by
    rw [terminal.hom_ext (terminal.from _) ((snd B A).left ≫ terminal.from A.left)]
    infer_instance⟩
  let b : (A ⊗ B).left ⟶ (B ⊗ A).left := (β_ A B).hom.left
  have : IsIso b := inferInstanceAs (IsIso ((Over.forget _).mapIso (β_ A B)).hom)
  let V : κ → (B ⊗ A).left.Opens := fun i ↦ (β_ B A).hom.left ⁻¹ᵁ U i
  have hb : b ≫ (β_ B A).hom.left = 𝟙 _ := by
    rw [← Over.comp_left, SymmetricCategory.symmetry, Over.id_left]
  have hV : U = fun i ↦ b ⁻¹ᵁ V i := funext fun i ↦ by
    rw [← Scheme.Hom.comp_preimage, hb]
    rfl
  have : IsIso (β_ B A).hom.left := inferInstanceAs (IsIso ((Over.forget _).mapIso (β_ B A)).hom)
  have hVa (i : κ) : IsAffineOpen (V i) := (haff i).preimage _
  have := fun s ↦ quasiCompact_finsetInf_ι V hVa s
  let : HasDerivedCategory (qcProp (B ⊗ A).left).FullSubcategory := HasDerivedCategory.standard _
  have hVU : ⨆ i, V i = ⊤ := by
    rw [← Scheme.Hom.preimage_iSup, hU, Scheme.Hom.preimage_top]
  obtain ⟨i⟩ := nonempty_derivedPushforward_poincare_iso_of_trivialLocus Q
    (isAffineOpen_finsetInf_inf_preimage V (snd B A).left hVa) hB hg hVU hpic htriv hone
    ⟨Q.bundle.1, Q.bundle.2.isQuasicoherent⟩ rfl
  refine nonempty_derivedPushforward_precomp_iso (e := b) V _ hUf ?_ hVU (fun s hs ↦ ?_) hV
    ((qcProp _).fullyFaithfulι.preimageIso
      (X := (qcPullback b).obj ⟨Q.bundle.1, Q.bundle.2.isQuasicoherent⟩)
      (Y := ⟨P.bundle.1, hP₀⟩) θ) i
  · rw [← Over.comp_left, braiding_hom_snd]
  · have : IsAffine (s.inf V : (B ⊗ A).left.Opens) := isAffineOpen_finsetInf hVa hs
    exact MorphismProperty.of_postcomp (W := @IsAffineHom) (W' := @IsSeparated) (s.inf V).ι
      (terminal.from _) inferInstance inferInstance

end SatakeTheory.RankOne.AlgebraicGeometry

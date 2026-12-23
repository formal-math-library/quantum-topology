import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Mukai.PoincareKernel

/-!
# The derived direct image of the Poincaré bundle

For the dual `(B, P)` of an abelian variety `A` of dimension `g`, `B` of dimension `g`, the
derived direct image of `P` to `B` is the structure sheaf of the origin placed in degree `g`.

## Main results

* `AlgebraicGeometry.nonempty_derivedPushforward_poincare_iso`, and the same with suffix
  `_of_trivialLocus` for a family in `Pic⁰` trivial exactly along the origin.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  Limits

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open SatakeTheory.RankOne _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] {A B : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] [GrpObj B] [IsAbelianVariety B] (P : RigidifiedLineBundle η[A] B)
  [B.left.IsSeparated] [QuasiCompact (snd A B).left] [QuasiSeparated (snd A B).left]
  [IsClosedImmersion (η[B]).left] {κ : Type} [LinearOrder κ] [Fintype κ]
  {U : κ → (A ⊗ B).left.Opens} [∀ s : Finset κ, QuasiCompact (s.inf U).ι]
  [HasDerivedCategory.{w} (qcProp (A ⊗ B).left).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp B.left).FullSubcategory]
  (hUf : ∀ s : Finset κ, s.Nonempty → ∀ W : B.left.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ (snd A B).left ⁻¹ᵁ W))
  {g : ℕ}
  (hg : topologicalKrullDim A.left = g) (hB : topologicalKrullDim B.left = g)
  (hU : ⨆ i, U i = ⊤)

variable (hpic : HasPicZeroFibres P.bundle.1)
  (htriv : ∀ (T : Over (Spec (CommRingCat.of k))) (f : T ⟶ B),
    Nonempty ((P.pullback f).bundle.1 ≅ SheafOfModules.unit (A ⊗ T).left.ringCatSheaf) → f = 1)
  (hone : Nonempty ((P.pullback (1 : 𝟙_ _ ⟶ B)).bundle.1 ≅
    SheafOfModules.unit (A ⊗ 𝟙_ _).left.ringCatSheaf))

include hpic htriv hone hg hB hU in
/-- The derived direct image of a family in `Pic⁰` trivial exactly along the origin is the
structure sheaf of the origin in degree `g`. -/
theorem nonempty_derivedPushforward_poincare_iso_of_trivialLocus
    (P' : (qcProp (A ⊗ B).left).FullSubcategory) (hP' : P'.obj = P.bundle.1) :
    Nonempty ((derivedPushforward (snd A B).left U hUf).obj
        ((DerivedCategory.singleFunctor _ 0).obj P') ≅
      (DerivedCategory.singleFunctor _ (g : ℤ)).obj ((qcPushforward (η[B]).left).obj
        ⟨SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf,
          isQuasicoherent_unit (Spec (CommRingCat.of k))⟩)) := by
  have hUf' (i : κ) (W : B.left.Opens) (hW : IsAffineOpen W) :
      IsAffineOpen (U i ⊓ (snd A B).left ⁻¹ᵁ W) := by
    simpa using hUf {i} (Finset.singleton_nonempty i) W hW
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  obtain ⟨z⟩ : Nonempty (Spec (CommRingCat.of k)) := inferInstance
  obtain ⟨W, hW, hzW, -⟩ := exists_isAffineOpen_mem_and_subset (U := (⊤ : B.left.Opens))
    (x := (η[B]).left z) trivial
  have hWe : ⊤ ≤ (η[B]).left ⁻¹ᵁ W := fun z' _ ↦ by
    obtain rfl := Subsingleton.elim (α := Spec (CommRingCat.of k)) z' z
    exact hzW
  obtain ⟨P₀, hP₀⟩ := P'
  subst hP'
  refine nonempty_iso_qcPushforward_of_heq (T := Spec (CommRingCat.of k))
    (T' := (𝟙_ (Over (Spec (CommRingCat.of k)))).left) rfl (e := (η[B]).left) HEq.rfl
    (M := ⟨SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf,
      isQuasicoherent_unit (Spec (CommRingCat.of k))⟩)
    (M' := ⟨SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf,
      isQuasicoherent_unit (Spec (CommRingCat.of k))⟩) HEq.rfl
    (DerivedCategory.singleFunctor _ g) ?_
  refine nonempty_derivedPushforward_iso_point (K := CommRingCat.of k) (snd A B).left U hUf _
    B.hom (η[B]).left (Over.w η[B]) z g
    (fun V hV q hq ↦ isZero_homology_cechOver_poincare_of_trivialLocus P hUf' hpic htriv hone hg hB
      hU hV q hq)
    (fun V hV hzV ↦ isZero_homology_cechOver_poincare_of_notMem_of_trivialLocus P hUf' hpic htriv
      hg hU hV z hzV g)
    hW hWe (isZero_and_nonempty_homology_cechOver_poincare_of_trivialLocus P hUf' hpic htriv
      hone hg hB hU hW hWe).2

variable (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

include hP hT hg hB hU in
/-- **The cohomology of the Poincaré bundle.** Its derived direct image to the dual is the
structure sheaf of the origin in degree `g`. -/
theorem nonempty_derivedPushforward_poincare_iso
    (P' : (qcProp (A ⊗ B).left).FullSubcategory) (hP' : P'.obj = P.bundle.1) :
    Nonempty ((derivedPushforward (snd A B).left U hUf).obj
        ((DerivedCategory.singleFunctor _ 0).obj P') ≅
      (DerivedCategory.singleFunctor _ (g : ℤ)).obj ((qcPushforward (η[B]).left).obj
        ⟨SheafOfModules.unit (Spec (CommRingCat.of k)).ringCatSheaf,
          isQuasicoherent_unit (Spec (CommRingCat.of k))⟩)) :=
  nonempty_derivedPushforward_poincare_iso_of_trivialLocus P hUf hg hB hU hP.hasPicZeroFibres
    (fun _ _ ↦ hP.eq_one_of_pullback_iso_unit hT) (hP.nonempty_pullback_one_iso_unit hT _) P' hP'

end SatakeTheory.RankOne.AlgebraicGeometry

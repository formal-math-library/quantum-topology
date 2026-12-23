/-
The theories on cellular surfaces that theories on the chains on moduli spaces give.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Proofs.Caps

/-!
# Cellular theories of theories on chains on moduli spaces

A theory on the chains on moduli spaces of open surfaces gives a theory on the cellular category of
open surfaces, by restriction and derived push-forward along the functors that join the two
categories.  The derived extensions of both theories to surfaces with circles have the same homology
at objects that have caps with the same rims.

## Main definitions

* `StatementNotions.OpenModuli.cellularTheory`

## Main results

* `StatementNotions.OpenModuli.exists_areHomotopyInverse_cellularTheory`
* `StatementNotions.OpenModuli.hasTor_cellularTheory_iff`
-/

open CategoryTheory ChainFactorization ChainFactorization.DerivedExtension
open ChainFactorization.ClosedSector DGSymmetricMonoidalCategory

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedCategory
open SurfaceFamily (detOrientationTheory orientationTheory isSmooth_orientationTheory)

section Functors

variable {K : Type u} [Field K] [CharZero K] {A : Type u} [Category.{u} A] [Preadditive A]
  [Linear K A] [ChainDGCategory K A] [DGSymmetricMonoidalCategory K A] [HasFiniteSymm K A]
  {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B] [ChainDGCategory K B]
  [DGSymmetricMonoidalCategory K B] {f : DGSymmetricMonoidalFunctor K A B} (s : Splitting f)
  (hobj : Function.Surjective f.obj) (hf : IsQuasiFullyFaithful f)

omit [CharZero K] [HasFiniteSymm K A] in
/-- Quasi-isomorphic modules have the same homology. -/
theorem hasHomology_iff_of_quasiIso {M N : LeftModule.{u, u, u, u} K A} {φ : M ⟶ N}
    (hφ : quasiIso φ) (a : A) {H : ℤ → ModuleCat.{u} K} :
    HasHomology M.toComplexFamily a H ↔ HasHomology N.toComplexFamily a H :=
  ⟨fun h => h.map φ.app_mem (hφ a), fun h => h.comap φ.app_mem (hφ a)⟩

/-- The derived push-forward of theories along a functor that is onto on objects and a
quasi-isomorphism on complexes of morphisms. -/
def derivedPushforward : FieldTheory.{u, u, u, u} K A ⥤ FieldTheory.{u, u, u, u} K B :=
  theoryResolution (barFlatResolution K A) ⋙ theoryPushforward s (isHSplit_inducedModule s hobj hf)

/-- Derived push-forwards of theories keep derived tensor products. -/
theorem hasTor_derivedPushforward_iff {X : ContravariantFunctor.{u, u, u, u} K A}
    {Y : ContravariantFunctor.{u, u, u, u} K B} {H : ℤ → ModuleCat.{u} K}
    (h : ∀ {Φ : LeftModule.{u, u, u, u} K A} {Ψ : LeftModule.{u, u, u, u} K B}
      {φ : Φ ⟶ (restrict f).obj Ψ}, quasiIso φ → (HasTor X Φ H ↔ HasTor Y Ψ H))
    (Φ : FieldTheory.{u, u, u, u} K A) :
    HasTor X Φ.obj H ↔ HasTor Y ((derivedPushforward s hobj hf).obj Φ).obj H :=
  (hasTor_congr (barFlatResolution K A) ((barFlatResolution K A).quasiIso_ε Φ.obj)).symm.trans
    (h (quasiIso_inducedEta s hf ((barFlatResolution K A).isFlat Φ.obj)))

omit [CharZero K] [HasFiniteSymm K A] in
/-- Restrictions of theories keep derived tensor products. -/
theorem hasTor_restrictTheory_iff {X : ContravariantFunctor.{u, u, u, u} K A}
    {Y : ContravariantFunctor.{u, u, u, u} K B} {H : ℤ → ModuleCat.{u} K}
    (h : ∀ {Φ : LeftModule.{u, u, u, u} K A} {Ψ : LeftModule.{u, u, u, u} K B}
      {φ : Φ ⟶ (restrict f).obj Ψ}, quasiIso φ → (HasTor X Φ H ↔ HasTor Y Ψ H))
    (Ψ : FieldTheory.{u, u, u, u} K B) :
    HasTor X ((restrictTheory f (isHSplit_of_splitting s)).obj Ψ).obj H ↔ HasTor Y Ψ.obj H :=
  h (quasiIso_of_isIso (𝟙 ((restrict f).obj Ψ.obj)))

omit [CharZero K] [HasFiniteSymm K A] in
/-- Restrictions have the same values. -/
theorem hasHomology_restrict_iff {E : LeftModule.{u, u, u, u} K B} {a : A}
    {H : ℤ → ModuleCat.{u} K} : HasHomology ((restrict f).obj E).toComplexFamily a H ↔
      HasHomology E.toComplexFamily (f.obj a) H := .rfl

/-- Derived push-forwards of theories have the same values, up to quasi-isomorphism. -/
theorem hasHomology_derivedPushforward_iff {H : ℤ → ModuleCat.{u} K}
    (Φ : FieldTheory.{u, u, u, u} K A) (a : A) : HasHomology Φ.obj.toComplexFamily a H ↔
      HasHomology ((derivedPushforward s hobj hf).obj Φ).obj.toComplexFamily (f.obj a) H :=
  (hasHomology_iff_of_quasiIso ((barFlatResolution K A).quasiIso_ε Φ.obj) a).symm.trans
    ((hasHomology_iff_of_quasiIso
      (quasiIso_inducedEta s hf ((barFlatResolution K A).isFlat Φ.obj)) a).trans
        hasHomology_restrict_iff)

end Functors

variable (K : Type u) [Field K] [CharZero K] (d : ℤ) (L : Type u)

/-- **The theory on cellular surfaces** of a theory on the chains on moduli spaces. -/
def cellularTheory : FieldTheory.{u, u, u, u} K (ModuliChains K d L) ⥤ OpenTCFT K d L :=
  let D := (Universal.contraction L K d).discSystem
  derivedPushforward (ModuliChains.toClassesSplitting K d L)
      (ModuliChains.surjective_toClasses_obj K d L)
      (ModuliChains.isQuasiFullyFaithful_toClasses K d L) ⋙
    restrictTheory _ (isHSplit_of_splitting (orientedFamilyMap L).functor.splitting) ⋙
    restrictTheory _ (isHSplit_of_splitting
      (flaggedSurfacesToSurfaces (orientationTheory L)).splitting) ⋙
    derivedPushforward (flaggedSurfacesToFlags (orientationTheory L)).splitting
      (flaggedSurfacesToFlags (orientationTheory L)).surjective_obj
      (isQuasiFullyFaithful_flaggedSurfacesToFlags d) ⋙
    restrictTheory _ (isHSplit_of_splitting D.splitting)

/-- Theories on the chains on moduli spaces and on the cellular category are equivalent up to
quasi-isomorphism. -/
theorem exists_areHomotopyInverse_cellularTheory :
    ∃ G, AreHomotopyInverse (theoryQuasiIso.{u, u, u, u} K (ModuliChains K d L))
      (theoryQuasiIso K (Open K d L)) (cellularTheory K d L) G := by
  let T := orientationTheory L
  have h₁ := areHomotopyInverse_restrictTheory (ModuliChains.toClassesSplitting K d L)
    (barFlatResolution K _) (ModuliChains.surjective_toClasses_obj K d L)
    (ModuliChains.isQuasiFullyFaithful_toClasses K d L)
  have h₂ := areHomotopyInverse_restrictTheory (orientedFamilyMap L).functor.splitting
    (barFlatResolution K _) (orientedFamilyMap L).functor.surjective_obj
    ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective (K := K) (d := d)
      bijective_classMap_orientedFamilyMap)
  have h₃ := areHomotopyInverse_restrictTheory (flaggedSurfacesToSurfaces T).splitting
    (barFlatResolution K _) (flaggedSurfacesToSurfaces T).surjective_obj
    (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (K := K) (isSmooth_orientationTheory L) d)
  have h₄ := areHomotopyInverse_restrictTheory (flaggedSurfacesToFlags T).splitting
    (barFlatResolution K _) (flaggedSurfacesToFlags T).surjective_obj
    (isQuasiFullyFaithful_flaggedSurfacesToFlags (K := K) d)
  have h₅ := areHomotopyInverse_restrictTheory
    (Universal.contraction L K d).discSystem.splitting (barFlatResolution K _)
    (Universal.contraction L K d).discSystem.surjective_functor_obj isQuasiFullyFaithful_discSystem
  exact ⟨_, AreHomotopyInverse.comp h₁ (AreHomotopyInverse.comp (AreHomotopyInverse.symm h₂)
    (AreHomotopyInverse.comp (AreHomotopyInverse.symm h₃)
      (AreHomotopyInverse.comp h₄ (AreHomotopyInverse.symm h₅))))⟩

variable {K d L} {β : OpenBoundary L}

/-- The cellular theory has the same values, up to quasi-isomorphism. -/
theorem hasHomology_cellularTheory_iff (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L))
    {H : ℤ → ModuleCat.{u} K} : HasHomology Φ.obj.toComplexFamily ⟨β⟩ H ↔
      HasHomology ((cellularTheory K d L).obj Φ).obj.toComplexFamily (openObj K d β) H := by
  let T := orientationTheory L
  let Φ₁ := (derivedPushforward (ModuliChains.toClassesSplitting K d L)
    (ModuliChains.surjective_toClasses_obj K d L)
    (ModuliChains.isQuasiFullyFaithful_toClasses K d L)).obj Φ
  let Φ₂ := (restrictTheory _ (isHSplit_of_splitting
    (orientedFamilyMap L).functor.splitting)).obj Φ₁
  let Φ₃ := (restrictTheory _ (isHSplit_of_splitting
    (flaggedSurfacesToSurfaces T).splitting)).obj Φ₂
  let Φ₄ := (derivedPushforward (flaggedSurfacesToFlags T).splitting
    (flaggedSurfacesToFlags T).surjective_obj
    (isQuasiFullyFaithful_flaggedSurfacesToFlags d)).obj Φ₃
  have h₁ : HasHomology Φ.obj.toComplexFamily ⟨β⟩ H ↔ HasHomology Φ₁.obj.toComplexFamily ⟨β⟩ H :=
    hasHomology_derivedPushforward_iff (ModuliChains.toClassesSplitting K d L) _ _ Φ ⟨β⟩
  have h₂ : HasHomology Φ₂.obj.toComplexFamily ⟨β⟩ H ↔ HasHomology Φ₁.obj.toComplexFamily ⟨β⟩ H :=
    .rfl
  have h₃ : HasHomology Φ₃.obj.toComplexFamily ⟨β⟩ H ↔ HasHomology Φ₂.obj.toComplexFamily ⟨β⟩ H :=
    .rfl
  have h₄ : HasHomology Φ₃.obj.toComplexFamily ⟨β⟩ H ↔ HasHomology Φ₄.obj.toComplexFamily ⟨β⟩ H :=
    hasHomology_derivedPushforward_iff (flaggedSurfacesToFlags T).splitting _ _ Φ₃ ⟨β⟩
  have h₅ : HasHomology ((restrictTheory _ (isHSplit_of_splitting
      (Universal.contraction L K d).discSystem.splitting)).obj Φ₄).obj.toComplexFamily
        (openObj K d β) H ↔ HasHomology Φ₄.obj.toComplexFamily ⟨β⟩ H := .rfl
  exact h₁.trans (h₂.symm.trans (h₃.symm.trans (h₄.trans h₅.symm)))

variable {B : Type u} [Category.{u} B] [Preadditive B] [Linear K B]
  [ChainDGCategory K B] [DGSymmetricMonoidalCategory K B]
  {i : DGSymmetricMonoidalFunctor K (ModuliChains K d L) B} {b : B} {e : OpenClosed K d L}
  {J : Set (Fin β.1.numOpen)} {k : ℤ}

/-- **The derived extensions of a theory on the chains on moduli spaces and of its cellular theory**
have the same homology at objects that have caps with the same rims. -/
theorem hasTor_cellularTheory_iff
    (hi : ∀ a a' : ModuliChains K d L, Function.Bijective (i.map : (a ⟶ a') → _))
    {α : b ⟶ i.obj ⟨β⟩} (h : IsModuliCap J k α)
    {ε : e ⟶ (openInclusion K d L).obj (openObj K d β)} (g : IsCellCap J k ε)
    (Φ : FieldTheory.{u, u, u, u} K (ModuliChains K d L)) {H : ℤ → ModuleCat.{u} K} :
    HasTor (homFunctor i b) Φ.obj H ↔
      HasTor (homFunctor (openInclusion K d L) e) ((cellularTheory K d L).obj Φ).obj H := by
  let T := orientationTheory L
  let D := (Universal.contraction L K d).discSystem
  have h₁ := hasTor_derivedPushforward_iff (H := H) (ModuliChains.toClassesSplitting K d L)
    (ModuliChains.surjective_toClasses_obj K d L)
    (ModuliChains.isQuasiFullyFaithful_toClasses K d L)
    (fun hφ => h.hasTor_iff (ModuliChains.toClassesSplitting K d L) hi (ChainDGCategory.id_mem _)
      (barFlatResolution K _) (barFlatResolution K _) (ModuliChains.surjective_toClasses_obj K d L)
      (ModuliChains.isQuasiFullyFaithful_toClasses K d L) hφ) Φ
  have h₂ := fun Ψ => hasTor_restrictTheory_iff (H := H) (K := K)
    (orientedFamilyMap L).functor.splitting (fun hφ => Sieve.hasTor_chains_iff (d := d)
      (orientedFamilyMap L).functor ((orientedFamilyMap L).functor.isQuasiFullyFaithful_of_bijective
        bijective_classMap_orientedFamilyMap) (orientedFamilyMap_mem_iff J) hφ k) Ψ
  have h₃ := fun Ψ => hasTor_restrictTheory_iff (H := H) (K := K)
    (flaggedSurfacesToSurfaces T).splitting (fun hφ => Sieve.hasTor_chains_iff (d := d)
      (flaggedSurfacesToSurfaces T)
      (isQuasiFullyFaithful_flaggedSurfacesToSurfaces (isSmooth_orientationTheory L) d)
      (flaggedSurfacesToSurfaces_mem_iff T J) hφ k) Ψ
  have h₄ := hasTor_derivedPushforward_iff (H := H) (K := K) (flaggedSurfacesToFlags T).splitting
    (flaggedSurfacesToFlags T).surjective_obj (isQuasiFullyFaithful_flaggedSurfacesToFlags d)
    (fun hφ => Sieve.hasTor_chains_iff (flaggedSurfacesToFlags T)
      (isQuasiFullyFaithful_flaggedSurfacesToFlags d) (flaggedSurfacesToFlags_mem_iff T J) hφ k)
  have h₅ := fun Ψ => hasTor_restrictTheory_iff (H := H) D.splitting (fun hφ => g.hasTor_iff
    D.splitting (bijective_map_openInclusion K d L) (ChainDGCategory.id_mem _)
    (barFlatResolution K _) (barFlatResolution K _) D.surjective_functor_obj
    isQuasiFullyFaithful_discSystem hφ) Ψ
  exact h₁.trans ((h₂ _).symm.trans ((h₃ _).symm.trans ((h₄ _).trans (h₅ _).symm)))

end StatementNotions.OpenModuli

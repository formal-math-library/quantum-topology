import Canon.Lemmas.EtaleDuality.Scalars.Coextend
import Canon.Lemmas.EtaleDuality.Scalars.Divisible
import Canon.Lemmas.WeightDuality.SheafScalars

/-!
# Sheaves of extensions and the part that a scalar kills

Let `a` be a regular element of a ring `R`, and `Q` a sheaf of `R`-modules on which multiplication
by `a` is surjective, with kernel `N`. For a complex `M` of sheaves of `R ⧸ a`-modules, the sheaves
`Ext^j(M, Q)` over `R` are the sheaves `Ext^j(M, N)` over `R ⧸ a`.

## Main results

* `WebsterWilliamson.essImage_restrictSheafScalars`: a sheaf that `a` kills is a sheaf of
  `R ⧸ a`-modules.
* `WebsterWilliamson.nonempty_extSheaf_iso`: the sheaves of extensions.
-/

open CategoryTheory DerivedCategory Limits Opposite
open ComparisonTheorems.GeometricCanonicalBasis EtaleDuality

noncomputable section

attribute [local instance] commShiftRightDerivedFunctorPlus

namespace WebsterWilliamson

variable {C : Type 1} [Category.{0} C] (J : GrothendieckTopology C) {R : Type} [CommRing R] {a : R}

/-- The sheaves of `R ⧸ a`-modules are killed by `a`. -/
theorem smul_id_restrictSheafScalars (N : Sheaf J (ModuleCat.{0} (R ⧸ Ideal.span {a}))) :
    a • 𝟙 ((restrictSheafScalars J R (R ⧸ Ideal.span {a})).obj N) = 0 := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)))
  exact (congrArg (fun b : R ⧸ Ideal.span {a} ↦ b • (show N.obj.obj U from x))
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self a))).trans (zero_smul _ _)

instance : (restrictSheafScalars J R (R ⧸ Ideal.span {a})).Full := by
  have := StableSystemCat.full_restrictScalars.{0} (f := Ideal.Quotient.mk (Ideal.span {a}))
    Ideal.Quotient.mk_surjective
  exact inferInstanceAs
    (sheafCompose J (ModuleCat.restrictScalars.{0} (Ideal.Quotient.mk (Ideal.span {a})))).Full

/-- The sheaves of modules that `a` kills are sheaves of modules over `R ⧸ a`. -/
theorem essImage_restrictSheafScalars {M : Sheaf J (ModuleCat.{0} R)} (hM : a • 𝟙 M = 0) :
    (restrictSheafScalars J R (R ⧸ Ideal.span {a})).essImage M := by
  have := StableSystemCat.full_restrictScalars.{0} (f := Ideal.Quotient.mk (Ideal.span {a}))
    Ideal.Quotient.mk_surjective
  refine Sheaf.essImage_sheafCompose _ (fun P ↦ Presheaf.isSheaf_of_isSheaf_comp _ _ _) fun U ↦
    StableSystemCat.exists_restrictScalars_iso _ ((Ideal.span_singleton_le_iff_mem _).2
      (Module.mem_annihilator.2 fun x ↦ ?_))
  exact congr(($hM).hom.app U x)

variable [EssentiallySmall.{0} C]

/-- Multiplication by a regular element is surjective on injective sheaves. -/
theorem epi_smul_id_of_mem_nonZeroDivisors (ha : a ∈ nonZeroDivisors R)
    (I : Sheaf J (ModuleCat.{0} R)) [Injective I] : Epi (a • 𝟙 I) := by
  have h : ObjectProperty.IsSeparating (.ofObj fun _ : Unit ↦ ModuleCat.of R R) := fun M N f g h ↦
    ModuleCat.hom_ext (LinearMap.ext fun x ↦ by
      simpa using congr(($(h _ ⟨()⟩ (ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)))) (1 : R)))
  refine epi_smul_id_of_injective (Sheaf.isSeparating J h) ?_ I
  rintro _ ⟨U, -⟩
  let P := Presheaf.freeYoneda U (ModuleCat.of R R)
  have (W : Cᵒᵖ) : Mono ((a • 𝟙 P).app W) := mono_smul_id_sigma
    ((ModuleCat.mono_iff_injective _).2 fun _ _ ↦ (mul_cancel_left_mem_nonZeroDivisors ha).1)
  have : Mono (a • 𝟙 P) := NatTrans.mono_of_mono_app _
  let F := presheafToSheaf J (ModuleCat.{0} R)
  have : F.Linear R := ComplementaryLemmas.linear_leftAdjoint (sheafificationAdjunction _ _)
  exact ((F.map_smul _ _).trans (congrArg (a • ·) (F.map_id P))) ▸ F.map_mono (a • 𝟙 P)

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [HasDerivedCategory (Sheaf J (ModuleCat.{0} (R ⧸ Ideal.span {a})))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} (R ⧸ Ideal.span {a}))))]

/-- If multiplication by `a` is surjective on `Q` with kernel `N`, then the sheaves of extensions of
a complex of `R ⧸ a`-modules by `Q` over `R` are those by `N` over `R ⧸ a`. -/
theorem nonempty_extSheaf_iso (ha : a ∈ nonZeroDivisors R) {Q : Sheaf J (ModuleCat.{0} R)}
    {N : Sheaf J (ModuleCat.{0} (R ⧸ Ideal.span {a}))} {i : (restrictSheafScalars J R _).obj N ⟶ Q}
    {w : i ≫ (a • 𝟙 Q) = 0} (hS : (ShortComplex.mk i (a • 𝟙 Q) w).ShortExact) (j : ℤ)
    (M : Plus (Sheaf J (ModuleCat.{0} (R ⧸ Ideal.span {a})))) :
    Nonempty (((extSheaf J R j).obj (op ((restrictSheafScalars J R _).mapDerivedPlus.obj M))).obj
        ((Plus.singleFunctor _ 0).obj Q) ≅ (restrictSheafScalars J R _).obj
          (((extSheaf J _ j).obj (op M)).obj ((Plus.singleFunctor _ 0).obj N))) := by
  let adj := restrictCoextendSheafAdj J R (R ⧸ Ideal.span {a})
  have h := isExactOnInjectives_counit adj
    (β := Linear.toCatCenter R (Sheaf J (ModuleCat.{0} R)) a)
    (smul_id_restrictSheafScalars J) (fun _ ↦ essImage_restrictSheafScalars J)
    fun I _ ↦ epi_smul_id_of_mem_nonZeroDivisors J ha I
  obtain ⟨e⟩ := nonempty_rightDerivedFunctorPlus_kernel_iso h hS
  let T := (coextendSheafScalars J R (R ⧸ Ideal.span {a})).rightDerivedFunctorPlus
  let e' := (T.commShiftIso j).app ((Plus.singleFunctor _ 0).obj Q) ≪≫ (shiftFunctor _ j).mapIso e
  exact ⟨(sheafMapsScalarIso J adj _).app (op M) ≪≫ (restrictSheafScalars J R _).mapIso
    (((sheafMaps J _).mapIso e').app (op M))⟩

end WebsterWilliamson

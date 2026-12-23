import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenExtension
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Filtration
import Canon.StatementNotions.WebsterWilliamson.Charts.LocallyConstant
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful

/-!
# The cohomology of iterated extensions

Complexes of sheaves on a quotient stack are extended, one after the other, from the open substacks
where semi-invariant functions are invertible. On the intersection of these substacks the result has
the cohomology of the given complex.

## Main results

* `WebsterWilliamson.isZero_extension_iff`: the extension by zero of a restriction is zero if and
  only if the restriction of the cohomology is.
* `WebsterWilliamson.QuotientStack.nonempty_foldr_iso`: the cohomology of an iterated extension.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson Pretriangulated

noncomputable section

namespace WebsterWilliamson

open Charts

section Exact

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B]

theorem isZero_iff_homology (X : Plus A) :
    IsZero X ↔ ∀ n, IsZero ((Plus.homologyFunctor A n).obj X) := by
  refine ⟨fun h n ↦ (Plus.homologyFunctor A n).map_isZero h, fun h ↦ ?_⟩
  have : IsIso (0 : X ⟶ X) := (Plus.isIso_iff _).2 fun n ↦
    ⟨0, (h n).eq_of_src _ _, (h n).eq_of_src _ _⟩
  exact (isIsoZero_iff_source_target_isZero X X).1 this |>.1

theorem isZero_rightDerived_iff (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] [EnoughInjectives A] (X : Plus A) :
    IsZero (T.rightDerivedFunctorPlus.obj X) ↔
      ∀ n, IsZero (T.obj ((Plus.homologyFunctor A n).obj X)) := by
  rw [(T.rightDerivedPlusIsoOfExact.app X).isZero_iff, isZero_iff_homology]
  exact forall_congr' fun n ↦ ((T.mapDerivedPlusHomologyIso n).app X).isZero_iff

omit [HasDerivedCategory B]

variable {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  {T : Triangle (Plus A)} (hT : T ∈ distTriang (Plus A))

include hT

/-- If an exact functor kills the cohomology of the first object of a distinguished triangle, then
it inverts the cohomology of the second map. -/
theorem isIso_map_homology_mor₂ (h : ∀ n, IsZero (G.obj ((Plus.homologyFunctor A n).obj T.obj₁)))
    (n : ℤ) : IsIso (G.map ((Plus.homologyFunctor A n).map T.mor₂)) := by
  have hT' := Plus.ι.map_distinguished T hT
  have h₂ := (HomologySequence.exact₂ _ hT' n).map G
  have h₃ := (HomologySequence.exact₃ _ hT' n (n + 1)).map G
  have : Mono (G.map ((Plus.homologyFunctor A n).map T.mor₂)) :=
    h₂.mono_g ((h n).eq_of_src _ _)
  have : Epi (G.map ((Plus.homologyFunctor A n).map T.mor₂)) :=
    h₃.epi_f ((h (n + 1)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- If an exact functor kills the cohomology of the third object of a distinguished triangle, then
it inverts the cohomology of the first map. -/
theorem isIso_map_homology_mor₁ (h : ∀ n, IsZero (G.obj ((Plus.homologyFunctor A n).obj T.obj₃)))
    (n : ℤ) : IsIso (G.map ((Plus.homologyFunctor A n).map T.mor₁)) := by
  have hT' := Plus.ι.map_distinguished T hT
  have h₁ := (HomologySequence.exact₁ _ hT' (n - 1) n).map G
  have h₂ := (HomologySequence.exact₂ _ hT' n).map G
  have : Mono (G.map ((Plus.homologyFunctor A n).map T.mor₁)) :=
    h₁.mono_g ((h (n - 1)).eq_of_src _ _)
  have : Epi (G.map ((Plus.homologyFunctor A n).map T.mor₁)) :=
    h₂.epi_f ((h n).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end Exact

section Split

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

variable (A) in
/-- An object in degree zero is its cohomology in degree zero. -/
def homologySingleIso : Plus.singleFunctor A 0 ⋙ Plus.homologyFunctor A 0 ≅ 𝟭 A :=
  singleFunctorCompHomologyFunctorIso A 0

variable (A) in
/-- A shift of a complex shifts the degrees of its cohomology. -/
def homologyShiftIso (d n : ℤ) :
    shiftFunctor (Plus A) d ⋙ Plus.homologyFunctor A n ≅ Plus.homologyFunctor A (d + n) :=
  (Plus.homologyFunctor A 0).shiftIso d n (d + n) rfl

end Split

section Open

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] {E R : B ⥤ A} {L : A ⥤ B}
  (adj : E ⊣ L) (adj' : L ⊣ R) [∀ Y, Mono (adj.counit.app Y)] [IsIso adj'.counit] [E.Additive]
  [L.Additive]

include adj adj'

variable [HasDerivedCategory A] [EnoughInjectives A]

/-- The extension by zero of the restriction is zero if the restriction of the cohomology is. -/
theorem isZero_extension_iff (X : Plus A) : IsZero ((L ⋙ E).rightDerivedFunctorPlus.obj X) ↔
    ∀ n, IsZero (L.obj ((Plus.homologyFunctor A n).obj X)) := by
  obtain ⟨_, _⟩ := exact_comp_extension adj adj'
  have : IsIso adj.unit :=
    (Adjunction.Triple.mk adj adj').isIso_unit_iff_isIso_counit.2 inferInstance
  rw [isZero_rightDerived_iff]
  exact forall_congr' fun n ↦ ⟨fun h ↦ (L.map_isZero h).of_iso (asIso (adj.unit.app _)),
    fun h ↦ E.map_isZero h⟩

variable [R.Additive]

/-- A complex without derived direct image has zero restriction. -/
theorem isZero_extension_of_directImage {X : Plus A}
    (h : IsZero ((L ⋙ R).rightDerivedFunctorPlus.obj X)) :
    IsZero ((L ⋙ E).rightDerivedFunctorPlus.obj X) := by
  let := (L ⋙ E).rightDerivedPlusCommShift
  have := (L ⋙ E).isTriangulated_rightDerivedFunctorPlus
  obtain ⟨-, -, ⟨e⟩, -⟩ := nonempty_openExtension_comp_iso adj adj'
  exact ((L ⋙ E).rightDerivedFunctorPlus.map_isZero h).of_iso (e.app X).symm

variable {B' : Type*} [Category* B'] [Abelian B'] {G : A ⥤ B'} [G.Additive]

omit [R.Additive] in
/-- The cohomology of the extension by zero of the restriction of a complex. -/
theorem nonempty_homology_extension_iso (X : Plus A) (n : ℤ) :
    Nonempty ((Plus.homologyFunctor A n).obj ((L ⋙ E).rightDerivedFunctorPlus.obj X) ≅
      E.obj (L.obj ((Plus.homologyFunctor A n).obj X))) := by
  obtain ⟨_, _⟩ := exact_comp_extension adj adj'
  exact ⟨(Plus.homologyFunctor A n).mapIso ((L ⋙ E).rightDerivedPlusIsoOfExact.app X) ≪≫
    ((L ⋙ E).mapDerivedPlusHomologyIso n).app X⟩

omit [R.Additive] [G.Additive] in
/-- A functor that kills the cohomology of a complex kills the cohomology of the extension by zero
of its restriction. -/
theorem isZero_homology_extension [G.PreservesMonomorphisms] {X : Plus A} {n : ℤ}
    (h : IsZero (G.obj ((Plus.homologyFunctor A n).obj X))) :
    IsZero (G.obj ((Plus.homologyFunctor A n).obj ((L ⋙ E).rightDerivedFunctorPlus.obj X))) :=
  (h.of_mono (G.map (adj.counit.app ((Plus.homologyFunctor A n).obj X)))).of_iso
    (G.mapIso (nonempty_homology_extension_iso adj adj' X n).some)

variable [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (hG : ∀ M, IsZero (L.obj M) → IsZero (G.obj M))

include hG

omit [R.Additive] in
/-- The cohomology of an extension by zero, on the open part. -/
theorem nonempty_extension_iso (X : Plus A) (n : ℤ) :
    Nonempty (G.obj ((Plus.homologyFunctor A n).obj ((L ⋙ E).rightDerivedFunctorPlus.obj X)) ≅
      G.obj ((Plus.homologyFunctor A n).obj X)) := by
  have h := isLocalisation_extension adj adj'
  obtain ⟨δ, hδ⟩ := h.1 X
  have := isIso_map_homology_mor₁ hδ
    (fun n ↦ hG _ ((isZero_extension_iff adj adj' _).1 (h.2.1 X) n)) n
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- The cohomology of a derived direct image, on the open part. -/
theorem nonempty_directImage_iso (X : Plus A) (n : ℤ) :
    Nonempty (G.obj ((Plus.homologyFunctor A n).obj ((L ⋙ R).rightDerivedFunctorPlus.obj X)) ≅
      G.obj ((Plus.homologyFunctor A n).obj X)) := by
  have h := isLocalisation_directImage adj adj'
  obtain ⟨δ, hδ⟩ := h.1 X
  have := isIso_map_homology_mor₂ hδ (fun n ↦ hG _ ((isZero_extension_iff adj adj' _).1
    (isZero_extension_of_directImage adj adj' (h.2.2 X)) n)) n
  exact ⟨(@asIso _ _ _ _ _ this).symm⟩

end Open

namespace QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] {ι : Type*} {L : List ι}
  {c : ι → SemiInvariant S} {s : ι → Bool}

instance (c : SemiInvariant S) : PreservesFiniteLimits (restriction F R c.openPart) :=
  have := (extensionByZeroAdjunction F R c.openPart).rightAdjoint_preservesLimits
  inferInstance

instance (c : SemiInvariant S) : PreservesFiniteColimits (restriction F R c.openPart) :=
  have := (restrictionAdjunction F R c.openPart).leftAdjoint_preservesColimits
  inferInstance

variable {F R} in
/-- The restriction of a sheaf to an open substack is zero if it has no sections there. -/
theorem isZero_restriction_iff {c : SemiInvariant S}
    {M : WeilSheaf S F R} : IsZero ((restriction F R c.openPart).obj M) ↔
      ∀ p : Chart S F, IsUnit (c.value p.point) → Subsingleton (M.obj.obj (.op p)) := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ ?_⟩
  · let q : (openSubstack F c.openPart).FullSubcategory := ⟨p, hp⟩
    exact ModuleCat.subsingleton_of_isZero
      ((sheafToPresheaf _ _ ⋙ (evaluation _ (ModuleCat.{0} R)).obj (.op q)).map_isZero h)
  · rw [IsZero.iff_id_eq_zero]
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ?_))
    exact (ModuleCat.isZero_iff_subsingleton.2 (h p.unop.obj p.unop.property)).eq_of_src _ _

variable {F R} {Y : Plus (WeilSheaf S F R)} {b : SemiInvariant S}

/-- Where all functions are invertible, an iterated extension has the cohomology of the complex. -/
theorem nonempty_foldr_iso
    (hb : ∀ i ∈ L, ∀ p : Chart S F, IsUnit (b.value p.point) → IsUnit ((c i).value p.point))
    (n : ℤ) : Nonempty ((restriction F R b.openPart).obj ((Plus.homologyFunctor _ n).obj
        (L.foldr (fun i ↦ (extension F R (c i).openPart (s i)).obj) Y)) ≅
      (restriction F R b.openPart).obj ((Plus.homologyFunctor _ n).obj Y)) := by
  induction L with
  | nil => exact ⟨Iso.refl _⟩
  | cons j L ih =>
    obtain ⟨e⟩ := ih fun i hi ↦ hb i (List.mem_cons_of_mem _ hi)
    let Z := L.foldr (fun i ↦ (extension F R (c i).openPart (s i)).obj) Y
    let a := extensionByZeroAdjunction F R (c j).openPart
    let a' := restrictionAdjunction F R (c j).openPart
    have h (M : WeilSheaf S F R)
        (hM : IsZero ((restriction F R (c j).openPart).obj M)) :
        IsZero ((restriction F R b.openPart).obj M) :=
      isZero_restriction_iff.2 fun p hp ↦
        isZero_restriction_iff.1 hM p (hb j List.mem_cons_self p hp)
    suffices h : Nonempty ((restriction F R b.openPart).obj ((Plus.homologyFunctor _ n).obj
        ((extension F R (c j).openPart (s j)).obj Z)) ≅
          (restriction F R b.openPart).obj ((Plus.homologyFunctor _ n).obj Z)) from ⟨h.some ≪≫ e⟩
    cases s j
    · exact nonempty_extension_iso a a' h Z n
    · exact nonempty_directImage_iso a a' h Z n

variable (b) in
theorem isZero_restriction_single {M : WeilSheaf S F R}
    (h : IsZero ((restriction F R b.openPart).obj M)) (n : ℤ) :
    IsZero ((restriction F R b.openPart).obj
      ((Plus.homologyFunctor _ n).obj ((Plus.singleFunctor _ 0).obj M))) := by
  obtain hn | rfl | hn := lt_trichotomy n 0
  · exact (restriction F R b.openPart).map_isZero (Plus.isZero_homology_of_isGE _ 0 n hn)
  · exact h.of_iso ((restriction F R b.openPart).mapIso ((homologySingleIso _).app M))
  · exact (restriction F R b.openPart).map_isZero (Plus.isZero_homology_of_isLE _ 0 n hn)

variable {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} {θ : Aut M}

end QuotientStack

end WebsterWilliamson

import Canon.Lemmas.ComplementaryLemmas.RelativeExt.RightDerived
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Family
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Restriction

/-!
# Sheaves of maps from the module `R / r`

Let `r` be an element of a ring `R` that is not a zero divisor. The sheaf of the maps of degree one
from the values of an exact functor on the module `R / r` is the cokernel of the multiplication by
`r` on the sheaf of the maps from its value on `R`.

## Main results

* `WebsterWilliamson.nonempty_mapsSheaf_source_iso`: maps from the shifts of complexes.
* `WebsterWilliamson.nonempty_mapsSheaf_quotient_iso`
-/

open CategoryTheory DerivedCategory Limits Opposite Pretriangulated

noncomputable section

namespace WebsterWilliamson

/-- Let an exact contravariant functor vanish on an object `X`. Then its value on the cone of an
endomorphism of `X` is the cokernel of the value of the endomorphism on the shift of `X`. -/
theorem nonempty_cokernel_cone_iso {D B : Type*} [Category* D] [Category* B] [Preadditive D]
    [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [Abelian B] {N : Dᵒᵖ ⥤ B} [N.PreservesZeroMorphisms]
    (hN : ∀ T, ∀ hT : T ∈ distTriang D, ((shortComplexOfDistTriangle T hT).op.map N).Exact)
    {X Z : D} {f : X ⟶ X} {g : X ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang D)
    (hX : IsZero (N.obj (op X))) :
    Nonempty (cokernel (N.map (-(shiftFunctor D (1 : ℤ)).map f).op) ≅ N.obj (op Z)) := by
  have h₁ := rot_of_distTriang _ hT
  have : Epi (N.map h.op) := (hN _ h₁).epi_f (hX.eq_of_tgt _ _)
  exact ⟨(colimit.isColimit _).coconePointUniqueUpToIso
    (@ShortComplex.Exact.gIsCokernel _ _ _ _ _ (hN _ (rot_of_distTriang _ h₁)) this)⟩

section

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [CommRing R]

instance : (constantSheaf J (ModuleCat.{0} R)).Linear R where
  map_smul f r := (presheafToSheaf J (ModuleCat.{0} R)).map_smul r ((Functor.const Cᵒᵖ).map f)

instance : PreservesFiniteLimits (constantSheaf J (ModuleCat.{0} R)) :=
  inferInstanceAs (PreservesFiniteLimits (Functor.const Cᵒᵖ ⋙ presheafToSheaf J _))

instance : PreservesFiniteColimits (constantSheaf J (ModuleCat.{0} R)) :=
  inferInstanceAs (PreservesFiniteColimits (Functor.const Cᵒᵖ ⋙ presheafToSheaf J _))

end

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] {J : GrothendieckTopology C}
  {R : Type} [CommRing R] {A : Type*} [Category* A] [Abelian A] [Linear R A] [HasDerivedCategory A]
  [LocallySmall.{0} (Plus A)] {E : C ⥤ A ⥤ A} [∀ X, (E.obj X).Additive]
  [∀ X, PreservesFiniteLimits (E.obj X)] [∀ X, PreservesFiniteColimits (E.obj X)]
  {M : ℤ → (Plus A)ᵒᵖ ⥤ Plus A ⥤ Sheaf J (ModuleCat.{0} R)}
  (hM : ∀ j, M j = (shiftFunctor _ j ⋙ mapsSheaf J R (derivedFamily E)).flip)

include hM

/-- The sheaves of the maps from the shifts of complexes. -/
theorem nonempty_mapsSheaf_source_iso (L : Plus A) {a b j : ℤ} (h : b + a = j) :
    Nonempty ((shiftFunctor _ a).op ⋙ (M j).flip.obj L ≅ (M b).flip.obj L) := by
  let (X : C) : ((derivedFamily E).obj X).CommShift ℤ :=
    inferInstanceAs ((E.obj X).mapDerivedPlus.CommShift ℤ)
  have {X Y : C} (f : X ⟶ Y) : NatTrans.CommShift ((derivedFamily E).map f) ℤ :=
    inferInstanceAs (NatTrans.CommShift (NatTrans.mapDerivedPlus (E.map f)) ℤ)
  rw [hM, hM]
  exact ⟨mapsSheafShift (L⟦j⟧) J (derivedFamily E) (add_neg_cancel a) ≪≫
    (mapsSheaf J R (derivedFamily E)).mapIso ((shiftFunctorAdd' _ j (-a) b (by omega)).symm.app L)⟩

theorem nonempty_mapsSheaf_cokernel_iso [∀ X, (E.obj X).Linear R] {L : Plus A} {U V : A} {r : R}
    {f : U ⟶ U} (hf : f = -(r • 𝟙 U)) {g : U ⟶ V} {w} (hS : (ShortComplex.mk f g w).ShortExact)
    (hL : IsZero (((M 1).obj (op ((Plus.singleFunctor A 0).obj U))).obj L)) :
    Nonempty (((M 1).obj (op ((Plus.singleFunctor A 0).obj V))).obj L ≅
      cokernel (r • 𝟙 (((M 0).obj (op ((Plus.singleFunctor A 0).obj U))).obj L))) := by
  subst hf
  let (X : C) : ((derivedFamily E).obj X).CommShift ℤ :=
    inferInstanceAs ((E.obj X).mapDerivedPlus.CommShift ℤ)
  have (X : C) : ((derivedFamily E).obj X).IsTriangulated :=
    inferInstanceAs (E.obj X).mapDerivedPlus.IsTriangulated
  have (X : C) : ((derivedFamily E).obj X).Linear R :=
    inferInstanceAs ((E.obj X).mapDerivedPlus.Linear R)
  let N := (mapsSheaf J R (derivedFamily E)).obj (L⟦(1 : ℤ)⟧)
  have hN : (M 1).flip.obj L = N := by rw [hM]; rfl
  obtain ⟨i⟩ := nonempty_mapsSheaf_source_iso hM L (a := 1) (b := 0) (j := 1) rfl
  let X := (Plus.singleFunctor A 0).obj U
  let e : ((M 0).obj (op X)).obj L ≅ N.obj (op (X⟦(1 : ℤ)⟧)) :=
    (i.app (op X)).symm ≪≫ (eqToIso hN).app _
  obtain ⟨k⟩ := nonempty_cokernel_cone_iso (N := N) (fun _ hT ↦ exact_mapsSheaf R J _ _ hT)
    (ComplementaryLemmas.CohomologicalFunctor.singleTriangle_distinguished hS)
    (hL.of_iso ((eqToIso hN).symm.app (op X)))
  have h : N.map (-(shiftFunctor _ (1 : ℤ)).map ((Plus.singleFunctor A 0).map (-(r • 𝟙 U)))).op =
      r • 𝟙 _ := by
    rw [Functor.map_neg, Functor.map_neg, neg_neg, Functor.map_smul, Functor.map_smul,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, mapsSheaf_map_smul, op_id,
      N.map_id]
  exact ⟨(eqToIso hN).app _ ≪≫ k.symm ≪≫ cokernelIsoOfEq h ≪≫
    cokernel.mapIso _ _ e.symm e.symm (by simp)⟩

/-- The sheaf of the maps of degree one from the value of an exact functor on the module `R / r`. -/
theorem nonempty_mapsSheaf_quotient_iso [∀ X, (E.obj X).Linear R] {L : Plus A}
    (T : ModuleCat.{0} R ⥤ A) [T.Additive] [T.Linear R] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] {r : R} (hr : ∀ x, r * x = 0 → x = 0)
    (hL : IsZero (((M 1).obj (op ((Plus.singleFunctor A 0).obj (T.obj (.of R R))))).obj L))
    {B : Sheaf J (ModuleCat.{0} R)}
    (e : ((M 0).obj (op ((Plus.singleFunctor A 0).obj (T.obj (.of R R))))).obj L ≅ B) :
    Nonempty (((M 1).obj (op ((Plus.singleFunctor A 0).obj
      (T.obj (.of R (R ⧸ Ideal.span {r})))))).obj L ≅ cokernel (r • 𝟙 B)) := by
  let S := ShortComplex.mk (-(r • 𝟙 (ModuleCat.of R R))) (ModuleCat.ofHom (Ideal.span {r}).mkQ)
    (ModuleCat.hom_ext (LinearMap.ext fun x ↦ (Submodule.Quotient.mk_eq_zero _).2
      (neg_mem (Ideal.mul_mem_right x _ (Ideal.mem_span_singleton_self r)))))
  have hS : S.ShortExact :=
    { exact := (ShortComplex.moduleCat_exact_iff _).2 fun (x : R) hx ↦ by
        obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ((Submodule.Quotient.mk_eq_zero _).1 hx)
        exact ⟨-y, show -(r * -y) = y * r by ring⟩
      mono_f := (ModuleCat.mono_iff_injective S.f).2 ((injective_iff_map_eq_zero _).2 fun x hx ↦
        hr x (neg_eq_zero.1 hx))
      epi_g := (ModuleCat.epi_iff_surjective S.g).2 (Submodule.mkQ_surjective _) }
  have h : T.map (-(r • 𝟙 (ModuleCat.of R R))) = -(r • 𝟙 _) := by
    rw [Functor.map_neg, Functor.map_smul, CategoryTheory.Functor.map_id]
  obtain ⟨i⟩ := nonempty_mapsSheaf_cokernel_iso hM h (hS.map_of_exact T) hL
  exact ⟨i ≪≫ cokernel.mapIso _ _ e e (by simp)⟩

end WebsterWilliamson

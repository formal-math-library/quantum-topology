import Canon.Other.Proofs.Category.Fusion.Subcategory
import Canon.Other.Proofs.Category.NegligibleQuotient.Subcategory
import Canon.Other.Proofs.Category.Ribbon.Subcategory
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Subcategories of the quotient cut out upstairs

Let a family split the quotient of a ribbon category `T` by negligible morphisms, and let `P` be
a class of objects of `T` closed under tensor products, duals and finite sums, to which no member
of the family outside `P` has a non-zero map. Then the images of `P` form a tensor subcategory of
the quotient, which is a quotient subcategory in the sense of `IsQuotientSubcategory`, split by
the members in `P`.

## Main definitions and results

* `Canon.NegligibleQuotient.imageSubcategory`
* `Canon.NegligibleQuotient.isQuotientSubcategory_imageSubcategory`
* `Canon.NegligibleQuotient.isSplittingFamily_imageSubcategory`
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

namespace Canon.NegligibleQuotient

universe v u

variable {k : Type} [Field k] {T : Type u} [Category.{v} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T] [BraidedCategory T]
  [RightRigidCategory T] [RibbonCategory T]

omit [MonoidalPreadditive T] in
/-- The class of the images of `P` is closed under isomorphisms. -/
lemma map_prop_of_iso {P : ObjectProperty T} {Y Y' : NegligibleQuotient T} (e : Y ≅ Y')
    (h : P.map (functor T) Y) : P.map (functor T) Y' :=
  let ⟨X, hX, ⟨i⟩⟩ := h
  ⟨X, hX, ⟨i ≪≫ e⟩⟩

variable [HasFiniteBiproducts T] (P : ObjectProperty T) {ι : Type} {w : ι → T}
  (hs : IsSplittingFamily k fun a => (functor T).obj (w a))
  (hsum : ∀ (J : Type) [Fintype J] (f : J → T), (∀ j, P (f j)) → P (⨁ f))
  (horth : ∀ a X, P X → ¬ P (w a) → ∀ f : w a ⟶ X, f = 0)

omit [HasFiniteBiproducts T] in
include horth in
/-- A member of the family with a non-zero map to the image of an object in `P` lies in `P`. -/
lemma prop_of_hom_ne_zero {a : ι} {X : T} (hX : P X)
    {f : (functor T).obj (w a) ⟶ (functor T).obj X} (hf : f ≠ 0) : P (w a) := by
  by_contra ha
  obtain ⟨g, rfl⟩ := (functor T).map_surjective f
  exact hf (by rw [horth a X hX ha g, (functor T).map_zero])

include hs hsum horth in
/-- Retracts of images of `P` are images of `P`: they are sums of members of the family in `P`. -/
lemma map_prop_of_retract {Y Y' : NegligibleQuotient T} (r : Retract Y Y')
    (h : P.map (functor T) Y') : P.map (functor T) Y := by
  obtain ⟨X, hX, ⟨e⟩⟩ := h
  obtain ⟨n, idx, b, ⟨hb⟩, rfl⟩ := hs.exists_fin_bicone Y
  have hmem : ∀ i, P (w (idx i)) := fun i => by
    refine prop_of_hom_ne_zero P horth hX (f := b.ι i ≫ r.i ≫ e.inv) fun h0 => ?_
    refine hs.id_ne_zero (idx i) ?_
    have := congrArg (fun g => g ≫ e.hom ≫ r.r ≫ b.π i) h0
    simpa using this
  exact ⟨⨁ fun i => w (idx i), hsum _ _ hmem,
    ⟨(isBilimitOfPreserves (functor T) (biproduct.isBilimit _)).isColimit.coconePointUniqueUpToIso
      hb.isColimit⟩⟩

/-- The images of `P` contain the unit and are closed under tensor products. -/
instance isMonoidal_map [P.IsMonoidal] : (P.map (functor T)).IsMonoidal where
  prop_unit := ⟨𝟙_ T, P.prop_unit, ⟨Iso.refl _⟩⟩
  prop_tensor := fun _ _ ⟨_, hX, ⟨e⟩⟩ ⟨_, hY, ⟨e'⟩⟩ =>
    ⟨_, P.prop_tensor hX hY, ⟨tensorIso e e'⟩⟩

variable (hdual : ∀ X, P X → P Xᘁ)

include hdual in
omit [HasFiniteBiproducts T] in
/-- The images of `P` are closed under right duals. -/
lemma map_prop_rightDual {Y : NegligibleQuotient T} (h : P.map (functor T) Y) :
    P.map (functor T) Yᘁ :=
  let ⟨X, hX, ⟨e⟩⟩ := h
  ⟨Xᘁ, hdual X hX, ⟨(rightDualMapIso e).symm⟩⟩

variable [IsNormalMonoCategory (NegligibleQuotient T)]
  [IsNormalEpiCategory (NegligibleQuotient T)] [HasFiniteProducts (NegligibleQuotient T)]
  [HasKernels (NegligibleQuotient T)] [HasCokernels (NegligibleQuotient T)]
  [L : LeftRigidCategory (NegligibleQuotient T)]

/-- The quotient as an abelian category, given kernels, cokernels and normality. -/
local instance quotientAbelian : Abelian (NegligibleQuotient T) := {}

/-- The quotient as a rigid category, given left duals. -/
local instance quotientRigid : RigidCategory (NegligibleQuotient T) := { L with }

variable [IsSemisimpleCategory (NegligibleQuotient T)] [P.IsMonoidal]

/-- The tensor subcategory of the quotient on the images of `P`. -/
def imageSubcategory : TensorSubcategory (NegligibleQuotient T) :=
  have : (P.map (functor T)).IsStableUnderRetracts := ⟨map_prop_of_retract P hs hsum horth⟩
  have : (P.map (functor T)).IsClosedUnderFiniteProducts :=
    ⟨fun J _ => ⟨fun Y ⟨p, hp⟩ => by
      have := Abelian.hasFiniteBiproducts (C := NegligibleQuotient T)
      have := Fintype.ofFinite J
      let e := IsLimit.conePointsIsoOfNatIso p.isLimit
        (biproduct.isLimit fun j => p.diag.obj ⟨j⟩) Discrete.natIsoFunctor
      choose X hX i using hp
      refine ⟨⨁ fun j : J => X ⟨j⟩, hsum J _ fun j => hX _, ⟨?_ ≪≫ e.symm⟩⟩
      exact (isBilimitOfPreserves (functor T)
          (biproduct.isBilimit _)).isColimit.coconePointUniqueUpToIso
        (biproduct.isColimit _) ≪≫ biproduct.mapIso fun j => (i ⟨j⟩).some⟩⟩
  TensorSubcategory.ofRetracts (P.map (functor T)) (fun _ => map_prop_rightDual P hdual)
    fun Y h => map_prop_of_iso
      (leftDualIso (BraidedCategory.exactPairing_swap Y Yᘁ) HasLeftDual.exact)
      (map_prop_rightDual P hdual h)

/-- The images of `P` form a quotient subcategory. -/
theorem isQuotientSubcategory_imageSubcategory :
    IsQuotientSubcategory k P (imageSubcategory P hs hsum horth hdual).prop.FullSubcategory := by
  refine ⟨(imageSubcategory P hs hsum horth hdual).prop.ι, inferInstance,
    ⟨fun X Y => (Category.id_comp _).trans (Category.comp_id _).symm, fun _ => rfl⟩,
    inferInstance, inferInstance, inferInstance, inferInstance, fun Y => ⟨?_, ?_⟩⟩
  · rintro ⟨Z, ⟨e⟩⟩
    obtain ⟨X, hX, ⟨i⟩⟩ := Z.property
    exact ⟨X, hX, ⟨(i ≪≫ e).symm⟩⟩
  · rintro ⟨X, hX, ⟨e⟩⟩
    exact ⟨⟨(functor T).obj X, X, hX, ⟨Iso.refl _⟩⟩, ⟨e.symm⟩⟩

include hs horth in
/-- The members of the family in `P` split the images of `P`. -/
theorem isSplittingFamily_imageSubcategory :
    IsSplittingFamily k fun a : {a // P (w a)} =>
      (⟨(functor T).obj (w a), w a, a.2, ⟨Iso.refl _⟩⟩ :
        (imageSubcategory P hs hsum horth hdual).prop.FullSubcategory) where
  eq_zero a b hab f := ObjectProperty.hom_ext _ (hs.eq_zero _ _ (Subtype.coe_ne_coe.2 hab) f.hom)
  exists_smul a f := (hs.exists_smul a f.hom).imp fun c h => ObjectProperty.hom_ext _ h
  id_ne_zero a h := hs.id_ne_zero a (congrArg (fun g => g.hom) h)
  id_mem_span := by
    intro Y
    obtain ⟨X, hX, ⟨e⟩⟩ := Y.property
    obtain ⟨n, idx, u, v, huv⟩ := hs.exists_sum_eq_id Y.obj
    have h : ∀ i, v i = 0 ∨ P (w (idx i)) := fun i => by
      refine or_iff_not_imp_left.2 fun hv => prop_of_hom_ne_zero P horth hX (f := v i ≫ e.inv) ?_
      exact fun h0 => hv (by rw [← cancel_mono e.inv, h0, zero_comp])
    have h' : (𝟙 Y : Y ⟶ Y) = ∑ i, ObjectProperty.homMk (u i ≫ v i) :=
      (imageSubcategory P hs hsum horth hdual).prop.ι.map_injective (by
        rw [Functor.map_sum]
        exact huv.symm)
    rw [h']
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases h i with h0 | hi
    · convert Submodule.zero_mem _
      exact ObjectProperty.hom_ext _ (by simp [h0])
    · exact Submodule.subset_span ⟨⟨idx i, hi⟩, ObjectProperty.homMk (u i),
        ObjectProperty.homMk (v i), rfl⟩

end Canon.NegligibleQuotient

end

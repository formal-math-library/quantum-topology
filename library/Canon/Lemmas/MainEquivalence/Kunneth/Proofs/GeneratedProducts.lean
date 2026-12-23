import Canon.Lemmas.MainEquivalence.Action.GeneratorReduction
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.ExteriorSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.DiagonalParts
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorDetection

/-!
# Exterior products of generators

Let `W` and `T` be perfect Artin stacks.  The exterior products of generators of the sheaves on `W`
with generators of the sheaves on `T` generate the sheaves on `W × T`, under triangles and
coproducts.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.24.

## Main definitions and results

* `MainEquivalence.exteriorProducts`: exterior products of two classes of sheaves.
* `MainEquivalence.factorsFiniteSums_iff_mem_dualisableClasses`: compact sheaves.
* `MainEquivalence.localizingClosure_exteriorProducts`: exterior products generate.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.Tori
  CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick
open Limits (isZero_zero PreservesColimitsOfShape)
open scoped ZeroObject

noncomputable section

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W T Z : Prestack k}

/-- The compact sheaves on a perfect stack are those with a dual. -/
theorem factorsFiniteSums_iff_mem_dualisableClasses (hW : IsPerfectArtinStack W)
    {M : StableHomotopy (isStableCategory_qcoh W)} :
    factorsFiniteSums.{u} _ M ↔ sheafClass M.as.as ∈ dualisableClasses W := by
  have := quasicategory_dgAlgebra k
  let C := qcohMonoidal (isCoCartesianFamily_moduleFamilyProj k) W
  refine (StableHomotopy.isCardinalCompact_iff hW.2.1.2.1 M.as.as).symm.trans
    ((hW.2.2 _).trans ((Operators.isDualisable_iff_exactPairing (C := C)).trans ⟨?_, ?_⟩))
  · rintro ⟨y, ⟨h⟩⟩
    exact ⟨_, y, ⟨h⟩, rfl⟩
  · rintro ⟨o, o', ⟨h⟩, e⟩
    obtain ⟨i⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 e
    exact ⟨o', ⟨exactPairingCongrLeft i.symm⟩⟩

/-- The tensor products of inverse images along two maps of the sheaves of two classes. -/
def exteriorProducts (p : Z ⟶ W) (q : Z ⟶ T)
    (S : ObjectProperty (StableHomotopy (isStableCategory_qcoh W)))
    (S' : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))) :
    ObjectProperty (StableHomotopy (isStableCategory_qcoh Z)) := fun M =>
  ∃ A B, S A ∧ S' B ∧ sheafClass M.as.as =
    pullbackClass p (sheafClass A.as.as) * pullbackClass q (sheafClass B.as.as)

/-- A localizing subcategory contains the products of a class with all inverse images if it contains
those with the inverse images of generators. -/
theorem prop_of_inverseImages {p : Z ⟶ W} {c : SheafClasses Z}
    {S : ObjectProperty (StableHomotopy (isStableCategory_qcoh W))}
    (hS : ∀ A, S.localizingClosure.{u} A)
    (P : ObjectProperty (StableHomotopy (isStableCategory_qcoh Z))) [P.IsLocalizing.{u}]
    (hP : ∀ A M, S A → sheafClass M.as.as = pullbackClass p (sheafClass A.as.as) * c → P M)
    {A : StableHomotopy (isStableCategory_qcoh W)} {M : StableHomotopy (isStableCategory_qcoh Z)}
    (hM : sheafClass M.as.as = pullbackClass p (sheafClass A.as.as) * c) : P M := by
  obtain ⟨U, hU, hc⟩ := exists_tensorClass_eq_map c
  have h : SSet.PreservesSmallColimits.{u} (underlyingPullback p ≫ U) :=
    PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_underlyingPullback_field p) hU
  let F := StableHomotopy.map (isStableCategory_qcoh W) (isStableCategory_qcoh Z)
    (underlyingPullback p ≫ U)
  have hF {A M} (h : sheafClass M.as.as = pullbackClass p (sheafClass A.as.as) * c) :
      Nonempty (F.obj A ≅ M) := by
    obtain ⟨i⟩ := nonempty_tensorClass_obj_iso (a := (underlyingPullback p).app _ A.as.as)
      (x := M.as.as) (h.trans (congrArg (· * c) (pullbackClass_sheafClass p A.as.as)))
    rw [hc] at i
    exact ⟨i⟩
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh W)
    (hD := isStableCategory_qcoh Z) h
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) F :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) h J
  obtain ⟨i⟩ := hF hM
  refine P.prop_of_iso i (hS A _ (P.isLocalizing_inverseImage F) fun B hB => ?_)
  obtain ⟨N, hN⟩ := exists_sheafClass_eq (pullbackClass p (sheafClass B.as.as) * c)
  obtain ⟨j⟩ := hF (M := hoObj N) hN
  exact P.prop_of_iso j.symm (hP B _ hB hN)

/-- Products of inverse images generate the sheaves on a prestack with two maps if exterior products
generate those on the product of the targets and these are the same. -/
theorem localizingClosure_exteriorProducts_of_prod {p : Z ⟶ W} {q : Z ⟶ T}
    {S : ObjectProperty (StableHomotopy (isStableCategory_qcoh W))}
    {S' : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))}
    (h : InfinityCat.IsEquivalence (underlyingPullback (prod.lift p q)))
    (h' : ∀ M, (exteriorProducts (prod.fst W T) (prod.snd W T) S S').localizingClosure.{u} M) (M) :
    (exteriorProducts p q S S').localizingClosure.{u} M := by
  intro P hP hP'
  let F := StableHomotopy.map (isStableCategory_qcoh (prod W T)) (isStableCategory_qcoh Z)
    (underlyingPullback (prod.lift p q))
  have hF := preservesSmallColimits_underlyingPullback_field (prod.lift p q)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh Z) hF
  have (J : Type u) : PreservesColimitsOfShape (Discrete J) F :=
    FurtherTheory.StableHomotopy.preservesCoproducts.{u, u + 1} (isCocomplete_qcoh _) hF J
  have := StableHomotopy.isEquivalence_map (hC := isStableCategory_qcoh _)
    (hD := isStableCategory_qcoh Z) h
  refine P.prop_of_iso (F.objObjPreimageIso M) (h' (F.objPreimage M) _
    (P.isLocalizing_inverseImage F) ?_)
  rintro N ⟨A, B, hA, hB, hN⟩
  have hp (C : SheafClasses W) : pullbackClass (prod.lift p q) (pullbackClass (prod.fst W T) C) =
      pullbackClass p C := by
    rw [pullbackClass_pullbackClass, prod.lift_fst]
  have hq (C : SheafClasses T) : pullbackClass (prod.lift p q) (pullbackClass (prod.snd W T) C) =
      pullbackClass q C := by
    rw [pullbackClass_pullbackClass, prod.lift_snd]
  exact hP' _ ⟨A, B, hA, hB, (pullbackClass_sheafClass (prod.lift p q) N.as.as).symm.trans
    ((congrArg _ hN).trans ((map_mul _ _ _).trans (congrArg₂ _ (hp _) (hq _))))⟩

variable {S : ObjectProperty (StableHomotopy (isStableCategory_qcoh W))}
  (hS : ∀ A, S.localizingClosure.{u} A)
  {S' : ObjectProperty (StableHomotopy (isStableCategory_qcoh T))}
  (hS' : ∀ B, S'.localizingClosure.{u} B)

include hS hS'

/-- Exterior products are generated by those of generators. -/
theorem exteriorProducts_le (p : Z ⟶ W) (q : Z ⟶ T) :
    exteriorProducts p q ⊤ ⊤ ≤ (exteriorProducts p q S S').localizingClosure.{u} := by
  rintro M ⟨A, B, -, -, hM⟩ P hP h
  exact prop_of_inverseImages hS P (fun A M hA hM => prop_of_inverseImages hS' P
    (fun B M hB hM => h M ⟨A, B, hA, hB, hM.trans (mul_comm _ _)⟩) (hM.trans (mul_comm _ _))) hM

variable (hW : IsPerfectArtinStack W) (hT : IsPerfectArtinStack T)

include hW hT

/-- Exterior products of generators generate the sheaves on a product of perfect stacks. -/
theorem localizingClosure_prod (M) :
    (exteriorProducts (prod.fst W T) (prod.snd W T) S S').localizingClosure.{u} M := by
  intro P hP h
  have hZ := isPerfectArtinStack_prod hW hT
  have := fun Y : Prestack k => FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1}
    (hC := isStableCategory_qcoh Y) (isCocomplete_qcoh Y)
  obtain ⟨ι, G, hG, hG'⟩ :=
    exists_localizingClosure (hasCompactGenerators_of_isPerfectArtinStack hW)
  obtain ⟨κ, H, hH, hH'⟩ :=
    exists_localizingClosure (hasCompactGenerators_of_isPerfectArtinStack hT)
  choose N hN using fun i : ι × κ => exists_sheafClass_eq (pullbackClass (prod.fst W T)
    (sheafClass (G i.1).as.as) * pullbackClass (prod.snd W T) (sheafClass (H i.2).as.as))
  have : LocallySmall.{u} (StableHomotopy (isStableCategory_qcoh (prod W T))) :=
    (hasCompactGenerators_of_isPerfectArtinStack hZ).1
  let N' (i) : StableHomotopy (isStableCategory_qcoh (prod W T)) := hoObj (N i)
  have hd (i) : sheafClass (N' i).as.as ∈ dualisableClasses (prod W T) := (hN i).symm ▸ mul_mem
    (pullbackClass_mem_dualisableClasses _
      ((factorsFiniteSums_iff_mem_dualisableClasses hW).1 (hG _)))
    (pullbackClass_mem_dualisableClasses _
      ((factorsFiniteSums_iff_mem_dualisableClasses hT).1 (hH _)))
  refine CompactLocalizing.prop_of_compact_generators P N' (fun i n =>
    CompactLocalizing.finitelySupported_of_factorsFiniteSums (ObjectProperty.le_shift _ n _
      ((factorsFiniteSums_iff_mem_dualisableClasses hZ).2 (hd i))))
    (fun i => exteriorProducts_le hS hS' _ _ _ ⟨_, _, trivial, trivial, hN i⟩ P hP h)
    (fun X hX => ?_) M
  have h₀ (M) (hM : exteriorProducts (prod.fst W T) (prod.snd W T) ⊤ ⊤ M) (f : M ⟶ X) :
      f = 0 := by
    refine eq_zero_of_localizingClosure.{u} ?_ (exteriorProducts_le hG' hH' _ _ M hM) f
    rintro M ⟨_, _, ⟨i, rfl⟩, ⟨j, rfl⟩, hM⟩ n f
    obtain ⟨e⟩ : Nonempty (M ≅ N' (i, j)) := sheafClass_eq_iff.1 (hM.trans (hN (i, j)).symm)
    exact (cancel_epi ((shiftFunctor _ n).map e.inv)).1
      ((hX (i, j) n _).trans Limits.comp_zero.symm)
  obtain ⟨_, hT'⟩ := exists_isPresentable_qcoh_of_isPerfectArtinStack hT
  let E (y : (QCoh W : SSet.{u + 1}) _⦋0⦌) (z : StableHomotopy (isStableCategory_qcoh T)) :
    StableHomotopy (isStableCategory_qcoh (prod W T)) := (exteriorWith W T (sheafClass y)).obj z
  have hE (y z) : exteriorProducts (prod.fst W T) (prod.snd W T) ⊤ ⊤ (E y z) := by
    obtain ⟨x, hx⟩ := exists_sheafClass_eq (pullbackClass (prod.fst W T) (sheafClass y) *
      pullbackClass (prod.snd W T) (sheafClass z.as.as))
    exact ⟨hoObj y, z, trivial, trivial,
      (sheafClass_eq_iff.2 (nonempty_exteriorWith_obj_iso hx)).trans hx⟩
  have : IsIso (0 : X ⟶ 0) := isIso_of_bijective_exteriorWith hW hT' (S := Set.univ)
    (fun P _ h y => h (Set.mem_univ y)) (0 : X ⟶ 0) fun y _ z =>
      ⟨fun f g _ => (h₀ _ (hE y z) f).trans (h₀ _ (hE y z) g).symm, fun f => ⟨(0 : E y z ⟶ X),
        (isZero_zero (StableHomotopy (isStableCategory_qcoh (prod W T)))).eq_of_tgt _ _⟩⟩
  exact (isZero_zero _).of_iso (asIso (0 : X ⟶ 0))

/-- **Exterior products of generators generate** the sheaves on a prestack with two maps to perfect
stacks if the sheaves are those on the product. -/
theorem localizingClosure_exteriorProducts {p : Z ⟶ W} {q : Z ⟶ T}
    (h : InfinityCat.IsEquivalence (underlyingPullback (prod.lift p q))) (M) :
    (exteriorProducts p q S S').localizingClosure.{u} M :=
  localizingClosure_exteriorProducts_of_prod h (localizingClosure_prod hS hS' hW hT) M

end MainEquivalence

end

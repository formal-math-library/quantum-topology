import Mathlib.RingTheory.LocalRing.Defs
import Canon.Lemmas.LanglandsSatake.Fibre.PairingTransfer
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.PartClasses
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.DimensionRegrading
import Mathlib.Tactic.Clean

/-!
# The exchange without sign

When the cohomology of a module is in degrees of one parity, the projection onto the components
of the dimensions of one parity acts on the classes of even degree by `0` and on those of odd degree
by `1`. So the exchange of the factors of an external product of two such modules, corrected by
these projections, is a map that takes products of classes to products with no sign.

## Main results

* `LanglandsSatake.exists_odd_endomorphism`: the projection.
* `LanglandsSatake.exists_odd_endomorphism_of_sum`: the same for a sum of modules of either parity.
* `LanglandsSatake.pairing_comp_mk₀_map`: a product of classes followed by maps.
* `LanglandsSatake.exists_exchange_map`: the exchange without sign.
-/

noncomputable section

universe t w₁ w₂ w₃ w₃' v₁ v₂ v₃ v₃' u u₁ u₂ u₃ u₃'

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement SheafOfModules

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Part

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
  [QuasiCompact X.hom] {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

attribute [local instance] SheafOfModules.hasExt

omit [CharZero k] [QuasiCompact X.hom] in
/-- The part of one dimension meets the projection of another dimension in zero. -/
theorem sectionsSupportedInι_clopenProjection (n m : ℕ) :
    sectionsSupportedInι (structureModule X) (dimensionLocus X n) ≫
        (clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X m)).app
          (structureModule X) =
      if m = n then sectionsSupportedInι (structureModule X) (dimensionLocus X n) else 0 := by
  have h := (clopenProjection (differentialOperatorSheaf X)
    (isClosed_dimensionLocus' X m)).naturality
    (sectionsSupportedInι (structureModule X) (dimensionLocus X n))
  simp only [Functor.id_obj, Functor.id_map] at h
  refine h.trans ?_
  have hz : ∀ x ∉ dimensionLocus X n, Subsingleton ((stalkAb (differentialOperatorSheaf X) x).obj
      (sectionsSupportedIn (structureModule X) (dimensionLocus X n))) := fun x hx =>
    AddCommGrpCat.subsingleton_of_isZero (isZero_stalkAb_sectionsSupportedIn _ hx)
  split_ifs with hm
  · subst hm
    refine Eq.trans (congrArg (fun f : sectionsSupportedIn (structureModule X) _ ⟶
      sectionsSupportedIn (structureModule X) _ => f ≫ sectionsSupportedInι _ _) ?_)
      (Category.id_comp _)
    refine hom_ext_sectionGerm fun U x hx a => ?_
    by_cases hn : x ∈ dimensionLocus X m
    · exact sectionGerm_clopenProjection_of_mem _ _ hx hn a
    · exact (hz x hn).elim _ _
  · refine Eq.trans (congrArg (fun f : sectionsSupportedIn (structureModule X) _ ⟶
      sectionsSupportedIn (structureModule X) _ => f ≫ sectionsSupportedInι _ _) ?_) zero_comp
    refine hom_ext_sectionGerm fun U x hx a => ?_
    by_cases hn : x ∈ dimensionLocus X n
    · refine (sectionGerm_clopenProjection_of_notMem _ _ hx
        (fun h => hm (dimensionLocus_unique h hn)) a).trans ?_
      exact (map_zero (TopCat.Presheaf.germ
        (sectionsSupportedIn (structureModule X) (dimensionLocus X n)).val.presheaf
          U x hx).hom).symm
    · exact (hz x hn).elim _ _

/-- **The projection onto the odd degrees**: when the cohomology is in degrees of the parity `e`,
some endomorphism kills the classes of even degree and fixes those of odd degree. -/
theorem exists_odd_endomorphism (e : ZMod 2)
    (hM : ∀ i : ℤ, (i : ZMod 2) ≠ e → Subsingleton ((pointPushforward X i).obj M)) :
    ∃ π : M ⟶ M, ∀ (p : ℕ) (a : Ext (structureModule X) M p),
      a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0 := zeta% clean% by
  classical
  let P := fun m : ℕ =>
    clopenProjection (differentialOperatorSheaf X) (isClosed_dimensionLocus' X m)
  let s := occurringDimensions X
  let S := s.filter fun m : ℕ => ((m : ZMod 2) + e = 1)
  refine ⟨∑ m ∈ S, (P m).app M, fun p a => ?_⟩
  have hproj : ∀ n, (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp
      a (zero_add p) = 0 ∨ ((p : ℤ) - n : ℤ) = (e : ZMod 2) := by
    intro n
    by_cases hpn : (((p : ℤ) - n : ℤ) : ZMod 2) = e
    · exact Or.inr hpn
    · have := hM _ hpn
      refine Or.inl ?_
      have hz : ∀ x : ∀ l : ℕ, IntExt (structureModuleOfDim X l) M ((l : ℤ) + ((p : ℤ) - n)),
          x = 0 := fun x =>
        @Subsingleton.elim ((pointPushforward X ((p : ℤ) - n)).obj M) this x 0
      have := congrFun (congrFun (hz (Pi.single n (partClass X M n p a))) n)
        ⟨p, by omega⟩
      rw [Pi.single_eq_same] at this
      exact this
  have hcomp : ∀ (n : ℕ),
      ((Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp a
        (zero_add p)).comp (Ext.mk₀ (∑ m ∈ S, (P m).app M)) (add_zero p) =
      if Odd p then (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp a
        (zero_add p) else 0 := by
    intro n
    obtain h | h := hproj n
    · simp [h]
    by_cases hn : dimensionLocus X n = ⊥
    · have : Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n)) = 0 := by
        rw [(isZero_sectionsSupportedIn _ hn).eq_of_src (sectionsSupportedInι _ _) 0, Ext.mk₀_zero]
      simp [this]
    have hns : n ∈ s := by_contra fun hc => hn (dimensionLocus_eq_bot_of_notMem X hc)
    rw [Ext.comp_assoc_of_third_deg_zero]
    have hsum : a.comp (Ext.mk₀ (∑ m ∈ S, (P m).app M)) (add_zero p) =
        ∑ m ∈ S, (Ext.mk₀ ((P m).app (structureModule X))).comp a (zero_add p) := by
      simp only [P, mk₀_clopenProjection_comp]
      exact map_sum ((Ext.bilinearComp _ M M p 0 p (add_zero p) a).comp
        (Ext.addEquiv₀ (X := M) (Y := M)).symm.toAddMonoidHom) _ S
    rw [hsum, comp_finset_sum, Finset.sum_congr rfl fun m _ => (Ext.mk₀_comp_mk₀_assoc _ _ a).trans
      (congrArg (fun f => (Ext.mk₀ f).comp a (zero_add p))
        (sectionsSupportedInι_clopenProjection X n m))]
    have hS : n ∈ S ↔ Odd p := by
      simp only [S, Finset.mem_filter, hns, true_and]
      rw [← ZMod.natCast_eq_one_iff_odd, ← h]
      push_cast
      rw [add_sub_cancel]
    rw [Finset.sum_congr rfl fun m _ => show _ = if m = n then
      (Ext.mk₀ (sectionsSupportedInι (structureModule X) (dimensionLocus X n))).comp a (zero_add p)
      else 0 by split_ifs <;> simp, Finset.sum_ite_eq' S n]
    simp only [hS]
  have ha := sum_mk₀_comp_eq s (dimensionProjection X)
    (sum_dimensionProjection X fun _ => dimensionLocus_eq_bot_of_notMem X) a
  simp only [← structureModuleRetraction_sectionsSupportedInι (X := X), ← Ext.mk₀_comp_mk₀,
    Ext.comp_assoc_of_second_deg_zero] at ha
  conv_lhs => rw [← ha]
  rw [finset_sum_comp]
  simp only [Ext.comp_assoc_of_third_deg_zero] at hcomp ⊢
  simp only [hcomp]
  split_ifs
  · exact ha
  · simp

/-- **The projection for a sum**: each summand may have cohomology of its own parity. -/
theorem exists_odd_endomorphism_of_sum {ι : Type*} [Fintype ι]
    (Y : ι → SheafOfModules.{u} (differentialOperatorSheaf X)) (i : ∀ j, Y j ⟶ M)
    (r : ∀ j, M ⟶ Y j) (hsum : ∑ j, r j ≫ i j = 𝟙 M) (e : ι → ZMod 2)
    (hY : ∀ j (d : ℤ), (d : ZMod 2) ≠ e j → Subsingleton ((pointPushforward X d).obj (Y j))) :
    ∃ π : M ⟶ M, ∀ (p : ℕ) (a : Ext (structureModule X) M p),
      a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0 := by
  choose π hπ using fun j => exists_odd_endomorphism X (e j) (hY j)
  refine ⟨∑ j, r j ≫ π j ≫ i j, fun p a => ?_⟩
  have hadd : ∀ f : ι → (M ⟶ M), a.comp (Ext.mk₀ (∑ j, f j)) (add_zero p) =
      ∑ j, a.comp (Ext.mk₀ (f j)) (add_zero p) := fun f =>
    map_sum ((Ext.bilinearComp _ M M p 0 p (add_zero p) a).comp
      (Ext.addEquiv₀ (X := M) (Y := M)).symm.toAddMonoidHom) f Finset.univ
  rw [hadd]
  simp only [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hπ]
  split_ifs with hp
  · simp only [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]
    rw [← hadd, hsum, Ext.comp_mk₀_id]
  · simp

end Part

section Pairing

variable {k : Type t} [Field k]

/-- A product of classes followed by maps of the two variables is the product of the classes
followed by them. -/
theorem pairing_comp_mk₀_map {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
    [HasExt.{w₁} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
    [Linear k C₂] [HasExt.{w₂} C₂] [EnoughInjectives C₂]
    {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D] (B : C₁ ⥤ C₂ ⥤ D)
    [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
    [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
    [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
    [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
    {O₁ M M' : C₁} {O₂ N N' : C₂} {p q n : ℕ} (h : p + q = n) (a : Ext.{w₁} O₁ M p)
    (b : Ext.{w₂} O₂ N q) (f : M ⟶ M') (g : N ⟶ N') :
    (ExtExternal.pairing (k := k) B h a b).comp (Ext.mk₀ ((B.map f).app N ≫ (B.obj M').map g))
        (add_zero n) =
      ExtExternal.pairing (k := k) B h (a.comp (Ext.mk₀ f) (add_zero p))
        (b.comp (Ext.mk₀ g) (add_zero q)) := by
  simp only [ExtExternal.pairing_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    ← Ext.mk₀_comp_mk₀]
  rw [Ext.comp_assoc _ _ _ h (add_zero q) (by omega),
    ← Ext.comp_assoc_of_third_deg_zero (b.mapExactFunctor (B.obj M)) (Ext.mk₀ ((B.map f).app N)),
    ExtExternal.mapExactFunctor_naturality (B.map f),
    Ext.comp_assoc_of_third_deg_zero, ← Ext.comp_assoc_of_second_deg_zero]
  rfl

end Pairing

section Exchange

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] [EnoughInjectives C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂]
  [Linear k C₂] [HasExt.{w₂} C₂] [EnoughInjectives C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  {D' : Type u₃'} [Category.{v₃'} D'] [Abelian D'] [Linear k D'] [HasExt.{w₃'} D']
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B' : C₂ ⥤ C₁ ⥤ D') [∀ X, (B'.obj X).Additive] [∀ X, (B'.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B'.obj X)] [∀ X, PreservesFiniteColimits (B'.obj X)]
  [∀ Y, (B'.flip.obj Y).Additive] [∀ Y, (B'.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B'.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B'.flip.obj Y)]
  (G : D' ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (η : B' ⋙ (Functor.whiskeringRight C₁ D' D).obj G ≅ B.flip)

/-- **The exchange without sign.** If endomorphisms of `M` and `N` kill their classes of even
degree and fix those of odd degree, some map from `M ⊠ N` to the image of `N ⊠ M` carries the
product of two classes to the image of their product in the other order. -/
theorem exists_exchange_map {O₁ M : C₁} {O₂ N : C₂} (π : M ⟶ M) (π' : N ⟶ N)
    (hπ : ∀ (p : ℕ) (a : Ext.{w₁} O₁ M p),
      a.comp (Ext.mk₀ π) (add_zero p) = if Odd p then a else 0)
    (hπ' : ∀ (q : ℕ) (b : Ext.{w₂} O₂ N q),
      b.comp (Ext.mk₀ π') (add_zero q) = if Odd q then b else 0) :
    ∃ w : (B.obj M).obj N ⟶ G.obj ((B'.obj N).obj M),
      ∀ {p q n : ℕ} (h : p + q = n) (h' : q + p = n) (a : Ext.{w₁} O₁ M p)
        (b : Ext.{w₂} O₂ N q),
        (ExtExternal.pairing (k := k) B h a b).comp (Ext.mk₀ w) (add_zero n) =
          (Ext.mk₀ ((η.inv.app O₂).app O₁)).comp
            ((ExtExternal.pairing (k := k) B' h' b a).mapExactFunctor G) (zero_add n) := by
  let T := (B.map π).app N ≫ (B.obj M).map π'
  refine ⟨(𝟙 _ - (2 : ℤ) • T) ≫ (η.inv.app N).app M, fun {p q n} h h' a b => ?_⟩
  have hT : (ExtExternal.pairing (k := k) B h a b).comp (Ext.mk₀ T) (add_zero n) =
      ExtExternal.pairing (k := k) B h (a.comp (Ext.mk₀ π) (add_zero p))
        (b.comp (Ext.mk₀ π') (add_zero q)) :=
    pairing_comp_mk₀_map B h a b π π'
  have hsign : (ExtExternal.pairing (k := k) B h a b).comp (Ext.mk₀ (𝟙 _ - (2 : ℤ) • T))
      (add_zero n) = (-1 : ℤ) ^ (p * q) • ExtExternal.pairing (k := k) B h a b := by
    rw [sub_eq_add_neg, ← neg_smul, Ext.mk₀_add,
      show Ext.mk₀ ((-2 : ℤ) • T) = (-2 : ℤ) • Ext.mk₀ T from map_zsmul Ext.addEquiv₀.symm _ _,
      Ext.comp_add, Ext.comp_mk₀_id, ExtExternal.comp_zsmul, hT, hπ, hπ']
    by_cases hp : Odd p <;> by_cases hq : Odd q
    · rw [if_pos hp, if_pos hq, (Nat.odd_mul.2 ⟨hp, hq⟩).neg_one_pow]
      module
    · rw [if_neg hq, map_zero, ((Nat.not_odd_iff_even.1 hq).mul_left p).neg_one_pow]
      simp
    all_goals
      rw [if_neg hp, map_zero, LinearMap.zero_apply,
        ((Nat.not_odd_iff_even.1 hp).mul_right q).neg_one_pow]
      simp
  have hη := mapExactFunctor_pairing_exchange (k := k) B B' G (𝟭 C₂) (𝟭 C₁) η.hom h' h b a
  rw [mapExactFunctor_id_of_enoughInjectives, mapExactFunctor_id_of_enoughInjectives] at hη
  have hc := congrArg (fun z => ((Ext.mk₀ ((η.inv.app O₂).app O₁)).comp z (zero_add n)).comp
    (Ext.mk₀ ((η.inv.app N).app M)) (add_zero n)) hη
  have e₁ : (η.hom.app N).app M ≫ (η.inv.app N).app M = 𝟙 _ :=
    congr_app (η.hom_inv_id_app N) M
  have e₂ : (η.inv.app O₂).app O₁ ≫ (η.hom.app O₂).app O₁ = 𝟙 _ :=
    congr_app (η.inv_hom_id_app O₂) O₁
  simp only [Ext.comp_assoc_of_second_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀, ExtExternal.zsmul_comp, ExtExternal.comp_zsmul] at hc
  rw [← Ext.mk₀_comp_mk₀, ← Ext.comp_assoc_of_third_deg_zero, hsign, ExtExternal.zsmul_comp]
  have hl := congrArg (fun z => (Ext.mk₀ ((η.inv.app O₂).app O₁)).comp z (zero_add n))
    ((congrArg (fun f => ((ExtExternal.pairing (k := k) B' h' b a).mapExactFunctor G).comp
      (Ext.mk₀ f) (add_zero n)) e₁).trans (Ext.comp_mk₀_id _))
  have hr := (Ext.mk₀_comp_mk₀_assoc ((η.inv.app O₂).app O₁) ((η.hom.app O₂).app O₁)
      ((ExtExternal.pairing (k := k) B h a b).comp (Ext.mk₀ ((η.inv.app N).app M))
        (add_zero n))).trans
    ((congrArg (fun f => (Ext.mk₀ f).comp _ (zero_add n)) e₂).trans (Ext.mk₀_id_comp _))
  exact ((hl.symm.trans hc).trans (congrArg _ hr)).symm

end Exchange

end SatakePackage.LanglandsSatake

end

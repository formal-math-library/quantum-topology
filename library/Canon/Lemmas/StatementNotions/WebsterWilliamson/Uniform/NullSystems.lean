import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedShift
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedVanishing
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.LaterMembers

/-!
# Projective systems that are zero in the sense of Artin and Rees

A projective system is zero in the sense of Artin and Rees, if the transition maps between members
of some distance are zero. The maps from a projective system to complexes with such cohomology
vanish on the later members.

## Main result

* `WebsterWilliamson.exists_transitionMap_comp_eq_zero`: the maps vanish on the later members.
-/

open CategoryTheory Limits DerivedCategory Opposite Pretriangulated StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

section

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- Let a transformation from an exact functor to the identity be zero on `W`. Then every map from
`V` to a shift of `W` vanishes after the composition with the value of the transformation on `V`. -/
theorem map_app_comp_eq_zero {T : A ⥤ A} [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] (τ : T ⟶ 𝟭 A) {V W : A} (hW : τ.app W = 0) {j : ℤ}
    (f : (Plus.singleFunctor A 0).obj V ⟶ ((Plus.singleFunctor A 0).obj W)⟦j⟧) :
    (Plus.singleFunctor A 0).map (τ.app V) ≫ f = 0 := by
  have h₁ : (NatTrans.mapDerivedPlus τ).app _ ≫ (𝟭 A).mapDerivedPlus.map f = 0 := by
    rw [← NatTrans.naturality, ← cancel_mono (((𝟭 A).mapDerivedPlus.commShiftIso j).hom.app _),
      Category.assoc, ← NatTrans.shift_app_comm, mapDerivedPlus_app_singleFunctor_eq_zero hW,
      Functor.map_zero, comp_zero, comp_zero, zero_comp]
  have h₂ : (singlePlusIso (𝟭 A)).inv.app (T.obj V) ≫
      (𝟭 A).mapDerivedPlus.map ((Plus.singleFunctor A 0).map (τ.app V)) =
        (Plus.singleFunctor A 0).map (τ.app V) ≫ (singlePlusIso (𝟭 A)).inv.app V :=
    ((singlePlusIso (𝟭 A)).inv.naturality (τ.app V)).symm
  have h₃ := mapDerivedPlus_app_comp_singlePlusIso V τ
  have : (𝟭 A).mapDerivedPlus.Faithful := .of_iso (Functor.mapDerivedPlusId A).symm
  refine (𝟭 A).mapDerivedPlus.map_injective
    ((cancel_epi ((singlePlusIso T).hom.app V ≫ (singlePlusIso (𝟭 A)).inv.app (T.obj V))).1 ?_)
  rw [Functor.map_comp, Category.assoc, reassoc_of% h₂, ← reassoc_of% h₃, Iso.hom_inv_id_app_assoc,
    h₁, Functor.map_zero, comp_zero]

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

theorem transitionMap_app_eq_zero {W : WeilSystem S F R} {r : ℕ}
    (h : ∀ m : ℕ, W.obj.a.map (homOfLE (m.le_add_right r)).op = 0) :
    (transitionMap S F R r).app W = 0 :=
  ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦ h m.unop)))

variable {V : WeilSystem S F R}

/-- The transition maps compose. -/
theorem exists_comp_transitionMap_eq (V : WeilSystem S F R) (r s : ℕ) :
    ∃ f : (laterMembers S F R (r + s)).obj V ⟶
        (laterMembers S F R s).obj ((laterMembers S F R r).obj V),
      f ≫ (transitionMap S F R s).app ((laterMembers S F R r).obj V) ≫
        (transitionMap S F R r).app V = (transitionMap S F R (r + s)).app V := by
  have h (m : ℕᵒᵖ) : m.unop + s + r ≤ m.unop + (r + s) := by lia
  exact ⟨ObjectProperty.homMk
    { f := { app m := V.obj.a.map (homOfLE (h m)).op
             naturality m _ f := (V.obj.a.map_comp _ _).symm.trans (V.obj.a.map_comp
               (homOfLE (h m)).op ((laterIndex r).map ((laterIndex s).map f))) }
      h := NatTrans.ext (funext fun m ↦ V.obj.str.naturality (homOfLE (h m)).op) },
    ObjectProperty.hom_ext _ (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦
      (congrArg (_ ≫ ·) (V.obj.a.map_comp _ _).symm).trans (V.obj.a.map_comp _ _).symm)))⟩

/-- A map from a projective system to a complex whose cohomology is zero in the sense of Artin and
Rees vanishes on the later members. -/
theorem exists_transitionMap_comp_eq_zero {N : Plus (WeilSystem S F R)}
    (hN : cohomologyProperty (nullSystem S F R) N) (f : (Plus.singleFunctor _ 0).obj V ⟶ N) :
    ∃ r : ℕ, (Plus.singleFunctor _ 0).map ((transitionMap S F R r).app V) ≫ f = 0 := by
  let t : Triangulated.TStructure (Plus (WeilSystem S F R)) := Plus.TStructure.t
  suffices h : ∀ (n : ℕ) {d : ℤ}, N.IsGE d → 0 < d + n →
      ∃ r : ℕ, (Plus.singleFunctor _ 0).map ((transitionMap S F R r).app V) ≫ f = 0 by
    obtain ⟨d, hd⟩ := N.property
    exact h (1 - d).toNat ((N.isGE_ι_obj_iff d).1 hd) (by lia)
  intro n
  induction n generalizing N with
  | zero => exact fun {d} hd hn ↦ ⟨0, by rw [t.zero f 0 d (by simpa using hn), comp_zero]⟩
  | succ n ih =>
    intro d hd hn
    have hT := t.triangleLEGT_distinguished d N
    obtain ⟨r, hr⟩ := ih (cohomologyProperty_truncGT hN d) (f ≫ (t.truncGTπ d).app N)
      (t.isGE_truncGT_obj N d (d + 1)) (by lia)
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ _ hT _ ((Category.assoc _ _ _).trans hr)
    obtain ⟨W, ⟨s, hs⟩, ⟨i⟩⟩ := exists_truncLE_iso hN hd
    obtain ⟨a, ha⟩ := exists_comp_transitionMap_eq V r s
    have h : (Plus.singleFunctor _ 0).map ((transitionMap S F R s).app _) ≫ g = 0 :=
      (cancel_mono i.hom).1 ((Category.assoc _ _ _).trans
        ((map_app_comp_eq_zero _ (transitionMap_app_eq_zero hs) (g ≫ i.hom)).trans zero_comp.symm))
    refine ⟨r + s, ?_⟩
    rw [← ha, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    exact (congrArg (_ ≫ _ ≫ ·) hg).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h).trans zero_comp))).trans comp_zero)

/-- Let the powers of a number `c` factor through the transition maps of a projective system. Then
powers of `c` kill the maps to the complexes whose cohomology is zero in the sense of Artin and
Rees. -/
theorem exists_smul_eq_zero_of_comp_transitionMap {c : ℕ}
    (hV : ∀ r : ℕ, ∃ s : V ⟶ (laterMembers S F R r).obj V,
      s ≫ (transitionMap S F R r).app V = c ^ r • 𝟙 V) ⦃N : Plus (WeilSystem S F R)⦄
    (f : (Plus.singleFunctor _ 0).obj V ⟶ N) (hN : cohomologyProperty (nullSystem S F R) N) :
    ∃ m : ℕ, c ^ m • f = 0 := by
  obtain ⟨r, hr⟩ := exists_transitionMap_comp_eq_zero hN f
  obtain ⟨s, hs⟩ := hV r
  have h : c ^ r • 𝟙 _ = (Plus.singleFunctor (WeilSystem S F R) 0).map s ≫
      (Plus.singleFunctor _ 0).map ((transitionMap S F R r).app V) := by
    rw [← Functor.map_comp, hs, Functor.map_nsmul]
    exact congrArg (c ^ r • ·) ((Plus.singleFunctor _ 0).map_id V).symm
  refine ⟨r, ?_⟩
  rw [← Category.id_comp f, ← Preadditive.nsmul_comp, h, Category.assoc, hr, comp_zero]

end WebsterWilliamson

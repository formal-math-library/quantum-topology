import Canon.Lemmas.SatakeTheory.Existence.Duals.AttachedColimits
import Canon.Lemmas.SatakeTheory.Existence.Duals.RigidCoproducts
import Canon.Lemmas.SatakeTheory.Existence.Exchange.Commutative
import Canon.Lemmas.SatakeTheory.Unique.Final.OneLabelIsos

/-!
# Commutative functors with rigid joins of values

Let a functor of one label on the finite-dimensional comodules over the functions on a connected
reductive group have values in a class of objects in which units can be dropped, with few maps from
joins of units to the objects of a class that is determined by the strata.  The functor is fully
faithful, with rigid joins of values.  So it can be made commutative without a change of its values,
when the comparison of the two orders fixes a tensor square for each simple comodule.

## Main results

* `SatakeTheory.OneLabelFunctor.exists_isExchanged_of_mem`
-/

universe t w u v₁ u₁ v₂ u₂ v' u'

open scoped TensorProduct
open CategoryTheory Limits MonoidalCategory Pretriangulated InfinityCat LanglandsStatement
  FactorisationOperad FDComod
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {𝒯 : FactorisationOperad.{w} → Type u'} [∀ X, Category.{v'} (𝒯 X)]
  [∀ X, HasZeroObject (𝒯 X)] [∀ X, HasShift (𝒯 X) ℤ] [∀ X, Preadditive (𝒯 X)]
  [∀ X (n : ℤ), (shiftFunctor (𝒯 X) n).Additive] [∀ X, Pretriangulated (𝒯 X)]
  {T : ∀ {X Y : FactorisationOperad.{w}}, (X ⟶ Y) → 𝒯 X ⥤ 𝒯 Y} {h : HasColourStrata T}
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}} {hP : HasTuples P}
  {M : h.stratification.Realisation P} {𝒬 : ObjectProperty 𝒳}

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {F F' : OneLabelFunctor C P}

/-- Values are joins of one value. -/
theorem mem_valueJoins {V : C} {N : 𝒯 (steps 1)} (i : F.toFunctor.obj V ≅ (M.incl _).obj N)
    (hi : P.IsHomLift (𝟙 (steps 1)) i.hom) : F.valueJoins M (steps 1) N := by
  refine ⟨1, fun _ => V, 𝟙 _, (M.incl _).obj N, 𝟙 _, ⟨M.obj_incl N, fun b => ⟨i.inv, ?_⟩⟩,
    have := M.isHomLift (𝟙 N)
    (M.incl _).map_id N ▸ .of_isIso P (𝟙 (steps 1)) ((M.incl _).map (𝟙 N))⟩
  obtain rfl := Subsingleton.elim (0 : Fin 1) b
  exact (positionMap_single (FactorisationColour.whole 0 true)).symm ▸
    .of_isIso P (𝟙 (steps 1)) i.inv

variable (hF' : F'.toFunctor = F.toFunctor)

include hF'

/-- Joins of values depend on the values only. -/
theorem isValueJoin_congr {p : ℕ} {V : Fin p → C} {X : FactorisationOperad.{w}} {f : steps p ⟶ X}
    {J : 𝒳} : F'.IsValueJoin V f J ↔ F.IsValueJoin V f J := by
  cases F'
  cases F
  cases hF'
  exact Iff.rfl

/-- Full faithfulness depends on the values only. -/
theorem IsFullyFaithful.congr (hF : F.IsFullyFaithful) : F'.IsFullyFaithful := by
  cases F'
  cases F
  cases hF'
  exact hF

/-- Dropping units depends on the values only. -/
theorem KeepsUnitsIn.congr (hF : F.KeepsUnitsIn 𝒬 hP) : F'.KeepsUnitsIn 𝒬 hP := by
  cases F'
  cases F
  cases hF'
  exact hF

/-- Dropping units before joins depends on the values only. -/
theorem KeepsUnitsFirst.congr (hF : F.KeepsUnitsFirst hP) : F'.KeepsUnitsFirst hP := by
  cases F'
  cases F
  cases hF'
  exact hF

/-- Exactness of joining values depends on the values only. -/
theorem KeepsColimits.congr (hF : F.KeepsColimits.{t} hP M) : F'.KeepsColimits.{t} hP M := by
  cases F'
  cases F
  cases hF'
  exact hF

end

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [HopfAlgebra k A]
  {F : OneLabelFunctor (FDComod k A) P} [∀ X, (𝒬.inverseImage (M.incl X)).IsTriangulated]

/-- **A functor of one label on comodules can be made commutative**, and joins of its values are
rigid, when units can be dropped from the objects of a class and there are few maps from joins of
units to those that are determined by the strata. -/
theorem exists_isExchanged_of_mem (hA : ∀ V : FDComod k A, IsActSemisimple V)
    (h𝒬 : IsTupleClass P 𝒬) (hF𝒬 : ∀ V, 𝒬 (F.toFunctor.obj V))
    (h𝒬' : IsStrataClass T fun X => 𝒬.inverseImage (M.incl X))
    (hs : F.KeepsColimits.{t} hP M)
    {𝒞 : ∀ X, ObjectProperty (𝒯 X)} (h𝒞 : IsCoaisle T 𝒞)
    (h𝒞s : ∀ {X : FactorisationOperad.{w}} {Λ : Type t} {B : Discrete Λ ⥤ 𝒯 X} {c : Cocone B},
      IsColimit c → (∀ l, 𝒞 X (B.obj l)) → 𝒞 X c.pt)
    (h𝒞F : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ →
      F.valueJoins M (single d) ≤ 𝒞 (single d))
    (hF : F.KeepsUnitsIn 𝒬 hP) (hF' : F.KeepsUnitsFirst hP)
    (H : ∀ {W : FDComod k A} (g : F.toFunctor.obj (𝟙_ (FDComod k A)) ⟶ F.toFunctor.obj W),
      P.IsHomLift (𝟙 (steps 1)) g → ∃! f : 𝟙_ (FDComod k A) ⟶ W, F.toFunctor.map f = g)
    (H₀ : ∀ {d : FactorisationColour.{w}}, d.cluster = ⊥ → ∀ {m : ℕ} {f : steps m ⟶ single d}
      {J : 𝒯 (single d)}, F.IsValueJoin (fun _ => 𝟙_ _) f ((M.incl _).obj J) →
        ∀ {N : 𝒯 (single d)}, 𝒬 ((M.incl _).obj N) → 𝒞 _ N → ∀ φ : J ⟶ N⟦(-1 : ℤ)⟧, φ = 0)
    (H₁ : ∀ {c : FactorisationColour.{w}} {m : ℕ} {f : steps m ⟶ single c} {J : 𝒯 (single c)},
      F.IsValueJoin (fun _ => 𝟙_ _) f ((M.incl _).obj J) → ∀ {i j : c.Label}, c.cluster i j →
        i ≠ j → ∀ {G : 𝒯 (single c)}, 𝒬 ((M.incl _).obj G) → 𝒞 _ G →
          IsSupportedOnDiagonal T (X := single c) (a := (0 : Fin 1)) i j G → ∀ φ : J ⟶ G, φ = 0)
    (hc : F.IsFullyFaithful → F.IsRigid → ∀ (V : FDComod k A) [Simple V] (c : V ⊗ V ⟶ V ⊗ V),
      F.IsExchangedBy c → ∃ v : V, v ≠ 0 ∧
        Hom.toLinearMap (M := V ⊗ V) (N := V ⊗ V) c (v ⊗ₜ[k] v) = v ⊗ₜ[k] v) :
    ∃ S : OneLabelFunctor (FDComod k A) P, S.toFunctor = F.toFunctor ∧ S.IsExchanged ∧
      S.IsFullyFaithful ∧ S.IsRigid ∧ HasRigidJoins.{t} S M 𝒬 := by
  let _ : RightRigidCategory (FDComod k A) :=
    { rightDual := fun M => (nonempty_hasRightDual M).some }
  have h₁ : (FactorisationColour.whole.{w} 0 true).cluster = ⊥ :=
    Setoid.ext fun i j => ⟨fun _ => Subsingleton.elim (α := Fin 1) i j, fun _ => trivial⟩
  have hff := isFullyFaithful_of_mem h𝒬 hF𝒬 hF H
  have hR := isRigid_pair_of_mem h𝒬 hF𝒬 h𝒬' h𝒞 hF hF' (fun i hi => h𝒞F h₁ _ (mem_valueJoins i hi))
    fun {_ _ _} hJ {_ _} hij => H₁ hJ trivial hij
  obtain ⟨S, hS, hS'⟩ := exists_isExchanged hA hP F hff hR (hc hff hR)
  refine ⟨S, hS, hS', hff.congr hS, hR.of_isos hP fun V => ?_, hasRigidJoins_of_mem h𝒬 (hS ▸ hF𝒬)
    h𝒬' (hs.congr hS) h𝒞 h𝒞s (fun hd N ⟨p, V, f, hN⟩ =>
      h𝒞F hd N ⟨p, V, f, (isValueJoin_congr hS).1 hN⟩) (hF.congr hS) (hF'.congr hS)
        (fun {_} hd {_ _ _} hJ => H₀ hd ((isValueJoin_congr hS).1 hJ))
          fun {_ _ _ _} hJ => H₁ ((isValueJoin_congr hS).1 hJ)⟩
  rw [hS]
  exact ⟨V, F.toFunctor.map (𝟙 V), F.isHomLift_map _, inferInstance⟩

end SatakeTheory.OneLabelFunctor

end

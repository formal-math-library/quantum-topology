import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.TupleDegrees
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.LineFunctor

/-!
# Crystals in arbitrarily high degrees

The t-structure of crystals on a smooth scheme, and on the tuples of its points, is separated: a
crystal is zero if its shifts receive no morphisms from connective crystals.

## Main results

* `SatakeTheory.CoarseFunctor.isZero_crystal_of_forall_shift`: schemes.
* `SatakeTheory.CoarseFunctor.isZero_tuples_of_forall_shift`: tuples of points.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint LanglandsStatement
  LanglandsSpectral Triangulated
open BeilinsonDrinfeld (power property_power_hom)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

/-- **Crystals in arbitrarily high degrees are zero**: a crystal on a smooth scheme is zero if its
shifts receive no morphisms from connective crystals. -/
theorem isZero_crystal_of_forall_shift (X : (smoothSeparatedFiniteType k).FullSubcategory)
    {M : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)}
    (h : ∀ (n : ℤ) (N : StableHomotopy (isStableCategory_qcoh (schemePrestack X.obj).deRham)),
      connectiveHo _ N → Subsingleton (N ⟶ M⟦n⟧)) : IsZero M := by
  obtain ⟨t, ht⟩ := exists_tStructure_crystals X
  have hv (n : ℤ) : ChartsVanish M.as.as n := fun c hs hc => by
    have h₁ : t.ge 1 (M⟦-n⟧) := ((t.isGE_iff_orthogonal 0 1 rfl _).2 fun N f hN =>
      have := h (-n) N (isConnectiveSheaf_of_chartsVanish X ((ht N.as.as).1.1 hN.le))
      Subsingleton.elim _ _).ge
    have h₂ := (ht (M⟦-n⟧).as.as).2.1 h₁ 0 le_rfl c hs hc
    let := suspensionHasShift (isStableCategory_qcoh (schemePrestack X.obj).deRham)
    have h₃ := (homologyVanishes_valueTuple_shift_iff (suspensionShiftIso
      (isStableCategory_qcoh (schemePrestack X.obj).deRham)) M _ (-n) 0).1 h₂
    rwa [zero_sub, neg_neg] at h₃
  have : t.IsLE M 0 := ⟨(ht M.as.as).1.2 fun n _ => hv n⟩
  have : t.IsGE M 1 := ⟨(ht M.as.as).2.2 fun n _ => hv n⟩
  exact t.isZero M 0 1

/-- **Crystals on tuples of points in arbitrarily high degrees are zero.** -/
theorem isZero_tuples_of_forall_shift (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] (K : Type u) [Finite K]
    {Z : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K))}
    (h : ∀ (n : ℤ) (N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K))),
      connectiveHo _ N → Subsingleton (N ⟶ Z⟦n⟧)) : IsZero Z := by
  have : MorphismProperty.IsMultiplicative @Smooth := { id_mem := fun _ => inferInstance }
  let Y : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨power X K, property_power_hom @Smooth inferInstance K,
      property_power_hom @IsSeparated inferInstance K,
      property_power_hom @QuasiCompact inferInstance K⟩
  let f : tuplesDeRham X K ⟶ (schemePrestack Y.obj).deRham := tuplesToPower X K
  have : IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map f) := isIso_points_tuplesToPower X K
  have : IsIso f := isIso_of_reflects_iso f (ObjectProperty.ι _ ⋙ Over.forget _)
  have e₁ : sheafPullback (inv f) ⋙ sheafPullback f = 𝟭 _ := by
    rw [← sheafPullback_comp, IsIso.hom_inv_id, sheafPullback_id]
  have e₂ : sheafPullback f ⋙ sheafPullback (inv f) = 𝟭 _ := by
    rw [← sheafPullback_comp, IsIso.inv_hom_id, sheafPullback_id]
  have : (sheafPullback f).Faithful := Functor.Faithful.of_comp_eq e₂
  let E : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X K)) ⥤
      StableHomotopy (isStableCategory_qcoh (schemePrestack Y.obj).deRham) :=
    StableHomotopy.map _ _ (underlyingPullback (inv f))
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (hC := isStableCategory_qcoh (tuplesDeRham X K))
    (hD := isStableCategory_qcoh (schemePrestack Y.obj).deRham)
    (preservesSmallColimits_underlyingPullback_field (inv f))
  have h₀ : IsZero (E.obj Z) := isZero_crystal_of_forall_shift Y fun n N hN => by
    have h₁ (W : qcohHo.obj (op (tuplesDeRham X K))) : ((sheafPullback f).obj N ⟶
        (sheafPullback (inv f) ⋙ sheafPullback f).obj W) = ((sheafPullback f).obj N ⟶ W) := by
      rw [e₁]
      rfl
    have h₁ := (Equiv.cast (h₁ ((shiftFunctor (StableHomotopy _) n).obj Z))).subsingleton_congr.2
      (h n _ (connectiveHo_pullback f hN))
    have h₂ : Subsingleton (N ⟶ (shiftFunctor _ n ⋙ E).obj Z) :=
      ⟨fun a b => (sheafPullback f).map_injective (h₁.elim _ _)⟩
    exact ((E.commShiftIso n).app Z).symm.homToEquiv.subsingleton
  have h₁ : IsZero ((sheafPullback (inv f) ⋙ sheafPullback f).obj Z) :=
    Tori.isZero_sheafPullback f h₀
  rwa [e₁] at h₁

end SatakeTheory.CoarseFunctor

end

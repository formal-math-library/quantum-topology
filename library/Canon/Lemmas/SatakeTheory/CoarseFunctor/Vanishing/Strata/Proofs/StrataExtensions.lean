import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataConnective
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.ValueHomology
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.CrystalBounds

/-!
# Extensions of sheaves that are connective on the strata

The connective sheaves, and those that are connective on the strata of the tuples of points, are
closed under extensions, suspension and coproducts in the homotopy category.

## Main results

* `SatakeTheory.CoarseFunctor.isTriangulatedClosed₂_strataConnective`: extensions.
* `SatakeTheory.CoarseFunctor.strataConnective_shift`: suspension.
* `SatakeTheory.CoarseFunctor.isClosedUnderColimitsOfShape_strataConnective`: coproducts.
-/

universe u

open CategoryTheory Limits Pretriangulated Opposite Simplicial SSet AlgebraicGeometry InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k]

section Connective

variable {T : Prestack k}

instance isClosedUnderIsomorphisms_connectiveHo : ObjectProperty.IsClosedUnderIsomorphisms
    (C := StableHomotopy (isStableCategory_qcoh T)) (connectiveHo T) :=
  inferInstanceAs (ObjectProperty.IsClosedUnderIsomorphisms (C := qcohHo.obj (op T))
    (connectiveHo T))

/-- Extensions of connective sheaves. -/
instance isTriangulatedClosed₂_connectiveHo : ObjectProperty.IsTriangulatedClosed₂
    (C := StableHomotopy (isStableCategory_qcoh T)) (connectiveHo T) :=
  .mk' fun D hD h₁ h₃ p a n hn => by
    obtain ⟨h, _, -, H⟩ := exists_valueHomology p n
    exact (H D.obj₂.as.as).1 ((h.map_distinguished_exact D hD).isZero_of_both_zeros
      (((H D.obj₁.as.as).2 fun a => h₁ p a n hn).eq_of_src _ _)
        (((H D.obj₃.as.as).2 fun a => h₃ p a n hn).eq_of_tgt _ _)) a

/-- Suspensions of connective sheaves. -/
theorem connectiveHo_shift {Z : StableHomotopy (isStableCategory_qcoh T)} (hZ : connectiveHo T Z) :
    connectiveHo T (Z⟦(1 : ℤ)⟧ : StableHomotopy (isStableCategory_qcoh T)) := fun p a n hn => by
  let := suspensionHasShift (isStableCategory_qcoh T)
  exact (homologyVanishes_valueTuple_shift_iff (suspensionShiftIso (isStableCategory_qcoh T)) Z p 1
    n).2 (fun a => hZ p a _ (by lia)) a

/-- Homology in one degree vanishes on coproducts. -/
theorem homologyVanishes_of_isColimit_cofan {I : Type u}
    {B : I → StableHomotopy (isStableCategory_qcoh T)} {c : Cofan B} (hc : IsColimit c)
    {p : (dgPoints T : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (h : ∀ j a, ((valueTuple T (B j).as.as p).obj a).toDGModule.HomologyVanishes n) :
    ∀ a, ((valueTuple T c.pt.as.as p).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra T).app _ p = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have hC := isStableCategory_qcoh T
  have := hC.quasicategory
  have key (F : (QCoh T : SSet.{u + 1}) _⦋0⦌) :
      (∀ a, ((valueTuple T F p).obj a).toDGModule.HomologyVanishes n) ↔
        (moduleOf R ((pointValue hR).app _ F)).toDGModule.HomologyVanishes n := by
    rw [valueTuple_eq_pointValue hR]
    exact ⟨fun h => h 0, fun h _ => h⟩
  obtain ⟨g, x, c', hg, ⟨L⟩, hx, hB⟩ :=
    DiscreteDiagram.exists_isColimitCocone_cofan (isCocomplete_qcoh T) B
  have := quasicategory_moduleCategory R
  have hk := (InfinityCat.preservesSmallColimits_iff _).1 (preservesSmallColimits_pointValue hR)
    (DiscreteDiagram.sset (Shrink.{u + 1} I)) (fun _ => small_map (equivShrink.{u + 1} I).symm) g x
      hg
  have : Small.{u} (Shrink.{u + 1} I) := small_map (equivShrink.{u + 1} I).symm
  have hv := homologyVanishes_of_isColimitCocone hk (n := n) fun j => ?_
  · have hx' : c'.pt = hoObj x := hx
    have e : c.pt ≅ hoObj x := hc.coconePointUniqueUpToIso L ≪≫ eqToIso hx'
    exact forall_valueTuple_of_retract (F := c.pt.as.as) (F' := x) (.ofIso e) p
      (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg) ((key x).2 hv)
  · obtain ⟨j, rfl⟩ := (equivShrink.{u + 1} I).surjective j
    have e := hB j
    have := (key _).1 (h j)
    rw [e] at this
    exact this

/-- Coproducts of connective sheaves. -/
instance isClosedUnderColimitsOfShape_connectiveHo (I : Type u) :
    ObjectProperty.IsClosedUnderColimitsOfShape (C := StableHomotopy (isStableCategory_qcoh T))
      (connectiveHo T) (Discrete I) where
  colimitsOfShape_le := by
    rintro Z ⟨P⟩ p a n hn
    exact homologyVanishes_of_isColimit_cofan ((IsColimit.precomposeHomEquiv
      Discrete.natIsoFunctor.symm _).symm P.isColimit) (fun j a => P.prop_diag_obj ⟨j⟩ p a n hn) a

end Connective

variable {X : Over (Spec (CommRingCat.of k))} {J : Type u} {Y : Prestack k}
  {q : Y ⟶ tuplesDeRham X J}

instance isClosedUnderIsomorphisms_strataConnective : ObjectProperty.IsClosedUnderIsomorphisms
    (C := StableHomotopy (isStableCategory_qcoh Y)) (strataConnective q) :=
  inferInstanceAs (ObjectProperty.IsClosedUnderIsomorphisms (C := qcohHo.obj (op Y))
    (strataConnective q))

/-- Pullback of sheaves is exact. -/
theorem exists_isTriangulated_sheafPullback {T : Prestack k} (g : T ⟶ Y) :
    ∃ F : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh T),
      F = sheafPullback g ∧ (∃ _ : F.CommShift ℤ, F.IsTriangulated) ∧
        ∀ I : Type u, PreservesColimitsOfShape (Discrete I) F :=
  have := (isStableCategory_qcoh Y).quasicategory
  have := (isStableCategory_qcoh T).quasicategory
  ⟨StableHomotopy.map _ _ (underlyingPullback g), rfl,
    StableHomotopy.exists_isTriangulated_map.{u, u + 1}
      (preservesSmallColimits_underlyingPullback_field g), fun I =>
        DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_qcoh Y) (fun _ _ =>
          (InfinityCat.preservesSmallColimits_iff _).1
            (preservesSmallColimits_underlyingPullback_field g) _ fun _ => ‹Small.{u} _›) I⟩

/-- **Extensions** of sheaves that are connective on the strata. -/
instance isTriangulatedClosed₂_strataConnective : ObjectProperty.IsTriangulatedClosed₂
    (C := StableHomotopy (isStableCategory_qcoh Y)) (strataConnective q) :=
  .mk' fun D hD h₁ h₃ => by
    intro K f hf T g t ht
    obtain ⟨F, hF, ⟨_, _⟩, -⟩ := exists_isTriangulated_sheafPullback g
    have h₁' : connectiveHo T (F.mapTriangle.obj D).obj₁ := hF ▸ h₁ hf g t ht
    have h₃' : connectiveHo T (F.mapTriangle.obj D).obj₃ := hF ▸ h₃ hf g t ht
    exact hF ▸ ObjectProperty.ext_of_isTriangulatedClosed₂ (C := StableHomotopy
      (isStableCategory_qcoh T)) (connectiveHo T) (F.mapTriangle.obj D) (F.map_distinguished D hD)
        h₁' h₃'

/-- **Suspensions** of sheaves that are connective on the strata. -/
theorem strataConnective_shift {Z : StableHomotopy (isStableCategory_qcoh Y)}
    (hZ : strataConnective q Z) : strataConnective q
      (Z⟦(1 : ℤ)⟧ : StableHomotopy (isStableCategory_qcoh Y)) := fun K f hf T g t ht => by
  obtain ⟨F, hF, ⟨_, _⟩, -⟩ := exists_isTriangulated_sheafPullback g
  have h : connectiveHo T (F.obj Z) := hF ▸ hZ hf g t ht
  exact hF ▸ ObjectProperty.prop_of_iso (C := StableHomotopy (isStableCategory_qcoh T))
    (connectiveHo T) ((F.commShiftIso (1 : ℤ)).app Z).symm (connectiveHo_shift h)

/-- Pullback keeps coproducts connective. -/
theorem connectiveHo_pullback_of_isColimit {I : Type u} {T : Prestack k} (g : T ⟶ Y)
    {B : Discrete I ⥤ StableHomotopy (isStableCategory_qcoh Y)} {c : Cocone B} (hc : IsColimit c)
    (h : ∀ j, connectiveHo T ((sheafPullback g).obj (B.obj j))) :
    connectiveHo T ((sheafPullback g).obj c.pt) := by
  obtain ⟨F, hF, -, hF'⟩ := exists_isTriangulated_sheafPullback g
  have := hF' I
  have key (P : ObjectProperty (StableHomotopy (isStableCategory_qcoh T)))
      [P.IsClosedUnderColimitsOfShape (Discrete I)] (h : ∀ j, P (F.obj (B.obj j))) :
      P (F.obj c.pt) := P.prop_of_isColimit (isColimitOfPreserves F hc) h
  exact hF ▸ key (connectiveHo T) fun j => hF ▸ h j

/-- **Coproducts** of sheaves that are connective on the strata. -/
instance isClosedUnderColimitsOfShape_strataConnective (I : Type u) :
    ObjectProperty.IsClosedUnderColimitsOfShape (C := StableHomotopy (isStableCategory_qcoh Y))
      (strataConnective q) (Discrete I) where
  colimitsOfShape_le Z := fun ⟨P⟩ => fun _ _ hf _ g t ht =>
    connectiveHo_pullback_of_isColimit (c := ⟨Z, P.ι⟩) g P.isColimit fun j =>
      P.prop_diag_obj j hf g t ht

end SatakeTheory.CoarseFunctor

end

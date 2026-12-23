import Canon.Lemmas.CategoryTheory.Triangulated.CompactThick
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ActedMaps
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals

/-!
# Maps of crystals on a quotient out of compact crystals

Let a connected group act on a functor whose points are those of a locus of a prestack.  A map out
of a crystal on the quotient whose pullback comes from a compact crystal supported in the locus is a
map of the pullbacks, if the compact crystal has no maps to the loops of the one that gives the
target.  For the crystals whose loops receive no maps from it are closed under coproducts.

## Main results

* `SatakeTheory.subsingleton_hom_of_factorsFiniteSums`: maps from a compact object to coproducts.
* `SatakeTheory.exists_loopClass`: the class of objects whose loops receive no maps.
* `SatakeTheory.bijective_hoPullback_actedAtlas_of_compact`: maps of crystals on the quotient.
-/

universe w u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.ClassicalPrestack
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums sigmaProj sigmaRestrict)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

namespace SatakeTheory

/-- Let a functor keep coproducts, be bijective on maps out of a compact object and reach all
objects.  The image of the compact object has no maps to a coproduct of objects to which it has
none. -/
theorem subsingleton_hom_of_factorsFiniteSums {C D : Type*} [Category* C] [Preadditive C]
    [Category* D] {J : Type w} [HasColimitsOfShape (Discrete J) C] {F : C ⥤ D}
    [PreservesColimitsOfShape (Discrete J) F] {X : C} (hX : factorsFiniteSums.{w} C X)
    (hF : ∀ Z, Function.Bijective (F.map : (X ⟶ Z) → _)) (hs : ∀ K : D, ∃ L, Nonempty (F.obj L ≅ K))
    {K : J → D} {K' : D} {c : ∀ j, K j ⟶ K'} (hc : IsColimit (Cofan.mk K' c))
    (h : ∀ j, Subsingleton (F.obj X ⟶ K j)) : Subsingleton (F.obj X ⟶ K') := by
  choose L e using fun j => hs (K j)
  let e (j : J) : F.obj (L j) ≅ K j := (e j).some
  have hL (j : J) (f : X ⟶ L j) : f = 0 := (hF _).1 ((cancel_mono (e j).hom).1 ((h j).elim _ _))
  have hL' (f : X ⟶ ∐ L) : f = 0 := by
    obtain ⟨s, hs⟩ := hX L f
    rw [← hs, sigmaRestrict, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hL j (f ≫ _), zero_comp]
  let i : F.obj (∐ L) ≅ K' :=
    (isColimitCofanMkObjOfIsColimit F _ _ (coproductIsCoproduct L)).coconePointsIsoOfNatIso hc
      (Discrete.natIso fun j => e j.as)
  have hf (f : F.obj X ⟶ K') : f = F.map 0 ≫ i.hom := by
    obtain ⟨g, hg⟩ := (hF _).2 (f ≫ i.inv)
    rw [← hL' g, hg, Category.assoc, i.inv_hom_id, Category.comp_id]
  exact ⟨fun f g => (hf f).trans (hf g).symm⟩

section

variable {C D : SSet.{u + 1}} {hC : IsStableCategory C} {hD : IsStableCategory D} {F : C ⟶ D}
  (hF : SSet.PreservesSmallColimits.{u} F) (hcC : SSet.IsCocomplete.{u} C) {x y : C _⦋0⦌}

include hF hcC

/-- **The class of objects whose loops receive no maps from a compact object.** -/
theorem exists_loopClass (hx : factorsFiniteSums.{u} (StableHomotopy hC) (hoObj x))
    (hFx : ∀ Z, Function.Bijective ((StableHomotopy.map hC hD F).map : (hoObj x ⟶ Z) → _))
    (hs : ∀ K, ∃ L, Nonempty ((StableHomotopy.map hC hD F).obj L ≅ K))
    (hxy : ∀ n K, IsIteratedSuspension C (n + 1) K y → Subsingleton (hoObj x ⟶ hoObj K)) :
    ∃ 𝒩 : Set (D _⦋0⦌), (∀ (J : Type u) (N : J → D _⦋0⦌) (N' : D _⦋0⦌), (∀ j, N j ∈ 𝒩) →
        (∃ c : ∀ j, hoObj (N j) ⟶ hoObj N', Nonempty (IsColimit (Cofan.mk (hoObj N') c))) →
          N' ∈ 𝒩) ∧
      (∀ N N', N ∈ 𝒩 → InfinityCat.IsSuspension _ N' N → N' ∈ 𝒩) ∧
      (∀ x', Nonempty (hoObj (F.app _ x) ≅ hoObj x') → x' ∈ leftOrthogonal _ 𝒩) ∧
      ∀ y', Nonempty (hoObj (F.app _ y) ≅ hoObj y') → y' ∈ 𝒩 := by
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hC) (hD := hD) hF
  let F' := StableHomotopy.map hC hD F
  have : HasCoproducts.{u} (StableHomotopy hC) := DiscreteDiagram.hasCoproducts.{u, u + 1} hcC
  have : ∀ J : Type u, PreservesColimitsOfShape (Discrete J) F' :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ hcC fun S hS =>
      (preservesSmallColimits_iff _).1 hF _ fun _ => hS
  have hloop {N N' : D _⦋0⦌} (h : InfinityCat.IsSuspension D N' N) :=
    StableHomotopy.nonempty_shift_iso hD (n := Int.negSucc 0) (x := N) (y := N')
      ⟨N, h, ⟨Iso.refl _⟩⟩
  refine ⟨{K | ∀ n : ℕ, Subsingleton (F'.obj (hoObj x) ⟶
    (shiftFunctor (StableHomotopy hD) (Int.negSucc n)).obj (hoObj K))},
    fun J N N' hN ⟨c, ⟨hc⟩⟩ n => ?_, fun N N' hN h n => ?_, fun x' ⟨i⟩ N hN N' h => ?_,
    fun y' ⟨i⟩ n => ?_⟩
  · exact subsingleton_hom_of_factorsFiniteSums hx hFx hs (isColimitCofanMkObjOfIsColimit
      (shiftFunctor (StableHomotopy hD) (Int.negSucc n)) _ _ hc) fun j => hN j n
  · obtain ⟨i⟩ := hloop h
    have j := (shiftFunctorAdd' (StableHomotopy hD) (Int.negSucc 0) (Int.negSucc n)
      (Int.negSucc (n + 1)) (by lia)).app (hoObj N) ≪≫ (shiftFunctor _ (Int.negSucc n)).mapIso i
    exact @Equiv.subsingleton _ _ ((Iso.refl _).homCongr j).symm (hN (n + 1))
  · obtain ⟨j⟩ := hloop h
    exact @Equiv.subsingleton _ _ (Iso.homCongr (C := StableHomotopy hD) i j).symm (hN 0)
  · obtain ⟨K, hK⟩ := Truncated.HomotopyCategory.mk_surjective
      ((shiftFunctor (StableHomotopy hC) (Int.negSucc n)).obj (hoObj y))
    have h : IsShift C (Int.negSucc n) y K :=
      let := suspensionHasShift hC
      (isShift_iff (suspensionShiftIso hC) hC _ y K).2 ⟨eqToIso hK.symm⟩
    have hK' : Subsingleton (hoObj x ⟶ hoObj K) := hxy n K h
    have j := F'.mapIso (eqToIso hK) ≪≫ (F'.commShiftIso (Int.negSucc n)).app (hoObj y) ≪≫
      (shiftFunctor (StableHomotopy hD) (Int.negSucc n)).mapIso i
    exact @Equiv.subsingleton _ _ ((Iso.refl _).homCongr j).symm
      (@Function.Surjective.subsingleton _ _ _ hK' (hFx (hoObj K)).2)

end

attribute [local instance] preadditiveCrystals

/-- **Maps on the quotient by a connected group from compact crystals.**  Let `A` be a functor on
which the group acts and whose points are those of a locus of `Y`. -/
theorem bijective_hoPullback_actedAtlas_of_compact {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {C : CommAlgCat.{u} k} [Algebra.Smooth k C]
    [ConnectedSpace (PrimeSpectrum C)] (g : G.obj C)
    (hg : ∀ R : CommAlgCat.{u} k, Function.Bijective fun φ : C ⟶ R => G.map φ g)
    (A : ActedFunctor G) {Y : ClassicalPrestack k}
    {Φ : (ofFunctor A.space).toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hff : ∀ a b : (ofFunctor A.space).obj, IsReduced ((ofFunctor A.space).p.obj b) →
      Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))
    {S O : Set Y.obj} (hcut : CutOut Y S O) (hΦ : CoversLocus Φ S)
    {M' N' : HoCrystals Y} (hM' : M'.as.as ∈ zeroCrystals Y O)
    (hc : factorsFiniteSums.{u} (HoCrystals Y) M')
    (hMN : ∀ n K, IsIteratedSuspension _ (n + 1) K N'.as.as → Subsingleton (M' ⟶ hoObj K))
    {M N : HoCrystals (quotient A)}
    (e : (hoPullback Φ).obj M' ≅ (hoPullback (actedAtlas A)).obj M)
    (e' : (hoPullback Φ).obj N' ≅ (hoPullback (actedAtlas A)).obj N) :
    Function.Bijective ((hoPullback (actedAtlas A)).map : (M ⟶ N) → _) := by
  obtain ⟨𝒩, h₁, h₂, h₃, h₄⟩ := exists_loopClass (hC := isStableCategory_qcoh Y.deRham)
    (hD := isStableCategory_qcoh (ofFunctor A.space).deRham) (F := dmodPullback Φ)
    (preservesSmallColimits_underlyingPullback_field _) (isCocomplete_qcoh _) (x := M'.as.as)
    (y := N'.as.as) hc (fun Z => hΦ.bijective_hoPullback_map hff hcut hM')
    (fun K => (hΦ.exists_hoPullback_iso hff hcut K).imp fun _ h => h.2) hMN
  exact bijective_hoPullback_actedAtlas g hg A h₁ h₂ (h₃ _ ⟨e⟩) (h₄ _ ⟨e'⟩)

end SatakeTheory

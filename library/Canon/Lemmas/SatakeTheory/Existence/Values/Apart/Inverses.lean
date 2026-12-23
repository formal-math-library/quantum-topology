import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.InverseMorphisms

/-!
# Morphisms of prestacks along equivalences

A prestack in groupoids that is equivalent to two others makes these equivalent.

## Main definitions and results

* `SatakeTheory.IsPointEquivalence`: fully faithful morphisms that reach every point.
* `SatakeTheory.isPointEquivalence_restrictPointsLift`: equivalences to the points with a property.
* `SatakeTheory.IsPointEquivalence.exists_extension`: the equivalence along two others.
-/

universe u

open CategoryTheory DerivedGeometry
open LanglandsTheory.BunPicard (ReachesPoints)

namespace SatakeTheory

variable {k : Type u} [CommRing k] {P Q S : ClassicalPrestack k}

/-- Composites of fully faithful morphisms. -/
theorem bijective_map_comp {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    {G : Q.toBasedCategory ⥤ᵇ S.toBasedCategory}
    (hF : ∀ a b, Function.Bijective (F.map : (a ⟶ b) → _))
    (hG : ∀ a b, Function.Bijective (G.map : (a ⟶ b) → _)) (a b : P.obj) :
    Function.Bijective ((F.comp G).map : (a ⟶ b) → _) :=
  (hG _ _).comp (hF a b)

/-- A fully faithful morphism that reaches every point. -/
structure IsPointEquivalence (F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory) : Prop where
  bijective_map (a b : P.obj) : Function.Bijective (F.map : (a ⟶ b) → _)
  reachesPoints : ReachesPoints F

/-- A fully faithful morphism is an equivalence to the points that it reaches. -/
theorem isPointEquivalence_restrictPointsLift {L : ObjectProperty Q.obj}
    {hL : ∀ {a b : Q.obj}, (a ⟶ b) → L a → L b} {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory}
    (hF : ∀ a b, Function.Bijective (F.map : (a ⟶ b) → _)) (h : ∀ a, L (F.obj a))
    (hr : ∀ y, L y → ∃ (x : P.obj) (φ : F.obj x ⟶ y), Q.p.IsHomLift (𝟙 (Q.p.obj y)) φ) :
    IsPointEquivalence (ClassicalPrestack.restrictPointsLift (hP := hL) F h) where
  bijective_map a b := ⟨fun _ _ e => (hF a b).1 (congrArg (·.hom) e), fun g =>
    ((hF a b).2 g.hom).imp fun _ e => L.hom_ext e⟩
  reachesPoints y := by
    obtain ⟨x, φ, hφ⟩ := hr y.obj y.property
    exact ⟨x, L.homMk φ, IsHomLift.of_fac' (L.ι ⋙ Q.p) _ _ _ rfl
      (@IsHomLift.fac' _ _ _ _ Q.p _ _ _ _ _ φ hφ)⟩

variable {F : P.toBasedCategory ⥤ᵇ Q.toBasedCategory} (hF : IsPointEquivalence F)

/-- Composites of equivalences. -/
theorem IsPointEquivalence.comp (hF : IsPointEquivalence F)
    {G : Q.toBasedCategory ⥤ᵇ S.toBasedCategory} (hG : IsPointEquivalence G) :
    IsPointEquivalence (F.comp G) :=
  ⟨bijective_map_comp hF.1 hG.1, hF.2.comp hG.2⟩

include hF in
/-- **An equivalence along two others.** -/
theorem IsPointEquivalence.exists_extension {E : P.toBasedCategory ⥤ᵇ S.toBasedCategory}
    (hE : IsPointEquivalence E) : ∃ G : Q.toBasedCategory ⥤ᵇ S.toBasedCategory,
      IsPointEquivalence G ∧ Nonempty (F.comp G ⟶ E) := by
  have : F.toFunctor.Full := ⟨(hF.1 _ _).2⟩
  have : F.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (hF.1 _ _).1 e⟩
  obtain ⟨G, _, _, ⟨α⟩⟩ := exists_inverse hF.2
  let ψ (x : P.obj) : G.obj (F.obj x) ⟶ x := F.toFunctor.preimage (α.toNatTrans.app (F.obj x))
  have hψ (x : P.obj) : F.map (ψ x) = α.toNatTrans.app (F.obj x) := F.toFunctor.map_preimage _
  have h (x : P.obj) : P.p.IsHomLift (𝟙 (P.p.obj x)) (ψ x) :=
    (F.isHomLift_iff _ _).1 (hψ x ▸ α.isHomLift (F.w_obj x))
  let β : F.comp G ⟶ BasedFunctor.id _ :=
    { app := ψ
      naturality x y f := F.toFunctor.map_injective ((F.map_comp _ _).trans
        ((congrArg (F.map (G.map (F.map f)) ≫ ·) (hψ y)).trans
          ((α.toNatTrans.naturality (F.map f)).trans ((congrArg (· ≫ F.map f) (hψ x).symm).trans
            (F.map_comp _ _).symm))))
      isHomLift' := h }
  have hG : IsPointEquivalence G := ⟨(Functor.FullyFaithful.ofFullyFaithful _).map_bijective,
    fun x => ⟨F.obj x, ψ x, h x⟩⟩
  exact ⟨G.comp E, hG.comp hE, ⟨BasedCategory.whiskerRight β E⟩⟩

end SatakeTheory

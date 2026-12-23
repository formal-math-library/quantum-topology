import Canon.Lemmas.SatakeTheory.CrystalMaps.FamilyPoints
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.DiscreteMaps
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SignedCrystals

/-!
# Descent of maps of crystals

Let `F` be a functor of sets on the points of a prestack in groupoids such that elements exist
smooth locally.  If the mapping spaces between the pullbacks of two crystals to the families of
elements of `F` are discrete, so is the mapping space of the crystals, and the maps of the crystals
are the maps of their pullbacks to the elements with equal pullbacks to pairs.

## Main results

* `SatakeTheory.exists_descended_map`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat Limits
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsTheory (dmodPullback_comp_eq)

noncomputable section

namespace SatakeTheory

section Points

variable {k : Type u} [CommRing k] {P : ClassicalPrestack k} (F : P.obj ⥤ Type u)

/-- The families of elements, over the points that have an element. -/
abbrev familiesProj (m : ℕ) : (elementsPrestack P (families F (Fin (m + 1)))).toBasedCategory ⥤ᵇ
    (restrictPoints P (hasElement F) hasElement_of_hom).toBasedCategory :=
  restrictPointsLift (elementsProj P (families F (Fin (m + 1)))) fun z => ⟨z.2 0⟩

/-- The elements, over the points that have an element. -/
abbrev reachedProj : (elementsPrestack P F).toBasedCategory ⥤ᵇ
    (restrictPoints P (hasElement F) hasElement_of_hom).toBasedCategory :=
  restrictPointsLift (elementsProj P F) fun z => ⟨z.2⟩

theorem leftFibrations_dgPointsMap_reachedProj :
    SSet.leftFibrations (Prestack.dgPointsMap (deRhamMap (reachedProj F))) := fun _ _ i hi => by
  let j := Prestack.dgPointsMap (deRhamMap (restrictPointsι P (hasElement F) hasElement_of_hom))
  have : Mono j := mono_dgPointsMap_restrictPointsι _ _
  have := MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (isPullback_dgPointsMap_classicalPoints (elementsProj P F))
    (leftFibrations_pointsMap_elementsProj P F) i hi
  refine ⟨fun {a b} sq => ?_⟩
  have sq' : CommSq a i (Prestack.dgPointsMap (deRhamMap (elementsProj P F))) (b ≫ j) :=
    ⟨(sq.w =≫ j :).trans (Category.assoc _ _ _)⟩
  exact ⟨⟨⟨sq'.lift, sq'.fac_left, (cancel_mono j).1 sq'.fac_right⟩⟩⟩

theorem exists_dgPointsMap_reachedProj (z) :
    ∃ u, (Prestack.dgPointsMap (deRhamMap (reachedProj F))).app (op ⦋0⦌) u = z := by
  let x := nerveEquiv
    ((classicalPoints (restrictPoints P (hasElement F) hasElement_of_hom)).app _ z)
  obtain ⟨s⟩ := x.property
  obtain ⟨u, -, hu⟩ := Types.exists_of_isPullback
    ((isPullback_dgPointsMap_classicalPoints (reachedProj F)).map ((evaluation _ _).obj (op ⦋0⦌)))
    (nerveEquiv.symm (⟨x.obj, s⟩ : F.Elements)) z (nerveEquiv.injective rfl)
  exact ⟨u, hu⟩

end Points

/-- Morphisms with equal images are images, for a composite with a functor that is bijective on
them. -/
theorem injective_and_exists_of_comp {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {T : A ⥤ C} {G : A ⥤ B} {H : B ⥤ C} (e : T = G ⋙ H) {U V : C ⥤ D} {x y : A}
    (hG : Function.Bijective (G.map : (x ⟶ y) → _))
    (hH : Function.Injective (H.map : (G.obj x ⟶ G.obj y) → _))
    (h : ∀ φ : H.obj (G.obj x) ⟶ H.obj (G.obj y), Arrow.mk (U.map φ) = Arrow.mk (V.map φ) →
      ∃ ψ, H.map ψ = φ) :
    Function.Injective (T.map : (x ⟶ y) → _) ∧ ∀ φ : T.obj x ⟶ T.obj y,
      Arrow.mk (U.map φ) = Arrow.mk (V.map φ) → ∃ ψ, T.map ψ = φ := by
  subst e
  refine ⟨hH.comp hG.1, fun φ hφ => ?_⟩
  obtain ⟨ψ', rfl⟩ := h φ hφ
  obtain ⟨ψ, rfl⟩ := hG.2 ψ'
  exact ⟨ψ, rfl⟩

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} (F : P.obj ⥤ Type u)

/-- Pullback of crystals, on homotopy categories. -/
abbrev hoPullback {X Y : ClassicalPrestack k} (G : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :=
  (hoFunctor.map (dmodPullback G)).toFunctor

/-- Descent along the elements, over the points that have an element. -/
theorem descends_reachedProj
    {M N : (Prestack.QCoh (deRham (restrictPoints P (hasElement F) hasElement_of_hom)) :
      SSet.{u + 1}) _⦋0⦌}
    (hfill : ∀ m : ℕ, SpheresBound (SSet.mapSpace _ ((dmodPullback (familiesProj F m)).app _ M)
      ((dmodPullback (familiesProj F m)).app _ N))) :
    SpheresBound (SSet.mapSpace _ M N) ∧
      Function.Injective ((hoPullback (reachedProj F)).map : (hoObj M ⟶ hoObj N) → _) ∧
      ∀ φ : hoObj ((dmodPullback (reachedProj F)).app _ M) ⟶
          hoObj ((dmodPullback (reachedProj F)).app _ N),
        Arrow.mk ((hoPullback (member F (0 : Fin 2))).map φ) =
            Arrow.mk ((hoPullback (member F (1 : Fin 2))).map φ) →
          ∃ ψ : hoObj M ⟶ hoObj N, (hoPullback (reachedProj F)).map ψ = φ :=
  have := mono_dgPointsMap_restrictPointsι (hasElement F) hasElement_of_hom
  descends_maps_of_spheresBound (g := deRhamMap (reachedProj F))
    (leftFibrations_dgPointsMap_reachedProj F) (exists_dgPointsMap_reachedProj F)
    (T := fun m => deRham (elementsPrestack P (families F (Fin (m.len + 1)))))
    (r := fun m => deRhamMap (familiesProj F m.len))
    (κ := fun m => tupleMap (fun i => Prestack.dgPointsMap (deRhamMap (member F i)))
      (Prestack.dgPointsMap (deRhamMap (familiesProj F m.len))) fun _ => rfl)
    (fun m => isIso_tupleMap_of_mono _ _ _
      (Prestack.dgPointsMap (deRhamMap (restrictPointsι P (hasElement F) hasElement_of_hom)))
      (fun _ => rfl) (isIso_tupleMap_member F m) rfl)
    (fun _ => rfl) (t := fun i => deRhamMap (member F i)) (fun _ => rfl) fun m => hfill m.len

/-- **Maps of crystals descend along sets of points that exist smooth locally**, when the mapping
spaces upstairs are discrete. -/
theorem exists_descended_map
    (hF : ∀ x : P.obj, IsReduced (P.p.obj x) → ∀ p : PrimeSpectrum (P.p.obj x),
      ∃ (y : P.obj) (m : x ⟶ y), Nonempty (F.obj y) ∧ (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom))
    {M N : (Prestack.QCoh (deRham P) : SSet.{u + 1}) _⦋0⦌}
    (hfill : ∀ (m n : ℕ) (β : (∂Δ[n + 2] : SSet.{u + 1}) ⟶ SSet.mapSpace _
      ((dmodPullback (elementsProj P (families F (Fin (m + 1))))).app _ M)
      ((dmodPullback (elementsProj P (families F (Fin (m + 1))))).app _ N)),
        ∃ σ : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ σ = β) :
    (∀ (n : ℕ) (β : (∂Δ[n + 2] : SSet.{u + 1}) ⟶ SSet.mapSpace _ M N),
        ∃ σ : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ σ = β) ∧
      Function.Injective ((hoPullback (elementsProj P F)).map :
        (hoObj M ⟶ hoObj N) → _) ∧
      ∀ φ : (hoPullback (elementsProj P F)).obj (hoObj M) ⟶
          (hoPullback (elementsProj P F)).obj (hoObj N),
        Arrow.mk ((hoPullback (member F (0 : Fin 2))).map φ) =
            Arrow.mk ((hoPullback (member F (1 : Fin 2))).map φ) →
          ∃ ψ : hoObj M ⟶ hoObj N, (hoPullback (elementsProj P F)).map ψ = φ := by
  let i := restrictPointsι P (hasElement F) hasElement_of_hom
  have := fun X : Prestack k => Prestack.quasicategory_qcoh X
  have hi : InfinityCat.IsFullyFaithful (dmodPullback i) := IsEquivalence.isFullyFaithful
    (OneLabel.isEquivalence_dmodPullback_restrictPointsι_of_isReduced hasElement_of_hom hF)
  have e : hoPullback (elementsProj P F) = hoPullback i ⋙ hoPullback (reachedProj F) := by
    rw [hoPullback, show dmodPullback (elementsProj P F) = _ from
      dmodPullback_comp_eq (reachedProj F) i, Functor.map_comp]
    rfl
  obtain ⟨h₁, h₂, h₃⟩ := descends_reachedProj F (M := (dmodPullback i).app _ M)
    (N := (dmodPullback i).app _ N) fun m => by
      have h := hfill m
      rw [show dmodPullback (elementsProj P (families F (Fin (m + 1)))) = _ from
        dmodPullback_comp_eq (familiesProj F m) i] at h
      exact h
  obtain ⟨g, ⟨H⟩, -⟩ := isFullyFaithful_iff.1 hi M N
  have := underObjects.kanComplex_mapSpace M N
  exact ⟨h₁.of_homotopy H, injective_and_exists_of_comp e
    (MappingClass.bijective_map_of_isHomotopyEquivalence _ (isFullyFaithful_iff.1 hi M N)) h₂ h₃⟩

end SatakeTheory

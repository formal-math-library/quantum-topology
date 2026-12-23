import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.ProductMaps

/-!
# Maps from products to the direct image of a structure sheaf

Let `e` be the left adjoint of a Langlands functor, and `N` the direct image of a structure sheaf.
If `e` kills the maps from the structure sheaf of local systems to `N`, it kills the maps from
products to `N`.

## Main results

* `SatakeTheory.MainEquivalence.exists_mul_directImage`: the multiplication of a direct image.
* `SatakeTheory.MainEquivalence.eq_zero_of_mem_closure`: maps that come from products.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- The direct image of a structure sheaf has a multiplication with a left unit. -/
theorem exists_mul_directImage {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k} {f : Y ⟶ Z}
    {Q : StableHomotopy (isStableCategory_qcoh Y) ⥤ StableHomotopy (isStableCategory_qcoh Z)}
    (adjQ : StableHomotopy.map _ _ (underlyingPullback f) ⊣ Q) :
    ∃ (u : 𝟙_ (sheafColours Z) ⟶ (toColours Z).obj (Q.obj (unitObject Y)))
      (m : (toColours Z).obj (Q.obj (unitObject Y)) ⊗ (toColours Z).obj (Q.obj (unitObject Y)) ⟶
        (toColours Z).obj (Q.obj (unitObject Y))), u ▷ _ ≫ m = (λ_ _).hom := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have hT (Y : Prestack k) : (toColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  let E (Y : Prestack k) := (toColours Y).asEquivalence
  let i : (E Z).inverse ⋙ hoPull f ⋙ toColours Y ≅ colourPullback f :=
    Functor.isoWhiskerLeft (E Z).inverse (toColoursPull hq f) ≪≫
      Functor.isoWhiskerRight (E Z).counitIso (colourPullback f)
  let adj : colourPullback f ⊣ ((E Y).inverse ⋙ Q) ⋙ toColours Z :=
    ((E Z).symm.toAdjunction.comp (adjQ.comp (E Y).toAdjunction)).ofNatIsoLeft i
  obtain ⟨u, m, h⟩ := exists_mul_of_adjunction adj
  obtain ⟨j⟩ := nonempty_toColours_unitObject_iso hq Y
  exact exists_mul_of_iso h ((Q ⋙ toColours Z).mapIso
    ((E Y).inverse.mapIso j.symm ≪≫ ((E Y).unitIso.app (unitObject Y)).symm))

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : IsSatakeMap P Pd η S) {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hL : IsDetLine L) (hη : IsClassifyingStack k Hd η)
  (hLS : IsPerfectArtinStack (localSystems X BG)) (hc : SSet.PreservesSmallColimits.{u} c)
  (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)} (adj : e ⊣ StableHomotopy.map _ _ c)
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Monoidal]
  {Y : Prestack k} {f : Y ⟶ localSystems X BG} {Q : StableHomotopy (isStableCategory_qcoh Y) ⥤
    StableHomotopy (isStableCategory_qcoh (localSystems X BG))}
  (adjQ : StableHomotopy.map _ _ (underlyingPullback f) ⊣ Q)

include hG hS hL hη hLS hc hc' adj adjQ

/-- **Maps that come from products**: if the left adjoint of a Langlands functor kills the maps from
the structure sheaf to the direct image of a structure sheaf, maps to the value of this direct image
that come from products are zero. -/
theorem eq_zero_of_mem_closure
    (hu : ∀ g : unitObject (localSystems X BG) ⟶ Q.obj (unitObject Y), e.map g = 0)
    {Z : StableHomotopy (isStableCategory_halfTwisted L)} {a : Z ⟶ e.obj (Q.obj (unitObject Y))}
    (ha : a ∈ AddSubgroup.closure {b | ∃ (N : _) (_ : IsProductColour V N) (a' : _ ⟶ e.obj N)
      (g : N ⟶ _), b = a' ≫ e.map g}) : a = 0 := by
  obtain ⟨u, m, hm⟩ := exists_mul_directImage adjQ
  have hV (U) : ∃ V', Nonempty (ExactPairing (V.obj U) V') := by
    obtain ⟨d⟩ := FDComod.nonempty_hasRightDual U
    exact ⟨_, ⟨Functor.Monoidal.mapExactPairing V U Uᘁ⟩⟩
  induction ha using AddSubgroup.closure_induction with
  | mem b hb =>
    obtain ⟨N, hN, a', g, rfl⟩ := hb
    rw [map_eq_zero_of_isProductColour hG hS hL hη hLS hc hc' adj hV hN hm hu g, comp_zero]
  | zero => rfl
  | add x y _ _ hx hy => rw [hx, hy, add_zero]
  | neg x _ hx => rw [hx, neg_zero]

end SatakeTheory.MainEquivalence

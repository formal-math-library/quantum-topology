import Canon.Lemmas.MainEquivalence.Quotients.Proofs.LocalAgreement
import Canon.Lemmas.MainEquivalence.StandardChains.Proofs.StandardSteps
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.SmoothDetection

/-!
# Crystals that are invertible at points

The class of a crystal on a prestack is a unit at a point if its restriction to the algebra of the
point is invertible.  This is seen smooth locally, and at points that map to all others it gives an
invertible crystal.  The crystal at a member of a tuple of half-twisted sheaves is a unit at the
modifications by a cocharacter when this holds for the member alone.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsUnitAt`: crystals that are invertible at a point.
* `SatakeTheory.MainEquivalence.isUnitAt_of_smooth`: this is smooth local.
* `SatakeTheory.MainEquivalence.isUnit_of_isUnitAt`: crystals that are invertible at enough points.
* `SatakeTheory.MainEquivalence.isUnitAt_of_member`: members of a tuple.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsSpectral SatakeTheory.LocalHecke LanglandsTheory.Hecke
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open _root_.MainEquivalence (IsCocharacterStep alongMap alongMap_map)

namespace SatakeTheory.MainEquivalence

section Points

variable {k : Type u} [Field k] [CharZero k] {Z Z' : ClassicalPrestack k}
  {c : SheafClasses Z.deRham} {c' : SheafClasses Z'.deRham} {a b : Z.obj}

/-- The class of a crystal **is a unit at a point**. -/
def IsUnitAt (c : SheafClasses Z.deRham) (a : Z.obj) : Prop :=
  IsUnit (pullbackClass (deRhamMap (pointsTo a)) c)

/-- Units at a point are units at the points to which it maps. -/
theorem IsUnitAt.of_hom (h : IsUnitAt c a) (m : a ⟶ b) : IsUnitAt c b :=
  (congrArg IsUnit (alongMap_map m c)).mp (h.map _)

/-- **Units at the image of a point** are those of the pullback at the point. -/
theorem isUnitAt_pullbackClass_iff (G : Z.toBasedCategory ⥤ᵇ Z'.toBasedCategory) :
    IsUnitAt (pullbackClass (deRhamMap G) c') a ↔ IsUnitAt c' (G.obj a) := by
  have e : pullbackClass (deRhamMap (pointsTo a)) (pullbackClass (deRhamMap G) c') =
      pullbackClass (deRhamMap ((pointsTo a).comp G)) c' := pullbackClass_pullbackClass _ _ _
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (congrArg IsUnit (_root_.MainEquivalence.alongMap_pullbackClass_pointsTo (G := G)
      (a := a) (b := G.obj a) (m := 𝟙 _) (IsHomLift.id_lift_eqToHom_domain (G.w_obj a).symm
        (G.w_obj a)) c')).mp (((congrArg IsUnit e).mp h).map _)
  · let f : Z'.p.obj (G.obj a) ⟶ Z.p.obj a := eqToHom (G.w_obj a)
    obtain ⟨α⟩ := nonempty_pointsAlong_pointsTo_natTrans (G := BasedFunctor.id Z'.toBasedCategory)
      (G' := G) (a := G.obj a) (b := a) (f := f) (m := 𝟙 (G.obj a))
      (IsHomLift.id_lift_eqToHom_domain (G.w_obj a) rfl)
    have e' : alongMap f (pullbackClass (deRhamMap (pointsTo (G.obj a))) c') =
        pullbackClass (deRhamMap ((pointsTo a).comp G)) c' :=
      (pullbackClass_pullbackClass _ _ c').trans
        (DFunLike.congr_fun (Tori.pullbackClass_eq_of_natTrans α) c')
    exact (congrArg IsUnit (e'.trans e.symm)).mp (h.map _)

/-- **Units at a point** are seen smooth locally. -/
theorem isUnitAt_of_smooth (h : ∀ p : PrimeSpectrum (Z.p.obj a), ∃ (v : Z.obj) (m : a ⟶ v),
    (Z.p.map m).hom.toRingHom.Smooth ∧
      p ∈ Set.range (PrimeSpectrum.comap (Z.p.map m).hom.toRingHom) ∧ IsUnitAt c v) :
    IsUnitAt c a :=
  _root_.MainEquivalence.isUnit_of_smoothLocally fun p =>
    let ⟨_, m, hm, hp, hu⟩ := h p
    ⟨_, Z.p.map m, hm, hp, (congrArg IsUnit (alongMap_map m c)).mpr hu⟩

/-- **A crystal is invertible** if it is so at points that map to all points. -/
theorem isUnit_of_isUnitAt (h : ∀ z : Z.obj, ∃ (y : Z.obj) (_ : y ⟶ z), IsUnitAt c y) :
    IsUnit c := by
  obtain ⟨E, hE⟩ := Quotient.exists_rep c
  have : (toSheafColours Z.deRham).IsEquivalence := isEquivalence_toSheafColours _
  obtain ⟨M, hM⟩ : ∃ M, toSkeleton ((toSheafColours Z.deRham).obj M) = c :=
    ⟨_, (congr_toSkeleton_of_iso ((toSheafColours _).objObjPreimageIso E)).trans hE⟩
  refine (congrArg IsUnit hM).mp (isUnit_toSkeleton_of_family (ι := {y : Z.obj // IsUnitAt c y})
    (fun y => pointsTo y.1) (fun z _ p => ?_) M fun y => ?_)
  · obtain ⟨y, m, hy⟩ := h z
    obtain ⟨e, he⟩ := reached_pointsTo m
    exact ⟨⟨y, hy⟩, e, z, 𝟙 z, he, (Z.p.map_id z).symm ▸ .id _, p, by rw [Z.p.map_id]; rfl⟩
  · exact (congrArg IsUnit ((congrArg toSkeleton (Functor.congr_obj
      (sheafPullback_comp_toSheafColours _) M)).trans
        ((Tori.toSkeleton_colourPullback _ _).trans (congrArg _ hM)))).mpr y.2

end Points

section Members

attribute [local instance] quasicategory_dgAlgebra

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

omit [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Units at an image of a chain. -/
theorem isUnitAt_localTransport_iff {ρ σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ)
    {c : SheafClasses (operationPrestack _ _ (LanglandsTheory.leftFibrations_localPoints hL) σ)}
    {b : (localFibre hL ρ).obj} :
    IsUnitAt (pullbackClass (chainsIso hL σ).hom c) ((localTransport hL o).obj b) ↔
      IsUnitAt (pullbackClass (chainsIso hL ρ).hom (pullbackClass (pointTransport hL o) c)) b := by
  rw [← isUnitAt_pullbackClass_iff, pullbackClass_pullbackClass, ← chainsIso_pointTransport,
    pullbackClass_pullbackClass]

variable (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  (hA : IsCoCartesianFibration (automorphicFamily.proj k H X))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {T : HopfAlgebra.BorelTorus k H Λ} {κ : Λ →+ ℤ} {V : X.left.Opens}
  {S : FactorisationOperad.{u + 1}} {r : Fin (FactorisationOperad.toFinPtd.obj S).card}
  (hS : (S.colour r).isHecke = true) {x y : TwistedHo k H X} {θ : x ⟶ y}
  (hθ : (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap S r) θ)
  (hx : (twistedIndex k H X).obj x = S)
  (hy : (twistedIndex k H X).obj y = FactorisationOperad.single (S.colour r))

include hH hA hS hθ in
/-- **Units at a member of a tuple**, where the chain is a modification by a cocharacter, are those
of the member alone. -/
theorem isUnitAt_of_member (hV : ∀ {b : (localFibre hL
      (colourIdentity (FactorisationOperad.single (S.colour r)) (alone (S.colour r)))).obj},
      IsCocharacterStep T κ V b.1.chain → Algebra.Smooth k b.1.chain.algebra →
        IsUnitAt (pullbackClass (chainsIso hL _).hom (crystalClass hL hy (alone (S.colour r)))) b)
    {w : (localFibre hL (colourIdentity S r)).obj} (hw : IsCocharacterStep T κ V w.1.chain)
    (hw' : Algebra.Smooth k w.1.chain.algebra) :
    IsUnitAt (pullbackClass (chainsIso hL (colourIdentity S r)).hom (crystalClass hL hx r)) w := by
  obtain ⟨b, hb, ⟨i⟩, hb'⟩ := _root_.MainEquivalence.exists_isCocharacterStep_toAlone hL hH hS hw
  have h := hV hb' ((congrArg (fun R : CommAlgCat.{u} k => Algebra.Smooth k R)
    (((localTransport hL (toAlone S r)).w_obj b).trans hb)).mpr hw')
  rw [isUnitAt_localTransport_iff, ← pullbackClass_toMember hL hH hA r hθ hx hy,
    ← isUnitAt_localTransport_iff] at h
  exact h.of_hom i.hom

end Members

end SatakeTheory.MainEquivalence

end

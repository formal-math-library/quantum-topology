import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.DerivedGeometry.DG.Coherent
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.PrimeModules
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.DerivedGeometry.AffineSheaves.Pushforward
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.Proofs.LoopsSpec

/-!
# Points over fields generate the sheaves on a bounded affine prestack

Let `S` be a prestack with a strongly initial dg point, so that sheaves on `S` are the modules over
its algebra.  If this algebra has homology in finitely many degrees and noetherian homology in
degree zero, every localising subcategory of the homotopy category of sheaves on `S` that contains
the direct images from all points of `S` over fields is everything.

## Main definitions and results

* `SatakeTheory.IsFieldImage`: direct images from points over fields.
* `SatakeTheory.localizingClosure_isFieldImage`: they generate.
-/

universe u

open CategoryTheory Opposite Simplicial Limits SSet InfinityCat MonoidalCategory Pretriangulated
  CartesianMonoidalCategory InfinityFoundations DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace SatakeTheory

open CommDGAlgCat LanglandsTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- Direct images of sheaves from points over fields. -/
def IsFieldImage (Y : Prestack k) : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y)) :=
  fun N => ∃ (K : CommAlgCat.{u} k) (S : Prestack k) (z : S.points _⦋0⦌) (σ : S ⟶ Y)
    (T : StableHomotopy (isStableCategory_qcoh S) ⥤ StableHomotopy (isStableCategory_qcoh Y))
    (_ : StableHomotopy.map _ _ (underlyingPullback σ) ⊣ T) (M : _),
    IsField K ∧ IsStronglyInitial z ∧
      S.proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
        (ComposableArrows.mk₀ K) ∧ Nonempty (N ≅ T.obj M)

variable {S : Prestack k} {y : (dgPoints S : SSet.{u + 1}) _⦋0⦌}
  {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- **The point over a residue field** of the homology in degree zero of the algebra of a point. -/
theorem exists_residuePoint (hy : (dgPoints.algebra S).app _ y = algebraVertex R)
    (p : Ideal (zeroHomology R.1)) [p.IsPrime] :
    ∃ (F : {R : CommDGAlgCat.{u} k // IsSemifree R}) (φ : R.1 ⟶ F.1) (S' : Prestack k)
      (σ : S' ⟶ S) (x : (dgPoints S' : SSet.{u + 1}) _⦋0⦌)
      (e : Edge y ((dgPointsMap σ).app _ x)) (K : CommAlgCat.{u} k) (z : S'.points _⦋0⦌),
      IsFieldAlgebra F ∧ (∀ a, zeroHomologyMap φ a = 0 ↔ a ∈ p) ∧
        (dgPoints.algebra S').app _ x = algebraVertex F ∧ IsStronglyInitial x ∧
        (dgPoints.algebra S).app _ e.edge = (algebraEdge φ).edge ∧
        IsField K ∧ IsStronglyInitial z ∧
        S'.proj.app _ z = (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
          (ComposableArrows.mk₀ K) := by
  let L := p.ResidueField
  let F := resolvedAlgebra (ofAlgebra k L)
  let B : (DGAlgebra k) _⦋0⦌ := algebraVertex F
  let S' := Prestack.Spec ((toAnimated k).app _ B)
  obtain ⟨φ, hφ⟩ := exists_map_resolvedAlgebra R
    (IsScalarTower.toAlgHom k (zeroHomology R.1) L)
  obtain ⟨y', e, hy', he⟩ := (leftFibrations_dgPointsAlgebra S).exists_edge_lift y
    ((algebraEdge φ).ofEq hy.symm rfl)
  have := animatedAlgebras.quasicategory k
  have hx₀ : IsStronglyInitial (Prestack.Spec.identityPoint ((toAnimated k).app _ B)) :=
    HomInitial.isStronglyInitial_identity _
  obtain ⟨f, hf, hfx⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial S.property
    S'.proj hx₀ y'.1.1 (y'.2.trans ((congrArg ((toAnimated k).app _) hy').trans
      (Prestack.Spec.proj_identityPoint _).symm))
  let σ : S' ⟶ S := ObjectProperty.homMk (Over.homMk f hf)
  have hσ : (dgPointsMap σ).app _ (Spec.dgIdentityPoint B) = y' :=
    Subtype.ext (Prod.ext hfx hy'.symm)
  obtain ⟨ε, hε⟩ := RankOne.DerivedGeometry.exists_invertible_edge_resolvedPoint
    (Iso.refl (CommAlgCat.of k L))
  obtain ⟨I⟩ := hε.nonempty_invStruct
  obtain ⟨z, -, hz, hzL, -⟩ := S'.property.exists_isStronglyInitial_of_invertible hx₀
    (Prestack.Spec.proj_identityPoint _) I.inv ⟨Edge.InvStruct.invStructInv I⟩
  refine ⟨F, φ, S', σ, _, e.ofEq rfl hσ.symm, CommAlgCat.of k L, z,
    isFieldAlgebra_resolvedAlgebra L, fun a => ?_, rfl,
    AnimatedEquivalence.isStronglyInitial_dgIdentityPoint B, he, Field.toIsField L, hz, hzL⟩
  rw [← map_eq_zero_iff _ (bijective_zeroHomologyProj (k := k) L).1]
  exact (Iff.of_eq (congrArg (· = 0) (AlgHom.congr_fun hφ a))).trans
    Ideal.algebraMap_residueField_eq_zero

variable (hy : (dgPoints.algebra S).app _ y = algebraVertex R) (hyi : IsStronglyInitial y)

include hy hyi

/-- Some direct image from a point over a field has as value a module over the prime ideal. -/
theorem exists_isFieldImage_isResidueObject
    [HasShift (hoFunctor.obj (moduleCategory R)) ℤ]
    [Preadditive (hoFunctor.obj (moduleCategory R))]
    [HasZeroObject (hoFunctor.obj (moduleCategory R))]
    [∀ n : ℤ, (shiftFunctor (hoFunctor.obj (moduleCategory R)) n).Additive]
    [Pretriangulated (hoFunctor.obj (moduleCategory R))]
    (ψ : SuspensionIso (moduleCategory R)
      (shiftFunctor (hoFunctor.obj (moduleCategory R)) (1 : ℤ)))
    (p : Ideal (zeroHomology R.1)) [p.IsPrime] :
    ∃ N : StableHomotopy (isStableCategory_qcoh S), IsFieldImage S N ∧
      CategoryTheory.Triangulated.IsResidueObject (fun a => scalarEnd a (hoUnitModule R)) p
        ((valueFunctor hy).obj N) := by
  obtain ⟨F, φ, S', σ, x, e, K, z, hF, hp, hx, hxi, he, hK, hz, hzK⟩ := exists_residuePoint hy p
  have hS := isStableCategory_qcoh S
  have hS' := isStableCategory_qcoh S'
  have := quasicategory_dgAlgebra k
  obtain ⟨G, ⟨adj⟩⟩ := InfinityCat.IsCompactlyGenerated.exists_adjunction
    (K := ⟨(QCoh S : SSet.{u + 1}), hS.quasicategory⟩)
    (L := ⟨(QCoh S' : SSet.{u + 1}), hS'.quasicategory⟩)
    (RankOne.DerivedGeometry.Prestack.isCompactlyGenerated_of_isStronglyInitial hyi)
    (RankOne.DerivedGeometry.Prestack.isCompactlyGenerated_of_isStronglyInitial hxi)
    (ObjectProperty.homMk (underlyingPullback σ))
    (preservesSmallColimits_underlyingPullback_field σ)
  have := isEquivalence_valueFunctor hy hyi
  have := isEquivalence_valueFunctor hx hxi
  obtain ⟨i⟩ := nonempty_valueFunctor_square σ hy hx e he
  let E := (valueFunctor hy).asEquivalence
  let E' := (valueFunctor hx).asEquivalence
  let B := (hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor
  let T : qcohHo.obj (op S') ⥤ qcohHo.obj (op S) := StableHomotopy.map hS' hS G.hom
  have a : sheafPullback σ ⊣ T := adj.homotopyCategoryAdjunction
  let j : (E.inverse ⋙ sheafPullback σ) ⋙ E'.functor ≅ B :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft E.inverse i ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight E.counitIso B ≪≫
        Functor.leftUnitor B
  exact ⟨T.obj (E'.inverse.obj (hoUnitModule F)), ⟨K, S', z, σ, T, a, _, hK, hz, hzK, ⟨Iso.refl _⟩⟩,
    isResidueObject_of_adjunction ψ hF
      (((E.symm.toAdjunction.comp a).comp E'.toAdjunction).ofNatIsoLeft j) hp⟩

/-- **Points over fields generate** the sheaves over a bounded algebra with noetherian homology. -/
theorem localizingClosure_isFieldImage_of_forall [IsNoetherianRing (zeroHomology R.1)] (N : ℕ)
    (hN : ∀ n : ℤ, N ≤ n → (SemifreeModule.unit R.1.obj).toDGModule.HomologyVanishes n)
    (Z : StableHomotopy (isStableCategory_qcoh S)) :
    ObjectProperty.localizingClosure.{u} (IsFieldImage S) Z := by
  intro Q _ hQ
  have hS := isStableCategory_qcoh S
  have hM := isStableCategory_moduleCategory R
  have := hM.quasicategory
  have := hS.quasicategory
  obtain ⟨_, _, G, hG₁, hG₂⟩ :=
    isEquivalence_pointValue (isCoCartesianFibration_moduleFamilyProj k) hy hyi
  have hG := IsEquivalence.preservesSmallColimits.{u} (F := G)
    ⟨‹_›, ‹_›, _, hG₂.symm, hG₁.symm⟩
  let i₁ : HasShift (hoFunctor.obj (moduleCategory R)) ℤ := suspensionHasShift hM
  let i₂ : Preadditive (hoFunctor.obj (moduleCategory R)) := hoPreadditive hM
  have i₃ : HasZeroObject (hoFunctor.obj (moduleCategory R)) :=
    hasZeroObject_hoFunctor hM.exists_zero
  have i₄ := additive_shiftFunctor_hoFunctor hM
  let i₅ := cofiberPretriangulated hM (suspensionShiftIso hM)
  have i₆ : CategoryTheory.IsTriangulated (hoFunctor.obj (moduleCategory R)) :=
    isTriangulated_of_isCofiberTriangle (suspensionShiftIso hM) hM fun _ => Iff.rfl
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hM) (hD := hS) hG
  have := FurtherTheory.StableHomotopy.preservesCoproducts (hC := hM) (hD := hS)
    (fun K hK p => moduleCategory_exists_isColimitCocone R K hK p) hG
  -- a sheaf is the one of its value
  obtain ⟨η⟩ : Nonempty (StableHomotopy.map hS hM (pointValue hy) ⋙ StableHomotopy.map hM hS G ≅
      𝟭 _) := by
    obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := hS) (hD := hS) hG₁
    exact ⟨(eqToIso (StableHomotopy.map_comp (pointValue hy) G)).symm ≪≫ i.symm ≪≫
      eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))⟩
  let Q' : ObjectProperty (StableHomotopy hM) := Q.inverseImage (StableHomotopy.map hM hS G)
  have h₁ : Q'.IsTriangulated := inferInstance
  have h₂ : Q'.IsClosedUnderIsomorphisms := inferInstance
  have h₃ (J : Type u) : Q'.IsClosedUnderColimitsOfShape (Discrete J) :=
    ⟨fun _ ⟨p⟩ => Q.prop_of_isColimit
      (isColimitOfPreserves (StableHomotopy.map hM hS G) p.isColimit) fun j => p.prop_diag_obj j⟩
  refine Q.prop_of_iso (η.app Z) (@forall_of_isResidueObject k _ _ R i₁ i₂ (suspensionShiftIso hM)
    i₃ i₄ i₅ (fun _ => Iff.rfl) i₆ _ Q' h₁ h₂ h₃ N hN (fun p _ => ?_)
      ((StableHomotopy.map hS hM (pointValue hy)).obj Z))
  obtain ⟨X, hX, hXp⟩ := exists_isFieldImage_isResidueObject hy hyi (suspensionShiftIso hM) p
  exact ⟨_, Q.prop_of_iso (η.app X).symm (hQ X hX), hXp⟩

omit hy in
/-- **Points over fields generate** the sheaves on an affine prestack with coherent functions. -/
theorem localizingClosure_isFieldImage
    [IsNoetherianRing (algebraOf ((dgPoints.algebra S).app _ y)).1.zeroHomology]
    (h : (DGModule.self (algebraOf ((dgPoints.algebra S).app _ y)).1.obj).IsCoherent)
    (Z : StableHomotopy (isStableCategory_qcoh S)) :
    ObjectProperty.localizingClosure.{u} (IsFieldImage S) Z := by
  obtain ⟨⟨a, b, hab⟩, -⟩ := h
  refine localizingClosure_isFieldImage_of_forall (algebraVertex_algebraOf _).symm hyi
    (b + 1).toNat (fun n hn => ?_) Z
  refine (SemifreeModule.homologyVanishes_unit_iff n).2 fun c hc hdc => ?_
  exact (hab n (Or.inr (by omega)) ⟨hc, hdc⟩).imp fun _ h => h

end SatakeTheory

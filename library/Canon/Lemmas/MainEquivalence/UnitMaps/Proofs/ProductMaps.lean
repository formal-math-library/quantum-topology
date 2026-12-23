import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ProductOperators
import Canon.Lemmas.MainEquivalence.UnitMaps.KilledMaps
import Canon.Lemmas.MainEquivalence.UnitMaps.Proofs.LabelledAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualisableDetection
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterActions

/-!
# Maps from products to a sheaf with a multiplication

The left adjoint `e` of a Langlands functor is compatible with the values of representations.  So a
sheaf `W` on local systems with a multiplication and a left unit has this property: if `e` kills the
maps from the structure sheaf to `W`, it kills the maps from products to `W`.

## Main results

* `SatakeTheory.MainEquivalence.map_tensorClass_colour_eq_zero`: products with a map that is killed.
* `SatakeTheory.MainEquivalence.map_eq_zero_of_isProductColour`: this property.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory ClassicalLanglands DerivedGeometry
  DerivedGeometry.Prestack LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor
  SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Products

variable {k : Type u} [Field k] [CharZero k] {A : Type*} [Category* A]
  {X : Over (Spec (CommRingCat.of k))} {W : Prestack k} {ι : Type u} {V : A ⥤ sheafColours W}
  {D : Type*} [Category* D] [HasZeroMorphisms D]
  {e₁ : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X W ι)) ⥤ D}
  [e₁.PreservesZeroMorphisms]

/-- If a functor kills the products of a map with all crystals, and is compatible with the values of
representations, it kills the products with all products. -/
theorem map_tensorClass_colour_eq_zero
    (hv : ∀ i U, ∃ F : D ⥤ D, Nonempty (hoTensor (pullbackClass (valueAtPoint X W i)
      (toSkeleton (V.obj U))) ⋙ e₁ ≅ e₁ ⋙ F)) (M : ColourProduct A X ι)
    {Z Z' : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X W ι))} {a : Z ⟶ Z'}
    (h : ∀ n, e₁.map ((hoTensor (pullbackClass (withTuplesTuple X W ι) n)).map a) = 0) (n) :
    e₁.map ((hoTensor (pullbackClass (withTuplesTuple X W ι) n)).map
      ((hoTensor (toSkeleton (M.colour V))).map a)) = 0 := by
  have hmul (c d : SheafClasses (localSystemsWithTuples X W ι))
      {Z Z' : StableHomotopy (isStableCategory_qcoh (localSystemsWithTuples X W ι))} {a : Z ⟶ Z'} :
      e₁.map ((hoTensor (c * d)).map a) = 0 ↔
        e₁.map ((hoTensor d).map ((hoTensor c).map a)) = 0 := by
    let i : hoTensor c ⋙ hoTensor d ≅ hoTensor (c * d) := (nonempty_tensorClass_mul_iso c d).some
    exact ⟨map_eq_zero_of_natIso (Functor.isoWhiskerRight i.symm e₁),
      map_eq_zero_of_natIso (Functor.isoWhiskerRight i e₁)⟩
  induction M generalizing Z Z' n with
  | crystal P =>
    rw [← hmul, ColourProduct.colour, Tori.toSkeleton_colourPullback, ← map_mul]
    exact h _
  | value i U =>
    rw [← hmul, mul_comm, hmul, ColourProduct.colour, Tori.toSkeleton_colourPullback]
    obtain ⟨F, ⟨j⟩⟩ := hv i U
    have hc : pullbackClass (tupleChange X W fun _ => i)
        (toSkeleton ((ColourProduct.pointValues X V).obj U)) =
          pullbackClass (valueAtPoint X W i) (toSkeleton (V.obj U)) := by
      rw [Functor.comp_obj, Tori.toSkeleton_colourPullback, pullbackClass_pullbackClass]
      exact congrArg (pullbackClass · _) (tupleChange_valueAtPoint X W _ PUnit.unit)
    rw [hc]
    exact map_eq_zero_of_iso j (h n)
  | tensor M N hM hN =>
    rw [← hmul, ColourProduct.colour, Skeleton.toSkeleton_tensorObj, mul_assoc, hmul, hmul]
    exact hN (hM h) n

end Products

attribute [local instance] additiveColours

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
  {A : Type*} [Category* A] {V : A ⥤ sheafColours BG}
  (hV : ∀ U, ∃ V', Nonempty (ExactPairing (V.obj U) V'))
  {N W : StableHomotopy (isStableCategory_qcoh (localSystems X BG))} (hN : IsProductColour V N)
  {u : 𝟙_ (sheafColours (localSystems X BG)) ⟶ (toColours _).obj W}
  {m : (toColours _).obj W ⊗ (toColours _).obj W ⟶ (toColours _).obj W}
  (hm : u ▷ _ ≫ m = (λ_ _).hom) (hu : ∀ g : unitObject (localSystems X BG) ⟶ W, e.map g = 0)

include hG hS hL hη hLS hc hc' adj hV hN hm hu

/-- **Maps from products to a ring whose unit is killed.** -/
theorem map_eq_zero_of_isProductColour (h : N ⟶ W) : e.map h = 0 := by
  have hT (Y : Prestack k) : (toColours Y).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (LanglandsSpectral.sheafTensor Y)
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨n, M, θ, hθ⟩ := hN
  obtain ⟨c₁, e₁, adj₁, hp, hv, hx⟩ :=
    exists_labelledLeftAdjoint hG hS hL hη hLS hc hc' adj n
  have := adj₁.isLeftAdjoint
  have := adj.isLeftAdjoint
  let p := forgetTuple X BG (Labels.{u} n)
  have := additive_colourPullback p
  obtain ⟨j⟩ := nonempty_toColours_unitObject_iso hq (localSystems X BG)
  let u₀ : unitObject (localSystems X BG) ⟶ W := (toColours _).preimage (j.hom ≫ u)
  have h₁ : e₁.map ((hoTensor (toSkeleton (M.colour V))).map ((hoPull p).map u₀)) = 0 := by
    have hv' (i : Labels.{u} n) (U : A) : ∃ F, Nonempty (hoTensor (pullbackClass
        (valueAtPoint X BG i) (toSkeleton (V.obj U))) ⋙ e₁ ≅ e₁ ⋙ F) :=
      have ⟨V', ⟨_⟩⟩ := hV U
      hv i _ V' ‹_›
    have h₂ := map_tensorClass_colour_eq_zero hv' M (a := (hoPull p).map u₀) (fun n => by
      obtain ⟨F, ⟨i⟩⟩ := hx n
      exact map_eq_zero_of_iso (t := hoPull p ⋙ hoTensor _) i (hu u₀)) 1
    rw [map_one] at h₂
    let i : hoTensor (1 : SheafClasses (localSystemsWithTuples X BG (Labels.{u} n))) ≅ 𝟭 _ :=
      nonempty_tensorClass_one_iso.some
    exact map_eq_zero_of_natIso (Functor.isoWhiskerRight i e₁) h₂
  let F := colourPullback p
  let Ξ : toColours _ ⋙ F ⋙ tensorRight (M.colour V) ≅
      hoPull p ⋙ hoTensor (toSkeleton (M.colour V)) ⋙ toColours _ :=
    Functor.isoWhiskerRight (toColoursPull hq p).symm (tensorRight (M.colour V)) ≪≫
      Functor.isoWhiskerLeft (hoPull p)
        (nonempty_toSheafColours_comp_tensorRight_iso (M.colour V)).some
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted L)
    (hD := isStableCategory_qcoh _) hp
  let i' : hoHalfTwistedFst L (pointsStack X (Labels.{u} n)) ⋙ StableHomotopy.map _ _ c₁ ≅
      StableHomotopy.map _ _ c ⋙ hoPull p :=
    eqToIso (StableHomotopy.map_comp (hD := isStableCategory_halfTwistedProd L _) _ c₁).symm ≪≫ i ≪≫
      eqToIso (StableHomotopy.map_comp (hD := isStableCategory_qcoh _) c _)
  let φ : F.obj ((toColours _).obj ((StableHomotopy.map _ _ c).obj (e.obj W))) ≅
      (toColours _).obj ((StableHomotopy.map _ _ c₁).obj
        ((hoHalfTwistedFst L (pointsStack X (Labels.{u} n))).obj (e.obj W))) :=
    ((toColoursPull hq p).app _).symm ≪≫ (toColours _).mapIso (i'.app _).symm
  have key (z : F.obj ((toColours _).obj W) ⊗ M.colour V ⟶
      F.obj ((toColours _).obj ((StableHomotopy.map _ _ c).obj (e.obj W)))) :
      F.map ((toColours _).map u₀) ▷ M.colour V ≫ z = 0 := by
    have h₂ : F.map ((toColours _).map u₀) ▷ M.colour V = Ξ.hom.app _ ≫ (toColours _).map
        ((hoTensor (toSkeleton (M.colour V))).map ((hoPull p).map u₀)) ≫ Ξ.inv.app _ :=
      (NatIso.naturality_2 Ξ u₀).symm
    let z' := (toColours _).preimage (Ξ.inv.app W ≫ z ≫ φ.hom)
    have h₃ := comp_eq_zero_of_map_eq_zero adj₁ h₁ z'
    have h₄ := congrArg (toColours _).map h₃
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_zero] at h₄
    rw [← cancel_mono φ.hom, h₂, zero_comp, Category.assoc, Category.assoc, Category.assoc, h₄,
      comp_zero]
  refine map_eq_zero_of_comp_eq_zero adj ((toColours _).map_injective ((hθ _).1 ?_))
  dsimp only
  have h₅ := eq_leftUnitor_inv_comp (map_whiskerRight_comp hm F) (θ ≫ F.map ((toColours _).map h))
  have hu' : u = j.inv ≫ (toColours _).map u₀ := by
    rw [Functor.map_preimage, Iso.inv_hom_id_assoc]
  rw [Functor.map_comp, Functor.map_comp, Functor.map_zero, Functor.map_zero, comp_zero,
    ← Category.assoc, h₅, hu', Functor.map_comp, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [key, comp_zero, comp_zero, comp_zero]

end SatakeTheory.MainEquivalence

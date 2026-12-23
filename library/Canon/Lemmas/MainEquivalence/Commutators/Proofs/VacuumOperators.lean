import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledOperators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.MonoidalCommutators
import Canon.Lemmas.MainEquivalence.Deformations.GysinOperations
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.OneLabel

/-!
# Operators that kill the maps from the vacuum object

Let `κ` be a map of Hecke colours with one label that acts on the vacuum object as zero.  If its
commutators with the values of all representations `U` are the products of a Gysin map with natural
operators `U ⟶ U ⊗ Q` with coefficients, then the operators on products that belong to these natural
operators kill all maps from shifts of the vacuum object.

## Main results

* `SatakeTheory.MainEquivalence.exists_hoSatakeHom_eq`: maps of Hecke colours, followed by a map of
  sheaves.
* `SatakeTheory.MainEquivalence.comp_map_eq_zero_of_hoHeckeValue_eq_zero`: the theorem.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor LanglandsTheory
open ClassicalLanglands hiding schemePrestack
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.CrystalPoint (schemePrestack)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [SymmetricCategory C]

/-- A factor with a map from the unit, moved past another factor. -/
theorem comp_unit_whiskerRight {B M L P : C} (υ : 𝟙_ C ⟶ P) (j : B ⟶ M ⊗ L) :
    j ≫ ((ρ_ M).inv ≫ M ◁ υ) ▷ L =
      ((ρ_ B).inv ≫ B ◁ υ) ≫ j ▷ P ≫ (exchangeLast M L P).hom := by
  have h : L ◁ υ ≫ (β_ L P).hom = (ρ_ L).hom ≫ (λ_ L).inv ≫ υ ▷ L := by
    rw [BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right, Category.assoc]
  have h₁ : (ρ_ (M ⊗ L)).inv ≫ (M ⊗ L) ◁ υ ≫ (exchangeLast M L P).hom =
      ((ρ_ M).inv ≫ M ◁ υ) ▷ L := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]
    monoidal
  rw [Category.assoc, whisker_exchange_assoc, ← h₁, rightUnitor_inv_naturality_assoc]

end

section

variable {B C D : Type*} [Category* B] [Category* C] [Category* D] [MonoidalCategory B]
  [MonoidalCategory C] [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal] {G : B ⥤ C} [G.Monoidal]
  {K : B ⥤ D} [K.Monoidal]

/-- A map from the unit, in another monoidal category. -/
theorem map_unit_comp_app (v : G ⋙ F ≅ K) [NatTrans.IsMonoidal v.hom] {P : B} (u : 𝟙_ B ⟶ P) :
    ε F ≫ F.map (ε G ≫ G.map u) ≫ v.hom.app P = ε K ≫ K.map u := by
  have h₁ : ε (G ⋙ F) ≫ v.hom.app (𝟙_ B) = ε K := NatTrans.IsMonoidal.unit
  have h₂ := v.hom.naturality u
  rw [Functor.comp_map] at h₂
  rw [← h₁, F.map_comp, Category.assoc, Category.assoc, h₂, Functor.LaxMonoidal.comp_ε,
    Category.assoc]

omit [MonoidalCategory B] in
/-- Coefficients with a map from the unit, in another monoidal category. -/
theorem map_unit_whiskerLeft {M P : C} {M' P' : D} (m : F.obj M ≅ M') (p : F.obj P ⟶ P')
    (υ : 𝟙_ C ⟶ P) : F.map ((ρ_ M).inv ≫ M ◁ υ) ≫ δ F M P ≫ (m.hom ⊗ₘ p) =
      m.hom ≫ (ρ_ M').inv ≫ M' ◁ (ε F ≫ F.map υ ≫ p) := by
  rw [Functor.map_comp, Category.assoc, ← δ_natural_right_assoc,
    Functor.Monoidal.map_rightUnitor_inv, Category.assoc, Category.assoc,
    Functor.Monoidal.μ_δ_assoc, tensorHom_def', ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc,
    whisker_exchange, ← rightUnitor_inv_naturality_assoc]

end

/-- An isomorphism, moved to the other side of an equality of maps. -/
theorem inv_comp_eq_of_comp_eq {C : Type*} [Category* C] {A B D E : C} (m : A ≅ B) (t : D ⟶ E)
    {a b c : C} {f : A ⟶ a} {g : a ⟶ b} {q : b ⟶ D} {x : B ⟶ c} {y : c ⟶ D}
    (h : f ≫ g ≫ q = m.hom ≫ x ≫ y) : m.inv ≫ f ≫ g ≫ q ≫ t = x ≫ y ≫ t := by
  rw [Iso.inv_comp_eq]
  simpa only [Category.assoc] using congrArg (· ≫ t) h

/-- Maps to objects in the image of an equivalence. -/
theorem exists_map_comp_hom_eq {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    [L.IsEquivalence] {M : C} {B B' : D} (b : L.obj M ≅ B) (g : B ⟶ B') :
    ∃ (M' : C) (b' : L.obj M' ≅ B') (f : M ⟶ M'), L.map f ≫ b'.hom = b.hom ≫ g := by
  obtain ⟨f, hf⟩ := L.map_surjective (b.hom ≫ g ≫ (L.objObjPreimageIso B').inv)
  exact ⟨_, L.objObjPreimageIso B', f, by simp [hf]⟩

section Maps

attribute [local instance] additiveColours quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  {n : ℕ} {U C C' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} n)))}
  {A B B' : sheafColours (spreadPrestack X BG (Labels.{u} n))}
  (a : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj U ≅ A)
  (c : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj C ≅ B)
  (c' : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj C' ≅ B')

/-- Maps of Hecke colours, followed by a map of sheaves. -/
theorem hoSatakeHom_comp_map (κ : (hoSatake hG hS n).obj U ⟶ (hoSatake hG hS n).obj C)
    {f : C ⟶ C'} {g : B ⟶ B'} (h : (toSheafColours _).map f ≫ c'.hom = c.hom ≫ g) :
    hoSatakeHom hG hS hΦ a c' (κ ≫ (hoSatake hG hS n).map f) =
      hoSatakeHom hG hS hΦ a c κ ≫ (colourImage (spreadReading X BG) hΦ n).map g := by
  have h₁ := map_comp_mapIsoOfEq (toSheafColours_comp_colourImage hG n hS hΦ) h
  simp only [hoSatakeHom, Equiv.trans_apply, Functor.FullyFaithful.homEquiv_apply,
    Iso.homCongr_apply, Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) h₁)

/-- Maps of Hecke colours, followed by a map to another sheaf. -/
theorem exists_hoSatakeHom_eq (κ : (hoSatake hG hS n).obj U ⟶ (hoSatake hG hS n).obj C)
    (g : B ⟶ B') :
    ∃ (C' : _) (c' : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).obj C' ≅ B')
      (f : C ⟶ C'), hoSatakeHom hG hS hΦ a c' (κ ≫ (hoSatake hG hS n).map f) =
        hoSatakeHom hG hS hΦ a c κ ≫ (colourImage (spreadReading X BG) hΦ n).map g := by
  have : (toSheafColours (spreadPrestack X BG (Labels.{u} n))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  obtain ⟨C', c', f, h⟩ := exists_map_comp_hom_eq (toSheafColours (spreadPrestack X BG
    (Labels.{u} n))) c g
  exact ⟨C', c', f, hoSatakeHom_comp_map hG hS hΦ a c c' κ h⟩

end Maps

attribute [local instance] additiveColours quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) (hGd : HopfAlgebra.IsReductive k Hd)
  (hη : IsClassifyingStack k Hd η) (hS : IsSatakeMap P Pd η S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hcoeff : IsCompactlyCorepresented coeff)
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
  (hc : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
  [e.CommShift ℤ]
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
  (hy : Triangulated.CompactThick.factorsFiniteSums.{u} (HoHalfTwisted L)
    (e.obj (hoObj (structureSheaf (localSystems X BG)))))
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG} [V.Monoidal]
  {ℓ : sheafColours (point k)}
  (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((hoObj (structureSheaf (point k)) :
    StableHomotopy (isStableCategory_qcoh (point k)))⟦(2 : ℤ)⟧)))
  {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {M : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {ψ : T ⟶ (constantColour _).obj ℓ}
  {h₀ : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj M} {c₀ : ℓ ⟶ M}
  (hτ : IsDiagonalClass τ ψ h₀ c₀)
  {h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1}

variable (X BG) in
omit [IsAlgClosed k] [CharZero k] [IsSmoothProjectiveCurve X.hom] in
/-- The point of the curve, for one label. -/
theorem restrictToTuple_spreadProj_entryPoint : (restrictToTuple X BG PUnit ≫
    spreadDiagonal X BG fun _ => PUnit.unit) ≫ spreadProj X BG (Labels.{u} 0) ≫
      entryPoint X ⟨0⟩ = withTuplesTuple X BG PUnit ≫ entryPoint X PUnit.unit := by
  have h := congrArg (· ≫ entryPoint X (⟨0⟩ : Labels.{u} 0))
    (restrictToTuple_spreadDiagonal_spreadProj (X := X) (W := BG)
      fun _ : Labels.{u} 0 => PUnit.unit)
  simp only [Category.assoc, tuplesDiagonal_comp_entryPoint] at h ⊢
  exact h

variable (X BG) in
omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Sheaves on the curve, at one point: the two ways to see them agree. -/
theorem exists_atOnePoint_iso : ∃ v : (colourPullback (entryPoint X (⟨0⟩ : Labels.{u} 0)) ⋙
    colourPullback (spreadProj X BG _)) ⋙ atOnePoint X BG ≅
      colourPullback (withTuplesTuple X BG PUnit ≫ entryPoint X PUnit.unit),
        NatTrans.IsMonoidal v.hom := by
  obtain ⟨v₁, _, -⟩ := areIdentified_colourPullback (φ := spreadProj X BG (Labels.{u} 0))
    (ψ := entryPoint X ⟨0⟩) (χ := spreadProj X BG (Labels.{u} 0) ≫ entryPoint X ⟨0⟩) rfl
  obtain ⟨v₂, _, -⟩ := areIdentified_colourPullback (φ := restrictToTuple X BG PUnit ≫
    spreadDiagonal X BG fun _ => PUnit.unit)
      (ψ := spreadProj X BG (Labels.{u} 0) ≫ entryPoint X ⟨0⟩)
      (χ := withTuplesTuple X BG PUnit ≫ entryPoint X PUnit.unit)
        (restrictToTuple_spreadProj_entryPoint X BG)
  exact ⟨Functor.isoWhiskerRight v₁ _ ≪≫ v₂,
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerRight v₁.hom _ ≫ v₂.hom))⟩

include hGd hη hcoeff hc adj ha₀ hy hℓ hτ

/-- **Operators on products that kill the maps from the vacuum object.** -/
theorem comp_map_eq_zero_of_hoHeckeValue_eq_zero {Q : FDComod.{u, u} k Hd}
    {w : ∀ U : FDComod.{u, u} k Hd, U ⟶ U ⊗ Q}
    {F : sheafColours (spreadPrestack X BG (Labels.{u} 0))} {υ : 𝟙_ _ ⟶ F}
    {C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
    {a : (toSheafColours _).obj (hoObj (structureSheaf (spreadPrestack X BG (Labels.{u} 0)))) ≅
      𝟙_ _}
    {b : (toSheafColours _).obj C ≅ ((labelValues X V).obj Q ⊗ F) ⊗ (constantColour _).obj ℓ}
    {κ : (hoSatake hG hS.1 0).obj (hoObj (structureSheaf _)) ⟶ (hoSatake hG hS.1 0).obj C}
    (hκ : ((hoHeckeValue hG a₀).map κ).app
      (e.obj (hoObj (structureSheaf (localSystems X BG)))) = 0)
    {d : ∀ U, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
      (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
        (atLabel (⟨0⟩ : Labels.{u} 1)).obj
          (((labelValues X V).obj Q ⊗ F) ⊗ (constantColour _).obj ℓ)}
    (hd : ∀ U, IsGysinOperator τ ψ
      (withCoefficients (labelValues X V) (w U) ((ρ_ _).inv ≫ _ ◁ υ)) (d U))
    (hd' : ∀ U, IsCommutator hΦ ((labelValues X V).obj U) h (hoSatakeHom hG hS.1 hΦ a b κ)
      (atUnit (fun _ => 0) (d U)))
    {F' : sheafColours (localSystemsWithTuples X BG PUnit.{u + 1})}
    (p : (atOnePoint X BG).obj F ⟶ F') {T' : sheafColours (localSystems X BG)}
    (t : (ColourProduct.pointValues X V).obj Q ⊗ F' ⟶
      (colourPullback (forgetTuple X BG PUnit)).obj T')
    {N N' : StableHomotopy (isStableCategory_qcoh (localSystems X BG))} {g : N ⟶ N'}
    (hg : IsProductOperator (fun U => withCoefficients (ColourProduct.pointValues X V) (w U)
      ((ρ_ _).inv ≫ _ ◁ (ε (atOnePoint X BG) ≫ (atOnePoint X BG).map υ ≫ p) ≫ t)) g) {i : ℤ}
    (f : (e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶ e.obj N) :
    f ≫ e.map g = 0 := by
  refine comp_map_eq_zero_of_isProductOperator (δ (atOnePoint X BG) _ _ ≫
    (eqToHom (atOnePoint_labelValues Q) ⊗ₘ p) ≫ t) hτ hℓ hd
    (fun M' I adjI B B' f b b' hf i a => (ColourProduct.isProductDifference
      (isCommutator_zero_of_monoidal hd') hd' M' b b' hf).comp_map_eq_zero hG hGd hη hS hcoeff hc
        adj ha₀ hκ hy adjI a) (g := g) ?_ f
  have h₃ := map_unit_whiskerLeft (F := atOnePoint X BG)
    (eqToIso (atOnePoint_labelValues (X := X) (V := V) Q)) p υ
  have h₁ (U) : pointOperator (withCoefficients (labelValues X V) (w U) ((ρ_ _).inv ≫ _ ◁ υ))
      (δ (atOnePoint X BG) _ _ ≫ (eqToHom (atOnePoint_labelValues Q) ⊗ₘ p) ≫ t) =
        withCoefficients (ColourProduct.pointValues X V) (w U)
          ((ρ_ _).inv ≫ _ ◁ (ε (atOnePoint X BG) ≫ (atOnePoint X BG).map υ ≫ p) ≫ t) := by
    rw [pointOperator_withCoefficients]
    exact congrArg (withCoefficients _ (w U)) (inv_comp_eq_of_comp_eq
      (eqToIso (atOnePoint_labelValues (X := X) (V := V) Q)) t h₃)
  exact (funext h₁).symm ▸ hg

end SatakeTheory.MainEquivalence

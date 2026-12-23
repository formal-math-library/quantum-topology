import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeSums
import Canon.Lemmas.MainEquivalence.Nilpotency.Proofs.FirstLeibniz
import Canon.Lemmas.MainEquivalence.SlotReadings.Proofs.TurnReadings

/-!
# Maps of Hecke colours act on readings of values

Hecke colours act on a module without labels, and the values are read as sheaves on local systems
with points.  A map `κ` of the Hecke colours of two sheaves for one label then gives an operator
over one point of the curve.  Where `κ` acts after another colour, the map of the values is given by
this operator and by the commutator of `κ` with the other colour, with the Leibniz rule.

## Main results

* `SatakeTheory.MainEquivalence.exists_leibniz_hoHeckeValue`
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Simplicial SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral LanglandsTheory
  FactorisationOperad SatakeTheory.CoarseFunctor SatakeTheory.Tori ClassicalLanglands
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra additiveColours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
  {U C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {C' : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
  (i : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj U ≅ 𝟙_ _)
  (j : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ C')
  (κ : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj C)
  {𝒴 𝒵 𝒵₁ : Type*} [Category* 𝒴] [Category* 𝒵] [Category* 𝒵₁] {P : 𝒴 ⥤ HeckeActionOperad.{u + 1}}
  {c c₀} {ℰ : ℕ → Type*} [∀ n, Category* (ℰ n)] {Z : ∀ n, ℰ n ⥤ FinPtd.{u + 1}}
  {T : SystemReading (spreadReading X BG) P c Z} {P₀ : 𝒵 ⥤ PlainOperator.{u + 1}} {E : 𝒵 ⥤ 𝒴}
  (hE : ColouredFunctor (indexFunctor (representationFamily.proj X BG)) P₀ c₀ P c E)
  {P₁ : 𝒵₁ ⥤ PlainOperator.{u + 1}} {c₁} {N : 𝒵 ⥤ 𝒵₁}
  (hN : KeepsActions (indexFunctor (representationFamily.proj X BG)) P₀ c₀
    (indexFunctor (automorphicFamily.proj k H X)) P₁ c₁ (mapHo S) N)
  (hc₀ : IsColouring (indexFunctor (representationFamily.proj X BG)) P₀ c₀)
  (hc₁ : IsColouring (indexFunctor (automorphicFamily.proj k H X)) P₁ c₁)
  (hI : IdentifiesModules P₀ P₁ N) {F : 𝒵} {Y : sheafColours (localSystems X BG)}
  {e : E.obj F ≅ (T.module 0).obj
    ((colourPullback (forgetTuple X BG (ULift.{u} (Fin 0)))).obj Y)}
  (he : P.IsHomLift (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 0)) e.hom)
  {V₀ : ValueFunctor P₀ (indexFunctor (automorphicFamily.proj k H X)) P₁ c₁ N F (hoToFiber X hG 0)}
  (K₀ : ReadValues T E V₀)

include hE hN hc₀ hc₁ hI he K₀

/-- **Maps of Hecke colours act on values that are read as sheaves.** -/
theorem exists_leibniz_hoHeckeValue :
    ∃ β : (colourPullback (forgetTuple X BG PUnit)).obj Y ⟶
        (colourPullback (forgetTuple X BG PUnit)).obj Y ⊗ (atOnePoint X BG).obj C',
      ∀ {m : ℕ} {V : sheafColours (spreadPrestack X BG (Labels.{u} m))}
        {d : (afterLabel X BG m).obj V ⟶
          (afterLabel X BG m).obj V ⊗ (atLabel (⟨0⟩ : Labels.{u} (m + 1))).obj C'}
        (_ : IsCommutator hΦ V (areJointlySurjective_succ m) (hoSatakeHom hG hS hΦ i j κ)
          (atUnit (fun _ => 0) d))
        {V₁ : ValueFunctor P₀ (indexFunctor (automorphicFamily.proj k H X)) P₁ c₁ N F
          (hoToFiber X hG (m + 1))} {G} (K : ReadValues T E V₁) (_ : K.sheaf = G) (_ : G.Additive),
        ∃ (v : (heckeColours k H X m) _⦋0⦌) (D : heckeColours k H X 0 ⟶ heckeColours k H X (m + 1))
          (_ : IsColourProduct Fin.succ (fun _ => 0) (SSet.const v) (𝟙 _) D)
          (p : (colourPullback (restrictToTuple X BG (Labels.{u} (m + 1)))).obj
              ((afterLabel X BG m).obj V) ⊗ (colourPullback (forgetTuple X BG _)).obj Y ≅
            G.obj ((StableHomotopy.map _
              (isStableCategory_fibre_automorphicFamily hG _) D).obj _))
          (q : G.obj ((StableHomotopy.map _
            (isStableCategory_fibre_automorphicFamily hG _) D).obj _) ≅ _),
          leibniz (𝟙 _) ((colourPullback (restrictToTuple X BG (Labels.{u} (m + 1)))).map d ≫
            δ _ _ _) (𝟙 _) (firstOperator m β) = p.hom ≫ G.map ((StableHomotopy.map _
              (isStableCategory_fibre_automorphicFamily hG _) D).map κ) ≫ q.hom := by
  have := (isCoCartesianFibration_automorphicFamily X hG).1
  have hQ := hasTuples_automorphicFamily hG (isCoCartesianFibration_automorphicFamily X hG)
  have hO (n M) : (indexFunctor (representationFamily.proj X BG)).obj
      (((spreadReading X BG).colour n).obj M) = wholeObj.{u} n :=
    (((spreadReading X BG).point n).obj M).obj_total
  obtain ⟨E₁, h₁⟩ := V₀.exists_isValue (hH := hN) hc₀ hc₁ hI (hO 0 (𝟙_ _))
    (b := Functor.Fiber.fiberInclusion.mapIso (heckeImageIso hG hS hΦ i).symm)
    (heckeImageIso hG hS hΦ i).inv.2
  obtain ⟨E₁', h₁'⟩ := V₀.exists_isValue (hH := hN) hc₀ hc₁ hI (hO 0 C')
    (b := Functor.Fiber.fiberInclusion.mapIso (heckeImageIso hG hS hΦ j).symm)
    (heckeImageIso hG hS hΦ j).inv.2
  obtain ⟨β, hβ⟩ := exists_leibniz_firstOperator (C := C') (Y := Y)
    (colourPullback_obj_comp (tupleChange_forgetTuple X BG _) _)
    (K₀.iso hE he E₁) (K₀.iso hE he E₁') (K₀.sheaf.map κ)
  refine ⟨β, fun {m V d} hd {V₁ G} K hK _ => ?_⟩
  subst hK
  let L : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} (m + 1)))) ⥤
    sheafColours (spreadPrestack X BG (Labels.{u} (m + 1))) := toSheafColours _
  have : L.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  obtain ⟨v, D, hD, x, x', g, p, q, hx, hg⟩ := hd.exists_add
    (L.objObjPreimageIso _) (L.objObjPreimageIso _)
  obtain ⟨γ, γ', h, h'⟩ := exists_turnReadings hE K K₀ he hc₀ hc₁ hI
    (hasTuples_representationFamily X BG) hQ hΦ x x' h₁ h₁'
    (b := Functor.Fiber.fiberInclusion.mapIso (heckeImageIso hG hS hΦ (L.objObjPreimageIso _)).symm)
    (heckeImageIso hG hS hΦ _).inv.2
    (b' := Functor.Fiber.fiberInclusion.mapIso
      (heckeImageIso hG hS hΦ (L.objObjPreimageIso _)).symm)
    (heckeImageIso hG hS hΦ _).inv.2 (κ := κ) (g := g) rfl rfl hx
  obtain ⟨p₁, q₁, e₁⟩ := hβ _ _ _ γ γ' h (h' _ _ (congrArg Subtype.val
    ((hoSatakeHom hG hS hΦ (L.objObjPreimageIso _) (L.objObjPreimageIso _)).apply_symm_apply
      ((colourImage (spreadReading X BG) hΦ (m + 1)).map (atUnit (fun _ => 0) d)))))
  refine ⟨v, D, hD, p₁ ≪≫ K.sheaf.mapIso p, K.sheaf.mapIso q ≪≫ q₁, e₁.trans ?_⟩
  rw [← K.sheaf.map_add, hg]
  simp

end SatakeTheory.MainEquivalence

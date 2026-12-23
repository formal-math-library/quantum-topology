import Canon.Lemmas.MainEquivalence.Commutators.Proofs.CoevaluationDerivations
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.KilledVacuumMaps
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SeenValues

/-!
# A map of Hecke colours that kills the vacuum object

The class of the relative determinants at the adjoint representation, joined after its dual, gives a
map of Hecke colours.  Over an open part of the curve it acts as zero on the vacuum object, the
object that corepresents the sections of the values of the Langlands functor.  Its commutators with
the values of representations come from a natural derivation that reaches the commutators of the Lie
algebra.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main result

* `SatakeTheory.MainEquivalence.exists_killedOperator`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat MonoidalCategory LanglandsSpectral SatakeTheory.Tori
  SatakeTheory.CoarseFunctor Simplicial LanglandsTheory HopfAlgebra ClassicalLanglands Opposite
  CartesianMonoidalCategory SatakeTheory.ModuleFibre
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

attribute [local instance] additiveColours quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {θ : X.left.Modules} (hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
  (hθω : Nonempty (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle X.hom))
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.Pinning k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ Λ)}
  (hdual : P.IsDual Pd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
  (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S)
  {coeff : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (hcoeff : CoarseFunctor.IsVacuumCoefficient P θ coeff)
  {c : (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤ HoHalfTwisted L}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {V : FDComod.{u, u} k Hd ⥤ sheafColours BG}
  (hV : ∀ U, IsRepresentationClass η (SatakeTheory.degreeZero U) (toSkeleton (V.obj U)))
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))

variable [V.Braided] [V.Additive]
  {a₀ : heckeColours k H X 0 ⊗ (LanglandsStatement.halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
  [∀ n, Preadditive ((indexFunctor (automorphicFamily.proj k H X)).Fiber (wholeObj.{u} n))]
  {ℓ : sheafColours (point k)}

include hθ hθω hGd hdual hη hL hcoeff hc hc' adj hV ha₀ in
/-- **The class of the relative determinants acts on the vacuum object as zero** over an affine open
part of the curve, at each representation. -/
theorem exists_affine_actsAsZero_vacuum [InnerFibration (automorphicFamily.proj k H X)]
    (hR : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    (hP : HasTuples (indexFunctor (representationFamily.proj X BG)))
    (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X)))
    {h' : AreJointlySurjective (id : Fin 1 → Fin 1) id}
    {ρ : colourImage (spreadReading X BG) hΦ 0 ⟶
      tensorRight ((constantColour _).obj ℓ) ⋙ colourImage _ hΦ 0}
    (hρ : ∀ A, IsStepClassMap hR hG hΦ (ρ.app A)) (M : FDComod.{u, u} k Hd)
    {D : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
    [ExactPairing D ((labelValues X V).obj M)] :
    ∃ W : X.left.Opens, Nonempty W ∧ ∀ {P₀ : sheafColours (tuplesDeRham X (Labels.{u} 0))}
      {v : 𝟙_ _ ⟶ P₀}, IsSeenOver W ⟨0⟩ v → ActsAsZero hG hS.1 hΦ a₀
        (e.obj (hoObj (structureSheaf (localSystems X BG))))
          (((colourImage _ hΦ 0).map (η_ D ((labelValues X V).obj M)) ≫
            (joinAction hΦ h' hP hQ).act D (ρ.app ((labelValues X V).obj M))) ≫
              (colourImage _ hΦ 0).map ((ρ_ _).inv ≫ _ ◁
                (ε _ ≫ (colourPullback (spreadProj X BG _)).map v))) := by
  have hL' := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ hC hL' hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ hC hL' hA)
  have : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  obtain ⟨W, -, ⟨x, hx⟩, h⟩ := exists_affine_actsAsZero hG hGd hS.1 hΦ (ℓ := ℓ) ha₀ hP hQ
    (h' := h') (V := V) (y := e.obj (hoObj (structureSheaf (localSystems X BG)))) (ρ := ρ)
    (ι := Σ P₀ : sheafColours (tuplesDeRham X (Labels.{u} 0)), (𝟙_ _ ⟶ P₀))
    (υ := fun i => ε (colourPullback (spreadProj X BG _)) ≫
      (colourPullback (spreadProj X BG _)).map i.2) (Q := fun W i => IsSeenOver W ⟨0⟩ i.2)
    (fun N _ D' _ => by
      obtain ⟨R, z, hz, _, h⟩ := exists_comp_action_eq_zero hθ hθω hG hGd hdual hη hL hS hcoeff hc
        hc' adj hV hC hΦ hR N
      refine ⟨z.left.opensRange, ?_, fun {W} _ _ hW i hi => ?_⟩
      · have : Nonempty ((algSpec (.of k)).obj (op R)).left :=
          inferInstanceAs (Nonempty (PrimeSpectrum R))
        exact Set.range_nonempty z.left
      · let a := (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).objObjPreimageIso
          ((labelValues X V).obj N)
        let b := (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).objObjPreimageIso
          ((labelValues X V).obj N ⊗ (constantColour _).obj ℓ)
        obtain ⟨r, hr⟩ := (hoSatakeHom hG hS.1 hΦ a b).surjective (ρ.app ((labelValues X V).obj N))
        intro _ _ _ _ hκ
        rw [← hr] at hκ
        exact actsAsZero_of_isSeenOver hG hΦ ha₀ z hS.1 hU hP hQ
          (h (a := a) (b := b) (hr ▸ hρ _)) hS.2.1 (hi.mono hW) hκ) M (D := D)
  exact ⟨W, ⟨x, hx⟩, fun {P₀ v} hv => h ⟨P₀, v⟩ hv⟩

variable [V.Full] {T : sheafColours (tuplesDeRham X (Labels.{u} 1))} {H' : sheafColours (point k)}
  {τ : 𝟙_ _ ⟶ T} {σ : T ⟶ (constantColour _).obj ℓ}
  {h₀ : 𝟙_ _ ⟶ (constantColour (tuplesDeRham X (Labels.{u} 0))).obj H'} {s : ℓ ⟶ H'}
  (hτ : IsDiagonalClass τ σ h₀ s)
  (hℓ : Nonempty (ℓ ≅ (toColours _).obj ((unitObject (point k))⟦(2 : ℤ)⟧)))
  (h : AreJointlySurjective (fun _ : Fin 1 => (0 : Fin 2)) fun _ : Fin 1 => 1)

include hθ hθω hG hGd hdual hη hL hS hcoeff hc hc' adj hV ha₀ hτ hℓ in
/-- **A map of Hecke colours that acts on the vacuum object as zero.**  Its commutators with
representations come from a natural derivation that reaches the commutators of the Lie algebra.  The
coefficients are those of any map `v` that is seen over an open part of the curve. -/
theorem exists_killedOperator
    (i : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj (hoObj (structureSheaf _)) ≅
      𝟙_ _) :
    ∃ (W : X.left.Opens) (Q : FDComod.{u, u} k Hd)
      (w : NaturalDerivation (𝟭 (FDComod.{u, u} k Hd)) Q), Nonempty W ∧
      (∀ ξ ξ' : HopfAlgebra.PointDerivation k Hd, w.Reaches ⁅ξ, ξ'⁆) ∧
      ∀ {P₀ : sheafColours (tuplesDeRham X (Labels.{u} 0))} {v : 𝟙_ _ ⟶ P₀}, IsSeenOver W ⟨0⟩ v →
        ∃ (C : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0))))
          (j : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅
            ((labelValues X V).obj Q ⊗ (colourPullback (spreadProj X BG _)).obj P₀) ⊗
              (constantColour _).obj ℓ)
          (κ : (hoSatake hG hS.1 0).obj (hoObj (structureSheaf _)) ⟶ (hoSatake hG hS.1 0).obj C)
          (d : ∀ U, (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⟶
            (atLabel (⟨1⟩ : Labels.{u} 1)).obj ((labelValues X V).obj U) ⊗
              (atLabel (⟨0⟩ : Labels.{u} 1)).obj (((labelValues X V).obj Q ⊗
                (colourPullback (spreadProj X BG _)).obj P₀) ⊗ (constantColour _).obj ℓ)),
          (∀ U, IsGysinOperator τ σ (withCoefficients (labelValues X V) (w.app U) ((ρ_ _).inv ≫
            _ ◁ (ε (colourPullback (spreadProj X BG _)) ≫
              (colourPullback (spreadProj X BG _)).map v))) (d U)) ∧
          (∀ U, IsCommutator hΦ ((labelValues X V).obj U) h (hoSatakeHom hG hS.1 hΦ i j κ)
            (atUnit (fun _ => 0) (d U))) ∧
          ((hoHeckeValue hG a₀).map κ).app
            (e.obj (hoObj (structureSheaf (localSystems X BG)))) = 0 := by
  have hA := isCoCartesianFibration_automorphicFamily X hG
  have := hA.1
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  have hP := hasTuples_representationFamily X BG
  have hQ := hasTuples_automorphicFamily hG hA
  have hR := (leftFibrations_chains (X := X) hG).1
  have h' : AreJointlySurjective (id : Fin 1 → Fin 1) id := fun j => .inl ⟨j, rfl⟩
  obtain ⟨Q, M, w, D, _, ρ, j, d, hw, hρ, hd, hd'⟩ := exists_derivation_of_coevaluation hG hGd hdual
    hη hS hV hΦ hτ hℓ h hR hP hQ (h' := h')
  obtain ⟨W, hW, hκ⟩ := exists_affine_actsAsZero_vacuum hθ hθω hG hGd hdual hη hL hS hcoeff hc hc'
    adj hV hΦ ha₀ hR hP hQ (h' := h') hρ M (D := D)
  refine ⟨W, Q, w, hW, hw, fun {P₀ v} hv => ?_⟩
  let M₁ := (labelValues X V).obj Q
  let ℓ₁ := (constantColour (spreadPrestack X BG (Labels.{u} 0))).obj ℓ
  let F := (colourPullback (spreadProj X BG (Labels.{u} 0))).obj P₀
  let υ : 𝟙_ _ ⟶ F := ε _ ≫ (colourPullback (spreadProj X BG (Labels.{u} 0))).map v
  let n : M₁ ⟶ M₁ ⊗ F := (ρ_ _).inv ≫ M₁ ◁ υ
  have : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours _
  let b := (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).objObjPreimageIso
    ((D ⊗ (labelValues X V).obj M ⊗ ℓ₁) ⊗ F)
  let κ₀ := (colourImage (spreadReading X BG) hΦ 0).map (η_ D ((labelValues X V).obj M)) ≫
    (joinAction hΦ h' hP hQ).act D (ρ.app _)
  obtain ⟨κ₁, h₁⟩ := (hoSatakeHom hG hS.1 hΦ i b).surjective
    (κ₀ ≫ (colourImage (spreadReading X BG) hΦ 0).map ((ρ_ _).inv ≫ _ ◁ υ))
  have h₂ := hκ hv h₁
  obtain ⟨C', b', f₀, h₃⟩ := exists_hoSatakeHom_eq hG hS.1 hΦ i b κ₁
    (j ▷ F ≫ (exchangeLast M₁ ℓ₁ F).hom)
  replace h₃ : hoSatakeHom hG hS.1 hΦ i b' (κ₁ ≫ (hoSatake hG hS.1 0).map f₀) =
      (κ₀ ≫ (colourImage _ hΦ 0).map j) ≫ (colourImage _ hΦ 0).map (n ▷ ℓ₁) := by
    refine h₃.trans ((congrArg (· ≫ _) h₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (κ₀ ≫ ·) ((Functor.map_comp _ _ _).symm.trans
        ((congrArg _ ?_).trans (Functor.map_comp _ _ _)))).trans (Category.assoc _ _ _).symm)))
    exact (comp_unit_whiskerRight υ j).symm
  refine ⟨C', b', κ₁ ≫ (hoSatake hG hS.1 0).map f₀,
    fun U => d U ≫ _ ◁ (atLabel (⟨0⟩ : Labels.{u} 1)).map (n ▷ ℓ₁), fun U => ?_, fun U => ?_, ?_⟩
  · have h₄ := IsGysinMap.comp_whiskerLeft (hd U) ((atLabel (⟨0⟩ : Labels.{u} 1)).map (n ▷ ℓ₁)) n
      (l₁ := eqToHom (atDiagonal_atLabel _ _)) (by
        obtain ⟨v, -, hv⟩ := exists_colourPullback_id
          (spreadDiagonal_diagonal (X := X) (W := BG) (⟨0⟩ : Labels.{u} 1))
        rw [← hv, ← hv]
        exact v.hom.naturality (n ▷ ℓ₁))
    simp only [withCoefficients, Category.assoc] at h₄ ⊢
    exact h₄
  · have h₄ := (hd' U).comp_map hP (n ▷ ℓ₁)
    rw [h₃]
    simp only [κ₀, atUnit, Category.assoc] at h₄ ⊢
    exact h₄
  · exact (NatTrans.congr_app ((hoHeckeValue hG a₀).map_comp κ₁ _) _).trans
      ((congrArg (· ≫ _) h₂).trans Limits.zero_comp)

end SatakeTheory.MainEquivalence

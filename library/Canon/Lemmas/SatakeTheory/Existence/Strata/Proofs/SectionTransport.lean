import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.NaturalOver
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.Existence.SectionAdjoint
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.MemberCrystals
import Canon.Lemmas.SatakeTheory.Existence.UnitTensor

/-!
# Transport of sheaves seen on a section

Transport of a pair of crystals along an operator to one colour is a left adjoint of pullback after
a tensor product.  Let one of the two crystals be the unit on a section over the points of another
operator that forgets it.  Where maps from the tensor product are seen on the section, transport of
the pair is transport of the other crystal.

## Main results

* `SatakeTheory.OperationFibre.areNaturallyEquivalent_of_natOver`: pullbacks along related maps.
* `SatakeTheory.OperationFibre.nonempty_sheafTransport_iso_of_section`: transport of a pair.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands Limits
  MonoidalCategory CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral LanglandsTheory
  LanglandsTheory.Hecke Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open SatakeTheory.LocalHecke (toInputIdentity toOutputIdentity colourIdentity)

namespace SatakeTheory.OperationFibre

variable {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ FactorisationOperation.{u + 1} × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : FactorisationOperation.{u + 1} × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}

/-- Maps related over a map of operations pull crystals back equally. -/
theorem areNaturallyEquivalent_of_natOver {ρ σ : FactorisationOperation.{u + 1}} {f : ρ ⟶ σ}
    {Z : ClassicalPrestack k}
    {Ψ : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
    {Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory}
    (h : NatOver f Ψ Ψ') :
    AreNaturallyEquivalent (dmodPullback (operationTransport p hlift hfac f) ≫ dmodPullback Ψ)
      (dmodPullback Ψ') := by
  obtain ⟨α⟩ := ((NatOver.transport Ψ f).factor h (Category.comp_id f)).nonempty_hom
  have e := areNaturallyEquivalent_underlyingPullback_deRhamMap α
  rwa [Hecke.deRhamMap_comp, Prestack.underlyingPullback_comp] at e

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}}
  {a : W ⟶ animatedAlgebras k} {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : leftFibrations (lift ω a)) [InnerFibration (sheafFamily.proj ω a)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a)) {Y Z : FactorisationOperad.{u + 1}}
  {φ κ : Y ⟶ Z} {r : Fin Z.index.card} {b₀ b₁ : Fin Y.index.card}
  (hφ : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd φ a = some r ↔ a = b₀)
  (hκ : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd κ a = some r ↔
    a ∈ Set.range ![b₁, b₀])
  {S : (operationFibre p hlift hfac ⟨Y, Z, φ, r⟩).toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac ⟨Y, Z, κ, r⟩).toBasedCategory}
  (hS₀ : NatOver (toInputIdentity ((hκ b₀).2 ⟨1, rfl⟩)) S
    (operationTransport p hlift hfac (toInputIdentity ((hφ b₀).2 rfl))))
  {K : SSet.{u + 1}} {Φ : K ⟶ fibre (sheafFamily.proj ω a) (nerveEquiv.symm Y)}
  {e : (Prestack.QCoh (operationFibre p hlift hfac ⟨Y, Z, φ, r⟩).deRham : SSet.{u + 1}) _⦋0⦌}
  (he : IsUnitVertex (Prestack.qcohProj _) e.1)
  (hΦ : AreNaturallyEquivalent (Φ ≫ colourCrystal hlift hfac hc hW Y b₁ ≫ dmodPullback
    (operationTransport p hlift hfac (toInputIdentity ((hκ b₁).2 ⟨0, rfl⟩))) ≫ dmodPullback S)
      (SSet.const e))

include hS₀ he hΦ in
/-- The tensor product of the crystals at two inputs, on a section where one of them is the unit. -/
theorem areNaturallyEquivalent_tensor_of_section {x pr b t}
    (hb : IsPointwiseTensorOf (Prestack.qcohProj (operationFibre p hlift hfac ⟨Y, Z, κ, r⟩).deRham)
      (fun j => colourCrystal hlift hfac hc hW Y (![b₁, b₀] j) ≫ dmodPullback
        (operationTransport p hlift hfac (toInputIdentity ((hκ (![b₁, b₀] j)).2 ⟨j, rfl⟩))))
          x pr b t) :
    AreNaturallyEquivalent (Φ ≫ b ≫ dmodPullback S) (Φ ≫ colourCrystal hlift hfac hc hW Y b₀ ≫
      dmodPullback (operationTransport p hlift hfac (toInputIdentity ((hφ b₀).2 rfl)))) := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_qcoh (operationFibre p hlift hfac ⟨Y, Z, φ, r⟩).deRham
  have h := IsPointwiseTensorOf.areNaturallyEquivalent_of_unit_left
    ((hb.pullback (deRhamMap S)).comp_left Φ) (Prestack.isSymmetricMonoidal_qcohProj
      (isCoCartesianFamily_moduleFamilyProj k) _) he
        ((congrArg (AreNaturallyEquivalent · _) (congrArg (Φ ≫ ·) (Category.assoc _ _ _))).mpr hΦ)
  refine AreNaturallyEquivalent.trans h ((congrArg (AreNaturallyEquivalent · _) (congrArg (Φ ≫ ·)
    (Category.assoc _ _ _))).mpr ?_)
  exact ((areNaturallyEquivalent_of_natOver hS₀).comp_left _).comp_left Φ

variable (hb : b₁ < b₀) (hr : ∀ r', r' = r)
  (hAφ : ∀ r, Prestack.IsUniversallyLeftAdjointable
    (deRhamMap (operationTransport p hlift hfac (toOutputIdentity r φ))))
  (hAκ : ∀ r, Prestack.IsUniversallyLeftAdjointable
    (deRhamMap (operationTransport p hlift hfac (toOutputIdentity r κ))))
  [(transportPullbackHo p hlift hfac (toOutputIdentity r φ)).IsEquivalence]
  (hS₁ : NatOver (toOutputIdentity r κ) S
    (operationTransport p hlift hfac (toOutputIdentity r φ)))
  (hK : IsStableCategory K) {Q : ObjectProperty (StableHomotopy hK)}
  {P : ObjectProperty (StableHomotopy (isStableCategory_fibreQCat ω a Z))}

include hS₀ he hΦ hb hr hAφ hAκ hS₁ in
/-- **Transport seen on a section.** -/
theorem nonempty_sheafTransport_iso_of_section
    (h₁ : ∀ A, Q A → P ((sheafTransport hq κ).obj
      ((StableHomotopy.map hK (isStableCategory_fibreQCat ω a Y) Φ).obj A)))
    (h₂ : ∀ A, Q A → P ((sheafTransport hq φ).obj
      ((StableHomotopy.map hK (isStableCategory_fibreQCat ω a Y) Φ).obj A)))
    (h₃ : ∀ {x pr b t}, IsPointwiseTensorOf
      (Prestack.qcohProj (operationFibre p hlift hfac ⟨Y, Z, κ, r⟩).deRham)
      (fun j => colourCrystal hlift hfac hc hW Y (![b₁, b₀] j) ≫ dmodPullback
        (operationTransport p hlift hfac (toInputIdentity ((hκ (![b₁, b₀] j)).2 ⟨j, rfl⟩))))
          x pr b t → ∀ A B, Q A → P B → Function.Bijective ((StableHomotopy.map
            (Prestack.isStableCategory_qcoh _) (Prestack.isStableCategory_qcoh _)
              (dmodPullback S)).map : ((StableHomotopy.map (isStableCategory_fibreQCat ω a Y)
                (Prestack.isStableCategory_qcoh _) b).obj ((StableHomotopy.map hK
                  (isStableCategory_fibreQCat ω a Y) Φ).obj A) ⟶
                    (transportPullbackHo p hlift hfac (toOutputIdentity r κ)).obj
                      ((colourCrystalHo hlift hfac hc hW Z r).obj B)) → _)) :
    Nonempty (Q.ι ⋙ StableHomotopy.map hK (isStableCategory_fibreQCat ω a Y) Φ ⋙
        sheafTransport hq κ ≅
      Q.ι ⋙ StableHomotopy.map hK (isStableCategory_fibreQCat ω a Y) Φ ⋙ sheafTransport hq φ) := by
  have hT := isStableCategory_fibreQCat ω a Y
  have hQ := fun ρ => Prestack.isStableCategory_qcoh (operationFibre p hlift hfac ρ).deRham
  obtain ⟨x, pr, b, t, hbt, L, adj, ⟨i⟩⟩ := exists_crystalTransport_of hlift hfac hc hW hq hAκ
    (i := ![b₁, b₀]) (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exact hb) hκ
  obtain ⟨j⟩ := nonempty_transport_iso_of_one hlift hfac hc hW hq hAφ hφ
  obtain ⟨e₁⟩ := StableHomotopy.nonempty_iso (hC := hK) (hD := hQ _)
    (areNaturallyEquivalent_tensor_of_section hc hW hφ hκ hS₀ he hΦ hbt)
  obtain ⟨e₂⟩ := StableHomotopy.nonempty_iso (hC := hQ _) (hD := hQ _)
    (areNaturallyEquivalent_of_natOver hS₁)
  let F := StableHomotopy.map hK hT Φ
  let s := StableHomotopy.map (hQ ⟨Y, Z, κ, r⟩) (hQ ⟨Y, Z, φ, r⟩) (dmodPullback S)
  let t' := transportPullbackHo p hlift hfac (toOutputIdentity r κ)
  let B : Q.FullSubcategory ⥤ _ := Q.ι ⋙ F ⋙ StableHomotopy.map hT (hQ ⟨Y, Z, κ, r⟩) b
  let N : Q.FullSubcategory ⥤ _ :=
    Q.ι ⋙ F ⋙ sheafTransport hq φ ⋙ colourCrystalHo hlift hfac hc hW Z r
  let ψ : t' ⋙ s ≅ transportPullbackHo p hlift hfac (toOutputIdentity r φ) :=
    eqToIso (StableHomotopy.map_comp _ _).symm ≪≫ e₂
  have : (t' ⋙ s).IsEquivalence := Functor.isEquivalence_of_iso ψ.symm
  have φ' : B ⋙ s ≅ N ⋙ t' ⋙ s := Functor.isoWhiskerLeft Q.ι
    (eqToIso ((StableHomotopy.map_comp (hD := hT) Φ _).trans (congrArg (F ⋙ ·)
      (StableHomotopy.map_comp (hD := hQ _) b (dmodPullback S)))).symm ≪≫ e₁ ≪≫
        eqToIso ((StableHomotopy.map_comp (hD := hT) Φ _).trans
          (congrArg (F ⋙ ·) (StableHomotopy.map_comp _ _))) ≪≫
            Functor.isoWhiskerLeft F (j.symm ≪≫ Functor.isoWhiskerLeft _ ψ.symm))
  have iB : B ⋙ L ≅ (Q.ι ⋙ F ⋙ sheafTransport hq κ) ⋙ colourCrystalHo hlift hfac hc hW Z r :=
    Functor.isoWhiskerLeft Q.ι (Functor.isoWhiskerLeft F i.symm)
  obtain ⟨l⟩ := nonempty_comp_iso_of_section adj (.ofFullyFaithful (t' ⋙ s)) φ'
    (P := fun Z' => ∀ A : Q.FullSubcategory, Function.Bijective (s.map : (B.obj A ⟶ t'.obj Z') → _))
    (fun A => ⟨_, fun A' => h₃ hbt A'.obj _ A'.property (h₁ A.obj A.property), ⟨iB.app A⟩⟩)
    (fun A A' => h₃ hbt A'.obj _ A'.property (h₂ A.obj A.property)) fun A Z' h => h A
  have := isEquivalence_colourCrystalHo hlift hfac hc hW hr
  exact ⟨Functor.fullyFaithfulCancelRight (colourCrystalHo hlift hfac hc hW Z r) (iB.symm ≪≫ l)⟩

end SatakeTheory.OperationFibre

end

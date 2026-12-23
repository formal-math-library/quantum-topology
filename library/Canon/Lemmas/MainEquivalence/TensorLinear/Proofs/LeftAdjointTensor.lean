import Canon.InfinityFoundations.AdjointFunctor.Proofs.Adjoints
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.MainEquivalence.Action.Proofs.LabelledLanglands
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.LeftAdjointColours
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.AdjointSections
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.SatakeCouniversal
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.SpectralOrbits
import Canon.Lemmas.MainEquivalence.TensorLinear.Proofs.TensorFamily
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.ColourActions
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.ClassTensor

/-!
# Langlands functors after left adjoints of Langlands functors

Let `c` and `c'` be Langlands functors, perhaps for different coefficients, and let `e` be the left
adjoint of `c'`.  Then `e` followed by `c` is the tensor product with the value of `c` on the image
of the structure sheaf under `e`: right adjoints are seen in sections of colours, and there both
are the colours over one module.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_leftAdjoint_comp_langlands_iso`: the theorem.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial CartesianMonoidalCategory
  MonoidalCategory InfinityCat Opposite DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory DerivedGeometry.Prestack SatakeTheory.Tori SatakeTheory.ModuleFibre
  SatakeTheory.MainEquivalence
open LanglandsTheory.ModuleLabels (isEquivalence_fromTupleSheaves)
open FoundationalLemmas.PrL (preservesSmallColimits_iff_of_areNaturallyEquivalent)

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] quasicategory_fibre

/-- A functor after a left adjoint, from its right adjoints after a fully faithful functor. -/
theorem nonempty_comp_iso_of_rightAdjoints {B A M N V : Type*} [Category* B] [Category* A]
    [Category* M] [Category* N] [Category* V] {e : B ⥤ A} {c' : A ⥤ B} (adj : e ⊣ c') {i : A ⥤ M}
    [i.IsEquivalence] {j : B ⥤ N} [j.IsEquivalence] {Φ : M ⥤ N} {R : N ⥤ M} (a : Φ ⊣ R)
    {Θ G : N ⥤ N} (b : Θ ⊣ G) {y : M ⥤ V} {z : N ⥤ V} [z.Full] [z.Faithful] {c : A ⥤ B} {T : B ⥤ B}
    (h₁ : R ⋙ y ≅ G ⋙ z) (h₂ : i ⋙ y ≅ c' ⋙ j ⋙ z) (h₃ : i ⋙ Φ ≅ c ⋙ j) (h₄ : j ⋙ Θ ≅ T ⋙ j) :
    Nonempty (e ⋙ c ≅ T) := by
  let r : (R ⋙ i.inv) ⋙ c' ≅ G ⋙ j.inv := Functor.fullyFaithfulCancelRight (j ⋙ z)
    (Functor.isoWhiskerLeft (R ⋙ i.inv) h₂.symm ≪≫ Functor.isoWhiskerLeft R
        (Functor.isoWhiskerRight i.asEquivalence.counitIso y) ≪≫ h₁ ≪≫
      Functor.isoWhiskerLeft G (Functor.isoWhiskerRight j.asEquivalence.counitIso.symm z))
  let l := (adj.comp (i.asEquivalence.toAdjunction.comp a)).leftAdjointUniq
    ((j.asEquivalence.toAdjunction.comp b).ofNatIsoRight r.symm)
  exact ⟨Functor.fullyFaithfulCancelRight j (Functor.isoWhiskerLeft e h₃.symm ≪≫ l ≪≫ h₄)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **A Langlands functor after a left adjoint** of a Langlands functor is a tensor product. -/
theorem nonempty_leftAdjoint_comp_langlands_iso (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P Pd η S) {coeff coeff' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
    (hcoeff' : IsCompactlyCorepresented coeff')
    {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hcL : HasLanglandsLaws η S coeff c) (hcL' : HasLanglandsLaws η S coeff' c')
    {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
      StableHomotopy (isStableCategory_halfTwisted L)}
    (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c')
    {A : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hA : Nonempty ((StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c).obj
        (e.obj (hoObj (structureSheaf (localSystems X BG)))) ≅ hoObj A)) :
    Nonempty (e ⋙ StableHomotopy.map (isStableCategory_halfTwisted L)
      (isStableCategory_qcoh (localSystems X BG)) c ≅ Tori.tensorClass (sheafClass A)) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Algebra.Smooth k Hd := hGd.1
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGd hη
  have := (isStableCategory_halfTwisted L).quasicategory
  have := (isStableCategory_qcoh (localSystems X BG)).quasicategory
  have hr := isCoCartesianFibration_representationFamily X BG
  have hQB := SpectralFibration.isCoCartesianFibration_spectralFamily X BG
  have hq₂ : IsCoCartesianFibration (plainProj (spectralFamily.proj X BG)) :=
    .of_isPullback (.of_hasPullback _ _) hQB
  have hcol₂ := plainPart_colours (spectralFamily.keepColours_proj X BG)
  obtain ⟨A₀, Ψ, hA₀, hΨ, hΨc⟩ := hcoeff'
  obtain ⟨j, hje, hj⟩ := exists_moduleSheaves (isEquivalence_fromTupleSheaves X BG)
  rw [← fromSheaves_eq] at hj
  obtain ⟨O, hO⟩ := exists_sheafClass_eq (1 : SheafClasses (localSystems X BG))
  obtain ⟨x₀⟩ := Tori.nonempty_curvePoint X
  obtain ⟨YB, hff, hV⟩ := exists_structureSheafOrbit x₀ hη hLS hO hj
  obtain ⟨χ', hχ', i', hi', h'⟩ :=
    equivalent_sections_of_hasLanglandsLaws hG hGd hη hS hΨ hΨc hA₀ hcL' hje hj hO YB hV
  obtain ⟨-, χ, hχ, i, hi, Φ, hΦ, hcc, hcolim, hΦc, hF⟩ :=
    exists_plainMap_of_hasLanglandsLaws hG hS hLS hcL hj
  obtain ⟨T, hT⟩ := FoundationalLemmas.exists_isTensorProduct (qcohMonoidal hm (localSystems X BG))
  let A₁ := c.app _ A₀
  obtain ⟨Θ, hΘ, hΘcc, hΘc, hΘT, hΘκ⟩ := exists_tensorFamily hLS hj hje hT A₁
  have hκ := keepsCouniversalArrows_satakeFamily hG hS hη hLS hΦ hcc hcolim hΦc
  obtain ⟨hlocal, hglobal⟩ := leftFibrations_chains (X := X) hG
  have hQ := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hq₁ : IsCoCartesianFibration (plainProj (satakeFamily.proj hχ S)) :=
    .of_isPullback (.of_hasPullback _ _)
      (isCoCartesianFibration_satakeFamily hχ hS.1 (hglobal L χ hχ) hlocal hQ)
  have := hr.1
  have := hq₁.1
  have := hq₂.1
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject 0)
  have hie : InfinityCat.IsEquivalence i := isEquivalence_of_fromBunSheaves hi hG hS.1.choose
  obtain ⟨YA⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1 (i.app _ A₀)
  obtain ⟨YA'⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ' hGd hη hS.1 (i'.app _ A₀)
  obtain ⟨Y₂⟩ := nonempty_orbitEmbedding_spectralFamily hGd hη (j.app _ A₁)
  have h := (equivalent_sections_of_isDetRatio hG hS.1 hi hi' YA YA').trans (h' YA')
  have hMA : Quasicategory (modulesOver (plainProj (satakeFamily.proj hχ S)) 0) :=
    quasicategory_fibre _ _
  have hMB : Quasicategory (modulesOver (plainProj (spectralFamily.proj X BG)) 0) :=
    quasicategory_fibre _ _
  -- the right adjoints
  have hPB : InfinityCat.IsPresentable.{u} (modulesOver (plainProj (spectralFamily.proj X BG)) 0) :=
    hje.isPresentable_iff.1 hLS.2.1.isPresentable
  obtain ⟨_, hP⟩ := exists_isPresentable_halfTwisted L
    (isPresentablySymmetricMonoidal_qcoh_gerbeBun hG X L).1
  have hPA : InfinityCat.IsPresentable.{u} (modulesOver (plainProj (satakeFamily.proj hχ S)) 0) :=
    hie.isPresentable_iff.1 hP
  have hΘp : SSet.PreservesSmallColimits.{u} (InfinityCat.fibreMap Θ hΘ
      (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))) :=
    (FurtherTheory.preservesSmallColimits_comp_equivalence_iff hPB.1 hje _).1
      ((preservesSmallColimits_iff_of_areNaturallyEquivalent hΘT).2
        (PresentableObj.preservesSmallColimits_comp
          ((preservesColimitsInEachVariable_qcoh_of_field _ _ hT).1 A₁) hje.preservesSmallColimits))
  obtain ⟨R, hR⟩ := (InfinityFoundations.exists_rightAdjoint_iff hPA hPB _).2 (hcolim
    (nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0)))
  obtain ⟨a⟩ := IsLeftAdjoint.nonempty_adjunction (C := (⟨_, hMA⟩ : SSet.QCat.{u + 1}))
    (D := (⟨_, hMB⟩ : SSet.QCat.{u + 1})) (F := ObjectProperty.homMk (InfinityCat.fibreMap Φ hΦ _))
    (G := ObjectProperty.homMk R) hR
  obtain ⟨G, hG'⟩ := (InfinityFoundations.exists_rightAdjoint_iff hPB hPB _).2 hΘp
  obtain ⟨b⟩ := IsLeftAdjoint.nonempty_adjunction (C := (⟨_, hMB⟩ : SSet.QCat.{u + 1}))
    (D := (⟨_, hMB⟩ : SSet.QCat.{u + 1})) (F := ObjectProperty.homMk (InfinityCat.fibreMap Θ hΘ _))
    (G := ObjectProperty.homMk G) hG'
  -- their sections of colours
  have hid (P : FactorisationOperad.{u + 1}) := exists_value_spectralFamily X BG
    (PlainOperator.forgetColours.app P) (fun _ => rfl) Function.bijective_id hcol₂
  have hccB := isCoCartesianEdge_plainPart_colours hQB
    (isCoCartesianEdge_spectralFamily_keepColours X BG)
  have y₁ : AreNaturallyEquivalent ((SSet.const (i.app _ A₀) : Δ[0] ⟶ _) ≫ InfinityCat.fibreMap Φ hΦ
      (nerveEquiv.symm (PlainOperator.moduleObject 0))) (SSet.const (j.app _ A₁)) := by
    refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp (hF.comp_left (SSet.const A₀ : Δ[0] ⟶ _))
    · rw [← Category.assoc, SSet.const_comp]
    · rw [← Category.assoc, SSet.const_comp, SSet.const_comp]
  have y₂ : AreNaturallyEquivalent ((SSet.const (j.app _ O) : Δ[0] ⟶ _) ≫ InfinityCat.fibreMap Θ hΘ
      (nerveEquiv.symm (PlainOperator.moduleObject 0))) (SSet.const (j.app _ A₁)) := by
    have t : sheafClass (T.app (op ⦋0⦌) (O, A₁)) = sheafClass A₁ := by
      rw [sheafClass_tensorProduct hm hT, hO, one_mul]
    have h := ((Tori.areNaturallyEquivalent_const_of_class (K := Δ[0]) t).comp_right j)
    refine ((congrArg₂ AreNaturallyEquivalent ?_ ?_).mp
      (hΘT.comp_left (SSet.const O : Δ[0] ⟶ _))).trans (h.trans ?_)
    · rw [← Category.assoc, SSet.const_comp]
    · rw [← Category.assoc, ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
      exact congrArg (· ≫ j) (SSet.const_comp (X := Δ[0])
        (Y := (QCoh (localSystems X BG) : SSet.{u + 1}) ⊗ (QCoh (localSystems X BG) : SSet.{u + 1}))
          (O, A₁) T)
    · rw [SSet.const_comp]
      exact areNaturallyEquivalent_refl _
  have l₁ := equivalent_sections_of_adjunction hq₁ hq₂ hr hcol₂ hccB hid hΦ hcc hΦc hκ YA Y₂ y₁ a
  have l₂ := equivalent_sections_of_adjunction hq₂ hq₂ hr hcol₂ hccB hid hΘ hΘcc
    ((congrArg (AreNaturallyEquivalentOver _ · _) hΘc).mpr
      (CatTransfer.areNaturallyEquivalentOver_rfl _)) hΘκ YB Y₂ y₂ b
  -- the left adjoints
  obtain ⟨e₁⟩ := (l₁.trans l₂.symm).nonempty_iso_hoFunctor
  obtain ⟨e₂⟩ := h.nonempty_iso_hoFunctor
  obtain ⟨e₃⟩ := hF.nonempty_iso_hoFunctor
  obtain ⟨e₄⟩ := hΘT.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_comp] at e₁ e₃ e₄
  rw [hoFunctor.map_comp, hoFunctor.map_comp, hoFunctor.map_comp] at e₂
  have : (hoFunctor.map (InfinityCat.fibreMap YB.map YB.map_proj (nerveEquiv.symm
      (PlainOperator.moduleObject.{u + 1} 0)))).toFunctor.Full :=
    full_mapHomotopyCategory_of_isFullyFaithful (hff _).toQuasicategory
  have : (hoFunctor.map (InfinityCat.fibreMap YB.map YB.map_proj (nerveEquiv.symm
      (PlainOperator.moduleObject.{u + 1} 0)))).toFunctor.Faithful :=
    faithful_mapHomotopyCategory_of_isFullyFaithful (hff _).toQuasicategory
  have := isEquivalence_hoFunctor_map hie
  have := isEquivalence_hoFunctor_map hje
  let e' : hoFunctor.obj (QCoh (localSystems X BG) : SSet.{u + 1}) ⥤
    hoFunctor.obj (halfTwisted L : SSet.{u + 1}) := e
  have adj' : e' ⊣ (hoFunctor.map c').toFunctor := adj
  have a' : (hoFunctor.map (InfinityCat.fibreMap Φ hΦ (nerveEquiv.symm
      (PlainOperator.moduleObject.{u + 1} 0)))).toFunctor ⊣ (hoFunctor.map R).toFunctor :=
    a.homotopyCategoryAdjunction
  have b' : (hoFunctor.map (InfinityCat.fibreMap Θ hΘ (nerveEquiv.symm
      (PlainOperator.moduleObject.{u + 1} 0)))).toFunctor ⊣ (hoFunctor.map G).toFunctor :=
    b.homotopyCategoryAdjunction
  obtain ⟨r⟩ := nonempty_comp_iso_of_rightAdjoints adj' a' b' e₁ e₂ e₃ e₄
  obtain ⟨t⟩ := Tori.nonempty_twist_iso_tensorClass hm hT A₁
  obtain ⟨hRO, -⟩ := exists_plainMap_of_hasLanglandsLaws hG hS hLS hcL' hj
  obtain ⟨o⟩ := MainEquivalence.nonempty_iso_leftAdjoint_structureSheaf hΨ hΨc hRO adj
  obtain ⟨hA⟩ := hA
  have hAA : sheafClass A₁ = sheafClass A :=
    sheafClass_eq_iff.2 ⟨(hoFunctor.map c).toFunctor.mapIso o ≪≫ hA⟩
  exact ⟨r ≪≫ t ≪≫ eqToIso (congrArg Tori.tensorClass hAA)⟩

end SatakeTheory.CoarseFunctor

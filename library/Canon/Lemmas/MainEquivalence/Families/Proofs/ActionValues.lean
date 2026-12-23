import Canon.Lemmas.MainEquivalence.DegreeParts.ActedAlong
import Canon.Lemmas.MainEquivalence.Families.Proofs.CarriedActions
import Canon.Lemmas.MainEquivalence.Families.Proofs.CoverValues

/-!
# Actions of Hecke colours give their values

A Hecke colour with the permutations of its labels stands beside a crystal on bundles and acts on
it.  What it makes of the crystal, with the permutations of the points, is the value of the colour.

## Main results

* `SatakeTheory.MainEquivalence.exists_markedAction`: the crystal gets the labels of the colour.
* `SatakeTheory.MainEquivalence.isActedValue_of_action`: the values.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory Simplicial
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel LanglandsTheory.Hecke
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

/-- Isomorphisms that respect an action, after a cocartesian arrow over an identity. -/
theorem exists_iso_along_isStronglyCocartesian {𝒴 𝒯 ι : Type*} [Category* 𝒴] [Category* 𝒯]
    {P : 𝒴 ⥤ 𝒯} {c : 𝒯} {x y T : 𝒴} {r : x ⟶ y} (hr : P.IsStronglyCocartesian (𝟙 c) r) {i : x ≅ T}
    (hi : P.IsHomLift (𝟙 c) i.hom) {s : ι → (x ⟶ x)} {s' : ι → (y ⟶ y)} {m : ι → (T ⟶ T)}
    (h : ∀ σ, s σ ≫ r = r ≫ s' σ) (h' : ∀ σ, s σ ≫ i.hom = i.hom ≫ m σ) :
    ∃ i' : y ≅ T, P.IsHomLift (𝟙 c) i'.hom ∧ ∀ σ, s' σ ≫ i'.hom = i'.hom ≫ m σ := by
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso P (𝟙 c) r
  have : P.IsHomLift (𝟙 c) (asIso r).hom := hr.toIsHomLift
  have : P.IsHomLift (𝟙 c) (asIso r).symm.hom := IsHomLift.lift_id_inv P c (asIso r)
  refine ⟨(asIso r).symm ≪≫ i, IsHomLift.comp_lift_id_right P (𝟙 c) _ _, fun σ => ?_⟩
  have e : r ≫ ((asIso r).symm ≪≫ i).hom = i.hom := IsIso.hom_inv_id_assoc r i.hom
  rw [← cancel_epi r, ← Category.assoc, ← h, Category.assoc, e, ← Category.assoc, e, h']

/-- Families over isomorphic groups. -/
theorem forall_comp_of_mulEquiv {G G' : Type*} [Group G] [Group G'] (e : G ≃* G') {α : Sort*}
    {C : (G → α) → Prop} (h : ∀ b : G' → α, C fun σ => b (e.toMonoidHom σ)) (b : G → α) : C b := by
  have h' : b = fun σ => b (e.symm (e.toMonoidHom σ)) :=
    funext fun σ => congrArg b (e.symm_apply_apply σ).symm
  rw [h']
  exact h fun σ => b (e.symm σ)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {n : ℕ}

/-- **The labels of a colour are given to the module beside it.** -/
theorem exists_markedAction (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    (A : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ))
      fun σ : Equiv.Perm (Fin (n + 1)) =>
        HeckeActionOperad.ofPoints (permuteColour.{u + 1} σ⁻¹) (id : Fin 0 → Fin 0)) :
    ∃ (A' : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ)) fun σ =>
        permuteBeside.{u + 1} σ⁻¹) (r : A.obj ⟶ A'.obj),
      (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian
        (relabelModule (HeckeActionOperad.heckeObject.{u + 1} n).points
          (Fin.elim0 : Fin 0 → Fin (n + 1))) r ∧
        ∀ σ, (A.move σ).hom ≫ r = r ≫ (A'.move σ).hom := by
  have key {c d : HeckeActionOperad.{u + 1}}
      (h : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).obj A.obj = c) (f : c ⟶ d) :
      ∃ (y : _) (r : A.obj ⟶ y),
        (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian f r := by
    subst h
    have := hα.1
    have := quasicategory_of_innerFibration (globalAutomorphicFamily.proj χ hχ)
    exact hα.exists_isStronglyCocartesian _ f
  obtain ⟨y, r, hr⟩ := key A.obj_eq (relabelModule (HeckeActionOperad.heckeObject.{u + 1} n).points
    (Fin.elim0 : Fin 0 → Fin (n + 1)))
  obtain ⟨A', rfl, h⟩ := Deck.exists_carriedAction A hr
    (ρ' := fun σ => permuteBeside.{u + 1} σ⁻¹) ((congrArg _ inv_one).trans permuteBeside_one)
    (fun σ τ => (congrArg _ (mul_inv_rev σ τ)).trans (permuteBeside_mul _ _))
    fun σ => congrArg Subtype.val (ModuleSlots.isEquivariant_markAll n σ)
  exact ⟨A', r, hr, fun σ => by simpa using h σ⟩

/-- **What a Hecke colour makes of a crystal is its value**, with the permutations of the points. -/
theorem isActedValue_of_action [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)]
    [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
    (hH : HopfAlgebra.IsReductive k H) (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    (hα : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))
    {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
      (automorphicFamily.proj k H X) S)
    (Q : ActedSheaf (s := fun σ : Equiv.Perm (ULift.{u} (Fin (n + 1))) => spreadDiagonal X BG σ)
      fun σ τ => (spreadDiagonal_comp X BG τ σ).symm)
    (hQ : ∀ {r : ℕ} (q : ULift.{u} (Fin (n + 1)) → ULift.{u} (Fin (r + 1)))
      (σ : Equiv.Perm (ULift.{u} (Fin (n + 1)))), (∀ i, q (σ i) = q i) →
        ∃ h, (colourPullback (Tori.distinctSpreadInclusion X BG (ULift.{u} (Fin (r + 1))) ≫
          spreadDiagonal X BG q)).map (Q.move σ).hom = eqToHom h)
    {W : (Prestack.QCoh (spreadPrestack X BG (Labels n)) : SSet.{u + 1}) _⦋0⦌}
    (iW : (toSheafColours _).obj (hoObj W) ≅ Q.obj)
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} n) ⟶ moduleFamily k}
    {hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} n) v₀}
    (hT₀ : (S.app _ ((fromSpreadSheaves X BG n).app _ W).1).1 = ⟨_, v₀, hv₀⟩)
    {A : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ))
      fun σ : Equiv.Perm (Fin (n + 1)) =>
        HeckeActionOperad.ofPoints (permuteColour.{u + 1} σ⁻¹) (id : Fin 0 → Fin 0)}
    (iA : (mapHo (globalAutomorphicFamily.keepColours χ hχ)).obj A.obj ≅
      (mapHo S).obj (((representationReading X BG hm).colour n).obj Q.obj))
    (hiA : (indexFunctor (automorphicFamily.proj k H X)).IsHomLift
      (𝟙 (HeckeActionOperad.heckeObject.{u + 1} n).points) iA.hom)
    (hiA' : ∀ σ, (mapHo (globalAutomorphicFamily.keepColours χ hχ)).map (A.move σ).hom ≫ iA.hom =
      iA.hom ≫ (mapHo S).map (colourMove (representationReading X BG hm) Q
        (Equiv.ulift.symm.permCongr σ⁻¹)))
    {T : SSet.hoFunctor.obj (globalAutomorphicFamily χ hχ : SSet.{u + 1})} {t : A.obj ⟶ T}
    (ht : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian
      (forgetColours (HeckeActionOperad.heckeObject.{u + 1} n).points 0) t)
    (ht' : ∀ σ, (A.move σ).hom ≫ t = t) {F : sheafColours (squareRootGerbe L).deRham}
    (hT : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).obj T =
      HeckeActionOperad.moduleObject.{u + 1} 0)
    (iF : (sheafValues _).obj ((colourPullback
        (Tori.bundlePart X (squareRootGerbe L) (ULift.{u} (Fin 0)))).obj F) ≅
      (ModuleSlots.read 0 (j := (globalAutomorphicFamily χ hχ).ι) rfl hα).obj
        ⟨⟨HeckeActionOperad.moduleObject.{u + 1} 0, Fin.elim0⟩, T, hT⟩)
    (hiF : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) iF.hom)
    {B : Deck.ActedOver (indexFunctor (globalAutomorphicFamily.proj χ hχ))
      fun σ : Equiv.Perm (Fin (n + 1)) => permuteModule.{u + 1} σ⁻¹} {f : A.obj ⟶ B.obj}
    (hf : (indexFunctor (globalAutomorphicFamily.proj χ hχ)).IsStronglyCocartesian
      (HeckeActionOperad.heckeMap.{u + 1} n) f) (hf' : ∀ σ, (A.move σ).hom ≫ f = f ≫ (B.move σ).hom)
    {N : ActedSheaf (ModuleSlots.permutePoints_comp (m := n + 1) L)}
    (iN : (ActedSheaf.values N).obj ≅ (ModuleSlots.tuple (j := (globalAutomorphicFamily χ hχ).ι) rfl
      hα (finishMarks n).permuted B).obj)
    (hiN : (valuePositions _).IsHomLift (𝟙 (FinPtd.of 1)) iN.hom)
    (hiN' : (ActedSheaf.values N).IsEquivariant _ iN.hom) :
    IsActedValue hG hv₀ F (hv := fun σ τ => (ModuleSlots.permutePoints_comp L _ _).trans
      (congrArg (ModuleSlots.permutePoints (n + 1) L)
        ((Equiv.ulift.{u}.permCongrHom.toMonoidHom).map_mul σ τ).symm))
          (N.comap Equiv.ulift.{u}.permCongrHom.toMonoidHom) := by
  have hu (e) (he : IsCoCartesianEdge (globalAutomorphicFamily.proj χ hχ) e) :=
    isUniversalGlobalEdge_of_isCoCartesianEdge χ hχ hG hα
      (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) he
  have hα' : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily (isCoCartesianFibration_localHeckeSheaves hH)
      (isPushforwardClosed_isHalfTwisted hH)
  obtain ⟨A', r, hr, hr'⟩ := exists_markedAction hα A
  obtain ⟨g, -, hg, hg'⟩ := Deck.exists_carriedMap hr hr'
    (fun σ => (colourAction_comp_permuteModule σ⁻¹).symm) (ψ := f)
      ((relabelModule_comp_colourAction n).symm ▸ hf) hf'
  obtain ⟨i, hi, hi'⟩ := exists_iso_tuple_ofBase rfl hα hG hu ht ht' hT iF hiF hr hr'
  let κ := mapHo (globalAutomorphicFamily.keepColours χ hχ)
  have hκ : (indexFunctor (automorphicFamily.proj k H X)).IsStronglyCocartesian
      (𝟙 (HeckeActionOperad.heckeObject.{u + 1} n).points) (κ.map r) :=
    (keepsLifts_automorphicColours hα hα').isStronglyCocartesian hr
  obtain ⟨iA', h₁, h₂⟩ := exists_iso_along_isStronglyCocartesian hκ hiA (s := fun σ =>
      κ.map (A.move σ).hom) (s' := fun σ => κ.map (A'.move σ).hom) (m := fun σ => (mapHo S).map
        (colourMove (representationReading X BG hm) Q (Equiv.ulift.symm.permCongr σ⁻¹)))
    (fun σ => (κ.map_comp _ _).symm.trans ((congrArg κ.map (hr' σ)).trans (κ.map_comp _ _))) hiA'
  have hs := (Equiv.ulift.{u} (α := Fin (n + 1))).permCongrHom.surjective
  generalize hπ : (Equiv.ulift.{u} (α := Fin (n + 1))).permCongrHom = π at hs ⊢
  have hz₀ (σ j) : π σ j = (σ ⟨j⟩).down := hπ ▸ rfl
  intro S₀ R U U' p w _ φ p' q hq z d hd
  refine @forall_comp_of_mulEquiv _ _ _ _ π _ _ fun b hb hφ hz => ?_
  have hb' (σ τ) : (b σ).comp (b τ) = b (σ * τ) := by
    obtain ⟨σ, rfl⟩ := hs σ
    obtain ⟨τ, rfl⟩ := hs τ
    exact (hb σ τ).trans (congrArg b (π.map_mul σ τ))
  have hφ' (σ) : (b σ).comp φ = φ := by
    obtain ⟨σ, rfl⟩ := hs σ
    exact hφ σ
  have hz' (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
      (algSpec (.of k)).map (affineMap (b σ)).op ≫ z ⟨j⟩ = z ⟨σ j⟩ := by
    obtain ⟨σ, rfl⟩ := hs σ
    exact (hz σ ⟨j⟩).trans (congrArg (fun i => z ⟨i⟩) (hz₀ σ j).symm)
  by_contra hn
  obtain ⟨K, k₁, ⟨k₂⟩, η, hη, hη'⟩ := exists_coverValue hm hH hG hα hS hQ iW hT₀ h₁ h₂ hi hi' hg
    hg' hiN hiN' hq (z := fun j => z ⟨j⟩) d hd hb' hφ' hz'
  exact hn ⟨deRhamMap (coverTuple L φ fun j => z ⟨j⟩), coverTuple_bundlePart, coverTuple_tuplePart,
    fun σ => moveFirst_coverTuple (hφ := hφ') hz' (π σ), K.comap π.toMonoidHom,
    fun x σ hx => k₁ x (π σ) hx, k₂, η, hη, fun σ => hη' (π σ)⟩

end SatakeTheory.MainEquivalence

end

import Canon.Lemmas.SatakeTheory.Existence.Duals.AddedProducts
import Canon.Lemmas.SatakeTheory.Existence.Duals.DroppedValues
import Canon.Lemmas.SatakeTheory.Existence.FullTuples
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.Pairs.MemberSums
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SectionTransport

/-!
# Values that transport of sheaves drops

For sheaves on objects over operations, attaching a step with a value to a colour gives the sheaf
back, naturally in the sheaf, as soon as the crystal of the value is the unit on a section over the
points of the operator that forgets the step, and the maps from the tensor product of the two
crystals are seen on the section.

## Main results

* `SatakeTheory.OperationFibre.exists_addedValue`: sheaves with a value at an added step.
* `SatakeTheory.OperationFibre.transportArrow`: the arrow from a sheaf to its transport.
* `SatakeTheory.OperationFibre.exists_dropValue`: values that transport drops.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands Limits
  ZeroObject MonoidalCategory CartesianMonoidalCategory LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke Simplicial LanglandsStatement.FactorisationOperad
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.LocalHecke (toInputIdentity toOutputIdentity colourIdentity)

namespace SatakeTheory.OperationFibre

variable {k : Type u} [Field k] [CharZero k] {C : Type (u + 1)} [Category.{u} C]
  {p : C ⥤ FactorisationOperation.{u + 1} × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : FactorisationOperation.{u + 1} × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k))
  (hW : leftFibrations (lift ω a)) [InnerFibration (sheafFamily.proj ω a)]
  (hq : IsCoCartesianFibration (sheafFamily.proj ω a))
  (hA : ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) (r : Fin Z.index.card),
    Prestack.IsUniversallyLeftAdjointable
      (deRhamMap (operationTransport p hlift hfac (toOutputIdentity r f))))
  (hE : ∀ {ρ σ : FactorisationOperation.{u + 1}} {o : ρ ⟶ σ}, KeepsColours o.pre →
    KeepsColours o.post → (transportPullbackHo p hlift hfac o).IsEquivalence)
  {D : Type*} [Category* D] [MonoidalCategory D]
  {F : OneLabelFunctor D (indexFunctor (sheafFamily.proj ω a))}
  (hP : HasTuples (indexFunctor (sheafFamily.proj ω a))) (V : D)
  {𝒬 : ObjectProperty (SSet.Truncated.HomotopyCategory ((truncation 2).obj (sheafFamily ω a)))}
  (h𝒬 : IsTupleClass (indexFunctor (sheafFamily.proj ω a)) 𝒬) (hV : 𝒬 (F.toFunctor.obj V))
  {X : FactorisationOperad.{u + 1}} {r : Fin X.index.card} (hr : ∀ r', r' = r) {κ : addStep X ⟶ X}

include hP in
/-- **There are sheaves with any value at an added step.** -/
theorem exists_addedValue (X : FactorisationOperad.{u + 1}) :
    ∃ (A : StableHomotopy (isStableCategory_fibreQCat ω a (addStep X)))
      (α : (fibreHo (sheafFamily.proj ω a) (addStep X)).obj A ⟶ F.toFunctor.obj V),
      (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian (addedStep X) α := by
  let q := sheafFamily.proj ω a
  have hm (Y) := isFibreModel_fibreHo (p := q) Y
  let N : StableHomotopy (isStableCategory_fibreQCat ω a X) := 0
  have hN : (indexFunctor q).obj ((fibreHo q X).obj N) = X :=
    have := (hm X).isHomLift (𝟙 N)
    IsHomLift.domain_eq _ (𝟙 X) ((fibreHo q X).map (𝟙 N))
  obtain ⟨A, hA⟩ := (hm (addStep X)).exists_obj_eq _ (F.obj_add hP hN V)
  exact ⟨A, hA ▸ ⟨F.added hP _ V, F.isStronglyCocartesian_added hP hN⟩⟩

/-- The arrow from a sheaf to its transport. -/
def transportArrow {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) :
    fibreHo (sheafFamily.proj ω a) Y ⟶ sheafTransport hq f ⋙ fibreHo (sheafFamily.proj ω a) Z where
  app := (chosenTransport hq f).arrowAt
  naturality _ _ m := (chosenTransport hq f).map_comp_arrowAt m

variable
  (hX : KeepsColours (forgetStep X))
  (hκ : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd κ a = some r)
  (hφ : ∀ a, InfinityCat.positionMap FactorisationOperad.toFinPtd (forgetStep X) a = some r ↔
    a = keptStep X r)
  {S : (operationFibre p hlift hfac ⟨addStep X, X, forgetStep X, r⟩).toBasedCategory ⥤ᵇ
    (operationFibre p hlift hfac ⟨addStep X, X, κ, r⟩).toBasedCategory}
  (hS₁ : NatOver (toOutputIdentity r κ) S
    (operationTransport p hlift hfac (toOutputIdentity r (forgetStep X))))
  (hS₀ : NatOver (toInputIdentity (hκ (keptStep X r))) S
    (operationTransport p hlift hfac (toInputIdentity ((hφ _).2 rfl))))

include hS₁ hS₀ hE h𝒬 hV hA hc hW hq hr hX in
/-- **Values that transport drops.** -/
theorem exists_dropValue
    (hu : ∀ A : (fibre (sheafFamily.proj ω a) (nerveEquiv.symm (addStep X)) : SSet.{u + 1}) _⦋0⦌,
      (∃ α : (fibreHo (sheafFamily.proj ω a) (addStep X)).obj (hoObj A) ⟶ F.toFunctor.obj V,
        (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian (addedStep X) α) →
      IsUnitVertex (Prestack.qcohProj _)
      ((colourCrystal hlift hfac hc hW (addStep X) (newStep X) ≫
        dmodPullback (operationTransport p hlift hfac (toInputIdentity (hκ (newStep X)))) ≫
          dmodPullback S).app _ A).1)
    (hS : ∀ {x pr b t}, IsPointwiseTensorOf (Prestack.qcohProj (operationFibre p hlift hfac
        ⟨addStep X, X, κ, r⟩).deRham)
      (fun j => colourCrystal hlift hfac hc hW (addStep X) (![newStep X, keptStep X r] j) ≫
        dmodPullback (operationTransport p hlift hfac (toInputIdentity (hκ _)))) x pr b t →
      ∀ A B, 𝒬 ((fibreHo (sheafFamily.proj ω a) (addStep X)).obj A) →
        𝒬 ((fibreHo (sheafFamily.proj ω a) X).obj B) →
        (∃ α : (fibreHo (sheafFamily.proj ω a) (addStep X)).obj A ⟶
          F.toFunctor.obj V, (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian
            (addedStep X) α) →
        Function.Bijective ((StableHomotopy.map (Prestack.isStableCategory_qcoh _)
          (Prestack.isStableCategory_qcoh _) (dmodPullback S)).map :
            ((StableHomotopy.map (isStableCategory_fibreQCat ω a (addStep X))
              (Prestack.isStableCategory_qcoh _) b).obj A ⟶
                (transportPullbackHo p hlift hfac (toOutputIdentity r κ)).obj
                  ((colourCrystalHo hlift hfac hc hW X r).obj B)) → _)) :
    ∃ u : ∀ N, (indexFunctor (sheafFamily.proj ω a)).obj N = X → 𝒬 N → (F.add hP N V ⟶ N),
      (∀ N hN h, (indexFunctor (sheafFamily.proj ω a)).IsStronglyCocartesian κ (u N hN h)) ∧
        ∀ N N' hN hN' h h' (f : N ⟶ N'), (indexFunctor (sheafFamily.proj ω a)).IsHomLift
          (𝟙 X) f → F.addMap hP f (𝟙 V) ≫ u N' hN' h' = u N hN h ≫ f := by
  let q := sheafFamily.proj ω a
  let P := indexFunctor q
  have hT := fun Z => isStableCategory_fibreQCat ω a Z
  have hm (Z) := isFibreModel_fibreHo (p := q) Z
  let hK := Prestack.isStableCategory_qcoh
    (operationFibre p hlift hfac (colourIdentity (addStep X) (keptStep X r))).deRham
  obtain ⟨A₀, α₀, hα₀⟩ := exists_addedValue (F := F) hP V X
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_varyingCrystal hlift hfac hc hW (keptStep X r) A₀.as.as
  replace hΦ' := hΦ' (newStep X) (Fin.succ_ne_zero r).symm
  let M := StableHomotopy.map hK (hT (addStep X)) Φ
  -- its values at the added step
  have := hE (o := toOutputIdentity (0 : Fin 1) (addedStep X)) (keepsColours_positionMap _ _)
    (keepsColours_id _)
  let r₁ : Fin (steps.{u + 1} 1).index.card := (0 : Fin 1)
  have hX₁ (a : Fin (addStep X).index.card) :
      InfinityCat.positionMap toFinPtd (addedStep X) a = some r₁ ↔ a = newStep X :=
    index_positionMap (Y := addStep X) (c := (0 : Fin 1))
  obtain ⟨α⟩ := nonempty_transport_iso_of_colourCrystal hlift hfac hc hW hq (hA (addedStep X))
    (r := r₁) (fun _ => Subsingleton.elim (α := Fin 1) _ _) hX₁ hK (Φ := Φ)
      (Ψ := SSet.const A₀.as.as)
      ((congrArg (AreNaturallyEquivalent _) (SSet.const_comp _ _)).mpr hΦ')
  have hαc : StableHomotopy.map hK (hT (addStep X)) (SSet.const A₀.as.as) =
      (Functor.const _).obj A₀ := mapHomotopyCategory_const _
  let α' : M ⋙ sheafTransport hq (addedStep X) ≅
      (Functor.const _).obj ((sheafTransport hq (addedStep X)).obj A₀) :=
    α ≪≫ Functor.isoWhiskerRight (eqToIso hαc) _ ≪≫ Functor.constComp _ _ _
  have hτ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) (A) :
      P.IsStronglyCocartesian f ((transportArrow hq f).app A) :=
    (chosenTransport hq f).isStronglyCocartesian_arrowAt A
  have hiso {Y : FactorisationOperad.{u + 1}} {A B : StableHomotopy (hT Y)} (e : A ≅ B) :
      P.IsStronglyCocartesian (𝟙 Y) ((fibreHo q Y).map e.hom) :=
    @Functor.IsStronglyCocartesian.of_isIso _ _ _ _ P _ _ _ _ (𝟙 Y) _ ((hm Y).isHomLift _)
      ((fibreHo q Y).mapIso e).isIso_hom
  have := hτ (addedStep X) A₀
  obtain ⟨i₀, hi₀, -⟩ := Functor.exists_iso_of_isStronglyCocartesian (π := P) (f := addedStep X)
    ((transportArrow hq (addedStep X)).app A₀) α₀
  let π : M ⋙ fibreHo q (addStep X) ⟶ (Functor.const _).obj (F.toFunctor.obj V) :=
    { app A := (transportArrow hq (addedStep X)).app (M.obj A) ≫
        (fibreHo q (steps 1)).map (α'.hom.app A) ≫ i₀.hom
      naturality A B g := by
        have h₁ := (transportArrow hq (addedStep X)).naturality (M.map g)
        have h₂ : (sheafTransport hq (addedStep X)).map (M.map g) ≫ α'.hom.app B = α'.hom.app A :=
          (α'.hom.naturality g).trans (Category.comp_id _)
        refine Eq.trans ?_ (Category.comp_id _).symm
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ i₀.hom)
          (((fibreHo q (steps 1)).map_comp _ _).symm.trans (congrArg _ h₂))) }
  have := i₀.isIso_hom
  have hπ (A) : P.IsStronglyCocartesian (addedStep X) (π.app A) :=
    isStronglyCocartesian_comp (hτ _ _) (isStronglyCocartesian_comp (hiso (α'.app A))
      (.of_isIso P (𝟙 (steps 1)) i₀.hom) (Category.comp_id _).symm) (Category.comp_id _).symm
  -- half-twisted sheaves
  let Q : ObjectProperty (StableHomotopy hK) := fun A =>
    𝒬 ((fibreHo q X).obj ((sheafTransport hq (forgetStep X)).obj (M.obj A)))
  have hQ (A) (h : Q A) : 𝒬 ((fibreHo q (addStep X)).obj (M.obj A)) := by
    let B := (sheafTransport hq (forgetStep X)).obj (M.obj A)
    have hB : P.obj ((fibreHo q X).obj B) = X :=
      have := (hm X).isHomLift (𝟙 B)
      IsHomLift.domain_eq _ (𝟙 X) ((fibreHo q X).map (𝟙 B))
    choose E m hmE using fun b => hP.hasImages (SatakeTheory.positionMap X b) ((fibreHo q X).obj B) hB
    refine h𝒬.tuple (Y := addStep X) (z := (Fin.cons (F.toFunctor.obj V) E :
        Fin (X.index.card + 1) → _)) (π := Fin.cases (π.app A) fun b =>
          (transportArrow hq (forgetStep X)).app (M.obj A) ≫ m b) ?_
      (Fin.cases (hπ A) fun b => isStronglyCocartesian_comp (hτ _ _) (hmE b)
        (forgetStep_positionMap _ b).symm) (Fin.cases hV fun b => h𝒬.image (hmE b) h)
    have := (hm (addStep X)).isHomLift (𝟙 (M.obj A))
    exact IsHomLift.domain_eq _ (𝟙 (addStep X)) ((fibreHo q (addStep X)).map (𝟙 (M.obj A)))
  have hκ' (a : Fin (addStep X).index.card) : InfinityCat.positionMap toFinPtd κ a = some r ↔
      a ∈ Set.range ![newStep X, keptStep X r] :=
    ⟨fun _ => Fin.cases ⟨0, rfl⟩ (fun b => ⟨1, congrArg Fin.succ (hr b).symm⟩) a, fun _ => hκ a⟩
  have := hE (o := toOutputIdentity r (forgetStep X)) hX (keepsColours_id _)
  have := fun U : Prestack k => Prestack.quasicategory_qcoh U
  let g := dmodPullback (operationTransport p hlift hfac (toInputIdentity (hκ (newStep X)))) ≫
    dmodPullback S
  have hΦe : AreNaturallyEquivalent
      (Φ ≫ colourCrystal hlift hfac hc hW (addStep X) (newStep X) ≫ g)
        (SSet.const ((colourCrystal hlift hfac hc hW (addStep X) (newStep X) ≫ g).app _
          A₀.as.as)) :=
    (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) (SSet.const_comp _ g)).mp
      (hΦ'.comp_right g)
  obtain ⟨μ⟩ := nonempty_sheafTransport_iso_of_section hc hW hq hφ hκ' hS₀
    (hu A₀.as.as ⟨α₀, hα₀⟩) hΦe (Fin.succ_pos r) hr (hA _) (hA _) hS₁ hK (Q := Q)
      (P := fun B => 𝒬 ((fibreHo q X).obj B)) (fun A h => h𝒬.image (hτ κ _) (hQ A h))
        (fun A h => h) fun hb A B h h' => hS hb _ B (hQ A h) h' ⟨π.app A, hπ A⟩
  have := hE (o := toInputIdentity ((hφ (keptStep X r)).2 rfl)) (keepsColours_id _) hX
  have hE' := isEquivalence_transport_of_one hlift hfac hc hW hq (hA (forgetStep X)) hr hφ hΦ
  refine F.exists_dropValue_of_arrows hP (κ := κ) (𝒜 := Q.FullSubcategory)
    (Φ := Q.ι ⋙ M ⋙ fibreHo q (addStep X))
    (G := (Q.ι ⋙ M ⋙ sheafTransport hq (forgetStep X)) ⋙ fibreHo q X)
    (Functor.whiskerLeft Q.ι (Functor.whiskerLeft M (transportArrow hq (forgetStep X))))
    (Functor.whiskerLeft Q.ι (Functor.whiskerLeft M (transportArrow hq κ)) ≫
      Functor.whiskerRight μ.hom (fibreHo q X)) (Functor.whiskerLeft Q.ι π) (fun A => hτ _ _)
        (fun A => ?_) (fun A => hπ _) (fun {A A'} f hf => ?_) fun N hN h => ?_
  · exact isStronglyCocartesian_comp (hτ κ _) (hiso (μ.app A)) (Category.comp_id _).symm
  · obtain ⟨g, rfl⟩ := (hm X).exists_map_eq f hf
    obtain ⟨g', rfl⟩ := (M ⋙ sheafTransport hq (forgetStep X)).map_surjective g
    exact ⟨Q.homMk g', rfl⟩
  · obtain ⟨N, rfl⟩ := (hm X).exists_obj_eq N hN
    let e := (M ⋙ sheafTransport hq (forgetStep X)).objObjPreimageIso N
    exact ⟨⟨_, h𝒬.image (hiso e.symm) h⟩, (fibreHo q X).mapIso e.symm, (hm X).isHomLift _⟩

end SatakeTheory.OperationFibre

end

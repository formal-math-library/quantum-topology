import Canon.Lemmas.MainEquivalence.Hecke.Proofs.CrystalWords
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.EmbeddedFunctors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.WordDuality
import Canon.Lemmas.MainEquivalence.StepActions.Proofs.PointActions
import Canon.Lemmas.MainEquivalence.TensorLinear.DualActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.LanglandsValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Proofs.RationalPoints

/-!
# Dual labels at a point of the curve

Let a functor on the family over the sources of a Satake map keep the colours.  The crystals on the
bundles are modules with one label at a point of the curve, on which sheaves on a classifying stack
act by the values of their colours.  Dual sheaves act by adjoint functors, and the functor carries
these to the tensor products with the values of the sheaves at the point.

## Main results

* `SatakeTheory.MainEquivalence.exists_dualPointActions`: dual colours act by adjoint functors.
* `SatakeTheory.MainEquivalence.PointWords.exists_adjointAction`: the same for dual labels of words.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory DerivedGeometry InfinityCat
  LanglandsStatement SSet ClassicalLanglands LanglandsTheory LanglandsSpectral
  DerivedGeometry.Prestack SatakeTheory.ModuleFibre LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  Opposite _root_.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels)
open MainEquivalence.LabelWord (valueAdjunction exactValue)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Pairings under two functors. -/
private theorem eqToHom_comp_mapPairing {𝒜 𝒞 𝒟 : Type*} [Category* 𝒜] [MonoidalCategory 𝒜]
    [Category* 𝒞] [MonoidalCategory 𝒞] [Category* 𝒟] [MonoidalCategory 𝒟] (F : 𝒜 ⥤ 𝒞) [F.Monoidal]
    (G : 𝒞 ⥤ 𝒟) [G.Monoidal] {a a' : 𝒜} {c c' : 𝒞} {d d' : 𝒟} {h : c = F.obj a} {h' : c' = F.obj a'}
    {g : d = G.obj c} {g' : d' = G.obj c'} {m : a ⊗ a' ⟶ 𝟙_ 𝒜} {n : c ⊗ c' ⟶ 𝟙_ 𝒞}
    {r : d ⊗ d' ⟶ 𝟙_ 𝒟} (hm : (eqToHom h ⊗ₘ eqToHom h') ≫ mapPairing F m = n)
    (hn : (eqToHom g ⊗ₘ eqToHom g') ≫ mapPairing G n = r) :
    (eqToHom (g.trans (congrArg G.obj h)) ⊗ₘ eqToHom (g'.trans (congrArg G.obj h'))) ≫
      mapPairing (F ⋙ G) m = r := by
  subst h h' g g' hm hn
  simp [mapPairing_comp]

section Pullback

variable {k : Type u} [Field k] [CharZero k] {Y Y' Y'' B : Prestack k} {g : Y ⟶ Y'} {g' : Y' ⟶ Y''}
  {v : Y'' ⟶ B} {p : Y ⟶ B} (h : g ≫ g' ≫ v = p)

include h

/-- Pullback along a composite of three maps. -/
theorem colourPullback_obj_of_comp_comp (C : sheafColours B) : (colourPullback p).obj C =
    (colourPullback g' ⋙ colourPullback g).obj ((colourPullback v).obj C) :=
  (colourPullback_obj_of_comp h C).trans
    (congrArg (colourPullback g).obj (colourPullback_obj_of_comp rfl C))

/-- Pullback along a composite of three maps keeps pairings. -/
theorem colourPullback_comp_comp_mapPairing {C C' : sheafColours B} (e : C ⊗ C' ⟶ 𝟙_ _) :
    (eqToHom (colourPullback_obj_of_comp_comp h C) ⊗ₘ
      eqToHom (colourPullback_obj_of_comp_comp h C')) ≫
      mapPairing (colourPullback g' ⋙ colourPullback g) (mapPairing (colourPullback v) e) =
      mapPairing (colourPullback p) e :=
  eqToHom_comp_mapPairing (colourPullback g') (colourPullback g)
    (eqToHom_mapPairing (rfl : g' ≫ v = _) e) (eqToHom_mapPairing h e)

end Pullback

/-- The value at the only point of a tuple. -/
theorem atPoint_entryValue {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {B : Prestack k} {x : point k ⟶ schemeDeRham X} {z : point k ⟶ tuplesDeRham X (Labels.{u} 0)}
    (hz : ∀ j, z ≫ Tori.entryPoint X j = x) : atPoint (localSystems X B) z ≫
      restrictToTuple X B (Labels.{u} 0) ≫ Tori.entryValue X B ⟨0⟩ = evaluationAt x B :=
  (atPoint_restrictToTuple_entryValue B z _).trans (congrArg (evaluationAt · B) (hz _))

section Colours

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} {hS : IsSatakeMap P Pd η S}
  [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
  {F : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory ⥤
    ((truncation 2).obj (spectralFamily X BG)).HomotopyCategory}
  (hF : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG)) F)
  {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {𝒦 : Type*} [Category* 𝒦]
  {I : 𝒦 ⥤ HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))} [I.Full] [I.Faithful]
  {S₁ : 𝒦 ⥤ ColoursQCoh hm (localSystemsWithTuples X BG (Labels.{u} 0))}
  {i : (I ⋙ labelledModules hS.1 hG 1) ⋙ F ≅ S₁ ⋙ (spectralReading x₀ BG hm).module 1}
  (hi : ∀ a, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (i.hom.app a))
  {V V' : ColoursQCoh hm (spreadPrestack X BG (Labels.{u} 0))} [ExactPairing V' V] {W' : 𝒦 ⥤ 𝒦}
  (v : ColourValues (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    ((Functor.const 𝒦).map (actAt.{u} (id : Fin 1 → Fin 1) id))
    ((Functor.const 𝒦).obj (((representationReading X BG hm).colour 0).obj V'))
    (I ⋙ labelledModules hS.1 hG 1) (W' ⋙ I ⋙ labelledModules hS.1 hG 1))
  (hv : ∀ Q, ∃ W₁ : 𝒦 ⥤ 𝒦, Nonempty (ColourValues (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    ((Functor.const 𝒦).map (actAt.{u} (id : Fin 1 → Fin 1) id))
    ((Functor.const 𝒦).obj (((representationReading X BG hm).colour 0).obj Q))
    (I ⋙ labelledModules hS.1 hG 1) (W₁ ⋙ I ⋙ labelledModules hS.1 hG 1)))
  {𝒮 : Type*} [Category* 𝒮] [MonoidalCategory 𝒮]
  {ρ : ColoursQCoh hm (localSystemsWithTuples X BG (Labels.{u} 0)) ⥤ 𝒮} [ρ.Monoidal]
  {S' : 𝒦 ⥤ 𝒮} (γ : S' ≅ S₁ ⋙ ρ) {C C' : 𝒮} [ExactPairing C' C]
  {e : C = (systemRestrict hm X BG 0 ⋙ ρ).obj V} {e' : C' = (systemRestrict hm X BG 0 ⋙ ρ).obj V'}
  (he : (eqToHom e ⊗ₘ eqToHom e') ≫ mapPairing (systemRestrict hm X BG 0 ⋙ ρ) (ε_ V' V) = ε_ C' C)
  {G : 𝒮 ⥤ 𝒦} (adj : G ⊣ S')

include hH hS hv γ he

/-- **Dual colours act by adjoint functors** at a point, compatibly with the functor `S'`. -/
theorem exists_dualPointActions :
    ∃ (W : 𝒦 ⥤ 𝒦) (adjW : W ⊣ W') (w : W ⋙ S' ≅ S' ⋙ tensorLeft C)
      (w' : W' ⋙ S' ≅ S' ⋙ tensorLeft C') (s : tensorLeft C ⋙ G ≅ G ⋙ W),
      (∀ Z, C ◁ adj.unit.app Z ≫ w.inv.app _ = adj.unit.app _ ≫ S'.map (s.hom.app Z)) ∧
      (∀ {Y T} (g : W.obj Y ⟶ T), S'.map (adjW.homEquiv _ _ g) =
        (tensorLeftAdjunction C' C).homEquiv _ _ (w.inv.app Y ≫ S'.map g) ≫ w'.inv.app T) ∧
      hF.IsLabelValue hi v γ e' w' := by
  choose W₁ v₁ using hv
  obtain ⟨g, hg⟩ : ∃ g : ∀ Q, Σ W₁ : 𝒦 ⥤ 𝒦,
      ColourValues (indexFunctor (representationFamily.proj X BG))
        (indexFunctor (plainProj (satakeFamily.proj hχ S)))
        (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
        ((Functor.const 𝒦).map (actAt.{u} (id : Fin 1 → Fin 1) id))
        ((Functor.const 𝒦).obj (((representationReading X BG hm).colour 0).obj Q))
        (I ⋙ labelledModules hS.1 hG 1) (W₁ ⋙ I ⋙ labelledModules hS.1 hG 1),
      g V' = ⟨W', v⟩ := by
    classical
    exact ⟨Function.update (fun Q => ⟨_, (v₁ Q).some⟩) _ ⟨W', v⟩, Function.update_self ..⟩
  generalize hq : g V' = q at hg
  obtain rfl : q.1 = W' := congrArg Sigma.fst hg
  obtain rfl : q.2 = v := eq_of_heq (Sigma.mk.inj hg).2
  subst hq
  obtain ⟨w, hw, hw'⟩ := exists_isLinearOver_pointModules (hS := hS) hH hF hi (fun Q => (g Q).2) ρ γ
  obtain ⟨adjW, w₁, w', s, hs, hσ, h'⟩ := hw.exists_dualActions adj (eqToIso e) (eqToIso e') he
  refine ⟨_, adjW, w₁, w', s, hs, hσ, fun a => ?_⟩
  have h := hw' V' a
  rw [eqToHom_refl, id_tensorHom] at h
  rw [MonoidalCategory.tensorHom_def, Category.assoc, h, h', Category.assoc]
  rfl

end Colours

section Labels

attribute [local instance] quasicategory_dgAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ} {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {η : classifyingPoints k Hd ⟶ BG.obj} {hS : IsSatakeMap P Pd η S}
  {F : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory ⥤
    ((truncation 2).obj (spectralFamily X BG)).HomotopyCategory}
  (hF : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG)) F)
  -- words
  {x : point k ⟶ schemeDeRham X} {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱]
  {V : 𝒱 ⥤ sheafColours BG} [V.Monoidal] {V' : 𝒱ᵒᵖ ⥤ sheafColours BG} [V'.Monoidal]
  (h : DualPairing V V') {U : 𝒱} {W' : HoHalfTwisted L ⥤ HoHalfTwisted L}
  (A : PointWords hS.1 hG x V' U W')
  -- the functor
  {F : ((truncation 2).obj (plainPart (satakeFamily.proj hχ S))).HomotopyCategory ⥤
    ((truncation 2).obj (spectralFamily X BG)).HomotopyCategory}
  (hF : ColouredFunctor (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (plainProj (satakeFamily.proj hχ S)))
    (mapHo (pullback.fst _ _ ≫ pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S))
    (indexFunctor (spectralFamily.proj X BG)) (mapHo (spectralFamily.keepColours X BG)) F)
  {x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {S₁ : HoHalfTwisted L ⥤ sheafColours (localSystemsWithTuples X BG (Labels.{u} 0))}
  {i : (A.embedding.functor ⋙ labelledModules hS.1 hG 1) ⋙ F ≅
    S₁ ⋙ (spectralReading x₀ BG (isCoCartesianFamily_moduleFamilyProj k)).module 1}
  (hi : ∀ a, (indexFunctor (spectralFamily.proj X BG)).IsHomLift
    (𝟙 (HeckeActionOperad.moduleObject.{u + 1} 1)) (i.hom.app a))
  {S' : HoHalfTwisted L ⥤ sheafColours (localSystems X BG)}
  (γ : S' ≅ S₁ ⋙ colourPullback (atPoint (localSystems X BG) A.tuple))

include hH in
/-- **Dual labels act by adjoint functors** on crystals, compatibly with the functor `S'`. -/
theorem PointWords.exists_adjointAction {e : sheafColours (localSystems X BG) ⥤ HoHalfTwisted L}
    (adj : e ⊣ S') :
    ∃ (W : HoHalfTwisted L ⥤ HoHalfTwisted L) (adjW : W ⊣ W')
      (w : W ⋙ S' ≅ S' ⋙ tensorLeft ((colourPullback (evaluationAt x BG)).obj (V.obj U)))
      (w' : W' ⋙ S' ≅ S' ⋙ tensorLeft ((colourPullback (evaluationAt x BG)).obj (V'.obj (op U))))
      (s : tensorLeft ((colourPullback (evaluationAt x BG)).obj (V.obj U)) ⋙ e ≅ e ⋙ W),
      (∀ Z, _ ◁ adj.unit.app Z ≫ w.inv.app _ = adj.unit.app _ ≫ S'.map (s.hom.app Z)) ∧
      (∀ {Y T : HoHalfTwisted L} (g : W.obj Y ⟶ T), S'.map (adjW.homEquiv _ _ g) =
        (valueAdjunction x h U).homEquiv _ _ (w.inv.app Y ≫ S'.map g) ≫ w'.inv.app T) ∧
      hF.IsLabelValue hi A.words.labelValues γ
        (colourPullback_obj_of_comp_comp (atPoint_entryValue A.tuple_comp) (V'.obj (op U))) w' := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨b, hb⟩ := exists_isColourValue hS.1 hG hL hA 0
  obtain ⟨p, hp⟩ := exists_withConstant_tuplePart A.tuple
  obtain ⟨_, _⟩ := A.embedding.full_faithful (hp _)
  let _ := h.exact U
  let E := colourPullback (Tori.entryValue X BG (⟨0⟩ : Labels.{u} 0))
  let Q : sheafColours (spreadPrestack X BG (Labels.{u} 0)) := E.obj (V.obj U)
  let Q' : sheafColours (spreadPrestack X BG (Labels.{u} 0)) := LabelWord.pointValue V' U
  let _ : ExactPairing Q' Q := Functor.Monoidal.mapExactPairing E (V'.obj (op U)) (V.obj U)
  let _ := exactValue x h U
  exact exists_dualPointActions (hS := hS) hH hF hi (V := Q) (V' := Q') A.words.labelValues
    (fun Q => by
      obtain ⟨O, hO⟩ := exists_obj_hoObj_eq (hm := isCoCartesianFamily_moduleFamilyProj k) Q
      obtain ⟨a, ha⟩ := exists_isSheafAction hS.1 hG hL hA O
      obtain ⟨i₀⟩ := A.embedding.nonempty_action_iso (hS := hS) hH hb (hp _) ha
      obtain ⟨e₀, he⟩ := exists_labelColour O (eqToIso hO)
      exact ⟨_, exists_pointValues hH ha i₀ e₀ he⟩) γ
    (colourPullback_comp_comp_mapPairing (atPoint_entryValue (B := BG) A.tuple_comp)
      (ε_ (V'.obj (op U)) (V.obj U))) adj

end Labels

end SatakeTheory.MainEquivalence

end

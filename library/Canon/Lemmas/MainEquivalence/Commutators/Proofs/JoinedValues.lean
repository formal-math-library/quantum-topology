import Canon.Lemmas.MainEquivalence.Commutators.Proofs.HeckeCommutators
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.JoinActions
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourProducts

/-!
# Values of joined maps of Hecke colours

Sheaves act on the maps of Hecke colours: a sheaf is joined before the map.  On half-twisted
crystals, a fixed colour that acts first and then a map of colours act in turn.  So the joined map
acts on a crystal as the given map acts on the value of the sheaf.

## Main results

* `SatakeTheory.MainEquivalence.exists_eq_comp_map_colourProduct`: joined maps are products of a fixed
  colour and the given map.
* `SatakeTheory.MainEquivalence.exists_hoHeckeValue_act_eq`: **the values of joined maps.**
-/

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Simplicial SSet
  DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsSpectral
  LanglandsTheory ClassicalLanglands SatakeTheory.ModuleFibre SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

attribute [local instance] quasicategory_dgAlgebra

private theorem exists_eq_comp_of_conj {C D : Type*} [Category* C] [Category* D] (N : C ⥤ D)
    [N.Full] [N.Faithful] {u k o o' : C} {a b c c' d' : D} {i : N.obj u ≅ a} {j : N.obj k ≅ b}
    {κ : u ⟶ k} {f : a ⟶ c} {g : c ⟶ b} (h : i.inv ≫ N.map κ ≫ j.hom = f ≫ g) (I : c' ≅ c)
    (I' : d' ≅ b) {p : c' ≅ N.obj o} {q : N.obj o' ≅ d'} {d : o ⟶ o'}
    (e : I.hom ≫ g ≫ I'.inv = p.hom ≫ N.map d ≫ q.hom) :
    ∃ (x : u ⟶ o) (t : o' ≅ k), κ = x ≫ d ≫ t.hom := by
  have e' : g = I.inv ≫ p.hom ≫ N.map d ≫ q.hom ≫ I'.hom := by
    simpa using congrArg (I.inv ≫ · ≫ I'.hom) e
  have h' : N.map κ = i.hom ≫ f ≫ g ≫ j.inv := by
    simpa using congrArg (i.hom ≫ · ≫ j.inv) h
  exact ⟨N.preimage (i.hom ≫ f ≫ I.inv ≫ p.hom), N.preimageIso (q ≪≫ I' ≪≫ j.symm),
    N.map_injective (by simp [h', e'])⟩

private theorem exists_app_eq {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] {P : A ⥤ A} {Q : A ⥤ B ⥤ D} {E : A ⥤ C ⥤ D} {v : B ⥤ C}
    (w : P ⋙ Q ≅ E ⋙ (Functor.whiskeringLeft _ _ _).obj v) {u k c c' : A} (r : c ⟶ c')
    (g : u ⟶ P.obj c) (t : P.obj c' ≅ k) (y : B) :
    ∃ (x : (Q.obj u).obj y ⟶ (E.obj c).obj (v.obj y))
      (e : (E.obj c').obj (v.obj y) ≅ (Q.obj k).obj y),
      (Q.map (g ≫ P.map r ≫ t.hom)).app y = x ≫ (E.map r).app (v.obj y) ≫ e.hom := by
  refine ⟨(Q.map g).app y ≫ (w.hom.app c).app y,
    ((w.app c').app y).symm ≪≫ (Q.mapIso t).app y, ?_⟩
  have e := congr_app (w.hom.naturality r) y
  dsimp at e ⊢
  simp [← reassoc_of% e]

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H)
  (hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S)
  (hΦ : KeepsOperations (indexFunctor (representationFamily.proj X BG))
    (indexFunctor (automorphicFamily.proj k H X)) (mapHo S))
  (hP : HasTuples (indexFunctor (representationFamily.proj X BG)))
  (hQ : HasTuples (indexFunctor (automorphicFamily.proj k H X)))
  {h : AreJointlySurjective (id : Fin 1 → Fin 1) id}
  {V A A' A₀ : sheafColours (spreadPrestack X BG (Labels.{u} 0))}
  {U K C C' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} 0)))}
  {i : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj U ≅ A₀}
  {j : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj K ≅ V ⊗ A'}
  {c : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C ≅ A}
  {c' : (toSheafColours (spreadPrestack X BG (Labels.{u} 0))).obj C' ≅ A'}
  {κ : (hoSatake hG hS 0).obj U ⟶ (hoSatake hG hS 0).obj K}
  {r : (hoSatake hG hS 0).obj C ⟶ (hoSatake hG hS 0).obj C'}
  {f : (colourImage (spreadReading X BG) hΦ 0).obj A₀ ⟶
    (colourImage (spreadReading X BG) hΦ 0).obj (V ⊗ A)}

/-- **A map with a sheaf joined before it** is the product of a fixed colour and the map. -/
theorem exists_eq_comp_map_colourProduct (hκ : hoSatakeHom hG hS hΦ i j κ =
      f ≫ (joinAction hΦ h hP hQ).act V (hoSatakeHom hG hS hΦ c c' r)) :
    ∃ (v : (heckeColours k H X 0) _⦋0⦌) (D : heckeColours k H X 0 ⟶ heckeColours k H X 0)
      (_ : IsColourProduct id id (SSet.const v) (𝟙 _) D)
      (g : (hoSatake hG hS 0).obj U ⟶ (StableHomotopy.map _
        (isStableCategory_fibre_automorphicFamily hG _) D).obj ((hoSatake hG hS 0).obj C))
      (t : (StableHomotopy.map _ (isStableCategory_fibre_automorphicFamily hG _) D).obj
        ((hoSatake hG hS 0).obj C') ≅ (hoSatake hG hS 0).obj K),
      κ = g ≫ (StableHomotopy.map _
        (isStableCategory_fibre_automorphicFamily hG _) D).map r ≫ t.hom := by
  have hR := isCoCartesianFibration_automorphicFamily X hG
  let v : (heckeColours k H X 0) _⦋0⦌ :=
    ⟨((mapHo S).obj (((spreadReading X BG).colour 0).obj V)).as.as,
      mem_fibre_of_obj_eq ((colourImage (spreadReading X BG) hΦ 0).obj V).2⟩
  obtain ⟨D, hD⟩ := exists_isColourProduct hG hR h (SSet.const v) (𝟙 (heckeColours k H X 0))
  obtain ⟨F, hF⟩ := hD.exists_joins_first hR.1 hQ h
  obtain ⟨E⟩ := SheafPair.nonempty (spreadReading X BG) hP A V
  obtain ⟨E'⟩ := SheafPair.nonempty (spreadReading X BG) hP A' V
  obtain ⟨p, q, e⟩ := (isActed_act hP hQ V (hoSatakeHom hG hS hΦ c c' r) E E').exists_eq_comp hQ
    (hF r) (heckeImageIso hG hS hΦ c) (heckeImageIso hG hS hΦ c')
      ((Iso.eq_inv_comp _).1 (Iso.homCongr_apply _ _ _)).symm
  exact ⟨v, D, hD, exists_eq_comp_of_conj (hoToFiber X hG 0) hκ
    ((colourImage (spreadReading X BG) hΦ 0).mapIso (relabelIdTensor V A))
    ((colourImage (spreadReading X BG) hΦ 0).mapIso (relabelIdTensor V A')) e⟩

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio χ} {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
  {a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
  {b : heckeColours k H X 0 ⊗ (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))}
  (hb : ModuleFibre.IsAction χ hχ (id : Fin 1 → Fin 1) (fst _ _)
    ((snd _ _ ≫ labelPullback L (id : Fin 1 → Fin 1)) ≫ crystalsToFibre hC 1)
      (b ≫ crystalsToFibre hC 1))

include ha₀ hb in
/-- **The values of joined maps**: a map of Hecke colours with a sheaf `V` joined before it acts on
a crystal as the map acts on the value of `V`. -/
theorem exists_hoHeckeValue_act_eq (hκ : hoSatakeHom hG hS hΦ i j κ =
      f ≫ (joinAction hΦ h hP hQ).act V (hoSatakeHom hG hS hΦ c c' r)) (y : HoHalfTwisted L) :
    ∃ (M : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)))
      (g : ((hoHeckeValue hG a₀).obj ((hoSatake hG hS 0).obj U)).obj y ⟶
        ((StableHomotopy.map₂ _ _ _ b).obj ((hoSatake hG hS 0).obj C)).obj M)
      (e : ((StableHomotopy.map₂ (isStableCategory_fibre_automorphicFamily (X := X) hG _)
          (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwistedProd L _) b).obj
            ((hoSatake hG hS 0).obj C')).obj M ≅
        ((hoHeckeValue hG a₀).obj ((hoSatake hG hS 0).obj K)).obj y),
      ((hoHeckeValue hG a₀).map κ).app y =
        g ≫ ((StableHomotopy.map₂ _ _ _ b).map r).app M ≫ e.hom := by
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hL := (leftFibrations_chains (X := X) hG).1
  have hK := isStableCategory_fibre_automorphicFamily (X := X) hG (nerveEquiv.symm (wholeObj.{u} 0))
  have hT := isStableCategory_halfTwisted L
  have hM := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))
  obtain ⟨v, D, hD, g, t, rfl⟩ := exists_eq_comp_map_colourProduct hG hS hΦ hP hQ hκ
  obtain ⟨v', hv'⟩ := exists_crystalAction hC hL hA id (SSet.const v) (halfTwistedFst L _)
  obtain ⟨w⟩ := StableHomotopy.nonempty_map₂_iso (hA := hK) (hC := hT) (hD := hM)
    (ha₀.whiskerRight_colourProduct hC hL hA hb hv' hD)
  exact ⟨_, exists_app_eq (eqToIso (StableHomotopy.map₂_whiskerRight (hA := hK) a₀ D).symm ≪≫ w ≪≫
    eqToIso (StableHomotopy.map₂_whiskerLeft (hC := hM) b v')) r g t y⟩

end SatakeTheory.MainEquivalence

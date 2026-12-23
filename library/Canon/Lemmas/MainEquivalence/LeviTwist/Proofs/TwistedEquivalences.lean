import Canon.Lemmas.MainEquivalence.Contraction.Proofs.SmallerParts
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.HalfTwistedEquivalences
import Canon.Lemmas.MainEquivalence.LeviTwist.Proofs.RootCoefficients
import Canon.Lemmas.MainEquivalence.LeviTwist.RootEquivalence
import Canon.Lemmas.MainEquivalence.LeviTwist.TwistedImages

/-!
# Half-twisted crystals and lines that differ by a square

Half-twisted crystals have inverse images with respect to the inverse image of the line, and with
respect to lines that differ from it by a square.  Both are the same up to an equivalence.

## Main results

* `MainEquivalence.isEquivalence_halfTwistedAlong`: equivalences of prestacks.
* `MainEquivalence.exists_isEquivalence_comp_pullHalfTwisted`: inverse images in two steps.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsStatement SatakeTheory SatakeTheory.MainEquivalence
open MainEquivalence.LeviTwist

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Two functors agree if their composites with a fully faithful functor do, which are composed of
other functors. -/
theorem nonempty_iso_of_comp_fullyFaithful {A B C D A' B' C' D' E G : Type*} [Category* A]
    [Category* B] [Category* C] [Category* D] [Category* A'] [Category* B'] [Category* C']
    [Category* D'] [Category* E] [Category* G] {a : A ⥤ B} {b : B ⥤ D} {c : A ⥤ C}
    {d : C ⥤ D} {α : A ⥤ A'} {β : B ⥤ B'} {γ : C ⥤ C'} {δ : D ⥤ D'} [δ.Full] [δ.Faithful]
    {p : A' ⥤ E} {r : E ⥤ B'} {s : B' ⥤ D'} {p' : A' ⥤ C'} {r' : C' ⥤ G} {s' : G ⥤ D'}
    {m : E ⥤ G} {n : A' ⥤ G} (ha : a ⋙ β = α ⋙ p ⋙ r) (hb : b ⋙ δ = β ⋙ s)
    (hc : c ⋙ γ = α ⋙ p') (hd : d ⋙ δ = γ ⋙ r' ⋙ s') (i : r ⋙ s ≅ m ⋙ s') (j : p ⋙ m ≅ n)
    (j' : p' ⋙ r' ≅ n) : Nonempty (a ⋙ b ≅ c ⋙ d) :=
  ⟨((Functor.FullyFaithful.ofFullyFaithful δ).whiskeringRight A).preimageIso <|
    Functor.isoWhiskerLeft a (eqToIso hb) ≪≫ Functor.isoWhiskerRight (eqToIso ha) s ≪≫
      Functor.isoWhiskerLeft (α ⋙ p) i ≪≫
        Functor.isoWhiskerLeft α (Functor.isoWhiskerRight (j ≪≫ j'.symm) s') ≪≫
          Functor.isoWhiskerRight (eqToIso hc.symm) (r' ⋙ s') ≪≫
            Functor.isoWhiskerLeft c (eqToIso hd.symm)⟩

/-- Crystals on a gerbe of square roots are half-twisted if their pullback is, and pullback sees
their endomorphisms. -/
theorem essImage_ofHalfTwisted_of_negHom {X Y : ClassicalPrestack k} {L : StackLine X}
    {M : StackLine Y}
    {Φ : (squareRootGerbe M).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
    (hΦ : ∀ P, Φ.map (negHom P) = negHom (Φ.obj P))
    {A : StableHomotopy (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham)}
    (hA : Function.Injective ((pullbackCrystals Φ).map : (A ⟶ A) → _))
    (h : (ofHalfTwisted M).essImage ((pullbackCrystals Φ).obj A)) :
    (ofHalfTwisted L).essImage A := by
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  have := (Prestack.isStableCategory_qcoh (squareRootGerbe M).deRham).quasicategory
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals Φ
  obtain ⟨W, ⟨i⟩⟩ := h
  let s := crystalAction (squareRootGerbe M) (gerbeCentre M)
  have hW : s.app ((ofHalfTwisted M).obj W) = -𝟙 _ :=
    (mem_halfTwisted_iff_eq_neg M ((ofHalfTwisted M).obj W)).1 W.as.as.2
  have hs : s.app ((pullbackCrystals Φ).obj A) = -𝟙 _ := by
    rw [← cancel_epi i.hom]
    refine (s.naturality i.hom).trans ?_
    rw [hW]
    simp
  refine ⟨SSet.hoObj ⟨A.as.as, (mem_halfTwisted_iff_eq_neg L A).2 (hA ?_)⟩, ⟨Iso.refl _⟩⟩
  refine (LanglandsTheory.sheafPullback_map_hoCentre_app Φ (gerbeCentre M)
      (gerbeCentre L) hΦ A).trans (hs.trans ?_)
  rw [CategoryTheory.Functor.map_neg, CategoryTheory.Functor.map_id]

variable {X Y Z : ClassicalPrestack k} {L : StackLine X} {N R : StackLine Y}

/-- **Half-twisted crystals on equivalent prestacks** agree also if the lines differ by a square. -/
theorem isEquivalence_halfTwistedAlong {J : Y.toBasedCategory ⥤ᵇ X.toBasedCategory}
    (hJ : IsPointEquivalence J) (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J)) :
    (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
      (halfTwistedAlong J ε)).IsEquivalence := by
  let P := pullbackCrystals (rootTwistAlong J ε)
  have : P.IsEquivalence := Tori.isEquivalence_hoPullback
    ((isPointEquivalence_rootTwist N R).comp
      (isPointEquivalence_squareRootGerbeMap hJ ε)).isPointwiseEquivalence
  let Q := StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
    (halfTwistedAlong J ε)
  have h : Q ⋙ ofHalfTwisted N = ofHalfTwisted L ⋙ P := map_halfTwistedAlong_comp J ε
  have : Q.Faithful := .of_comp_eq h
  have : Q.Full := .of_comp_faithful_iso (eqToIso h)
  refine { essSurj := ⟨fun W => ?_⟩ }
  let i := P.objObjPreimageIso ((ofHalfTwisted N).obj W)
  obtain ⟨S, ⟨j⟩⟩ := essImage_ofHalfTwisted_of_negHom (rootTwistAlong_map_negHom J ε)
    P.map_injective ⟨W, ⟨i.symm⟩⟩
  exact ⟨S, ⟨(ofHalfTwisted N).preimageIso (eqToIso (Functor.congr_obj h S) ≪≫ P.mapIso j ≪≫ i)⟩⟩

/-- **Half-twisted crystals and lines that differ by a square**: their further inverse images differ
by an equivalence. -/
theorem exists_isEquivalence_comp_pullHalfTwisted (J : Y.toBasedCategory ⥤ᵇ X.toBasedCategory)
    (ε : StackLine.Iso (N.tensor (R.tensor R)) (L.pullback J))
    (F : Z.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ∃ Q, Q.IsEquivalence ∧ Nonempty
      (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_halfTwisted N)
          (halfTwistedAlong J ε) ⋙ pullHalfTwisted F (.refl (N.pullback F)) ≅
        pullHalfTwisted (F.comp J) (.refl (L.pullback (F.comp J))) ⋙ Q) := by
  let e₁ := (pullbackTwistIso N R F).trans ((ε.pullback F).trans (L.pullbackCompIso F J))
  let e₂ := e₁.trans (StackLine.pullbackIdIso _).symm
  have hid : IsPointEquivalence (BasedFunctor.id Z.toBasedCategory) :=
    ⟨fun _ _ => Function.bijective_id, fun y => ⟨y, 𝟙 y, IsHomLift.id rfl⟩⟩
  refine ⟨_, isEquivalence_halfTwistedAlong hid e₂, ?_⟩
  obtain ⟨i₁⟩ := nonempty_pullbackCrystals_comp_iso ε (pullbackTwistIso N R F) e₁ fun _ _ => rfl
  obtain ⟨i₂⟩ := nonempty_pullbackCrystals_comp_iso (F := F.comp J) (.refl _) e₂ e₁ fun _ _ => rfl
  obtain ⟨i₃⟩ : Nonempty (pullbackCrystals (rootTwist N R) ⋙
      pullbackCrystals (squareRootGerbeMap F (.refl (N.pullback F))) ≅
        pullbackCrystals (squareRootGerbeMap F (pullbackTwistIso N R F)) ⋙
          pullbackCrystals (rootTwist (N.pullback F) (R.pullback F))) := by
    have := (Prestack.isStableCategory_qcoh (squareRootGerbe (N.pullback F)).deRham).quasicategory
    rw [pullbackCrystals_comp rfl, pullbackCrystals_comp rfl]
    exact StableHomotopy.nonempty_iso
      (LanglandsTheory.areNaturallyEquivalent_underlyingPullback_deRhamMap (twistedImage F)).symm
  have h₁ : _ = ofHalfTwisted L ⋙ pullbackCrystals (squareRootGerbeMap J ε) ⋙
      pullbackCrystals (rootTwist N R) :=
    (map_halfTwistedAlong_comp J ε).trans (congrArg (ofHalfTwisted L ⋙ ·)
      (pullbackCrystals_comp (F := rootTwist N R) (G := squareRootGerbeMap J ε) rfl).symm)
  have h₂ : _ = ofHalfTwisted _ ⋙ pullbackCrystals (squareRootGerbeMap (.id _) e₂) ⋙
      pullbackCrystals (rootTwist (N.pullback F) (R.pullback F)) :=
    (map_halfTwistedAlong_comp (.id _) e₂).trans (congrArg (ofHalfTwisted _ ⋙ ·)
      (pullbackCrystals_comp (F := rootTwist _ _) (G := squareRootGerbeMap (.id _) e₂) rfl).symm)
  exact nonempty_iso_of_comp_fullyFaithful h₁ (pullHalfTwisted_comp_ofHalfTwisted F (.refl _))
    (pullHalfTwisted_comp_ofHalfTwisted (F.comp J) (.refl _)) h₂ i₃ i₁ i₂

end MainEquivalence

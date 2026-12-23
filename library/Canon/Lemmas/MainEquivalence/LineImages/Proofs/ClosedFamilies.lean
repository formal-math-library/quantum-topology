import Canon.Lemmas.MainEquivalence.LineImages.Proofs.ImageOrder

/-!
# Direct images of sheaves on a closed subfamily

Let a family of affine spaces be a closed part of another one over the same base.  A sheaf of
crystals on the large family that vanishes off the small one has the same direct image on the base
as its restriction to the small one.  We write the sheaf as a direct image from the graph of the
inclusion, which is a section over the small family, and change the order of the lines.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_towerImage_closed`: the direct images.
-/

noncomputable section

universe u

open CategoryTheory LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open LanglandsTheory.Kashiwara (CutOut mem_avoiding_iff)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k}

/-- Objects carried by a part are those that come from it. -/
theorem _root_.SatakeTheory.OneLabel.IsEquivalenceOnto.nonempty_comp_iso {P Y B D : Type*}
    [Category* P] [Category* Y] [Category* B] [Category* D] {z : P ⥤ Y} {A : ObjectProperty P}
    (hz : IsEquivalenceOnto z A ⊤) {W : Y ⥤ P} (hW : ∀ K, A (W.obj K)) (e : W ⋙ z ≅ 𝟭 Y)
    {R : P ⥤ B} {R' : Y ⥤ B} (p : W ⋙ R ≅ R') {M : D ⥤ P} (hM : ∀ F, A (M.obj F)) :
    Nonempty (M ⋙ R ≅ (M ⋙ z) ⋙ R') := by
  obtain ⟨q, -⟩ := hz.existsUnique_isoWhiskerRight (F := M) (F' := (M ⋙ z) ⋙ W) hM (fun _ => hW _)
    (Functor.isoWhiskerLeft (M ⋙ z) e).symm
  exact ⟨Functor.isoWhiskerRight q R ≪≫ Functor.isoWhiskerLeft (M ⋙ z) p⟩

variable {r n : ℕ} {i : (affineTower X r).toBasedCategory ⥤ᵇ (affineTower X n).toBasedCategory}
  (hi : i.comp (affineTowerProj X n) = affineTowerProj X r)
  (hff : ∀ a b, IsReduced ((affineTower X r).p.obj b) → Function.Bijective (i.map : (a ⟶ b) → _))

include hi hff

/-- Direct images along the inclusion of a subfamily. -/
theorem exists_subfamilyImage :
    ∃ W : sheafColours (affineTower X r).deRham ⥤ sheafColours (affineTower X n).deRham,
      (∀ K, vanishesOff i (W.obj K)) ∧ Nonempty (W ⋙ colourPullback (deRhamMap i) ≅ 𝟭 _) ∧
        Nonempty (W ⋙ towerImage X n ≅ towerImage X r) := by
  obtain ⟨l, l', h₁, h₂, h₃, ⟨u⟩⟩ := exists_towerImage_iso X r n
  obtain ⟨σ, g₁, g₂⟩ := exists_lift_of_isPullback
    (isPullback_affineTowerMap (affineTowerProj X r) n) (u := i) (v := BasedFunctor.id _) hi
  obtain ⟨S, hS, ⟨e⟩⟩ := (isEquivalenceOnto_of_closed (cutOut_section g₂) (coversLocus_values σ)
    fun a b _ => bijective_section_map g₂ a b).exists_lift (C := 𝟭 _) fun _ => trivial
  have hs : (σ.comp l').comp (affineTowerProj _ r) = i := (congrArg σ.comp h₃).trans g₁
  have hT (K) : vanishesOff (σ.comp l') ((S ⋙ colourPullback (deRhamMap l)).obj K) :=
    vanishesOff_pullback (σ := σ) (σ' := σ.comp l') (h := l)
      (fun w y _ g => ⟨w, ⟨l'.map g ≫ eqToHom (congrArg (fun F => F.obj y) h₁)⟩⟩) (hS K)
  have hσ : (σ.comp l').comp l = σ := congrArg σ.comp h₂
  obtain ⟨v⟩ := nonempty_graphImage_pullback hT
    (Functor.isoWhiskerLeft S (eqToIso ((colourPullback_deRhamMap_comp (σ.comp l') l).symm.trans
      (congrArg (fun ρ => colourPullback (deRhamMap ρ)) hσ))) ≪≫ e) hs hff
  obtain ⟨w⟩ := nonempty_towerImage_section g₂ hS
  exact ⟨(S ⋙ colourPullback (deRhamMap l)) ⋙ towerImage _ r, vanishesOff_graphImage hT hs, ⟨v⟩,
    ⟨Functor.isoWhiskerLeft S u ≪≫ Functor.isoWhiskerRight (w ≪≫ e) (towerImage X r)⟩⟩

/-- **Direct images of sheaves on a closed subfamily of affine spaces.** -/
theorem nonempty_towerImage_closed {S O : Set (affineTower X n).obj}
    (hcut : CutOut (affineTower X n) S O) (hcov : CoversLocus i S)
    {D : Type*} [Category* D] {M : D ⥤ sheafColours (affineTower X n).deRham}
    (hM : ∀ F, zeroColours O (M.obj F)) :
    Nonempty (M ⋙ towerImage X n ≅ (M ⋙ colourPullback (deRhamMap i)) ⋙ towerImage X r) := by
  obtain ⟨W, hW, ⟨v⟩, ⟨p⟩⟩ := exists_subfamilyImage hi hff
  refine (isEquivalenceOnto_of_closed hcut hcov hff).nonempty_comp_iso (fun K => ?_) v p hM
  refine zeroColours_of_isReduced (fun a ha hr => ?_) (hW K)
  refine (mem_avoiding_iff (V := {x | ∃ y, Nonempty (i.obj y ⟶ x)})
    fun f ⟨y, ⟨g⟩⟩ => ⟨y, ⟨g ≫ f⟩⟩).2 ?_
  rintro c f hc hn ⟨y, ⟨g⟩⟩
  obtain ⟨y, -, θ, hθ, -⟩ := CutOut.exists_hom_map_lift i g
  have e := IsHomLift.domain_eq (affineTower X n).p (𝟙 ((affineTower X n).p.obj c)) θ
  exact (hcut.mem_open_iff hr).1 ha c f hc hn (hcut.mem_of_hom θ (e.symm ▸ hc) hc
    (hcov.mem y (((i.w_obj y).symm.trans e).symm ▸ hc)))

end SatakeTheory.MainEquivalence

end

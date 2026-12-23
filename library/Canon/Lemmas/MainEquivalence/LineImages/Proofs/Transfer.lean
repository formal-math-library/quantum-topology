import Canon.Lemmas.MainEquivalence.LineImages.Graphs
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.TowerImage

/-!
# Direct images along immersed affine spaces

Let `z` be an immersion of a family of affine spaces over `B` in a prestack `X` over `B`.  Sheaves
of crystals on `X` that vanish off the values of `z` have as direct images on `B` those of their
restrictions along `z`, which are taken one affine line at a time.

## Main results

* `SatakeTheory.MainEquivalence.isZero_towerImage`: direct images of zero.
* `SatakeTheory.MainEquivalence.hasDirectImage_towerImage`: direct images of sheaves that vanish off
  an immersed affine space.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap restrictPointsι)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Kashiwara (CutOut avoiding cutOut_avoiding locusPoints locusPoints_of_hom
  mem_avoiding_iff)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {X Y B : ClassicalPrestack k}

section Zero

attribute [local instance] additiveColours monoidalPreadditive_colours additive_colourPullback

/-- Direct images of zero along lines. -/
theorem isZero_lineImage {N} (hN : IsZero N) : IsZero ((lineImage X).obj N) := by
  have := Tori.hasZeroObject_sheafColours X.deRham
  have h := isZero_zero (sheafColours X.deRham)
  obtain ⟨i⟩ := nonempty_lineImage_pullback (isLineImage_lineImage X)
  exact ((tensorRight _).map_isZero h).of_iso
    ((lineImage X).mapIso (hN.iso ((colourPullback _).map_isZero h)) ≪≫ i.app _)

end Zero

/-- Direct images of zero along affine spaces. -/
theorem isZero_towerImage {d : ℕ} {N} (hN : IsZero N) : IsZero ((towerImage X d).obj N) := by
  induction d with
  | zero => exact hN
  | succ d ih => exact ih (isZero_lineImage hN)

omit [CharZero k] in
/-- The values of a morphism cover the locus of the points that are reached. -/
theorem coversLocus_values (F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) :
    CoversLocus F {x | ∃ y, Nonempty (F.obj y ⟶ x)} :=
  coversLocus_of_forall fun _ _ => Iff.rfl

/-- **Sheaves on a cut-out locus** are those on a cover of it. -/
theorem isEquivalenceOnto_of_closed {F : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} {S O : Set X.obj}
    (h : CutOut X S O) (hF : CoversLocus F S)
    (hff : ∀ a b, IsReduced (Y.p.obj b) → Function.Bijective (F.map : (a ⟶ b) → _)) :
    IsEquivalenceOnto (colourPullback (deRhamMap F)) (zeroColours O) ⊤ := by
  have hO : avoiding X {x | Subsingleton (X.p.obj x)} = Set.univ :=
    Set.eq_univ_of_forall fun _ _ _ hc => not_subsingleton_iff_nontrivial.2 hc
  have h' : CutOut X {x | Subsingleton (X.p.obj x)} Set.univ := hO ▸ cutOut_avoiding fun a =>
    ⟨{1}, fun b φ => by
      simpa using (subsingleton_iff_zero_eq_one (M₀ := X.p.obj b)).symm.trans eq_comm⟩
  have hS (a : X.obj) (ha : IsReduced (X.p.obj a)) :
      a ∈ avoiding X {x | locusPoints S x} ↔ a ∈ O :=
    (mem_avoiding_iff locusPoints_of_hom).trans (Iff.trans (forall₃_congr fun c _ hc =>
      forall_congr' fun _ => not_congr (h.locusPoints_iff hc)) (h.mem_open_iff ha).symm)
  have e : zeroColours (avoiding X {x | locusPoints S x}) = zeroColours O := funext fun M =>
    propext ⟨zeroColours_of_isReduced fun a ha hr => (hS a hr).2 ha,
      zeroColours_of_isReduced fun a ha hr => (hS a hr).1 ha⟩
  exact e ▸ isEquivalenceOnto_colourPullback h h' locusPoints_of_hom
    (fun a ha => (h.locusPoints_iff ha).trans (and_iff_left trivial).symm)
      ((Set.inter_univ S).symm ▸ hF) hff

variable {f : X.toBasedCategory ⥤ᵇ B.toBasedCategory} {d : ℕ}
  {z : (affineTower B d).toBasedCategory ⥤ᵇ X.toBasedCategory}
  {s : (affineTower B d).toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory}
  {S : sheafColours (affineTower B d).deRham ⥤ sheafColours (affineTower X d).deRham}
  (hS : ∀ K, vanishesOff s (S.obj K))

include hS

/-- Direct images from the graph vanish off the values of the map. -/
theorem vanishesOff_graphImage (h₂ : s.comp (affineTowerProj X d) = z) (K) :
    vanishesOff z ((towerImage X d).obj (S.obj K)) := by
  let O := avoiding X {x | ∃ e, Nonempty (z.obj e ⟶ x)}
  let ι := restrictPointsι X (fun x => x ∈ O) mem_avoiding_of_hom
  let q := affineTowerProj X d
  obtain ⟨i⟩ := nonempty_towerImage_comp ι d
  have h : IsZero ((colourPullback (deRhamMap (affineTowerMap ι d))).obj (S.obj K)) := by
    refine (isZero_colourPullback_iff _).2 (zeroColours_anti ?_ (hS K))
    rintro _ ⟨y, rfl⟩ c g hc ⟨e, ⟨m⟩⟩
    have h₃ := congrArg (fun F => F.obj y) (affineTowerMap_comp_proj ι d)
    exact ((affineTowerProj _ d).obj y).2 (q.obj c) (eqToHom h₃.symm ≫ q.map g)
      ((q.w_obj c).symm ▸ hc) ⟨e, ⟨eqToHom (congrArg (fun F => F.obj e) h₂).symm ≫ q.map m⟩⟩
  have hO : O ⊆ Set.range ι.obj := fun x hx => ⟨⟨x, hx⟩, rfl⟩
  exact zeroColours_anti hO
    ((isZero_colourPullback_iff ι).1 ((isZero_towerImage h).of_iso (i.app (S.obj K))))

variable (e : S ⋙ colourPullback (deRhamMap s) ≅ 𝟭 _)

include e

/-- Restrictions to the affine space of direct images from the graph. -/
theorem nonempty_graphImage_pullback (h₂ : s.comp (affineTowerProj X d) = z)
    (hff : ∀ a b, IsReduced ((affineTower B d).p.obj b) →
      Function.Bijective (z.map : (a ⟶ b) → _)) :
    Nonempty ((S ⋙ towerImage X d) ⋙ colourPullback (deRhamMap z) ≅ 𝟭 _) := by
  obtain ⟨δ, h₃, h₄⟩ := exists_lift_of_isPullback (isPullback_affineTowerMap z d)
    (u := s) (v := BasedFunctor.id _) h₂
  obtain ⟨i⟩ := nonempty_towerImage_comp z d
  obtain ⟨j⟩ := nonempty_towerImage_section h₄
    (M := S ⋙ colourPullback (deRhamMap (affineTowerMap z d))) fun K =>
      vanishesOff_pullback (σ := s) (σ' := δ) (fun a y hy => exists_graph_hom_of_hom h₂ h₃ h₄
        (hff a _ ((affineTowerProj _ d).w_obj y ▸ hy)).2) (hS K)
  let l := eqToIso ((congrArg (fun ρ => colourPullback (deRhamMap ρ)) h₃).symm.trans
    (colourPullback_deRhamMap_comp δ (affineTowerMap z d)))
  exact ⟨Functor.isoWhiskerLeft S i ≪≫ j ≪≫ Functor.isoWhiskerLeft S l.symm ≪≫ e⟩

/-- Direct images on the base of direct images from the graph. -/
theorem nonempty_graphImage_pushforward (hf : IsUniversallyLeftAdjointable (deRhamMap f))
    (hf' : SSet.leftFibrations (pointsMap f)) (h₁ : s.comp (affineTowerMap f d) = BasedFunctor.id _)
    (hs : CutOut (affineTower X d) {x | ∃ y, Nonempty (s.obj y ⟶ x)}
      (avoiding _ {x | ∃ y, Nonempty (s.obj y ⟶ x)}))
    (hff : ∀ a b, Function.Bijective (s.map : (a ⟶ b) → _)) {F} (hF : IsPushforward f F) :
    Nonempty ((S ⋙ towerImage X d) ⋙ F ≅ towerImage B d) := by
  obtain ⟨h, h'⟩ := isUniversallyLeftAdjointable_baseChange (affineTowerMap_comp_proj f d).symm
    hf hf' (isPullback_affineTowerMap f d).flip
  obtain ⟨F', hF'⟩ := exists_isPushforward h
  obtain ⟨i⟩ := nonempty_towerImage_pushforward hf hf' hF d hF'
  obtain ⟨l⟩ := nonempty_colourPullback_deRhamMap_id (affineTower B d)
  have h₃ := ObjectProperty.HasDirectImage.of_section (A := vanishesOff s)
    (q := colourPullback (deRhamMap (affineTowerMap f d))) (z := colourPullback (deRhamMap s))
    (eqToIso ((colourPullback_deRhamMap_comp s (affineTowerMap f d)).symm.trans
      (congrArg (fun ρ => colourPullback (deRhamMap ρ)) h₁)) ≪≫ l)
    fun M hM N => bijective_colourPullback_map_of_coversLocus hs (coversLocus_values s) hff hM N
  obtain ⟨η, hη⟩ := hF'.exists_natTrans (M := S) fun _ => trivial
  obtain ⟨j⟩ := h₃.nonempty_iso hS hη
  exact ⟨Functor.isoWhiskerLeft S i ≪≫ Functor.isoWhiskerRight (j ≪≫ e) (towerImage B d)⟩

omit hS e

/-- **Direct images of sheaves that vanish off an immersed affine space** are direct images along
this affine space. -/
theorem hasDirectImage_towerImage [B.p.Faithful] {f : X.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (hf : IsUniversallyLeftAdjointable (deRhamMap f)) (hf' : SSet.leftFibrations (pointsMap f))
    {d : ℕ} {z : (affineTower B d).toBasedCategory ⥤ᵇ X.toBasedCategory}
    (hz : z.comp f = affineTowerProj B d) (hff : ∀ a b, Function.Bijective (z.map : (a ⟶ b) → _))
    (hE : IsEquivalenceOnto (colourPullback (deRhamMap z))
      (zeroColours (avoiding X {x | ∃ e, Nonempty (z.obj e ⟶ x)})) ⊤)
    (hS : CutOut (affineTower X d)
      {a | ∃ g : ((affineTowerMap f d).comp z).obj a ⟶ (affineTowerProj X d).obj a,
        X.p.IsHomLift (𝟙 ((affineTower X d).p.obj a)) g}
      (avoiding _ {a | ∃ g : ((affineTowerMap f d).comp z).obj a ⟶ (affineTowerProj X d).obj a,
        X.p.IsHomLift (𝟙 ((affineTower X d).p.obj a)) g})) :
    (zeroColours (avoiding X {x | ∃ e, Nonempty (z.obj e ⟶ x)})).HasDirectImage
      (colourPullback (deRhamMap z)) (colourPullback (deRhamMap f)) (towerImage B d) := by
  obtain ⟨s, h₁, h₂⟩ := exists_graph hz
  rw [← show {a | ∃ e, Nonempty (s.obj e ⟶ a)} = _ from
    Set.ext (exists_graph_hom_iff hz h₁ h₂)] at hS
  have hff' := bijective_graph_map h₂ hff
  obtain ⟨S, hS', ⟨e⟩⟩ :=
    (isEquivalenceOnto_of_closed hS (coversLocus_values s) fun a b _ => hff' a b).exists_lift
      (C := 𝟭 _) fun _ => trivial
  obtain ⟨F, hF⟩ := exists_isPushforward hf
  obtain ⟨i⟩ := nonempty_graphImage_pullback hS' e h₂ fun a b _ => hff a b
  obtain ⟨j⟩ := nonempty_graphImage_pushforward hS' e hf hf' h₁ hS hff' hF
  exact ObjectProperty.HasDirectImage.of_extension hF hE (W := S ⋙ towerImage X d)
    (vanishesOff_graphImage hS' h₂) i j

end SatakeTheory.MainEquivalence

end

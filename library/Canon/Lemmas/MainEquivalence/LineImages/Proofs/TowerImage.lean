import Canon.Lemmas.MainEquivalence.LineImages.AffineTower
import Canon.Lemmas.MainEquivalence.LineImages.Lifts
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.Sections

/-!
# Direct images along families of affine spaces

Sheaves of crystals on a family of affine spaces have direct images, one affine line at a time.
They commute with base change and with direct images along the base.  Sheaves that vanish off a
section have their restrictions to the section as direct images.

## Main definitions and results

* `SatakeTheory.MainEquivalence.towerImage`: the direct image.
* `SatakeTheory.MainEquivalence.nonempty_towerImage_comp`: base change.
* `SatakeTheory.MainEquivalence.nonempty_towerImage_pushforward`: direct images along the base.
* `SatakeTheory.MainEquivalence.nonempty_towerImage_section`: sheaves on a section.
-/

noncomputable section

universe u

open CategoryTheory Limits LanglandsSpectral SatakeTheory.OneLabel
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap)
open DerivedGeometry.Prestack (IsUniversallyLeftAdjointable)
open LanglandsTheory.Kashiwara (avoiding mem_avoiding_iff)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- **The direct image along a family of affine spaces.** -/
def towerImage (X : ClassicalPrestack k) :
    ∀ d, sheafColours (affineTower X d).deRham ⥤ sheafColours X.deRham
  | 0 => 𝟭 _
  | d + 1 => lineImage (affineTower X d) ⋙ towerImage X d

variable {X Y : ClassicalPrestack k}

/-- **Base change for families of affine spaces.** -/
theorem nonempty_towerImage_comp (h : Y.toBasedCategory ⥤ᵇ X.toBasedCategory) (d : ℕ) :
    Nonempty (towerImage X d ⋙ colourPullback (deRhamMap h) ≅
      colourPullback (deRhamMap (affineTowerMap h d)) ⋙ towerImage Y d) := by
  induction d with
  | zero => exact ⟨Iso.refl _⟩
  | succ d ih =>
    obtain ⟨i⟩ := ih
    obtain ⟨j⟩ := nonempty_lineImage_comp (affineTowerMap h d) (isLineImage_lineImage _)
      (isLineImage_lineImage _)
    exact ⟨Functor.isoWhiskerLeft (lineImage (affineTower X d)) i ≪≫
      Functor.isoWhiskerRight j (towerImage Y d)⟩

/-- **Direct images along families of affine spaces and along the base** in both orders. -/
theorem nonempty_towerImage_pushforward {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    (hf : IsUniversallyLeftAdjointable (deRhamMap f)) (hf' : SSet.leftFibrations (pointsMap f)) {F}
    (hF : IsPushforward f F) (d : ℕ) {F'} (hF' : IsPushforward (affineTowerMap f d) F') :
    Nonempty (towerImage X d ⋙ F ≅ F' ⋙ towerImage Y d) := by
  induction d with
  | zero => exact hF.unique hF' ⟨fun _ _ => Function.bijective_id,
      fun _ => ⟨_, trivial, ⟨Iso.refl _⟩⟩⟩
  | succ d ih =>
    obtain ⟨h, h'⟩ := isUniversallyLeftAdjointable_baseChange (affineTowerMap_comp_proj f d).symm
      hf hf' (isPullback_affineTowerMap f d).flip
    obtain ⟨G, hG⟩ := exists_isPushforward h
    obtain ⟨i⟩ := ih hG
    obtain ⟨j⟩ := nonempty_lineImage_pushforward h h' (isLineImage_lineImage _)
      (isLineImage_lineImage _) hG hF'
    exact ⟨Functor.isoWhiskerLeft (lineImage (affineTower X d)) i ≪≫
      Functor.isoWhiskerRight j (towerImage Y d)⟩

/-- Pullback along the identity. -/
theorem nonempty_colourPullback_deRhamMap_id (X : ClassicalPrestack k) :
    Nonempty (colourPullback (deRhamMap (BasedFunctor.id X.toBasedCategory)) ≅ 𝟭 _) := by
  obtain ⟨e, -⟩ := exists_colourPullback_id ((LanglandsTheory.deRhamMap_comp_eq (BasedFunctor.id _)
    (BasedFunctor.id X.toBasedCategory)).trans (deRhamMap_id X))
  exact ⟨eqToIso (colourPullback_deRhamMap_comp (BasedFunctor.id _) (BasedFunctor.id _)) ≪≫ e⟩

/-- Sheaves that vanish off the values of a composite vanish off those of its second map. -/
theorem vanishesOff_of_comp {W : ClassicalPrestack k} {σ : W.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {τ : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} {M : sheafColours X.deRham}
    (hM : vanishesOff (σ.comp τ) M) : vanishesOff τ M :=
  zeroColours_anti (O := avoiding X {x | ∃ w, Nonempty ((σ.comp τ).obj w ⟶ x)})
    (fun _ hx c f hc ⟨w, g⟩ => hx c f hc ⟨σ.obj w, g⟩) hM

/-- Pullbacks of sheaves that vanish off the values of a morphism. -/
theorem vanishesOff_pullback {V W : ClassicalPrestack k}
    {σ : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {σ' : V.toBasedCategory ⥤ᵇ Y.toBasedCategory}
    {h : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (H : ∀ w y, IsReduced (Y.p.obj y) →
      (σ.obj w ⟶ h.obj y) → ∃ v, Nonempty (σ'.obj v ⟶ y)) {M : sheafColours X.deRham}
    (hM : vanishesOff σ M) : vanishesOff σ' ((colourPullback (deRhamMap h)).obj M) := by
  refine zeroColours_pullback h (O := avoiding X {x | ∃ w, Nonempty (σ.obj w ⟶ x)}) ?_ hM
  refine fun y hy => (mem_avoiding_iff (V := {x | ∃ w, Nonempty (σ.obj w ⟶ x)})
    fun f ⟨w, ⟨g⟩⟩ => ⟨w, ⟨g ≫ f⟩⟩).2 ?_
  rintro c f hred hc ⟨w, ⟨g⟩⟩
  obtain ⟨y', f', θ, hθ, -⟩ := LanglandsTheory.Kashiwara.CutOut.exists_hom_map_lift h f
  have := X.isStronglyCocartesian_of_isHomLift (𝟙 (X.p.obj c)) θ
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (𝟙 (X.p.obj c)) θ
  have e := (h.w_obj y').symm.trans (IsHomLift.domain_eq X.p (𝟙 (X.p.obj c)) θ)
  exact hy y' f' (e.symm ▸ hc) (H w y' (e.symm ▸ hred) (g ≫ inv θ))

/-- **Direct images of sheaves on a section** of a family of affine spaces. -/
theorem nonempty_towerImage_section {D : Type*} [Category* D] {d : ℕ}
    {σ : X.toBasedCategory ⥤ᵇ (affineTower X d).toBasedCategory}
    (hσ : σ.comp (affineTowerProj X d) = BasedFunctor.id _)
    {M : D ⥤ sheafColours (affineTower X d).deRham} (hM : ∀ F, vanishesOff σ (M.obj F)) :
    Nonempty (M ⋙ towerImage X d ≅ M ⋙ colourPullback (deRhamMap σ)) := by
  induction d with
  | zero =>
    obtain rfl : σ = BasedFunctor.id _ := hσ
    obtain ⟨e⟩ := nonempty_colourPullback_deRhamMap_id X
    exact ⟨Functor.isoWhiskerLeft M e.symm⟩
  | succ d ih =>
    let p := timesFunctorProj (affineTower X d) (forget (CommAlgCat.{u} k))
    let q := affineTowerProj X d
    have sq := isPullback_timesFunctorMap q (forget (CommAlgCat.{u} k))
    obtain ⟨τ, h₁, h₂⟩ := exists_lift_of_isPullback sq
      (u := q.comp (σ.comp (timesFunctorMap _ q))) (v := BasedFunctor.id _)
      (congrArg (fun g => q.comp g) hσ)
    have h₃ : (σ.comp p).comp τ = σ := ext_of_isPullback sq
      ((congrArg (fun g => (σ.comp p).comp g) h₁).trans
        (congrArg (fun g => g.comp (σ.comp (timesFunctorMap _ q))) hσ))
      (congrArg (fun g => (σ.comp p).comp g) h₂)
    have hM' (F) : vanishesOff τ (M.obj F) := vanishesOff_of_comp (σ := σ.comp p) (h₃.symm ▸ hM F)
    obtain ⟨i⟩ := nonempty_lineImage_section h₂ hM' (isLineImage_lineImage _)
    obtain ⟨j⟩ := ih (σ := σ.comp p) hσ (M := M ⋙ colourPullback (deRhamMap τ)) fun F =>
      vanishesOff_pullback (σ := σ) (σ' := σ.comp p) (h := τ) (fun x y _ g =>
        ⟨x, ⟨p.map g ≫ eqToHom (congrArg (fun F => F.obj y) h₂)⟩⟩) (hM F)
    let l := eqToIso ((congrArg (fun ρ => colourPullback (deRhamMap ρ)) h₃).symm.trans
      (colourPullback_deRhamMap_comp (σ.comp p) τ))
    exact ⟨Functor.isoWhiskerRight i (towerImage X d) ≪≫ j ≪≫ Functor.isoWhiskerLeft M l.symm⟩

end SatakeTheory.MainEquivalence

end

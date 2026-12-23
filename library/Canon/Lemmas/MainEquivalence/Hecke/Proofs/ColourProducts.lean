import Canon.Lemmas.MainEquivalence.Hecke.Proofs.HeckeColours
import Canon.Lemmas.MainEquivalence.Hecke.ShiftedVariables
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CommutingIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExchangedColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.MergedActions

/-!
# Maps of Hecke colours and further colours

Two Hecke colours that act in turn on half-twisted crystals act as their convolution.  So a map of
Hecke colours that acts on a half-twisted crystal as zero acts as zero after convolution with
a further colour.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4.

## Main results

* `SatakeTheory.MainEquivalence.IsColourProduct.isAction`: two colours that act in turn.
* `SatakeTheory.MainEquivalence.map_colourProduct_eq_zero`: a map that acts as zero, then a colour.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (Labels wholeObj)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Actions

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {n r s t : ℕ} {φ : Fin (n + 1) → Fin (t + 1)} {ψ : Fin (r + 1) → Fin (t + 1)} {K : SSet.{u + 1}}
  {c : K ⟶ heckeColours k H X n} {c' : K ⟶ heckeColours k H X r} {c'' : K ⟶ heckeColours k H X t}

/-- Convolutions of Hecke colours after a change of the parameters. -/
theorem IsColourProduct.precomp (h : IsColourProduct φ ψ c c' c'') {K' : SSet.{u + 1}}
    (g : K' ⟶ K) : IsColourProduct φ ψ (g ≫ c) (g ≫ c') (g ≫ c'') :=
  let ⟨q, hq, d, hφ, hψ, h₁, h₂, h₃⟩ := h
  ⟨q, hq, g ≫ d, hφ, hψ, h₁.precomp g, h₂.precomp g, h₃.precomp g⟩

variable
  (hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  (hA : IsCoCartesianFibration (globalAutomorphicFamily.proj χ hχ))

include hC hL hA in
/-- **Two Hecke colours that act in turn** act as their convolution. -/
theorem IsColourProduct.isAction (h : IsColourProduct φ ψ c c' c'')
    {e : Fin (t + 1) → Fin s} {m a a' : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ)
      (nerveEquiv.symm (HeckeActionOperad.moduleObject s)) : SSet)}
    (h₁ : IsAction χ hχ (e ∘ φ) c m a) (h₂ : IsAction χ hχ (e ∘ ψ) c' a a') :
    IsAction χ hχ e c'' m a' := by
  obtain ⟨q, hq, d, hφ, hψ, hd₁, hd₂, hd₃⟩ := h
  have hR := isCoCartesianFibration_automorphicFamily_of_global χ hχ hL hA
  obtain ⟨c₀, hc⟩ := exists_carries hR (Hom.points (convolveMap n r)) d
  obtain ⟨b, hb⟩ := exists_isAction hC hL hA (e ∘ q) c₀ m
  have e₁ : (e ∘ q) ∘ leftLabel n r = e ∘ φ := congrArg (e ∘ ·) hφ
  have e₂ : (e ∘ q) ∘ rightLabel n r = e ∘ ψ := congrArg (e ∘ ·) hψ
  exact (hb.diagonal_at hC hL hA hq (hc.right_of_comp hR hd₃)).of_areNaturallyEquivalent hA hR.1
    (areNaturallyEquivalent_refl _) (areNaturallyEquivalent_refl _)
    (IsAction.iterate_at hC hL hA hd₁ hd₂ hc (e₁.symm ▸ h₁) (e₂.symm ▸ h₂) hb)

/-- Values of Hecke colours on a family of half-twisted crystals. -/
theorem IsHeckeValue.isAction {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))}
    {a : heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} n))} (ha : IsHeckeValue hC a)
    (g : K ⟶ heckeColours k H X n ⊗ (halfTwisted L : SSet.{u + 1})) (hc : g ≫ fst _ _ = c)
    {y : K ⟶ halfTwisted L} (hy : g ≫ snd _ _ = y) :
    IsAction χ hχ id c ((y ≫ halfTwistedFst L _) ≫ crystalsToFibre hC (n + 1))
      ((g ≫ a) ≫ crystalsToFibre hC (n + 1)) := by
  subst hc hy
  exact (congrArg₂ (IsAction χ hχ id _) ((Category.assoc _ _ _).symm.trans
    (Category.assoc _ _ _).symm) (Category.assoc _ _ _).symm).mp (ha.precomp g)

section Further

variable {a : heckeColours k H X t ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} t))}
  {b : heckeColours k H X r ⊗ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} t))}
  (hb : IsAction χ hχ ψ (fst _ _) ((snd _ _ ≫ labelPullback L φ) ≫ crystalsToFibre hC (t + 1))
    (b ≫ crystalsToFibre hC (t + 1)))

include hL hA hb

/-- Colours at further labels act on crystals from the bundles by their values. -/
theorem IsHeckeValue.whiskerLeft_halfTwistedFst
    {a : heckeColours k H X r ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} r))} (ha : IsHeckeValue hC a) :
    AreNaturallyEquivalent (_ ◁ halfTwistedFst L _ ≫ b) (a ≫ labelPullback L ψ) := by
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} t))).quasicategory
  have h₁ := isAction_comp hb (_ ◁ halfTwistedFst L _) (whiskerLeft_fst _ _)
    ((whiskerLeft_snd_assoc _ _ _).trans
      (congrArg (snd _ _ ≫ ·) (CoarseFunctor.halfTwistedFst_comp_labelPullback L φ)))
  have h₂ := isAction_comp_labelPullback hL hA
    (ha.isAction (𝟙 _) (Category.id_comp _) (Category.id_comp _)) ψ
  rw [Category.id_comp] at h₂
  exact (isEquivalence_crystalsToFibre (hχ := hχ) hC (t + 1)).cancel_right (h₁.unique hC hL hA h₂)

/-- **Convolutions act as two colours in turn**, on crystals from the bundles. -/
theorem IsHeckeValue.whiskerRight_colourProduct {V : (heckeColours k H X n) _⦋0⦌}
    {v : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} n))}
    (hv : IsAction χ hχ id (SSet.const V) (halfTwistedFst L _ ≫ crystalsToFibre hC (n + 1))
      (v ≫ crystalsToFibre hC (n + 1))) (ha : IsHeckeValue hC a)
    {D : heckeColours k H X r ⟶ heckeColours k H X t}
    (hD : IsColourProduct φ ψ (SSet.const V) (𝟙 _) D) :
    AreNaturallyEquivalent (D ▷ (halfTwisted L : SSet.{u + 1}) ≫ a) (_ ◁ v ≫ b) := by
  have := (isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} t))).quasicategory
  have h₁ := isAction_comp_labelPullback hL hA (M := snd (heckeColours k H X r) _)
    (isAction_comp hv (snd _ _) (SSet.comp_const _ _) rfl) φ
  have h₂ := isAction_comp hb (_ ◁ v) (whiskerLeft_fst _ _) (whiskerLeft_snd_assoc _ _ _)
  have h₃ := (hD.precomp (fst _ (halfTwisted L : SSet.{u + 1}))).isAction hC hL hA (e := id) h₁ h₂
  exact (isEquivalence_crystalsToFibre (hχ := hχ) hC (t + 1)).cancel_right
    ((ha.isAction (D ▷ (halfTwisted L : SSet.{u + 1})) (whiskerRight_fst _ _)
      (whiskerRight_snd _ _)).unique hC hL hA h₃)

end Further

end Actions

section Reductive

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {hC : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {m n : ℕ}

/-- **The action of one Hecke colour preserves small colimits**, at any labels. -/
theorem preservesSmallColimits_of_heckeColour (hG : HopfAlgebra.IsReductive k H) {K : SSet.{u + 1}}
    [Quasicategory K] {y a : K ⟶ (halfTwistedProd L (pointsStack X (Labels.{u} n)) : SSet.{u + 1})}
    (hy : SSet.PreservesSmallColimits.{u} y) {e : Fin (m + 1) → Fin (n + 1)}
    {V : (heckeColours k H X m) _⦋0⦌} (ha : IsAction χ hχ e (SSet.const V)
      (y ≫ crystalsToFibre hC (n + 1)) (a ≫ crystalsToFibre hC (n + 1))) :
    SSet.PreservesSmallColimits.{u} a := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hE := isEquivalence_crystalsToFibre (hχ := hχ) hC (n + 1)
  obtain ⟨_, _, -⟩ := id hE
  obtain ⟨g, hg, hga⟩ := ha
  exact preservesSmallColimits_of_comp_isEquivalence hE (preservesSmallColimits_of_constantColour
    hL hC hA (isUniversallyLeftAdjointable_push_of_reductive hG χ hχ hC
      (ComposableArrows.mk₁ (colourAction m e)) (tuplePosition.{u} (n + 1)))
    (PresentableObj.preservesSmallColimits_comp hy hE.preservesSmallColimits) hg hga)

variable (hG : HopfAlgebra.IsReductive k H)
  {a₀ : heckeColours k H X 0 ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} 0))} (ha₀ : IsHeckeValue hC a₀)
  {a : heckeColours k H X (m + 1) ⊗ (halfTwisted L : SSet.{u + 1}) ⟶
    halfTwistedProd L (pointsStack X (Labels.{u} (m + 1)))} (ha : IsHeckeValue hC a)
  {y : HoHalfTwisted L} {V : (heckeColours k H X m) _⦋0⦌}
  {D : heckeColours k H X 0 ⟶ heckeColours k H X (m + 1)}

include ha₀ ha in
/-- **A map that acts as zero, and then a colour**: the convolution acts as zero. -/
theorem map_colourProduct_eq_zero {U C : HoHeckeColours (X := X) hG 0} {κ : U ⟶ C}
    (hκ : ((hoHeckeValue hG a₀).map κ).app y = 0)
    (hD : IsColourProduct (fun _ => 0) Fin.succ (𝟙 _) (SSet.const V) D) :
    ((hoHeckeValue hG a).map ((StableHomotopy.map _
      (isStableCategory_fibre_automorphicFamily hG _) D).map κ)).app y = 0 := by
  have hL := (leftFibrations_chains (X := X) hG).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  have hP (n : ℕ) := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))
  have := (hP (m + 1)).quasicategory
  let l := labelPullback L fun _ : Fin (0 + 1) => (0 : Fin (m + 1 + 1))
  obtain ⟨T, hT⟩ := exists_crystalAction hC hL hA Fin.succ (SSet.const V)
    (𝟙 (halfTwistedProd L (pointsStack X (Labels.{u} (m + 1))) : SSet.{u + 1}))
  have hl : SSet.PreservesSmallColimits.{u} (l ≫ T) := PresentableObj.preservesSmallColimits_comp
    (preservesSmallColimits_labelPullback L _)
    (preservesSmallColimits_of_heckeColour hG (PresentableObj.preservesSmallColimits_id _) hT)
  have e : AreNaturallyEquivalent (D ▷ (halfTwisted L : SSet.{u + 1}) ≫ a) (a₀ ≫ l ≫ T) := by
    have h₁ := isAction_comp_labelPullback hL hA
      (ha₀.isAction (𝟙 _) (Category.id_comp _) (Category.id_comp _)) fun _ => (0 : Fin (m + 1 + 1))
    rw [Category.id_comp] at h₁
    have h₂ := isAction_comp hT (a₀ ≫ l) (SSet.comp_const _ _) (Category.comp_id _)
    have h₃ := (hD.precomp (fst _ (halfTwisted L : SSet.{u + 1}))).isAction hC hL hA (e := id)
      h₁ (by rw [SSet.comp_const]; exact h₂)
    have h₄ := ha.isAction (D ▷ (halfTwisted L : SSet.{u + 1})) (whiskerRight_fst _ _)
      (whiskerRight_snd _ _)
    exact (congrArg (AreNaturallyEquivalent _) (Category.assoc _ _ _)).mp
      ((isEquivalence_crystalsToFibre (hχ := hχ) hC (m + 1 + 1)).cancel_right
        (h₄.unique hC hL hA h₃))
  have hK (n : ℕ) := isStableCategory_fibre_automorphicFamily (X := X) hG
    (nerveEquiv.symm (wholeObj.{u} n))
  have hT' := isStableCategory_halfTwisted L
  obtain ⟨i⟩ := StableHomotopy.nonempty_map₂_iso (hA := hK 0) (hC := hT') (hD := hP (m + 1)) e
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hP 0) (hD := hP (m + 1)) hl
  let j : StableHomotopy.map (hK 0) (hK (m + 1)) D ⋙ hoHeckeValue hG a ≅
      hoHeckeValue hG a₀ ⋙ (Functor.whiskeringRight _ _ _).obj
        (StableHomotopy.map (hP 0) (hP (m + 1)) (l ≫ T)) :=
    eqToIso (StableHomotopy.map₂_whiskerRight (hA := hK (m + 1)) a D).symm ≪≫ i ≪≫
      eqToIso (StableHomotopy.map₂_comp (hD := hP 0) a₀ (l ≫ T))
  have h := congr_app (j.hom.naturality κ) y
  dsimp at h
  rw [← cancel_mono ((j.hom.app C).app y), zero_comp]
  refine h.trans ?_
  rw [hκ, Functor.map_zero, comp_zero]

include ha₀ in
/-- A map that acts as zero on an object acts as zero on its shifts. -/
theorem map_shift_eq_zero {U C : HoHeckeColours (X := X) hG 0} {κ : U ⟶ C}
    (hκ : ((hoHeckeValue hG a₀).map κ).app y = 0) (n : ℤ) :
    ((hoHeckeValue hG a₀).map κ).app (y⟦n⟧) = 0 := by
  have h := isStableCategory_halfTwisted L
  have := h.quasicategory
  have hP := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} 0))
  have hK := isStableCategory_fibre_automorphicFamily (X := X) hG (nerveEquiv.symm (wholeObj.{u} 0))
  have hy : SSet.PreservesSmallColimits.{u}
      (𝟙 _ ≫ halfTwistedFst L (pointsStack X (Labels.{u} 0))) :=
    PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_id _)
      (preservesSmallColimits_halfTwistedFst L _)
  obtain ⟨j⟩ := StableHomotopy.nonempty_map₂_flip_shift_iso (hA := hK) (hC := h) (hD := hP)
    (T := a₀) (fun c => preservesSmallColimits_of_heckeColour hG hy
      (ha₀.isAction (lift (SSet.const c) (𝟙 _)) (lift_fst _ _) (lift_snd _ _))) y n
  have e := j.hom.naturality κ
  dsimp at e
  rw [← cancel_mono (j.hom.app C), zero_comp]
  refine e.trans ?_
  rw [hκ, Functor.map_zero, comp_zero]

end Reductive

end SatakeTheory.MainEquivalence

end

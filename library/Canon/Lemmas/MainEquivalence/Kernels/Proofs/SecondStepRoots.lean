import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedDiscs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepOperations

/-!
# The canonical roots of the second of two steps

The discs of a chain of two steps have canonical roots at the second step when they have them at the
first step and at the union of both.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasChartedDiscs`: families of chains with charts on their discs.
* `SatakeTheory.MainEquivalence.hasCanonicalDiscs_secondStep`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet InfinityCat LanglandsTheory LanglandsTheory.Hecke
open LanglandsStatement.FactorisationOperation (heckeInputs)
open LanglandsStatement.HeckeActionOperad (algebraEmbedding)
open SatakeTheory.CoarseFunctor SatakeTheory.LabelledOperator SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.OneLabel SatakeTheory.Tori
open SatakeTheory.LocalHecke (localFibre)

namespace SatakeTheory.MainEquivalence

section Families

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X)))}
  {Z : ClassicalPrestack k} {ρ σ σ' : FactorisationOperation.{u + 1}}
  {K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory}
  {K₁ : Z.toBasedCategory ⥤ᵇ (localFibre hL σ).toBasedCategory}
  {K₂ : Z.toBasedCategory ⥤ᵇ (localFibre hL σ').toBasedCategory} {o : ρ ⟶ σ} {o' : ρ ⟶ σ'}
  (n₁ : NatOver (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) o K K₁)
  (n₂ : NatOver (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) o' K K₂)

/-- The chains of a family. -/
abbrev familyRoots (K : Z.toBasedCategory ⥤ᵇ (localFibre hL ρ).toBasedCategory) :
    Z.obj ⥤ RootedChainPoint.{u, u + 1} k H X :=
  K.toFunctor ⋙ Functor.Fiber.fiberInclusion

include hH n₁

/-- Charts with spinors pass to images with one label. -/
theorem hasSpinorChart_of_natOver {𝒜 : HalfFormAtlas X} {F : AdjointForm k H} (hσ : HasOneLabel σ)
    (h : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain) (z) :
    hasSpinorChart 𝒜 F (K₁.obj z).1.chain :=
  hasSpinorChart_of_hom hH hσ (RootedChainPoint.Hom.chain (n₁.choose z)) (.inl (K₁.obj z).2) (h z)

variable {G : ObjectProperty (ChainPoint.{u, u + 1} X (hopfGroup k H))}
  {κ : G.FullSubcategory ⥤ RootedChainPoint.{u, u + 1} k H X}
  {η : κ ⋙ RootedChainPoint.toChain k H X ≅ G.ι} {hK : ∀ z, G (K.obj z).1.chain}
  {hK₁ : ∀ z, G (K₁.obj z).1.chain} {hK₂ : ∀ z, G (K₂.obj z).1.chain}

/-- Canonical roots pass to images. -/
theorem IsCanonical.of_natOver (h : IsCanonical η (familyRoots K) hK) :
    IsCanonical η (familyRoots K₁) hK₁ := by
  obtain ⟨m, -, hm⟩ := n₁
  exact h.map hH (V := familyRoots K₁) ⟨m, fun _ _ φ => hm φ⟩

/-- A family of one step has canonical roots when an image has them. -/
theorem IsCanonical.of_image (hρ : (heckeInputs ρ).Subsingleton) (hσ : (heckeInputs σ).Subsingleton)
    (E : RootSet σ) (h : IsCanonical η (familyRoots K₁) hK₁) :
    IsCanonical η (familyRoots K) hK := by
  obtain ⟨m, hm, hn⟩ := n₁
  exact .of_map hH (eq_of_one_input hρ) (eq_of_one_input hσ) E (V := familyRoots K₁)
    (φ := ⟨m, fun _ _ φ => hn φ⟩) hm h

include n₂

/-- A family of two steps has canonical roots when their union and one of them have them. -/
theorem IsCanonical.of_images (hs : IsStepSpan o o') (h₁ : IsCanonical η (familyRoots K₁) hK₁)
    (h₂ : IsCanonical η (familyRoots K₂) hK₂) : IsCanonical η (familyRoots K) hK := by
  obtain ⟨m, hm, hn⟩ := n₁
  obtain ⟨m', hm', hn'⟩ := n₂
  exact .of_stepSpan hH hs (V := familyRoots K₁) (V' := familyRoots K₂)
    (φ := ⟨m, fun _ _ φ => hn φ⟩) (ψ := ⟨m', fun _ _ φ => hn' φ⟩) hm hm' h₁ h₂

end Families

/-- Without the first or the last place one step is left. -/
theorem subsingleton_heckeInputs_dropColour {m : ℕ} (e : Fin 1 → Fin (m + 1)) {i : Fin 3}
    (hi : i ≠ 1) :
    (heckeInputs (ColourOperation.toFactorisation.obj (dropColour.{u} e i))).Subsingleton := by
  rintro (a : Fin 2) ⟨-, ha⟩ (b : Fin 2) ⟨-, hb⟩
  have key : ∀ i : Fin 3, i ≠ 1 → ∀ a b : Fin 2,
      i.succAbove 0 ≤ a.castSucc ∧ a.castSucc < i.succAbove 1 →
        i.succAbove 0 ≤ b.castSucc ∧ b.castSucc < i.succAbove 1 → a = b := by decide
  exact key i hi a b (interval_eq_some.1 ha) (interval_eq_some.1 hb)

section Discs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) {Z : ClassicalPrestack k}

/-- The chains over an operation of colours, as chains of Hecke actions. -/
abbrev colourChainsOf (κ : ColourOperation.{u + 1}) :=
  Hecke.colourChains χ hχ (exists_isHomLift_of_leftFibrations hG)
    (existsUnique_factor_of_leftFibrations hG) (exists_isHomLift_of_leftFibrations hL)
    (existsUnique_factor_of_leftFibrations hL) κ

/-- The disc of the colour of a chain by which it acts. -/
theorem natOver_actedDiscs {s : ℕ} {e : Fin 1 → Fin s}
    (V : Z.toBasedCategory ⥤ᵇ (actionFibre L e).toBasedCategory) :
    NatOver (hfac := existsUnique_factor_of_leftFibrations hG) (toActing.{u} e)
      (V.comp (chainInclusion hG _))
      ((V.comp ((chainColour hG e).comp (discChain hL hG s))).comp
        (colourChainsOf hG hL (actingColour.{u} s))) :=
  ((NatOver.transport (V.comp (chainInclusion hG _)) (toActing.{u} e)).comp
    ((natOver_discChain hG hL s).precomp (V.comp (chainColour hG e)))).congr (Category.comp_id _)

variable {hL} {κ κ' : ColourOperation.{u + 1}}
  {K : Z.toBasedCategory ⥤ᵇ (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory}
  {K' : Z.toBasedCategory ⥤ᵇ
    (localFibre hL (ColourOperation.toFactorisation.obj κ')).toBasedCategory}

/-- The maps to the discs of a family. -/
theorem natOver_discMaps {ρ : ModuleOperation.{u + 1}}
    {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory}
    {t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole}
    {w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)}
    (hw : ∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z)) :
    NatOver (hfac := existsUnique_factor_of_leftFibrations hG) t (W.comp (chainInclusion hG ρ))
      (K.comp (colourChainsOf hG hL κ)) :=
  ⟨w.app, hw, fun _ _ φ => w.naturality φ⟩

variable {hG}

/-- **Discs along a composite** are images of discs along its first map. -/
theorem natOver_discs {ρ} {t : ρ ⟶ κ.whole} {t' : ρ ⟶ κ'.whole} {Ψ}
    (h : NatOver (hfac := existsUnique_factor_of_leftFibrations hG) t Ψ
      (K.comp (colourChainsOf hG hL κ)))
    (h' : NatOver (hfac := existsUnique_factor_of_leftFibrations hG) t' Ψ
      (K'.comp (colourChainsOf hG hL κ'))) (g : κ ⟶ κ')
    (e : t ≫ (KeptOperation.toWhole algebraEmbedding).map g = t') :
    NatOver (hlift := exists_isHomLift_of_leftFibrations hL)
      (hfac := existsUnique_factor_of_leftFibrations hL) (ColourOperation.toFactorisation.map g)
      K K' :=
  NatOver.of_colourChains (h.factor h' e)

end Discs

section Second

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  {Z : ClassicalPrestack k}

/-- Discs of a family of chains with charts with spinors, along a map to an operation of colours. -/
def HasChartedDiscs (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ) {ρ : ModuleOperation.{u + 1}}
    (W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory) {κ : ColourOperation.{u + 1}}
    (t : ModuleOperation.toOperation.obj ρ ⟶ κ.whole) : Prop :=
  ∃ (K : Z.toBasedCategory ⥤ᵇ
      (localFibre hL (ColourOperation.toFactorisation.obj κ)).toBasedCategory)
    (w : DiscMaps χ hχ (chainFamily W) (K.toFunctor ⋙ overColour hL κ)),
      (∀ z, IsMapOver (HeckeChain.toBase χ hχ) t (w.app z)) ∧
        ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain

variable {m : ℕ} {e : Fin 1 → Fin (m + 1)}
  {W : Z.toBasedCategory ⥤ᵇ (rootedCurveFibre L (twoSteps.{u} e)).toBasedCategory}
  (A₀ : HasChartedDiscs 𝒜 F hL χ hχ W (actedDrop.{u} e 0))
  (A₁ : HasChartedDiscs 𝒜 F hL χ hχ W (actedDrop.{u} e 1))
  (A₂ : HasChartedDiscs 𝒜 F hL χ hχ (W.comp (firstPart e L)) (actedDrop.{u} e 2))

include A₀ A₁ A₂

/-- **Canonical roots are multiplicative**: the second step. -/
theorem hasCanonicalDiscs_secondStep
    (h₀ : HasCanonicalDiscs hH 𝒜 F hG hL (W.comp (firstChain e L)))
    (h₁ : HasCanonicalDiscs hH 𝒜 F hG hL (W.comp (rootedCurveTransport L (joinedStep e)))) :
    HasCanonicalDiscs hH 𝒜 F hG hL (W.comp (rootedCurveTransport L (secondStep e))) := by
  obtain ⟨K₀, _, hw₀, c₀⟩ := A₀
  obtain ⟨K₁, _, hw₁, c₁⟩ := A₁
  obtain ⟨K₂, _, hw₂, c₂⟩ := A₂
  obtain ⟨_, h₀⟩ := h₀
  obtain ⟨_, h₁⟩ := h₁
  have i₀ : interval (Fin.succAboveOrderEmb (0 : Fin 3)) (1 : Fin 2) = some (0 : Fin 1) :=
    interval_eq_some.2 (by decide)
  have i₂ : interval (Fin.succAboveOrderEmb (2 : Fin 3)) (0 : Fin 2) = some (0 : Fin 1) :=
    interval_eq_some.2 (by decide)
  -- the discs of the first step beside the second one, and of the second step beside the first one
  obtain ⟨B, _, hb⟩ := exists_discMaps hG hL (W.comp (rootedCurveTransport L (firstStep e)))
    (actedFirst e)
  obtain ⟨B', _, hb'⟩ := exists_discMaps hG hL W (actedDrop e 1 ≫
    (KeptOperation.toWhole algebraEmbedding).map (dropToOne e (interval_one 1)))
  have d₀ := natOver_discMaps hG hw₀
  have d₁ := natOver_discMaps hG hw₁
  have d₂ := natOver_discMaps hG hw₂
  have d := natOver_discMaps hG hb
  have d' := natOver_discMaps hG hb'
  -- the first step
  have r₂ : IsCanonical (spinorRootChain hH 𝒜 F) (familyRoots K₂) c₂ := .of_image hH
    (natOver_discs d₂ (((natOver_chainInclusion hG (toFirstStep e)).precomp
      (W.comp (firstPart e L))).comp (natOver_actedDiscs hG hL (W.comp (firstChain e L))))
        (dropToActing e 2) (toFirstStep_comp e))
    (subsingleton_heckeInputs_dropColour e (by decide)) subsingleton_heckeInputs_colourIdentity
    (inputRun ⟨rfl, rfl⟩) h₀
  have n := natOver_discs d₂ ((((natOver_chainInclusion hG (toKeptStep e)).precomp
    (W.comp (firstPart e L))).comp (.of_hom (BasedCategory.whiskerLeft W
      (BasedCategory.whiskerRight (firstPartHom e L) (chainInclusion hG _))))).comp d)
    (dropToOne e i₂) ((toKeptStep_comp e i₂).trans (congrArg (· ≫ _) (Category.comp_id _).symm))
  have r := r₂.of_natOver hH n (hK₁ := hasSpinorChart_of_natOver hH n (hasOneLabel_oneColour 0) c₂)
  -- both steps
  have r₁ : IsCanonical (spinorRootChain hH 𝒜 F) (familyRoots K₁) c₁ := .of_images hH
    (natOver_discs d₁ (((natOver_chainInclusion hG (joinedStep e)).precomp W).comp
      (natOver_actedDiscs hG hL (W.comp (rootedCurveTransport L (joinedStep e)))))
        (dropToActing e 1) (joinedStep_comp e))
    (natOver_discs d₁ (((natOver_chainInclusion hG (firstStep e)).precomp W).comp d)
      (dropToOne e (interval_one 0)) (firstStep_comp e _)) (isStepSpan_dropColour e) h₁ r
  -- the second step
  have n' := natOver_discs d₁ d' (dropToOne e (interval_one 1)) rfl
  have r₀ : IsCanonical (spinorRootChain hH 𝒜 F) (familyRoots K₀) c₀ := .of_image hH
    (natOver_discs d₀ d' (dropToOne e i₀) (second_comp e i₀ (interval_one 1)))
    (subsingleton_heckeInputs_dropColour e (by decide)) subsingleton_heckeInputs_colourIdentity
    (inputRun ⟨rfl, rfl⟩) (r₁.of_natOver hH n'
      (hK₁ := hasSpinorChart_of_natOver hH n' (hasOneLabel_oneColour 1) c₁))
  have n₀ := natOver_discs d₀ (((natOver_chainInclusion hG (secondStep e)).precomp W).comp
    (natOver_actedDiscs hG hL (W.comp (rootedCurveTransport L (secondStep e)))))
      (dropToActing e 0) (secondStep_comp e)
  exact ⟨hasSpinorChart_of_natOver hH n₀ hasOneLabel_identity c₀, r₀.of_natOver hH n₀⟩

end Second

end SatakeTheory.MainEquivalence

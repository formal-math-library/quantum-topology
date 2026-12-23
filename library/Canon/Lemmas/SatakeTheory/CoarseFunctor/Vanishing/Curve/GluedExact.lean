import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.GluedSections

/-!
# Cokernels of the maps between glued D-modules

Functions `f₀`, `f₁` on two affine opens that cover an integral scheme and respect the gluing give
a map of glued D-modules. If `f₀` is not zero and `f₁` is invertible then this map is injective, and
its cokernel is that of the product with `f₀` on the operators on the first open.

## Main results

* `SatakeTheory.CoarseFunctor.shortExact_of_operatorSections`: sections over an affine cover detect
  short exact sequences.
* `SatakeTheory.CoarseFunctor.shortExact_gluedMap_of_isUnit_snd`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands
open DerivedGeometry DerivedGeometry.SmoothCrystals

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- **Short exact sequences of D-modules** are detected by the sections over an affine cover. -/
theorem shortExact_of_operatorSections {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
    {ι : Type*} {W : ι → X.left.Opens} (hW : ∀ i, IsAffineOpen (W i))
    (hcover : ∀ x : X.left, ∃ i, x ∈ W i) {S : ShortComplex (DModule X)}
    (h : ∀ i, (S.map (operatorSections (W i))).ShortExact) : S.ShortExact := by
  have h' (i) : (S.map (openSections (hW i))).ShortExact :=
    (h i).map_of_exact (operatorsModulesEquiv (hW i)).functor
  have : Mono S.f := Preadditive.mono_of_isZero_kernel _ <|
    isZero_of_openSections hW hcover fun i =>
      have := (h' i).mono_f
      (isZero_kernel_of_mono (S.map (openSections (hW i))).f).of_iso
        (PreservesKernel.iso (openSections (hW i)) S.f)
  have : Epi S.g := Preadditive.epi_of_isZero_cokernel _ <|
    isZero_of_openSections hW hcover fun i =>
      have := (h' i).epi_g
      (isZero_cokernel_of_epi (S.map (openSections (hW i))).g).of_iso
        (PreservesCokernel.iso (openSections (hW i)) S.g)
  refine ⟨S.exact_iff_isZero_homology.2 (isZero_of_openSections hW hcover fun i => ?_)⟩
  exact ((ShortComplex.exact_iff_isZero_homology _).1 (h' i).exact).of_iso
    (S.mapHomologyIso (openSections (hW i))).symm

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [X.left.IsSeparated] {W₀ W₁ : X.left.Opens} (h₀ : IsAffineOpen W₀) (h₁ : IsAffineOpen W₁)
  [IsIntegral X.left] (hW : W₀ ⊔ W₁ = ⊤) {σ σ' : OperatorsOn (W₀ ⊓ W₁)} (hσ : IsUnit σ)
  (hσ' : IsUnit σ') {f₀ : Γ(X.left, W₀)} {f₁ : Γ(X.left, W₁)}
  (e : resOperators inf_le_left (mulOn X W₀ f₀) * σ' =
    σ * resOperators inf_le_right (mulOn X W₁ f₁))

/-- The product with a non-zero function is injective. -/
theorem mono_timesOperator_mulOn (hf : f₀ ≠ 0) :
    Mono (timesOperator h₀ h₀ le_rfl (mulOn X W₀ f₀)) := by
  refine ⟨fun {M} f g h => ObjectProperty.hom_ext _ (SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun V ↦ ModuleCat.hom_ext (LinearMap.ext fun m ↦ ?_)))⟩
  have hU : W₀ ⊓ V.unop ≤ W₀ := inf_le_left
  let T := X.left.basicOpen (X.left.presheaf.map (homOfLE hU).op f₀)
  have hT : T ≤ W₀ ⊓ V.unop := X.left.basicOpen_le _
  have hu : IsUnit (resOperators hT (resOperators hU (mulOn X W₀ f₀))) := by
    have h1 : IsUnit (restrictSections X hT (restrictSections X hU f₀)) :=
      X.left.toRingedSpace.isUnit_res_basicOpen _
    have h2 : resOperators hT (resOperators hU (mulOn X W₀ f₀)) =
        mulOn X T (restrictSections X hT (restrictSections X hU f₀)) :=
      (congrArg (resOperators hT) (restrictOperators_mulOn_res X hU f₀)).trans
        (restrictOperators_mulOn_res X hT _)
    exact h2 ▸ h1.map (mulOn X T)
  refine injective_resOperators hT (fun hne h3 => ?_) (hu.mul_right_cancel ?_)
  · have : Nonempty (W₀ ⊓ V.unop : X.left.Opens) :=
      ((Opens.ne_bot_iff_nonempty _).1 hne).to_subtype
    exact hf (map_injective_of_isIntegral X.left (homOfLE hU)
      (((basicOpen_eq_bot_iff _).1 h3).trans (map_zero _).symm))
  · exact (map_mul (resOperators hT) _ _).symm.trans ((congrArg (resOperators hT)
      congr($(h).hom.val.app V m)).trans (map_mul (resOperators hT) _ _))

include hW hσ hσ' in
/-- The cokernel of the product with a function that is invertible on the second open lives on the
first one. -/
theorem shortExact_gluedMap_of_isUnit_snd (h₀' : f₀ ≠ 0) (h₁' : IsUnit f₁)
    (hz : gluedMap h₀ h₁ e ≫ gluedFst h₀ h₁ σ' ≫
      cokernel.π (timesOperator h₀ h₀ le_rfl (mulOn X W₀ f₀)) = 0) :
    (ShortComplex.mk (gluedMap h₀ h₁ e) (gluedFst h₀ h₁ σ' ≫
      cokernel.π (timesOperator h₀ h₀ le_rfl (mulOn X W₀ f₀))) hz).ShortExact := by
  let t := timesOperator h₀ h₀ le_rfl (mulOn X W₀ f₀)
  let S := ShortComplex.mk (gluedMap h₀ h₁ e) (gluedFst h₀ h₁ σ' ≫ cokernel.π t) hz
  let T := ShortComplex.mk t (cokernel.π t) (cokernel.condition t)
  have : Mono t := mono_timesOperator_mulOn h₀ h₀'
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel t }
  have hs₀ : (S.map (operatorSections W₀)).ShortExact := by
    have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) h₀).1
    have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) h₀).2
    have := isIso_operatorSections_gluedFst h₀ h₁ σ
    have := isIso_operatorSections_gluedFst h₀ h₁ σ'
    let a := asIso ((operatorSections W₀).map (gluedFst h₀ h₁ σ))
    let a' := asIso ((operatorSections W₀).map (gluedFst h₀ h₁ σ'))
    let i : S.map (operatorSections W₀) ≅ T.map (operatorSections W₀) :=
      ShortComplex.isoMk a a' (Iso.refl _)
        (((operatorSections W₀).map_comp _ _).symm.trans
          ((congrArg _ (gluedMap_fst h₀ h₁ e).symm).trans ((operatorSections W₀).map_comp _ _)))
        (((operatorSections W₀).map_comp _ _).symm.trans (Category.comp_id _).symm)
    exact ShortComplex.shortExact_of_iso i.symm (hT.map_of_exact (operatorSections W₀))
  have hs₁ : (S.map (operatorSections W₁)).ShortExact := by
    have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) h₁).1
    have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) h₁).2
    have := isIso_operatorSections_gluedSnd h₀ h₁ hσ
    have := isIso_operatorSections_gluedSnd h₀ h₁ hσ'
    have hi : IsIso ((operatorSections W₁).map (gluedMap h₀ h₁ e)) := by
      have := isIso_operatorSections_timesOperator (V := W₁) h₁ h₁ le_rfl inf_le_left
        (h₁'.map (mulOn X W₁))
      have h2 : (operatorSections W₁).map (gluedMap h₀ h₁ e) ≫
          (operatorSections W₁).map (gluedSnd h₀ h₁ σ') =
          (operatorSections W₁).map (gluedSnd h₀ h₁ σ) ≫
            (operatorSections W₁).map (timesOperator h₁ h₁ le_rfl (mulOn X W₁ f₁)) :=
        ((operatorSections W₁).map_comp _ _).symm.trans ((congrArg _ (gluedMap_snd h₀ h₁ e)).trans
          ((operatorSections W₁).map_comp _ _))
      exact (isIso_comp_right_iff _ ((operatorSections W₁).map (gluedSnd h₀ h₁ σ'))).1
        (h2 ▸ inferInstance)
    have ht : IsIso ((operatorSections W₁).map t) := by
      have hu : IsUnit (resOperators (inf_le_left : W₀ ⊓ W₁ ≤ W₀) (mulOn X W₀ f₀) * 1) := by
        obtain ⟨u, rfl⟩ := hσ'
        rw [mul_one, ← Units.isUnit_mul_units _ u, e]
        exact hσ.mul ((h₁'.map (mulOn X W₁)).map (resOperators inf_le_right))
      have := isIso_operatorSections_timesOperator (V := W₁) h₀ (h₀.inf h₁) inf_le_left le_rfl hu
      have := isIso_operatorSections_timesOperator (V := W₁) h₀ (h₀.inf h₁) inf_le_left le_rfl
        isUnit_one
      have h2 := (congrArg (operatorSections W₁).map (timesOperator_comp h₀ h₀ (h₀.inf h₁) le_rfl
        inf_le_left (mulOn X W₀ f₀) 1)).symm.trans ((operatorSections W₁).map_comp _ _)
      exact (isIso_comp_right_iff _ ((operatorSections W₁).map
        (timesOperator h₀ (h₀.inf h₁) inf_le_left 1))).1 (h2 ▸ inferInstance)
    have hz : IsZero ((operatorSections W₁).obj (cokernel t)) := by
      have hT₁ := hT.map_of_exact (operatorSections W₁)
      have : Epi (T.map (operatorSections W₁)).g := hT₁.epi_g
      exact @IsZero.of_epi_eq_zero _ _ _ _ _ _ this ((cancel_epi ((operatorSections W₁).map t)).1
        ((T.map (operatorSections W₁)).zero.trans comp_zero.symm))
    exact (ShortComplex.Splitting.ofIsIsoOfIsZero (S.map (operatorSections W₁)) hi hz).shortExact
  refine shortExact_of_operatorSections (W := fun b : Bool => bif b then W₀ else W₁)
      (by simpa using ⟨h₁, h₀⟩) (fun x => ?_) (Bool.forall_bool.2 ⟨hs₁, hs₀⟩)
  obtain hx | hx : x ∈ W₀ ∨ x ∈ W₁ := (hW.ge trivial : x ∈ W₀ ⊔ W₁)
  exacts [⟨true, hx⟩, ⟨false, hx⟩]

end SatakeTheory.CoarseFunctor

end

/-
Systems of orientations that are carried along paths of tamed structures.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.ImageOrientation
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.CarriedPairs
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.JoinedPaths
import Canon.StatementNotions.SignedPerturbation

/-!
# Systems carried along tamed structures

A system of orientations of discs is transported along a path of tamed structures, and a
diffeomorphism carries it to a system on another symmetric product.  If reference systems are
carried along all paths between the complex structures, then they are along all paths with tamed
ends, and the ratio of the system to the reference one is that of its image.

## Main results

* `RefinedNotions.SignedNaturality.carriesSignOver_of_complexPath`: from paths between the complex
  structures to all paths.
* `RefinedNotions.SignedNaturality.HasImageRatio.mul_eq_of_isTransportAlong`: the ratios of systems
  that are carried along tamed structures.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.ModuliTransport SingularInstanton
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs FarFloer.Sutured StatementNotions
open FarFloer.ContactIndependence FurtherProofs.ContactClass

noncomputable section

namespace RefinedNotions.SignedNaturality

section Ends

variable {d : ℕ} {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [TopologicalSpace X']
  [ChartedSpace (Fin d → ℂ) X'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X'] {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {o : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X | IsTamedPath Tα Tβ J} Tα Tβ}
  {o' : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X' | IsTamedPath Tα' Tβ' J}
    Tα' Tβ'}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'} {x y : ↥(Tα ∩ Tβ)} {x' y' : ↥(Tα' ∩ Tβ')}
  {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα' Tβ' (x' : X') y'}
  {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'}

/-- **From the complex structures to all tamed ends**: the signs over a class of discs are carried
along a path with tamed ends when they are along all those that begin and end in the complex
structures. -/
theorem carriesSignOver_of_complexPath (hα : Φ '' Tα = Tα') (hβ : Φ '' Tβ = Tβ')
    (hφ : ∀ r : StripRep d X, r.IsOver φ → (pushRep Φ r).IsOver φ')
    (h : ∀ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X, ContinuousOn K (Icc 0 1) →
      (∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed Tα Tβ (K τ)) → K 0 = complexPath d X →
      Intertwines Φ (K 1) (complexPath d X') → CarriesSignOver o o' K Φ (complexPath d X') φ φ')
    (hc : ContinuousOn L (Icc 0 1)) (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed Tα Tβ (L τ))
    (h₀ : IsTamedPath Tα Tβ (L 0)) (h₁ : IsTamedPath Tα' Tβ' J') (hi : Intertwines Φ (L 1) J') :
    CarriesSignOver o o' L Φ J' φ φ' := by
  obtain ⟨K, hK, hKc, hK₀, hK₁⟩ := exists_joiningPath_of_tamed h₀.complex h₀
  obtain ⟨K', hK', hKc', rfl, hK₁'⟩ := exists_joiningPath_of_tamed h₁ h₁.complex
  have hid : ∀ T : Set X, Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞ '' T = T := image_id
  have e : K 1 = joinedPath Φ L K' 0 := hK₁.trans joinedPath_zero.symm
  have hj : Intertwines (Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) (K 1) (joinedPath Φ L K' 0) :=
    e ▸ intertwines_refl _
  have hf := isFormTamed_joinedPath hα hβ hi hL fun τ hτ => isFormTamed_of_isTamedPath (hK' τ hτ)
  have he : Intertwines Φ (joinedPath Φ L K' 1) (K' 1) :=
    intertwines_joinedPath (Ψ := Diffeomorph.refl _ _ _) (intertwines_refl (K' 1))
  refine CarriesSignOver.of_joinedPath ?_ hφ hK' hKc' hi
  refine CarriesSignOver.of_joinedPath_refl ?_ hK hKc e
  rw [hK₁'] at he ⊢
  refine h _ (continuousOn_joinedPath hj hKc (continuousOn_joinedPath hi hc hKc' fun τ hτ =>
      (hK' τ hτ).1) fun τ hτ => (hf τ hτ).1)
    (isFormTamed_joinedPath (hid _) (hid _) hj (fun τ hτ => isFormTamed_of_isTamedPath (hK τ hτ))
      hf)
    (joinedPath_zero.trans hK₀)
    (intertwines_joinedPath (Φ := Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) X ∞) he)

end Ends

variable {S S₁ S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S₁] [ChartedSpace ℂ S₁] [RiemannSurface S₁] [Nonempty S₁] [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {Tα Tβ : Set (SymmetricProductSpace S d)} {Tα₁ Tβ₁ : Set (SymmetricProductSpace S₁ d)}
  {Tα' Tβ' : Set (SymmetricProductSpace S' d)}
  {q : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
    IsTamedPath Tα Tβ J} Tα Tβ}
  {q₁ : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S₁ d) |
    IsTamedPath Tα₁ Tβ₁ J} Tα₁ Tβ₁}
  {q' : CoherentOrientation {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d) |
    IsTamedPath Tα' Tβ' J} Tα' Tβ'}
  {𝒥 𝒥₀ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d))}
  {o : CoherentOrientation 𝒥 Tα Tβ} {O : CoherentOrientation 𝒥₀ Tα Tβ}
  {o' : CoherentOrientation 𝒥' Tα' Tβ'} {τ : S₁ ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'}
  {hα : realDiffeomorph (Transport.symMap (d := d) τ) '' Tα₁ = Tα'}
  {hβ : realDiffeomorph (Transport.symMap (d := d) τ) '' Tβ₁ = Tβ'} {x y : ↥(Tα ∩ Tβ)}
  {x₁ y₁ : ↥(Tα₁ ∩ Tβ₁)} {φ : WhitneyClass Tα Tβ (x : SymmetricProductSpace S d) y}
  {φ₁ : WhitneyClass Tα₁ Tβ₁ (x₁ : SymmetricProductSpace S₁ d) y₁} {u u' v : ℤˣ}

/-- **Ratios of systems that are carried along tamed structures.**  The systems `q` and `q₁` are
carried along paths between the complex structures, and `q'` is `v` times the image of `q₁`. -/
theorem HasImageRatio.mul_eq_of_isTransportAlong (h : HasImageRatio hα hβ q₁ q' φ₁ v)
    {Φ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S' d}
    {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (hL : IsTransportAlong L o O) (hi : IsImageOrientation Φ (L 1) J' O o')
    (hJ : IsTamedPath Tα Tβ (L 0)) (hJ' : IsTamedPath Tα' Tβ' J')
    (hQ : ∀ Φ₁ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S₁ d, (∀ q q₁, Carries τ q₁ (Φ q) → Φ₁ q = q₁) →
      (∀ r : StripRep d (SymmetricProductSpace S d), r.IsOver φ → (pushRep Φ₁ r).IsOver φ₁) ∧
      ∀ K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d),
        ContinuousOn K (Icc 0 1) → (∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed Tα Tβ (K τ)) →
        K 0 = complexPath d _ → Intertwines Φ₁ (K 1) (complexPath d _) →
        CarriesSignOver q q₁ K Φ₁ (complexPath d _) φ φ₁)
    (hu : ∀ (r : StripRep d (SymmetricProductSpace S d)) (f : StripBorder d), r.IsOver φ →
      f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) →
      o.sign φ (L 0) r f = u * q.sign φ (L 0) r f)
    (hu' : ∀ (r : StripRep d (SymmetricProductSpace S' d)) (g : StripBorder d),
      r.IsOver (classImage hα hβ rfl rfl φ₁) →
      g.IsFraming (r.operator J') (stripSections d) (stripTargets d) (stripForms d) →
      o'.sign (x := intersectionImage hα hβ x₁) (y := intersectionImage hα hβ y₁)
          (classImage hα hβ rfl rfl φ₁) J' r g =
        u' * q'.sign (x := intersectionImage hα hβ x₁) (y := intersectionImage hα hβ y₁)
          (classImage hα hβ rfl rfl φ₁) J' r g) : u' * v = u := by
  let T := realDiffeomorph (Transport.symMap (d := d) τ)
  let Φ₁ := Φ.trans T.symm
  have hΦ : Φ₁.trans T = Φ := Diffeomorph.ext fun q => T.apply_symm_apply _
  obtain ⟨hφ, hQ⟩ := hQ Φ₁ fun q q₁ h => T.symm_apply_eq.2
    ((Conjugation.carries_iff_eq τ.toHomeomorph _ _).1 h).symm
  have hT := isTamedPath_pullbackPath hα hβ hJ'
  have hd : ∀ p v, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) T (Φ₁ p)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ₁ p v) =
        mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ p v := fun p v =>
    (DFunLike.congr_fun (mfderiv_comp p (T.mdifferentiable (by simp) _)
      (Φ₁.mdifferentiable (by simp) p)) v).symm.trans (by rw [← hΦ]; rfl)
  have hE : EqOn (pullbackPath T J') (carriedPath Φ₁ (L 1)) (Icc 0 1) := fun s hs => funext fun q =>
    ContinuousLinearMap.ext fun w => by
      obtain ⟨p, rfl⟩ := Φ₁.surjective q
      obtain ⟨v, rfl⟩ := mfderiv_surjective Φ₁ p w
      exact mfderiv_injective T _ ((intertwines_pullbackPath T J' s _ _).trans
        ((congrArg (J' s _) (hd p v)).trans ((congrArg (fun m => J' s m
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ p v)) (T.apply_symm_apply (Φ p))).trans
            ((hi.intertwines s hs p v).symm.trans ((hd p _).symm.trans
              (congrArg _ (intertwines_carriedPath Φ₁ (L 1) s p v)))))))
  have hJ₁ := isTamedPath_congr hE hT
  have him : ∀ {A : Set (SymmetricProductSpace S d)} {A₁ : Set (SymmetricProductSpace S₁ d)}
      {A' : Set (SymmetricProductSpace S' d)}, Φ '' A = A' → T '' A₁ = A' → Φ₁ '' A = A₁ := by
    rintro A A₁ _ h rfl
    exact (image_comp T.symm Φ A).trans (h ▸ image_symm_eq rfl)
  obtain ⟨r, hr, hD, hs⟩ := carriesSignOver_of_complexPath (him hi.image_lower hα)
    (him hi.image_upper hβ) hφ hQ hL.1 hL.2.1 hJ hJ₁ (intertwines_carriedPath Φ₁ (L 1))
  obtain ⟨K, -, hK⟩ := id hD
  obtain ⟨f, hf⟩ : ∃ f : StripBorder d, f.IsFraming (r.operator (L 0)) (stripSections d)
      (stripTargets d) (stripForms d) :=
    (realisation d).exists_framing (hK 0 (left_mem_Icc.2 zero_le_one)).1
      (hK 0 (left_mem_Icc.2 zero_le_one)).2
  obtain ⟨g, hg⟩ : ∃ g : StripBorder d, g.IsFraming (r.operator (L 1)) (stripSections d)
      (stripTargets d) (stripForms d) :=
    (realisation d).exists_framing (hK 1 (right_mem_Icc.2 zero_le_one)).1
      (hK 1 (right_mem_Icc.2 zero_le_one)).2
  obtain ⟨σ, hσ⟩ := hD.exists_transportSign f g
  obtain ⟨w, rfl⟩ := TransportSign.isUnit (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (fun t ht => (hσ.1 t ht).isLinearMap (U0 := sectionSubmodule d)) hσ hf hg
  -- the signs of both systems at this representative
  have hr₁ := hφ r hr
  have hpush : pushRep Φ r = pushRep T (pushRep Φ₁ r) := by
    rw [← hΦ]
    exact FurtherProofs.ContactClass.pushRep_trans r
  have hr' : (pushRep Φ r).IsOver (classImage hα hβ rfl rfl φ₁) :=
    hpush ▸ isOver_pushRep hα hβ rfl rfl hr₁
  have hop := operator_imageRep hi.intertwines r
  have hg₁ := hg
  rw [← operator_pushRep (intertwines_carriedPath Φ₁ (L 1)) r] at hg₁
  have e₁ := (sign_congr_path q₁ hE.symm hJ₁ hT hr₁ hg₁).trans (hs f g w hf hg hσ)
  have e₂ := h hT hJ' (intertwines_pullbackPath _ J') (pushRep Φ₁ r) hr₁ g
    ((operator_congr_path hE (pushRep Φ₁ r)).symm ▸ hg₁)
  have e₃ := hu' (pushRep Φ r) g hr' (hop.symm ▸ hg)
  have e₄ := (hi.sign_eq (x' := intersectionImage hα hβ x₁) (y' := intersectionImage hα hβ y₁) φ
    (classImage hα hβ rfl rfl φ₁) r g hr hr' hg).trans (hL.2.2 x y φ r f g w hr hσ)
  have h0 := q.sign_eq_one_or φ (L 0) r f hJ hr hf
  have e := (congrArg (_ * ·) ((congrArg (fun p => q'.sign (x := intersectionImage hα hβ x₁)
    (y := intersectionImage hα hβ y₁) (classImage hα hβ rfl rfl φ₁) J' p g) hpush).trans
      (e₂.trans (congrArg (_ * ·) e₁)))).symm.trans
        (e₃.symm.trans (e₄.trans (congrArg (_ * ·) (hu r f hr hf))))
  refine Units.ext (mul_right_cancel₀ (b := (w : ℤ) * q.sign φ (L 0) r f) ?_ ?_)
  · exact mul_ne_zero w.ne_zero (by rcases h0 with h0 | h0 <;> simp [h0])
  · rw [Units.val_mul]
    linear_combination e

end RefinedNotions.SignedNaturality

end

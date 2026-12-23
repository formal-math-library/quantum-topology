/-
Signs of discs along loops of structures that are tamed by alternating forms.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.AbsoluteSigns.DiscSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.TamedLifts
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.TurnedSigns

/-!
# Loops of form-tamed structures

A path of almost complex structures on a symmetric product, each tamed by alternating forms for
which two tori are isotropic, leads from the complex structure to its pullback by a diffeomorphism
that is isotopic to the identity relative to the tori and equal to it near them.  Transport along
it keeps the absolute signs of discs: along a disc it is turned to a path of tamed fields, and the
turned representatives for the complex structure are a continuous family.

## Main results

* `RefinedNotions.SignedNaturality.isTamedPath_complexPath_of_frames`: the complex structure is tamed.
* `RefinedNotions.SignedNaturality.carriesSignOver_of_loop`: the signs are kept.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.Conjugation
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs FarFloer.Sutured SingularInstanton
open FurtherProofs.ContactClass

noncomputable section

namespace RefinedNotions.SignedNaturality

section Forms

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X} {k : ℤ} {R : ℝ}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The complex structure is tamed** for framed tori. -/
theorem isTamedPath_complexPath_of_frames (F : FramedTori (d := d) Tα Tβ)
    (h : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexPath d X)) :
    IsTamedPath Tα Tβ (complexPath d X) := by
  have hstd := isTamingForm_standardForm d
  -- the standard form in a complex frame
  have key : ∀ B : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), Function.Bijective B →
      ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, IsTamingForm β ∧
        ∀ v w, β (B v) (B w) = standardForm d v w := fun B hB => by
    have hu : IsUnit (B.restrictScalars ℝ) := ContinuousLinearMap.isUnit_iff_bijective.2 hB
    have hi : ∀ v, Ring.inverse (B.restrictScalars ℝ) (B v) = v :=
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ hu)
    refine ⟨_, (hstd.isTamedBy_mulI.conj hu.ringInverse fun v => ?_).form, fun v w =>
      congrArg₂ (standardForm d · ·) (hi v) (hi w)⟩
    obtain ⟨w, rfl⟩ := hB.2 v
    rw [← map_smul, hi, hi]
  have hreal := isIsotropicReal_standardForm d
  refine ⟨h, fun z => ?_⟩
  by_cases hb : z ∈ Tβ
  · obtain ⟨β, hβ, e⟩ := key _ (F.bijective_β z hb)
    refine ⟨β, hβ, fun _ _ => hβ.pos, fun ha => ?_, fun _ => ?_⟩
    · rw [← F.image_α z ha]
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      rw [F.rotation z ⟨ha, hb⟩, F.rotation z ⟨ha, hb⟩, e]
      exact (congrArg (· v w) (standardForm_endRotation (F.angle z) 1)).trans (hreal v w hv hw)
    · rw [← F.image_β z hb]
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      rw [e]
      exact hreal v w hv hw
  by_cases ha : z ∈ Tα
  · obtain ⟨β, hβ, e⟩ := key _ (F.bijective_α z ha)
    refine ⟨β, hβ, fun _ _ => hβ.pos, fun _ => ?_, fun h => absurd h hb⟩
    rw [← F.image_α z ha]
    rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
    rw [e]
    exact hreal v w hv hw
  · exact ⟨_, hstd, fun _ _ => hstd.pos, fun h => absurd h ha, fun h => absurd h hb⟩

/-- The form at a point of an edge, in the frame. -/
theorem exists_edge_form (hJ : IsFormTamed Tα Tβ J) (hr : r.IsOver φ) {p : ℝ × ℝ}
    (hp : p ∈ strip) (he : p.1 = 0 ∨ p.1 = 1) :
    ∃ β : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ, (∀ v ≠ 0, 0 < β v (lead r J p v)) ∧
      IsIsotropicReal β := by
  obtain ⟨β, -, hpos, hiso⟩ := hJ.2 (r.map p)
  have hf := ContinuousLinearMap.isUnit_iff_bijective.1 (isUnit_frame hr hp)
  refine ⟨β.bilinearComp (r.frame p) (r.frame p), fun v hv => ?_, fun v w hv hw => ?_⟩
  · have h : r.frame p (lead r J p v) = J p.1 (r.map p) (r.frame p v) :=
      DFunLike.congr_fun (hr.2.1 p hp).1 _
    rw [ContinuousLinearMap.bilinearComp_apply, h]
    exact hpos _ hp.1 _ fun e => hv (hf.1 (e.trans (map_zero _).symm))
  · obtain ⟨s, t⟩ := p
    have ht := hr.2.2.2.2.1 t
    have hm := map_edge_mem hr t
    rcases he with e | e <;> simp only at e <;> subst e
    · exact hiso Tβ (.inr rfl) hm.2 _ (ht.2 ▸ mem_image_of_mem _ hv) _
        (ht.2 ▸ mem_image_of_mem _ hw)
    · exact hiso Tα (.inl rfl) hm.1 _ (ht.1 ▸ mem_image_of_mem _ hv) _
        (ht.1 ▸ mem_image_of_mem _ hw)

/-- The form at a crossing, in the rotated frame. -/
theorem isFormTamedEnd_lead (hJ : IsFormTamed Tα Tβ J) (hr : r.IsOver φ) {z : X}
    (hz : z ∈ Tα ∩ Tβ) {θ : Fin d → ℝ} (hθ : TR.endRotation θ 1 = TR.endRotation (F.angle z) 1)
    {t : ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, r.map (s, t) = z ∧
      r.frame (s, t) = (F.frameβ z).restrictScalars ℝ * TR.endRotation θ s) :
    IsFormTamedEnd θ fun s => lead r J (s, t) := by
  obtain ⟨β, halt, hpos, hiso⟩ := hJ.2 z
  set B := (F.frameβ z).restrictScalars ℝ with hB
  have hreal : ∀ T ∈ ({Tα, Tβ} : Set (Set X)), z ∈ T → ∀ f : (Fin d → ℂ) → (Fin d → ℂ),
      f '' realVectors d = tangentVectors T z → ∀ v ∈ realVectors d, ∀ w ∈ realVectors d,
        β (f v) (f w) = 0 := fun T hT hzT f hf v hv w hw =>
    hiso T hT hzT _ (hf ▸ mem_image_of_mem f hv) _ (hf ▸ mem_image_of_mem f hw)
  refine ⟨β.bilinearComp B B, fun v => halt _, fun s hs v hv => ?_, fun v w hv hw =>
    hreal Tβ (.inr rfl) hz.2 _ (F.image_β z hz.2) v hv w hw, fun v w hv hw => ?_⟩
  · obtain ⟨hm, hf⟩ := h s hs
    have e : ∀ w, r.frame (s, t) (lead r J (s, t) w) =
        GLUB.flatPath J s (r.map (s, t)) (r.frame (s, t) w) := fun w =>
      DFunLike.congr_fun (hr.2.1 (s, t) ⟨hs, mem_univ _⟩).1 _
    have e' : ∀ w, B (TR.endRotation θ s w) = r.frame (s, t) w := fun w =>
      (DFunLike.congr_fun hf w).symm
    have hrot : TR.endRotation θ s (TR.endRotation θ (-s) v) = v := by
      simpa using TR.endRotation_neg_apply θ (-s) v
    show 0 < β (B v) (B (TR.endRotation θ s (lead r J (s, t) (TR.endRotation θ (-s) v))))
    rw [e', e, ← e', hrot, hm]
    exact hpos s hs _ fun h => hv ((F.bijective_β z hz.2).1 (h.trans (map_zero _).symm))
  · refine hreal Tα (.inl rfl) hz.1 (fun v => B (TR.endRotation θ 1 v)) ?_ v hv w hw
    rw [← F.image_α z hz.1, hθ]
    exact congrArg (· '' realVectors d) (funext fun v => (F.rotation z hz v).symm)

end Forms

section Loops

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Circle → S} (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)
  (hab : Crosses a b) {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}

/-- **Loops of form-tamed structures** keep the signs of discs. -/
theorem carriesSignOver_of_loop (hLc : ContinuousOn L (Icc 0 1))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed (torus (range ∘ a)) (torus (range ∘ b)) (L τ))
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y)
    (h₀ : L 0 = complexPath d _)
    {Ψ : SymmetricProductSpace S d ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯
      SymmetricProductSpace S d}
    (hΨ : IsIsotopicRel (torus (range ∘ a) ∪ torus (range ∘ b)) Ψ)
    (hΨ' : ∀ᶠ z in 𝓝ˢ (torus (range ∘ a) ∪ torus (range ∘ b)), Ψ z = z)
    (hi : ModuliTransport.Intertwines Ψ (L 1) (complexPath d _)) :
    CarriesSignOver (discOrientation ha hb hab) (discOrientation ha hb hab) L Ψ (complexPath d _)
      φ φ := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  let F := discFrames ha hb hab
  have hF : F.ExtendsLocally := extendsLocally_discFrames ha hb hab
  have hI := isTamedPath_complexPath_of_frames F (h₀ ▸ (hL 0 h0).1)
  obtain ⟨k, R, r₀, hr₀, hrF₀⟩ := exists_isFramedRep
    (hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2) hF x.2 y.2 φ
  let θm := F.angle x
  let θp := shiftEnd k (F.angle y)
  obtain ⟨hS, hSs⟩ := isPotential_stdPotential θm θp
  let r := withFrame r₀ (fun _ => 1) (stdPotential θm θp)
  have hrF : IsFramedRep F r (x : _) y k R := hrF₀.withFrame_of_one fun _ _ => rfl
  have hr : r.IsOver φ := hrF.isOver hr₀ contDiffOn_const (fun _ _ => isUnit_one) hS.contDiffOn hSs
  -- the structures, read in the frame
  have hκ₀ : ∀ p ∈ strip, lead r (L 0) p = Gauge.mulI d := fun p hp => by
    rw [h₀]
    exact lead_complexPath_eq (hr.2.1 p hp).2 (hrF.map_smul_I p hp)
  have hκ : IsStructurePath R fun τ => lead r (L τ) :=
    ⟨zero_lt_one.trans_le hrF.one_le,
      continuousOn_lead_family (r := fun _ => r) (g := fun _ => (0 : ℝ)) continuousOn_const
        (fun _ _ => h0) (fun _ _ => hr) (isContinuousFamily_const hr)
        (continuousOn_coefficients_of_continuousOn hLc fun τ hτ => (hL τ hτ).1),
      fun τ hτ => ((hasUniformDerivBounds_coefficients hr (hL τ hτ).1).1.1 ()).of_le le_rfl,
      fun τ hτ p hp => ContinuousLinearMap.ext fun v => lead_lead hr (hL τ hτ).1 hp v,
      fun τ _ => isStill_lead hrF hr _⟩
  obtain ⟨V, U, U', R', hRR, hVc, hV₀, hV₁, hV⟩ := exists_tamedLift (F.isGeneric x x.2)
    ((F.isGeneric y y.2).shiftEnd k) hκ hκ₀
    (fun τ hτ p hp he => exists_edge_form (hL τ hτ) hr hp he)
    (fun τ hτ => isFormTamedEnd_lead (hL τ hτ) hr x.2 rfl fun s hs => hrF.left s hs (-R) le_rfl)
    (fun τ hτ => isFormTamedEnd_lead (hL τ hτ) hr y.2 (endRotation_shiftEnd_one k _) fun s hs =>
      hrF.right s hs R le_rfl)
  have hN : ∀ τ ∈ Icc (0 : ℝ) 1, IsFrameTurn θm θp (V τ) R' ∧ ∃ Km Kp, IsTamedField θm θp
      (fun p => V τ p * lead r (L τ) p * Ring.inverse (V τ p)) Km Kp := fun τ hτ => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hV τ hτ
    exact ⟨⟨h₁, h₂, h₃, _, _, h₄⟩, h₅⟩
  -- near the tori nothing moves
  have hΨz : ∀ z ∈ torus (range ∘ a) ∪ torus (range ∘ b), Ψ =ᶠ[𝓝 z] id :=
    fun z hz => eventually_nhdsSet_iff_forall.1 hΨ' z hz
  have hmap : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 ∨ R ≤ |p.2| →
      r.map p ∈ torus (range ∘ a) ∪ torus (range ∘ b) := fun p hp h => by
    obtain ⟨s, t⟩ := p
    rcases h with h | h | h
    · obtain rfl : s = 0 := h
      exact .inr (map_edge_mem hr t).2
    · obtain rfl : s = 1 := h
      exact .inl (map_edge_mem hr t).1
    · rcases le_abs.1 h with h | h
      · exact .inl ((hrF.right s hp.1 t h).1 ▸ y.2.1)
      · exact .inl ((hrF.left s hp.1 t (le_neg_of_le_neg h)).1 ▸ x.2.1)
  have hone := hV₁ fun p hp h => by
    have e : diffeoDeriv Ψ (r.map p) = 1 := ((hΨz _ (hmap p hp h)).mfderiv_eq
      (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))).trans mfderiv_id
    have e' : GLUB.flatPath (L 1) p.1 (r.map p) = Gauge.mulI d :=
      ContinuousLinearMap.ext fun v => by
        have h : diffeoDeriv Ψ (r.map p) (GLUB.flatPath (L 1) p.1 (r.map p) v) =
          Complex.I • diffeoDeriv Ψ (r.map p) v := hi p.1 (r.map p) v
        rwa [e] at h
    show (r.coframe p).comp ((GLUB.flatPath (L 1) p.1 (r.map p)).comp (r.frame p)) = _
    rw [e']
    exact lead_complexPath_eq (hr.2.1 p hp).2 (hrF.map_smul_I p hp)
  have hzero : ∀ p ∈ strip, V 0 p * lead r (L 0) p = Gauge.mulI d * V 0 p := fun p hp => by
    rw [hκ₀ p hp, hV₀ p hp, one_mul, mul_one]
  obtain ⟨hreal, htrans⟩ := transportSign_withFrame hrF hRR hr hSs hLc (fun τ hτ => (hL τ hτ).1) hVc
    hN hzero fun p hp => (hone p hp).1
  refine ⟨r, hr, hreal, fun f g σ hf hg hσ => ?_⟩
  -- the turned representatives
  let q (τ : ℝ) := withFrame r (V τ) r.potential
  have hq : ∀ τ ∈ Icc (0 : ℝ) 1, (q τ).IsOver φ := fun τ hτ =>
    (hN τ hτ).1.isOver hrF hRR hr hr.2.2.2.1 hSs
  have hfam : StripRep.IsContinuousFamily q x y := by
    have hl : ∀ {t : ℝ}, t ≤ -R' → t ≤ -R := fun ht => ht.trans (neg_le_neg hRR)
    refine isContinuousFamily_withFrame (R := R') hr hVc
      (hr.2.2.2.1.continuousOn.comp continuousOn_snd fun a ha => ha.2) (fun s hs t =>
        ⟨fun ht => (hrF.left s hs t (hl ht)).1, fun ht => (hrF.right s hs t (hRR.trans ht)).1⟩)
      (fun s hs t => ⟨fun ht => (hrF.left s hs t (hl ht)).2.trans
        (hrF.left s hs _ (hl le_rfl)).2.symm, fun ht => (hrF.right s hs t (hRR.trans ht)).2.trans
          (hrF.right s hs _ hRR).2.symm⟩)
      (fun τ hτ => (hN τ hτ).1.isStill) fun τ _ s _ t => ?_
    have hR₁ := hrF.one_le.trans hRR
    exact ⟨fun ht => ((hSs s t).1 (ht.trans (neg_le_neg hR₁))).trans
      ((hSs s _).1 (neg_le_neg hR₁)).symm, fun ht => ((hSs s t).2 (hR₁.trans ht)).trans
        ((hSs s _).2 hR₁).symm⟩
  have hf' : f.IsFraming ((q 0).operator (complexPath d _)) (stripSections d) (stripTargets d)
      (stripForms d) := by
    rwa [operator_withFrame_eq hrF hr (hN 0 h0).1.isUnit hzero]
  have hg' : g.IsFraming ((q 1).operator (complexPath d _)) (stripSections d) (stripTargets d)
      (stripForms d) := by
    rwa [operator_withFrame_eq hrF hr (hN 1 h1).1.isUnit fun p hp => (hone p hp).1]
  have hT := (discOrientation ha hb hab).sign_transport φ (fun _ => complexPath d _) q f g σ
    (fun τ hτ => ⟨hI, hq τ hτ⟩) continuousOn_const hfam hf' hg' (htrans f g σ hf hg hσ)
  -- the signs at the two ends
  have hsgn := (isSignSystem_stripSigns d).isModelSign
  have hΨT : ∀ T ⊆ torus (range ∘ a) ∪ torus (range ∘ b), Ψ '' T = T := fun T hT =>
    (image_congr fun z hz => hΨ.apply_eq (hT hz)).trans (image_id _)
  have hρ : (pushRep Ψ r).IsOver φ := by
    have h := isOver_pushRep (hΨT _ subset_union_left) (hΨT _ subset_union_right)
      (hΨ.apply_eq (.inl x.2.1)) (hΨ.apply_eq (.inl y.2.1)) hr
    rwa [classImage_eq_self hΨ] at h
  have e₁ : (discOrientation ha hb hab).sign φ (complexPath d _) (pushRep Ψ r) g =
      (discOrientation ha hb hab).sign φ (complexPath d _) (q 1) g :=
    orientationSign_pushRep hI hF hsgn (hN 1 h1).1 hrF hRR hr hSs hi (fun p hp => (hone p hp).1)
      (fun p hp => (hone p hp).2) hΨz hρ hg
  have e₀ : (discOrientation ha hb hab).sign φ (complexPath d _) (q 0) f =
      (discOrientation ha hb hab).sign φ (L 0) r f := by
    rw [h₀] at hf ⊢
    exact ((orientationSign_complexPath hI hF (hq 0 h0) hsgn (hrF.withFrame_of_one hV₀).isGauge
      hf').trans (gaugeSign_one _ _ _)).trans ((orientationSign_complexPath hI hF hr hsgn
        hrF.isGauge hf).trans (gaugeSign_one _ _ _)).symm
  rw [e₁, hT, e₀]

end Loops

end RefinedNotions.SignedNaturality

end

/-
Tubular bands of the loops of a crossingless link, and the values of parallel copies.
-/
import Canon.Lemmas.Skein.CoreFraming
import Canon.Lemmas.Skein.Cores
import Canon.Lemmas.Skein.Pushoff
import Canon.Lemmas.Skein.RogerYang.Independence.Model

/-!
# Bands of loops and parallel copies

The loops of a crossingless link have tubular bands in any neighbourhoods of their projections,
made in a model of the punctured surface.  Every level of a band is isotopic to the core in the
model, so for an essential link it bounds no disc, is not peripheral and has the value of the
loop, the length function being invariant under homotopy.

## Main results

* `Skein.RogerYang.loopValue_eq_of_homotopic`: homotopic curves which bound no disc free of
  punctures have equal values.
* `Skein.RogerYang.not_exists_freeDisc`: an essential curve of the model bounds no such disc.
* `Skein.RogerYang.Link.IsCrossingless.exists_bands`: the bands.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace Surface Teichmuller

noncomputable section

universe u v

namespace Skein.RogerYang

/-- Homotopic closed curves have the same lengths. -/
theorem lengthFunction_eq_of_homotopic {S : Type*} [TopologicalSpace S] {γ γ' : C(Circle, S)}
    (h : γ.Homotopic γ') (x : FiniteAreaSpace S) :
    FiniteAreaSpace.lengthFunction γ x = FiniteAreaSpace.lengthFunction γ' x := by
  have key : ∀ p, FiniteAreaSpace.straightenedLengths p γ =
      FiniteAreaSpace.straightenedLengths p γ' := fun p => by
    ext r
    exact ⟨fun ⟨c, l, hc, hl, hr⟩ => ⟨c, l, hc.trans h, hl, hr⟩,
      fun ⟨c, l, hc, hl, hr⟩ => ⟨c, l, hc.trans h.symm, hl, hr⟩⟩
  simp only [FiniteAreaSpace.lengthFunction, key]

/-- A periodic square of points gives two homotopic closed curves. -/
theorem exists_homotopic_of_periodic {X : Type*} [TopologicalSpace X] {f : ℝ × ℝ → X}
    (hf : Continuous f) (hp : ∀ u, Function.Periodic (fun s => f (s, u)) 1) :
    ∃ γ₀ γ₁ : C(Circle, X), (∀ s, γ₀ (Circle.exp (2 * Real.pi * s)) = f (s, 0)) ∧
      (∀ s, γ₁ (Circle.exp (2 * Real.pi * s)) = f (s, 1)) ∧ γ₀.Homotopic γ₁ := by
  let g : C(unitInterval × ℝ, X) := ⟨fun x => f (x.2, x.1), hf.comp (by fun_prop)⟩
  have hg : Function.FactorsThrough g stripToCylinder := by
    intro a b hab
    simp only [stripToCylinder, ContinuousMap.coe_mk, Prod.mk.injEq, Circle.exp_eq_exp] at hab
    obtain ⟨h1, m, hm⟩ := hab
    have h2 : a.2 = b.2 + m := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by linarith)
    change f (a.2, a.1) = f (b.2, b.1)
    rw [h1, h2]
    simpa using ((hp b.1).int_mul m) b.2
  let G : C(unitInterval × Circle, X) := isQuotientMap_stripToCylinder.lift g hg
  have hG : ∀ (u : unitInterval) (s : ℝ), G (u, Circle.exp (2 * Real.pi * s)) = f (s, u) :=
    fun u s => congrArg (fun φ : C(unitInterval × ℝ, X) => φ (u, s))
      (isQuotientMap_stripToCylinder.lift_comp g hg)
  exact ⟨G.comp ⟨fun z => (0, z), by fun_prop⟩, G.comp ⟨fun z => (1, z), by fun_prop⟩,
    fun s => hG 0 s, fun s => hG 1 s, ⟨⟨G, fun _ => rfl, fun _ => rfl⟩⟩⟩

/-- **Values of homotopic curves.**  Two closed curves of the surface which are homotopic and
bound no disc free of punctures have the same value. -/
theorem loopValue_eq_of_homotopic {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    {ι : S → Sbar} (hι : Function.Injective ι) {γ γ' : C(Circle, S)} (h : γ.Homotopic γ')
    {k k' : ℝ → Sbar} (hk : ∀ s, ι (γ (Circle.exp (2 * Real.pi * s))) = k s)
    (hk' : ∀ s, ι (γ' (Circle.exp (2 * Real.pi * s))) = k' s)
    (hd : ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range k ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι)
    (hd' : ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range k' ∧ d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι)
    (x : DecoratedSpace ι) : loopValue x k = loopValue x k' := by
  have huniq : ∀ {k : ℝ → Sbar} {γ : C(Circle, S)},
      (∀ s, ι (γ (Circle.exp (2 * Real.pi * s))) = k s) →
      ∀ e : (∃ c : C(Circle, S), ∀ s, ι (c (Circle.exp (2 * Real.pi * s))) = k s),
        e.choose = γ := by
    intro k γ hk e
    ext z
    obtain ⟨s, rfl⟩ := Circle.exists_exp_two_pi_mul z
    exact hι ((e.choose_spec s).trans (hk s).symm)
  unfold loopValue
  rw [if_neg hd, if_neg hd', dif_pos ⟨γ, hk⟩, dif_pos ⟨γ', hk'⟩, huniq hk, huniq hk',
    lengthFunction_eq_of_homotopic h]

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {U : Opens Sbar}
  {S₀ : Type v} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [T2Space S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [BoundarylessManifold (𝓡∂ 2) S₀] (Φ : U ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ S₀)

omit [BoundarylessManifold (𝓡∂ 2) S₀] in
/-- A smooth curve of the model which bounds no smooth disc bounds no disc of the closed surface
free of punctures. -/
theorem not_exists_freeDisc (o₀ : Manifold.Orientation (𝓡∂ 2) S₀) {C : Set S₀}
    (hC : IsSmoothSimpleClosedCurve C) (hd : ¬ BoundsSmoothDisk C) :
    ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = modelMap Φ '' C ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range (Subtype.val : U → Sbar) := by
  rintro ⟨d, hde, hdC, hdU⟩
  have hmem : ∀ z, ∃ y, modelMap Φ y = d z := fun z => by
    rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with hz | hz
    · exact (Set.ext_iff.1 (range_modelMap Φ) (d z)).2 (hdU ⟨z, hz, rfl⟩)
    · obtain ⟨y, -, hy⟩ : d z ∈ modelMap Φ '' C := hdC ▸ mem_image_of_mem d hz
      exact ⟨y, hy⟩
  choose f hf using hmem
  have hι := (isOpenEmbedding_modelMap Φ).isEmbedding
  have hfd : modelMap Φ ∘ f = d := funext hf
  have hfe : IsEmbedding f := by
    have h1 : IsEmbedding (modelMap Φ ∘ f) := by rw [hfd]; exact hde
    exact IsEmbedding.of_comp (hι.continuous_iff.2 h1.continuous) hι.continuous h1
  refine not_boundsDisk_of_isSmoothSimpleClosedCurve o₀ hC hd ⟨f, hfe, ?_⟩
  exact image_injective.2 hι.injective (by rw [← image_comp, hfd, hdC])

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] {g n p q : ℕ}
  {L : Link (range (Subtype.val : U → Sbar))ᶜ}
  {k : Fin p → ℝ × ℝ → Sbar × ℝ} {w : Fin q → ℝ × ℝ → Sbar × ℝ}

/-- **The bands of the loops.**  An essential crossingless link has tubular bands around its loops
in any neighbourhoods of their projections.  Their levels are smooth curves of the model which
bound no smooth disc and are not peripheral, and they have the values of the loops. -/
theorem Link.IsCrossingless.exists_bands (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
    (hU : IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hL : L.IsCrossingless k w)
    (he : IsEssentialParam L k w) {O : Fin p → Set Sbar}
    (hO : ∀ i, IsOpen (O i)) (hkO : ∀ i, coreSet (k i) ⊆ O i) :
    ∃ A : Fin p → ℝ × ℝ → Sbar,
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (A i)) ∧
      (∀ i s t, A i (s + 1, t) = A i (s, t)) ∧
      (∀ i s t, |t| ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (A i) (s, t))) ∧
      (∀ i s t s' t', |t| ≤ 1 → |t'| ≤ 1 → A i (s, t) = A i (s', t') →
        t = t' ∧ ∃ m : ℤ, s' = s + m) ∧
      (∀ i s t, |t| ≤ 1 → A i (s, t) ∈ O i ∧ A i (s, t) ∈ range (Subtype.val : U → Sbar)) ∧
      (∀ i s, A i (s, 0) = (k i (s, 0)).1) ∧
      ∀ i t, |t| ≤ 1 →
        IsSmoothSimpleClosedCurve (modelMap Φ ⁻¹' range fun s => A i (s, t)) ∧
        ¬ BoundsSmoothDisk (modelMap Φ ⁻¹' range fun s => A i (s, t)) ∧
        ¬ IsPeripheralLoop (modelMap Φ ⁻¹' range fun s => A i (s, t)) ∧
        ∀ x : DecoratedSpace (Subtype.val : U → Sbar),
          loopValue x (fun s => A i (s, t)) = loopValue x fun s => (k i (s, 0)).1 := by
  choose γ hγs hγp hγd hγi hγe hγr using fun i => hL.exists_modelCurve Φ i
  have hι := isOpenEmbedding_modelMap Φ
  have hcore : Fibred.IsCoreSystem (𝓡∂ 2) γ := by
    refine ⟨hγs, fun i => hγp i, fun i s => Manifold.clm_real_injective_of_ne_zero
      (E := EuclideanSpace ℝ (Fin 2)) (hγd i s), fun i j s s' e => ?_,
      fun i s => BoundarylessManifold.isInteriorPoint⟩
    exact hL.core_eq_imp ((hγe i s).symm.trans ((congrArg _ e).trans (hγe j s')))
  obtain ⟨b, hb, hbc⟩ := hcore.exists_isBandFamily_of_orientation finrank_euclideanSpace_fin o₀
  -- the width of the bands
  have hρ : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ ∀ s t, |t| ≤ ρ → modelMap Φ (b i (s, t)) ∈ O i := fun i => by
    obtain ⟨ρ, hρ, h⟩ := CoreFraming.exists_pos_forall_mem_of_window
      ((hO i).preimage (hι.continuous.comp (hb.1 i).continuous))
      (fun s t => by simp only [mem_preimage, Function.comp_apply, hb.2.1])
      (s₀ := 0) (δ := 1 / 2) (fun s _ => by
        show modelMap Φ (b i (s, 0)) ∈ O i
        rw [hbc, hγe]
        exact hkO i (mem_range_self s))
    refine ⟨ρ, hρ, fun s t ht => h s t ?_ ht⟩
    rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    exact Real.neg_one_le_cos _
  choose ρ hρ hρO using hρ
  set r : Fin p → ℝ := fun i => min (ρ i) (1 / 2) with hr
  have hr0 : ∀ i, 0 < r i := fun i => lt_min (hρ i) (by norm_num)
  have hrt : ∀ i {t : ℝ}, |t| ≤ 1 → |r i * t| ≤ r i := fun i t ht => by
    rw [abs_mul, abs_of_pos (hr0 i)]
    exact mul_le_of_le_one_right (hr0 i).le ht
  have hhalf : ∀ i {t : ℝ}, |t| ≤ 1 → |r i * t| ≤ 1 / 2 := fun i t ht =>
    (hrt i ht).trans (min_le_right _ _)
  have hone : ∀ i {t : ℝ}, |t| ≤ 1 → |r i * t| ≤ 1 := fun i t ht =>
    (hhalf i ht).trans (by norm_num)
  let A : Fin p → ℝ × ℝ → Sbar := fun i x => modelMap Φ (b i (x.1, r i * x.2))
  have hlevel : ∀ i t, (modelMap Φ ⁻¹' range fun s => A i (s, t)) = bandLevel (b i) (r i * t) :=
    fun i t => by
      rw [show (fun s => A i (s, t)) = modelMap Φ ∘ fun s => b i (s, r i * t) from rfl, range_comp,
        hι.injective.preimage_image]
      rfl
  have hlevel0 : ∀ i, bandLevel (b i) 0 = modelMap Φ ⁻¹' coreSet (k i) := fun i => by
    rw [← hγr i]
    exact congrArg range (funext (hbc i))
  refine ⟨A, fun i => ?_, fun i s t => congrArg (modelMap Φ) (hb.2.1 i s _), fun i s t ht => ?_,
    fun i s t s' t' ht ht' e => ?_, fun i s t ht => ⟨?_, range_modelMap Φ ▸ mem_range_self _⟩,
    fun i s => ?_, fun i t ht => ?_⟩
  · exact (contMDiff_modelMap Φ).comp ((hb.1 i).comp
      (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd))))
  · have hw : (fun x : ℝ × ℝ => b i (x.1, r i * x.2)) = b i ∘ widthAffine 0 (r i) := by
      funext ⟨a, c⟩
      simp
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (fun x : ℝ × ℝ => b i (x.1, r i * x.2))
        (s, t) :=
      hw ▸ ((hb.1 i).comp (contDiff_widthAffine 0 (r i)).contMDiff).mdifferentiableAt (by simp)
    rw [show A i = modelMap Φ ∘ fun x : ℝ × ℝ => b i (x.1, r i * x.2) from rfl,
      mfderiv_comp (s, t) ((contMDiff_modelMap Φ).mdifferentiableAt (by simp)) hd]
    refine (injective_mfderiv_modelMap Φ _).comp ?_
    rw [hw]
    refine injective_mfderiv_comp_widthAffine (hb.1 i) 0 (hr0 i).ne' (s, t) ?_
    rw [widthAffine_apply, zero_add]
    exact hb.2.2.1 i s _ (hone i ht)
  · obtain ⟨-, h1, h2⟩ := hb.2.2.2.1 i i s _ s' _ (hone i ht) (hone i ht') (hι.injective e)
    exact ⟨mul_left_cancel₀ (hr0 i).ne' h1, h2⟩
  · exact hρO i s _ ((hrt i ht).trans (min_le_left _ _))
  · show modelMap Φ (b i (s, r i * 0)) = _
    rw [mul_zero, hbc, hγe]
  · have hiso := smoothIsotopic_bandLevel_zero hb i (hhalf i ht)
    obtain ⟨hcd, hcp⟩ := hL.not_boundsSmoothDisk_and_not_isPeripheralLoop Φ hU he i
    rw [← hlevel0] at hcd hcp
    have hsimple := isSmoothSimpleClosedCurve_bandLevel hb i (hone i ht)
    have hnd : ¬ BoundsSmoothDisk (bandLevel (b i) (r i * t)) := fun h =>
      hcd (hiso.boundsSmoothDisk h)
    refine ⟨hlevel i t ▸ hsimple, hlevel i t ▸ hnd, hlevel i t ▸ fun h => ?_, fun x => ?_⟩
    · obtain ⟨φ, hφ⟩ := hiso.exists_diffeomorph
      exact hcp (hφ ▸ h.image_homeomorph φ.toHomeomorph)
    · -- the level moves to the core
      obtain ⟨γ₁, γ₀, h1, h0, hhom⟩ := exists_homotopic_of_periodic
        (f := fun x : ℝ × ℝ => Φ.symm (b i (x.1, r i * t * (1 - x.2))))
        (Φ.symm.continuous.comp ((hb.1 i).continuous.comp (by fun_prop)))
        (fun u s => congrArg Φ.symm (hb.2.1 i s _))
      refine loopValue_eq_of_homotopic Subtype.val_injective hhom (fun s => ?_) (fun s => ?_)
        ?_ ?_ x
      · rw [h1]
        show modelMap Φ _ = A i (s, t)
        simp [A]
      · rw [h0]
        show modelMap Φ _ = _
        simp [hbc, hγe]
      · have h := not_exists_freeDisc Φ o₀ hsimple hnd
        rwa [show modelMap Φ '' bandLevel (b i) (r i * t) = range fun s => A i (s, t) from
          (range_comp (modelMap Φ) fun s => b i (s, r i * t)).symm] at h
      · rintro ⟨d, hd, hdC, hdU⟩
        refine he.2.2 i ⟨d, hd, hdC, ?_⟩
        rw [← sdiff_eq, sdiff_eq_empty.2 hdU]
        exact subsingleton_empty

end Skein.RogerYang

end

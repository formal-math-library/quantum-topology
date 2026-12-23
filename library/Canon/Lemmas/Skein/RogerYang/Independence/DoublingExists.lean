/-
Every reduced crossingless link has a doubling, and its square is a product of loop values.
-/
import Canon.Lemmas.Skein.Peripheral.TwoDiscs
import Canon.Lemmas.Skein.RogerYang.Independence.ArcCore
import Canon.Lemmas.Skein.RogerYang.Independence.ArcLoop
import Canon.Lemmas.Skein.RogerYang.Independence.DiscArc
import Canon.Lemmas.Skein.RogerYang.Independence.Doubling
import Canon.Lemmas.Skein.RogerYang.Independence.DoublingBands
import Canon.Lemmas.Skein.RogerYang.Independence.Main

/-!
# Doublings of reduced links

An essential crossingless link with simple ends has a doubling: bands around its loops and discs
around its arcs.  Its doubled system is made of two copies of each loop and one loop around each
arc, none bounding a disc free of punctures, and none peripheral unless the surface is the sphere
with three punctures.  The square of the value of the link times the horocycle lengths at its
ends is `∏ ℓ_i ^ 2 * ∏ (m_j + 2)` in the values of these curves.

## Main results

* `Skein.RogerYang.exists_doublingDisc`: the disc around an arc and its loop.
* `Skein.RogerYang.Link.IsCrossingless.exists_doubling`: the doubling.
-/

open scoped Manifold ContDiff
open Set Topology TopologicalSpace Surface Teichmuller

noncomputable section

universe u v

namespace Skein.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- The linear equivalence of the plane carrying the unit circle to the ellipse. -/
def ellipseEquiv : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := ellipseMap
      map_add' := fun z w => Complex.ext (by simp [ellipseMap, mul_add])
        (by simp [ellipseMap, add_div])
      map_smul' := fun t z => Complex.ext (by simp [ellipseMap]; ring)
        (by simp [ellipseMap]; ring)
      invFun := fun z => ⟨z.re / 2, 2 * z.im⟩
      left_inv := fun z => Complex.ext (by simp [ellipseMap]) (by simp [ellipseMap]; ring)
      right_inv := fun z => Complex.ext (by simp [ellipseMap]; ring) (by simp [ellipseMap]) }

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] in
/-- The loop of a disc is the image of the circle under the linear map. -/
theorem range_arcLoop (e : ℂ → Sbar) :
    range (arcLoop e) = e '' (ellipseMap '' Metric.sphere 0 1) := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨(Circle.exp (2 * Real.pi * t) : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _),
      rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Circle.exists_exp_two_pi_mul ⟨z, hz⟩
    refine ⟨t, ?_⟩
    show e (ellipsePoint _) = _
    rw [ht]
    rfl

variable {U : Opens Sbar}
  {S₀ : Type v} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀] [T2Space S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] (Φ : U ≃ₘ^∞⟮𝓡 2, 𝓡∂ 2⟯ S₀) {g n p q : ℕ}

/-- **The disc around an arc.**  In a neighbourhood of a regular arc between two punctures, a
smooth plane with the arc inside and no other puncture than its ends, whose frontier is a smooth
loop with the value `h h' λ² - 2`.  In the model the loop bounds no disc, and it is peripheral only
on the sphere with three punctures. -/
theorem exists_doublingDisc (hU : IsPuncturedSurface (Subtype.val : U → Sbar) g n)
    (hgn : 2 < 2 * g + n) {k : ℝ → Sbar} (hk : IsRegularArc k 0 1)
    (h₀ : k 0 ∉ range (Subtype.val : U → Sbar)) (h₁ : k 1 ∉ range (Subtype.val : U → Sbar))
    (hin : ∀ t ∈ Ioo (0 : ℝ) 1, k t ∈ range (Subtype.val : U → Sbar)) {P : Set Sbar}
    (hP : IsOpen P) (hkP : k '' Icc 0 1 ⊆ P) :
    ∃ (e : ℂ → Sbar) (ℓ : ℝ → Sbar), IsOpenEmbedding e ∧ ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e ∧
      (∀ z, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, k t ∈ range e) ∧
      range e ∩ (range (Subtype.val : U → Sbar))ᶜ ⊆ {k 0, k 1} ∧ closure (range e) ⊆ P ∧
      frontier (range e) = range ℓ ∧ ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ ℓ ∧ Function.Periodic ℓ 1 ∧
      (∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) ℓ t ≠ 0) ∧ (∀ t t', ℓ t = ℓ t' → ∃ z : ℤ, t' = t + z) ∧
      (∀ t, ℓ t ∈ P ∧ ℓ t ∈ range (Subtype.val : U → Sbar)) ∧
      (∀ x : DecoratedSpace (Subtype.val : U → Sbar),
        endLength x (k 0) * endLength x (k 1) * arcValue x k ^ 2 = loopValue x ℓ + 2) ∧
      (¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
        d '' {z | ‖(z : ℂ)‖ = 1} = range ℓ ∧
        d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range (Subtype.val : U → Sbar)) ∧
      ¬ BoundsSmoothDisk (modelMap Φ ⁻¹' range ℓ) ∧
      (IsPeripheralLoop (modelMap Φ ⁻¹' range ℓ) → g = 0 ∧ n = 3) := by
  obtain ⟨e₀, he₀, hsm₀, hd₀, heP, hm₁, hp₁, himg, hV⟩ := exists_arcDisc hU hk h₀ h₁ hin hP hkP
  obtain ⟨e, he, hsm, hd, hre⟩ :=
    Independence.exists_openEmbedding_range_eq_image he₀ hsm₀ hd₀ ellipseEquiv
  obtain ⟨hℓs, hℓd⟩ := contMDiff_arcLoop hsm₀ hd₀
  have hball : closure (ellipseMap '' Metric.ball 0 1) = ellipseMap '' Metric.closedBall 0 1 := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact (ellipseEquiv.toHomeomorph.image_closure _).symm
  have hre' : range e = e₀ '' (ellipseMap '' Metric.ball 0 1) := hre
  have hcl : closure (range e) = e₀ '' (ellipseMap '' Metric.closedBall 0 1) := by
    rw [hre', ← image_closure_of_isCompact (hball ▸ (isCompact_closedBall (0 : ℂ) 1).image
      continuous_ellipseMap) he₀.continuous.continuousOn, hball]
  have hfr : frontier (range e) = range (arcLoop e₀) := by
    rw [frontier, hcl, he.isOpen_range.interior_eq, hre', range_arcLoop,
      ← Set.image_sdiff he₀.injective,
      ← Set.image_sdiff (f := ellipseMap) ellipseEquiv.injective,
      Metric.closedBall_sdiff_ball]
  have hℓmem : ∀ t, arcLoop e₀ t ∈ range (Subtype.val : U → Sbar) := fun t =>
    (hV _).2 (ellipsePoint_ne _)
  -- the disc of the loop holds both ends
  let f₁ : C(Metric.closedBall (0 : ℂ) 1, Sbar) :=
    ⟨fun z => e₀ (ellipseMap z),
      he₀.continuous.comp (continuous_ellipseMap.comp continuous_subtype_val)⟩
  have hf₁ : IsEmbedding f₁ := (f₁.continuous.isClosedEmbedding fun a b h =>
    Subtype.ext (ellipseEquiv.injective (he₀.injective h))).isEmbedding
  have hf₁s : f₁ '' {z | ‖(z : ℂ)‖ = 1} = range (arcLoop e₀) := by
    rw [range_arcLoop]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨z, Metric.sphere_subset_closedBall hz⟩, mem_sphere_zero_iff_norm.1 hz, rfl⟩
  have hends : ∀ r : ℝ, |r| = 1 → e₀ r ∈ range f₁ := fun r hr => by
    have hn : ‖((r / 2 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, hr]
      norm_num
    refine ⟨⟨((r / 2 : ℝ) : ℂ), mem_closedBall_zero_iff.2 hn⟩, ?_⟩
    show e₀ _ = e₀ _
    congr 1
    apply Complex.ext <;> simp [ellipseMap]; ring
  have hk₀ : k 0 ∈ range f₁ := hm₁ ▸ by simpa using hends (-1) (by norm_num)
  have hk₁ : k 1 ∈ range f₁ := hp₁ ▸ by simpa using hends 1 (by norm_num)
  have hk01 : k 0 ≠ k 1 := fun h => zero_ne_one
    (hk.injOn (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) h)
  have hV₁ : range f₁ ∩ (range (Subtype.val : U → Sbar))ᶜ ⊆ {k 0, k 1} := by
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    have h : ¬(ellipseMap z ≠ -1 ∧ ellipseMap z ≠ 1) := fun h => hz ((hV _).2 h)
    rw [not_and_or, not_not, not_not] at h
    show e₀ (ellipseMap z) ∈ _
    rcases h with h | h <;> rw [h]
    · exact Or.inl hm₁
    · exact Or.inr hp₁
  -- a second disc with at most one puncture covers the rest of the sphere
  have hcover : ∀ f : Metric.closedBall (0 : ℂ) 1 → Sbar, IsEmbedding f →
      f '' {z | ‖(z : ℂ)‖ = 1} = range (arcLoop e₀) → range f ≠ range f₁ →
      g = 0 ∧ ((range (Subtype.val : U → Sbar))ᶜ : Set Sbar) ⊆
        {k 0, k 1} ∪ (range f ∩ (range (Subtype.val : U → Sbar))ᶜ) := fun f hf hfs hne => by
    obtain ⟨hg, huniv⟩ :=
      hU.1.eq_zero_and_union_eq_univ_of_discs hf hf₁ (hfs.trans hf₁s.symm) hne
    refine ⟨hg, fun y hy => ?_⟩
    rcases (huniv.symm ▸ mem_univ y : y ∈ range f ∪ range f₁) with h | h
    · exact Or.inr ⟨h, hy⟩
    · exact Or.inl (hV₁ ⟨h, hy⟩)
  have hfree : ¬∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = range (arcLoop e₀) ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range (Subtype.val : U → Sbar) := by
    rintro ⟨d, hde, hdC, hdU⟩
    have hsub : range d ⊆ range (Subtype.val : U → Sbar) := by
      rintro _ ⟨z, rfl⟩
      rcases (mem_closedBall_zero_iff.1 z.2).lt_or_eq with h | h
      · exact hdU ⟨z, h, rfl⟩
      · obtain ⟨t, ht⟩ : d z ∈ range (arcLoop e₀) := hdC ▸ mem_image_of_mem d h
        exact ht ▸ hℓmem t
    obtain ⟨hg, hsub'⟩ := hcover d hde hdC fun h => h₀ (hsub (h ▸ hk₀))
    have hcard : ((range (Subtype.val : U → Sbar))ᶜ : Set Sbar).ncard ≤ 2 := by
      refine (ncard_le_ncard (hsub'.trans ?_) (toFinite _)).trans (ncard_pair hk01).le
      exact union_subset subset_rfl fun y hy => absurd (hsub hy.1) hy.2
    rw [hU.2.2.2] at hcard
    omega
  have hfull : modelMap Φ '' (modelMap Φ ⁻¹' range (arcLoop e₀)) = range (arcLoop e₀) := by
    rw [image_preimage_eq_iff, range_modelMap]
    rintro _ ⟨t, rfl⟩
    exact hℓmem t
  refine ⟨e, arcLoop e₀, he, hsm, hd, fun t ht => ?_, ?_, ?_, hfr, hℓs, fun t => ?_, fun t h => ?_,
    fun t t' h => ?_, fun t => ⟨heP (mem_range_self _), hℓmem t⟩, fun x => ?_, hfree,
    fun h => hfree ?_, fun h => ?_⟩
  · obtain ⟨r, hr, hrt⟩ : ∃ r ∈ Icc (-1 : ℝ) 1, e₀ r = k t := by
      rcases ht.1.eq_or_lt with rfl | h0
      · exact ⟨-1, ⟨le_rfl, by norm_num⟩, by simpa using hm₁⟩
      rcases ht.2.eq_or_lt with rfl | h1
      · exact ⟨1, ⟨by norm_num, le_rfl⟩, by simpa using hp₁⟩
      · obtain ⟨r, hr, hrt⟩ : k t ∈ (fun r : ℝ => e₀ r) '' Ioo (-1) 1 :=
          himg ▸ mem_image_of_mem k ⟨h0, h1⟩
        exact ⟨r, Ioo_subset_Icc_self hr, hrt⟩
    rw [hre', ← hrt]
    refine ⟨_, ⟨((r / 2 : ℝ) : ℂ), mem_ball_zero_iff.2 ?_, ?_⟩, rfl⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hr.1, hr.2]
    · apply Complex.ext <;> simp [ellipseMap]; ring
  · rw [hre']
    rintro _ ⟨⟨_, ⟨z, hz, rfl⟩, rfl⟩, hy⟩
    exact hV₁ ⟨⟨⟨z, Metric.ball_subset_closedBall hz⟩, rfl⟩, hy⟩
  · rw [hcl]
    rintro _ ⟨z, -, rfl⟩
    exact heP (mem_range_self z)
  · simp [arcLoop, mul_add, Circle.exp_add]
  · exact hℓd t (congrArg (fun D : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => D 1) h)
  · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (ellipsePoint_injective (he₀.injective h)).symm
    exact ⟨m, mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) (by rw [hm]; ring)⟩
  · rw [← horocycle_mul_arcValue_sq hU he₀ hV himg x (v := ⟨k 0, h₀⟩) (v' := ⟨k 1, h₁⟩) hm₁.symm
      hp₁.symm, Complex.ofReal_mul]
    simp only [endLength, dif_pos h₀, dif_pos h₁]
  · obtain ⟨f, hf, hfC⟩ := h.boundsDisk
    refine ⟨⟨modelMap Φ ∘ f, (isOpenEmbedding_modelMap Φ).continuous.comp hf.continuous⟩,
      (isOpenEmbedding_modelMap Φ).isEmbedding.comp hf, ?_, ?_⟩
    · show (modelMap Φ ∘ f) '' _ = _
      rw [image_comp, hfC, hfull]
    · rintro _ ⟨z, -, rfl⟩
      exact range_modelMap Φ ▸ mem_range_self (f z)
  · obtain ⟨v, hv⟩ := (isPeripheralLoop_iff_modelMap Φ hU).1 h
    rw [hfull] at hv
    obtain ⟨-, f, hf, hfC, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 hv
    obtain ⟨hg, hsub⟩ := hcover f hf hfC fun h => hk01 (by
      have h0 : k 0 ∈ range f ∩ (range (Subtype.val : U → Sbar))ᶜ := ⟨h ▸ hk₀, h₀⟩
      have h1 : k 1 ∈ range f ∩ (range (Subtype.val : U → Sbar))ᶜ := ⟨h ▸ hk₁, h₁⟩
      rw [hfV] at h0 h1
      exact (mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 h1).symm)
    rw [hfV] at hsub
    have hcard : ((range (Subtype.val : U → Sbar))ᶜ : Set Sbar).ncard ≤ 3 :=
      (ncard_le_ncard hsub (toFinite _)).trans ((ncard_union_le _ _).trans
        (by rw [ncard_pair hk01, ncard_singleton]))
    rw [hU.2.2.2] at hcard
    exact ⟨hg, by omega⟩

variable [BoundarylessManifold (𝓡∂ 2) S₀]
  {L : Link (range (Subtype.val : U → Sbar))ᶜ}
  {k : Fin p → ℝ × ℝ → Sbar × ℝ} {w : Fin q → ℝ × ℝ → Sbar × ℝ}

/-- **The doubling of a reduced link.**  An essential crossingless link with simple ends has a
doubling whose doubled system consists of smooth simple closed curves, each bounding no smooth
disc in the model and, unless the surface is the sphere with three punctures, not peripheral;
every subfamily is an essential system of loops then.  The square of the value of the link times
the horocycle lengths at its ends is a product of their values plus `0` or `2`. -/
theorem Link.IsCrossingless.exists_doubling (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
    (hU : IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hgn : 2 < 2 * g + n)
    (hL : L.IsCrossingless k w) (he : IsEssentialParam L k w)
    (hw : Span.HasSimpleEnds w) :
    ∃ (A : Fin p → ℝ × ℝ → Sbar) (e : Fin q → ℂ → Sbar) (γ : Fin (p + p + q) → ℝ → Sbar)
      (t : Fin (p + p + q) → ℂ),
      ArcDetermined.IsDoubling (range (Subtype.val : U → Sbar))ᶜ k w A e ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (γ i)) ∧ (∀ i, Function.Periodic (γ i) 1) ∧
      (∀ i s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (γ i) s ≠ 0) ∧
      (∀ i j s s', γ i s = γ j s' → i = j ∧ ∃ z : ℤ, s' = s + z) ∧
      (∀ i s, γ i s ∈ range (Subtype.val : U → Sbar)) ∧
      (⋃ i, range (γ i)) = ArcDetermined.doubledSet A e ∧
      (∀ x : DecoratedSpace (Subtype.val : U → Sbar),
        classicalValue x k w * classicalValue x k w *
            ∏ j : Fin q × Bool, endLength x (Straighten.endPoint (w j.1) j.2) =
          ∏ i, (loopValue x (γ i) + t i)) ∧
      (∀ i, ¬ BoundsSmoothDisk (modelMap Φ ⁻¹' range (γ i))) ∧
      (¬(g = 0 ∧ n = 3) → (∀ i, ¬ IsPeripheralLoop (modelMap Φ ⁻¹' range (γ i))) ∧
        ∀ (r : ℕ) (sel : Fin r → Fin (p + p + q)), Function.Injective sel →
          ∃ (L₂ : Link (range (Subtype.val : U → Sbar))ᶜ) (d : Fin r → ℝ × ℝ → Sbar × ℝ),
            L₂.IsCrossingless d Fin.elim0 ∧
            IsEssentialParam L₂ d Fin.elim0 ∧
            ∀ i s, (d i (s, 0)).1 = γ (sel i) s) := by
  classical
  obtain ⟨O, P, hO, hP, hOO, hOP, hPP⟩ := hL.exists_isOpen_cores hU.2.2.1 hw
  obtain ⟨A, hAs, hAp, hAd, hAi, hAO, hAc, hAlev⟩ :=
    hL.exists_bands Φ o₀ hU he (fun i => (hO i).1) (fun i => (hO i).2.1)
  have harc : ∀ j, IsRegularArc (fun t => (w j (t, 0)).1) 0 1 ∧
      (w j (0, 0)).1 ∉ range (Subtype.val : U → Sbar) ∧
      (w j (1, 0)).1 ∉ range (Subtype.val : U → Sbar) ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (w j (t, 0)).1 ∈ range (Subtype.val : U → Sbar) := fun j =>
    isRegularArc_core hL j (hw.ne j)
  choose e ℓ he₁ he₂ he₃ he₄ he₅ he₆ he₇ hℓ₁ hℓ₂ hℓ₃ hℓ₄ hℓ₅ hℓ₆ hℓ₇ hℓ₈ hℓ₉ using fun j =>
    exists_doublingDisc Φ hU hgn (harc j).1 (harc j).2.1 (harc j).2.2.1 (harc j).2.2.2
      (hP j).1 (hP j).2.1
  have hend : ∀ j, Straighten.endPoint (w j) false = (w j (0, 0)).1 ∧
      Straighten.endPoint (w j) true = (w j (1, 0)).1 := fun j => by
    simp [Straighten.endPoint, Straighten.endFlip]
  -- the doubled curves
  let σ : Fin (p + p + q) ≃ (Fin p ⊕ Fin p) ⊕ Fin q :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let C : (Fin p ⊕ Fin p) ⊕ Fin q → ℝ → Sbar :=
    Sum.elim (Sum.elim (fun i s => A i (s, -1)) fun i s => A i (s, 1)) ℓ
  let T : (Fin p ⊕ Fin p) ⊕ Fin q → ℂ := Sum.elim (fun _ => 0) fun _ => 2
  have habs : |(-1 : ℝ)| ≤ 1 ∧ |(1 : ℝ)| ≤ 1 := by simp
  have hlevel : ∀ (i : Fin p) (u : ℝ), |u| ≤ 1 →
      ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun s => A i (s, u)) ∧
      (∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => A i (s, u)) s ≠ 0) := fun i u hu => by
    refine ⟨(hAs i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const)),
      fun s h0 => ?_⟩
    have hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, u) : ℝ × ℝ)) s :=
      (differentiableAt_id.prodMk (differentiableAt_const u)).mdifferentiableAt
    have hcomp := mfderiv_comp_apply (f := fun s : ℝ => ((s, u) : ℝ × ℝ)) (g := A i) s
      ((hAs i).mdifferentiableAt (by simp)) hg 1
    rw [show A i ∘ (fun s : ℝ => ((s, u) : ℝ × ℝ)) = fun s => A i (s, u) from rfl, h0,
      mfderiv_eq_fderiv] at hcomp
    have he' : fderiv ℝ (fun s : ℝ => ((s, u) : ℝ × ℝ)) s 1 = (1, 0) := by
      rw [(hasFDerivAt_prodMk_left (𝕜 := ℝ) s u).fderiv]
      rfl
    erw [he'] at hcomp
    exact one_ne_zero (congrArg Prod.fst (hAd i s u hu (hcomp.symm.trans (map_zero _).symm)))
  have hC : ∀ x, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (C x) ∧ Function.Periodic (C x) 1 ∧
      (∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (C x) s ≠ 0) ∧
      ∀ s, C x s ∈ range (Subtype.val : U → Sbar) := by
    rintro ((i | i) | j)
    · exact ⟨(hlevel i _ habs.1).1, fun s => hAp i s _, (hlevel i _ habs.1).2,
        fun s => (hAO i s _ habs.1).2⟩
    · exact ⟨(hlevel i _ habs.2).1, fun s => hAp i s _, (hlevel i _ habs.2).2,
        fun s => (hAO i s _ habs.2).2⟩
    · exact ⟨hℓ₁ j, hℓ₂ j, hℓ₃ j, fun s => (hℓ₅ j s).2⟩
  have hband : ∀ i i' s s' (u u' : ℝ), |u| ≤ 1 → |u'| ≤ 1 → A i (s, u) = A i' (s', u') →
      i = i' ∧ u = u' ∧ ∃ z : ℤ, s' = s + z := fun i i' s s' u u' hu hu' h => by
    by_cases hii : i = i'
    · subst hii
      exact ⟨rfl, hAi i s u s' u' hu hu' h⟩
    · exact (Set.disjoint_left.1 (hOO i i' hii) (hAO i s u hu).1 (h ▸ (hAO i' s' u' hu').1)).elim
  have hmix : ∀ i j s s' (u : ℝ), |u| ≤ 1 → A i (s, u) ≠ ℓ j s' := fun i j s s' u hu h =>
    Set.disjoint_left.1 (hOP i j) (hAO i s u hu).1 (h ▸ (hℓ₅ j s').1)
  have hCi : ∀ x y s s', C x s = C y s' → x = y ∧ ∃ z : ℤ, s' = s + z := by
    rintro ((i | i) | j) ((i' | i') | j') s s' h
    · obtain ⟨rfl, -, hz⟩ := hband _ _ _ _ _ _ habs.1 habs.1 h
      exact ⟨rfl, hz⟩
    · exact absurd (hband _ _ _ _ _ _ habs.1 habs.2 h).2.1 (by norm_num)
    · exact (hmix _ _ _ _ _ habs.1 h).elim
    · exact absurd (hband _ _ _ _ _ _ habs.2 habs.1 h).2.1 (by norm_num)
    · obtain ⟨rfl, -, hz⟩ := hband _ _ _ _ _ _ habs.2 habs.2 h
      exact ⟨rfl, hz⟩
    · exact (hmix _ _ _ _ _ habs.2 h).elim
    · exact (hmix _ _ _ _ _ habs.1 h.symm).elim
    · exact (hmix _ _ _ _ _ habs.2 h.symm).elim
    · by_cases hjj : j = j'
      · subst hjj
        exact ⟨rfl, hℓ₄ j s s' h⟩
      · exact (Set.disjoint_left.1 (hPP j j' hjj) (hℓ₅ j s).1
          ((show ℓ j s = ℓ j' s' from h) ▸ (hℓ₅ j' s').1)).elim
  have hCd : ∀ x, ¬ BoundsSmoothDisk (modelMap Φ ⁻¹' range (C x)) := by
    rintro ((i | i) | j)
    exacts [(hAlev i _ habs.1).2.1, (hAlev i _ habs.2).2.1, hℓ₈ j]
  have hCn : ¬(g = 0 ∧ n = 3) → ∀ x, ¬ IsPeripheralLoop (modelMap Φ ⁻¹' range (C x)) := by
    rintro hgn3 ((i | i) | j)
    exacts [(hAlev i _ habs.1).2.2.1, (hAlev i _ habs.2).2.2.1, fun h => hgn3 (hℓ₉ j h)]
  refine ⟨A, e, fun i => C (σ i), fun i => T (σ i), ?_, fun i => (hC _).1, fun i => (hC _).2.1,
    fun i => (hC _).2.2.1, fun i j s s' h => ⟨σ.injective (hCi _ _ s s' h).1, (hCi _ _ s s' h).2⟩,
    fun i => (hC _).2.2.2, ?_, fun x => ?_, fun i => hCd _, fun hgn3 => ⟨fun i => hCn hgn3 _,
      fun r sel hsel => ?_⟩⟩
  · refine ⟨hAs, hAp, hAd, hAi, fun i s u hu h => h (hAO i s u hu).2, hAc, he₁, he₂, he₃, he₄,
      fun j => ?_, ?_⟩
    · rw [(hend j).1, (hend j).2]
      exact he₅ j
    · have hbandO : ∀ i, A i '' (univ ×ˢ Icc (-1) 1) ⊆ O i := by
        rintro i _ ⟨⟨s, u⟩, ⟨-, hu⟩, rfl⟩
        exact (hAO i s u (abs_le.2 hu)).1
      rintro (i | j) (i' | j') hne
      · exact (hOO i i' fun h => hne (congrArg _ h)).mono (hbandO i) (hbandO i')
      · exact (hOP i j').mono (hbandO i) (he₆ j')
      · exact (hOP i' j).symm.mono (he₆ j) (hbandO i')
      · exact (hPP j j' fun h => hne (congrArg _ h)).mono (he₆ j) (he₆ j')
  · rw [σ.surjective.iUnion_comp (fun x => range (C x))]
    ext y
    simp only [ArcDetermined.doubledSet, mem_union, mem_iUnion, he₇]
    constructor
    · rintro ⟨(i | i) | j, s, rfl⟩
      exacts [Or.inl ⟨i, (s, -1), ⟨trivial, Or.inl rfl⟩, rfl⟩,
        Or.inl ⟨i, (s, 1), ⟨trivial, Or.inr rfl⟩, rfl⟩, Or.inr ⟨j, s, rfl⟩]
    · rintro (⟨i, ⟨s, u⟩, ⟨-, rfl | rfl⟩, rfl⟩ | ⟨j, s, rfl⟩)
      exacts [⟨.inl (.inl i), s, rfl⟩, ⟨.inl (.inr i), s, rfl⟩, ⟨.inr j, s, rfl⟩]
  · -- the value
    rw [σ.prod_comp fun y => loopValue x (C y) + T y, Fintype.prod_sum_type, Fintype.prod_sum_type,
      Fintype.prod_prod_type]
    simp only [C, T, Sum.elim_inl, Sum.elim_inr, add_zero, Fintype.prod_bool,
      fun i => (hAlev i _ habs.1).2.2.2 x, fun i => (hAlev i _ habs.2).2.2.2 x, ← hℓ₆,
      fun j => (hend j).1, fun j => (hend j).2, classicalValue, Finset.prod_mul_distrib,
      Finset.prod_pow]
    ring
  · -- subfamilies
    obtain ⟨L₂, d, hd, hdγ⟩ := exists_isCrossingless_of_curves
      (V := (range (Subtype.val : U → Sbar))ᶜ) (γ := fun i => C (σ (sel i)))
      (fun i => (hC _).1) (fun i => (hC _).2.1) (fun i => (hC _).2.2.1)
      (fun i j s s' h => ⟨hsel (σ.injective (hCi _ _ s s' h).1), (hCi _ _ s s' h).2⟩)
      (fun i s h => h ((hC _).2.2.2 s))
    refine ⟨L₂, d, hd, (hd.isEssentialParam_iff_model Φ o₀ hU).2 fun i => ?_, hdγ⟩
    have hcore : coreSet (d i) = range (C (σ (sel i))) := congrArg range (funext (hdγ i))
    rw [hcore]
    exact ⟨hCd _, hCn hgn3 _⟩

end Skein.RogerYang

end

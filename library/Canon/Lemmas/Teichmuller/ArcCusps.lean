/-
An arc at one puncture bounds a disc exactly when both ends of a lift run into one cusp.
-/
import Canon.Lemmas.Teichmuller.LineDisc
import Canon.Lemmas.Teichmuller.Penner.CuspVectors
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.StrictConvexSpace

/-!
# The cusps at the ends of an arc

A lift of a simple arc of a punctured surface runs at each end into a cusp.  When both ends run
into one cusp, the lift bounds with it a disc of the upper half-plane that no deck transformation
moves onto a point of itself, so the arc bounds with its puncture a disc free of punctures.
Conversely, the closed disc without the point over the puncture is convex, so it lifts, and near
this point the lift rises in a single horoball, into which both ends of the lift of the arc run.

## Main statements

* `Teichmuller.lower_left_eq_zero_of_tendsto`: coordinates in which one curve rises to infinity.
* `Teichmuller.exists_disc_of_tendsto_cusp`: an arc with the ends of a lift in one cusp.
* `Teichmuller.exists_tendsto_of_disc`: an arc that bounds a disc free of punctures.
-/

open UpperHalfPlane Filter Topology Set
open scoped MatrixGroups

noncomputable section

namespace Teichmuller

/-- Two coordinates in which one curve rises to infinity differ by a map fixing infinity. -/
theorem lower_left_eq_zero_of_tendsto {g g' : SL(2, ℝ)} {T : Type*} {F : Filter T} [F.NeBot]
    {β : T → ℍ} (h : Tendsto (fun t => g⁻¹ • β t) F atImInfty)
    (h' : Tendsto (fun t => g'⁻¹ • β t) F atImInfty) : (g⁻¹ * g') 1 0 = 0 := by
  by_contra hne
  obtain ⟨A, hA⟩ := exists_forall_smul_im_le hne one_pos
  obtain ⟨t, ht, ht'⟩ := ((h.eventually ((atImInfty_mem _).2 ⟨2, fun _ hz => hz⟩)).and
    (h'.eventually ((atImInfty_mem {z : ℍ | A ≤ z.im}).2 ⟨A, fun _ hz => hz⟩))).exists
  have h1 := hA _ ht'
  rw [mul_smul, smul_inv_smul] at h1
  exact absurd ((show (2 : ℝ) ≤ _ from ht).trans h1) (by norm_num)

/-- The maps fixing infinity are closed under products. -/
theorem lower_left_mul {A B : SL(2, ℝ)} (hA : A 1 0 = 0) (hB : B 1 0 = 0) :
    (A * B) 1 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]

/-- A map fixing infinity multiplies all heights by one number. -/
theorem im_smul_of_lower_left_eq_zero {M : SL(2, ℝ)} (h : M 1 0 = 0) (w : ℍ) :
    (M • w).im = M 0 0 ^ 2 * w.im := by
  rw [← UpperHalfPlane.coe_im, smul_coe_of_lower_left_eq_zero h]
  simp [pow_two]

/-- A map fixing infinity keeps high points high. -/
theorem tendsto_smul_atImInfty {M : SL(2, ℝ)} (h : M 1 0 = 0) :
    Tendsto (fun w : ℍ => M • w) atImInfty atImInfty := by
  have hdet := sl2_det M
  rw [h, mul_zero, sub_zero] at hdet
  have h00 : M 0 0 ≠ 0 := fun h => by rw [h, zero_mul] at hdet; exact zero_ne_one hdet
  refine atImInfty_basis.tendsto_right_iff.2 fun A _ => (atImInfty_mem _).2
    ⟨A / M 0 0 ^ 2, fun w hw => ?_⟩
  show A ≤ (M • w).im
  rw [im_smul_of_lower_left_eq_zero h]
  rw [div_le_iff₀ (by positivity)] at hw
  linarith

/-- Two coordinates that differ by a map fixing infinity have the same horoballs. -/
theorem map_smul_atImInfty_eq {g g' : SL(2, ℝ)} (h : (g⁻¹ * g') 1 0 = 0) :
    map (fun z : ℍ => g' • z) atImInfty = map (fun z : ℍ => g • z) atImInfty := by
  have key : ∀ {g g' : SL(2, ℝ)}, (g⁻¹ * g') 1 0 = 0 →
      map (fun z : ℍ => g' • z) atImInfty ≤ map (fun z : ℍ => g • z) atImInfty := fun {g g'} h => by
    rw [show (fun z : ℍ => g' • z) = (fun z : ℍ => g • z) ∘ fun z : ℍ => (g⁻¹ * g') • z from
      funext fun z => by simp [mul_smul], ← map_map]
    exact map_mono (tendsto_smul_atImInfty h)
  refine le_antisymm (key h) (key ?_)
  have e : ∀ M : SL(2, ℝ), M 1 0 = 0 → M⁻¹ 1 0 = 0 := fun M hM => by
    simp [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, hM]
  simpa only [mul_inv_rev, inv_inv] using e _ h

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [T2Space Sbar]
  {ι : S → Sbar} {genus n : ℕ} {Γ : Subgroup SL(2, ℝ)} {p : ℍ → S} {a : C(ℝ, S)}

/-- An arc from a puncture back to it closes up with the puncture. -/
theorem closure_image_range_eq_insert (hι : Continuous ι) {v : Sbar}
    (h₀ : Tendsto (fun t => ι (a t)) atBot (𝓝 v)) (h₁ : Tendsto (fun t => ι (a t)) atTop (𝓝 v)) :
    closure (ι '' range a) = insert v (ι '' range a) := by
  rw [← range_comp]
  have h : Tendsto (ι ∘ a) (cocompact ℝ) (𝓝 v) := by
    rw [cocompact_eq_atBot_atTop]
    exact h₀.sup h₁
  exact subset_antisymm
    (closure_minimal (subset_insert _ _)
      (h.isCompact_insert_range_of_cocompact (hι.comp a.continuous)).isClosed)
    (insert_subset (mem_closure_of_tendsto h₀ (Eventually.of_forall fun t => ⟨t, rfl⟩))
      subset_closure)

/-- **An arc with the ends of a lift in one cusp bounds a disc free of punctures.** -/
theorem exists_disc_of_tendsto_cusp (hp : IsUniformization Γ p) (hι : IsEmbedding ι)
    {v : Puncture ι} {g : SL(2, ℝ)} (hg : IsCuspCoordinate ι p v g) (hai : Function.Injective a)
    {l : C(ℝ, ℍ)} (hl : ∀ t, p (l t) = a t) (h₀ : Tendsto (fun t => g⁻¹ • l t) atBot atImInfty)
    (h₁ : Tendsto (fun t => g⁻¹ • l t) atTop atImInfty) :
    ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = closure (ι '' range a) ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι := by
  set k : ℝ → ℍ := fun t => g⁻¹ • l t with hk
  have hkc : Continuous k := (continuous_const_smul g⁻¹).comp l.continuous
  have hkp : ∀ t, p (g • k t) = a t := fun t => by rw [hk, smul_inv_smul, hl]
  have hki : Function.Injective k := fun s t e => hai (by rw [← hkp, ← hkp t, e])
  set f : ℍ → Sbar := fun z => ι (p (g • z))
  have hf : Continuous f :=
    hι.continuous.comp (hp.2.1.continuous.comp (continuous_const_smul g))
  have hfi : InjOn f (lineDomain k ∪ range k) := by
    intro u hu w hw e
    obtain ⟨γ, hγ, hγu⟩ := (hp.2.2.2 _ _).1 (hι.injective e)
    set M := g⁻¹ * γ * g with hM
    have hMu : M • u = w := by rw [hM, mul_smul, mul_smul, hγu, inv_smul_smul]
    have hinvol : ∀ z : ℍ, f (M • z) = f z := fun z => by
      simp only [f, hM, mul_smul, smul_inv_smul, hp.apply_smul hγ]
    by_cases htriv : ∀ z : ℍ, M • z = z
    · rw [← hMu, htriv]
    exfalso
    have hdisj : ∀ N : SL(2, ℝ), (∀ z : ℍ, f (N • z) = f z) → (∃ γ' ∈ Γ, N = g⁻¹ * γ' * g) →
        (¬∀ z : ℍ, N • z = z) → Disjoint ((N • ·) '' range k) (range k) := by
      rintro N hN ⟨γ', hγ', rfl⟩ hne
      rw [disjoint_left]
      rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩ ⟨t, ht⟩
      obtain rfl : s = t := hai (hι.injective (by
        rw [← hkp, ← hkp t]
        exact ((congrArg f ht).trans (hN (k s))).symm))
      refine hne fun z => ?_
      have h : γ' • (g • k s) = g • k s := by
        conv_rhs => rw [show k s = _ from ht]
        simp [mul_smul]
      simp only [mul_smul, hp.smul_eq_of_fix hγ' h, inv_smul_smul]
    have hkeep : ∀ γ' ∈ Γ, (g⁻¹ * γ' * g) 1 0 ≠ 0 ∨
        ∀ z : ℍ, ((g⁻¹ * γ' * g) • z).im = z.im := by
      intro γ' hγ'
      set N := g⁻¹ * γ' * g with hN
      by_cases h10 : N 1 0 = 0
      swap
      · exact Or.inl h10
      right
      intro z
      have hg' : IsCuspCoordinate ι p v (γ' * g) := by
        obtain ⟨e₀, e₁, e₂⟩ := hg
        simp only [IsCuspCoordinate, mul_smul, hp.apply_smul hγ']
        exact ⟨e₀, e₁, e₂⟩
      have hmap : map (fun z : ℍ => (γ' * g) • z) atImInfty =
          map (fun z : ℍ => g • z) atImInfty :=
        map_smul_atImInfty_eq (by rwa [← mul_assoc])
      have e := mobVec_fst_eq_or_neg p hmap hg'.2.1 hg.2.1 hg'.2.2 hg.2.2
      have e' : mobVec N (1, 0) = mobVec g⁻¹ (mobVec (γ' * g) (1, 0)) := by
        rw [hN, mul_assoc, mobVec_mul]
      have e00 : N 0 0 ^ 2 = 1 := by
        rcases e with e | e <;>
          simp only [e, mobVec_neg, ← mobVec_mul, inv_mul_cancel, mobVec_one] at e' <;>
          simp [mobVec] at e' <;> simp [e'.1]
      rw [im_smul_of_lower_left_eq_zero h10, e00, one_mul]
    have hMinv : M⁻¹ = g⁻¹ * γ⁻¹ * g := by simp [hM, mul_assoc]
    have hinvol' : ∀ z, f (M⁻¹ • z) = f z := fun z => by
      conv_rhs => rw [← smul_inv_smul M z, hinvol]
    have htriv' : ¬∀ z : ℍ, M⁻¹ • z = z := fun h => htriv fun z => by
      conv_lhs => rw [← h z, smul_inv_smul]
    have hd := hdisj M hinvol ⟨γ, hγ, rfl⟩ htriv
    have hd' := hdisj M⁻¹ hinvol' ⟨γ⁻¹, Γ.inv_mem hγ, hMinv⟩ htriv'
    obtain ⟨hDD, hDl⟩ := disjoint_lineDomain_smul hkc hki h₀ h₁ M hd (hkeep γ hγ)
    obtain ⟨-, hDl'⟩ := disjoint_lineDomain_smul hkc hki h₀ h₁ M⁻¹ hd'
      (hMinv ▸ hkeep γ⁻¹ (Γ.inv_mem hγ))
    subst hMu
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · exact disjoint_left.1 hDD (mem_image_of_mem _ hu) hw
    · exact disjoint_left.1 hDl (mem_image_of_mem _ hu) hw
    · exact disjoint_left.1 hDl' (mem_image_of_mem _ hw) (by simpa using hu)
    · exact disjoint_left.1 hd (mem_image_of_mem _ hu) hw
  obtain ⟨d, hd, hb, hi⟩ := exists_disc_of_line hkc hki h₀ h₁ hf hg.1
    (fun z e => v.2 ⟨_, e⟩) hfi
  refine ⟨d, hd, ?_, hi.trans (range_comp_subset_range (fun z => p (g • z)) ι)⟩
  have hfk : ∀ t, f (k t) = ι (a t) := fun t => congrArg ι (hkp t)
  rw [hb, closure_image_range_eq_insert hι.continuous ((hg.1.comp h₀).congr hfk)
    ((hg.1.comp h₁).congr hfk), ← range_comp, ← range_comp]
  exact congrArg _ (congrArg range (funext hfk))

/-- **An arc that bounds a disc free of punctures has both ends of a lift in one cusp.** -/
theorem exists_tendsto_of_disc (hS : Surface.IsPuncturedSurface ι genus n)
    (hp : IsUniformization Γ p) (hpA : IsFiniteAreaUniformization p)
    {l : C(ℝ, ℍ)} (hl : ∀ t, p (l t) = a t) {v : Puncture ι}
    (h₀ : Tendsto (fun t => ι (a t)) atBot (𝓝 v.1)) (h₁ : Tendsto (fun t => ι (a t)) atTop (𝓝 v.1))
    {d : C(Metric.closedBall (0 : ℂ) 1, Sbar)} (hd : IsEmbedding d)
    (hbd : d '' {z | ‖(z : ℂ)‖ = 1} = closure (ι '' range a))
    (hint : d '' {z | ‖(z : ℂ)‖ < 1} ⊆ range ι) :
    ∃ G : SL(2, ℝ), Tendsto (fun t => G⁻¹ • l t) atBot atImInfty ∧
      Tendsto (fun t => G⁻¹ • l t) atTop atImInfty := by
  have hι := hS.2.1
  rw [closure_image_range_eq_insert hι.continuous h₀ h₁] at hbd
  obtain ⟨z₀, hz₀, hdz₀⟩ := hbd.ge (mem_insert _ _)
  set C : Set ℂ := Metric.closedBall 0 1 \ {(z₀ : ℂ)} with hC
  have hCd : ∀ z : C, d ⟨z, z.2.1⟩ ∈ range ι := fun z => by
    rcases (mem_closedBall_zero_iff.1 z.2.1).lt_or_eq with h | h
    · exact hint ⟨⟨z, z.2.1⟩, h, rfl⟩
    · have h' : d ⟨z, z.2.1⟩ ∈ insert v.1 (ι '' range a) :=
        hbd ▸ mem_image_of_mem d (show (⟨z, z.2.1⟩ : Metric.closedBall (0 : ℂ) 1) ∈ _ from h)
      rcases h' with e | ⟨s, -, e⟩
      · exact absurd (congrArg Subtype.val (hd.injective (e.trans hdz₀.symm))) z.2.2
      · exact ⟨s, e⟩
  choose F hF using hCd
  have hFc : Continuous F := hι.isEmbedding.continuous_iff.2
    ((d.continuous.comp (continuous_subtype_val.subtype_mk _)).congr fun z => (hF z).symm)
  have hconv : Convex ℝ C := by
    rw [convex_iff_openSegment_subset]
    intro x hx y hy
    rcases eq_or_ne x y with rfl | hne
    · rw [openSegment_same]
      exact singleton_subset_iff.2 hx
    refine fun w hw => ?_
    have h := (strictConvex_closedBall ℝ (0 : ℂ) 1).openSegment_subset hx.1 hy.1 hne hw
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
    refine ⟨mem_closedBall_zero_iff.2 h.le, fun e => h.ne ?_⟩
    rw [show w = z₀ from e]
    exact hz₀
  have hne : C.Nonempty := ⟨0, by simp, fun e => by
    have : ‖(z₀ : ℂ)‖ = 1 := hz₀
    rw [← show (0 : ℂ) = z₀ from e, norm_zero] at this
    exact zero_ne_one this⟩
  have : ContractibleSpace C := hconv.contractibleSpace hne
  have : LocallyPathConnectedSpace C := hconv.locallyPathConnectedSpace
  obtain ⟨z₁, hz₁⟩ := hne
  obtain ⟨e, he⟩ := hp.2.1.surjective (F ⟨z₁, hz₁⟩)
  have cov : IsCoveringMap p := isCoveringMap_of_orbits Γ p hp.2.1 hp.2.2.1 hp.2.2.2
  obtain ⟨D, ⟨-, hD⟩, -⟩ := cov.existsUnique_continuousMap_lifts ⟨F, hFc⟩ ⟨z₁, hz₁⟩ e he
  -- near the point over the puncture the lift rises in one horoball
  set L : Filter C := comap Subtype.val (𝓝 (z₀ : ℂ))
  have hcl : (z₀ : ℂ) ∈ closure C := by
    refine closure_mono (show Metric.ball (0 : ℂ) 1 ⊆ C from fun w hw =>
      ⟨Metric.ball_subset_closedBall hw, fun e => ?_⟩) ?_
    · rw [mem_ball_zero_iff, show w = z₀ from e] at hw
      exact hw.ne hz₀
    · rw [closure_ball _ one_ne_zero]
      exact z₀.2
  have : L.NeBot := comap_neBot fun s hs => by
    obtain ⟨w, hws, hwC⟩ := mem_closure_iff_nhds.1 hcl s hs
    exact ⟨⟨w, hwC⟩, hws⟩
  have hlim : Tendsto (fun z : C => ι (F z)) L (𝓝 v.1) := by
    have h : Tendsto (fun z : C => (⟨z, z.2.1⟩ : Metric.closedBall (0 : ℂ) 1)) L (𝓝 z₀) :=
      tendsto_subtype_rng.2 tendsto_comap
    exact (hdz₀ ▸ (d.continuous.tendsto z₀).comp h).congr fun z => (hF z).symm
  obtain ⟨E, hEm, hEs, hEf⟩ := hpA.exists_measurableSet
  obtain ⟨c, hc⟩ := hp.exists_isCuspChart hS hEm hEs hEf v.2
  obtain ⟨δ, -, hev⟩ := hc.exists_eventually_mem_horoball (comp_ne_of_notMem_range v.2)
    (hp.exists_smul_of_comp_eq hι.injective) (l := L) (β := D)
    (fun s hs => by
      obtain ⟨t, ht, hts⟩ := hs
      obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 ht
      refine ⟨Subtype.val ⁻¹' Metric.ball (z₀ : ℂ) r,
        preimage_mem_comap (Metric.ball_mem_nhds _ hr), (preimage_mono hrt).trans hts, ?_⟩
      refine IsPreconnected.image ?_ _ D.continuous.continuousOn
      rw [← IsEmbedding.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe]
      exact (hconv.inter (convex_ball _ _)).isPreconnected)
    (hlim.congr fun z => congrArg ι (congrFun hD z).symm)
  have hhigh := tendsto_atImInfty_of_mem_horoball hev
  -- the line in the disc
  have hz : ∀ t, ∃ z : C, ι (a t) = d ⟨z, z.2.1⟩ := fun t => by
    obtain ⟨z, -, hzd⟩ : ι (a t) ∈ d '' {z | ‖(z : ℂ)‖ = 1} :=
      hbd ▸ mem_insert_of_mem _ ⟨_, mem_range_self t, rfl⟩
    refine ⟨⟨z, z.2, fun e => v.2 ⟨a t, ?_⟩⟩, hzd.symm⟩
    rw [← hzd, ← hdz₀]
    exact congrArg d (Subtype.ext e)
  choose ζ hζ using hz
  have hζc : Continuous ζ := by
    refine (IsEmbedding.subtypeVal.continuous_iff).2 ?_
    have h : Continuous fun t => (⟨ζ t, (ζ t).2.1⟩ : Metric.closedBall (0 : ℂ) 1) :=
      hd.continuous_iff.2 ((hι.continuous.comp a.continuous).congr hζ)
    exact (continuous_subtype_val.comp h :)
  have hζlim : ∀ {b : Filter ℝ}, Tendsto (fun t => ι (a t)) b (𝓝 v.1) → Tendsto ζ b L :=
    fun {b} h => tendsto_comap_iff.2 (tendsto_subtype_rng.1
      (hd.isInducing.tendsto_nhds_iff.2 (by rw [hdz₀]; exact h.congr hζ)))
  have hDl : ∀ t, p (D (ζ t)) = a t := fun t =>
    hι.injective (by rw [show p (D (ζ t)) = F (ζ t) from congrFun hD _, hF, hζ])
  obtain ⟨K, hK, hK0⟩ := (hp.2.2.2 (D (ζ 0)) (l 0)).1 (by rw [hDl, hl])
  have heq : ∀ t, K • D (ζ t) = l t := fun t => congrFun
    (cov.eq_of_comp_eq (g₁ := fun s => K • D (ζ s)) (g₂ := l)
      ((continuous_const_smul K).comp (D.continuous.comp hζc)) l.continuous
      (funext fun s => by simp only [Function.comp_apply]; rw [hp.apply_smul hK, hDl, hl]) 0 hK0) t
  refine ⟨K * (δ * c), ?_, ?_⟩
  · refine (hhigh.comp (hζlim h₀)).congr fun t => ?_
    simp only [Function.comp_apply]
    rw [← heq, mul_inv_rev K (δ * c), mul_smul _ K⁻¹, inv_smul_smul]
  · refine (hhigh.comp (hζlim h₁)).congr fun t => ?_
    simp only [Function.comp_apply]
    rw [← heq, mul_inv_rev K (δ * c), mul_smul _ K⁻¹, inv_smul_smul]

end Teichmuller

end

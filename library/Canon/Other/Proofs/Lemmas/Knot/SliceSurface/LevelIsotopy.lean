import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.LinkFamilyNearby
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Canon.Other.Proofs.Lemmas.Knot.SliceSurface.Levels
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The tube of a level link

In a thin tube about a level link, a nearby level meets each normal plane once, in a point that
depends smoothly on the time and the parameter. So the levels over a connected set of times
are isotopic links, and labels of their components go along with them.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold Topology ContDiff RealInnerProductSpace

namespace Canon

/-- The levels of `T` at the times `a` and `b` are tracked: an isotopy carries the components of
the first onto those of the second, and every label of the components is the boundary value of a
continuous label of the part of `T` between the two times. -/
def IsTrackedBetween (T : Set SpaceTime) (V : SpaceTime → EuclideanSpace ℝ (Fin 3)) (a b : ℝ) :
    Prop :=
  ∀ La Lb : Link, IsLevelLink T V a La → IsLevelLink T V b Lb →
    ∃ (e : Fin La.numComponents ≃ Fin Lb.numComponents) (ψ : AmbientIsotopy)
      (g : Fin La.numComponents → CircleReparam),
      (∀ k t, ψ.toFun 1 (La.curve k t) = Lb.curve (e k) ((g k).toFun t)) ∧
      ∀ f : Fin Lb.numComponents → Bool, ∃ G : SpaceTime → Bool,
        ContinuousOn G (T ∩ Prod.snd ⁻¹' Icc a b) ∧
          (∀ k t, G (La.curve k t, a) = f (e k)) ∧ ∀ k t, G (Lb.curve k t, b) = f k

end Canon

namespace Canon.IsLevelField

/-- Euclidean three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {T : Set SpaceTime} {I : Set ℝ} {V : SpaceTime → Space} (h : IsLevelField T I V)
include h

/-- Near a point of a level link, the points of nearby levels in the normal plane of the link
form a smooth function of time and parameter. -/
lemma exists_local_solution {u₀ : ℝ} (hu₀ : u₀ ∈ I) {L : Link} (hL : IsLevelLink T V u₀ L)
    (i : Fin L.numComponents) (s₀ : ℝ) :
    ∃ (W : Set (ℝ × ℝ)) (M : Set Space) (g : ℝ × ℝ → Space), W ∈ 𝓝 (u₀, s₀) ∧ IsOpen W ∧
      M ∈ 𝓝 (L.curve i s₀) ∧ ContDiffOn ℝ ∞ g W ∧ g (u₀, s₀) = L.curve i s₀ ∧
      ∀ z ∈ W, z.1 ∈ I → ((g z, z.1) ∈ T ∧ ⟪g z - L.curve i z.2, deriv (L.curve i) z.2⟫ = 0) ∧
        ∀ x ∈ M, (x, z.1) ∈ T → ⟪x - L.curve i z.2, deriv (L.curve i) z.2⟫ = 0 → x = g z := by
  set γ := L.curve i
  have hp : (γ s₀, u₀) ∈ T := hL.1.le (mem_iUnion.2 ⟨i, s₀, rfl⟩)
  obtain ⟨N, q, hN, hpN, hq, hTq, hdq⟩ := h.exists_equation _ hp hu₀
  obtain ⟨r, hr, hγ'⟩ := hL.2 i s₀
  let G : Space × (ℝ × ℝ) → ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) := fun a =>
    ((q (a.1, a.2.1), ⟪a.1 - γ a.2.2, deriv γ a.2.2⟫), a.2)
  have hpair : ContDiff ℝ ∞ fun a : Space × (ℝ × ℝ) => (a.1, a.2.1) := by fun_prop
  have hN' : IsOpen {a : Space × (ℝ × ℝ) | (a.1, a.2.1) ∈ N} := hN.preimage hpair.continuous
  have hγd : ContDiff ℝ ∞ (deriv γ) := by
    simpa using (contDiff_infty_iff_deriv.1 (L.smooth i)).2
  have hG : ContDiffOn ℝ ∞ G {a | (a.1, a.2.1) ∈ N} := by
    refine ((hq.comp hpair.contDiffOn fun a ha => ha).prodMk ?_).prodMk contDiff_snd.contDiffOn
    exact ((contDiff_fst.sub ((L.smooth i).comp (contDiff_snd.comp contDiff_snd))).inner ℝ
      (hγd.comp (contDiff_snd.comp contDiff_snd))).contDiffOn
  set a₀ : Space × (ℝ × ℝ) := (γ s₀, (u₀, s₀))
  set D := fderiv ℝ G a₀
  have hD : HasFDerivAt G D a₀ :=
    ((hG.contDiffAt (hN'.mem_nhds hpN)).differentiableAt (by simp)).hasFDerivAt
  have hD2 : ∀ a, (D a).2 = a.2 := fun a =>
    DFunLike.congr_fun (((hasFDerivAt_snd (𝕜 := ℝ) (p := G a₀)).comp a₀ hD).unique
      (hasFDerivAt_snd (p := a₀))) a
  have hD1 : ∀ v, (D (v, 0)).1 = (fderiv ℝ q (γ s₀, u₀) (v, 0), ⟪deriv γ s₀, v⟫) := fun v => by
    have h1 : HasFDerivAt (fun x => (G (x, (u₀, s₀))).1)
        (((ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ℝ) (ℝ × ℝ)).comp D).comp
          (ContinuousLinearMap.inl ℝ Space (ℝ × ℝ))) (γ s₀) :=
      HasFDerivAt.comp (g := fun a => (G a).1) (f := fun x => (x, (u₀, s₀))) (γ s₀)
        (hasFDerivAt_fst.comp a₀ hD) (hasFDerivAt_prodMk_left _ _)
    have h2 : HasFDerivAt (fun x => (G (x, (u₀, s₀))).1)
        (((fderiv ℝ q (γ s₀, u₀)).comp (ContinuousLinearMap.inl ℝ Space ℝ)).prod
          (innerSL ℝ (deriv γ s₀))) (γ s₀) := by
      refine (HasFDerivAt.comp (g := q) (f := fun x => (x, u₀)) (γ s₀)
        ((hq.contDiffAt (hN.mem_nhds hpN)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_prodMk_left (γ s₀) u₀)).prodMk ?_
      exact (((innerSL ℝ (deriv γ s₀)).hasFDerivAt).sub_const
        ⟪deriv γ s₀, γ s₀⟫).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by
          simp only
          rw [real_inner_comm, inner_sub_right]; rfl)
    exact DFunLike.congr_fun (h1.unique h2) v
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun a ha => ?_
    obtain ⟨v, z⟩ := a
    have hz : z = 0 := by simpa [ha] using (hD2 (v, z)).symm
    subst hz
    have hv := hD1 v
    rw [ha] at hv
    have hv' : fderiv ℝ q (γ s₀, u₀) (v, 0) = 0 ∧ ⟪deriv γ s₀, v⟫ = 0 := by
      simpa [eq_comm, Prod.ext_iff] using hv
    exact Prod.ext (h.bijective_horizontal hp hu₀ (hdq _ hpN).1 ((hdq _ hpN).2 hp hu₀)
      (w := deriv γ s₀) (by rw [hγ', real_inner_smul_left]
                            exact mul_ne_zero hr.ne' (inner_self_ne_zero.2 (h.ne_zero _ hp hu₀)))
      hv'.1 hv'.2) rfl
  obtain ⟨ψ, ha₀, hψN, heq, h1, h2⟩ := exists_smoothChart hN' hG hpN ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := D.toLinearMap) (by simp)).1
      hinj⟩
  obtain ⟨M, W', hM, hW', hsM, hsW, hprod⟩ := isOpen_prod_iff.1 ψ.open_source _ _ ha₀
  have hG0 : G a₀ = (0, (u₀, s₀)) := by
    have : q (γ s₀, u₀) = 0 := (hTq _ hpN hu₀).1 hp
    simp [G, a₀, this]
  have hz₀ : ((0 : (ℝ × ℝ) × ℝ), (u₀, s₀)) ∈ ψ.target := by
    rw [← hG0, ← heq ha₀]; exact ψ.map_source ha₀
  have hg₀ : (ψ.symm (0, (u₀, s₀))).1 = γ s₀ := by
    rw [← hG0, ← heq ha₀, ψ.left_inv ha₀]
  set O : Set (ℝ × ℝ) := (fun z => ((0 : (ℝ × ℝ) × ℝ), z)) ⁻¹' ψ.target
  refine ⟨O ∩ W', M, fun z => (ψ.symm (0, z)).1, inter_mem ((ψ.open_target.preimage
      (continuous_const.prodMk continuous_id)).mem_nhds hz₀) (hW'.mem_nhds hsW),
    (ψ.open_target.preimage (continuous_const.prodMk continuous_id)).inter hW', hM.mem_nhds hsM,
    (h2.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => hz.1).fst,
    hg₀, fun z hz hzI => ?_⟩
  obtain ⟨hzO, hzW⟩ := hz
  have hw : ψ.symm (0, z) ∈ ψ.source := ψ.map_target hzO
  have hGw : G (ψ.symm (0, z)) = (0, z) := (heq hw).symm.trans (ψ.right_inv hzO)
  have h22 : (ψ.symm (0, z)).2 = z := congrArg Prod.snd hGw
  refine ⟨⟨?_, ?_⟩, fun x hx hxT hperp => ?_⟩
  · have := congrArg (fun a => a.1.1) hGw
    simp only [G, h22] at this
    exact (hTq _ (by simpa [h22] using hψN hw) hzI).2 this
  · have := congrArg (fun a => a.1.2) hGw
    simpa [G, h22] using this
  · have hsrc : (x, z) ∈ ψ.source := hprod ⟨hx, hzW⟩
    have : ψ (x, z) = (0, z) := by
      rw [heq hsrc]
      have : q (x, z.1) = 0 := (hTq _ (hψN hsrc) hzI).1 hxT
      simp [G, this, hperp]
    show x = (ψ.symm (0, z)).1
    rw [← this, ψ.left_inv hsrc]

/-- In a thin tube about a level link the points of the nearby levels in the normal planes form a
smooth periodic family of curves, and there are no others. -/
theorem exists_tubeFamily {u₀ : ℝ} (hu₀ : u₀ ∈ I) {L : Link} (hL : IsLevelLink T V u₀ L) :
    ∃ ρ > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ H : Fin L.numComponents → ℝ → ℝ → Space,
      (∀ i, ContDiff ℝ ∞ (uncurry (H i))) ∧ (∀ i u, Periodic (H i u) 1) ∧
      (∀ i, H i u₀ = L.curve i) ∧ ∀ u, dist u u₀ < δ → u ∈ I → ∀ i s, (H i u s, u) ∈ T ∧
        ∀ x, dist x (L.curve i s) < ρ → (x, u) ∈ T →
          ⟪x - L.curve i s, deriv (L.curve i) s⟫ = 0 → x = H i u s := by
  let P : Fin L.numComponents → ℝ → ℝ → Space → Prop := fun i u s x =>
    (x, u) ∈ T ∧ ⟪x - L.curve i s, deriv (L.curve i) s⟫ = 0
  have hdper : ∀ i, Periodic (deriv (L.curve i)) 1 := fun i => periodic_one_deriv (L.periodic i)
  choose W M g hW hWo hM hg hg₀ hsol using h.exists_local_solution hu₀ hL
  -- uniqueness in a tube
  have huniq : ∀ᶠ w : ℝ × Space × Space in 𝓝 (u₀, 0, 0), ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, w.1 ∈ I →
      P i w.1 s (L.curve i s + w.2.1) → P i w.1 s (L.curve i s + w.2.2) → w.2.1 = w.2.2 := by
    refine eventually_all.2 fun i =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hcs : Continuous (L.curve i) := (L.smooth i).continuous
    have hc : ∀ f : Space × Space → Space, Continuous f → f (0, 0) = 0 →
      ∀ᶠ a : (ℝ × Space × Space) × ℝ in
        𝓝 ((u₀, 0, 0), s), (a.1.1, a.2) ∈ W i s ∧ L.curve i a.2 + f a.1.2 ∈ M i s := by
      intro f hf hf0
      exact Filter.Eventually.and
        ((continuous_fst.fst.prodMk continuous_snd).tendsto ((u₀, (0 : Space), (0 : Space)), s)
          (hW i s))
        (((hcs.comp continuous_snd).add (hf.comp continuous_fst.snd)).tendsto' _ _
          (by simp [hf0]) (hM i s))
    filter_upwards [hc Prod.fst continuous_fst rfl, hc Prod.snd continuous_snd rfl]
      with a h1 h2 hI p1 p2
    exact add_left_cancel (((hsol i s _ h1.1 hI).2 _ h1.2 p1.1 p1.2).trans
      ((hsol i s _ h2.1 hI).2 _ h2.2 p2.1 p2.2).symm)
  rw [nhds_prod_eq, nhds_prod_eq] at huniq
  obtain ⟨pu, hpu, pd, hpd, hud⟩ := eventually_prod_iff.1 huniq
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hpd
  obtain ⟨ρ, hρ, hρab⟩ := Metric.eventually_nhds_iff.1 (hpa.and hpb)
  have huniq' : ∀ u, pu u → u ∈ I → ∀ i s x y, dist x (L.curve i s) < ρ → dist y (L.curve i s) < ρ →
      P i u s x → P i u s y → x = y := by
    intro u hu huI i s x y hx hy h1 h2
    have := hud hu (y := (x - L.curve i s, y - L.curve i s)) (hab
      (hρab (y := x - L.curve i s) (by simpa [dist_eq_norm] using hx)).1
      (hρab (y := y - L.curve i s) (by simpa [dist_eq_norm] using hy)).2) i (Int.fract s)
      ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩ huI
      (by simpa [P, periodic_one_fract (L.periodic i), periodic_one_fract (hdper i)] using h1)
      (by simpa [P, periodic_one_fract (L.periodic i), periodic_one_fract (hdper i)] using h2)
    exact sub_left_injective this
  -- near the time, a smooth function gives the point of each level of `I` in each normal plane
  have hgood : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∃ (O : Set (ℝ × ℝ)) (g : ℝ × ℝ → Space),
      IsOpen O ∧ (u, s) ∈ O ∧ ContDiffOn ℝ ∞ g O ∧
      ∀ z ∈ O, z.1 ∈ I → dist (g z) (L.curve i z.2) < ρ ∧ P i z.1 z.2 (g z) := by
    refine eventually_all.2 fun i =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hc : ContinuousAt (fun z : ℝ × ℝ => dist (g i s z) (L.curve i z.2)) (u₀, s) :=
      ((hg i s).continuousOn.continuousAt (hW i s)).dist
        ((L.smooth i).continuous.continuousAt.comp continuousAt_snd)
    obtain ⟨O, hO, hOo, hsO⟩ := _root_.mem_nhds_iff.1 (Filter.Eventually.and (hW i s)
      (hc.eventually (gt_mem_nhds (by simpa [hg₀] using hρ))))
    filter_upwards [hOo.mem_nhds hsO] with z hz
    exact ⟨O, g i s, hOo, hz, (hg i s).mono fun y hy => (hO hy).1,
      fun y hy hyI => ⟨(hO hy).2, (hsol i s y (hO hy).1 hyI).1⟩⟩
  obtain ⟨δ, hδ, hδgood⟩ := Metric.eventually_nhds_iff.1 (hgood.and hpu)
  have hhalf : ∀ {u}, dist u u₀ ≤ δ / 2 → dist u u₀ < δ := fun h =>
    h.trans_lt (half_lt_self hδ)
  -- glue them to a function of space-time
  let C : SpaceTime → Set Space := fun q => {y | ∀ i s, L.curve i s = q.1 → dist q.2 u₀ ≤ δ / 2 →
    q.2 ∈ I → dist y (L.curve i s) < ρ ∧ P i q.2 s y}
  have hC : ∀ q, Convex ℝ (C q) := fun q y hy y' hy' a b ha hb hab i s hs hu huI => by
    obtain ⟨h1, h2⟩ := hy i s hs hu huI
    obtain ⟨h1', h2'⟩ := hy' i s hs hu huI
    rw [← huniq' _ (hδgood (hhalf hu)).2 huI i s y y' h1 h1' h2 h2', ← add_smul, hab, one_smul]
    exact ⟨h1, h2⟩
  have hloc : ∀ q, ∃ U ∈ 𝓝 q, ∃ f : SpaceTime → Space,
      ContMDiffOn 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Space) ∞ f U ∧ ∀ x ∈ U, f x ∈ C x := by
    intro q
    have hvoid : ∀ U, IsOpen U → q ∈ U → (∀ x ∈ U, x.1 ∈ L.image → δ / 2 < dist x.2 u₀) →
        ∃ U ∈ 𝓝 q, ∃ f : SpaceTime → Space,
          ContMDiffOn 𝓘(ℝ, SpaceTime) 𝓘(ℝ, Space) ∞ f U ∧ ∀ x ∈ U, f x ∈ C x := fun U hU hq hfar =>
      ⟨U, hU.mem_nhds hq, fun _ => 0, contMDiffOn_const, fun x hx i s hs hu _ =>
        absurd hu (hfar x hx (mem_iUnion.2 ⟨i, s, hs⟩)).not_ge⟩
    by_cases hu : δ / 2 < dist q.2 u₀
    · exact hvoid _ (isOpen_lt continuous_const (continuous_snd.dist continuous_const)) hu
        fun x hx _ => hx
    by_cases hq : q.1 ∈ L.image
    swap
    · exact hvoid _ (L.isCompact_image.isClosed.isOpen_compl.preimage continuous_fst) hq
        fun x hx hx' => absurd hx' hx
    obtain ⟨i, t₀, ht₀⟩ := mem_iUnion.1 hq
    obtain ⟨U, hU, τ, hτ, hτU⟩ := (L.componentKnot i).exists_local_parameter t₀
    rw [Link.componentKnot_curve] at hU hτU
    rw [ht₀] at hU
    obtain ⟨V, hVU, hV, hqV⟩ := _root_.mem_nhds_iff.1 hU
    obtain ⟨O, g', hOo, hmem, hg', hgO⟩ := (hδgood (hhalf (not_lt.1 hu))).1 i (Int.fract (τ q.1))
      ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    let e : SpaceTime → ℝ × ℝ := fun x => (x.2, τ x.1 - ⌊τ q.1⌋)
    have he : ContDiffOn ℝ ∞ e (Prod.fst ⁻¹' V) := contDiff_snd.contDiffOn.prodMk
      (((hτ.mono hVU).comp contDiff_fst.contDiffOn fun x hx => hx).sub contDiffOn_const)
    set W' : Set Space := (⋃ j : {j // j ≠ i}, range (L.curve j))ᶜ
    have hW' : IsOpen W' := (isCompact_iUnion fun j : {j // j ≠ i} =>
      L.isCompact_range_curve j).isClosed.isOpen_compl
    have hqW' : q.1 ∈ W' := by
      simp only [W', mem_compl_iff, mem_iUnion, not_exists, mem_range]
      rintro ⟨j, hj⟩ t ht
      exact hj (L.eq_imp j i t t₀ (ht.trans ht₀.symm)).1
    have hUo : IsOpen ((Prod.fst ⁻¹' V ∩ e ⁻¹' O) ∩ Prod.fst ⁻¹' W') :=
      (he.continuousOn.isOpen_inter_preimage (hV.preimage continuous_fst) hOo).inter
        (hW'.preimage continuous_fst)
    refine ⟨_, hUo.mem_nhds ⟨⟨hqV, hmem⟩, hqW'⟩, g' ∘ e, ?_, ?_⟩
    · rw [contMDiffOn_iff_contDiffOn]
      exact hg'.comp (he.mono fun x hx => hx.1.1) fun x hx => hx.1.2
    · rintro x ⟨⟨hxV, hxO⟩, hxW⟩ j s hs - hxI
      obtain rfl : j = i := by
        by_contra hj
        exact hxW (mem_iUnion.2 ⟨⟨j, hj⟩, s, hs⟩)
      have hc := hτU s (hs ▸ hVU hxV)
      rw [hs] at hc
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq).mp hc)
      simp at hk
      have hs' : s = (e x).2 + ((k + ⌊τ q.1⌋ : ℤ) : ℝ) := by simp [e]; linarith
      obtain ⟨h1, h2⟩ := hgO _ hxO hxI
      have e1 : L.curve j s = L.curve j (e x).2 := by
        rw [hs']; simpa using (L.periodic j).int_mul (k + ⌊τ q.1⌋) (e x).2
      have e2 : deriv (L.curve j) s = deriv (L.curve j) (e x).2 := by
        rw [hs']; simpa using (hdper j).int_mul (k + ⌊τ q.1⌋) (e x).2
      exact ⟨by rw [Function.comp_apply, e1]; exact h1,
        by simpa only [P, Function.comp_apply, e1, e2] using h2⟩
  obtain ⟨F, hF⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, SpaceTime) hC hloc
  have hFs : ContDiff ℝ ∞ F := F.contMDiff.contDiff
  refine ⟨ρ, hρ, δ / 2, half_pos hδ, fun i u s => F (L.curve i s, u), fun i => ?_,
    fun i u s => by simp only [L.periodic i s], fun i => funext fun s => ?_, fun u hu huI i s => ?_⟩
  · exact hFs.comp (((L.smooth i).comp contDiff_snd).prodMk contDiff_fst)
  · obtain ⟨h1, h2⟩ := hF (L.curve i s, u₀) i s rfl (by simp; linarith) hu₀
    exact huniq' _ (hδgood (by simpa using hδ)).2 hu₀ i s _ _ h1 (by simpa using hρ) h2
      ⟨hL.1.le (mem_iUnion.2 ⟨i, s, rfl⟩), by simp⟩
  · obtain ⟨h1, h2⟩ := hF (L.curve i s, u) i s rfl hu.le huI
    exact ⟨h2.1, fun x hx hxT hperp =>
      huniq' _ (hδgood (hhalf hu.le)).2 huI i s _ _ hx h1 ⟨hxT, hperp⟩ h2⟩

/-- A curve in a level whose velocity pairs positively with the field runs along the field. -/
lemma exists_pos_smul_of_mem {u : ℝ} (hu : u ∈ I) {c : ℝ → Space} {s : ℝ} {v : Space}
    (hc : HasDerivAt c v s) (hmem : ∀ t, (c t, u) ∈ T) (hpos : 0 < ⟪V (c s, u), v⟫) :
    ∃ r : ℝ, 0 < r ∧ v = r • V (c s, u) := by
  obtain ⟨N, q, hN, hpN, hq, hTq, hdq⟩ := h.exists_equation _ (hmem s) hu
  have h1 : HasDerivAt (fun t => q (c t, u)) (fderiv ℝ q (c s, u) (v, 0)) s :=
    ((hq.contDiffAt (hN.mem_nhds hpN)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt (f := fun t => (c t, u)) s
      (hc.prodMk (hasDerivAt_const s u))
  have h2 : (fun t => q (c t, u)) =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [(hc.continuousAt.prodMk continuousAt_const) (hN.mem_nhds hpN)]
      with t ht using (hTq _ ht hu).1 (hmem t)
  obtain ⟨r, hr⟩ := exists_smul_of_ker
    (A := ((fderiv ℝ q (c s, u)).comp (ContinuousLinearMap.inl ℝ Space ℝ)).toLinearMap)
    (hdq _ hpN).1 (h.ne_zero _ (hmem s) hu) ((hdq _ hpN).2 (hmem s) hu)
    (h1.unique ((hasDerivAt_const s (0 : ℝ × ℝ)).congr_of_eventuallyEq h2))
  refine ⟨r, ?_, hr⟩
  rw [hr, real_inner_smul_right] at hpos
  exact pos_of_mul_pos_left hpos real_inner_self_nonneg

omit h in
/-- The levels of a compact set near a time lie in any tube about the level at that time. -/
lemma eventually_mem_tube (hT : IsCompact T) {u₀ : ℝ} {L : Link} (hL : IsLevelLink T V u₀ L)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ u in 𝓝 u₀, ∀ x, (x, u) ∈ T → ∃ i s, dist x (L.curve i s) < ρ := by
  let U : Set SpaceTime := ⋃ i, ⋃ s, {p | dist p.1 (L.curve i s) < ρ}
  have hU : IsOpen U := isOpen_iUnion fun i => isOpen_iUnion fun s =>
    isOpen_lt (continuous_fst.dist continuous_const) continuous_const
  have hout : u₀ ∉ Prod.snd '' (T \ U) := by
    rintro ⟨⟨x, u⟩, ⟨hxT, hxU⟩, rfl⟩
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 (hL.1.ge hxT)
    exact hxU (mem_iUnion₂.2 ⟨i, s, by simpa [hs] using hρ⟩)
  filter_upwards [((hT.diff hU).image continuous_snd).isClosed.isOpen_compl.mem_nhds hout]
    with u hu x hx
  by_contra hno
  exact hu ⟨_, ⟨hx, fun hxU => hno (by
    obtain ⟨i, s, hs⟩ := mem_iUnion₂.1 hxU; exact ⟨i, s, hs⟩)⟩, rfl⟩

omit h in
/-- A point of the tube has a foot on the link within the tube, at which it is normal to it. -/
lemma exists_normal_foot {L : Link} {x : Space} {ρ : ℝ}
    (hx : ∃ i s, dist x (L.curve i s) < ρ) :
    ∃ i s, dist x (L.curve i s) < ρ ∧ ⟪x - L.curve i s, deriv (L.curve i) s⟫ = 0 := by
  obtain ⟨i₁, s₁, h₁⟩ := hx
  have : Nonempty (Fin L.numComponents) := ⟨i₁⟩
  have hf : Continuous fun p : Fin L.numComponents × ℝ => dist x (L.curve p.1 p.2) :=
    continuous_const.dist (continuous_prod_of_discrete_left.2 fun i => (L.smooth i).continuous)
  obtain ⟨⟨i, s⟩, -, hmin⟩ :=
    ((isCompact_univ (X := Fin L.numComponents)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_isMinOn
      ⟨(i₁, 0), mem_univ _, left_mem_Icc.2 zero_le_one⟩ hf.continuousOn
  have hle : ∀ j t, dist x (L.curve i s) ≤ dist x (L.curve j t) := fun j t => by
    have hle := isMinOn_iff.1 hmin (j, Int.fract t)
      (mk_mem_prod (mem_univ j) (show Int.fract t ∈ Icc (0 : ℝ) 1 from
        ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩))
    simp only at hle
    rwa [periodic_one_fract (L.periodic j) t] at hle
  refine ⟨i, s, (hle i₁ s₁).trans_lt h₁, ?_⟩
  have hd := (((L.smooth i).differentiable (by simp) s).hasDerivAt).const_sub x
  have hloc : IsLocalMin (fun t => ⟪x - L.curve i t, x - L.curve i t⟫) s :=
    Eventually.of_forall fun t => by
      simp only [real_inner_self_eq_norm_sq, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (hle i t) 2
  have h0 := hloc.hasDerivAt_eq_zero (hd.inner ℝ hd)
  simp only [inner_neg_right, real_inner_comm (x - L.curve i s)] at h0
  linarith

/-- Near a time the levels are the members of one smooth family of curves, which starts at the
level link. -/
theorem exists_levelFamily (hT : IsCompact T) {u₀ : ℝ} (hu₀ : u₀ ∈ I) {L : Link}
    (hL : IsLevelLink T V u₀ L) :
    ∃ δ > (0 : ℝ), ∃ H : Fin L.numComponents → ℝ → ℝ → Space,
      (∀ i, ContDiff ℝ ∞ (uncurry (H i))) ∧ (∀ i u, Periodic (H i u) 1) ∧
      (∀ i, H i u₀ = L.curve i) ∧ ∀ u ∈ I, dist u u₀ < δ → ∃ L' : Link,
        ∃ e : Fin L.numComponents ≃ Fin L'.numComponents,
          (∀ i, L'.curve (e i) = H i u) ∧ IsLevelLink T V u L' := by
  obtain ⟨ρ, hρ, δ, hδ, H, hH, hper, hH0, hmem⟩ := h.exists_tubeFamily hu₀ hL
  have hd : ∀ i u s, HasDerivAt (H i u) (deriv (H i u) s) s := fun i u s =>
    (((hH i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
  have hpos : ∀ᶠ u in 𝓝 u₀, ∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
      0 < ⟪V (H i u s, u), deriv (H i u) s⟫ := by
    refine eventually_all.2 fun i =>
      isCompact_Icc.eventually_forall_of_forall_eventually fun s _ => ?_
    have hcont : Continuous fun z : ℝ × ℝ => ⟪V (H i z.1 z.2, z.1), deriv (H i z.1) z.2⟫ :=
      (h.smooth.continuous.comp (((hH i).continuous : Continuous (uncurry (H i))).prodMk
        continuous_fst)).inner (continuous_deriv_family (hH i))
    refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
    obtain ⟨r, hr, hrd⟩ := hL.2 i s
    simp only [hH0, hrd, real_inner_smul_right]
    exact mul_pos hr (real_inner_self_pos.2
      (h.ne_zero (L.curve i s, u₀) (hL.1.le (mem_iUnion.2 ⟨i, s, rfl⟩)) hu₀))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 ((hpos.and
    (L.eventually_eq_imp_of_family hH hper hH0)).and (eventually_mem_tube hT hL hρ))
  refine ⟨min ε δ, lt_min hε hδ, H, hH, hper, hH0, fun u huI hu => ?_⟩
  obtain ⟨⟨hp, hinj⟩, hcov⟩ := hε' (lt_of_lt_of_le hu (min_le_left _ _))
  have hu' := hmem u (lt_of_lt_of_le hu (min_le_right _ _)) huI
  have hp' : ∀ i s, 0 < ⟪V (H i u s, u), deriv (H i u) s⟫ := fun i s => by
    have := hp i _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    rwa [periodic_one_fract (hper i u),
      periodic_one_fract (periodic_one_deriv (hper i u))] at this
  let L' : Link :=
    { numComponents := L.numComponents
      curve := fun i => H i u
      smooth := fun i => (hH i).comp (contDiff_const.prodMk contDiff_id)
      periodic := fun i => hper i u
      deriv_ne_zero := fun i s h0 => (hp' i s).ne' (by rw [h0, inner_zero_right])
      eq_imp := hinj }
  refine ⟨L', Equiv.refl _, fun i => rfl, subset_antisymm
    (iUnion_subset fun i => range_subset_iff.2 fun s => (hu' i s).1) fun x hx => ?_,
    fun i s => h.exists_pos_smul_of_mem huI (hd i u s) (fun t => (hu' i t).1) (hp' i s)⟩
  obtain ⟨i, s, hdist, hperp⟩ := exists_normal_foot (hcov x hx)
  exact mem_iUnion.2 ⟨i, s, ((hu' i s).2 x hdist hx hperp).symm⟩

/-- Near a time the levels are the members of one family of curves: their components follow an
isotopy, and a label of the components goes along as a continuous function. -/
theorem exists_tracked_near (hT : IsCompact T) (hIc : I.OrdConnected) {u₀ : ℝ} (hu₀ : u₀ ∈ I) :
    ∃ ε > 0, ∀ a ∈ I, ∀ b ∈ I, dist a u₀ < ε → dist b u₀ < ε → a ≤ b →
      IsTrackedBetween T V a b := by
  obtain ⟨L, hL⟩ := h.exists_levelLink hT hu₀
  obtain ⟨δ, hδ, H, hH, hper, hH0, hlink⟩ := h.exists_levelFamily hT hu₀ hL
  have hnum : ∀ u ∈ I, dist u u₀ < δ → ∀ L', IsLevelLink T V u L' →
      ∃ (e : Fin L.numComponents ≃ Fin L'.numComponents)
        (g : Fin L.numComponents → CircleReparam),
        ∀ i s, H i u s = L'.curve (e i) ((g i).toFun s) := fun u huI hu L' hL' => by
    obtain ⟨M, eM, heM, hM⟩ := hlink u huI hu
    obtain ⟨e, g, hg⟩ := hM.exists_reparam hL'
    exact ⟨eM.trans e, fun i => g (eM i), fun i s => by rw [← heM]; exact hg (eM i) s⟩
  refine ⟨δ, hδ, fun a ha b hb hau hbu hab La Lb hLa hLb => ?_⟩
  have hmid : ∀ u ∈ Icc a b, u ∈ I ∧ dist u u₀ < δ := fun u hu =>
    ⟨hIc.out ha hb hu, by
      rw [Real.dist_eq, abs_lt] at hau hbu ⊢
      constructor <;> linarith [hu.1, hu.2]⟩
  obtain ⟨ψ, hψ⟩ := Link.exists_ambientIsotopy_of_family hH (a := a) (b := b) fun u hu => by
    rw [uIcc_of_le hab] at hu
    obtain ⟨M, eM, heM, -⟩ := hlink u (hmid u hu).1 (hmid u hu).2
    exact ⟨M, eM, heM⟩
  obtain ⟨ea, ga, hga⟩ := hnum a ha hau La hLa
  obtain ⟨eb, gb, hgb⟩ := hnum b hb hbu Lb hLb
  refine ⟨ea.symm.trans eb, ψ, fun k => (ga (ea.symm k)).symm.trans (gb (ea.symm k)),
    fun k t => ?_, fun f => ?_⟩
  · obtain ⟨i, rfl⟩ := ea.surjective k
    obtain ⟨s, rfl⟩ := (ga i).surjective t
    rw [← hga, hψ, hgb]
    show _ = Lb.curve (eb (ea.symm (ea i))) ((gb (ea.symm (ea i))).toFun
      ((ga (ea.symm (ea i))).symm.toFun ((ga i).toFun s)))
    rw [ea.symm_apply_apply]
    exact congrArg (fun r => Lb.curve (eb i) ((gb i).toFun r))
      ((ga i).toOrderIso.symm_apply_apply s).symm
  classical
  set G : SpaceTime → Bool := fun p =>
    if hp : ∃ i s, H i p.2 s = p.1 then f (eb hp.choose) else false
  have hG : ∀ i s, ∀ u ∈ Icc a b, G (H i u s, u) = f (eb i) := fun i s u hu => by
    obtain ⟨Lu, hLu⟩ := h.exists_levelLink hT (hmid u hu).1
    obtain ⟨eu, gu, hgu⟩ := hnum u (hmid u hu).1 (hmid u hu).2 Lu hLu
    have hp : ∃ j t, H j (H i u s, u).2 t = (H i u s, u).1 := ⟨i, s, rfl⟩
    obtain ⟨t, ht⟩ := hp.choose_spec
    have ht := (hgu hp.choose t).symm.trans (ht.trans (hgu i s))
    simp only [G, dif_pos hp]
    exact congrArg (f ∘ eb) (eu.injective (Lu.eq_imp _ _ _ _ ht).1)
  refine ⟨G, ?_, fun k t => ?_, fun k t => ?_⟩
  · set S : Fin L.numComponents → Set SpaceTime := fun i =>
      (fun z : ℝ × ℝ => (H i z.1 z.2, z.1)) '' (Icc a b ×ˢ Icc 0 1)
    refine ((locallyFinite_of_finite S).continuousOn_iUnion (fun i => ?_) fun i => ?_).mono ?_
    · exact ((isCompact_Icc.prod isCompact_Icc).image
        ((hH i).continuous.prodMk continuous_fst)).isClosed
    · refine (continuousOn_const (c := f (eb i))).congr ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hG i z.2 z.1 hz.1
    · rintro ⟨x, u⟩ ⟨hxT, hu⟩
      obtain ⟨Lu, hLu⟩ := h.exists_levelLink hT (hmid u hu).1
      obtain ⟨eu, gu, hgu⟩ := hnum u (hmid u hu).1 (hmid u hu).2 Lu hLu
      obtain ⟨j, t, rfl⟩ := mem_iUnion.1 (hLu.1.ge hxT)
      obtain ⟨i, rfl⟩ := eu.surjective j
      obtain ⟨s, rfl⟩ := (gu i).surjective t
      refine mem_iUnion.2 ⟨i, (u, Int.fract s),
        ⟨hu, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, Prod.ext ?_ rfl⟩
      exact (periodic_one_fract (hper i u) s).trans (hgu i s)
  · obtain ⟨i, rfl⟩ := ea.surjective k
    obtain ⟨s, rfl⟩ := (ga i).surjective t
    rw [← hga, hG i s a (left_mem_Icc.2 hab), Equiv.trans_apply, ea.symm_apply_apply]
  · obtain ⟨i, rfl⟩ := eb.surjective k
    obtain ⟨s, rfl⟩ := (gb i).surjective t
    rw [← hgb, hG i s b (right_mem_Icc.2 hab)]

omit h in
/-- Tracking composes. -/
lemma _root_.Canon.IsTrackedBetween.trans (hT : IsClosed T) {a c b : ℝ} (hac : a ≤ c)
    (hcb : c ≤ b) {Lc : Link} (hLc : IsLevelLink T V c Lc) (h₁ : IsTrackedBetween T V a c)
    (h₂ : IsTrackedBetween T V c b) : IsTrackedBetween T V a b := fun La Lb hLa hLb => by
  classical
  obtain ⟨e₁, ψ₁, g₁, hψ₁, hlab₁⟩ := h₁ La Lc hLa hLc
  obtain ⟨e₂, ψ₂, g₂, hψ₂, hlab₂⟩ := h₂ Lc Lb hLc hLb
  refine ⟨e₁.trans e₂, ψ₁.trans ψ₂, fun k => (g₁ k).trans (g₂ (e₁ k)), fun k t => ?_, fun f => ?_⟩
  · show ψ₂.toFun 1 (ψ₁.toFun 1 _) = _
    rw [hψ₁, hψ₂]
    rfl
  obtain ⟨G₁, hG₁, hGa, hGc₁⟩ := hlab₁ (f ∘ e₂)
  obtain ⟨G₂, hG₂, hGc₂, hGb⟩ := hlab₂ f
  have hagree : ∀ p ∈ T, p.2 = c → G₁ p = G₂ p := fun p hp hpc => by
    obtain ⟨k, t, hkt⟩ := mem_iUnion.1 (hLc.1.ge (show (p.1, c) ∈ T from hpc ▸ hp))
    rw [show p = (Lc.curve k t, c) from Prod.ext hkt.symm hpc, hGc₁, hGc₂]
    rfl
  refine ⟨fun p => if p.2 ≤ c then G₁ p else G₂ p, ?_,
    fun k t => (if_pos hac).trans (hGa k t), fun k t => ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hac hcb, preimage_union, inter_union_distrib_left]
    refine ContinuousOn.union_of_isClosed (hG₁.congr fun p hp => if_pos hp.2.2)
      (hG₂.congr fun p hp => ?_) (hT.inter (isClosed_Icc.preimage continuous_snd))
      (hT.inter (isClosed_Icc.preimage continuous_snd))
    split_ifs with hle
    · exact hagree p hp.1 (le_antisymm hle hp.2.1)
    · rfl
  · show (if b ≤ c then G₁ _ else G₂ _) = _
    split_ifs with hle
    · rw [hagree _ (hLb.1.le (mem_iUnion.2 ⟨k, t, rfl⟩)) (le_antisymm hle hcb), hGb]
    · exact hGb k t

/-- Over a connected set of times the components of the levels follow an isotopy, and a label of
them goes along as a continuous function on the surface between. -/
theorem exists_tracked (hT : IsCompact T) (hIc : IsPreconnected I) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (hab : a ≤ b) : IsTrackedBetween T V a b := by
  have hsub : ∀ u ∈ Icc a b, u ∈ I := fun u hu => hIc.Icc_subset ha hb hu
  choose ε hε hnear using fun u : Icc a b =>
    h.exists_tracked_near hT hIc.ordConnected (hsub u u.2)
  obtain ⟨τ, h0, hmono, ⟨n, hn⟩, hτ⟩ := exists_monotone_Icc_subset_open_cover_Icc hab
    (c := fun u : Icc a b => {v | dist (v : ℝ) u < ε u})
    (fun u => isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)
    fun v _ => mem_iUnion.2 ⟨v, by simpa using hε v⟩
  have hstep : ∀ k, IsTrackedBetween T V (τ k) (τ (k + 1)) := fun k => by
    obtain ⟨u, hu⟩ := hτ k
    have hle := hmono k.le_succ
    exact hnear u _ (hsub _ (τ k).2) _ (hsub _ (τ (k + 1)).2) (hu (left_mem_Icc.2 hle))
      (hu (right_mem_Icc.2 hle)) hle
  have hall : ∀ k, IsTrackedBetween T V (τ 0) (τ (k + 1)) := fun k => by
    induction k with
    | zero => exact hstep 0
    | succ k ih =>
      obtain ⟨Lc, hLc⟩ := h.exists_levelLink hT (hsub _ (τ (k + 1)).2)
      exact ih.trans hT.isClosed (hmono k.succ.zero_le) (hmono (k + 1).le_succ) hLc (hstep (k + 1))
  simpa [h0, hn (n + 1) n.le_succ] using hall n

/-- The levels over a connected set of times are isotopic links. -/
theorem isIsotopic (hT : IsCompact T) (hIc : IsPreconnected I) {a b : ℝ}
    (ha : a ∈ I) (hb : b ∈ I) {La Lb : Link} (hLa : IsLevelLink T V a La)
    (hLb : IsLevelLink T V b Lb) : La.IsIsotopic Lb := by
  rcases le_total a b with hab | hab
  · obtain ⟨e, ψ, g, hψ, -⟩ := h.exists_tracked hT hIc ha hb hab La Lb hLa hLb
    exact ⟨e, ψ, g, hψ⟩
  · obtain ⟨e, ψ, g, hψ, -⟩ := h.exists_tracked hT hIc hb ha hab Lb La hLb hLa
    exact Link.IsIsotopic.symm ⟨e, ψ, g, hψ⟩

end Canon.IsLevelField

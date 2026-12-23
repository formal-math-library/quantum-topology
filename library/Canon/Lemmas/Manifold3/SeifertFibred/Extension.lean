import Canon.Lemmas.Manifold3.SeifertFibred.PositiveTransition

/-!
# Extending a map over the core of a tube

A map of a tube without its core into a tube of the same type, over the identity of the charts,
moves the points along the fibres.  If it keeps positivity and carries a curve over the identity
to one of the same winding of the circle coordinate, the motion winds around neither the meridian
nor the longitude, so outside a neighbourhood of the core it agrees with a positive
homeomorphism of the tubes.

* `Manifold3.degree_comp_off_core`: the degree of a circle-valued map on a loop off the core.
* `Manifold3.SeifertFibration.IsTube.degree_motion_eq_one`: a positive motion along the fibres
  has degree one on them.
* `Manifold3.SeifertFibration.IsTubeChart.exists_extension`: the homeomorphism.
-/

open Set Filter Topology Metric
open Function (Injective comp_apply)
open scoped Manifold
open Jordan (dir)

namespace Manifold3

/-- On a loop off the core, a circle-valued map has the degree given by its degrees on the
meridian and on the longitude. -/
theorem degree_comp_off_core {θ : ℂ × Circle → Circle} (hθ : ContinuousOn θ {a | a.1 ≠ 0})
    {f g : C(Circle, Circle)} (hf : ∀ u : Circle, f u = θ ((u : ℂ), 1))
    (hg : ∀ w : Circle, g w = θ (1, w)) {L : C(Circle, ℂ × Circle)} (hL : ∀ u, (L u).1 ≠ 0)
    {k u w : C(Circle, Circle)} (hk : ∀ z, k z = θ (L z)) (hu : ∀ z, u z = dir (L z).1)
    (hw : ∀ z, w z = (L z).2) :
    Circle.degree k =
      Circle.degree f * Circle.degree u + Circle.degree g * Circle.degree w := by
  set F := Circle.degree f
  set G := Circle.degree g
  let θ' : ℂ × Circle → Circle := fun a => θ a * (dir a.1 ^ (-F) * a.2 ^ (-G))
  have hθ' : ContinuousOn θ' {a | a.1 ≠ 0} :=
    hθ.mul (((continuous_zpow _).comp_continuousOn
      (Jordan.continuousOn_dir.comp continuous_fst.continuousOn fun a ha => ha)).mul
      ((continuous_zpow _).comp continuous_snd).continuousOn)
  let f' : C(Circle, Circle) := ⟨fun z => f z ^ (1 : ℤ) * z ^ (-F),
    ((continuous_zpow _).comp f.continuous).mul (continuous_zpow _)⟩
  let g' : C(Circle, Circle) := ⟨fun z => g z ^ (1 : ℤ) * z ^ (-G),
    ((continuous_zpow _).comp g.continuous).mul (continuous_zpow _)⟩
  have hf' : Circle.degree f' = 0 :=
    (Circle.degree_zpow_mul_zpow f (ContinuousMap.id _) 1 (-F)).trans (by
      rw [Circle.degree_id]; ring)
  have hg' : Circle.degree g' = 0 :=
    (Circle.degree_zpow_mul_zpow g (ContinuousMap.id _) 1 (-G)).trans (by
      rw [Circle.degree_id]; ring)
  have h1 : dir (1 : ℂ) = 1 := by rw [← Circle.coe_one, Circle.dir_coe]
  obtain ⟨Δ, hΔ, hΔθ⟩ := exists_lift_off_core hθ' (f := f') (g := g')
    (fun z => by simp [f', θ', hf, Circle.dir_coe]) (fun z => by simp [g', θ', hg, h1]) hf' hg'
  let e : C(Circle, Circle) :=
    ⟨fun z => Circle.exp (Δ (L z)), Circle.exp.continuous.comp (hΔ.comp_continuous L.continuous hL)⟩
  let m : C(Circle, Circle) := ⟨fun z => u z ^ F * w z ^ G,
    ((continuous_zpow _).comp u.continuous).mul ((continuous_zpow _).comp w.continuous)⟩
  have he : Circle.degree e = 0 :=
    Circle.degree_eq_of_lift (F := fun t => Δ (L (Circle.exp t))) (t := 0)
      (hΔ.comp_continuous (L.continuous.comp Circle.exp.continuous) fun t => hL _)
      (fun t => rfl) (by simp [Circle.exp_two_pi])
  have hke : k = ⟨fun z => e z ^ (1 : ℤ) * m z ^ (1 : ℤ),
      ((continuous_zpow _).comp e.continuous).mul ((continuous_zpow _).comp m.continuous)⟩ :=
    ContinuousMap.ext fun z => by
      simp only [ContinuousMap.coe_mk, zpow_one, e, m, hΔθ _ (hL z), θ', hk, hu, hw, zpow_neg,
        ← mul_inv, inv_mul_cancel_right]
  rw [hke, Circle.degree_zpow_mul_zpow, he, one_mul, one_mul, zero_add]
  exact Circle.degree_zpow_mul_zpow u w F G

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) 1 M']
  {S : SeifertFibration M} {S' : SeifertFibration M'} {o' : Manifold.Orientation (𝓡 3) M'}
  {p : ℤ} {q : ℕ} {φ : ℂ × Circle → M} {φ' : ℂ × Circle → M'} {j' : ℂ → Quotient S'.fibres}

/-- A motion along the fibres of a positive tube that is positive near a fibre has degree one on
it. -/
theorem SeifertFibration.IsTube.degree_motion_eq_one (h : S'.IsTube p q φ') {a : ℂ × Circle}
    (hpos : IsPositiveAt o' φ' a) {ψ : ℂ × Circle → M'} {θ : ℂ × Circle → Circle}
    (hψc : ContinuousOn ψ {a | a.1 ≠ 0}) (hψ : IsPositiveAt o' ψ ((1 : ℂ), 1))
    (hθ : ContinuousOn θ {a | a.1 ≠ 0})
    (he : ∀ b : ℂ × Circle, b.1 ≠ 0 → φ' (tubeAct p q (θ b) b) = ψ b) {k : C(Circle, Circle)}
    (hk : ∀ η, k η = θ (tubeAct p q η ((1 : ℂ), 1)) * η) (hki : Injective k) :
    Circle.degree k = 1 := by
  refine (Circle.degree_eq_one_or_neg_one_of_injective k hki).resolve_right fun hD => ?_
  let a₀ : ℂ × Circle := (1, 1)
  have ha₀ : a₀.1 ≠ 0 := one_ne_zero
  obtain ⟨ρ, -, hχ, hχp, -, -, -⟩ := h.exists_offCore hpos ha₀
  let Sg : ℂ × Circle → ℂ × Circle := fun b => tubeAct p q b.2 (discMap a₀.1 ρ b.1, a₀.2)
  have hSgc : Continuous Sg :=
    (continuous_tubeAct (p := p) (q := q)).comp (continuous_snd.prodMk
      ((show Continuous fun b : ℂ × Circle => discMap a₀.1 ρ b.1 by
        unfold discMap
        have h2 : Continuous fun b : ℂ × Circle => (√(1 + ‖b.1‖ ^ 2))⁻¹ :=
          (by fun_prop : Continuous fun b : ℂ × Circle => √(1 + ‖b.1‖ ^ 2)).inv₀
            fun b => (Real.sqrt_pos.2 (by positivity)).ne'
        fun_prop).prodMk continuous_const))
  set a₁ : ℂ × Circle := (0, 1)
  have hSg₁ : Sg a₁ = a₀ := by simp [Sg, a₁, discMap_zero, tubeAct_one]
  -- the map read in the tube around the fibre
  have hψp : IsPositiveAt o' (ψ ∘ Sg) a₁ := by
    let f : ℂ × ℝ → ℂ × ℝ := fun x => coverInv a₀ (Sg (coverMap a₁ x))
    have hf0 : f 0 = 0 := by simp [f, coverMap_zero, hSg₁, coverInv]
    have hfc : ContinuousAt f 0 := by
      rw [ContinuousAt, hf0]
      exact (tendsto_coverInv a₀).comp
        ((hSgc.comp (continuous_coverMap a₁)).tendsto' 0 a₀ (by simp [coverMap_zero, hSg₁]))
    have hf : ∀ᶠ x in 𝓝 0, Sg (coverMap a₁ x) = coverMap (Sg a₁) (f x) :=
      Eventually.of_forall fun x => by simp [f, hSg₁, coverMap_coverInv]
    exact IsPositiveAt.comp_cover (hSg₁.symm ▸ hψ) hf0 hf
      (IsPositiveAt.of_comp_cover (Z := Sg) (h.isPositiveAt_of_isPositiveAt hpos _) hχp
        isOpen_univ h.isOpenEmbedding.continuous.continuousOn h.isOpenEmbedding.injective.injOn
        (mem_univ _) hf0 hfc hf)
  let T : ℂ × Circle → ℂ × Circle := fun b => (b.1, θ (Sg b) * b.2)
  have hoff : ∀ᶠ b in 𝓝 a₁, (Sg b).1 ≠ 0 :=
    hSgc.fst.continuousAt.eventually_ne (by rw [hSg₁]; exact ha₀)
  have hmem : {b : ℂ × Circle | b.1 ≠ 0} ∈ 𝓝 a₀ :=
    (isOpen_ne_fun continuous_fst continuous_const).mem_nhds ha₀
  have hTc : ContinuousAt T a₁ :=
    continuousAt_fst.prodMk
      ((ContinuousAt.comp_of_eq (hθ.continuousAt hmem) hSgc.continuousAt hSg₁).mul continuousAt_snd)
  set b₁ := T a₁ with hb₁
  let f : ℂ × ℝ → ℂ × ℝ := fun x => coverInv b₁ (T (coverMap a₁ x))
  have hf0 : f 0 = 0 := by simp [f, coverMap_zero, ← hb₁, coverInv]
  have hfc : ContinuousAt f 0 := by
    rw [ContinuousAt, hf0]
    exact (tendsto_coverInv b₁).comp
      (hTc.tendsto.comp ((continuous_coverMap a₁).tendsto' 0 a₁ (coverMap_zero a₁)))
  have hop : IsOrientationPreservingAt f 0 := by
    refine IsPositiveAt.isOrientationPreservingAt_change
      (ContinuousAt.comp_of_eq (hψc.continuousAt hmem) hSgc.continuousAt hSg₁)
      hχ.isOpenEmbedding hψp (hχ.isPositiveAt_of_isPositiveAt hχp b₁) hf0 hfc ?_
    filter_upwards [((continuous_coverMap a₁).tendsto' 0 a₁ (coverMap_zero a₁)).eventually hoff]
      with x hx
    rw [comp_apply, ← he _ hx]
    simp only [f, coverMap_coverInv]
    simp only [T, Sg, tubeAct_mul]
  -- along the fibre it goes backwards
  obtain ⟨F, hF⟩ := Circle.exists_lift k
  have hFi : Injective F := fun s t hst => by
    obtain ⟨n, rfl⟩ := Circle.exp_eq_exp.1 (hki
      (show k (Circle.exp s) = k (Circle.exp t) by rw [← hF, ← hF, hst]))
    rw [Circle.lift_add_int_mul F.continuous hF, hD] at hst
    have hn : (n : ℝ) = 0 := by
      push_cast at hst
      nlinarith [Real.pi_pos]
    simp [hn]
  have hFa : StrictAnti F := (F.continuous.strictMono_of_inj hFi).resolve_left fun hm => by
    have h2 := hm (show (0 : ℝ) < 0 + 2 * Real.pi by positivity)
    rw [Circle.lift_add_two_pi F.continuous hF, hD] at h2
    push_cast at h2
    linarith [Real.pi_pos]
  set s : Set ℝ := {t | |F t - F 0| < Real.pi}
  have hs : s ∈ 𝓝 0 := (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
    simpa [s] using Real.pi_pos)
  have hfs : ∀ t ∈ s, (f (0, t)).2 = F t - F 0 := fun t ht => by
    obtain ⟨h3, h4⟩ := abs_lt.1 (show |F t - F 0| < Real.pi from ht)
    have hkT : ∀ η : Circle, (T (0, η)).2 = k η := fun η => by
      simp [T, Sg, hk, discMap_zero, a₀]
    have hc : coverMap a₁ (0, t) = (0, Circle.exp t) := by simp [coverMap, a₁]
    simp only [f, coverInv, hc, b₁, a₁, hkT, ← hF t,
      show k 1 = Circle.exp (F 0) by rw [hF, Circle.exp_zero], ← Circle.exp_neg, ← Circle.exp_add,
      ← sub_eq_add_neg, Circle.arg_exp h3 h4.le]
  have hid : IsOrientationPreservingAt (fun z : ℂ => (f (z, 0)).1) 0 := by
    have : (fun z : ℂ => (f (z, 0)).1) = id := funext fun z => by
      simp [f, coverInv, T, coverMap, b₁, a₁]
    rw [this]
    exact Complex.isOrientationPreservingAt_of_hasDerivAt (hasDerivAt_id 0) one_ne_zero
      (Eventually.of_forall fun z => continuousAt_id)
  refine hop.not_prodMap_conj_comp (isOrientationPreservingAt_conj_comp_of_fibred
    hop.eventually_continuousAt (Eventually.of_forall fun x hx => ?_) (Or.inr ⟨hid, ?_⟩))
  · simpa [f, coverInv, T, coverMap, b₁, a₁] using hx
  · refine StrictMonoOn.isOrientationPreservingAt (s := s) (fun t ht t' ht' htt => ?_) ?_ hs
    · simp only [Prod.fst_zero, hfs t ht, hfs t' ht']
      linarith [hFa htt]
    · exact ((F.continuous.sub (continuous_const (y := F 0))).neg.continuousOn).congr fun t ht => by
        simp only [Prod.fst_zero, hfs t ht, Pi.neg_apply, Pi.sub_apply]

/-- A map of a tube without its core over the identity of the charts, keeping positivity and
carrying a curve over the identity to one of equal winding of the circle coordinate, agrees
outside a neighbourhood of the core with a positive homeomorphism of the tubes over the
projection. -/
theorem SeifertFibration.IsTubeChart.exists_extension (h' : S'.IsTubeChart p q φ' j')
    (hpos' : IsPositiveAt o' φ' (0, 1)) (h : S.IsTube p q φ) {g : M → M'}
    (hgc : ContinuousOn g (φ '' {a | a.1 ≠ 0})) (hgi : InjOn g (φ '' {a | a.1 ≠ 0}))
    (hgj : ∀ a : ℂ × Circle, a.1 ≠ 0 → S'.fibreMk (g (φ a)) = j' (tubeProj p q a))
    (hgp : ∀ a : ℂ × Circle, a.1 ≠ 0 → IsPositiveAt o' (g ∘ φ) a)
    {δ : ℝ} (hδ : 0 < δ) {c c' : ℂ → ℂ × Circle}
    (hc : ContinuousOn c (closedBall 0 δ \ {0})) (hc' : ContinuousOn c' (closedBall 0 δ \ {0}))
    (hcv : ∀ v ∈ closedBall 0 δ \ {0}, tubeProj p q (c v) = v)
    (hcv' : ∀ v ∈ closedBall 0 δ \ {0}, tubeProj p q (c' v) = v)
    (hgcc : ∀ v ∈ closedBall 0 δ \ {0}, g (φ (c v)) = φ' (c' v))
    (hw : Circle.winding (fun v => (c v).2) 0 δ = Circle.winding (fun v => (c' v).2) 0 δ)
    {r : ℝ} (hr : 0 < r) :
    ∃ Φ : ℂ × Circle ≃ₜ ℂ × Circle, (∀ a, tubeProj p q (Φ a) = tubeProj p q a) ∧
      (∀ a, r ≤ ‖a.1‖ → φ' (Φ a) = g (φ a)) ∧ ∀ a, IsPositiveAt o' (φ' ∘ Φ) a := by
  obtain ⟨x, y, hxy⟩ := id h.isCoprime
  set A : Set (ℂ × Circle) := {a | a.1 ≠ 0}
  let e := h'.isTube.isOpenEmbedding.toOpenPartialHomeomorph φ'
  let Z : ℂ × Circle → ℂ × Circle := fun a => e.symm (g (φ a))
  have hZ : ∀ a ∈ A, φ' (Z a) = g (φ a) ∧ tubeProj p q (Z a) = tubeProj p q a := fun a ha => by
    obtain ⟨b, hb, hb'⟩ := h'.exists_eq (hgj a ha)
    have : Z a = b := by simp only [Z, ← hb, e, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    rw [this]
    exact ⟨hb, hb'⟩
  have hψc : ContinuousOn (g ∘ φ) A :=
    hgc.comp h.isOpenEmbedding.continuous.continuousOn (mapsTo_image φ A)
  have hZc : ContinuousOn Z A := e.continuousOn_symm.comp hψc fun a ha => by
    simpa [e] using (⟨Z a, (hZ a ha).1⟩ : g (φ a) ∈ range φ')
  have hZA : ∀ a ∈ A, (Z a).1 ≠ 0 := fun a ha h0 => ha <| (tubeProj_eq_zero_iff h.ne_zero).1
    ((hZ a ha).2.symm.trans ((tubeProj_eq_zero_iff h.ne_zero).2 h0))
  let θ : ℂ × Circle → Circle := fun a =>
    (dir (Z a).1 * dir a.1 ^ (-1 : ℤ)) ^ x * ((Z a).2 * a.2 ^ (-1 : ℤ)) ^ y
  have hθ : ContinuousOn θ A :=
    ((continuous_zpow x).comp_continuousOn ((Jordan.continuousOn_dir.comp hZc.fst hZA).mul
      ((continuous_zpow _).comp_continuousOn
        (Jordan.continuousOn_dir.comp continuous_fst.continuousOn fun a ha => ha)))).mul
      ((continuous_zpow y).comp_continuousOn (hZc.snd.mul
        ((continuous_zpow _).comp continuous_snd).continuousOn))
  have hθZ : ∀ a ∈ A, tubeAct p q (θ a) a = Z a := fun a ha => by
    obtain ⟨η, hη⟩ := (tubeProj_eq_iff h.isCoprime h.ne_zero).1 (hZ a ha).2.symm
    have h1 : dir (Z a).1 = η ^ p * dir a.1 := by
      have e : (Z a).1 = ((‖a.1‖ : ℝ) : ℂ) * ((η ^ p * dir a.1 : Circle) : ℂ) := by
        rw [hη, Circle.coe_mul, mul_left_comm, Jordan.norm_mul_dir ha]
        rfl
      rw [e, Jordan.dir_ofReal_mul (norm_pos_iff.2 ha)]
    have h2 : (Z a).2 = η ^ (q : ℤ) * a.2 := by rw [hη, zpow_natCast]; rfl
    simp only [θ, h1, h2, zpow_neg_one, mul_inv_cancel_right, Circle.zpow_zpow_eq_self hxy]
    exact hη.symm
  have hAact : ∀ (η : Circle), ∀ a ∈ A, tubeAct p q η a ∈ A := fun η a ha =>
    mul_ne_zero (Circle.coe_ne_zero _) ha
  have hinj : ∀ a ∈ A, Injective fun η => θ (tubeAct p q η a) * η := fun a ha η η' hη => by
    have h1 : ∀ η, Z (tubeAct p q η a) = tubeAct p q (θ (tubeAct p q η a) * η) a := fun η => by
      rw [tubeAct_mul, hθZ _ (hAact η a ha)]
    refine tubeAct_injective h.isCoprime ha (h.isOpenEmbedding.injective
      (hgi (mem_image_of_mem φ (hAact η a ha)) (mem_image_of_mem φ (hAact η' a ha)) ?_))
    rw [← (hZ _ (hAact η a ha)).1, ← (hZ _ (hAact η' a ha)).1, h1, h1]
    exact congrArg (fun u => φ' (tubeAct p q u a)) hη
  let f₁ : C(Circle, Circle) := ⟨fun u => θ ((u : ℂ), 1),
    hθ.comp_continuous (by fun_prop) fun u => Circle.coe_ne_zero u⟩
  let g₁ : C(Circle, Circle) := ⟨fun w => θ (1, w),
    hθ.comp_continuous (by fun_prop) fun w => one_ne_zero⟩
  -- on a fibre
  let L : C(Circle, ℂ × Circle) := ⟨fun η => tubeAct p q η (1, 1),
    continuous_tubeAct.comp (continuous_id.prodMk continuous_const)⟩
  have hL : ∀ η, L η ∈ A := fun η => hAact η _ one_ne_zero
  let k : C(Circle, Circle) := ⟨fun η => θ (L η), hθ.comp_continuous L.continuous hL⟩
  have hk : Circle.degree f₁ * p + Circle.degree g₁ * q = 0 := by
    have h1 := degree_comp_off_core hθ (f := f₁) (g := g₁) (fun u => rfl) (fun w => rfl) hL
      (k := k) (u := ⟨fun z => z ^ p, continuous_zpow p⟩)
      (w := ⟨fun z => z ^ (q : ℤ), continuous_zpow _⟩) (fun z => rfl)
      (fun z => by simp [L, tubeAct, -Circle.coe_zpow, Circle.dir_coe])
      (fun z => by simp [L, tubeAct])
    rw [Circle.degree_zpow, Circle.degree_zpow] at h1
    have h2 := h'.isTube.degree_motion_eq_one hpos' hψc (hgp (1, 1) one_ne_zero) hθ
      (fun b hb => by rw [hθZ b hb, (hZ b hb).1]; rfl)
      (k := ⟨fun η => k η ^ (1 : ℤ) * η ^ (1 : ℤ),
        ((continuous_zpow _).comp k.continuous).mul (continuous_zpow _)⟩)
      (fun η => by simp [k, L]) (fun η η' hη => hinj (1, 1) one_ne_zero (by simpa [k, L] using hη))
    have h3 := (Circle.degree_zpow_mul_zpow k (ContinuousMap.id _) 1 1).symm.trans h2
    rw [Circle.degree_id, h1] at h3
    linarith
  -- on the curve
  have hsph : sphere (0 : ℂ) δ ⊆ closedBall 0 δ \ {0} := fun v hv =>
    ⟨sphere_subset_closedBall hv, ne_of_mem_sphere hv hδ.ne'⟩
  have hcA : ∀ v ∈ sphere (0 : ℂ) δ, c v ∈ A := fun v hv =>
    fst_ne_zero_of_tubeProj_eq h.ne_zero (hcv v (hsph hv)) (hsph hv).2
  have hd : ContinuousOn (fun v => dir (c v).1) (sphere 0 δ) :=
    Jordan.continuousOn_dir.comp (hc.mono hsph).fst hcA
  obtain ⟨θ₀, hθ₀, hθ₀0, hθ₀c⟩ :=
    exists_motion h.isCoprime h.ne_zero hδ hc' hc hcv' hcv hw.symm
  have hθc : EqOn (fun v => θ (c v)) θ₀ (sphere 0 δ) := fun v hv => by
    refine tubeAct_injective h.isCoprime (hcA v hv) ?_
    simp only [hθZ _ (hcA v hv), hθ₀c v (hsph hv)]
    exact h'.isTube.isOpenEmbedding.injective ((hZ _ (hcA v hv)).1.trans (hgcc v (hsph hv)))
  have hdet := winding_det h.ne_zero hδ (hc.mono hsph) fun v hv => hcv v (hsph hv)
  have hloop : Circle.degree f₁ * Circle.winding (fun v => dir (c v).1) 0 δ +
      Circle.degree g₁ * Circle.winding (fun v => (c v).2) 0 δ = 0 := by
    rw [Circle.winding_eq_degree hδ.le hd,
      Circle.winding_eq_degree hδ.le (g := fun v => (c v).2) (hc.mono hsph).snd,
      ← hθ₀0, ← Circle.winding_congr hδ.le hθc,
      Circle.winding_eq_degree hδ.le (g := fun v => θ (c v)) (hθ.comp (hc.mono hsph) hcA)]
    exact (degree_comp_off_core hθ (f := f₁) (g := g₁) (fun u => rfl) (fun w => rfl)
      (L := ⟨_, (hc.mono hsph).comp_continuous (by fun_prop) (Circle.add_mul_mem_sphere hδ.le)⟩)
      (fun z => hcA _ (Circle.add_mul_mem_sphere hδ.le z)) (fun z => rfl) (fun z => rfl)
      (fun z => rfl)).symm
  have hf0 : Circle.degree f₁ = 0 := by
    linear_combination (q : ℤ) * hloop - Circle.winding (fun v => (c v).2) 0 δ * hk -
      Circle.degree f₁ * hdet
  have hg0 : Circle.degree g₁ = 0 := by
    linear_combination Circle.winding (fun v => dir (c v).1) 0 δ * hk - p * hloop -
      Circle.degree g₁ * hdet
  obtain ⟨Φ, -, -, -, hΦp, hΦθ, -⟩ := exists_tubeExtension h.isCoprime h.ne_zero hθ hinj
    (f := f₁) (g := g₁) (fun u => rfl) (fun w => rfl) hf0 hg0 hr
  have hΦg : ∀ a : ℂ × Circle, r ≤ ‖a.1‖ → φ' (Φ a) = g (φ a) := fun a ha => by
    have h0 : a ∈ A := norm_pos_iff.1 (hr.trans_le ha)
    rw [hΦθ a ha, hθZ a h0, (hZ a h0).1]
  refine ⟨Φ, hΦp, hΦg, IsPositiveAt.forall_of_isOpenEmbedding
    (h'.isTube.isOpenEmbedding.comp Φ.isOpenEmbedding) (a := (((r + 1 : ℝ) : ℂ), 1)) ?_⟩
  have hrn : ‖((r + 1 : ℝ) : ℂ)‖ = r + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine (hgp _ (norm_pos_iff.1 (by rw [hrn]; linarith))).congr ?_
  filter_upwards [(isOpen_lt continuous_const continuous_fst.norm).mem_nhds
    (show (((r + 1 : ℝ) : ℂ), (1 : Circle)) ∈ {a : ℂ × Circle | r < ‖a.1‖} by
      simp only [mem_ofPred_eq, hrn]; linarith)] with a ha
  exact (hΦg a ha.le).symm

end Manifold3

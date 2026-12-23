/-
Twists of the torus along the image of an oriented annulus under a homeomorphism.
-/
import Canon.Lemmas.Surface.TorusTwistClass
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.Surface.PointPush.IsotopyOrientation

/-!
# Twists of the torus along a topological annulus

Let `e` be a smooth, positively oriented annulus of the torus and `h` an orientation-preserving
homeomorphism carrying its core circle onto `Circle × {1}`.  A twist by `n` turns in the annulus
`h ∘ e` acts on the classes of loops by the matrix with rows `(1, n)` and `(0, 1)`: the two signs
of `Torus.loopClass_comp_of_twist` are equal because the lift of `h ∘ e` to the plane has local
degree one.

## Main results

* `Torus.isOrientationPreservingAt_lift_homeomorph`: the local degree of that lift.
* `Torus.loopClass_comp_of_homeomorph_twist`: the action on the classes of loops.
* `Torus.homeoModHom_eq_of_homeomorph_twist`: the matrix of such a twist, as a mapping class of
  homeomorphisms.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff
open Surface Surface.AnnulusTwist Manifold

noncomputable section

namespace Torus

variable {h : Circle × Circle ≃ₜ Circle × Circle}
  {e : Circle × Icc (0 : ℝ) 1 → Circle × Circle}

/-- Let `G` be a continuous lift to the plane, near `(0, 1 / 2)`, of `h ∘ e` in the chart of the
annulus, where `e` is smooth and preserves orientation and `h` is an orientation-preserving
homeomorphism.  Then `G` preserves orientation at `(0, 1 / 2)`. -/
theorem isOrientationPreservingAt_lift_homeomorph
    (hh : torusOrientation.HomeomorphPreserves torusOrientation h)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    {G : ℝ × ℝ → ℝ × ℝ} (hGc : ∀ᶠ q in 𝓝 (0, 1 / 2), ContinuousAt G q)
    (hG : ∀ᶠ q in 𝓝 (0, 1 / 2), Prod.map Circle.exp Circle.exp (G q) = h (e (annulusCover q))) :
    IsOrientationPreservingAt G (0, 1 / 2) := by
  set p : ℝ × ℝ := (0, 1 / 2) with hp
  let L := lineOrientation.prod lineOrientation
  let w := _root_.Orientation.prod
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
    ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
  have hw : ∀ q, L.toFun q = w := fun _ => rfl
  -- the smooth inner map
  let k : ℝ × ℝ → Circle × Circle := e ∘ annulusCover
  have hkd : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) 1 k p :=
    ContMDiffAt.comp p ((hsm _).of_le (by simp)) contMDiffAt_annulusCover
  have hkp : L.PreservesAt torusOrientation k p :=
    Orientation.PreservesAt.comp (hor _) preservesAt_annulusCover
      ((hsm _).mdifferentiableAt (by simp))
      (contMDiffAt_annulusCover.mdifferentiableAt one_ne_zero)
  -- the smooth outer map, a local section of the covering
  set y := h (k p) with hy
  have hexp : Prod.map Circle.exp Circle.exp (G p) = y := hG.self_of_nhds
  have hj₁ := isLocalDiffeomorph_circleExp (n := 1) (G p).1
  have hj₂ := isLocalDiffeomorph_circleExp (n := 1) (G p).2
  let j : Circle × Circle → ℝ × ℝ := fun z => (hj₁.localInverse z.1, hj₂.localInverse z.2)
  have hy₁ : Circle.exp (G p).1 = y.1 := congrArg Prod.fst hexp
  have hy₂ : Circle.exp (G p).2 = y.2 := congrArg Prod.snd hexp
  have hjy : j y = G p := Prod.ext
    ((congrArg _ hy₁.symm).trans (hj₁.localInverse_left_inv hj₁.localInverse_mem_target))
    ((congrArg _ hy₂.symm).trans (hj₂.localInverse_left_inv hj₂.localInverse_mem_target))
  have hsrc₁ : hj₁.localInverse.source ∈ 𝓝 y.1 :=
    hj₁.localInverse.open_source.mem_nhds (hy₁ ▸ hj₁.localInverse_mem_source)
  have hsrc₂ : hj₂.localInverse.source ∈ 𝓝 y.2 :=
    hj₂.localInverse.open_source.mem_nhds (hy₂ ▸ hj₂.localInverse_mem_source)
  have hjd : MDifferentiableAt ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) j y := by
    have h₁ : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) 1 hj₁.localInverse y.1 := by
      rw [← hy₁]; exact hj₁.localInverse_contMDiffAt
    have h₂ : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) 1 hj₂.localInverse y.2 := by
      rw [← hy₂]; exact hj₂.localInverse_contMDiffAt
    exact ((h₁.comp (f := fun z : Circle × Circle => z.1) y contMDiffAt_fst).prodMk
      (h₂.comp (f := fun z : Circle × Circle => z.2) y contMDiffAt_snd)).mdifferentiableAt
      one_ne_zero
  have hqj : id =ᶠ[𝓝 y] Prod.map Circle.exp Circle.exp ∘ j := by
    filter_upwards [prod_mem_nhds hsrc₁ hsrc₂] with z hz
    exact (Prod.ext (hj₁.localInverse_right_inv hz.1) (hj₂.localInverse_right_inv hz.2)).symm
  have hjp : torusOrientation.PreservesAt L j y :=
    Orientation.PreservesAt.of_comp_left (g := Prod.map Circle.exp Circle.exp)
      (preserves_torusCover (j y))
      ((Orientation.preservesAt_id torusOrientation y).congr_of_eventuallyEq hqj)
      (mdifferentiableAt_torusCover (j y)) hjd
  -- the three maps in coordinates
  set x := k p with hx
  obtain ⟨A, U, D, hA, hU, hD, hDv⟩ :=
    Orientation.homeomorphPreserves_iff_forall_exists_chart.1 hh (k p)
      BoundarylessManifold.isInteriorPoint
  obtain ⟨P, hP, hPo⟩ := hkp
  obtain ⟨Q, hQ, hQo⟩ := hjp
  let P' : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
    LinearEquiv.toContinuousLinearEquiv
      (P : (ℝ × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
  let Q' : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ × ℝ :=
    mfderiv ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) j y
  let A' : (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) := A
  have ha : HasFDerivAt (extChartAt ((𝓡 1).prod (𝓡 1)) (k p) ∘ k)
      (P' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) p := by
    have h1 : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) k p
        (P' : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      ((hkd.mdifferentiableAt one_ne_zero).hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext fun v => (hP v).symm)
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1
    have h2 := h1.2
    rw [ModelWithCorners.range_eq_univ] at h2
    exact hasFDerivWithinAt_univ.1 h2
  have hb : HasFDerivAt (j ∘ (extChartAt ((𝓡 1).prod (𝓡 1)) y).symm) Q'
      (extChartAt ((𝓡 1).prod (𝓡 1)) y y) := by
    have h1 := hjd.hasMFDerivAt.2
    rw [ModelWithCorners.range_eq_univ] at h1
    exact hasFDerivWithinAt_univ.1 h1
  have hac : ∀ᶠ v in 𝓝 p, ContinuousAt (extChartAt ((𝓡 1).prod (𝓡 1)) (k p) ∘ k) v := by
    have hc : Continuous k :=
      hsm.continuous.comp (Circle.exp.continuous.prodMap continuous_projIcc)
    filter_upwards [hc.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := (𝓡 1).prod (𝓡 1)) (k p))] with v hv
    exact ((continuousAt_extChartAt' (by simpa [extChartAt_source] using hv)).comp hc.continuousAt)
  have hbc : ∀ᶠ w in 𝓝 (extChartAt ((𝓡 1).prod (𝓡 1)) y y),
      ContinuousAt (j ∘ (extChartAt ((𝓡 1).prod (𝓡 1)) y).symm) w := by
    have hjc : ContinuousOn j (hj₁.localInverse.source ×ˢ hj₂.localInverse.source) :=
      (hj₁.localInverse.contMDiffOn_toFun.continuousOn.comp continuousOn_fst fun z hz => hz.1).prodMk
        (hj₂.localInverse.contMDiffOn_toFun.continuousOn.comp continuousOn_snd fun z hz => hz.2)
    filter_upwards [extChartAt_target_mem_nhds (I := (𝓡 1).prod (𝓡 1)) y,
      extChartAt_preimage_mem_nhds (I := (𝓡 1).prod (𝓡 1)) (x := y)
        (prod_mem_nhds hsrc₁ hsrc₂)] with w hw hw'
    exact (hjc.continuousAt ((hj₁.localInverse.open_source.prod
      hj₂.localInverse.open_source).mem_nhds hw')).comp
      ((continuousOn_extChartAt_symm y).continuousAt
        ((isOpen_extChartAt_target y).mem_nhds hw))
  have hdet : 0 < LinearMap.det (Q'.toLinearMap ∘ₗ
      A'.toLinearMap ∘ₗ P'.toLinearEquiv.toLinearMap) := by
    let C : (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ := (P.trans A).trans Q
    have hC : _root_.Orientation.map (Fin (finrank ℝ (ℝ × ℝ))) C w = w := by
      have h1 := (Orientation.PreservesAt.reindex_map_trans P A P.finrank_eq A.finrank_eq
        (P.trans A).finrank_eq (L.toFun p)).trans
          ((congrArg (fun t => _root_.Orientation.reindex ℝ _ (finCongr A.finrank_eq)
            (_root_.Orientation.map (Fin (finrank ℝ
              (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)))) A t)) hPo).trans hA)
      have h2 := (Orientation.PreservesAt.reindex_map_trans (P.trans A) Q (P.trans A).finrank_eq
        Q.finrank_eq rfl (L.toFun p)).trans
          ((congrArg (fun t => _root_.Orientation.reindex ℝ _ (finCongr Q.finrank_eq)
            (_root_.Orientation.map _ Q t)) h1).trans hQo)
      exact ((Manifold.Orientation.reindex_finCongr_self _ _).symm.trans h2)
    rw [_root_.Orientation.map_eq_iff_det_pos _ _ (by simp)] at hC
    refine lt_of_lt_of_eq hC (congrArg _ (LinearMap.ext fun v => ?_))
    exact hQ ((P.trans A) v)
  set φ := extChartAt ((𝓡 1).prod (𝓡 1)) x with hφ
  set ψ := extChartAt ((𝓡 1).prod (𝓡 1)) y with hψ
  have hFa : ψ (h (φ.symm ((φ ∘ k) p))) = ψ y := by
    rw [Function.comp_apply, φ.left_inv (mem_extChartAt_source x)]
  have key := isOrientationPreservingAt_comp_of_deformation
    (F := fun v => ψ (h (φ.symm v))) (a := φ ∘ k) (b := j ∘ ψ.symm) (A := A') hU hD
    (fun v hv => by rw [hFa]; exact hDv v hv) ha hac (Db := Q') (hFa ▸ hb) (hFa ▸ hbc) hdet
  refine key.congr ?_
  have hkc : ContinuousAt k p := hkd.continuousAt
  have hG1 : ∀ᶠ q in 𝓝 p, (G q).1 ∈ hj₁.localInverse.target ∧
      (G q).2 ∈ hj₂.localInverse.target :=
    hGc.self_of_nhds.preimage_mem_nhds (prod_mem_nhds
      (hj₁.localInverse.open_target.mem_nhds hj₁.localInverse_mem_target)
      (hj₂.localInverse.open_target.mem_nhds hj₂.localInverse_mem_target))
  filter_upwards [hG, hG1, hkc.preimage_mem_nhds (extChartAt_source_mem_nhds (I := (𝓡 1).prod (𝓡 1)) x),
    (h.continuous.continuousAt.comp hkc).preimage_mem_nhds (extChartAt_source_mem_nhds (I := (𝓡 1).prod (𝓡 1)) y)]
    with q hq hq' hqx hqy
  simp only [Function.comp_apply]
  rw [φ.left_inv hqx]
  erw [ψ.left_inv hqy]
  have hq1 : Circle.exp (G q).1 = (h (k q)).1 := congrArg Prod.fst hq
  have hq2 : Circle.exp (G q).2 = (h (k q)).2 := congrArg Prod.snd hq
  exact Prod.ext ((congrArg _ hq1.symm).trans (hj₁.localInverse_left_inv hq'.1))
    ((congrArg _ hq2.symm).trans (hj₂.localInverse_left_inv hq'.2))

/-- A continuous injective map of the annulus into the torus which is open on the open middle
third is open on every open subset of the middle third. -/
theorem isOpen_image_of_subset_middle {u : C(Circle × Icc (0 : ℝ) 1, Circle × Circle)}
    (hu : Function.Injective u)
    (hopen : IsOpen (u '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}))
    {W : Set (Circle × Icc (0 : ℝ) 1)} (hW : IsOpen W)
    (hWm : W ⊆ {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}) : IsOpen (u '' W) := by
  have hK : IsClosed (u '' Wᶜ) := (hW.isClosed_compl.isCompact.image u.continuous).isClosed
  have : u '' W = u '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3} ∩ (u '' Wᶜ)ᶜ := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hWm hq, rfl⟩, fun ⟨q', hq', he⟩ => hq' (hu he ▸ hq)⟩
    · rintro ⟨⟨q, -, rfl⟩, hn⟩
      exact ⟨q, by_contra fun hq => hn ⟨q, hq, rfl⟩, rfl⟩
  rw [this]
  exact hopen.inter hK.isOpen_compl

/-- The lift of an injective map of the circle of degree `δ = ± 1` moves strictly in the
direction of `δ`. -/
theorem mul_lift_sub_pos {σ : C(Circle, Circle)} (hσ : Function.Injective σ)
    (hδ : Circle.degree σ = 1 ∨ Circle.degree σ = -1) {X : C(ℝ, ℝ)}
    (hX : ∀ x, Circle.exp (X x) = σ (Circle.exp x)) {x x' : ℝ} (hx : x < x') :
    0 < (Circle.degree σ : ℝ) * (X x' - X x) := by
  have hXinj : Function.Injective X := by
    intro a b hab
    have h1 : σ (Circle.exp a) = σ (Circle.exp b) := by rw [← hX, ← hX, hab]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hσ h1)
    have h2 := Circle.lift_add_int_mul X.continuous hX b k
    rw [← hk, hab, left_eq_add] at h2
    rcases hδ with hd | hd <;> rw [hd] at h2 <;>
      simp [Real.pi_ne_zero] at h2 <;> simp [hk, h2]
  have h2π : X (0 + 2 * Real.pi) = X 0 + Circle.degree σ * (2 * Real.pi) :=
    Circle.lift_add_two_pi X.continuous hX 0
  rcases X.continuous.strictMono_of_inj hXinj with hm | hm
  · have h1 : X 0 < X (0 + 2 * Real.pi) := hm (by linarith [Real.two_pi_pos])
    rcases hδ with hd | hd <;> rw [hd] at h2π ⊢ <;> push_cast at h2π ⊢
    · linarith [hm hx]
    · linarith [Real.two_pi_pos]
  · have h1 : X (0 + 2 * Real.pi) < X 0 := hm (by linarith [Real.two_pi_pos])
    rcases hδ with hd | hd <;> rw [hd] at h2π ⊢ <;> push_cast at h2π ⊢
    · linarith [Real.two_pi_pos]
    · linarith [hm hx]

/-- A real number of absolute value less than `2 π` with trivial exponential is `0`. -/
theorem eq_of_exp_eq_of_abs_sub_lt {a b : ℝ} (h : Circle.exp a = Circle.exp b)
    (hab : |a - b| < 2 * Real.pi) : a = b := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have h1 : a - b = k * (2 * Real.pi) := by linarith
  rw [h1, abs_mul, abs_of_pos Real.two_pi_pos] at hab
  have h2 : |(k : ℝ)| < 1 := by
    by_contra hc
    nlinarith [Real.two_pi_pos, not_lt.1 hc]
  have h3 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hk, h3]
  simp

/-- **The action of a twist along a topological annulus on the classes of loops.**  Let `e` be a
smooth injective map of the annulus into the torus which preserves orientation and `h` an
orientation-preserving homeomorphism which carries the core circle of `e` onto `Circle × {1}`.
A continuous self-map `g` which is the twist by `n` turns in the annulus `h ∘ e` and the identity
outside carries a loop of class `(a, b)` to a loop of class `(a + n * b, b)`. -/
theorem loopClass_comp_of_homeomorph_twist
    (hh : torusOrientation.HomeomorphPreserves torusOrientation h)
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e) (hinj : Function.Injective e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    (hc : h '' (e '' {p | (p.2 : ℝ) = 1 / 2}) = range loopFst)
    {g : C(Circle × Circle, Circle × Circle)} {n : ℤ}
    (hg : ∀ p, g (h (e p)) = h (e (twist n p))) (hg' : ∀ x, x ∉ range (h ∘ e) → g x = x)
    (γ : C(Circle, Circle × Circle)) :
    loopClass (g.comp γ) = ![loopClass γ 0 + n * loopClass γ 1, loopClass γ 1] := by
  let u : C(Circle × Icc (0 : ℝ) 1, Circle × Circle) :=
    ⟨h ∘ e, h.continuous.comp hsm.continuous⟩
  have hu : Function.Injective u := h.injective.comp hinj
  rw [← image_comp] at hc
  have hcore : ∀ q, (u q).2 = 1 ↔ q.2 = half := by
    intro q
    constructor
    · intro hq
      have h1 : u q ∈ range loopFst := ⟨(u q).1, Prod.ext rfl hq.symm⟩
      rw [← hc] at h1
      obtain ⟨r, hr, hrq⟩ := h1
      rw [← hu hrq]
      exact Subtype.ext hr
    · intro hq
      have h1 : u q ∈ range loopFst := hc ▸ ⟨q, by rw [mem_ofPred_eq, hq]; rfl, rfl⟩
      obtain ⟨z, hz⟩ := h1
      rw [← hz]
      rfl
  have hsurj : ∀ x : Circle × Circle, x.2 = 1 → x ∈ range u := by
    intro x hx
    have h1 : x ∈ range loopFst := ⟨x.1, Prod.ext rfl hx.symm⟩
    rw [← hc] at h1
    exact image_subset_range _ _ h1
  have hopen : IsOpen (u '' {p | 1 / 3 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 2 / 3}) := by
    change IsOpen (h ∘ e '' _)
    rw [image_comp]
    refine h.isOpenMap _ (isOpen_image_middle (e := e) hsm fun q => ?_)
    obtain ⟨A, hA, -⟩ := hor q
    have : ⇑(mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) e q) = ⇑A :=
      funext fun v => (hA v).symm
    rw [this]
    exact A.bijective
  obtain ⟨Y, hY', hY0⟩ := exists_lift_of_core ⟨fun q => (u q).2, by fun_prop⟩
    (fun z => (hcore (z, half)).2 rfl)
  have hY : ∀ q, Circle.exp (Y q) = (u q).2 := hY'
  have hYne : ∀ q, Y q = 0 → q.2 = half := fun q hq =>
    (hcore q).1 (by rw [← hY q, hq, Circle.exp_zero])
  let σ : C(Circle, Circle) := slice ⟨fun q => (u q).1, by fun_prop⟩ half
  obtain ⟨X, hX⟩ := Circle.exists_lift σ
  have hσinj : Function.Injective σ := by
    intro z z' hz
    have h2 : u (z, half) = u (z', half) :=
      Prod.ext hz (((hcore (z, half)).2 rfl).trans ((hcore (z', half)).2 rfl).symm)
    exact (Prod.ext_iff.1 (hu h2)).1
  have hσsurj : Function.Surjective σ := by
    intro z
    obtain ⟨q, hq⟩ := hsurj (z, 1) rfl
    have hq2 : q.2 = half := (hcore q).1 (by rw [hq])
    refine ⟨q.1, ?_⟩
    change (u (q.1, half)).1 = z
    rw [← hq2]
    exact congrArg Prod.fst hq
  have hδ1 : Circle.degree σ = 1 ∨ Circle.degree σ = -1 :=
    Circle.degree_homeomorph (σ.continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨hσinj, hσsurj⟩))
  -- the signs of `Y` on the two sides of the core
  have hY1 : Y (1, 1) ≠ 0 := fun h0 => by
    have := congrArg Subtype.val (hYne _ h0)
    norm_num at this
  have hY2 : Y (1, 0) ≠ 0 := fun h0 => by
    have := congrArg Subtype.val (hYne _ h0)
    norm_num at this
  have hside : ∀ c : ℝ, c ≠ 0 → ∀ q : Circle × Icc (0 : ℝ) 1,
      (0 < c * Y (1, 1) → 1 / 2 < (q.2 : ℝ) → 0 < c * Y q) ∧
      (0 < c * Y (1, 0) → (q.2 : ℝ) < 1 / 2 → 0 < c * Y q) := fun c hc q =>
    ⟨fun h1 hq => mul_pos_of_seg hYne hc q (seg_ne_half_of_gt (by norm_num) hq) h1,
      fun h1 hq => mul_pos_of_seg hYne hc q (seg_ne_half_of_lt (by norm_num) hq) h1⟩
  -- both sides of the circle are reached near each point of the core
  have hopp : Y (1, 1) * Y (1, 0) < 0 := by
    by_contra hcon
    have hpp : 0 < Y (1, 1) * Y (1, 0) := lt_of_le_of_ne (not_lt.1 hcon) (mul_ne_zero hY1 hY2).symm
    have hsame : ∀ q : Circle × Icc (0 : ℝ) 1, 0 ≤ Y (1, 1) * Y q := by
      intro q
      rcases lt_trichotomy (q.2 : ℝ) (1 / 2) with hlt | heq | hgt
      · exact ((hside _ hY1 q).2 hpp hlt).le
      · have : q = (q.1, half) := Prod.ext rfl (Subtype.ext heq)
        rw [this, hY0, mul_zero]
      · exact ((hside _ hY1 q).1 (mul_self_pos.2 hY1) hgt).le
    let W : Set (Circle × Icc (0 : ℝ) 1) :=
      {q | 1 / 3 < (q.2 : ℝ) ∧ (q.2 : ℝ) < 2 / 3} ∩ Y ⁻¹' Ioo (-Real.pi) Real.pi
    have hval : Continuous fun q : Circle × Icc (0 : ℝ) 1 => (q.2 : ℝ) :=
      continuous_subtype_val.comp continuous_snd
    have hWo : IsOpen W :=
      (isOpen_Ioo.preimage hval).inter (isOpen_Ioo.preimage Y.continuous)
    have hW1 : ((1, half) : Circle × Icc (0 : ℝ) 1) ∈ W := by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · norm_num [half]
      · norm_num [half]
      · rw [mem_preimage, hY0]
        exact ⟨neg_lt_zero.2 Real.pi_pos, Real.pi_pos⟩
    have hO := isOpen_image_of_subset_middle hu hopen hWo inter_subset_left
    have hcont : Continuous fun s : ℝ => ((u (1, half)).1, Circle.exp s) := by fun_prop
    have hnhds : ∀ᶠ s in 𝓝 (0 : ℝ), ((u (1, half)).1, Circle.exp s) ∈ u '' W := by
      refine hcont.continuousAt.preimage_mem_nhds (hO.mem_nhds ⟨_, hW1, Prod.ext rfl ?_⟩)
      change (u (1, half)).2 = Circle.exp 0
      rw [Circle.exp_zero]
      exact (hcore _).2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hnhds
    set r := min (ε / 2) 1 with hr
    have hr0 : 0 < r := lt_min (by linarith) one_pos
    have hpi := Real.pi_gt_three
    have key : ∀ s : ℝ, |s| = r → 0 < Y (1, 1) * s := by
      intro s hs
      obtain ⟨q, hq, hqs⟩ := hball (y := s) (by
        rw [dist_zero_right, Real.norm_eq_abs, hs]; linarith [min_le_left (ε / 2) 1])
      have h2 : Circle.exp (Y q) = Circle.exp s := (hY q).trans (congrArg Prod.snd hqs)
      have h3 : Y q = s := by
        refine eq_of_exp_eq_of_abs_sub_lt h2 ?_
        have hb := abs_le.1 (hs.le.trans (min_le_right (ε / 2) 1))
        rw [abs_lt]
        exact ⟨by linarith [hq.2.1, hb.2], by linarith [hq.2.2, hb.1]⟩
      refine lt_of_le_of_ne (h3 ▸ hsame q) (mul_ne_zero hY1 ?_).symm
      intro h0
      rw [h0, abs_zero] at hs
      linarith
    have k1 := key r (abs_of_pos hr0)
    have k2 := key (-r) (by rw [abs_neg, abs_of_pos hr0])
    linarith
  -- the sign of `Y` above the core
  obtain ⟨ε, hε, hεY⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 0 < (ε : ℝ) * Y (1, 1) := by
    rcases lt_or_gt_of_ne hY1 with h0 | h0
    · exact ⟨-1, Or.inr rfl, by push_cast; linarith⟩
    · exact ⟨1, Or.inl rfl, by push_cast; linarith⟩
  have hε0 : (ε : ℝ) ≠ 0 := left_ne_zero_of_mul hεY.ne'
  have hpos : ∀ q : Circle × Icc (0 : ℝ) 1, 1 / 2 < (q.2 : ℝ) → 0 < (ε : ℝ) * Y q :=
    fun q => (hside _ hε0 q).1 hεY
  have hεY' : 0 < -(ε : ℝ) * Y (1, 0) := by
    rcases hε with rfl | rfl <;> push_cast at hεY ⊢ <;>
      rcases mul_neg_iff.1 hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
  have hneg : ∀ q : Circle × Icc (0 : ℝ) 1, (q.2 : ℝ) < 1 / 2 → (ε : ℝ) * Y q < 0 := by
    intro q hq
    have := (hside _ (neg_ne_zero.2 hε0) q).2 hεY' hq
    linarith
  -- the two signs agree: a lift of `h ∘ e` has local degree one
  have hδε : Circle.degree σ * ε = 1 := by
    have hj := isLocalDiffeomorph_circleExp (n := 1) (X 0)
    let G : ℝ × ℝ → ℝ × ℝ := fun q =>
      (hj.localInverse (u (annulusCover q)).1, Y (annulusCover q))
    have hcov : Continuous annulusCover :=
      Circle.exp.continuous.prodMap continuous_projIcc
    have hX0 : Circle.exp (X 0) = (u (annulusCover (0, 1 / 2))).1 := by
      rw [annulusCover_zero_half, hX 0, Circle.exp_zero]
      rfl
    have hsrc : ∀ᶠ q in 𝓝 ((0, 1 / 2) : ℝ × ℝ),
        (u (annulusCover q)).1 ∈ hj.localInverse.source :=
      ((continuous_fst.comp (u.continuous.comp hcov)).continuousAt).preimage_mem_nhds
        (hj.localInverse.open_source.mem_nhds (by
          change (u (annulusCover (0, 1 / 2))).1 ∈ _
          rw [← hX0]
          exact hj.localInverse_mem_source))
    have hGc : ∀ᶠ q in 𝓝 ((0, 1 / 2) : ℝ × ℝ), ContinuousAt G q := by
      filter_upwards [hsrc] with q hq
      refine ContinuousAt.prodMk ?_ (Y.continuous.comp hcov).continuousAt
      exact ContinuousAt.comp (f := fun q => (u (annulusCover q)).1)
        (hj.localInverse.contMDiffOn_toFun.continuousOn.continuousAt
          (hj.localInverse.open_source.mem_nhds hq))
        (continuous_fst.comp (u.continuous.comp hcov)).continuousAt
    have hGdeg : IsOrientationPreservingAt G (0, 1 / 2) := by
      refine isOrientationPreservingAt_lift_homeomorph hh hsm hor hGc ?_
      filter_upwards [hsrc] with q hq
      exact Prod.ext (hj.localInverse_right_inv hq) (hY _)
    let D : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((Circle.degree σ : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (0 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (ε : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hDdet : D.det = Circle.degree σ * ε := by
      refine (det_plane_linear _ _ _ _).trans ?_
      ring
    have hD : IsOrientationPreservingAt D (0, 1 / 2) := by
      refine hGdeg.of_segment_ne_zero (Filter.Eventually.of_forall fun y => D.continuous.continuousAt)
        ?_
      have ht : ∀ᶠ q in 𝓝 ((0, 1 / 2) : ℝ × ℝ), X q.1 ∈ hj.localInverse.target :=
        (X.continuous.comp continuous_fst).continuousAt.preimage_mem_nhds
          (hj.localInverse.open_target.mem_nhds hj.localInverse_mem_target)
      have hI : ∀ᶠ q in 𝓝 ((0, 1 / 2) : ℝ × ℝ), q.2 ∈ Ioo (0 : ℝ) 1 :=
        continuous_snd.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩)
      have hGline : ∀ x : ℝ, X x ∈ hj.localInverse.target → G (x, 1 / 2) = (X x, 0) := by
        intro x hx
        refine Prod.ext ?_ ?_
        · change hj.localInverse (u (annulusCover (x, 1 / 2))).1 = X x
          rw [annulusCover_half]
          exact (congrArg _ (hX x).symm).trans (hj.localInverse_left_inv hx)
        · change Y (annulusCover (x, 1 / 2)) = 0
          rw [annulusCover_half, hY0]
      filter_upwards [ht, hI] with q hqt hqI hne t ht h0
      have hG0 := hGline 0 hj.localInverse_mem_target
      have h2 := congrArg Prod.snd h0
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul, hG0] at h2
      change (1 - t) * (Y (annulusCover q) - 0) + t * ((0 * q.1 + ε * q.2) -
        (0 * 0 + ε * (1 / 2))) = 0 at h2
      by_cases hq : q.2 = 1 / 2
      · have hq' : q = (q.1, 1 / 2) := Prod.ext rfl hq
        have hq1 : q.1 ≠ 0 := fun h1 => hne (by rw [hq', h1])
        have h1 := congrArg Prod.fst h0
        rw [hq', hGline q.1 hqt, hG0] at h1
        simp [D] at h1
        have h3 : 0 < (Circle.degree σ : ℝ) * (X q.1 - X 0) * q.1 := by
          rcases lt_or_gt_of_ne hq1 with hl | hl
          · have := mul_lift_sub_pos hσinj hδ1 hX hl
            nlinarith
          · have := mul_lift_sub_pos hσinj hδ1 hX hl
            nlinarith
        have h4 : (1 - t) * ((Circle.degree σ : ℝ) * (X q.1 - X 0) * q.1) +
            t * ((Circle.degree σ : ℝ) ^ 2 * q.1 ^ 2) = 0 := by
          linear_combination (Circle.degree σ : ℝ) * q.1 * h1
        have h5 : 0 < (Circle.degree σ : ℝ) ^ 2 * q.1 ^ 2 := by
          rcases hδ1 with hd | hd <;> rw [hd] <;> push_cast <;> positivity
        rcases ht.1.eq_or_lt with h6 | h6
        · subst h6
          linarith
        · nlinarith [mul_pos h6 h5, mul_nonneg (sub_nonneg.2 ht.2) h3.le]
      · have hp : (annulusCover q).2 = (⟨q.2, hqI.1.le, hqI.2.le⟩ : Icc (0 : ℝ) 1) :=
          Set.projIcc_of_mem zero_le_one ⟨hqI.1.le, hqI.2.le⟩
        have hpv : ((annulusCover q).2 : ℝ) = q.2 := congrArg Subtype.val hp
        have h3 : 0 < (ε : ℝ) * Y (annulusCover q) * (q.2 - 1 / 2) := by
          rcases lt_or_gt_of_ne hq with hl | hl
          · nlinarith [hneg (annulusCover q) (by rw [hpv]; exact hl)]
          · nlinarith [hpos (annulusCover q) (by rw [hpv]; exact hl)]
        have h4 : (1 - t) * ((ε : ℝ) * Y (annulusCover q) * (q.2 - 1 / 2)) +
            t * ((ε : ℝ) ^ 2 * (q.2 - 1 / 2) ^ 2) = 0 := by
          linear_combination (ε : ℝ) * (q.2 - 1 / 2) * h2
        have h5 : 0 < (ε : ℝ) ^ 2 * (q.2 - 1 / 2) ^ 2 :=
          mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.2 hq))
        rcases ht.1.eq_or_lt with h6 | h6
        · subst h6
          linarith
        · nlinarith [mul_pos h6 h5, mul_nonneg (sub_nonneg.2 ht.2) h3.le]
    have hDne : D.det ≠ 0 := by
      rw [hDdet]
      rcases hδ1 with hd | hd <;> rcases hε with hε | hε <;> rw [hd, hε] <;> norm_num
    have := hD.det_pos hDne
    rw [hDdet] at this
    rcases hδ1 with hd | hd <;> rcases hε with hε | hε <;> rw [hd, hε] at this ⊢ <;>
      first | rfl | norm_num at this
  have key := loopClass_comp_of_twist (e := u) (Y := Y) (ε := ε) hu hopen hcore hsurj hg hg' hY
    hY0 hε hpos hneg γ
  rw [key]
  congr 1
  change loopClass γ 0 + n * Circle.degree σ * ε * loopClass γ 1 = _
  rw [mul_assoc n, hδε, mul_one]

variable (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle))

/-- The homomorphism from `SL(2, ℤ)` to the mapping class group of the torus by homeomorphisms:
a matrix goes to the class of its linear map. -/
def homeoModHom :
    Matrix.SpecialLinearGroup (Fin 2) ℤ →* HomeoMod o (∅ : Set (Circle × Circle)) :=
  (QuotientGroup.mk' _).comp
    ((Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup (o := o) ∅)).comp (slDiffeo o))

/-- The class of a matrix is the class of its linear map. -/
theorem homeoModHom_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    homeoModHom o A =
      QuotientGroup.mk (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup (o := o) ∅)
        (slDiffeo o A)) :=
  rfl

variable {o}

/-- Diffeomorphisms of one smooth mapping class have one mapping class by homeomorphisms. -/
theorem mk_inclusion_eq_of_mk_eq
    {f f' : Surface.diffeoGroup o (∅ : Set (Circle × Circle))}
    (h : (QuotientGroup.mk f : Surface.Mod o (∅ : Set (Circle × Circle))) = QuotientGroup.mk f') :
    (QuotientGroup.mk (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup (o := o) ∅) f) :
        HomeoMod o (∅ : Set (Circle × Circle))) =
      QuotientGroup.mk (Subgroup.inclusion (Surface.diffeoGroup_le_homeoGroup (o := o) ∅) f') := by
  refine HomeoMod.mk_eq_mk_iff.2 ?_
  obtain ⟨F, h0, h1, hF⟩ := Homeomorph.isotopicThrough_iff.1
    (SmoothIsotopicThrough.isotopicThrough (Surface.Mod.mk_eq_mk_iff.1 h))
  exact Homeomorph.isotopicThrough_iff.2 ⟨F, h0, h1, fun t => (hF t).imp fun _ hk =>
    ⟨Surface.diffeoGroup_le_homeoGroup (o := o) ∅ hk.1, hk.2⟩⟩

/-- **The matrix of a twist along a topological annulus.**  If the mapping class of the matrix `A`
is the class of `h ∘ f ∘ h⁻¹`, where `f` is the twist by `n` turns in a smooth positively oriented
annulus and `h` an orientation-preserving homeomorphism carrying its core onto `Circle × {1}`,
then `A` has rows `(1, n)` and `(0, 1)`. -/
theorem homeoModHom_eq_of_homeomorph_twist
    {h f : homeoGroup torusOrientation (∅ : Set (Circle × Circle))}
    (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ e) (hinj : Function.Injective e)
    (hor : (circleOrientation.prod (Orientation.icc 0 1)).Preserves torusOrientation e)
    (hc : (h : Circle × Circle ≃ₜ Circle × Circle) '' (e '' {p | (p.2 : ℝ) = 1 / 2}) =
      range loopFst)
    {n : ℤ} (hf : ∀ p, (f : Circle × Circle ≃ₜ Circle × Circle) (e p) = e (twist n p))
    (hf' : ∀ x, x ∉ range e → (f : Circle × Circle ≃ₜ Circle × Circle) x = x)
    {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hA : homeoModHom torusOrientation A = QuotientGroup.mk (h * f * h⁻¹)) :
    A.1 = !![1, n; 0, 1] := by
  obtain ⟨F⟩ := HomeoMod.mk_eq_mk_iff.1 hA.symm
  have hhom : (((h * f * h⁻¹ : homeoGroup torusOrientation (∅ : Set (Circle × Circle))) :
      Circle × Circle ≃ₜ Circle × Circle) : C(Circle × Circle, Circle × Circle)).Homotopic
      (monomialMap A.1) := ⟨F.toHomotopy⟩
  have key : ∀ γ : C(Circle, Circle × Circle),
      A.1.mulVec (loopClass γ) = ![loopClass γ 0 + n * loopClass γ 1, loopClass γ 1] := by
    intro γ
    rw [← loopClass_comp_of_homotopic hhom γ]
    refine loopClass_comp_of_homeomorph_twist h.2.1 hsm hinj hor hc (fun p => ?_) (fun x hx => ?_) γ
    · change (h : Circle × Circle ≃ₜ Circle × Circle) ((f : Circle × Circle ≃ₜ Circle × Circle)
        ((h : Circle × Circle ≃ₜ Circle × Circle).symm
          ((h : Circle × Circle ≃ₜ Circle × Circle) (e p)))) = _
      rw [Homeomorph.symm_apply_apply, hf]
    · change (h : Circle × Circle ≃ₜ Circle × Circle) ((f : Circle × Circle ≃ₜ Circle × Circle)
        ((h : Circle × Circle ≃ₜ Circle × Circle).symm x)) = x
      rw [hf' _ fun ⟨p, hp⟩ => hx ⟨p, by simp [hp]⟩, Homeomorph.apply_symm_apply]
  have h1 := key loopFst
  have h2 := key loopSnd
  rw [loopClass_loopFst] at h1
  rw [loopClass_loopSnd] at h2
  have h100 := congrFun h1 0
  have h110 := congrFun h1 1
  have h201 := congrFun h2 0
  have h211 := congrFun h2 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h100 h110 h201 h211
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h100, h110, h201, h211]

end Torus

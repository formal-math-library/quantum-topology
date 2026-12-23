import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.RibbonGraph.EvalLaws.ImageFrame
import Canon.Lemmas.RibbonGraph.SmoothJoints
import Canon.Lemmas.RibbonGraph.Surface.CubeMap
import Canon.Lemmas.RibbonGraph.Tail.Cont
import Canon.Lemmas.RibbonGraph.Tail.Cross

/-!
# Functions that vanish on a ribbon diagram

Near a point that does not lie on a ribbon and a coupon at once, a ribbon diagram is a piece of a
framed curve or of a square.  There a smooth function of space vanishes on the diagram to the
first order along ribbons, framings and coupons, and grows towards their normals.

## Main definitions

* `Links5.RibbonRelation.IsFrontFunction`: such functions near a point.
* `Links5.RibbonRelation.IsFrontSum`: such functions of the whole space.

## Main results

* `Links5.RibbonRelation.exists_function_of_patch`: the function of an immersed square.
* `Links5.RibbonRelation.exists_isFrontFunction`: the function of a diagram near a point.
* `Links5.RibbonRelation.exists_isFrontSum`: the function of a diagram near a compact set.
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter Function RibbonGraphB
open scoped ContDiff Topology Manifold

noncomputable section

namespace Links5.RibbonRelation

/-- The vector product is orthogonal to its factors. -/
theorem dot3_cross3_left (a b : ℝ × ℝ × ℝ) : dot3 a (cross3 a b) = 0 := by
  simp only [dot3, cross3]
  ring

/-- The vector product is orthogonal to its factors. -/
theorem dot3_cross3_right (a b : ℝ × ℝ × ℝ) : dot3 b (cross3 a b) = 0 := by
  simp only [dot3, cross3]
  ring

/-- The vector product of independent vectors does not vanish. -/
theorem cross3_ne_zero {a b : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![a, b]) : cross3 a b ≠ 0 :=
  fun h0 => (det3_cross3_pos h).ne' (by rw [h0]; simp [det3])

/-- **Near a point at which a square is immersed a function of space vanishes on the square** and
grows along its normal there. -/
theorem exists_function_of_patch {P : ℝ × ℝ → ℝ × ℝ × ℝ} (hP : ContDiff ℝ ∞ P) {p₀ : ℝ × ℝ}
    (hi : Injective (fderiv ℝ P p₀)) :
    ∃ u : ℝ × ℝ × ℝ → ℝ, ContDiff ℝ ∞ u ∧ (∀ᶠ p in 𝓝 p₀, u (P p) = 0) ∧
      0 < fderiv ℝ u (P p₀) (chartNormal P p₀) := by
  set n := chartNormal P p₀ with hn
  have hn0 : n ≠ 0 := cross3_ne_zero (linearIndependent_partials hi)
  have horth : ∀ w, dot3 (fderiv ℝ P p₀ w) n = 0 := fun w => by
    rw [fderiv_apply_eq_partials]
    have e1 := dot3_cross3_left (fderiv ℝ P p₀ (1, 0)) (fderiv ℝ P p₀ (0, 1))
    have e2 := dot3_cross3_right (fderiv ℝ P p₀ (1, 0)) (fderiv ℝ P p₀ (0, 1))
    rw [hn, chartNormal]
    simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at e1 e2 ⊢
    linear_combination w.1 * e1 + w.2 * e2
  let Φ : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun x => P x.1 + x.2 • n
  have hΦ : ContDiff ℝ ∞ Φ := (hP.comp contDiff_fst).add (contDiff_snd.smul contDiff_const)
  let L : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (fderiv ℝ P p₀).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) +
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).smulRight n
  have hL : HasFDerivAt Φ L (p₀, 0) :=
    HasFDerivAt.add (f := fun x : (ℝ × ℝ) × ℝ => P x.1) (g := fun x : (ℝ × ℝ) × ℝ => x.2 • n)
      (HasFDerivAt.comp (g := P) (f := fun x : (ℝ × ℝ) × ℝ => x.1) (p₀, 0)
        (hP.differentiable (by simp) p₀).hasFDerivAt hasFDerivAt_fst)
      (hasFDerivAt_snd.smul_const n)
  have hLi : Injective L := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, z⟩ h
    have h' : fderiv ℝ P p₀ w + z • n = 0 := h
    have hz : z = 0 := by
      have e := congrArg (fun v => dot3 v n) h'
      have e1 := horth w
      simp only [dot3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero] at e e1
      have e2 : z * dot3 n n = 0 := by
        simp only [dot3]
        linear_combination e - e1
      exact (mul_eq_zero.1 e2).resolve_right (dot3_self_pos hn0).ne'
    subst hz
    rw [zero_smul, add_zero] at h'
    exact Prod.ext (hi (h'.trans (map_zero _).symm)) rfl
  have hLb : Bijective L := ⟨hLi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L : ((ℝ × ℝ) × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) (by simp)).1 hLi⟩
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, (ℝ × ℝ) × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Φ (p₀, 0) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun x => hΦ.contDiffAt.contMDiffAt)
      (by rw [mfderiv_eq_fderiv, hL.fderiv]; exact hLb)
  set inv := hloc.localInverse
  have hΦ0 : Φ (p₀, 0) = P p₀ := by simp [Φ]
  have hsrc : P p₀ ∈ inv.source := hΦ0 ▸ hloc.localInverse_mem_source
  obtain ⟨χ, hχ, -, hχ1, C, hC, hCU, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := P p₀)) hloc.localInverse_open_source (singleton_subset_iff.2 hsrc)
  rw [nhdsSet_singleton] at hχ1
  let u : ℝ × ℝ × ℝ → ℝ := fun y => χ y * (inv y).2
  have hu : ContDiff ℝ ∞ u := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y ∈ inv.source
    · exact hχ.contDiffAt.mul (contMDiffAt_iff_contDiffAt.1
        (hloc.localInverse_contMDiffOn.contMDiffAt (hloc.localInverse_open_source.mem_nhds hy))).snd
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hy (hCU h)] with z hz
      simp only [u, hχ0 z hz, zero_mul]
  have hval : ∀ᶠ x in 𝓝 (p₀, (0 : ℝ)), u (Φ x) = x.2 := by
    have hc : Tendsto Φ (𝓝 (p₀, 0)) (𝓝 (P p₀)) := hΦ0 ▸ hΦ.continuous.continuousAt
    filter_upwards [inv.open_target.mem_nhds hloc.localInverse_mem_target, hc.eventually hχ1]
      with x hx hx1
    show χ (Φ x) * (inv (Φ x)).2 = x.2
    rw [hx1, one_mul, hloc.localInverse_left_inv hx]
  refine ⟨u, hu, ?_, ?_⟩
  · have hc : Tendsto (fun p : ℝ × ℝ => (p, (0 : ℝ))) (𝓝 p₀) (𝓝 (p₀, 0)) :=
      (Continuous.prodMk_left (0 : ℝ)).continuousAt
    filter_upwards [hc.eventually hval] with p hp
    simpa [Φ] using hp
  · have h1 : HasFDerivAt (fun x => u (Φ x)) ((fderiv ℝ u (P p₀)).comp L) (p₀, 0) := by
      rw [← hΦ0]
      exact (hu.differentiable (by simp) _).hasFDerivAt.comp _ hL
    have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (p₀, (0 : ℝ)))).congr_of_eventuallyEq hval
    have e := congrArg (fun l : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ => l (0, 1)) (h1.unique h2)
    have e' : fderiv ℝ u (P p₀) n = 1 := by simpa [L] using e
    rw [e']
    exact one_pos

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-- In the set `O` the smooth function `u` vanishes on the diagram `D`, to the first order along the
ribbons, their framings and the coupons, and it grows along the normals of ribbons and coupons. -/
structure IsFrontFunction (D : Diagram A B) (O : Set (ℝ × ℝ × ℝ)) (u : ℝ × ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  eq_zero : ∀ x ∈ D.support, x ∈ O → u x = 0
  strand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ∈ O →
    fderiv ℝ u (D.strand r s) (deriv (D.strand r) s) = 0 ∧
      fderiv ℝ u (D.strand r s) (D.framing r s) = 0 ∧
      0 < fderiv ℝ u (D.strand r s) (cross3 (deriv (D.strand r) s) (D.framing r s))
  plaque : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ∈ O →
    (∀ w, fderiv ℝ u (D.plaque c q) (fderiv ℝ (D.plaque c) q w) = 0) ∧
      0 < fderiv ℝ u (D.plaque c q) (chartNormal (D.plaque c) q)

/-- A function that vanishes on a square near a parameter has there derivative zero along the
square. -/
theorem eventually_of_vanishing {P : ℝ × ℝ → ℝ × ℝ × ℝ} (hP : ContDiff ℝ ∞ P) {p₀ : ℝ × ℝ}
    {u : ℝ × ℝ × ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (h : ∀ᶠ p in 𝓝 p₀, u (P p) = 0)
    (h0 : 0 < fderiv ℝ u (P p₀) (chartNormal P p₀)) :
    ∀ᶠ p in 𝓝 p₀, u (P p) = 0 ∧ (∀ w, fderiv ℝ u (P p) (fderiv ℝ P p w) = 0) ∧
      0 < fderiv ℝ u (P p) (chartNormal P p) := by
  have hc : Continuous fun p => fderiv ℝ u (P p) (chartNormal P p) :=
    (((hu.fderiv_right (m := ∞) (by simp)).comp hP).clm_apply (contDiff_chartNormal hP)).continuous
  filter_upwards [h.eventually_nhds, hc.continuousAt.eventually (lt_mem_nhds h0)] with p hp hp'
  refine ⟨hp.self_of_nhds, fun w => ?_, hp'⟩
  have h1 := (hu.differentiable (by simp) (P p)).hasFDerivAt.comp p
    (hP.differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (u ∘ P) (0 : (ℝ × ℝ) →L[ℝ] ℝ) p :=
    (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hp
  exact congrArg (fun l : (ℝ × ℝ) →L[ℝ] ℝ => l w) (h1.unique h2)

/-- Near a point of a coupon off the ribbons there is such a function. -/
theorem exists_isFrontFunction_plaque {c : Fin D.graph.coupons} {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ unitSquare)
    (hr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s ≠ D.plaque c q₀) :
    ∃ u O, IsOpen O ∧ D.plaque c q₀ ∈ O ∧ IsFrontFunction D O u := by
  obtain ⟨u, hu, h0, h1⟩ :=
    exists_function_of_patch (D.plaque_contDiff c) (D.plaque_immersion c q₀ hq₀)
  obtain ⟨N, hN, hNo, hqN⟩ :=
    eventually_nhds_iff.1 (eventually_of_vanishing (D.plaque_contDiff c) hu h0 h1)
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  set Z : Set (ℝ × ℝ × ℝ) := (⋃ r, D.strand r '' Icc 0 1) ∪ (⋃ c' ∈ {c' | c' ≠ c}, D.plaque c' ''
    unitSquare) ∪ D.plaque c '' (unitSquare \ N) with hZdef
  have hZ : IsClosed Z := ((isClosed_iUnion_of_finite fun r =>
      (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun c' _ =>
        (hsq.image (D.plaque_contDiff c').continuous).isClosed)).union
      ((hsq.diff hNo).image (D.plaque_contDiff c).continuous).isClosed
  have hnot : D.plaque c q₀ ∉ Z := by
    rintro ((h | h) | ⟨q, hq, h⟩)
    · obtain ⟨r, s, hs, h⟩ := mem_iUnion.1 h
      exact hr r s hs h
    · obtain ⟨c', hc', q, hq, h⟩ := mem_iUnion₂.1 h
      exact hc' (D.plaque_injective c' c q q₀ hq hq₀ h).1
    · exact hq.2 ((D.plaque_injective c c q q₀ hq.1 hq₀ h).2.symm ▸ hqN)
  have hpl : ∀ c', ∀ q ∈ unitSquare, D.plaque c' q ∉ Z → c' = c ∧ q ∈ N := fun c' q hq h => by
    obtain rfl : c' = c := by_contra fun hc =>
      h (Or.inl (Or.inr (mem_iUnion₂.2 ⟨c', hc, q, hq, rfl⟩)))
    exact ⟨rfl, by_contra fun hn => h (Or.inr ⟨q, ⟨hq, hn⟩, rfl⟩)⟩
  refine ⟨u, Zᶜ, hZ.isOpen_compl, hnot, hu, ?_, ?_, ?_⟩
  · rintro x (hx | hx) hxZ
    · exact (hxZ (Or.inl (Or.inl hx))).elim
    · obtain ⟨c', q, hq, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨rfl, hqN'⟩ := hpl c' q hq hxZ
      exact (hN q hqN').1
  · exact fun r s hs hx => (hx (Or.inl (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)))).elim
  · intro c' q hq hx
    obtain ⟨rfl, hqN'⟩ := hpl c' q hq hx
    exact (hN q hqN').2

/-- Near a point of a ribbon off the coupons there is such a function. -/
theorem exists_isFrontFunction_strand {r : Fin D.graph.ribbons} {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hc : ∀ c, ∀ q ∈ unitSquare, D.plaque c q ≠ D.strand r s₀) :
    ∃ u O, IsOpen O ∧ D.strand r s₀ ∈ O ∧ IsFrontFunction D O u := by
  let P : ℝ × ℝ → ℝ × ℝ × ℝ := fun p => D.strand r p.1 + p.2 • D.framing r p.1
  have hP : ContDiff ℝ ∞ P := ((D.strand_contDiff r).comp contDiff_fst).add
    (contDiff_snd.smul ((D.framing_contDiff r).comp contDiff_fst))
  have hPd : ∀ s w, fderiv ℝ P (s, 0) w = w.1 • deriv (D.strand r) s + w.2 • D.framing r s := by
    intro s w
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => D.strand r p.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (D.strand r) s)) (s, 0) :=
      ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp (s, (0 : ℝ))
        hasFDerivAt_fst |>.congr_fderiv (by ext <;> simp)
    have h2 : HasFDerivAt (fun p : ℝ × ℝ => D.framing r p.1)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (D.framing r) s)) (s, 0) :=
      ((D.framing_contDiff r).differentiable (by simp) s).hasDerivAt.hasFDerivAt.comp (s, (0 : ℝ))
        hasFDerivAt_fst |>.congr_fderiv (by ext <;> simp)
    have h3 : HasFDerivAt P _ (s, 0) := h1.add (hasFDerivAt_snd.smul h2)
    rw [h3.fderiv]
    simp
  have hP0 : ∀ s, P (s, 0) = D.strand r s := fun s => by simp [P]
  have hPn : ∀ s, chartNormal P (s, 0) = cross3 (deriv (D.strand r) s) (D.framing r s) :=
    fun s => by simp [chartNormal, hPd]
  have hi : Injective (fderiv ℝ P (s₀, 0)) := by
    have h := LinearIndependent.pair_iff.1 (D.framing_independent r s₀ hs₀)
    rw [injective_iff_map_eq_zero]
    intro w hw
    rw [hPd] at hw
    exact Prod.ext (h _ _ hw).1 (h _ _ hw).2
  obtain ⟨u, hu, h0, h1⟩ := exists_function_of_patch hP hi
  have hev := eventually_of_vanishing hP hu h0 h1
  have hcont : Tendsto (fun s : ℝ => (s, (0 : ℝ))) (𝓝 s₀) (𝓝 (s₀, 0)) :=
    (Continuous.prodMk_left (0 : ℝ)).continuousAt
  obtain ⟨N₁, hN₁, hN₁o, hsN⟩ := eventually_nhds_iff.1 (hcont.eventually hev)
  set N₂ : Set ℝ := N₁ ∪ {s | D.graph.annular r = true ∧ (s + 1 ∈ N₁ ∨ s - 1 ∈ N₁)} with hN₂
  have hN₂o : IsOpen N₂ := by
    by_cases han : D.graph.annular r = true
    · have e : N₂ = N₁ ∪ ((fun s => s + 1) ⁻¹' N₁ ∪ (fun s => s - 1) ⁻¹' N₁) := by
        ext s
        simp [hN₂, han]
      rw [e]
      exact hN₁o.union ((hN₁o.preimage (continuous_id.add continuous_const)).union
        (hN₁o.preimage (continuous_id.sub continuous_const)))
    · have e : N₂ = N₁ := by
        ext s
        simp [hN₂, han]
      rw [e]
      exact hN₁o
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  set Z : Set (ℝ × ℝ × ℝ) := (⋃ c, D.plaque c '' unitSquare) ∪
    (⋃ r' ∈ {r' | r' ≠ r}, D.strand r' '' Icc 0 1) ∪ D.strand r '' (Icc 0 1 \ N₂) with hZdef
  have hZ : IsClosed Z := ((isClosed_iUnion_of_finite fun c =>
      (hsq.image (D.plaque_contDiff c).continuous).isClosed).union
      ((Set.toFinite _).isClosed_biUnion fun r' _ =>
        (isCompact_Icc.image (D.strand_contDiff r').continuous).isClosed)).union
      ((isCompact_Icc.diff hN₂o).image (D.strand_contDiff r).continuous).isClosed
  have hnot : D.strand r s₀ ∉ Z := by
    rintro ((h | h) | ⟨s, hs, h⟩)
    · obtain ⟨c, q, hq, h⟩ := mem_iUnion.1 h
      exact hc c q hq h
    · obtain ⟨r', hr', s, hs, h⟩ := mem_iUnion₂.1 h
      exact hr' (D.strand_injective r' r s s₀ hs hs₀ h).1
    · rcases (D.strand_injective r r s s₀ hs.1 hs₀ h).2 with rfl | ⟨han, habs⟩
      · exact hs.2 (Or.inl hsN)
      · refine hs.2 (Or.inr ⟨han, ?_⟩)
        rcases (abs_eq zero_le_one).1 habs with h' | h'
        · right
          rwa [show s - 1 = s₀ by linarith]
        · left
          rwa [show s + 1 = s₀ by linarith]
  -- a point of the diagram near the given one has a parameter near the given one
  have hpar : ∀ r' s, s ∈ Icc (0 : ℝ) 1 → D.strand r' s ∉ Z → r' = r ∧
      ∃ s' ∈ N₁, D.strand r s' = D.strand r' s ∧ D.framing r s' = D.framing r' s ∧
        deriv (D.strand r) s' = deriv (D.strand r') s := by
    intro r' s hs hx
    obtain rfl : r' = r := by_contra fun h =>
      hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨r', h, s, hs, rfl⟩)))
    refine ⟨rfl, ?_⟩
    have hsN : s ∈ N₂ := by_contra fun h => hx (Or.inr ⟨s, ⟨hs, h⟩, rfl⟩)
    rcases hsN with h | ⟨han, h | h⟩
    · exact ⟨s, h, rfl, rfl, rfl⟩
    · obtain ⟨hp1, hp2⟩ := D.annular_periodic r' han
      exact ⟨s + 1, h, hp1 s, hp2 s, by
        rw [← deriv_comp_add_const, hp1.funext]⟩
    · obtain ⟨hp1, hp2⟩ := D.annular_periodic r' han
      exact ⟨s - 1, h, hp1.sub_eq s, hp2.sub_eq s, by
        have e : (fun x => D.strand r' (x - 1)) = D.strand r' := funext hp1.sub_eq
        rw [← deriv_comp_sub_const, e]⟩
  refine ⟨u, Zᶜ, hZ.isOpen_compl, hnot, hu, ?_, ?_, ?_⟩
  · rintro x (hx | hx) hxZ
    · obtain ⟨r', s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨-, s', hs', e, -⟩ := hpar r' s hs hxZ
      rw [← e, ← hP0]
      exact (hN₁ s' hs').1
    · exact (hxZ (Or.inl (Or.inl hx))).elim
  · intro r' s hs hx
    obtain ⟨-, s', hs', e, e', e''⟩ := hpar r' s hs hx
    obtain ⟨-, h2, h3⟩ := hN₁ s' hs'
    rw [← e, ← e', ← e'', ← hP0]
    refine ⟨?_, ?_, hPn s' ▸ h3⟩
    · simpa [hPd] using h2 (1, 0)
    · simpa [hPd] using h2 (0, 1)
  · exact fun c q hq hx => (hx (Or.inl (Or.inl (mem_iUnion.2 ⟨c, q, hq, rfl⟩)))).elim

/-- **Near a point that is not on a ribbon and a coupon at once** some function vanishes on the
diagram, to the first order, and grows along its normals. -/
theorem exists_isFrontFunction {x₀ : ℝ × ℝ × ℝ} (hx₀ : x₀ ∈ D.support)
    (h : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, D.strand r s = x₀ → D.plaque c q ≠ x₀) :
    ∃ u O, IsOpen O ∧ x₀ ∈ O ∧ IsFrontFunction D O u := by
  rcases hx₀ with hx | hx
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hx
    exact exists_isFrontFunction_strand hs fun c q hq => h r c s hs q hq rfl
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
    exact exists_isFrontFunction_plaque hq fun r s hs e => h r c s hs q hq e rfl

/-- The smooth function `u` vanishes on the diagram `D`, to the first order along the ribbons, their
framings and the coupons, and outside the open cube; it does not fall along the normals of ribbons
and coupons and grows along them at the points of the set `Z`. -/
structure IsFrontSum (D : Diagram A B) (Z : Set (ℝ × ℝ × ℝ)) (u : ℝ × ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  eq_zero : ∀ x ∈ D.support, u x = 0
  off : ∀ x ∉ openCube, u x = 0
  strand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
    fderiv ℝ u (D.strand r s) (deriv (D.strand r) s) = 0 ∧
      fderiv ℝ u (D.strand r s) (D.framing r s) = 0 ∧
      0 ≤ fderiv ℝ u (D.strand r s) (cross3 (deriv (D.strand r) s) (D.framing r s)) ∧
      (D.strand r s ∈ Z →
        0 < fderiv ℝ u (D.strand r s) (cross3 (deriv (D.strand r) s) (D.framing r s)))
  plaque : ∀ c, ∀ q ∈ unitSquare,
    (∀ w, fderiv ℝ u (D.plaque c q) (fderiv ℝ (D.plaque c) q w) = 0) ∧
      0 ≤ fderiv ℝ u (D.plaque c q) (chartNormal (D.plaque c) q) ∧
      (D.plaque c q ∈ Z → 0 < fderiv ℝ u (D.plaque c q) (chartNormal (D.plaque c) q))

/-- Near a point of the open cube that is not on a ribbon and a coupon at once the function is made
global. -/
theorem exists_isFrontSum_near {x₀ : ℝ × ℝ × ℝ} (hx₀ : x₀ ∈ D.support) (hc : x₀ ∈ openCube)
    (h : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, D.strand r s = x₀ → D.plaque c q ≠ x₀) :
    ∃ N ∈ 𝓝 x₀, ∃ u, IsFrontSum D N u := by
  obtain ⟨u, O, hO, hxO, hu⟩ := exists_isFrontFunction hx₀ h
  obtain ⟨χ, hχ, hχr, hχ1, K, hK, hKO, hχ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_singleton (x := x₀)) (hO.inter isOpen_openCube')
    (singleton_subset_iff.2 ⟨hxO, hc⟩)
  rw [nhdsSet_singleton] at hχ1
  have hmem : ∀ y, χ y ≠ 0 → y ∈ O ∧ y ∈ openCube := fun y hy =>
    hKO (by_contra fun h => hy (hχ0 y h))
  have hd : ∀ y ∈ D.support, fderiv ℝ (fun x => χ x * u x) y = χ y • fderiv ℝ u y := by
    intro y hy
    by_cases hyO : y ∈ O
    · have e := ((hχ.differentiable (by simp) y).hasFDerivAt.mul
        (hu.contDiff.differentiable (by simp) y).hasFDerivAt).fderiv
      rw [hu.eq_zero y hy hyO, zero_smul, add_zero] at e
      exact e
    · have hyK : y ∉ K := fun hm => hyO (hKO hm).1
      have e : (fun x => χ x * u x) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hyK] with z hz
        rw [hχ0 z hz, zero_mul]
      rw [e.fderiv_eq, fderiv_fun_const, hχ0 y hyK, zero_smul]
      rfl
  refine ⟨{x | χ x = 1}, hχ1, fun x => χ x * u x, hχ.mul hu.contDiff, fun x hx => ?_,
    fun x hx => ?_, fun r s hs => ?_, fun c q hq => ?_⟩
  · by_cases h0 : χ x = 0
    · simp [h0]
    · show χ x * u x = 0
      rw [hu.eq_zero x hx (hmem x h0).1, mul_zero]
  · show χ x * u x = 0
    rw [show χ x = 0 from by_contra fun h0 => hx (hmem x h0).2, zero_mul]
  · rw [hd _ (D.strand_mem_support r hs)]
    by_cases h0 : χ (D.strand r s) = 0
    · simp [h0]
    · obtain ⟨h1, h2, h3⟩ := hu.strand r s hs (hmem _ h0).1
      have hp : 0 < χ (D.strand r s) := lt_of_le_of_ne (hχr _).1 (Ne.symm h0)
      exact ⟨by simp [h1], by simp [h2], (mul_pos hp h3).le, fun _ => mul_pos hp h3⟩
  · rw [hd _ (D.plaque_mem_support c hq)]
    by_cases h0 : χ (D.plaque c q) = 0
    · simp [h0]
    · obtain ⟨h1, h3⟩ := hu.plaque c q hq (hmem _ h0).1
      have hp : 0 < χ (D.plaque c q) := lt_of_le_of_ne (hχr _).1 (Ne.symm h0)
      exact ⟨fun w => by simp [h1], (mul_pos hp h3).le, fun _ => mul_pos hp h3⟩

/-- **A function that vanishes on a diagram and grows along its normals** on a compact set of points
that are not on a ribbon and a coupon at once. -/
theorem exists_isFrontSum {Z : Set (ℝ × ℝ × ℝ)} (hZ : IsCompact Z) (hZD : Z ⊆ D.support)
    (hZc : Z ⊆ openCube)
    (h : ∀ r c, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, D.strand r s = D.plaque c q →
      D.strand r s ∉ Z) : ∃ u, IsFrontSum D Z u := by
  refine hZ.induction_on (p := fun Z => ∃ u, IsFrontSum D Z u) ?_ ?_ ?_ ?_
  · refine ⟨fun _ => 0, contDiff_const, fun _ _ => rfl, fun _ _ => rfl, fun r s hs => ?_,
      fun c q hq => ?_⟩ <;> simp
  · rintro Z₁ Z₂ h12 ⟨u, hu⟩
    exact ⟨u, hu.contDiff, hu.eq_zero, hu.off,
      fun r s hs => ⟨(hu.strand r s hs).1, (hu.strand r s hs).2.1, (hu.strand r s hs).2.2.1,
        fun hm => (hu.strand r s hs).2.2.2 (h12 hm)⟩,
      fun c q hq => ⟨(hu.plaque c q hq).1, (hu.plaque c q hq).2.1,
        fun hm => (hu.plaque c q hq).2.2 (h12 hm)⟩⟩
  · rintro Z₁ Z₂ ⟨u, hu⟩ ⟨v, hv⟩
    have hd : ∀ y, fderiv ℝ (fun x => u x + v x) y = fderiv ℝ u y + fderiv ℝ v y := fun y =>
      fderiv_fun_add (hu.contDiff.differentiable (by simp) y)
        (hv.contDiff.differentiable (by simp) y)
    refine ⟨fun x => u x + v x, hu.contDiff.add hv.contDiff,
      fun x hx => by simp [hu.eq_zero x hx, hv.eq_zero x hx],
      fun x hx => by simp [hu.off x hx, hv.off x hx], fun r s hs => ?_, fun c q hq => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hu.strand r s hs
      obtain ⟨b1, b2, b3, b4⟩ := hv.strand r s hs
      rw [hd]
      exact ⟨by simp [a1, b1], by simp [a2, b2], add_nonneg a3 b3, fun hm => hm.elim
        (fun hm => add_pos_of_pos_of_nonneg (a4 hm) b3)
        fun hm => add_pos_of_nonneg_of_pos a3 (b4 hm)⟩
    · obtain ⟨a1, a3, a4⟩ := hu.plaque c q hq
      obtain ⟨b1, b3, b4⟩ := hv.plaque c q hq
      rw [hd]
      exact ⟨fun w => by simp [a1, b1], add_nonneg a3 b3, fun hm => hm.elim
        (fun hm => add_pos_of_pos_of_nonneg (a4 hm) b3)
        fun hm => add_pos_of_nonneg_of_pos a3 (b4 hm)⟩
  · intro x hx
    obtain ⟨N, hN, hu⟩ := exists_isFrontSum_near (hZD hx) (hZc hx)
      fun r c s hs q hq e e' => h r c s hs q hq (e.trans e'.symm) (e ▸ hx)
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, hu⟩

end Links5.RibbonRelation

end

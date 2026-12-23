/-
Plumbing coordinates from a double cover of a disc.
-/
import Canon.Lemmas.RiemannSurface.InverseHolomorphic
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Canon.Lemmas.StableMappingClass.Moduli.Necks.OddRoot

/-!
# Necks and marked discs by a function of degree two or one

A double cover `F` of a disc with two critical values `c₁`, `c₂` is the plumbing family member
`u v = t`, `F = m + u + v`, with `m = (c₁ + c₂) / 2` and `t = ((c₁ - c₂) / 4) ^ 2`; with one
critical value `c` it is `F = c + w ^ 2`.  When one sheet is
single-valued over a circle round all the critical values their number is even.  A cover of
degree one is a coordinate.

## Main results

* `StableMappingClass.Moduli.Necks.IsFiniteCover.exists_plumbing`
* `StableMappingClass.Moduli.Necks.IsFiniteCover.exists_square_chart`
* `StableMappingClass.Moduli.Necks.IsFiniteCover.exists_chart_of_degree_one`
* `StableMappingClass.Moduli.Necks.IsFiniteCover.even_card`
-/

open Set Metric Filter Topology Complex
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.Necks

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- An injective holomorphic function on an open set is a coordinate. -/
theorem exists_chart_of_injOn {u : X → ℂ} {S : Set X} (hS : IsOpen S)
    (hu : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u S) (hinj : InjOn u S) (hne : S.Nonempty) :
    ∃ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ e.source = S ∧
      e.target = u '' S ∧ ∀ x, e x = u x := by
  have : Nonempty X := hne.to_subtype.map (↑)
  have hopen : IsOpenMap (S.domRestrict u) := fun T hT => by
    obtain ⟨T', hT', rfl⟩ := isOpen_induced_iff.1 hT
    rw [image_domRestrict]
    exact RiemannSurfaceOpenMapping.isOpen_image_of_mdifferentiableOn_of_injOn
      (hT'.inter hS) (hu.mono inter_subset_right) (hinj.mono inter_subset_right)
  let E : PartialEquiv X ℂ := hinj.toPartialEquiv
  refine ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict E hu.continuousOn hopen hS, ?_, rfl,
    rfl, fun x => rfl⟩
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (contMDiffOn_omega_of_mdifferentiableOn hS hu) (contMDiffOn_omega_of_mdifferentiableOn
      (OpenPartialHomeomorph.open_target _) ?_)
  exact RiemannSurfaceInverse.mdifferentiableOn_of_bijOn_of_invOn hS
    (OpenPartialHomeomorph.open_target _) hu hinj.bijOn_image
    (InjOn.bijOn_image hinj).invOn_invFunOn
    (OpenPartialHomeomorph.continuousOn_symm _)

variable {F : X → ℂ} {S : Set X} {U : Set ℂ} {P : Finset X} {W : X → ℂ}

/-- Every point of the curve `w ^ 2 = ∏ (z - c)` over `U` comes from a point of the cover. -/
theorem IsOddRoot.exists_eq (h : IsOddRoot F S P U W) (hF : IsFiniteCover F S U P 2)
    (hU : IsOpen U) (hUc : Convex ℝ U) {z w : ℂ} (hz : z ∈ U)
    (hw : w ^ 2 = branchProd F P z) : ∃ x ∈ S, F x = z ∧ W x = w := by
  by_cases hzP : z ∈ F '' (P : Set X)
  · obtain ⟨x, hx, rfl⟩ := hzP
    have h0 : branchProd F P (F x) = 0 := branchProd_eq_zero_iff.2 (mem_image_of_mem F hx)
    refine ⟨x, hF.subset hx, rfl, ?_⟩
    rw [(pow_eq_zero_iff two_ne_zero).1 (hw.trans h0), (pow_eq_zero_iff two_ne_zero).1
      ((h.sq_eq x ⟨hF.subset hx, hz⟩).trans h0)]
  · obtain ⟨a, b, hab, hfib⟩ := hF.fibre_eq_pair hU hUc hz hzP
    have ha : a ∈ S ∩ F ⁻¹' {z} := by rw [hfib]; exact mem_insert _ _
    have hb : b ∈ S ∩ F ⁻¹' {z} := by rw [hfib]; exact mem_insert_of_mem _ rfl
    have haU : a ∈ S ∩ F ⁻¹' U := ⟨ha.1, hF.mapsTo ha.1⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hw.trans (by rw [h.sq_eq a haU, show F a = z from ha.2])
      : w ^ 2 = W a ^ 2) with e | e
    · exact ⟨a, ha.1, ha.2, e.symm⟩
    · exact ⟨b, hb.1, hb.2, by
        rw [h.eq_neg_of_ne haU ⟨hb.1, hF.mapsTo hb.1⟩ (ha.2.trans hb.2.symm) hab, e]⟩

namespace IsFiniteCover

variable {m : ℂ} {ρ : ℝ}

omit [RiemannSurface X] [TopologicalSpace X] [ChartedSpace ℂ X] in
private theorem mem_inter {T : Set X} {O : Set ℂ} (h : MapsTo F T O) {x : X} (hx : x ∈ T) :
    x ∈ T ∩ F ⁻¹' O :=
  ⟨hx, h hx⟩

/-- A double cover of a disc with one critical value is `c + w ^ 2` in a coordinate `w`. -/
theorem exists_square_chart {p : X} (hF : IsFiniteCover F S (ball m ρ) {p} 2) (hρ : 0 < ρ) :
    ∃ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ e.source = S ∧
      e.target = {w | F p + w ^ 2 ∈ ball m ρ} ∧ ∀ x ∈ S, F x = F p + e x ^ 2 := by
  obtain ⟨W, hW⟩ := hF.exists_isOddRoot hρ
  have hUc := convex_ball m ρ
  have hval : ∀ x ∈ S, F x = F p + W x ^ 2 := fun x hx => by
    rw [hW.sq_eq x (mem_inter hF.mapsTo hx)]
    simp [branchProd]
  have hinj : InjOn W S := fun x hx y hy he =>
    hW.injOn (mem_inter hF.mapsTo hx) (mem_inter hF.mapsTo hy)
      (Prod.ext (show F x = F y by rw [hval x hx, hval y hy, he]) he)
  obtain ⟨e, hmem, hsrc, htgt, he⟩ := exists_chart_of_injOn hF.isOpen
    (hW.mdifferentiableOn.mono fun x hx => mem_inter hF.mapsTo hx) hinj ⟨p, hF.subset (by simp)⟩
  refine ⟨e, hmem, hsrc, htgt.trans (Subset.antisymm ?_ fun w hw => ?_),
    fun x hx => by rw [he, hval x hx]⟩
  · rintro _ ⟨x, hx, rfl⟩
    show F p + W x ^ 2 ∈ ball m ρ
    rw [← hval x hx]
    exact hF.mapsTo hx
  · obtain ⟨x, hx, -, hWx⟩ := hW.exists_eq hF isOpen_ball hUc (w := w) hw (by simp [branchProd])
    exact ⟨x, hx, hWx⟩

/-- **Plumbing coordinates.**  A double cover of a disc with two critical points is
`F = m + u + t / u` in a coordinate `u` whose image is all of the corresponding part of the
punctured plane. -/
theorem exists_plumbing {p q : X} (hpq : p ≠ q) [DecidableEq X]
    (hF : IsFiniteCover F S (ball m ρ) {p, q} 2) (hρ : 0 < ρ) :
    F p ≠ F q ∧
    ∃ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ e.source = S ∧
      e.target = {u | u ≠ 0 ∧ (F p + F q) / 2 + u + ((F p - F q) / 4) ^ 2 / u ∈ ball m ρ} ∧
      ∀ x ∈ S, F x = (F p + F q) / 2 + e x + ((F p - F q) / 4) ^ 2 / e x := by
  have hUc := convex_ball m ρ
  have hne : F p ≠ F q := fun h =>
    hpq (hF.injOn_critical isOpen_ball hUc (by simp) (by simp) h)
  obtain ⟨W, hW⟩ := hF.exists_isOddRoot hρ
  set M := (F p + F q) / 2 with hM
  set t := ((F p - F q) / 4) ^ 2 with ht
  have ht0 : t ≠ 0 := pow_ne_zero 2 (div_ne_zero (sub_ne_zero.2 hne) (by norm_num))
  have hprod : ∀ z, branchProd F {p, q} z = (z - M) ^ 2 - 4 * t := fun z => by
    rw [branchProd, Finset.prod_pair hpq, hM, ht]
    ring
  set u : X → ℂ := fun x => (F x - M + W x) / 2 with hu
  have huv : ∀ x ∈ S, u x * ((F x - M - W x) / 2) = t := fun x hx => by
    have h := hW.sq_eq x (mem_inter hF.mapsTo hx)
    rw [hprod] at h
    simp only [hu]
    linear_combination -h / 4
  have hu0 : ∀ x ∈ S, u x ≠ 0 := fun x hx h0 => ht0 (by rw [← huv x hx, h0, zero_mul])
  have hval : ∀ x ∈ S, F x = M + u x + t / u x := fun x hx => by
    rw [← huv x hx, mul_div_cancel_left₀ _ (hu0 x hx)]
    simp only [hu]
    ring
  have hinj : InjOn u S := fun x hx y hy he => by
    have hFxy : F x = F y := by rw [hval x hx, hval y hy, he]
    refine hW.injOn (mem_inter hF.mapsTo hx) (mem_inter hF.mapsTo hy) (Prod.ext hFxy ?_)
    simp only [hu] at he
    linear_combination 2 * he - hFxy
  have hum : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) u S :=
    ((differentiable_id.sub_const M).mdifferentiable.comp_mdifferentiableOn
      hF.mdifferentiableOn).add (hW.mdifferentiableOn.mono fun x hx => mem_inter hF.mapsTo hx)
      |> fun h => (differentiable_id.div_const (2 : ℂ)).mdifferentiable.comp_mdifferentiableOn h
  obtain ⟨e, hmem, hsrc, htgt, he⟩ := exists_chart_of_injOn hF.isOpen hum hinj
    ⟨p, hF.subset (by simp)⟩
  refine ⟨hne, e, hmem, hsrc, htgt.trans (Subset.antisymm ?_ fun w hw => ?_),
    fun x hx => by rw [he]; exact hval x hx⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hu0 x hx, ?_⟩
    rw [← hval x hx]
    exact hF.mapsTo hx
  · obtain ⟨hw0, hwU⟩ := hw
    obtain ⟨x, hx, hFx, hWx⟩ := hW.exists_eq hF isOpen_ball hUc (w := w - t / w) hwU (by
      rw [hprod]
      field_simp
      ring)
    refine ⟨x, hx, ?_⟩
    simp only [hu, hFx, hWx]
    ring

/-- A cover of degree one is a coordinate onto the disc. -/
theorem exists_chart_of_degree_one (hF : IsFiniteCover F S U P 1) (hU : IsOpen U)
    (hUc : Convex ℝ U) :
    ∃ e : OpenPartialHomeomorph X ℂ, e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X ∧ e.source = S ∧
      e.target = U ∧ ∀ x, e x = F x := by
  have hone : ∀ z ∈ U, ∃ x, S ∩ F ⁻¹' {z} = {x} := fun z hz =>
    ncard_eq_one.1 (hF.ncard_fibre hU hUc hz (by simp [hF.eq_empty_of_degree_one hU hUc]))
  have hSne : S.Nonempty := by
    obtain ⟨z, -, -, hz⟩ := hF.exists_ncard
    exact (nonempty_of_ncard_ne_zero (hz ▸ one_ne_zero)).mono inter_subset_left
  have hinj : InjOn F S := fun x hx y hy he => by
    obtain ⟨a, ha⟩ := hone (F y) (hF.mapsTo hy)
    have h1 : x ∈ S ∩ F ⁻¹' {F y} := ⟨hx, he⟩
    have h2 : y ∈ S ∩ F ⁻¹' {F y} := ⟨hy, rfl⟩
    rw [ha, mem_singleton_iff] at h1 h2
    rw [h1, h2]
  obtain ⟨e, hmem, hsrc, htgt, he⟩ := exists_chart_of_injOn hF.isOpen hF.mdifferentiableOn hinj hSne
  refine ⟨e, hmem, hsrc, htgt.trans (Subset.antisymm hF.mapsTo.image_subset fun z hz => ?_), he⟩
  obtain ⟨x, hx⟩ := hone z hz
  have : x ∈ S ∩ F ⁻¹' {z} := by rw [hx]; exact mem_singleton x
  exact ⟨x, this.1, this.2⟩

/-- There is no continuous square root of `z - m` on a circle round `m`. -/
theorem not_exists_sqrt_circle {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    (hg : ContinuousOn g (sphere m r)) (hsq : ∀ z ∈ sphere m r, g z ^ 2 = z - m) : False := by
  set f : ℝ → ℂ := fun θ => g (circleMap m r θ) / (Real.sqrt r * Complex.exp (θ / 2 * I))
  have hmem : ∀ θ, circleMap m r θ ∈ sphere m r := fun θ => circleMap_mem_sphere m hr.le θ
  have hd : ∀ θ : ℝ, (Real.sqrt r * Complex.exp (θ / 2 * I) : ℂ) ≠ 0 := fun θ =>
    mul_ne_zero (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hr)) (exp_ne_zero _)
  have hc : Continuous f :=
    (hg.comp_continuous (continuous_circleMap m r) hmem).div (by fun_prop) hd
  have hval : ∀ θ, f θ ∈ ({1, -1} : Set ℂ) := fun θ => by
    have h := hsq _ (hmem θ)
    have hsr : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = r := by
      rw [← ofReal_pow, Real.sq_sqrt hr.le]
    have : f θ ^ 2 = 1 := by
      rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (hd θ)), h, circleMap, add_sub_cancel_left,
        mul_pow, hsr, ← Complex.exp_nat_mul]
      congr 2
      push_cast
      ring
    simpa using sq_eq_one_iff.1 this
  have h := isPreconnected_univ.constant_of_mapsTo (Set.toFinite _).isDiscrete hc.continuousOn
    (fun θ _ => hval θ)
    (mem_univ (0 : ℝ)) (mem_univ (2 * Real.pi))
  have hflip : f (2 * Real.pi) = -f 0 := by
    have hper : circleMap m r (2 * Real.pi) = circleMap m r 0 := by
      simpa using periodic_circleMap m r 0
    have he : Complex.exp (((2 * Real.pi : ℝ) : ℂ) / 2 * I) = -1 := by
      rw [show ((2 * Real.pi : ℝ) : ℂ) / 2 * I = Real.pi * I by push_cast; ring, exp_pi_mul_I]
    simp only [f, hper, he, ofReal_zero, zero_div, zero_mul, Complex.exp_zero, mul_neg, mul_one,
      div_neg]
  rw [hflip, eq_comm, neg_eq_self] at h
  rcases hval 0 with h1 | h1
  · exact one_ne_zero (h1.symm.trans h)
  · exact neg_ne_zero.2 one_ne_zero ((mem_singleton_iff.1 h1).symm.trans h)

/-- If one sheet is single-valued over a circle round all the critical values, their number is
even. -/
theorem even_card (hF : IsFiniteCover F S (ball m ρ) P 2) {r : ℝ} (hr : 0 < r) (hrρ : r < ρ)
    (hin : ∀ x ∈ P, F x ∈ ball m r) {s : ℂ → X} (hs : ContinuousOn s (sphere m r))
    (hsS : MapsTo s (sphere m r) S) (hFs : ∀ z ∈ sphere m r, F (s z) = z) : Even P.card := by
  obtain ⟨W, hW⟩ := hF.exists_isOddRoot (hr.trans hrρ)
  by_contra hodd
  obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.1 hodd
  have hne : ∀ z ∈ sphere m r, z - m ≠ 0 := fun z hz =>
    sub_ne_zero.2 (ne_of_mem_sphere hz hr.ne')
  -- the factor of a critical value, divided by `z - m`, has a principal square root
  have hslit : ∀ x ∈ P, ∀ z ∈ sphere m r, (z - F x) / (z - m) ∈ slitPlane := by
    intro x hx z hz
    have hlt : ‖(F x - m) / (z - m)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (hne z hz)), ← dist_eq_norm, ← dist_eq_norm,
        mem_sphere.1 hz]
      exact hin x hx
    have heq : (z - F x) / (z - m) = 1 - (F x - m) / (z - m) := by
      rw [eq_sub_iff_add_eq, ← add_div, sub_add_sub_cancel, div_self (hne z hz)]
    rw [heq]
    refine Or.inl ?_
    rw [sub_re, one_re]
    linarith [re_le_norm ((F x - m) / (z - m))]
  set R : ℂ → ℂ := fun z =>
    (z - m) ^ j * ∏ x ∈ P, ((z - F x) / (z - m)) ^ (2⁻¹ : ℂ) with hRdef
  refine not_exists_sqrt_circle (m := m) hr (g := fun z => W (s z) / R z) ?_ fun z hz => ?_
  · refine ContinuousOn.div ?_ ?_ fun z hz => ?_
    · exact hW.mdifferentiableOn.continuousOn.comp hs fun z hz =>
        mem_inter hF.mapsTo (hsS hz)
    · refine ((continuousOn_id.sub continuousOn_const).pow j).mul
        (continuousOn_finsetProd P fun x hx => ?_)
      exact ((continuousOn_id.sub continuousOn_const).div
        (continuousOn_id.sub continuousOn_const) hne).cpow continuousOn_const (hslit x hx)
    · refine mul_ne_zero (pow_ne_zero j (hne z hz)) (Finset.prod_ne_zero_iff.2 fun x hx => ?_)
      simp [slitPlane_ne_zero (hslit x hx z hz)]
  · have hR2 : R z ^ 2 * (z - m) = branchProd F P z := by
      have hsq : ∀ w : ℂ, (w ^ (2⁻¹ : ℂ)) ^ 2 = w := fun w => cpow_nat_inv_pow w two_ne_zero
      simp only [hRdef, mul_pow, ← Finset.prod_pow, hsq, Finset.prod_div_distrib,
        Finset.prod_const, hj, branchProd]
      field_simp [hne z hz]
      ring
    have hW2 := hW.sq_eq (s z) (mem_inter hF.mapsTo (hsS hz))
    rw [hFs z hz, ← hR2] at hW2
    have hR0 : R z ≠ 0 := mul_ne_zero (pow_ne_zero j (hne z hz))
      (Finset.prod_ne_zero_iff.2 fun x hx => by simp [slitPlane_ne_zero (hslit x hx z hz)])
    rw [div_pow, hW2, mul_div_cancel_left₀ _ (pow_ne_zero 2 hR0)]

end IsFiniteCover

end StableMappingClass.Moduli.Necks

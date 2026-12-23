/-
A simple closed curve bounds a disc exactly when its deck matrix is `1` or `-1`.
-/
import Canon.Lemmas.Surface.CurveGraph.CurveAxis.Lift
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.Jordan.SchoenfliesTheorem

/-!
# Curves with trivial deck matrix

A closed lift of a simple closed curve bounds a disc of the half-plane, and no other translate
of this disc meets it: a translate inside the disc would make the orbit of a point accumulate.
So the disc maps injectively to the surface.

* `Surface.IsModularUniformization.finite_translates_mem`: finitely many translates of a point
  lie in a compact set.
* `Surface.IsCurveLift.boundsDisk`, `Surface.IsCurveLift.eq_one_or_neg_one_of_boundsDisk`.
-/

open scoped MatrixGroups UpperHalfPlane
open Topology Set Metric

namespace Surface

variable {Γ : Subgroup SL(2, ℤ)} {S : Type*} [TopologicalSpace S] [T2Space S] {p : ℍ → S}

/-- Only finitely many points of an orbit lie in a compact set. -/
theorem IsModularUniformization.finite_translates_mem (hp : IsModularUniformization Γ p)
    {D : Set ℍ} (hD : IsCompact D) (z : ℍ) : (D ∩ p ⁻¹' {p z}).Finite := by
  have hfib : IsDiscrete (p ⁻¹' {p z}) :=
    ⟨(hp.isCoveringMap (p z)).discreteTopology_fiber⟩
  exact (hD.inter_right (isClosed_singleton.preimage hp.isCoveringMap.continuous)).finite
    (hfib.mono inter_subset_right)

/-- No matrix of the group other than `1` and `-1` moves a compact set into itself. -/
theorem IsModularUniformization.eq_one_or_neg_one_of_image_subset
    (hp : IsModularUniformization Γ p) {D : Set ℍ} (hD : IsCompact D) (hne : D.Nonempty)
    {j : SL(2, ℤ)} (hj : j ∈ Γ) (hsub : (fun z => j • z) '' D ⊆ D) : j = 1 ∨ j = -1 := by
  obtain ⟨z, hz⟩ := hne
  have hmem : ∀ n : ℕ, (j ^ n) • z ∈ D ∩ p ⁻¹' {p z} := fun n => by
    refine ⟨?_, hp.map_smul (pow_mem hj n) z⟩
    induction n with
    | zero => simpa using hz
    | succ n ih => rw [pow_succ', mul_smul]; exact hsub ⟨_, ih, rfl⟩
  have := (hp.finite_translates_mem hD z).to_subtype
  obtain ⟨n, m, hnm, e⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨(j ^ n) • z, hmem n⟩ : ↥(D ∩ p ⁻¹' {p z})))
  by_contra hne
  push Not at hne
  have hk : j ^ ((n : ℤ) - m) = 1 ∨ j ^ ((n : ℤ) - m) = -1 := by
    have h1 : j ^ n • z = j ^ m • z := congrArg Subtype.val e
    rw [zpow_sub, zpow_natCast, zpow_natCast]
    rcases hp.isSurfaceGroup.eq_or_eq_neg_of_smul_eq (pow_mem hj n) (pow_mem hj m) h1 with h | h
    · exact Or.inl (by rw [h, mul_inv_cancel])
    · exact Or.inr (by rw [h, neg_mul, mul_inv_cancel])
  have := hp.isSurfaceGroup.eq_zero_of_zpow_eq hj hne hk
  omega

namespace IsCurveLift

variable {C : Set S} {G : ℝ → ℍ} {k : SL(2, ℤ)}

/-- **A curve with a closed lift bounds a disc.** -/
theorem boundsDisk (h : IsCurveLift Γ p C G k) (hp : IsModularUniformization Γ p)
    (hk : k = 1 ∨ k = -1) : BoundsDisk C := by
  have hfix : ∀ z : ℍ, k • z = z := fun z => by
    rcases hk with rfl | rfl
    · exact one_smul _ z
    · rw [neg_modular_smul, one_smul]
  have hper : Function.Periodic G 1 := fun t => by rw [h.map_add_one, hfix]
  have hlift : Continuous hper.lift := by
    rw [isQuotientMap_quotient_mk'.continuous_iff]
    exact h.continuous
  set e := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
  set γ : Circle → ℂ := fun w => (hper.lift (e w) : ℂ) with hγ
  have hγc : Continuous γ := UpperHalfPlane.continuous_coe.comp (hlift.comp e.continuous)
  have hlinj : Function.Injective hper.lift := by
    intro a b
    induction a using QuotientAddGroup.induction_on with | _ a =>
    induction b using QuotientAddGroup.induction_on with | _ b =>
    intro hab
    obtain ⟨n, hn⟩ := h.eq_imp a b (congrArg p hab)
    rw [hn]
    simp
  have hγi : Function.Injective γ := fun a b hab =>
    e.injective (hlinj (UpperHalfPlane.ext hab))
  have hγr : range γ = UpperHalfPlane.coe '' range G := by
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (e a)
      exact ⟨G t, ⟨t, rfl⟩, by simp only [hγ, ← ht]; rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨e.symm (t : AddCircle (1 : ℝ)), by simp only [hγ, Homeomorph.apply_symm_apply]; rfl⟩
  -- the disc in the half-plane
  obtain ⟨H, hHc, hHi, hHimg, hHγ⟩ := Jordan.schoenflies (γ := fun ζ : Circle => (ζ : ℂ))
    (γ' := γ) continuous_subtype_val Circle.coe_injective hγc hγi
  have hcell : Jordan.cell (range fun ζ : Circle => (ζ : ℂ)) = closedBall 0 1 := by
    rw [Jordan.range_coe_circle, Jordan.cell, Jordan.inside_sphere one_pos]
    exact ball_union_sphere
  rw [hcell] at hHc hHi hHimg
  have hupper : ∀ w ∈ Jordan.cell (range γ), 0 < w.im := by
    rintro w (hw | ⟨a, rfl⟩)
    · by_contra hle
      have hconv : IsPreconnected {v : ℂ | v.im ≤ 0} :=
        (convex_halfSpace_im_le (r := 0)).isPreconnected
      have hdisj : {v : ℂ | v.im ≤ 0} ⊆ (range γ)ᶜ := fun v hv hv' => by
        obtain ⟨a, rfl⟩ := hv'
        exact absurd hv (not_le.2 (hper.lift (e a)).im_pos)
      have hsub : {v : ℂ | v.im ≤ 0} ⊆ Jordan.inside (range γ) :=
        (hconv.subset_connectedComponentIn (not_lt.1 hle) hdisj).trans
          (Jordan.connectedComponentIn_subset_inside hw)
      obtain ⟨R, hR⟩ := (Jordan.isBounded_inside (isCompact_range hγc)).subset_closedBall 0
      have := hR (hsub (show ((|R| + 1 : ℝ) : ℂ).im ≤ 0 by simp))
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
      linarith [le_abs_self R]
    · exact (hper.lift (e a)).im_pos
  have him : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < (H z).im := fun z hz =>
    hupper _ (hHimg ▸ mem_image_of_mem H hz)
  set F : ℂ → ℍ := fun z => UpperHalfPlane.ofComplex (H z) with hF
  have hFval : ∀ z ∈ closedBall (0 : ℂ) 1, (F z : ℂ) = H z := fun z hz => by
    rw [hF]
    exact congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply ⟨H z, him z hz⟩)
  have hFc : ContinuousOn F (closedBall 0 1) := by
    refine (UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuousOn_iff).2 (hHc.congr ?_)
    exact hFval
  have hFi : InjOn F (closedBall 0 1) := fun a ha b hb e' =>
    hHi ha hb (by rw [← hFval a ha, ← hFval b hb, e'])
  set D : Set ℍ := F '' closedBall 0 1 with hDdef
  have hDc : IsCompact D := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hFc
  have hDne : D.Nonempty := (nonempty_closedBall.2 zero_le_one).image F
  have hFs : F '' sphere 0 1 = range G := by
    refine UpperHalfPlane.isOpenEmbedding_coe.injective.image_injective ?_
    rw [← hγr, image_image, ← Jordan.range_coe_circle, ← range_comp]
    refine congrArg range (funext fun ζ => ?_)
    exact (hFval _ (mem_closedBall_zero_iff.2 (Circle.norm_coe ζ).le)).trans (hHγ ζ)
  -- the translates of the disc
  set F' : SL(2, ℤ) → ℂ → ℂ := fun j z => ((j • F z : ℍ) : ℂ) with hF'
  have hF'c : ∀ j, ContinuousOn (F' j) (closedBall 0 1) := fun j =>
    (UpperHalfPlane.continuous_coe.comp (continuous_modular_smul j)).comp_continuousOn hFc
  have hF'i : ∀ j, InjOn (F' j) (closedBall 0 1) := fun j a ha b hb e' =>
    hFi ha hb (MulAction.injective j (UpperHalfPlane.ext e'))
  set K : SL(2, ℤ) → Set ℂ := fun j => F' j '' sphere 0 1 with hK
  have hKr : ∀ j, K j = (fun z : ℍ => ((j • z : ℍ) : ℂ)) '' range G := fun j => by
    rw [← hFs, image_image]
  have hKcomp : ∀ j, IsCompact (K j) := fun j =>
    (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn
      ((hF'c j).mono sphere_subset_closedBall)
  have hKconn : ∀ j, IsPreconnected (K j) := fun j => by
    rw [hKr]
    exact (isPreconnected_range h.continuous).image _
      (UpperHalfPlane.continuous_coe.comp (continuous_modular_smul j)).continuousOn
  have hinside : ∀ j, Jordan.inside (K j) = F' j '' ball 0 1 := fun j =>
    Jordan.inside_image_sphere (hF'c j) (hF'i j)
  have hinconn : ∀ j, IsPreconnected (Jordan.inside (K j)) := fun j => by
    rw [hinside]
    exact ((convex_ball (0 : ℂ) 1).isPreconnected).image _
      ((hF'c j).mono ball_subset_closedBall)
  have hfull : ∀ j, Jordan.cell (K j) = F' j '' closedBall 0 1 := fun j => by
    rw [Jordan.cell, hinside, ← image_union, ball_union_sphere]
  have hside : ∀ j {A : Set ℂ}, IsPreconnected A → Disjoint A (K j) →
      A ⊆ Jordan.inside (K j) ∨ A ⊆ Jordan.outside (K j) := fun j A hA hd =>
    hA.subset_or_subset (Jordan.isOpen_inside (hKcomp j).isClosed)
      (Jordan.isOpen_outside (hKcomp j).isClosed) (Jordan.disjoint_inside_outside _)
      (by rw [Jordan.inside_union_outside]; exact fun x hx hx' => hd.le_bot ⟨hx, hx'⟩)
  have hback : ∀ j i, Disjoint (K i) (K j) → K i ⊆ Jordan.inside (K j) →
      (fun z : ℍ => i • z) '' D ⊆ (fun z : ℍ => j • z) '' D := by
    intro j i hd hin
    have hout : Jordan.outside (K j) ⊆ Jordan.outside (K i) := by
      rcases hside i (Jordan.isPreconnected_outside (hKcomp j)) (disjoint_left.2 fun x hx hx' =>
        (Jordan.disjoint_inside_outside _).le_bot ⟨hin hx', hx⟩) with h' | h'
      · exact absurd ((Jordan.isBounded_inside (hKcomp i)).subset h')
          (Jordan.not_isBounded_outside (hKcomp j))
      · exact h'
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have h1 : F' i z ∈ Jordan.cell (K i) := (hfull i).symm ▸ mem_image_of_mem _ hz
    have h2 : F' i z ∈ Jordan.cell (K j) := by
      by_contra h2
      rw [Jordan.cell, mem_union, not_or] at h2
      have h3 := hout ((Jordan.mem_inside_or_mem_outside h2.2).resolve_left h2.1)
      rcases h1 with h1 | h1
      · exact (Jordan.disjoint_inside_outside _).le_bot ⟨h1, h3⟩
      · exact (Jordan.disjoint_outside _).le_bot ⟨h3, h1⟩
    rw [hfull] at h2
    obtain ⟨w, hw, hwe⟩ := h2
    exact ⟨F w, mem_image_of_mem F hw, UpperHalfPlane.ext hwe⟩
  have hsep : ∀ j ∈ Γ, ∀ a ∈ closedBall (0 : ℂ) 1, ∀ b ∈ closedBall (0 : ℂ) 1,
      j • F a = F b → j = 1 ∨ j = -1 := by
    intro j hj a ha b hb hab
    by_contra hne
    have hd : Disjoint (K j) (K 1) := by
      rw [disjoint_left, hKr, hKr]
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ ⟨_, ⟨t', rfl⟩, e'⟩
      simp only [one_smul] at e'
      obtain ⟨n, -, hjn⟩ := h.eq_zpow_of_smul_eq hp hj (UpperHalfPlane.ext e'.symm)
      have hkn : k ^ n = 1 ∨ k ^ n = -1 := by
        rcases hk with rfl | rfl
        · exact Or.inl (one_zpow n)
        · rcases Int.even_or_odd n with he | he
          · exact Or.inl he.neg_one_zpow
          · exact Or.inr he.neg_one_zpow
      apply hne
      rcases hjn with rfl | rfl <;> rcases hkn with e'' | e'' <;> simp [e'']
    have hout1 : K j ⊆ Jordan.outside (K 1) := by
      refine (hside 1 (hKconn j) hd).resolve_left fun hin => hne ?_
      refine hp.eq_one_or_neg_one_of_image_subset hDc hDne hj ?_
      simpa using hback 1 j hd hin
    have hout2 : K 1 ⊆ Jordan.outside (K j) := by
      refine (hside j (hKconn 1) hd.symm).resolve_left fun hin => hne ?_
      have hs : (fun z : ℍ => j⁻¹ • z) '' D ⊆ D := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨w, hw, e'⟩ := hback j 1 hd.symm hin ⟨z, hz, rfl⟩
        simp only [one_smul] at e'
        simpa [← e'] using hw
      rcases hp.eq_one_or_neg_one_of_image_subset hDc hDne (inv_mem hj) hs with e' | e'
      · exact Or.inl (inv_eq_one.1 e')
      · refine Or.inr (inv_injective ?_)
        rw [e']
        exact (inv_eq_of_mul_eq_one_right (by simp)).symm
    have hmem : F' 1 b ∈ Jordan.cell (K 1) ∩ Jordan.cell (K j) := by
      rw [hfull, hfull]
      exact ⟨mem_image_of_mem _ hb, a, ha,
        congrArg UpperHalfPlane.coe (hab.trans (one_smul _ (F b)).symm)⟩
    have hd' : Disjoint (Jordan.inside (K 1)) (K j) :=
      disjoint_left.2 fun x hx hx' => (Jordan.disjoint_inside_outside _).le_bot ⟨hx, hout1 hx'⟩
    rcases hmem.1 with h1 | h1
    · rcases hside j (hinconn 1) hd' with hs | hs
      · -- the curve would lie on the disc of its translate
        obtain ⟨ζ, hζ⟩ : (sphere (0 : ℂ) 1).Nonempty := NormedSpace.sphere_nonempty.2 zero_le_one
        have hcl : F' 1 ζ ∈ closure (Jordan.inside (K 1)) := by
          rw [hinside, ← Jordan.image_closedBall_eq_closure (hF'c 1)]
          exact mem_image_of_mem _ (sphere_subset_closedBall hζ)
        have hcell' : F' 1 ζ ∈ Jordan.cell (K j) := by
          rw [hfull, Jordan.image_closedBall_eq_closure (hF'c j), ← hinside]
          exact closure_mono hs hcl
        have hzout := hout2 (mem_image_of_mem (F' 1) hζ)
        rcases hcell' with h' | h'
        · exact (Jordan.disjoint_inside_outside _).le_bot ⟨h', hzout⟩
        · exact (Jordan.disjoint_outside _).le_bot ⟨hzout, h'⟩
      · rcases hmem.2 with h2 | h2
        · exact (Jordan.disjoint_inside_outside _).le_bot ⟨h2, hs h1⟩
        · exact hd'.le_bot ⟨h1, h2⟩
    · rcases hmem.2 with h2 | h2
      · exact (Jordan.disjoint_inside_outside _).le_bot ⟨h2, hout2 h1⟩
      · exact hd.le_bot ⟨h2, h1⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have hcont : Continuous fun z : closedBall (0 : ℂ) 1 => p (F z) :=
    hp.isCoveringMap.continuous.comp (continuousOn_iff_continuous_domRestrict.1 hFc)
  refine ⟨fun z => p (F z), (hcont.isClosedEmbedding fun a b e' => ?_).isEmbedding, ?_⟩
  · obtain ⟨j, hj, hje⟩ := (hp.eq_iff _ _).1 e'
    refine Subtype.ext (hFi a.2 b.2 ?_)
    rcases hsep j hj a a.2 b b.2 hje with rfl | rfl <;>
      simpa [neg_modular_smul] using hje
  · rw [← h.range_eq]
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨t, ht⟩ : F z ∈ range G := hFs ▸ mem_image_of_mem F (mem_sphere_zero_iff_norm.2 hz)
      exact ⟨t, congrArg p ht⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨w, hw, hwe⟩ : G t ∈ F '' sphere 0 1 := hFs.symm ▸ mem_range_self t
      exact ⟨⟨w, sphere_subset_closedBall hw⟩, mem_sphere_zero_iff_norm.1 hw, congrArg p hwe⟩

omit [T2Space S] in
/-- **A curve bounding a disc has a closed lift.** -/
theorem eq_one_or_neg_one_of_boundsDisk (h : IsCurveLift Γ p C G k)
    (hp : IsModularUniformization Γ p) (hC : BoundsDisk C) : k = 1 ∨ k = -1 := by
  obtain ⟨f, hf, hfC⟩ := hC
  have hmem : ∀ t, p (G t) ∈ range f := fun t => by
    have : p (G t) ∈ C := h.range_eq ▸ ⟨t, rfl⟩
    rw [← hfC] at this
    exact image_subset_range _ _ this
  set x : ℝ → closedBall (0 : ℂ) 1 := fun t => hf.toHomeomorph.symm ⟨p (G t), hmem t⟩
  have hxc : Continuous x := hf.toHomeomorph.symm.continuous.comp
    ((hp.isCoveringMap.continuous.comp h.continuous).subtype_mk hmem)
  have hfx : ∀ t, f (x t) = p (G t) := fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨p (G t), hmem t⟩)
  set c : ℝ → ℝ := fun u => max 0 (min 1 (1 - u))
  have hc : ∀ u (t : ℝ), (c u : ℂ) * (x t : ℂ) ∈ closedBall (0 : ℂ) 1 := fun u t => by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (le_max_left _ _)]
    exact mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (norm_nonneg _)
      (mem_closedBall_zero_iff.1 (x t).2)
  set H : ℝ × ℝ → S := fun y => f ⟨(c y.1 : ℂ) * (x y.2 : ℂ), hc y.1 y.2⟩ with hH
  have hHc : Continuous H := hf.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  have hper : ∀ u t, H (u, t + 1) = H (u, t) := fun u t => by
    have : x (t + 1) = x t := hf.injective (by rw [hfx, hfx, h.periodic hp])
    simp only [hH, this]
  obtain ⟨L, hLc, hLp, -, hLk⟩ := hp.exists_homotopy_lift hHc hper h.continuous h.mem
    h.map_add_one fun t => by
      rw [← hfx]
      exact congrArg f (Subtype.ext (by simp [c]))
  have hconst := congrFun (hp.isCoveringMap.eq_of_comp_eq
    (hLc.comp (continuous_const.prodMk continuous_id))
    (continuous_const (y := L (1, 0))) (funext fun t => by
      simp only [Function.comp_apply, hLp, hH]
      exact congrArg f (Subtype.ext (by simp [c]))) (0 : ℝ) rfl) 1
  refine hp.isSurfaceGroup.eq_one_or_neg_one_of_smul_eq h.mem (z := L (1, 0)) ?_
  rw [← hLk, zero_add]
  exact hconst

end IsCurveLift

end Surface

import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Containing.Profile
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation

/-!
# Shrinking a thick surface

A diffeomorphism of the thick punctured torus onto a bounded part of it, which keeps the circle
of radius two and the signs of the heights: precomposed with it, a thick surface still thickens a
surface bounded by the same knot.

## Main definitions

* `Canon.CassonHeegaard.shrinkDomain`

## Main results

* `Canon.CassonHeegaard.IsThickSurface.comp_shrinkDomain`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.CassonHeegaard

/-- The shrinking in polar coordinates about the puncture. -/
def collarShrink (ε : ℝ) (q : Circle × ℂ) : (Circle × Circle) × ℝ :=
  tubePoint q.1 ⟨radialProfile q.2.re, ε * heightProfile q.2.im⟩

open scoped Classical in
/-- The thick punctured torus squeezed to radii above `15 / 8` and heights below `ε`. -/
def shrinkDomain (ε : ℝ) (p : (Circle × Circle) × ℝ) : (Circle × Circle) × ℝ :=
  if h : ∃ q : Circle × ℂ, -1 < q.2.re ∧ q.2.re < 1 ∧ tubePoint q.1 q.2 = p then
    collarShrink ε h.choose
  else (p.1, ε * heightProfile p.2)

variable {ε : ℝ}

/-- The squeeze in polar coordinates. -/
theorem shrinkDomain_tubePoint {q : Circle × ℂ} (hq : -1 < q.2.re) (hq' : q.2.re < 1) :
    shrinkDomain ε (tubePoint q.1 q.2) = collarShrink ε q := by
  have h : ∃ q' : Circle × ℂ, -1 < q'.2.re ∧ q'.2.re < 1 ∧
      tubePoint q'.1 q'.2 = tubePoint q.1 q.2 := ⟨q, hq, hq', rfl⟩
  obtain ⟨h₁, h₂⟩ := tubePoint_inj ⟨by linarith [h.choose_spec.1], h.choose_spec.2.1⟩
    ⟨by linarith, hq'⟩ h.choose_spec.2.2
  rw [shrinkDomain, dif_pos h, show h.choose = q from Prod.ext h₁ h₂]

/-- Away from the puncture only the height is squeezed. -/
theorem shrinkDomain_of_notMem {p : (Circle × Circle) × ℝ} (hp : p.1 ∉ angleDisc (17 / 8)) :
    shrinkDomain ε p = (p.1, ε * heightProfile p.2) := by
  by_cases h : ∃ q : Circle × ℂ, -1 < q.2.re ∧ q.2.re < 1 ∧ tubePoint q.1 q.2 = p
  · obtain ⟨q, h₁, h₂, rfl⟩ := h
    have h₃ : 1 / 8 ≤ q.2.re := by
      by_contra hlt
      exact hp ((tubePoint_mem_angleDisc (by linarith) h₂ (by norm_num) (by norm_num)).2
        (by linarith))
    rw [shrinkDomain_tubePoint h₁ h₂, collarShrink, radialProfile_of_le h₃]
    rfl
  · rw [shrinkDomain, dif_neg h]

/-- A point of the thick punctured torus is in the polar coordinates or away from the puncture. -/
theorem shrinkDomain_cases {p : (Circle × Circle) × ℝ} (hp : p ∈ thickDomain) :
    (∃ q : Circle × ℂ, -1 < q.2.re ∧ q.2.re ≤ 1 / 8 ∧ tubePoint q.1 q.2 = p ∧
      shrinkDomain ε p = collarShrink ε q) ∨
    p.1 ∉ angleDisc (17 / 8) ∧ shrinkDomain ε p = (p.1, ε * heightProfile p.2) := by
  by_cases h : p.1 ∈ angleDisc (17 / 8)
  · obtain ⟨q, h₁, h₂, rfl⟩ := exists_tubePoint_eq hp (by norm_num) h
    exact .inl ⟨q, h₁, by linarith, rfl, shrinkDomain_tubePoint h₁ (by linarith)⟩
  · exact .inr ⟨h, shrinkDomain_of_notMem h⟩

/-- The squeezed height. -/
theorem shrinkDomain_snd {p : (Circle × Circle) × ℝ} (hp : p ∈ thickDomain) :
    (shrinkDomain ε p).2 = ε * heightProfile p.2 := by
  rcases shrinkDomain_cases hp with ⟨q, -, -, rfl, e⟩ | ⟨-, e⟩
  · rw [e]
    rfl
  · rw [e]

/-- Discs about the puncture are nested. -/
theorem angleDisc_mono {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) : angleDisc r ⊆ angleDisc R :=
  image_mono fun _ hv => hv.out.trans (pow_le_pow_left₀ hr h 2)

/-- The squeezed points have radius above `15 / 8`. -/
theorem shrinkDomain_notMem {p : (Circle × Circle) × ℝ} (hp : p ∈ thickDomain) :
    (shrinkDomain ε p).1 ∉ angleDisc (15 / 8) := by
  rcases shrinkDomain_cases hp with ⟨q, h₁, h₂, -, e⟩ | ⟨h, e⟩
  · have hlo := neg_lt_radialProfile h₁
    have hhi := strictMono_radialProfile.monotone h₂
    rw [radialProfile_of_le le_rfl] at hhi
    rw [e, collarShrink, tubePoint_mem_angleDisc (q := (q.1, ⟨radialProfile q.2.re, _⟩))
      (show -2 < radialProfile q.2.re by linarith) (show radialProfile q.2.re < 1 by linarith)
      (by norm_num) (by norm_num)]
    show ¬2 + radialProfile q.2.re ≤ 15 / 8
    linarith
  · rw [e]
    exact fun hm => h (angleDisc_mono (by norm_num) (by norm_num) hm)

/-- The squeezed points are in the thick punctured torus. -/
theorem shrinkDomain_mem {p : (Circle × Circle) × ℝ} (hp : p ∈ thickDomain) :
    shrinkDomain ε p ∈ thickDomain := fun h =>
  shrinkDomain_notMem hp (angleDisc_mono zero_le_one (by norm_num) (angleDisc_one ▸ h))

/-- The squeeze is injective. -/
theorem injOn_shrinkDomain (hε : 0 < ε) : InjOn (shrinkDomain ε) thickDomain := by
  intro p hp p' hp' h
  have hh : p.2 = p'.2 := strictMono_heightProfile.injective (mul_left_cancel₀ hε.ne' (by
    rw [← shrinkDomain_snd hp, ← shrinkDomain_snd hp', h]))
  have hmixed : ∀ {q : Circle × ℂ} {z : Circle × Circle} {y : ℝ}, -1 < q.2.re → q.2.re ≤ 1 / 8 →
      collarShrink ε q = (z, y) → z ∈ angleDisc (17 / 8) := by
    intro q z y h₁ h₂ e
    have hlo := neg_lt_radialProfile h₁
    have hhi := strictMono_radialProfile.monotone h₂
    rw [radialProfile_of_le le_rfl] at hhi
    have h := (tubePoint_mem_angleDisc
      (q := (q.1, ⟨radialProfile q.2.re, ε * heightProfile q.2.im⟩))
      (show -2 < radialProfile q.2.re by linarith) (show radialProfile q.2.re < 1 by linarith)
      (R := 17 / 8) (by norm_num) (by norm_num)).2
      (show 2 + radialProfile q.2.re ≤ 17 / 8 by linarith)
    rw [collarShrink] at e
    rwa [show (tubePoint q.1 _).1 = z from congrArg Prod.fst e] at h
  rcases shrinkDomain_cases hp with ⟨q, h₁, h₂, rfl, e⟩ | ⟨hn, e⟩ <;>
    rcases shrinkDomain_cases hp' with ⟨q', h₁', h₂', rfl, e'⟩ | ⟨hn', e'⟩ <;>
    rw [e, e'] at h
  · have hlo := neg_lt_radialProfile h₁
    have hlo' := neg_lt_radialProfile h₁'
    have hhi := strictMono_radialProfile.monotone h₂
    have hhi' := strictMono_radialProfile.monotone h₂'
    rw [radialProfile_of_le le_rfl] at hhi hhi'
    obtain ⟨a, b⟩ := tubePoint_inj
      (s := ⟨radialProfile q.2.re, ε * heightProfile q.2.im⟩)
      (s' := ⟨radialProfile q'.2.re, ε * heightProfile q'.2.im⟩)
      ⟨show -2 < radialProfile q.2.re by linarith, show radialProfile q.2.re < 1 by linarith⟩
      ⟨show -2 < radialProfile q'.2.re by linarith, show radialProfile q'.2.re < 1 by linarith⟩ h
    rw [show q = q' from Prod.ext a (Complex.ext
      (strictMono_radialProfile.injective (congrArg Complex.re b)) hh)]
  · exact absurd (hmixed h₁ h₂ h) hn'
  · exact absurd (hmixed h₁' h₂' h.symm) hn
  · exact Prod.ext (Prod.ext_iff.1 h).1 hh

/-- The circle of radius two at height zero is fixed. -/
theorem shrinkDomain_of_mem_surfaceBoundary {p : (Circle × Circle) × ℝ}
    (hp : p ∈ surfaceBoundary) : shrinkDomain ε p = p := by
  rw [surfaceBoundary_eq] at hp
  obtain ⟨z, rfl⟩ := hp
  rw [shrinkDomain_tubePoint (q := (z, (0 : ℂ))) (by simp) (by simp), collarShrink]
  simp only [Complex.zero_re, Complex.zero_im, radialProfile_zero, heightProfile_zero, mul_zero]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M}
  {e : (Circle × Circle) × ℝ → M}

open GraphSplitting (coordMap) in
/-- **A shrunk thick surface thickens a surface bounded by the same knot.** -/
theorem IsThickSurface.comp_shrinkDomain (he : IsThickSurface o K e) (hε : 0 < ε) :
    IsThickSurface o K (e ∘ shrinkDomain ε) := by
  set hgt : ℝ → ℝ := fun y => ε * heightProfile y
  have hgs : ContDiff ℝ ∞ hgt := contDiff_const.mul contDiff_heightProfile
  have hgd : ∀ y, 0 < deriv hgt y := fun y => by
    rw [show hgt = fun z => ε * heightProfile z from rfl, deriv_const_mul _
      (contDiff_heightProfile.differentiable (by simp) y)]
    exact mul_pos hε (deriv_heightProfile_pos y)
  have hsq : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      fun q : Circle × ℂ => (q.1, (⟨radialProfile q.2.re, hgt q.2.im⟩ : ℂ)) := by
    have hc : ContDiff ℝ ∞ fun w : ℂ => (⟨radialProfile w.re, hgt w.im⟩ : ℂ) := by
      have h : ContDiff ℝ ∞ fun w : ℂ => Complex.equivRealProdCLM.symm
          (radialProfile w.re, hgt w.im) :=
        Complex.equivRealProdCLM.symm.contDiff.comp
          ((contDiff_radialProfile.comp Complex.reCLM.contDiff).prodMk
            (hgs.comp Complex.imCLM.contDiff))
      have e : (fun w : ℂ => (⟨radialProfile w.re, hgt w.im⟩ : ℂ)) =
          fun w => Complex.equivRealProdCLM.symm (radialProfile w.re, hgt w.im) :=
        funext fun w => by apply Complex.ext <;> simp
      exact e ▸ h
    exact contMDiff_fst.prodMk (hc.contMDiff.comp contMDiff_snd)
  have hrange : ∀ q : Circle × ℂ, -1 < q.2.re → q.2.re < 1 →
      -1 < radialProfile q.2.re ∧ radialProfile q.2.re < 1 := fun q h₁ h₂ => by
    have hhi := strictMono_radialProfile h₂
    rw [radialProfile_of_le (show (1 : ℝ) / 8 ≤ 1 by norm_num)] at hhi
    exact ⟨by linarith [neg_lt_radialProfile h₁], hhi⟩
  have hsm : ∀ p ∈ thickDomain,
      ContMDiffAt (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (e ∘ shrinkDomain ε) p := fun p hp => by
    rcases shrinkDomain_cases (ε := ε) hp with ⟨q, h₁, h₂, rfl, -⟩ | ⟨hn, -⟩
    · have hl := he.isLocalDiffeomorphAt_tubePoint (q := q) ⟨h₁, by linarith⟩
      have hq : hl.localInverse (tubePoint q.1 q.2) = q :=
        hl.localInverse_left_inv hl.localInverse_mem_target
      have hcol : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (e ∘ collarShrink ε) q :=
        (he.isLocalDiffeomorphAt (tubePoint_mem (hrange q h₁ (by linarith)))).contMDiffAt.comp q
          ((he.isLocalDiffeomorphAt_tubePoint (q := (q.1, ⟨radialProfile q.2.re, hgt q.2.im⟩))
            (hrange q h₁ (by linarith))).contMDiffAt.comp q hsq.contMDiffAt)
      have hinv := hl.localInverse_contMDiffAt
      have hO : {x : Circle × ℂ | -1 < x.2.re ∧ x.2.re < 1} ∈ 𝓝 q :=
        ((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage
          (Complex.continuous_re.comp continuous_snd)).mem_nhds ⟨h₁, show q.2.re < 1 by linarith⟩
      refine ((hq.symm ▸ hcol).comp _ hinv).congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse_eventuallyEq_right,
        hinv.continuousAt.preimage_mem_nhds (hq.symm ▸ hO)] with x hx hxO
      show e (shrinkDomain ε x) = e (collarShrink ε (hl.localInverse x))
      rw [← shrinkDomain_tubePoint hxO.1 hxO.2]
      exact congrArg (fun x => e (shrinkDomain ε x)) hx.symm
    · have hm : (p.1, hgt p.2) ∈ thickDomain := fun h =>
        hn (angleDisc_mono zero_le_one (by norm_num) (angleDisc_one ▸ h))
      refine ((he.isLocalDiffeomorphAt hm).contMDiffAt.comp p (contMDiff_fst.prodMk
        (hgs.contMDiff.comp contMDiff_snd)).contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_angleDisc (17 / 8)).isOpen_compl.preimage continuous_fst).mem_nhds
        hn] with x hx
      exact congrArg e (shrinkDomain_of_notMem hx)
  refine ⟨he.injOn.comp (injOn_shrinkDomain hε) fun p hp => shrinkDomain_mem hp,
    fun p hp => (hsm p hp).contMDiffWithinAt,
    fun v hv => ⟨finrank_euclideanSpace_fin, @isPositiveFrame_differential_single _ _ (𝓡 3) M _ _
      (IsManifold.of_le (n := ∞) (by simp)) o ((e ∘ shrinkDomain ε) ∘ thickCoord) v ?_⟩, ?_⟩
  · rcases shrinkDomain_cases (ε := ε) hv with ⟨q, h₁, h₂, hq, -⟩ | ⟨hn, -⟩
    · obtain ⟨θ, hθ⟩ := Circle.exp_surjective q.1
      set u : EuclideanSpace ℝ (Fin 3) := !₂[θ, q.2.re, q.2.im]
      have hu : solidTorusCoord u = q := Prod.ext (by simp [solidTorusCoord, u, hθ])
        (Complex.ext (by simp [solidTorusCoord, u]) (by simp [solidTorusCoord, u]))
      have hur : -1 < u 1 ∧ u 1 < 1 := by
        simp only [u, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact ⟨h₁, by linarith⟩
      set F : Fin 3 → ℝ → ℝ := ![id, radialProfile, hgt]
      have hFs : ∀ l, ContDiff ℝ ∞ (F l) := fun l => by
        fin_cases l
        exacts [contDiff_id, contDiff_radialProfile, hgs]
      have hFd : ∀ l, 0 < deriv (F l) (u l) := fun l => by
        fin_cases l
        · simp [F]
        · exact deriv_radialProfile_pos _
        · exact hgd _
      have hw : -1 < coordMap F u 1 ∧ coordMap F u 1 < 1 := by
        simp only [GraphSplitting.coordMap_apply, F, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact hrange (solidTorusCoord u) hur.1 hur.2
      refine he.preservesOrientationAt_of_tubePoint hur (by rw [hu, hq]) ?_ ?_
      · exact (hsm _ hv).mdifferentiableAt (by simp)
      · refine PreservesOrientationAt.congr
          ((he.isLocalDiffeomorphAt_comp_tubePoint hw).2.comp (f := coordMap F) (x := u)
            (GraphSplitting.preservesOrientationAt_coordMap hFs hFd)
            ((he.isLocalDiffeomorphAt_comp_tubePoint hw).1.mdifferentiableAt (by simp))
            ((GraphSplitting.contDiff_coordMap hFs).contMDiff.mdifferentiableAt (by simp))) ?_
        filter_upwards [((isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).preimage
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous).mem_nhds hur] with x hx
        have hx' := shrinkDomain_tubePoint (ε := ε) (q := solidTorusCoord x) hx.1 hx.2
        simp only [comp_apply]
        rw [hx']
        simp [collarShrink, solidTorusCoord, coordMap, F, hgt]
    · set F : Fin 3 → ℝ → ℝ := ![id, id, hgt]
      have hFs : ∀ l, ContDiff ℝ ∞ (F l) := fun l => by
        fin_cases l
        exacts [contDiff_id, contDiff_id, hgs]
      have hFd : ∀ l, 0 < deriv (F l) (v l) := fun l => by
        fin_cases l
        · simp [F]
        · simp [F]
        · exact hgd _
      have hw : thickCoord (coordMap F v) ∈ thickDomain := fun h =>
        hn (angleDisc_mono zero_le_one (by norm_num) (angleDisc_one ▸ (by
          simpa [thickCoord, coordMap, F] using h)))
      refine PreservesOrientationAt.congr
        ((he.isLocalDiffeomorphAt_comp_thickCoord hw).2.comp (f := coordMap F) (x := v)
          (GraphSplitting.preservesOrientationAt_coordMap hFs hFd)
          ((he.isLocalDiffeomorphAt_comp_thickCoord hw).1.mdifferentiableAt (by simp))
          ((GraphSplitting.contDiff_coordMap hFs).contMDiff.mdifferentiableAt (by simp))) ?_
      filter_upwards [((isClosed_angleDisc (17 / 8)).isOpen_compl.preimage (continuous_fst.comp
        contMDiff_thickCoord.continuous)).mem_nhds hn] with x hx
      simp only [comp_apply]
      rw [shrinkDomain_of_notMem hx]
      simp [thickCoord, coordMap, F, hgt]
  · rw [image_comp, (show shrinkDomain ε '' surfaceBoundary = surfaceBoundary by
      rw [Set.image_congr fun p hp => shrinkDomain_of_mem_surfaceBoundary hp, image_id'])]
    exact he.image_boundary

end Canon.CassonHeegaard

end

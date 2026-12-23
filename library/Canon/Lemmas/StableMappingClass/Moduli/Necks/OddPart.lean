/-
Holomorphic functions on a double cover of a disc.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Necks.Plumbing

/-!
# Even and odd parts of functions on a double cover

A holomorphic function on a double cover of a disc is the sum of an even and an odd function. The
even functions are those of the disc, the odd ones are their multiples of the odd square root.

## Main result

* `StableMappingClass.Moduli.Necks.IsFiniteCover.exists_eq_add_mul`: the decomposition.
-/

open Filter Manifold Metric Set Topology
open scoped ContDiff

noncomputable section

namespace StableMappingClass.Moduli.Necks

variable {X : Type*} {F W g : X → ℂ} {S : Set X} {P : Finset X} {U : Set ℂ}

/-- A holomorphic function that vanishes at the critical values is divisible by their polynomial. -/
private lemma exists_eq_mul_branchProd (hU : IsOpen U) (hF : InjOn F (P : Set X))
    (hP : ∀ x ∈ P, F x ∈ U) {K : ℂ → ℂ} (hK : DifferentiableOn ℂ K U)
    (h0 : ∀ x ∈ P, K (F x) = 0) :
    ∃ B : ℂ → ℂ, DifferentiableOn ℂ B U ∧ ∀ z ∈ U, K z = B z * branchProd F P z := by
  classical
  induction P using Finset.induction_on generalizing K with
  | empty => exact ⟨K, hK, fun z _ => by simp [branchProd]⟩
  | insert x P hx ih =>
    have h1 (z : ℂ) : (z - F x) * dslope K (F x) z = K z := by
      rw [← smul_eq_mul, sub_smul_dslope, h0 x (Finset.mem_insert_self _ _), sub_zero]
    obtain ⟨B, hB, hBK⟩ := ih (hF.mono (by simp)) (fun y hy => hP y (Finset.mem_insert_of_mem hy))
      (K := dslope K (F x)) ((Complex.differentiableOn_dslope
        (hU.mem_nhds (hP x (Finset.mem_insert_self _ _)))).2 hK) fun y hy => by
      refine (mul_eq_zero.1 ((h1 (F y)).trans (h0 y (Finset.mem_insert_of_mem hy)))).resolve_left
        (sub_ne_zero.2 fun h => hx ?_)
      rwa [← hF (by simp [hy]) (by simp) h]
    refine ⟨B, hB, fun z hz => ?_⟩
    rw [← h1, hBK z hz, branchProd, branchProd, Finset.prod_insert hx]
    ring

variable [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- The sum of the values of a holomorphic function on the fibres is holomorphic. -/
private lemma differentiableOn_sum_fibre (hF : IsFiniteCover F S U P 2) (hU : IsOpen U)
    (hUc : Convex ℝ U) (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g S) {a b : ℂ → X}
    (hab : ∀ z ∈ U, S ∩ F ⁻¹' {z} = {a z, b z}) :
    DifferentiableOn ℂ (fun z => g (a z) + g (b z)) U := by
  have hreg (z : ℂ) (hz : z ∈ U) (hzP : z ∉ F '' (P : Set X)) :
      DifferentiableAt ℂ (fun z => g (a z) + g (b z)) z := by
    -- the inverse of `F` near a point of the fibre
    have hinv (x : X) (hx : x ∈ S ∩ F ⁻¹' {z}) (D : Set X) (hD : IsOpen D) (hxD : x ∈ D) :
        ∃ s : ℂ → X, s z = x ∧ DifferentiableAt ℂ (fun z => g (s z)) z ∧
          ∀ᶠ w in 𝓝 z, s w ∈ D ∧ s w ∈ S ∩ F ⁻¹' {w} := by
      obtain ⟨V, hV, hVF⟩ := hF.exists_injOn x hx.1 fun h => hzP ⟨x, h, hx.2⟩
      obtain ⟨V', hV'V, hV', hxV'⟩ := mem_nhds_iff.1 hV
      have hxT : x ∈ V' ∩ (S ∩ D) := ⟨hxV', hx.1, hxD⟩
      obtain ⟨e, he, hes, -, heF⟩ := exists_chart_of_injOn (hV'.inter (hF.isOpen.inter hD))
        (hF.mdifferentiableOn.mono fun y hy => hy.2.1) (hVF.mono fun y hy => hV'V hy.1) ⟨x, hxT⟩
      have hex : e x = z := (heF x).trans hx.2
      have hzt : z ∈ e.target := hex ▸ e.map_source (hes ▸ hxT)
      have hmap (w : ℂ) (hw : w ∈ e.target) : e.symm w ∈ V' ∩ (S ∩ D) := hes ▸ e.map_target hw
      refine ⟨e.symm, hex ▸ e.left_inv (hes ▸ hxT), ?_, ?_⟩
      · have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm z :=
          ((contMDiffOn_symm_of_mem_maximalAtlas he).mdifferentiableOn (by simp)).mdifferentiableAt
            (e.open_target.mem_nhds hzt)
        have h2 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (e.symm z) :=
          hg.mdifferentiableAt (hF.isOpen.mem_nhds (hmap z hzt).2.1)
        exact (h2.comp z h1).differentiableAt
      · filter_upwards [e.open_target.mem_nhds hzt] with w hw
        exact ⟨(hmap w hw).2.2, (hmap w hw).2.1, (heF _).symm.trans (e.right_inv hw)⟩
    obtain ⟨x, y, hxy, hfib⟩ := hF.fibre_eq_pair hU hUc hz hzP
    obtain ⟨D, D', hD, hD', hxD, hyD', hd⟩ := t2_separation hxy
    obtain ⟨s, hs, hsd, hsD⟩ := hinv x (by rw [hfib]; exact mem_insert _ _) D hD hxD
    obtain ⟨s', hs', hsd', hsD'⟩ := hinv y (by rw [hfib]; exact mem_insert_of_mem _ rfl) D' hD' hyD'
    refine (hsd.add hsd').congr_of_eventuallyEq ?_
    filter_upwards [hsD, hsD', hU.mem_nhds hz] with w hw hw' hwU
    have h1 := hw.2
    have h2 := hw'.2
    rw [hab w hwU] at h1 h2
    have h3 : s w ≠ s' w := fun h => disjoint_left.1 hd hw.1 (h ▸ hw'.1)
    rw [Pi.add_apply]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) h3
    · rw [h1, mem_singleton_iff.1 h2]
    · rw [mem_singleton_iff.1 h1, h2, add_comm]
    · exact absurd (h1.trans h2.symm) h3
  intro z hz
  refine DifferentiableAt.differentiableWithinAt ?_
  by_cases hzP : z ∈ F '' (P : Set X)
  swap
  · exact hreg z hz hzP
  obtain ⟨x, hx, rfl⟩ := hzP
  refine (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    ((hF.eventually_regular hU (hF.subset hx)).mono fun z hz => hreg z hz.1 hz.2)
      ?_).differentiableAt
  have hfib := hF.fibre_eq_singleton hU hUc hx
  have h1 : ∀ V ∈ 𝓝 x, ∀ᶠ z in 𝓝 (F x), a z ∈ V ∧ b z ∈ V := fun V hV => by
    obtain ⟨V', hV'V, hV', hxV'⟩ := mem_nhds_iff.1 hV
    obtain ⟨δ, hδ, hδU, hδV⟩ := hF.exists_ball_subset hU hz hV'
      (by rwa [hfib, singleton_subset_iff])
    filter_upwards [ball_mem_nhds _ hδ] with z hz
    have h : {a z, b z} ⊆ V := by
      rw [← hab z (hδU hz)]
      exact fun y hy => hV'V (hδV ⟨hy.1, by rwa [mem_preimage, hy.2]⟩)
    exact ⟨h (mem_insert _ _), h (mem_insert_of_mem _ rfl)⟩
  have h2 : Tendsto a (𝓝 (F x)) (𝓝 x) := fun V hV => (h1 V hV).mono fun z hz => hz.1
  have h3 : Tendsto b (𝓝 (F x)) (𝓝 x) := fun V hV => (h1 V hV).mono fun z hz => hz.2
  have h4 : ContinuousAt g x := (hg.continuousOn x (hF.subset hx)).continuousAt
    (hF.isOpen.mem_nhds (hF.subset hx))
  have h5 : a (F x) = x ∧ b (F x) = x := by
    have h := ((hab _ hz).symm.trans hfib).subset
    exact ⟨h (mem_insert _ _), h (mem_insert_of_mem _ rfl)⟩
  rw [ContinuousAt, h5.1, h5.2]
  exact (h4.tendsto.comp h2).add (h4.tendsto.comp h3)

/-- A holomorphic function on a double cover of a disc is `A + B W`, for holomorphic functions `A`,
`B` on the disc and the odd root `W`. -/
theorem IsFiniteCover.exists_eq_add_mul {m : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hF : IsFiniteCover F S (ball m ρ) P 2) (hW : IsOddRoot F S P (ball m ρ) W)
    (hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) g S) :
    ∃ A B : ℂ → ℂ, DifferentiableOn ℂ A (ball m ρ) ∧ DifferentiableOn ℂ B (ball m ρ) ∧
      ∀ x ∈ S, g x = A (F x) + B (F x) * W x := by
  have hUc := convex_ball m ρ
  have hSU : S ∩ F ⁻¹' ball m ρ = S := inter_eq_left.2 hF.mapsTo
  have hfib (z : ℂ) (hz : z ∈ ball m ρ) : ∃ a b, S ∩ F ⁻¹' {z} = {a, b} := by
    by_cases hzP : z ∈ F '' (P : Set X)
    · obtain ⟨x, hx, rfl⟩ := hzP
      exact ⟨x, x, by rw [hF.fibre_eq_singleton isOpen_ball hUc hx, pair_eq_singleton]⟩
    · obtain ⟨a, b, -, h⟩ := hF.fibre_eq_pair isOpen_ball hUc hz hzP
      exact ⟨a, b, h⟩
  have : Nonempty X := ⟨(hfib m (mem_ball_self hρ)).choose⟩
  choose! a b hab using hfib
  have hmem (z : ℂ) (hz : z ∈ ball m ρ) : (a z ∈ S ∧ F (a z) = z) ∧ b z ∈ S ∧ F (b z) = z := by
    have h1 : a z ∈ S ∩ F ⁻¹' {z} := by rw [hab z hz]; exact mem_insert _ _
    have h2 : b z ∈ S ∩ F ⁻¹' {z} := by rw [hab z hz]; exact mem_insert_of_mem _ rfl
    exact ⟨h1, h2⟩
  have hWd := hW.mdifferentiableOn
  have hWsq := hW.sq_eq
  rw [hSU] at hWd hWsq
  have h0 (x : X) (hx : x ∈ S) (hxP : F x ∈ F '' (P : Set X)) : W x = 0 :=
    (pow_eq_zero_iff two_ne_zero).1 ((hWsq x hx).trans (branchProd_eq_zero_iff.2 hxP))
  -- the two values of the root
  have hneg (z : ℂ) (hz : z ∈ ball m ρ) : W (b z) = -W (a z) ∧ (W (a z) = 0 → a z = b z) := by
    obtain ⟨⟨haS, haz⟩, hbS, hbz⟩ := hmem z hz
    by_cases h : a z = b z
    · have hzP : F (a z) ∈ F '' (P : Set X) := by
        by_contra hzP
        obtain ⟨x, y, hxy, hxy'⟩ := hF.fibre_eq_pair isOpen_ball hUc hz (haz ▸ hzP)
        rw [hab z hz, ← h, pair_eq_singleton] at hxy'
        exact hxy ((hxy'.superset (mem_insert _ _)).trans
          (hxy'.superset (mem_insert_of_mem _ rfl)).symm)
      simp [← h, h0 _ haS hzP]
    · have h1 := hW.eq_neg_of_ne (hSU.symm ▸ haS) (hSU.symm ▸ hbS) (haz.trans hbz.symm) h
      exact ⟨h1, fun h2 => hW.injOn (hSU.symm ▸ haS) (hSU.symm ▸ hbS)
        (Prod.ext (haz.trans hbz.symm) (by simp [h1, h2]))⟩
  have hA := differentiableOn_sum_fibre hF isOpen_ball hUc hg hab
  have hK := differentiableOn_sum_fibre hF isOpen_ball hUc (hg.mul hWd) hab
  obtain ⟨B, hB, hBK⟩ := exists_eq_mul_branchProd isOpen_ball (hF.injOn_critical isOpen_ball hUc)
    (fun x hx => hF.mapsTo (hF.subset hx)) hK fun x hx => by
      have hxU := hF.mapsTo (hF.subset hx)
      obtain ⟨⟨haS, hax⟩, -⟩ := hmem _ hxU
      have h1 : W (a (F x)) = 0 := h0 _ haS (by rw [hax]; exact mem_image_of_mem F hx)
      simp [(hneg _ hxU).1, h1]
  refine ⟨fun z => (g (a z) + g (b z)) / 2, fun z => B z / 2, hA.div_const 2, hB.div_const 2,
    fun x hx => ?_⟩
  have hz := hF.mapsTo hx
  obtain ⟨h1, h2⟩ := hneg _ hz
  have h3 : g (a (F x)) - g (b (F x)) = B (F x) * W (a (F x)) := by
    by_cases h : W (a (F x)) = 0
    · rw [← h2 h, h, sub_self, mul_zero]
    · have h4 := hBK _ hz
      have h5 := hWsq _ (hmem _ hz).1.1
      rw [(hmem _ hz).1.2] at h5
      simp only [Pi.mul_apply, h1, ← h5] at h4
      exact mul_right_cancel₀ h (by linear_combination h4)
  rcases (hab _ hz).subset ⟨hx, rfl⟩ with h | h
  · linear_combination congrArg g h + h3 / 2 - B (F x) / 2 * congrArg W h
  · linear_combination congrArg g h - h3 / 2 - B (F x) / 2 * (congrArg W h + h1)

end StableMappingClass.Moduli.Necks

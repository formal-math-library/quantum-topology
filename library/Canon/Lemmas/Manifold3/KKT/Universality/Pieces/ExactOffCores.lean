/-
Closed one-forms off a link and a point are exact when their meridian periods vanish.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubeComplement
import Canon.Lemmas.Manifold.Propagator.OneForms
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.PuncturePrimitive
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.TubePrimitive

/-!
# Exactness off a link from the periods on meridians

In a three-manifold with finite first homology the meridians generate the periods of closed
one-forms off a link and a point: a form with vanishing periods on the meridians is, up to the
differential of a function, smooth on the whole manifold, hence exact.

## Main results

* `Knot.Tube.exists_primitive_of_loopIntegral_meridian_eq_zero`.
* `Knot.Tube.exists_primitive_complement`: the same without the point.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M]
  [Finite (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- **Closed one-forms off a link and a point with vanishing periods on the meridians are
exact.** -/
theorem exists_primitive_of_loopIntegral_meridian_eq_zero (T : Tube L) {a : M}
    (ha : a ∉ T.closedTube) {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hν : Manifold.IsSmoothFormOn (𝓡 3) ((L.complement : Set M) \ {a}) ν)
    (hd : ∀ x ∈ (L.complement : Set M) \ {a}, Manifold.extDeriv (𝓡 3) ν x = 0)
    (hper : ∀ i, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Manifold.loopIntegral (fun s : ℝ => T i (0, r * Complex.exp (s * Complex.I))) ν = 0) :
    ∃ g : M → ℝ, (∀ x ∈ (L.complement : Set M) \ {a}, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g x) ∧
      ∀ x ∈ (L.complement : Set M) \ {a},
        Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) g) x = ν x := by
  classical
  set X : Set M := (L.complement : Set M) \ {a} with hX
  have hXo : IsOpen X := L.complement.isOpen.sdiff isClosed_singleton
  have hin : ∀ i t (w : ℂ), ‖w‖ ≤ 1 → T i (t, w) ∈ T.closedTube := fun i t w hw =>
    mem_iUnion.2 ⟨i, mem_image_of_mem _ ⟨mem_univ _, by simpa using hw⟩⟩
  have hTU : ∀ i t (w : ℂ), w ≠ 0 → ‖w‖ < 1 → T i (t, w) ∈ X := fun i t w hw hw1 =>
    ⟨T.mem_complement i t hw, fun h => ha (mem_singleton_iff.1 h ▸ hin i t w hw1.le)⟩
  choose f hfs hf0 hfcore using fun i => T.exists_primitive_near_core i (hTU i) hν hd (hper i)
  set W : Set M := T.closedTubeᶜ with hWdef
  have hW : IsOpen W := T.isClosed_closedTube.isOpen_compl
  have hWX : W \ {a} ⊆ X := fun y hy => by
    refine ⟨(L.mem_complement y).2 fun i t he => hy.1 (he ▸ ?_), hy.2⟩
    exact T.core i t ▸ hin i t 0 (by simp)
  obtain ⟨fa, hfas, ⟨C, hCW, hC, hfa0⟩, hfaev⟩ := Manifold.exists_primitive_near_puncture hW ha
    (hν.mono hWX) fun x hx => hd x (hWX hx)
  set F : M → ℝ := fun y => fa y + ∑ i, f i y with hF
  have hFs : ∀ x ∈ X, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ F x := fun x hx =>
    (hfas x hx.2).add (ContMDiffAt.sum fun i _ => hfs i x fun ⟨t, ht⟩ =>
      (L.mem_complement x).1 hx.1 i t ht)
  set ν₁ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
    ν - Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) F) with hν₁
  have hFz : Manifold.IsSmoothFormOn (𝓡 3) X (Manifold.zeroForm (𝓡 3) F) :=
    Manifold.isSmoothFormOn_zeroForm hFs
  have hν₁s : Manifold.IsSmoothFormOn (𝓡 3) X ν₁ := hν.sub (hFz.extDeriv hXo)
  have hν₁d : ∀ x ∈ X, Manifold.extDeriv (𝓡 3) ν₁ x = 0 := fun x hx => by
    rw [hν₁, hν.extDeriv_sub (hFz.extDeriv hXo) hx, hd x hx,
      Manifold.extDeriv_extDeriv_apply hXo hFz hx, sub_zero]
  have hcores : (L.complement : Set M)ᶜ = ⋃ i, range (L i) := by
    ext x
    simp only [mem_compl_iff, SetLike.mem_coe, Knot.Link.mem_complement, mem_iUnion, mem_range,
      not_forall, not_not]
  set K : Set M := Xᶜ with hK
  have hsplit : ∀ k ∈ K, (∃ i t, L i t = k) ∨ k = a := fun k hk => by
    by_cases hka : k = a
    · exact Or.inr hka
    · left
      have : k ∈ (L.complement : Set M)ᶜ := fun h => hk ⟨h, hka⟩
      rw [hcores] at this
      obtain ⟨i, hi⟩ := mem_iUnion.1 this
      exact ⟨i, hi⟩
  have hdense : ∀ k ∈ K, k ∈ closure Kᶜ := fun k hk => by
    rw [hK, compl_compl]
    rcases hsplit k hk with ⟨i, t, rfl⟩ | hka
    · have h : Tendsto (fun u : ℝ => T i (t, ((u : ℂ)))) (𝓝[Ioo 0 1] 0) (𝓝 (L i t)) := by
        rw [← T.core i t]
        have hc : Continuous fun u : ℝ => T i (t, ((u : ℂ))) :=
          (T.continuous i).comp (continuous_const.prodMk Complex.continuous_ofReal)
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_Ioo zero_ne_one]; exact left_mem_Icc.2 zero_le_one)
      refine mem_closure_of_tendsto h ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hTU i t _ (by simpa using hu.1.ne') (by simp [abs_of_pos hu.1, hu.2])
    · rw [hka]
      have hWn : W ∈ 𝓝 a := hW.mem_nhds ha
      set φ := extChartAt (𝓡 3) a
      have hd0 : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by simp
      have h : Tendsto (fun u : ℝ => φ.symm (φ a + u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))
          (𝓝[Ioi 0] 0) (𝓝 a) := by
        have hc : ContinuousAt φ.symm (φ a) := continuousAt_extChartAt_symm a
        have hl : Tendsto (fun u : ℝ => φ a + u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
            (𝓝[Ioi 0] 0) (𝓝 (φ a)) := by
          have hcl : Continuous fun u : ℝ =>
              φ a + u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by fun_prop
          simpa using (hcl.tendsto 0).mono_left nhdsWithin_le_nhds
        have := hc.tendsto.comp hl
        rwa [φ.left_inv (mem_extChartAt_source a)] at this
      refine mem_closure_of_tendsto h ?_
      have htar : ∀ᶠ u : ℝ in 𝓝[Ioi 0] 0,
          φ a + u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ φ.target := by
        have hcl : Continuous fun u : ℝ =>
            φ a + u • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by fun_prop
        exact nhdsWithin_le_nhds (hcl.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_target a).mem_nhds (by simp [φ])))
      filter_upwards [h.eventually hWn, htar, self_mem_nhdsWithin] with u hu hut hu0
      refine hWX ⟨hu, fun he => ?_⟩
      have := congrArg φ (mem_singleton_iff.1 he)
      rw [φ.right_inv hut, add_eq_left, smul_eq_zero] at this
      exact this.elim (ne_of_gt hu0) hd0
  have hsum : ∀ y, y ∉ C → ∀ i, (∀ j, j ≠ i → f j y = 0) → F y = f i y := fun y hyC i h => by
    simp only [hF, hfa0 y hyC, zero_add]
    exact Finset.sum_eq_single i (fun j _ hj => h j hj) (by simp)
  have hloc : ∀ k ∈ K ∩ univ, ∃ (V : Set M) (g : M → ℝ), IsOpen V ∧ k ∈ V ∧
      (∀ y ∈ V, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) ∧
      ∀ y ∈ V \ K, Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) g) y = ν₁ y := by
    rintro k ⟨hk, -⟩
    rcases hsplit k hk with ⟨i, t, rfl⟩ | hka
    · obtain ⟨V, g, hVo, hkV, hVT, hg, hgd⟩ := hfcore i t
      refine ⟨V, g, hVo, hkV, hg, fun y hy => ?_⟩
      have hyX : y ∈ X := not_not.1 hy.2
      rw [hgd y ⟨hy.1, fun ⟨s, hs⟩ => (L.mem_complement y).1 hyX.1 i s hs⟩]
      have hev : ∀ᶠ z in 𝓝 y,
          Manifold.zeroForm (𝓡 3) F z = Manifold.zeroForm (𝓡 3) (f i) z := by
        filter_upwards [hVo.mem_nhds hy.1] with z hz
        obtain ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := hVT hz
        have hw' : ‖w‖ ≤ 1 := le_of_lt (by simpa using hw)
        simp only [Manifold.zeroForm]
        rw [hsum _ (fun h => hCW h (hin i s w hw')) i fun j hj => hf0 j _ ?_]
        rintro ⟨⟨s', w'⟩, -, he⟩
        exact hj (T.injective he).1
      show _ = ν y - Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) F) y
      rw [Manifold.extDeriv_congr_of_eventuallyEq hev]
    · rw [hka]
      obtain ⟨V, hV, hVo, haV⟩ := eventually_nhds_iff.1 (hfaev.and (hW.eventually_mem ha))
      refine ⟨V, fun _ => 0, hVo, haV, fun y _ => contMDiffAt_const, fun y hy => ?_⟩
      have hya : y ≠ a := (not_not.1 hy.2 : y ∈ X).2
      have hev : ∀ᶠ z in 𝓝 y,
          Manifold.zeroForm (𝓡 3) F z = Manifold.zeroForm (𝓡 3) fa z := by
        filter_upwards [hVo.mem_nhds hy.1] with z hz
        have hz0 : ∀ i, f i z = 0 := fun i => hf0 i z fun h => (hV z hz).2 (by
          obtain ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := h
          exact hin i s w (le_trans (by simpa using hw) (by norm_num)))
        simp [Manifold.zeroForm, hF, hz0]
      show Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) fun _ : M => (0 : ℝ)) y =
        ν y - Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) F) y
      rw [Manifold.extDeriv_congr_of_eventuallyEq hev, (hV y hy.1).1 hya, sub_self]
      exact congrFun (Manifold.extDeriv_constOfIsEmpty_const (0 : ℝ)) y
  obtain ⟨ν', hν's, hν'd, hν'eq⟩ := Manifold.exists_extend_across isOpen_univ
    (hK ▸ hXo.isClosed_compl) hdense
    (hν₁s.mono fun y hy => not_not.1 hy.2) (fun y hy => hν₁d y (not_not.1 hy.2)) hloc
  obtain ⟨G, hG, hGd⟩ := Manifold.exists_extDeriv_eq_of_finite_homology hν's.isSmoothForm
    (funext fun x => hν'd x (mem_univ x))
  refine ⟨fun x => G x ![] + F x, fun x hx => ((hG.isSmoothFormOn univ).contMDiffAt_apply
    isOpen_univ (mem_univ x)).add (hFs x hx), fun x hx => ?_⟩
  have he : Manifold.zeroForm (𝓡 3) (fun x => G x ![] + F x) =
      G + Manifold.zeroForm (𝓡 3) F := by
    funext y
    refine ContinuousAlternatingMap.ext fun v => ?_
    show G y ![] + F y = G y v + F y
    rw [Subsingleton.elim v ![]]
  rw [he, (hG.isSmoothFormOn X).extDeriv_add hFz hx, hGd, hν'eq x ⟨mem_univ x, not_not.2 hx⟩]
  simp [hν₁]

/-- **Closed one-forms off a link with vanishing periods on the meridians are exact**, by a
function vanishing at a given point. -/
theorem exists_primitive_complement (T : Tube L) {a : M} (ha : a ∉ T.closedTube)
    {ν : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hν : Manifold.IsSmoothFormOn (𝓡 3) (L.complement : Set M) ν)
    (hd : ∀ x ∈ (L.complement : Set M), Manifold.extDeriv (𝓡 3) ν x = 0)
    (hper : ∀ i, ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Manifold.loopIntegral (fun s : ℝ => T i (0, r * Complex.exp (s * Complex.I))) ν = 0) :
    ∃ g : M → ℝ, g a = 0 ∧ (∀ x ∈ (L.complement : Set M), ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g x) ∧
      ∀ x ∈ (L.complement : Set M),
        Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) g) x = ν x := by
  classical
  set X : Set M := (L.complement : Set M) \ {a} with hX
  obtain ⟨g₁, hg₁, hg₁d⟩ := T.exists_primitive_of_loopIntegral_meridian_eq_zero ha
    (hν.mono sdiff_subset) (fun x hx => hd x hx.1) hper
  set φ := extChartAt (𝓡 3) a
  have haL : a ∈ (L.complement : Set M) := (L.mem_complement a).2 fun i t h => ha
    (mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, by simp⟩, (T.core i t).trans h⟩)
  obtain ⟨ρ, hρ, hρt⟩ := Metric.isOpen_iff.1
    ((continuousOn_extChartAt_symm a).isOpen_inter_preimage (isOpen_extChartAt_target a)
      L.complement.isOpen) (φ a)
    ⟨mem_extChartAt_target a, by simpa [φ] using haL⟩
  set V : Set M := φ.symm '' ball (φ a) ρ
  have hVo : IsOpen V := by
    show IsOpen (φ.symm '' ball (φ a) ρ)
    rw [φ.symm_image_eq_source_inter_preimage fun y hy => (hρt hy).1]
    exact (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) isOpen_ball
  have hVc : V ⊆ (L.complement : Set M) := fun x ⟨y, hy, hyx⟩ => hyx ▸ (hρt hy).2
  have haV : a ∈ V := ⟨φ a, mem_ball_self hρ, φ.left_inv (mem_extChartAt_source a)⟩
  obtain ⟨g₂, hg₂, hg₂d⟩ := Manifold.exists_primitive_of_starConvex isOpen_ball
    (fun y hy => (hρt hy).1) ((convex_ball (φ a) ρ).starConvex (mem_ball_self hρ))
    (hν.mono hVc) fun x hx => hd x (hVc hx)
  have hWp : IsPreconnected (V \ {a}) := by
    have he : V \ {a} =
        φ.symm '' (ball (φ a) ρ \ {y | ∃ r : ℝ, y = φ a + r • (0 : EuclideanSpace ℝ (Fin 3))}) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hya⟩
        refine ⟨y, ⟨hy, fun ⟨r, h⟩ => hya ?_⟩, rfl⟩
        rw [h, smul_zero, add_zero, mem_singleton_iff, φ.left_inv (mem_extChartAt_source a)]
      · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hy, fun h => hne ⟨0, ?_⟩⟩
        rw [smul_zero, add_zero, ← φ.right_inv (hρt hy).1, mem_singleton_iff.1 h]
    rw [he]
    exact (Manifold.isPreconnected_ball_sdiff_line (φ a) 0 hρ).image _
      ((continuousOn_extChartAt_symm a).mono fun y hy => (hρt hy.1).1)
  have hWo : IsOpen (V \ {a}) := hVo.sdiff isClosed_singleton
  have hWX : V \ {a} ⊆ X := fun x hx => ⟨hVc hx.1, hx.2⟩
  have hz₁ := (Manifold.isSmoothFormOn_zeroForm hg₁).mono hWX
  have hz₂ := (Manifold.isSmoothFormOn_zeroForm hg₂).mono (sdiff_subset (s := V) (t := {a}))
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x ∈ V \ {a}, g₁ x = g₂ x + C := by
    rcases (V \ {a}).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · exact ⟨0, fun x hx => by simp [he] at hx⟩
    · refine ⟨g₁ x₀ - g₂ x₀, fun x hx => ?_⟩
      have he := (hz₁.sub hz₂).eq_of_isPreconnected hWo hWp (fun y hy => by
        rw [hz₁.extDeriv_sub hz₂ hy, hg₁d y (hWX hy), hg₂d y hy.1, sub_self]) hx hx₀
      simp [Manifold.zeroForm] at he
      linarith
  set K := g₂ a + C with hK
  set g : M → ℝ := fun x => if x = a then 0 else g₁ x - K with hg
  have hgV : ∀ x ∈ V, g x = g₂ x + (C - K) := fun x hx => by
    by_cases h : x = a
    · simp [hg, h, hK]
    · simp [hg, h, hC x ⟨hx, h⟩]
      ring
  have hshift : ∀ {W : Set M} {f : M → ℝ} {c : ℝ}, IsOpen W →
      (∀ y ∈ W, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ f y) → (∀ y ∈ W, g y = f y + c) → ∀ x ∈ W,
      ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g x ∧ Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) g) x =
        Manifold.extDeriv (𝓡 3) (Manifold.zeroForm (𝓡 3) f) x := by
    intro W f c hW hf he x hx
    have hev : g =ᶠ[𝓝 x] fun y => f y + c := eventually_of_mem (hW.mem_nhds hx) he
    have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g x :=
      ((hf x hx).add contMDiffAt_const).congr_of_eventuallyEq hev
    refine ⟨hs, ContinuousAlternatingMap.ext fun v => ?_⟩
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl,
      Manifold.extDeriv_zeroForm_apply hs, Manifold.extDeriv_zeroForm_apply (hf x hx),
      hev.mfderiv_eq]
    refine (congrArg (fun L => L (v 0)) ((((hf x hx).mdifferentiableAt (by simp)).hasMFDerivAt.add
      (hasMFDerivAt_const c x)).mfderiv : mfderiv (𝓡 3) 𝓘(ℝ) (fun y => f y + c) x = _)).trans ?_
    exact add_zero _
  refine ⟨g, if_pos rfl, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : x = a
    · exact (hshift hVo hg₂ hgV x (by rw [h]; exact haV)).1
    · exact (hshift (f := g₁) (c := -K) (L.complement.isOpen.sdiff isClosed_singleton) hg₁
        (fun y hy => by simp [hg, show y ≠ a from hy.2, sub_eq_add_neg]) x ⟨hx, h⟩).1
  · by_cases h : x = a
    · rw [(hshift hVo hg₂ hgV x (by rw [h]; exact haV)).2, hg₂d x (by rw [h]; exact haV)]
    · rw [(hshift (f := g₁) (c := -K) (L.complement.isOpen.sdiff isClosed_singleton) hg₁
        (fun y hy => by simp [hg, show y ≠ a from hy.2, sub_eq_add_neg]) x ⟨hx, h⟩).2,
        hg₁d x ⟨hx, h⟩]

end Knot.Tube

end

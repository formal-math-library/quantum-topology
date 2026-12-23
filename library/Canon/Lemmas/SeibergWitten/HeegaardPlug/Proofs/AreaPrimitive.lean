/-
Exact area forms on the surface of an admissible Heegaard diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Area.Crossing

/-!
# Exact area forms on a Heegaard surface

If there is no area form of the kind wanted, the theorem of Hahn and Banach gives a functional on
the two-forms that vanishes on the differentials of the one-forms without periods. It has a
multiplicity in every region, and these make a periodic domain without a negative multiplicity.

* `SeibergWitten.HeegaardPlug.exists_isAreaPrimitive`: on an admissible diagram this area form
  exists.
-/

open Filter Set Topology Metric FloerAnalysis.CPT HeegaardFloer Complex Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {c : OpenPartialHomeomorph S ℂ}

/-- On an admissible diagram there is a one-form without periods whose differential is positive off
a disc about the base point. -/
theorem exists_isPrimitive_pos [CompactSpace S] {d : ℕ} {α β : Fin d → Circle → S}
    (hα : CurveFamily.IsCurveFamily α) (hβ : CurveFamily.IsCurveFamily β)
    (hαβ : CurveFamily.Crosses α β)
    (hαs : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => α k (Circle.exp θ))
    (hβs : ∀ k, ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => β k (Circle.exp θ))
    (h : IsAdmissibleDiagram univ α β {c.symm 0})
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    (hd : Disjoint (circleSet α ∪ circleSet β) (c.symm '' closedBall 0 2)) :
    ∃ t lam, IsPrimitive (range α ∪ range β) c t lam ∧
      ∀ p ∉ c.symm '' ball 0 (3 / 2), 0 < curl lam p := by
  by_contra! hno
  have hΓ : ∀ γ ∈ range α ∪ range β,
      ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => γ (Circle.exp θ) := by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact hα.contMDiff k
    · exact hβ.contMDiff k
  have hC : IsClosed (circleSet α ∪ circleSet β) :=
    (isClosed_iUnion_of_finite hα.isClosed_range).union
      (isClosed_iUnion_of_finite hβ.isClosed_range)
  have hball : ∀ {r : ℝ}, ball 0 r ⊆ c.target → IsOpen (c.symm '' ball 0 r) := fun h =>
    c.symm.isOpen_image_of_subset_source isOpen_ball h
  have hK : IsCompact (c.symm '' ball 0 (3 / 2))ᶜ := (hball ((ball_subset_closedBall.trans
    (closedBall_subset_closedBall (by norm_num))).trans hct)).isClosed_compl.isCompact
  have hD : IsClosed (c.symm '' closedBall 0 2) :=
    ((isCompact_closedBall _ _).image_of_continuousOn (c.continuousOn_symm.mono hct)).isClosed
  -- the functional
  obtain ⟨L, hL, hLpos⟩ := exists_functional hK (W := exactForms hΓ c)
    (by rintro _ ⟨t, lam, h, rfl⟩; exact isSmoothDensity_curl h.isSmoothForm)
    (by rintro _ ⟨t, lam, h, rfl⟩; exact hno t lam h)
  replace hL : ∀ t lam, IsPrimitive (range α ∪ range β) c t lam → L (curl lam) = 0 :=
    fun t lam h => hL _ ⟨t, lam, h, rfl⟩
  obtain ⟨J, hJ0, hJ⟩ := exists_integral (S := S)
  -- it vanishes near the disc
  obtain ⟨R, hR, hRt⟩ : ∃ R, 2 < R ∧
      closedBall 0 R ⊆ c.target ∩ c.symm ⁻¹' (circleSet α ∪ circleSet β)ᶜ := by
    obtain ⟨δ, hδ, h1⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_cthickening_subset_open
      (c.symm.isOpen_inter_preimage hC.isOpen_compl)
      fun w hw => ⟨hct hw, fun h => disjoint_left.1 hd h ⟨w, hw, rfl⟩⟩
    rw [cthickening_closedBall hδ.le zero_le_two] at h1
    exact ⟨δ + 2, by linarith, h1⟩
  have hRd : ∀ q ∈ circleSet α ∪ circleSet β, q ∉ c.symm '' closedBall 0 R := by
    rintro _ hq ⟨w, hw, rfl⟩
    exact (hRt hw).2 hq
  obtain ⟨lam, h1, h2, h3⟩ := exists_isPrimitive hc hR (fun w hw => (hRt hw).1) hΓ (by
    rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact disjoint_left.2 fun q hq => hRd q (.inl (mem_iUnion.2 ⟨k, hq⟩))
    · exact disjoint_left.2 fun q hq => hRd q (.inr (mem_iUnion.2 ⟨k, hq⟩)))
  have hL0 : IsMultiple L J (c.symm '' ball 0 R) 0 := by
    refine isMultiple_zero hLpos hK (isSmoothDensity_curl h1.isSmoothForm) (fun p hp => h2 p hp) ?_
      (hL _ _ h1)
    rintro _ hp ⟨w, hw, rfl⟩
    exact h3 w (not_lt.1 fun h => hp ⟨w, mem_ball_zero_iff.2 h, rfl⟩) (mem_ball_zero_iff.1 hw)
  have hRo : IsOpen (c.symm '' ball 0 R) :=
    hball fun w hw => (hRt (ball_subset_closedBall hw)).1
  -- the multiplicities
  have hm : ∀ q ∉ circleSet α ∪ circleSet β, ∃ r, ∃ N ∈ 𝓝 q, IsMultiple L J N r := by
    intro q hq
    by_cases hqR : q ∈ c.symm '' ball 0 R
    · exact ⟨0, _, hRo.mem_nhds hqR, hL0⟩
    · have hq2 : q ∉ c.symm '' closedBall 0 2 := fun ⟨w, hw, h⟩ =>
        hqR ⟨w, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt hR), h⟩
      refine exists_isMultiple_nhds hΓ hL hJ0 hJ
        (inter_mem (hC.isOpen_compl.mem_nhds hq) (hD.isOpen_compl.mem_nhds hq2))
        (disjoint_left.2 fun x hx => hx.2) ?_
      rintro _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
      · exact disjoint_left.2 fun x hx hxk => hx.1 (.inl (mem_iUnion.2 ⟨k, hxk⟩))
      · exact disjoint_left.2 fun x hx hxk => hx.1 (.inr (mem_iUnion.2 ⟨k, hxk⟩))
  choose! m hm using hm
  have hbal := fun q (hq : q ∈ circleSet α ∪ circleSet β) =>
    exists_balanced_nhds hα hβ hαβ hαs hβs hL hJ0 hJ hq
      (hD.isOpen_compl.mem_nhds (disjoint_left.1 hd hq)) hm
  have hz : c.symm 0 ∈ c.symm '' ball 0 R := ⟨0, mem_ball_self (by linarith), rfl⟩
  have hz' : c.symm 0 ∉ circleSet α ∪ circleSet β := fun h =>
    hRd _ h (image_mono ball_subset_closedBall hz)
  have hm0 : ∀ q ∉ circleSet α ∪ circleSet β, m q = 0 := by
    intro q hq
    refine eq_zero_of_isAdmissibleDiagram hα hβ hαβ h (fun q hq => ⟨?_, ?_⟩) ?_
      (fun q hq => (hbal q (.inl hq.1)).1 hq) hq
    · obtain ⟨N, hN, hmN⟩ := hm q hq
      obtain ⟨k, hk, hk0, hkq, K, hK, hKN, hkK⟩ := exists_bump_density hN
      have e1 := nonneg_of_forall_pos hLpos hk fun p _ => hk0 p
      rw [hmN k hk K hK hKN hkK] at e1
      exact nonneg_of_mul_nonneg_left e1 (hJ k hk hk0 ⟨q, hkq.ne'⟩)
    · obtain ⟨N, hN, hmN⟩ := hm q hq
      filter_upwards [hC.isOpen_compl.mem_nhds hq, eventually_mem_nhds_iff.2 hN] with x hx hxN
      obtain ⟨N', hN', hmN'⟩ := hm x hx
      exact hmN'.eq hJ hmN hN' hxN
    · obtain ⟨N, hN, hmN⟩ := hm _ hz'
      exact hmN.eq hJ hL0 hN (hRo.mem_nhds hz)
  obtain ⟨p, hp⟩ := exists_forall_ne_zero fun k hk hk0 => hLpos k hk fun q _ => hk0 q
  by_cases hpC : p ∈ circleSet α ∪ circleSet β
  · obtain ⟨k, hk, hk0, hkp, hLk⟩ := (hbal p hpC).2 hm0
    exact hp k hk hk0 hkp hLk
  · obtain ⟨N, hN, hmN⟩ := hm p hpC
    obtain ⟨k, hk, hk0, hkp, K, hK, hKN, hkK⟩ := exists_bump_density hN
    refine hp k hk hk0 hkp ?_
    rw [hmN k hk K hK hKN hkK, hm0 p hpC, zero_mul]

/-- **Exact area forms.** On an admissible diagram there is an exact area form off a disc about the
base point with a primitive that has no periods along the curves. -/
theorem exists_isAreaPrimitive {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M} {a b : Fin (g + 1 - 1) → Circle → S}
    {z : S} {ι : S → M}
    (hD : IsComplexHeegaardDiagram o g 1 H₁ H₂ (fun i => ι ∘ a i) (fun i => ι ∘ b i)
      (fun _ => ι z) ι)
    (hA : Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) (fun i => ι ∘ a i) (fun i => ι ∘ b i) {ι z})
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hz : c.symm 0 = z)
    (hct : closedBall 0 2 ⊆ c.target)
    (hca : ∀ i, Disjoint (range (a i)) (c.symm '' closedBall 0 2))
    (hcb : ∀ i, Disjoint (range (b i)) (c.symm '' closedBall 0 2)) :
    ∃ μ, IsAreaPrimitive a b c μ := by
  have hS := hD.complexStructure
  have : CompactSpace S := (hS.isHeegaardSplitting.isOfType_inter.of_homeomorph
    ((hS.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hS.range_eq)).symm)).compactSpace
  obtain ⟨ha, hb, hab⟩ := DiagramClasses.isCurveFamily_and_crosses hD fun _ _ => ⟨rfl, rfl⟩
  rw [← hS.range_eq, ← image_univ, ← image_singleton, ← hz] at hA
  obtain ⟨t, lam, h, hpos⟩ := exists_isPrimitive_pos ha hb hab
    (fun k => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hS.isEmbedding
      hS.contMDiff hS.injective_mfderiv (fun _ => rfl) (hD.lower_isSmoothEmbedding k)).1)
    (fun k => (SmoothEmbedding.contMDiff_and_deriv_ne_zero_of_isSmoothEmbedding_comp hS.isEmbedding
      hS.contMDiff hS.injective_mfderiv (fun _ => rfl) (hD.upper_isSmoothEmbedding k)).1)
    (FloerAnalysis.Diag.isAdmissibleDiagram_of_image hS.isEmbedding hA) hc hct
    (disjoint_union_left.2 ⟨disjoint_iUnion_left.2 hca, disjoint_iUnion_left.2 hcb⟩)
  exact ⟨_, h.isAreaPrimitive hc hct hpos⟩

end SeibergWitten.HeegaardPlug

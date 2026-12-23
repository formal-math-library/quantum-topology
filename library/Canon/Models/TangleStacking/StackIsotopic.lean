import Canon.Models.TangleStacking.SignPieces

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

variable {Lab : Type w}

/-- Between two annuli with the same image, of two stackings of reparametrised factors, no
angle lift of the reparametrisation turns backwards along the level loop `s = 0`. -/
theorem stackDegreeSign : StackDegreeSign Lab := by
  intro A₁ A₂ A B₁ B₂ B h₁ h₂ h h' j j' ρ hρ Θ hΘ hdeg
  have hside := stack_side_zero h₁ h₂ h h' hρ
  have hanti := level_lift_strictAnti ρ hside Θ hΘ hdeg
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, (A.toFun (.inr (j, z₀, 0))).2.2 ≠ 1 / 2 := by
    by_contra hall
    push Not at hall
    refine not_injective_circle_real (g := fun z => (A.toFun (.inr (j, z, 0))).1)
      (continuous_fst.comp (A.toFun.continuous.comp (continuous_inr.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))))) ?_
    intro u v huv
    have e : A.toFun (.inr (j, u, 0)) = A.toFun (.inr (j, v, 0)) := by
      refine Prod.ext huv (Prod.ext ?_ ?_)
      · rw [snd_eq_zero_of_seam h _ (hall u), snd_eq_zero_of_seam h _ (hall v)]
      · rw [hall u, hall v]
    have := A.isEmbedding.injective e
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, and_true] at this
    exact this
  have hy : (A.toFun (.inr (j, z₀, 0))).2.2 ∈ Ioo 0 1 := by
    rcases A.mem_Ioo (.inr (j, z₀, 0)) with hh | ⟨b, e, s, hh⟩
    · exact hh
    · cases hh
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective z₀
  have hq : (A.toFun ∘ fun u : I => Sum.inr (j, Circle.exp
      ((⟨fun u : I => θ₀ + (u : ℝ), by fun_prop⟩ : C(I, ℝ)) u),
      (ContinuousMap.const I (0 : I)) u), A.label (.inr j)) ∈ ⋃ c, A.flagsOf c :=
    mem_iUnion.2 ⟨.inr j, _, ⟨_, _, fun u u' (huu : (u : ℝ) ≤ u') =>
      show θ₀ + (u : ℝ) ≤ θ₀ + (u' : ℝ) by linarith, monotone_const,
      rfl⟩, rfl⟩
  rw [isStacking_iff] at h h'
  obtain ⟨n, u, hu, hu0, hu1, hpc⟩ := h.2 _ hq
  obtain ⟨i, hi0, hi1⟩ : ∃ i : Fin (n + 1), u i.castSucc = 0 ∧ 0 < (u i.succ : ℝ) := by
    by_contra hne
    push Not at hne
    have hall : ∀ k : Fin (n + 2), u k = 0 := by
      intro k
      induction k using Fin.induction with
      | zero => exact hu0
      | succ i ih => exact Subtype.ext (le_antisymm (hne i ih) (u i.succ).2.1)
    have := congrArg Subtype.val ((hall (Fin.last _)).symm.trans hu1)
    simp at this
  set a : ℝ := (u i.succ : ℝ) with hadef
  have hmem : ∀ v : I, ((1 - (v : ℝ)) * (u i.castSucc : ℝ) + (v : ℝ) * (u i.succ : ℝ)) =
      a * v := by
    intro v
    rw [hi0, Set.Icc.coe_zero, mul_zero, zero_add, mul_comm]
  have hIcc : ∀ v : I, a * v ∈ Icc (0 : ℝ) 1 := fun v =>
    ⟨mul_nonneg (u i.succ).2.1 v.2.1, mul_le_one₀ (u i.succ).2.2 v.2.1 v.2.2⟩
  have hpiece : ∀ v : I, (A.toFun ∘ fun u : I => Sum.inr (j, Circle.exp
      ((⟨fun u : I => θ₀ + (u : ℝ), by fun_prop⟩ : C(I, ℝ)) u),
      (ContinuousMap.const I (0 : I)) u)) (projIcc 0 1 zero_le_one
        ((1 - (v : ℝ)) * (u i.castSucc : ℝ) + (v : ℝ) * (u i.succ : ℝ))) =
      A.toFun (.inr (j, Circle.exp (θ₀ + a * v), 0)) := by
    intro v
    rw [hmem v]
    show A.toFun (.inr (j, Circle.exp (θ₀ + (projIcc 0 1 zero_le_one (a * v) : ℝ)), 0)) = _
    rw [coe_projIcc_of_mem (hIcc v)]
  rcases hpc i with ⟨qq, hqq, hqe⟩ | ⟨qq, hqq, hqe⟩
  · obtain ⟨c₁, γ₁, hγ₁, rfl⟩ := mem_iUnion.1 hqq
    have hP : ∀ v : I, lowSq (A₁.toFun (γ₁ v)) =
        A.toFun (.inr (j, Circle.exp (θ₀ + a * v), 0)) := by
      intro v
      have := congrFun (congrArg Prod.fst hqe) v
      simp only [flagMap, Function.comp_apply] at this
      rw [this]
      exact hpiece v
    have hz := hP 0
    simp only [Set.Icc.coe_zero, mul_zero, add_zero] at hz
    have hh := A₁.mem_Icc (γ₁ 0)
    have hx : (A₁.toFun (γ₁ 0)).2.2 ∈ Ioo 0 1 := by
      rw [← hz] at hy hz₀
      simp only [lowSq] at hy hz₀
      refine ⟨by linarith [hy.1], lt_of_le_of_ne hh.2 fun e => hz₀ ?_⟩
      rw [e]
    exact factor_sign_contra h h' contDiff_lowSq.continuous lowSq_injective
      subset_union_left subset_union_left h₁ hρ hΘ hanti hi1 hγ₁ hP hx
  · obtain ⟨c₂, γ₂, hγ₂, rfl⟩ := mem_iUnion.1 hqq
    have hP : ∀ v : I, upSq (A₂.toFun (γ₂ v)) =
        A.toFun (.inr (j, Circle.exp (θ₀ + a * v), 0)) := by
      intro v
      have := congrFun (congrArg Prod.fst hqe) v
      simp only [flagMap, Function.comp_apply] at this
      rw [this]
      exact hpiece v
    have hz := hP 0
    simp only [Set.Icc.coe_zero, mul_zero, add_zero] at hz
    have hh := A₂.mem_Icc (γ₂ 0)
    have hx : (A₂.toFun (γ₂ 0)).2.2 ∈ Ioo 0 1 := by
      rw [← hz] at hy hz₀
      simp only [upSq] at hy hz₀
      refine ⟨lt_of_le_of_ne hh.1 fun e => hz₀ ?_, by linarith [hy.2]⟩
      rw [← e]
      norm_num
    exact factor_sign_contra h h' contDiff_upSq.continuous upSq_injective
      subset_union_right subset_union_right h₂ hρ hΘ hanti hi1 hγ₂ hP hx

/-- The annulus clause for stackings of reparametrised factors. -/
theorem stackAnnulusClause : StackAnnulusClause Lab :=
  stackAnnulusClause_of_degree (stackDegreeClause_of_sign stackDegreeSign)

/-- **Stacking respects isotopy**: if `T₁ ~ T₁'`, `T₂ ~ T₂'`, `T` is a stacking of `T₁` and `T₂`
and `T'` one of `T₁'` and `T₂'` (with the ends of their factors), then `T ~ T'`. -/
theorem IsStacking.isotopic_of_isotopic {T₁ T₁' T₂ T₂' T T' : RibbonTangle Lab}
    (h₁ : T₁.Isotopic T₁') (h₂ : T₂.Isotopic T₂')
    (hs : T.source = T₁.source) (ht : T.target = T₂.target)
    (hs' : T'.source = T₁'.source) (ht' : T'.target = T₂'.target)
    (h : T₁.IsStacking T₂ T) (h' : T₁'.IsStacking T₂' T') : T.Isotopic T' :=
  IsStacking.isotopic_of_isotopic_of_clause stackAnnulusClause h₁ h₂ hs ht hs' ht' h h'

end TangleStacking

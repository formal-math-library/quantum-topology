import Canon.Models.TangleStacking.SideEdge

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A flag of `X`, moved by `m`, that is a flag of `T` and starts on the far circle `s = 1` of the
annulus `j` of `T` runs along that circle: it is `u ↦ T (j, exp (θ u), 1)` with `θ` monotone. -/
theorem far_path_of_flag {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c) {j : Fin T.annuli} {z₀ : Circle}
    {c : Fin X.bands ⊕ Fin X.annuli}
    {α : I → (Fin X.bands × I × I) ⊕ (Fin X.annuli × Circle × I)} (hα : α ∈ forwardPaths c)
    (hstart : T.toFun (.inr (j, z₀, 1)) = m (X.toFun (α 0))) :
    ∃ θ : C(I, ℝ), Monotone θ ∧ Circle.exp (θ 0) = z₀ ∧
      ∀ u, T.toFun (.inr (j, Circle.exp (θ u), 1)) = m (X.toFun (α u)) := by
  have hq : flagMap m (X.toFun ∘ α, X.label c) ∈ ⋃ c, T.flagsOf c :=
    hsub ⟨_, mem_iUnion.2 ⟨c, α, hα, rfl⟩, rfl⟩
  obtain ⟨c', γ, hγ, e⟩ := mem_iUnion.1 hq
  have hpt : ∀ u, m (X.toFun (α u)) = T.toFun (γ u) := fun u =>
    congrFun (congrArg Prod.fst e) u
  have h0 : γ 0 = .inr (j, z₀, 1) := T.isEmbedding.injective ((hpt 0).symm.trans hstart.symm)
  rcases c' with b' | j'
  · obtain ⟨t, s, -, -, rfl⟩ := hγ
    exact absurd h0 (by simp)
  · obtain ⟨θ, sg, hθ, hsg, rfl⟩ := hγ
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h0
    obtain ⟨rfl, hz, hs0⟩ := h0
    have hsg1 : ∀ u, sg u = 1 := fun u =>
      le_antisymm (sg u).2.2 (hs0 ▸ hsg (show (0 : I) ≤ u from u.2.1))
    refine ⟨θ, hθ, hz, fun u => ?_⟩
    rw [hpt u, ← hsg1 u]

/-- Two forward paths of `X` that end at one point of the side circle of an annulus of `T`, move,
and meet only at their ends, do not exist. -/
theorem false_of_two_into_side {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hm : Function.Injective m) (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    {j : Fin T.annuli} {z₀ : Circle} {c₁ c₂ : Fin X.bands ⊕ Fin X.annuli}
    {α₁ α₂ : I → (Fin X.bands × I × I) ⊕ (Fin X.annuli × Circle × I)}
    (hα₁ : α₁ ∈ forwardPaths c₁) (hα₂ : α₂ ∈ forwardPaths c₂)
    (he₁ : T.toFun (.inr (j, z₀, 0)) = m (X.toFun (α₁ 1)))
    (he₂ : T.toFun (.inr (j, z₀, 0)) = m (X.toFun (α₂ 1)))
    (hne₁ : α₁ 0 ≠ α₁ 1) (hne₂ : α₂ 0 ≠ α₂ 1) (hmeet : ∀ v₁ v₂, α₁ v₁ = α₂ v₂ → v₁ = 1) :
    False := by
  obtain ⟨θ₁, hθ₁, hz₁, hp₁⟩ := side_path_of_flag hsub hα₁ he₁
  obtain ⟨θ₂, hθ₂, hz₂, hp₂⟩ := side_path_of_flag hsub hα₂ he₂
  have hinj : ∀ v₁ v₂ : I, Circle.exp (θ₁ v₁) = Circle.exp (θ₂ v₂) → α₁ v₁ = α₂ v₂ := by
    intro v₁ v₂ h
    apply X.isEmbedding.injective
    apply hm
    rw [← hp₁, ← hp₂, h]
  have hlt₁ : θ₁ 0 < θ₁ 1 := by
    rcases eq_or_lt_of_le (hθ₁ (show (0 : I) ≤ 1 from zero_le_one)) with h | h
    · exfalso
      apply hne₁
      apply X.isEmbedding.injective
      apply hm
      rw [← hp₁ 0, ← hp₁ 1, h]
    · exact h
  have hlt₂ : θ₂ 0 < θ₂ 1 := by
    rcases eq_or_lt_of_le (hθ₂ (show (0 : I) ≤ 1 from zero_le_one)) with h | h
    · exfalso
      apply hne₂
      apply X.isEmbedding.injective
      apply hm
      rw [← hp₂ 0, ← hp₂ 1, h]
    · exact h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hz₁.trans hz₂.symm)
  set δ := min (θ₁ 1 - θ₁ 0) (θ₂ 1 - θ₂ 0) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ θ₁ 1 - θ₁ 0 := min_le_left _ _
  have hδ2 : δ ≤ θ₂ 1 - θ₂ 0 := min_le_right _ _
  obtain ⟨v₁, hv₁⟩ := intermediate_value_univ (0 : I) 1 θ₁.continuous
    (show θ₁ 1 - δ ∈ Icc (θ₁ 0) (θ₁ 1) from ⟨by linarith, by linarith⟩)
  obtain ⟨v₂, hv₂⟩ := intermediate_value_univ (0 : I) 1 θ₂.continuous
    (show θ₂ 1 - δ ∈ Icc (θ₂ 0) (θ₂ 1) from ⟨by linarith, by linarith⟩)
  have hexp : Circle.exp (θ₁ v₁) = Circle.exp (θ₂ v₂) := by
    rw [hv₁, hv₂]
    exact Circle.exp_eq_exp.2 ⟨n, by rw [hn]; ring⟩
  have hv1 := hmeet v₁ v₂ (hinj v₁ v₂ hexp)
  rw [hv1] at hv₁
  linarith

/-- Two forward paths of `X` that start at one point of the far circle of an annulus of `T`, move,
and meet only at their starts, do not exist. -/
theorem false_of_two_from_far {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hm : Function.Injective m) (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    {j : Fin T.annuli} {z₀ : Circle} {c₁ c₂ : Fin X.bands ⊕ Fin X.annuli}
    {α₁ α₂ : I → (Fin X.bands × I × I) ⊕ (Fin X.annuli × Circle × I)}
    (hα₁ : α₁ ∈ forwardPaths c₁) (hα₂ : α₂ ∈ forwardPaths c₂)
    (he₁ : T.toFun (.inr (j, z₀, 1)) = m (X.toFun (α₁ 0)))
    (he₂ : T.toFun (.inr (j, z₀, 1)) = m (X.toFun (α₂ 0)))
    (hne₁ : α₁ 0 ≠ α₁ 1) (hne₂ : α₂ 0 ≠ α₂ 1) (hmeet : ∀ v₁ v₂, α₁ v₁ = α₂ v₂ → v₁ = 0) :
    False := by
  obtain ⟨θ₁, hθ₁, hz₁, hp₁⟩ := far_path_of_flag hsub hα₁ he₁
  obtain ⟨θ₂, hθ₂, hz₂, hp₂⟩ := far_path_of_flag hsub hα₂ he₂
  have hinj : ∀ v₁ v₂ : I, Circle.exp (θ₁ v₁) = Circle.exp (θ₂ v₂) → α₁ v₁ = α₂ v₂ := by
    intro v₁ v₂ h
    apply X.isEmbedding.injective
    apply hm
    rw [← hp₁, ← hp₂, h]
  have hlt₁ : θ₁ 0 < θ₁ 1 := by
    rcases eq_or_lt_of_le (hθ₁ (show (0 : I) ≤ 1 from zero_le_one)) with h | h
    · exfalso
      apply hne₁
      apply X.isEmbedding.injective
      apply hm
      rw [← hp₁ 0, ← hp₁ 1, h]
    · exact h
  have hlt₂ : θ₂ 0 < θ₂ 1 := by
    rcases eq_or_lt_of_le (hθ₂ (show (0 : I) ≤ 1 from zero_le_one)) with h | h
    · exfalso
      apply hne₂
      apply X.isEmbedding.injective
      apply hm
      rw [← hp₂ 0, ← hp₂ 1, h]
    · exact h
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hz₁.trans hz₂.symm)
  set δ := min (θ₁ 1 - θ₁ 0) (θ₂ 1 - θ₂ 0) with hδdef
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ θ₁ 1 - θ₁ 0 := min_le_left _ _
  have hδ2 : δ ≤ θ₂ 1 - θ₂ 0 := min_le_right _ _
  obtain ⟨v₁, hv₁⟩ := intermediate_value_univ (0 : I) 1 θ₁.continuous
    (show θ₁ 0 + δ ∈ Icc (θ₁ 0) (θ₁ 1) from ⟨by linarith, by linarith⟩)
  obtain ⟨v₂, hv₂⟩ := intermediate_value_univ (0 : I) 1 θ₂.continuous
    (show θ₂ 0 + δ ∈ Icc (θ₂ 0) (θ₂ 1) from ⟨by linarith, by linarith⟩)
  have hexp : Circle.exp (θ₁ v₁) = Circle.exp (θ₂ v₂) := by
    rw [hv₁, hv₂]
    exact Circle.exp_eq_exp.2 ⟨n, by rw [hn]; ring⟩
  have hv0 := hmeet v₁ v₂ (hinj v₁ v₂ hexp)
  rw [hv0] at hv₁
  linarith

/-- The affine path `v ↦ a + (b - a) v` in `[0, 1]`, for `a ≤ b` in `[0, 1]`. -/
def affI (a b : I) (hab : (a : ℝ) ≤ b) : C(I, I) :=
  ⟨fun v => ⟨(a : ℝ) + ((b : ℝ) - a) * v, by
      have := a.2.1
      nlinarith [mul_nonneg (sub_nonneg.2 hab) v.2.1], by
      have := b.2.2
      nlinarith [mul_le_mul_of_nonneg_left v.2.2 (sub_nonneg.2 hab)]⟩,
    Continuous.subtype_mk (continuous_const.add (continuous_const.mul continuous_subtype_val)) _⟩

/-- The value of the affine path. -/
theorem affI_apply (a b : I) (hab : (a : ℝ) ≤ b) (v : I) :
    ((affI a b hab v : I) : ℝ) = (a : ℝ) + ((b : ℝ) - a) * v := rfl

/-- The affine path is monotone. -/
theorem affI_mono (a b : I) (hab : (a : ℝ) ≤ b) : Monotone (affI a b hab) := fun v v' hvv' => by
  show (a : ℝ) + ((b : ℝ) - a) * v ≤ (a : ℝ) + ((b : ℝ) - a) * v'
  have : (v : ℝ) ≤ v' := hvv'
  nlinarith

/-- The affine path starts at `a`. -/
theorem affI_zero (a b : I) (hab : (a : ℝ) ≤ b) : affI a b hab 0 = a :=
  Subtype.ext (by rw [affI_apply]; simp)

/-- The affine path ends at `b`. -/
theorem affI_one (a b : I) (hab : (a : ℝ) ≤ b) : affI a b hab 1 = b :=
  Subtype.ext (by rw [affI_apply]; simp)

/-- A point of the far circle of an annulus of `T` that is the image, by an injective map whose
moved flags of `X` are flags of `T`, of a band point `(t₀, s₀)` of `X` with `t₀ < 1` has
`s₀ = 1`. -/
theorem far_edge_of_far_circle {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hm : Function.Injective m) (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    {j : Fin T.annuli} {z₀ : Circle} {b : Fin X.bands} {t₀ s₀ : I} (ht : (t₀ : ℝ) < 1)
    (he : T.toFun (.inr (j, z₀, 1)) = m (X.toFun (.inl (b, t₀, s₀)))) : s₀ = 1 := by
  by_contra hs
  have hs1 : (s₀ : ℝ) < 1 := lt_of_le_of_ne s₀.2.2 (fun h => hs (Subtype.ext h))
  set sa := affI s₀ 1 s₀.2.2 with hsa
  set ta := affI t₀ 1 t₀.2.2 with hta
  refine false_of_two_from_far (c₁ := .inl b) (c₂ := .inl b)
    (α₁ := fun v => .inl (b, t₀, sa v)) (α₂ := fun v => .inl (b, ta v, s₀)) hm hsub
    ⟨ContinuousMap.const I t₀, sa, monotone_const, affI_mono _ _ _, rfl⟩
    ⟨ta, ContinuousMap.const I s₀, affI_mono _ _ _, monotone_const, rfl⟩
    (by simp only [hsa, affI_zero]; exact he) (by simp only [hta, affI_zero]; exact he)
    (fun h => ?_) (fun h => ?_) (fun v₁ v₂ h => ?_)
  · simp only [hsa, affI_zero, affI_one, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    exact hs h
  · simp only [hta, affI_zero, affI_one, Sum.inl.injEq, Prod.mk.injEq, true_and,
      and_true] at h
    exact absurd (congrArg Subtype.val h) (by simp only [Set.Icc.coe_one]; exact ht.ne)
  · simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    have h2 := congrArg Subtype.val h.2
    rw [hsa, affI_apply] at h2
    simp only [Set.Icc.coe_one] at h2
    apply Subtype.ext
    have : (1 - (s₀ : ℝ)) * v₁ = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exfalso; linarith
    · simpa using h'

/-- A point of the side circle of an annulus of `T` that is the image, by an injective map whose
moved flags of `X` are flags of `T`, of a point `(w, s₀)` of an annulus of `X` has `s₀ = 0`. -/
theorem side_ann_of_side_circle {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hm : Function.Injective m) (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    {j : Fin T.annuli} {z₀ : Circle} {i : Fin X.annuli} {w : Circle} {s₀ : I}
    (he : T.toFun (.inr (j, z₀, 0)) = m (X.toFun (.inr (i, w, s₀)))) : s₀ = 0 := by
  by_contra hs
  have hs0 : (0 : ℝ) < s₀ := lt_of_le_of_ne s₀.2.1 (fun h => hs (Subtype.ext h.symm))
  have hpi := Real.pi_pos
  set a := Complex.arg (w : ℂ)
  have hw : Circle.exp a = w := Circle.exp_arg w
  set sa := affI 0 s₀ s₀.2.1 with hsa
  let θa : C(I, ℝ) := ⟨fun v => a - Real.pi + Real.pi * v, by fun_prop⟩
  have hθa : Monotone θa := fun v v' hvv' => by
    show a - Real.pi + Real.pi * v ≤ a - Real.pi + Real.pi * v'
    have : (v : ℝ) ≤ v' := hvv'
    nlinarith
  have hθa1 : Circle.exp (θa 1) = w := by
    show Circle.exp (a - Real.pi + Real.pi * ((1 : I) : ℝ)) = w
    rw [Set.Icc.coe_one, mul_one, sub_add_cancel, hw]
  refine false_of_two_into_side (c₁ := .inr i) (c₂ := .inr i)
    (α₁ := fun v => .inr (i, Circle.exp (ContinuousMap.const I a v),
    sa v)) (α₂ := fun v => .inr (i, Circle.exp (θa v), (ContinuousMap.const I s₀) v)) hm hsub
    ⟨ContinuousMap.const I a, sa, monotone_const, affI_mono _ _ _, rfl⟩
    ⟨θa, ContinuousMap.const I s₀, hθa, monotone_const, rfl⟩
    (by simp only [hsa, affI_one, ContinuousMap.const_apply, hw]; exact he)
    (by simp only [hθa1, ContinuousMap.const_apply]; exact he)
    (fun h => ?_) (fun h => ?_) (fun v₁ v₂ h => ?_)
  · simp only [hsa, affI_zero, affI_one, Sum.inr.injEq, Prod.mk.injEq, true_and,
      ContinuousMap.const_apply] at h
    exact hs h.symm
  · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, and_true,
      ContinuousMap.const_apply] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have hn' : (θa 0 : ℝ) = a - Real.pi := by
      show a - Real.pi + Real.pi * ((0 : I) : ℝ) = a - Real.pi
      simp
    have hn1 : (θa 1 : ℝ) = a := by
      show a - Real.pi + Real.pi * ((1 : I) : ℝ) = a
      simp
    rw [hn', hn1] at hn
    have h2 : (2 * n + 1 : ℝ) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h' | h'
    · have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h'
      omega
    · linarith
  · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, ContinuousMap.const_apply] at h
    have h2 := congrArg Subtype.val h.2
    rw [hsa, affI_apply] at h2
    simp only [Set.Icc.coe_zero, sub_zero, zero_add] at h2
    apply Subtype.ext
    have : (s₀ : ℝ) * (v₁ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exfalso; linarith
    · simp only [Set.Icc.coe_one]; linarith

/-- A point of the far circle of an annulus of `T` that is the image, by an injective map whose
moved flags of `X` are flags of `T`, of a point `(w, s₀)` of an annulus of `X` has `s₀ = 1`. -/
theorem far_ann_of_far_circle {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hm : Function.Injective m) (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    {j : Fin T.annuli} {z₀ : Circle} {i : Fin X.annuli} {w : Circle} {s₀ : I}
    (he : T.toFun (.inr (j, z₀, 1)) = m (X.toFun (.inr (i, w, s₀)))) : s₀ = 1 := by
  by_contra hs
  have hs1 : (s₀ : ℝ) < 1 := lt_of_le_of_ne s₀.2.2 (fun h => hs (Subtype.ext h))
  have hpi := Real.pi_pos
  set a := Complex.arg (w : ℂ)
  have hw : Circle.exp a = w := Circle.exp_arg w
  set sa := affI s₀ 1 s₀.2.2 with hsa
  let θa : C(I, ℝ) := ⟨fun v => a + Real.pi * v, by fun_prop⟩
  have hθa : Monotone θa := fun v v' hvv' => by
    show a + Real.pi * v ≤ a + Real.pi * v'
    have : (v : ℝ) ≤ v' := hvv'
    nlinarith
  have hθa0 : Circle.exp (θa 0) = w := by
    show Circle.exp (a + Real.pi * ((0 : I) : ℝ)) = w
    rw [Set.Icc.coe_zero, mul_zero, add_zero, hw]
  refine false_of_two_from_far (c₁ := .inr i) (c₂ := .inr i)
    (α₁ := fun v => .inr (i, Circle.exp (ContinuousMap.const I a v),
    sa v)) (α₂ := fun v => .inr (i, Circle.exp (θa v), (ContinuousMap.const I s₀) v)) hm hsub
    ⟨ContinuousMap.const I a, sa, monotone_const, affI_mono _ _ _, rfl⟩
    ⟨θa, ContinuousMap.const I s₀, hθa, monotone_const, rfl⟩
    (by simp only [hsa, affI_zero, ContinuousMap.const_apply, hw]; exact he)
    (by simp only [hθa0, ContinuousMap.const_apply]; exact he)
    (fun h => ?_) (fun h => ?_) (fun v₁ v₂ h => ?_)
  · simp only [hsa, affI_zero, affI_one, Sum.inr.injEq, Prod.mk.injEq, true_and,
      ContinuousMap.const_apply] at h
    exact hs h
  · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, and_true,
      ContinuousMap.const_apply] at h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    have hn' : (θa 0 : ℝ) = a := by
      show a + Real.pi * ((0 : I) : ℝ) = a
      simp
    have hn1 : (θa 1 : ℝ) = a + Real.pi := by
      show a + Real.pi * ((1 : I) : ℝ) = a + Real.pi
      simp
    rw [hn', hn1] at hn
    have h2 : (2 * n + 1 : ℝ) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h' | h'
    · have : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h'
      omega
    · linarith
  · simp only [Sum.inr.injEq, Prod.mk.injEq, true_and, ContinuousMap.const_apply] at h
    have h2 := congrArg Subtype.val h.2
    rw [hsa, affI_apply] at h2
    simp only [Set.Icc.coe_one] at h2
    apply Subtype.ext
    have : (1 - (s₀ : ℝ)) * v₁ = 0 := by linarith
    rcases mul_eq_zero.1 this with h' | h'
    · exfalso; linarith
    · simpa using h'

end TangleStacking

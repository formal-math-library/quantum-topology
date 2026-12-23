import Canon.Models.TangleStacking.StraightZone

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A flag of `X`, moved by `m`, that is a flag of `T` and ends on the side circle of the annulus
`j` of `T` runs along that side circle: it is `u ↦ T (j, exp (θ u), 0)` with `θ` monotone. -/
theorem side_path_of_flag {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c) {j : Fin T.annuli} {z₀ : Circle}
    {c : Fin X.bands ⊕ Fin X.annuli}
    {α : I → (Fin X.bands × I × I) ⊕ (Fin X.annuli × Circle × I)} (hα : α ∈ forwardPaths c)
    (hend : T.toFun (.inr (j, z₀, 0)) = m (X.toFun (α 1))) :
    ∃ θ : C(I, ℝ), Monotone θ ∧ Circle.exp (θ 1) = z₀ ∧
      ∀ u, T.toFun (.inr (j, Circle.exp (θ u), 0)) = m (X.toFun (α u)) := by
  have hq : flagMap m (X.toFun ∘ α, X.label c) ∈ ⋃ c, T.flagsOf c :=
    hsub ⟨_, mem_iUnion.2 ⟨c, α, hα, rfl⟩, rfl⟩
  obtain ⟨c', γ, hγ, e⟩ := mem_iUnion.1 hq
  have hpt : ∀ u, m (X.toFun (α u)) = T.toFun (γ u) := fun u =>
    congrFun (congrArg Prod.fst e) u
  have h1 : γ 1 = .inr (j, z₀, 0) := T.isEmbedding.injective ((hpt 1).symm.trans hend.symm)
  rcases c' with b' | j'
  · obtain ⟨t, s, -, -, rfl⟩ := hγ
    exact absurd h1 (by simp)
  · obtain ⟨θ, sg, hθ, hsg, rfl⟩ := hγ
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, hz, hs1⟩ := h1
    have hsg0 : ∀ u, sg u = 0 := fun u =>
      le_antisymm ((hsg (show u ≤ 1 from u.2.2)).trans hs1.le) (sg u).2.1
    refine ⟨θ, hθ, hz, fun u => ?_⟩
    rw [hpt u, ← hsg0 u]

/-- A point of the side circle of an annulus of `T` that is the image, by an injective map whose
moved flags of `X` are flags of `T`, of a band point `(t₀, s₀)` of `X` with `t₀ > 0` has
`s₀ = 0`: it lies on the side edge `s = 0` of the band. -/
theorem side_edge_of_side_circle {T X : RibbonTangle Lab} {m : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hm : Function.Injective m) (hsub : flagMap m '' ⋃ c, X.flagsOf c ⊆ ⋃ c, T.flagsOf c)
    {j : Fin T.annuli} {z₀ : Circle} {b : Fin X.bands} {t₀ s₀ : I} (ht : (0 : ℝ) < t₀)
    (he : T.toFun (.inr (j, z₀, 0)) = m (X.toFun (.inl (b, t₀, s₀)))) : s₀ = 0 := by
  by_contra hs
  have hs0 : (0 : ℝ) < s₀ := lt_of_le_of_ne s₀.2.1 (fun h => hs (Subtype.ext h.symm))
  have hmulmem : ∀ (a : I) (v : I), (a : ℝ) * v ∈ Icc (0 : ℝ) 1 := fun a v =>
    ⟨mul_nonneg a.2.1 v.2.1, mul_le_one₀ a.2.2 v.2.1 v.2.2⟩
  let sc : C(I, I) := ⟨fun v => ⟨(s₀ : ℝ) * v, hmulmem s₀ v⟩,
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩
  let tc : C(I, I) := ⟨fun v => ⟨(t₀ : ℝ) * v, hmulmem t₀ v⟩,
    Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _⟩
  have hscm : Monotone sc := fun v v' hvv' => by
    show (s₀ : ℝ) * v ≤ (s₀ : ℝ) * v'
    exact mul_le_mul_of_nonneg_left hvv' s₀.2.1
  have htcm : Monotone tc := fun v v' hvv' => by
    show (t₀ : ℝ) * v ≤ (t₀ : ℝ) * v'
    exact mul_le_mul_of_nonneg_left hvv' t₀.2.1
  set α₁ : I → (Fin X.bands × I × I) ⊕ (Fin X.annuli × Circle × I) :=
    fun v => .inl (b, t₀, sc v) with hα₁def
  set α₂ : I → (Fin X.bands × I × I) ⊕ (Fin X.annuli × Circle × I) :=
    fun v => .inl (b, tc v, s₀) with hα₂def
  have hα₁ : α₁ ∈ forwardPaths (.inl b) :=
    ⟨ContinuousMap.const I t₀, sc, monotone_const, hscm, rfl⟩
  have hα₂ : α₂ ∈ forwardPaths (.inl b) :=
    ⟨tc, ContinuousMap.const I s₀, htcm, monotone_const, rfl⟩
  have hsc1 : sc 1 = s₀ := Subtype.ext (by show (s₀ : ℝ) * 1 = s₀; ring)
  have htc1 : tc 1 = t₀ := Subtype.ext (by show (t₀ : ℝ) * 1 = t₀; ring)
  have he₁ : T.toFun (.inr (j, z₀, 0)) = m (X.toFun (α₁ 1)) := by
    simp only [hα₁def, hsc1]
    exact he
  have he₂ : T.toFun (.inr (j, z₀, 0)) = m (X.toFun (α₂ 1)) := by
    simp only [hα₂def, htc1]
    exact he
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
      have hc : ∀ u : I, θ₁ u = θ₁ 1 := fun u =>
        le_antisymm (hθ₁ u.2.2) (h ▸ hθ₁ u.2.1)
      have e1 : α₁ 0 = α₁ 1 := by
        apply X.isEmbedding.injective
        apply hm
        rw [← hp₁ 0, ← hp₁ 1, hc 0]
      simp only [hα₁def, Sum.inl.injEq, Prod.mk.injEq, true_and] at e1
      have := congrArg Subtype.val e1
      simp only [sc, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero,
        mul_one] at this
      linarith
    · exact h
  have hlt₂ : θ₂ 0 < θ₂ 1 := by
    rcases eq_or_lt_of_le (hθ₂ (show (0 : I) ≤ 1 from zero_le_one)) with h | h
    · exfalso
      have hc : ∀ u : I, θ₂ u = θ₂ 1 := fun u =>
        le_antisymm (hθ₂ u.2.2) (h ▸ hθ₂ u.2.1)
      have e1 : α₂ 0 = α₂ 1 := by
        apply X.isEmbedding.injective
        apply hm
        rw [← hp₂ 0, ← hp₂ 1, hc 0]
      simp only [hα₂def, Sum.inl.injEq, Prod.mk.injEq, and_true, true_and] at e1
      have := congrArg Subtype.val e1
      simp only [tc, ContinuousMap.coe_mk, Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero,
        mul_one] at this
      linarith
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
  have e := hinj v₁ v₂ hexp
  simp only [hα₁def, hα₂def, Sum.inl.injEq, Prod.mk.injEq] at e
  have e2 := congrArg Subtype.val e.2.2
  simp only [sc, ContinuousMap.coe_mk] at e2
  have hv1 : (v₁ : ℝ) = 1 := by
    have : (s₀ : ℝ) * (v₁ - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hv1' : v₁ = 1 := Subtype.ext hv1
  rw [hv1'] at hv₁
  linarith

end TangleStacking

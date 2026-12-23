import Canon.Models.TangleStacking.JuxtapositionTangle

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A set of flags that is exactly the set of flags of `T` assembles `T`, each flag being its
own single piece. -/
theorem isAssembledFrom_of_subset' {T : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h₁ : F ⊆ ⋃ c, T.flagsOf c) (h₂ : ⋃ c, T.flagsOf c ⊆ F) : T.IsAssembledFrom F := by
  refine ⟨h₁, fun q hq => ⟨0, ![0, 1], fun i j hij => ?_, rfl, rfl, fun i => ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i
    convert h₂ hq using 1
    refine Prod.ext (funext fun v => ?_) rfl
    simp [projIcc_val]

variable (T₁ T₂ : RibbonTangle Lab)

/-- A forward path of a component of `T₁`, read in the side-by-side tangle, is forward. -/
theorem side₁_forward {c : Fin T₁.bands ⊕ Fin T₁.annuli}
    {γ : I → (Fin T₁.bands × I × I) ⊕ (Fin T₁.annuli × Circle × I)}
    (h : γ ∈ forwardPaths c) :
    side₁ T₁ T₂ ∘ γ ∈ forwardPaths (Sum.map (Fin.castAdd T₂.bands) (Fin.castAdd T₂.annuli) c) := by
  rcases c with b | j
  · obtain ⟨t, s, ht, hs, rfl⟩ := h
    exact ⟨t, s, ht, hs, rfl⟩
  · obtain ⟨θ, s, hθ, hs, rfl⟩ := h
    exact ⟨θ, s, hθ, hs, rfl⟩

/-- A forward path of a component of `T₂`, read in the side-by-side tangle, is forward. -/
theorem side₂_forward {c : Fin T₂.bands ⊕ Fin T₂.annuli}
    {γ : I → (Fin T₂.bands × I × I) ⊕ (Fin T₂.annuli × Circle × I)}
    (h : γ ∈ forwardPaths c) :
    side₂ T₁ T₂ ∘ γ ∈ forwardPaths (Sum.map (Fin.natAdd T₁.bands) (Fin.natAdd T₁.annuli) c) := by
  rcases c with b | j
  · obtain ⟨t, s, ht, hs, rfl⟩ := h
    exact ⟨t, s, ht, hs, rfl⟩
  · obtain ⟨θ, s, hθ, hs, rfl⟩ := h
    exact ⟨θ, s, hθ, hs, rfl⟩

/-- Every forward path of the side-by-side tangle is a forward path of `T₁` or of `T₂`. -/
theorem forward_cover {c' : Fin (T₁.bands + T₂.bands) ⊕ Fin (T₁.annuli + T₂.annuli)}
    {γ' : I → (Fin (T₁.bands + T₂.bands) × I × I) ⊕ (Fin (T₁.annuli + T₂.annuli) × Circle × I)}
    (h : γ' ∈ forwardPaths c') :
    (∃ (c : Fin T₁.bands ⊕ Fin T₁.annuli) (γ : I → (Fin T₁.bands × I × I) ⊕
        (Fin T₁.annuli × Circle × I)), γ ∈ forwardPaths c ∧
        c' = Sum.map (Fin.castAdd T₂.bands) (Fin.castAdd T₂.annuli) c ∧ γ' = side₁ T₁ T₂ ∘ γ) ∨
      ∃ (c : Fin T₂.bands ⊕ Fin T₂.annuli) (γ : I → (Fin T₂.bands × I × I) ⊕
        (Fin T₂.annuli × Circle × I)), γ ∈ forwardPaths c ∧
        c' = Sum.map (Fin.natAdd T₁.bands) (Fin.natAdd T₁.annuli) c ∧
        γ' = side₂ T₁ T₂ ∘ γ := by
  rcases c' with i | j
  · induction i using Fin.addCases with
    | left b =>
      obtain ⟨t, s, ht, hs, rfl⟩ := h
      exact Or.inl ⟨.inl b, fun u => .inl (b, t u, s u), ⟨t, s, ht, hs, rfl⟩, rfl, rfl⟩
    | right b =>
      obtain ⟨t, s, ht, hs, rfl⟩ := h
      exact Or.inr ⟨.inl b, fun u => .inl (b, t u, s u), ⟨t, s, ht, hs, rfl⟩, rfl, rfl⟩
  · induction j using Fin.addCases with
    | left a =>
      obtain ⟨θ, s, hθ, hs, rfl⟩ := h
      exact Or.inl ⟨.inr a, fun u => .inr (a, Circle.exp (θ u), s u), ⟨θ, s, hθ, hs, rfl⟩,
        rfl, rfl⟩
    | right a =>
      obtain ⟨θ, s, hθ, hs, rfl⟩ := h
      exact Or.inr ⟨.inr a, fun u => .inr (a, Circle.exp (θ u), s u), ⟨θ, s, hθ, hs, rfl⟩,
        rfl, rfl⟩

/-- A component of `T₁` keeps its label in the side-by-side tangle. -/
theorem juxtLabel_castAdd (c : Fin T₁.bands ⊕ Fin T₁.annuli) :
    juxtLabel T₁ T₂ (Sum.map (Fin.castAdd T₂.bands) (Fin.castAdd T₂.annuli) c) = T₁.label c := by
  rcases c with b | a <;> simp [juxtLabel]

/-- A component of `T₂` keeps its label in the side-by-side tangle. -/
theorem juxtLabel_natAdd (c : Fin T₂.bands ⊕ Fin T₂.annuli) :
    juxtLabel T₁ T₂ (Sum.map (Fin.natAdd T₁.bands) (Fin.natAdd T₁.annuli) c) = T₂.label c := by
  rcases c with b | a <;> simp [juxtLabel]

/-- The flags of the side-by-side tangle are those of `T₁` and the moved flags of `T₂`. -/
theorem flags_juxt :
    ⋃ c, (juxt T₁ T₂).flagsOf c =
      (flagMap (fun p => (p.1, p.2.1, p.2.2)) '' ⋃ c, T₁.flagsOf c) ∪
        (flagMap (fun p => (p.1 + juxtShift T₁ T₂ p.2.2, p.2.1, p.2.2)) '' ⋃ c, T₂.flagsOf c) := by
  ext q
  constructor
  · intro hq
    obtain ⟨c', hc'⟩ := mem_iUnion.1 hq
    obtain ⟨γ', hγ', rfl⟩ := hc'
    rcases forward_cover T₁ T₂ hγ' with ⟨c, γ, hγ, rfl, rfl⟩ | ⟨c, γ, hγ, rfl, rfl⟩
    · refine Or.inl ⟨(T₁.toFun ∘ γ, T₁.label c), mem_iUnion.2 ⟨c, γ, hγ, rfl⟩, ?_⟩
      refine Prod.ext (funext fun u => ?_) (juxtLabel_castAdd T₁ T₂ c).symm
      exact (juxtFun_side₁ T₁ T₂ (γ u)).symm
    · refine Or.inr ⟨(T₂.toFun ∘ γ, T₂.label c), mem_iUnion.2 ⟨c, γ, hγ, rfl⟩, ?_⟩
      refine Prod.ext (funext fun u => ?_) (juxtLabel_natAdd T₁ T₂ c).symm
      exact (juxtFun_side₂ T₁ T₂ (γ u)).symm
  · rintro (⟨q₁, hq₁, rfl⟩ | ⟨q₁, hq₁, rfl⟩)
    · obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq₁
      refine mem_iUnion.2 ⟨Sum.map (Fin.castAdd T₂.bands) (Fin.castAdd T₂.annuli) c,
        side₁ T₁ T₂ ∘ γ, side₁_forward T₁ T₂ hγ, ?_⟩
      refine Prod.ext (funext fun u => ?_) (juxtLabel_castAdd T₁ T₂ c).symm
      exact (juxtFun_side₁ T₁ T₂ (γ u)).symm
    · obtain ⟨c, γ, hγ, rfl⟩ := mem_iUnion.1 hq₁
      refine mem_iUnion.2 ⟨Sum.map (Fin.natAdd T₁.bands) (Fin.natAdd T₁.annuli) c,
        side₂ T₁ T₂ ∘ γ, side₂_forward T₁ T₂ hγ, ?_⟩
      refine Prod.ext (funext fun u => ?_) (juxtLabel_natAdd T₁ T₂ c).symm
      exact (juxtFun_side₂ T₁ T₂ (γ u)).symm

/-- `juxt T₁ T₂` places `T₁` and `T₂` side by side: `f₁ (x, h) = x`, `f₂ (x, h) = x + c h`,
separated by the curve `juxtSep`. -/
theorem isJuxtaposition_juxt : T₁.IsJuxtaposition T₂ (juxt T₁ T₂) := by
  refine ⟨fun p => p.1, fun p => p.1 + juxtShift T₁ T₂ p.2,
    ⟨juxtSep T₁ T₂, continuous_juxtSep T₁ T₂⟩, contDiff_fst,
    contDiff_fst.add ((contDiff_juxtShift T₁ T₂).comp contDiff_snd), fun p => ?_, fun p => ?_,
    fun x => fst_lt_juxtSep T₁ T₂ x, fun x => juxtSep_lt_shift T₁ T₂ x, ?_⟩
  · have h : fderiv ℝ (fun p : ℝ × ℝ => p.1) p = ContinuousLinearMap.fst ℝ ℝ ℝ :=
      (hasFDerivAt_fst (p := p)).fderiv
    rw [h]
    simp
  · have hc := ((differentiable_of_top (contDiff_juxtShift T₁ T₂)) p.2).hasDerivAt
    have h := (hasFDerivAt_fst (p := p)).add
      (hc.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    have h' : fderiv ℝ (fun p : ℝ × ℝ => p.1 + juxtShift T₁ T₂ p.2) p = _ := h.fderiv
    rw [h']
    simp
  · have hF := flags_juxt T₁ T₂
    exact isAssembledFrom_of_subset' hF.ge hF.le

/-- Any two ribbon tangles can be placed side by side, from `T₁.source ++ T₂.source` to
`T₁.target ++ T₂.target`. -/
theorem exists_isJuxtaposition :
    ∃ T : RibbonTangle Lab, T.source = T₁.source ++ T₂.source ∧
      T.target = T₁.target ++ T₂.target ∧ T₁.IsJuxtaposition T₂ T :=
  ⟨juxt T₁ T₂, rfl, rfl, isJuxtaposition_juxt T₁ T₂⟩

end TangleStacking

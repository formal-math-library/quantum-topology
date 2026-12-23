import Canon.Models.TangleStacking.DegreeClause
import Canon.Models.TangleStacking.LevelLift
import Canon.Models.TangleStacking.SideMonotone

open Set Topology RibbonTangle
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

variable {Lab : Type w}

/-- **A flag along the level circle advances the lift.** If a flag of `B` runs through the points
`B (j', ρ (exp (θ₀ + a v), 0))`, then `Θ (θ₀, 0) ≤ Θ (θ₀ + a, 0)` for an angle lift `Θ` of `ρ`. -/
theorem lift_le_of_flag {B : RibbonTangle Lab} {FB : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (hB : B.IsAssembledFrom FB) {j' : Fin B.annuli} {ρ : Circle × I ≃ₜ Circle × I}
    {Θ : C(ℝ × I, ℝ)} (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    {θ₀ a : ℝ} {f : I → ℝ × ℝ × ℝ} {l : Lab} (hf : (f, l) ∈ FB)
    (hfeq : ∀ v : I, f v = B.toFun (.inr (j', ρ (Circle.exp (θ₀ + a * v), 0)))) :
    Θ (θ₀, 0) ≤ Θ (θ₀ + a, 0) := by
  obtain ⟨c, γ, hγ, hq⟩ := mem_iUnion.1 (hB.1 hf)
  have h1 := congrArg Prod.fst hq
  have hv : ∀ v, γ v = .inr (j', ρ (Circle.exp (θ₀ + a * v), 0)) := by
    intro v
    apply B.isEmbedding.injective
    have := congrFun h1 v
    simp only [Function.comp_apply] at this
    rw [← this, hfeq]
  rcases c with b | j''
  · obtain ⟨t, s, -, -, rfl⟩ := hγ
    have := hv 0
    simp at this
  · obtain ⟨φ, sv, hφ, -, rfl⟩ := hγ
    have hexp : ∀ v : I, Circle.exp (φ v) = Circle.exp (Θ (θ₀ + a * v, 0)) := by
      intro v
      have := hv v
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      rw [show Circle.exp (φ v) = _ from congrArg Prod.fst this.2, hΘ]
    have hD : Continuous fun v : I => φ v - Θ (θ₀ + a * v, 0) :=
      φ.continuous.sub (Θ.continuous.comp ((continuous_const.add
        (continuous_const.mul continuous_subtype_val)).prodMk continuous_const))
    have hZ : ∀ v : I, ∃ n : ℤ, φ v - Θ (θ₀ + a * v, 0) = n * (2 * Real.pi) := by
      intro v
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hexp v)
      exact ⟨m, by rw [hm]; ring⟩
    have he := eq_of_forall_mem hD hZ 0 1
    have hmono := hφ (zero_le_one : (0 : I) ≤ 1)
    simp only [Set.Icc.coe_zero, Set.Icc.coe_one, mul_zero, add_zero, mul_one] at he
    linarith

/-- **One factor.** Let a piece `v ↦ A (j, exp (θ₀ + a v), 0)` (`a > 0`) of the level circle
`s = 0` of an annulus of `A` be `S ∘ A₁ ∘ γ₁` for a forward path `γ₁` of the factor `A₁` that
starts strictly between the planes. If `B₁` is `A₁` reparametrised, the flags of `B₁` carried by
`S` are flags of `B`, and the annulus `j` of `A` is the annulus `j'` of `B` reparametrised by `ρ`,
then no angle lift of `ρ` is strictly decreasing along the level circle. -/
theorem factor_sign_contra {A A₁ B B₁ : RibbonTangle Lab}
    {FA FB : Set ((I → ℝ × ℝ × ℝ) × Lab)} (hA : A.IsAssembledFrom FA)
    (hB : B.IsAssembledFrom FB) {S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hSc : Continuous S)
    (hSi : Function.Injective S) (hFA : flagMap S '' ⋃ c, A₁.flagsOf c ⊆ FA)
    (hFB : flagMap S '' ⋃ c, B₁.flagsOf c ⊆ FB) (hR : IsReparam A₁ B₁) {j : Fin A.annuli}
    {j' : Fin B.annuli} {ρ : Circle × I ≃ₜ Circle × I}
    (hρ : ∀ q, A.toFun (.inr (j, q)) = B.toFun (.inr (j', ρ q))) {Θ : C(ℝ × I, ℝ)}
    (hΘ : ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)))
    (hanti : StrictAnti fun θ : ℝ => Θ (θ, 0)) {θ₀ a : ℝ} (ha : 0 < a)
    {c₁ : Fin A₁.bands ⊕ Fin A₁.annuli}
    {γ₁ : I → (Fin A₁.bands × I × I) ⊕ (Fin A₁.annuli × Circle × I)}
    (hγ₁ : γ₁ ∈ forwardPaths c₁)
    (hP : ∀ v : I, S (A₁.toFun (γ₁ v)) = A.toFun (.inr (j, Circle.exp (θ₀ + a * v), 0)))
    (hy : (A₁.toFun (γ₁ 0)).2.2 ∈ Ioo 0 1) : False := by
  obtain ⟨hs, ht, eb, ea, ρb, ρa, hl, hb, ha', hann⟩ := hR
  suffices H : ∃ (c' : Fin B₁.bands ⊕ Fin B₁.annuli)
      (γ' : I → (Fin B₁.bands × I × I) ⊕ (Fin B₁.annuli × Circle × I)),
      γ' ∈ forwardPaths c' ∧ ∀ v, B₁.toFun (γ' v) = A₁.toFun (γ₁ v) by
    obtain ⟨c', γ', hγ', hpt⟩ := H
    have hf : (S ∘ (B₁.toFun ∘ γ'), B₁.label c') ∈ FB :=
      hFB ⟨_, mem_iUnion.2 ⟨c', γ', hγ', rfl⟩, rfl⟩
    have hle := lift_le_of_flag hB hΘ (θ₀ := θ₀) (a := a) hf (fun v => by
      simp only [Function.comp_apply]
      rw [hpt, hP, hρ])
    have hlt := hanti (show θ₀ < θ₀ + a by linarith)
    simp only at hlt
    linarith
  rcases c₁ with b | j₁
  · obtain ⟨t₁, s₁, ht₁, -, rfl⟩ := hγ₁
    have ht0 : 0 < (t₁ 0 : ℝ) :=
      lt_of_le_of_ne (t₁ 0).2.1 (Ne.symm (ne_end_of_height A₁ hy).1)
    have hs₁ : ∀ v, s₁ v = 0 := by
      intro v
      by_contra hne
      have hpos : 0 < (s₁ v : ℝ) :=
        lt_of_le_of_ne (s₁ v).2.1 (fun e => hne (Subtype.ext e.symm))
      have htv : 0 < (t₁ v : ℝ) := lt_of_lt_of_le ht0 (ht₁ (show (0 : I) ≤ v from v.2.1))
      exact not_level_zero hA hSc hSi hFA htv hpos (hP v)
    have hsides := reparam_band_sides hs ht one_pos (F := id) (fun p _ => rfl) eb
      (fun b => hl (.inl b)) ρb (fun b p => hb b p) b
    have hmono := side_strictMono (ρb b) hsides.1 hsides.2.1 (Or.inl rfl)
    refine ⟨.inl (eb b), fun v => .inl (eb b, (ρb b (t₁ v, 0)).1, 0),
      ⟨⟨fun v => (ρb b (t₁ v, 0)).1, ?_⟩, ContinuousMap.const _ 0, ?_, monotone_const, rfl⟩, ?_⟩
    · exact continuous_fst.comp ((ρb b).continuous.comp (t₁.continuous.prodMk continuous_const))
    · intro v v' hvv'
      exact hmono.monotone (ht₁ hvv')
    · intro v
      show B₁.toFun (.inl (eb b, (ρb b (t₁ v, 0)).1, 0)) = A₁.toFun (.inl (b, t₁ v, s₁ v))
      have e : ρb b (t₁ v, 0) = ((ρb b (t₁ v, 0)).1, 0) :=
        Prod.ext rfl (hsides.2.2 (t₁ v)).1
      rw [hs₁ v, hb b (t₁ v, 0), e]
  · obtain ⟨θ₁, s₁, hθ₁, -, rfl⟩ := hγ₁
    have hs₁ : ∀ v, s₁ v = 0 := by
      intro v
      by_contra hne
      have hpos : 0 < (s₁ v : ℝ) :=
        lt_of_le_of_ne (s₁ v).2.1 (fun e => hne (Subtype.ext e.symm))
      exact not_level_zero_annulus hA hSc hSi hFA hpos (hP v)
    obtain ⟨hside₁, Θ₁, hΘ₁, hdeg₁⟩ := hann j₁
    have hmono := level_lift_strictMono (ρa j₁) hside₁ Θ₁ hΘ₁ (hdeg₁ 0)
    refine ⟨.inr (ea j₁), fun v => .inr (ea j₁, Circle.exp (Θ₁ (θ₁ v, 0)), 0),
      ⟨⟨fun v => Θ₁ (θ₁ v, 0), ?_⟩, ContinuousMap.const _ 0, ?_, monotone_const, rfl⟩, ?_⟩
    · exact Θ₁.continuous.comp (θ₁.continuous.prodMk continuous_const)
    · intro v v' hvv'
      exact hmono.monotone (hθ₁ hvv')
    · intro v
      show B₁.toFun (.inr (ea j₁, Circle.exp (Θ₁ (θ₁ v, 0)), 0)) =
        A₁.toFun (.inr (j₁, Circle.exp (θ₁ v), s₁ v))
      have e : ρa j₁ (Circle.exp (θ₁ v), 0) = (Circle.exp (Θ₁ (θ₁ v, 0)), 0) :=
        Prod.ext (hΘ₁ _ _) (hside₁ _)
      rw [hs₁ v, ha' j₁ (Circle.exp (θ₁ v), 0), e]

end TangleStacking

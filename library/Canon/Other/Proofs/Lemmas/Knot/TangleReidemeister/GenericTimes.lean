import Canon.Other.Proofs.Knot.Tangle.Reidemeister
import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.Motion

/-!
# Times of general position of a motion of tangles

While the members of a motion have generic projections their diagrams are isotopic. If near every
time the generic members are connected by Reidemeister moves, then so are those at the two ends.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

/-- Points and velocities of a smooth family of curves depend continuously on all arguments. -/
lemma continuous_prodMk_deriv {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Z × ℝ → E} (hf : ContDiff ℝ ∞ f) :
    Continuous fun p : Z × ℝ => (f p, deriv (fun t => f (p.1, t)) p.2) := by
  have h : ∀ p : Z × ℝ, deriv (fun t => f (p.1, t)) p.2 = fderiv ℝ f p (0, 1) := fun p =>
    ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  simp only [h]
  exact hf.continuous.prodMk ((hf.continuous_fderiv (by simp)).clm_apply continuous_const)

namespace Tangle

variable {n m : ℕ} {T : Tangle n m}

/-- A smooth family of curves tends to each of its members. -/
lemma tendsToCurves_nhds {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Z → T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : ∀ c, ContDiff ℝ ∞ fun p : Z × ℝ => f p.1 c p.2) (z₀ : Z) :
    T.TendsToCurves f (𝓝 z₀) (f z₀) := fun c t _ =>
  ((continuous_prodMk_deriv (hf c)).tendsto (z₀, t)).mono_left
    (by rw [nhds_prod_eq]; exact prod_mono le_rfl nhdsWithin_le_nhds)

lemma TendsToCurves.mono {Z : Type*} {l l' : Filter Z}
    {f : Z → T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}
    {γ₀ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)} (h : T.TendsToCurves f l γ₀) (hl : l' ≤ l) :
    T.TendsToCurves f l' γ₀ := fun c t ht => (h c t ht).mono_left (prod_mono hl le_rfl)

/-- Curves generic off the empty set are those of a generic tangle. -/
theorem isGeneric_withCurves_iff {γ : T.Component → ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : T.Admits γ) : (T.withCurves γ h).IsGeneric ↔ T.IsGenericOff γ fun _ => ∅ := by
  rw [isGeneric_iff_isGenericOff]
  rw [show (T.withCurves γ h).curve = γ from funext (curve_withCurves h)]
  exact ⟨fun g => ⟨g.immersed, g.transverse, g.double⟩,
    fun g => ⟨g.immersed, g.transverse, g.double⟩⟩

/-- The ends of a smooth family of generic tangles have isotopic diagrams. -/
theorem isDiagramIsotopic_of_family {γ : T.Component → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ c, ContDiff ℝ ∞ (γ c))
    (hadm : ∀ s ∈ Icc (0 : ℝ) 1, T.Admits fun c t => γ c (s, t))
    (hgen : ∀ s ∈ Icc (0 : ℝ) 1, T.IsGenericOff (fun c t => γ c (s, t)) fun _ => ∅) :
    (T.withCurves _ (hadm 0 ⟨le_rfl, zero_le_one⟩)).IsDiagramIsotopic
      (T.withCurves _ (hadm 1 ⟨zero_le_one, le_rfl⟩)) := by
  let F : ℝ → Tangle n m := fun s =>
    T.withCurves _ (hadm (projIcc 0 1 zero_le_one s) (projIcc 0 1 zero_le_one s).2)
  have hproj : Continuous fun p : ℝ × ℝ => (((projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ)), p.2) :=
    (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd
  refine ⟨F, T.numArcs, T.numCircles, fun _ => Equiv.refl _, fun _ => Equiv.refl _,
    fun i => ?_, fun i => ?_, fun s _ => (isGeneric_withCurves_iff _).2
      (hgen _ (projIcc 0 1 zero_le_one s).2), ?_, ?_⟩
  · exact ((continuous_prodMk_deriv (hγ (.inl i))).comp hproj).continuousOn
  · exact ((continuous_prodMk_deriv (hγ (.inr i))).comp hproj).continuousOn
  · simp only [F, projIcc_left]
  · simp only [F, projIcc_right]

namespace Motion

variable (H : T.Motion)

lemma contDiff_family (c : T.Component) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => H.curve c (p.1, p.2) := H.contDiff c

lemma isGeneric_member_iff {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    (H.member hu).IsGeneric ↔ T.IsGenericOff (fun c t => H.curve c (u, t)) fun _ => ∅ :=
  isGeneric_withCurves_iff _

variable {H}

/-- Generic members joined by generic members have isotopic diagrams. -/
theorem reidemeisterEquiv_of_segment {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hgen : ∀ u, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ∈ uIcc a b → (H.member hu).IsGeneric) :
    (H.member ha).ReidemeisterEquiv (H.member hb) := by
  let γ : T.Component → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun c p =>
    H.curve c (a + p.1 * (b - a), p.2)
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ uIcc a b := fun s hs =>
    (convex_uIcc a b).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hs
  have hI : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    uIcc_subset_Icc ha hb (hmem s hs)
  have h := isDiagramIsotopic_of_family (γ := γ)
    (fun c => (H.contDiff c).comp ((contDiff_const.add (contDiff_fst.mul contDiff_const)).prodMk
      contDiff_snd))
    (fun s hs => H.admits _ (hI s hs))
    (fun s hs => (H.isGeneric_member_iff _).1 (hgen _ (hI s hs) (hmem s hs)))
  refine .rel _ _ ⟨hgen a ha left_mem_uIcc, hgen b hb right_mem_uIcc, Or.inl ?_⟩
  convert h using 2 <;> simp [member, γ]

/-- Members near a generic one are generic, with equivalent diagrams. -/
theorem exists_nhds_of_isGeneric {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hg : (H.member hτ).IsGeneric) :
    ∃ U ∈ 𝓝 τ, (∀ u ∈ U, ∀ hu : u ∈ Icc (0 : ℝ) 1, (H.member hu).IsGeneric) ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1),
        (H.member hu).ReidemeisterEquiv (H.member hv) := by
  have hev := (tendsToCurves_nhds (f := fun u c t => H.curve c (u, t)) H.contDiff_family τ).mono
    (nhdsWithin_le_nhds (s := Icc (0 : ℝ) 1)) |>.eventually_isGenericOff (H.admits τ hτ)
      (Eventually.of_forall fun u c => (H.contDiff_apply c u).differentiable (by simp))
      (eventually_nhdsWithin_of_forall fun u hu i => (H.admits u hu).periodic i)
      (fun _ => isOpen_empty) ((H.isGeneric_member_iff hτ).1 hg)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 hev)
  have hgen : ∀ u ∈ Metric.ball τ ε, ∀ hu : u ∈ Icc (0 : ℝ) 1, (H.member hu).IsGeneric :=
    fun u hu huI => (H.isGeneric_member_iff huI).2 (hball u hu huI)
  exact ⟨_, Metric.ball_mem_nhds τ hε, hgen, fun u hu v hv huI hvI =>
    reidemeisterEquiv_of_segment huI hvI fun w hwI hw =>
      hgen w ((convex_ball τ ε).ordConnected.uIcc_subset hu hv hw) hwI⟩

/-- If near every time the members at other times are generic and the generic ones are
equivalent, the generic ends are equivalent. -/
theorem reidemeisterEquiv_of_forall
    (hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ U ∈ 𝓝 τ,
      (∀ u ∈ U, ∀ hu : u ∈ Icc (0 : ℝ) 1, u ≠ τ → (H.member hu).IsGeneric) ∧
      ∀ u ∈ U, ∀ v ∈ U, ∀ (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1),
        (H.member hu).IsGeneric → (H.member hv).IsGeneric →
          (H.member hu).ReidemeisterEquiv (H.member hv))
    {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1} {h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1}
    (hg₀ : (H.member h₀).IsGeneric) (hg₁ : (H.member h₁).IsGeneric) :
    (H.member h₀).ReidemeisterEquiv (H.member h₁) := by
  -- `P τ`: the first member is equivalent to the generic members near `τ`
  let P : ℝ → Prop := fun τ => ∀ᶠ σ in 𝓝 τ, ∀ hσ : σ ∈ Icc (0 : ℝ) 1,
    (H.member hσ).IsGeneric → (H.member h₀).ReidemeisterEquiv (H.member hσ)
  have hP₀ : P 0 := by
    obtain ⟨U, hU, -, heq⟩ := hloc 0 h₀
    exact eventually_of_mem hU fun σ hσ hσ' => heq 0 (mem_of_mem_nhds hU) σ hσ h₀ hσ' hg₀
  have hcst : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᶠ σ in 𝓝[Icc 0 1] τ, P τ ↔ P σ := by
    intro τ hτ
    obtain ⟨U, hU, hgen, heq⟩ := hloc τ hτ
    have key : ∀ σ ∈ interior U, σ ∈ Icc (0 : ℝ) 1 → (P σ ↔ ∀ ρ ∈ U, ∀ hρ : ρ ∈ Icc (0 : ℝ) 1,
        (H.member hρ).IsGeneric → (H.member h₀).ReidemeisterEquiv (H.member hρ)) := by
      intro σ hσU hσ
      refine ⟨fun hPσ ρ hρU hρ hgρ => ?_, fun h => eventually_of_mem
        (isOpen_interior.mem_nhds hσU) fun ρ hρ => h ρ (interior_subset hρ)⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hPσ.and (isOpen_interior.mem_nhds hσU))
      set a := max 0 (σ - ε / 2) with ha
      set b := min 1 (σ + ε / 2) with hb
      have hlt : a < b := by
        simp only [ha, hb, max_lt_iff, lt_min_iff]
        refine ⟨⟨zero_lt_one, ?_⟩, ?_, ?_⟩ <;> linarith [hσ.1, hσ.2]
      have hsub : Icc a b ⊆ Metric.ball σ ε ∩ Icc (0 : ℝ) 1 := fun x hx => by
        simp only [ha, hb, mem_Icc, max_le_iff, le_min_iff] at hx
        rw [Real.ball_eq_Ioo]
        exact ⟨⟨by linarith, by linarith⟩, hx.1.1, hx.2.1⟩
      obtain ⟨ρ', hρ', hne⟩ : ∃ x ∈ Icc a b, x ≠ τ := by
        by_cases h : a = τ
        · exact ⟨b, right_mem_Icc.2 hlt.le, h ▸ hlt.ne'⟩
        · exact ⟨a, left_mem_Icc.2 hlt.le, h⟩
      obtain ⟨hρ'b, hρ'I⟩ := hsub hρ'
      obtain ⟨hPρ', hρ'U⟩ := hball ρ' hρ'b
      have hg' := hgen ρ' (interior_subset hρ'U) hρ'I hne
      exact .trans _ _ _ (hPρ' hρ'I hg')
        (heq ρ' (interior_subset hρ'U) ρ hρU hρ'I hρ hg' hgρ)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU), self_mem_nhdsWithin]
      with σ hσU hσ
    exact (key τ (mem_interior_iff_mem_nhds.2 hU) hτ).trans (key σ hσU hσ).symm
  exact ((isPreconnected_Icc.induction₂ (fun σ τ => P σ ↔ P τ) hcst
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) h₀ h₁).1 hP₀).self_of_nhds
      h₁ hg₁

end Motion

end Tangle

end Canon

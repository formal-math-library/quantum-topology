import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Regular

/-!
# Isotopies as moving links

An ambient isotopy moves a link through a smooth family of links. If every time of a family is
joined to the times near it by steps, so are its two ends.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

namespace CurveFamily

/-- The links into which an ambient isotopy moves `L`. -/
def ofIsotopy (L : Link) (ψ : AmbientIsotopy) : CurveFamily where
  numComponents := L.numComponents
  plane i z := (ψ.toFun z.1 (L.curve i z.2) 0, ψ.toFun z.1 (L.curve i z.2) 1)
  height i z := ψ.toFun z.1 (L.curve i z.2) 2
  contDiff_plane i :=
    have hc := fun j => contDiff_euclidean.1
      (ψ.smooth.comp (contDiff_fst.prodMk ((L.smooth i).comp contDiff_snd))) j
    (hc 0).prodMk (hc 1)
  contDiff_height i := contDiff_euclidean.1
    (ψ.smooth.comp (contDiff_fst.prodMk ((L.smooth i).comp contDiff_snd))) 2
  periodic_plane i τ t := by simp only [L.periodic i t]
  periodic_height i τ t := by simp only [L.periodic i t]
  injective τ _ i j s t hp hh := by
    obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 hp
    refine L.eq_imp i j s t ((Function.LeftInverse.injective (ψ.left_inv τ)) ?_)
    ext k
    fin_cases k
    exacts [h₀, h₁, hh]
  immersed τ _ i t := by
    by_contra! h
    have hc : ContDiff ℝ ∞ fun z : ℝ × ℝ => ψ.toFun z.1 (L.curve i z.2) :=
      ψ.smooth.comp (contDiff_fst.prodMk ((L.smooth i).comp contDiff_snd))
    have hd := hasDerivAt_param (τ := τ) (t := t) (hc.differentiable (by simp) _)
    have h0 : partialParam (fun z : ℝ × ℝ => ψ.toFun z.1 (L.curve i z.2)) (τ, t) = 0 := by
      have hj : ∀ j : Fin 3, partialParam (fun z : ℝ × ℝ => ψ.toFun z.1 (L.curve i z.2) j) (τ, t) =
          partialParam (fun z : ℝ × ℝ => ψ.toFun z.1 (L.curve i z.2)) (τ, t) j := fun j =>
        partialParam_clm (EuclideanSpace.proj (𝕜 := ℝ) j) (hc.differentiable (by simp) _)
      have hcj := fun j => ((contDiff_euclidean.1 hc j).differentiable (by simp)) (τ, t)
      obtain ⟨hp, hh⟩ := h
      rw [partialParam, (hcj 0).fderiv_prodMk (hcj 1)] at hp
      obtain ⟨h₀, h₁⟩ := Prod.ext_iff.1 hp
      ext j
      rw [← hj j]
      fin_cases j
      exacts [h₀, h₁, hh]
    rw [h0] at hd
    have hinv : ContDiff ℝ ∞ (ψ.invFun τ) :=
      ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)
    have := (hinv.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd
    simp only [Function.comp_def, ψ.left_inv, map_zero] at this
    exact L.deriv_ne_zero i t this.deriv

lemma link_ofIsotopy_curve (L : Link) (ψ : AmbientIsotopy) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (i : Fin L.numComponents) (t : ℝ) :
    ((ofIsotopy L ψ).link hτ).curve i t = ψ.toFun τ (L.curve i t) := by
  ext j
  fin_cases j <;> rfl

variable {F : CurveFamily}

/-- If every time is joined to the times near it, the two ends are joined by steps. -/
theorem eqvGen_of_isJoinedAt {κ : Type*} {μ : Fin F.numComponents × ℝ → κ} {free : κ}
    (hF : ∀ τ ∈ Icc (0 : ℝ) 1, F.IsJoinedAt μ free τ) {h₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 1}
    {h₁ : (1 : ℝ) ∈ Icc (0 : ℝ) 1} (hg₀ : (F.link h₀).IsGeneric) (hg₁ : (F.link h₁).IsGeneric) :
    Relation.EqvGen (F.Step μ free) 0 1 := by
  -- `P τ`: the times near `τ` in general position are joined to `0`
  let P : ℝ → Prop := fun τ => ∀ᶠ σ in 𝓝 τ, ∀ hσ : σ ∈ Icc (0 : ℝ) 1,
    (F.link hσ).IsGeneric → Relation.EqvGen (F.Step μ free) 0 σ
  have hP₀ : P 0 := by
    obtain ⟨U, hU, -, heq⟩ := hF 0 h₀
    exact eventually_of_mem hU fun σ hσ hI hg => heq 0 (mem_of_mem_nhds hU) σ hσ h₀ hI hg₀ hg
  have hloc : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ᶠ σ in 𝓝[Icc (0 : ℝ) 1] τ, P τ ↔ P σ := by
    intro τ hτ
    obtain ⟨U, hU, hgen, heq⟩ := hF τ hτ
    -- near a time in `U` some other time is generic, so one such time decides for all of `U`
    have key : ∀ σ ∈ interior U, σ ∈ Icc (0 : ℝ) 1 → (P σ ↔ ∀ ρ ∈ U, ∀ hρ : ρ ∈ Icc (0 : ℝ) 1,
        (F.link hρ).IsGeneric → Relation.EqvGen (F.Step μ free) 0 ρ) := by
      intro σ hσU hσ
      refine ⟨fun hPσ ρ hρU hρ hgρ => ?_, fun h => eventually_of_mem
        (isOpen_interior.mem_nhds hσU) fun ρ hρ => h ρ (interior_subset hρ)⟩
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
        (hPσ.and (isOpen_interior.mem_nhds hσU))
      obtain ⟨ρ', ⟨hρ'σ, hρ'⟩, hne⟩ : ∃ x ∈ Metric.ball σ ε ∩ Icc (0 : ℝ) 1, x ≠ τ := by
        have hlt : max 0 (σ - ε / 2) < min 1 (σ + ε / 2) := by
          simp only [max_lt_iff, lt_min_iff]
          refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hσ.1, hσ.2]
        have hsub : Icc (max 0 (σ - ε / 2)) (min 1 (σ + ε / 2)) ⊆
            Metric.ball σ ε ∩ Icc (0 : ℝ) 1 := fun x hx => by
          simp only [mem_Icc, max_le_iff, le_min_iff] at hx
          rw [Real.ball_eq_Ioo]
          exact ⟨⟨by linarith, by linarith⟩, hx.1.1, hx.2.1⟩
        by_cases h : max 0 (σ - ε / 2) = τ
        · exact ⟨_, hsub (right_mem_Icc.2 hlt.le), h ▸ hlt.ne'⟩
        · exact ⟨_, hsub (left_mem_Icc.2 hlt.le), h⟩
      obtain ⟨hPρ', hρ'U⟩ := hball ρ' hρ'σ
      replace hρ'U : ρ' ∈ U := interior_subset hρ'U
      have hg := hgen ρ' hρ'U hρ' hne
      exact .trans _ _ _ (hPρ' hρ' hg) (heq ρ' hρ'U ρ hρU hρ' hρ hg hgρ)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hU), self_mem_nhdsWithin]
      with σ hσU hσ
    exact (key τ (mem_interior_iff_mem_nhds.2 hU) hτ).trans (key σ hσU hσ).symm
  exact ((isPreconnected_Icc.induction₂ (fun σ τ => P σ ↔ P τ) hloc
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) h₀ h₁).1 hP₀).self_of_nhds
      h₁ hg₁

end CurveFamily

end Canon

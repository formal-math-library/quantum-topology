import Canon.Models.TangleStacking.LevelExtension

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

/-- A smooth `f` with positive horizontal slope agrees on `[-R, R] × [0, 1]` with a smooth `K`
whose horizontal slope is bounded below by a positive constant. -/
theorem exists_extension_on_box {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hpos : ∀ p, 0 < fderiv ℝ f p (1, 0)) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ × ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) K ∧
      (∃ m, 0 < m ∧ ∀ p, m ≤ fderiv ℝ K p (1, 0)) ∧
      ∀ x h, |x| ≤ R → 0 ≤ h → h ≤ 1 → K (x, h) = f (x, h) := by
  set ρ : ℝ → ℝ := heightProfile (3 / 8) (5 / 8) with hρdef
  have hρmem : ∀ h, 0 ≤ ρ h ∧ ρ h ≤ 1 := fun h => heightProfile_mem _ _ h
  have hρc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ρ := contDiff_heightProfile _ _
  set B : ℝ × ℝ → ℝ := fun p => (1 - ρ p.2) * p.1 + ρ p.2 * f (p.1, 4 * p.2 - 3 / 2) with hBdef
  have hρ2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => ρ p.2 := hρc.comp contDiff_snd
  have hsc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => (p.1, 4 * p.2 - 3 / 2) :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).sub contDiff_const)
  have hB : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) B :=
    (((contDiff_const (c := (1 : ℝ))).sub hρ2).mul contDiff_fst).add (hρ2.mul (hf.comp hsc))
  have hfd := differentiable_of_top hf
  have hBpos : ∀ p, 0 < fderiv ℝ B p (1, 0) := by
    rintro ⟨x, h⟩
    have hd : HasDerivAt (fun x => B (x, h))
        ((1 - ρ h) * 1 + ρ h * fderiv ℝ f (x, 4 * h - 3 / 2) (1, 0)) x :=
      ((hasDerivAt_id' x).const_mul (1 - ρ h)).add
        ((hasDerivAt_level hfd x (4 * h - 3 / 2)).const_mul (ρ h))
    rw [(hasDerivAt_level (differentiable_of_top hB) x h).unique hd]
    obtain ⟨h0, h1⟩ := hρmem h
    have := hpos (x, 4 * h - 3 / 2)
    rcases eq_or_lt_of_le h0 with e | e
    · rw [← e]
      simp
    · nlinarith [mul_pos e this]
  have hBid : ∀ x h, h ≤ 3 / 16 ∨ 13 / 16 ≤ h → B (x, h) = x := fun x h hh => by
    have : ρ h = 0 := heightProfile_of_out (by norm_num) (by norm_num) (by
      rcases hh with hh | hh
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith))
    show (1 - ρ h) * x + ρ h * f (x, 4 * h - 3 / 2) = x
    rw [this]
    ring
  obtain ⟨K', hK', ⟨m, hm, hK'pos⟩, hK'B, -⟩ := exists_levelExtension hB hBpos
    (a := 3 / 16) (b := 13 / 16) (by norm_num) (by norm_num) (by norm_num) hBid hR
  have hsc' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => (p.1, (p.2 + 3 / 2) / 4) :=
    contDiff_fst.prodMk ((contDiff_snd.add contDiff_const).div_const _)
  have hK : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℝ × ℝ => K' (p.1, (p.2 + 3 / 2) / 4) :=
    hK'.comp hsc'
  refine ⟨fun p => K' (p.1, (p.2 + 3 / 2) / 4), hK, ⟨m, hm, fun p => ?_⟩, fun x h hx h0 h1 => ?_⟩
  · obtain ⟨x, h⟩ := p
    have e := (hasDerivAt_level (differentiable_of_top hK) x h).unique
      (hasDerivAt_level (differentiable_of_top hK') x ((h + 3 / 2) / 4))
    rw [e]
    exact hK'pos _
  · show K' (x, (h + 3 / 2) / 4) = f (x, h)
    rw [hK'B x _ hx]
    have hρ1 : ρ ((h + 3 / 2) / 4) = 1 :=
      heightProfile_of_mem (by norm_num) (by norm_num) (by linarith) (by linarith)
    show (1 - ρ ((h + 3 / 2) / 4)) * x + ρ ((h + 3 / 2) / 4) * f (x, 4 * ((h + 3 / 2) / 4) - 3 / 2)
      = f (x, h)
    rw [hρ1, show 4 * ((h + 3 / 2) / 4) - 3 / 2 = h by ring]
    ring

end TangleStacking

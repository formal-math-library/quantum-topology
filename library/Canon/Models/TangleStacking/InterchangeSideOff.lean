import Canon.Models.TangleStacking.InterchangeSideRise

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- A point of the side circle of an annulus of `R` on the middle plane that is a point of the
lower or the upper factor of the stacking `A ≫ A'`, placed by `F`, is `(F (k ∓ ¼, ½), 0, ½)` for
a slot `k` of the middle plane. -/
theorem side_circle_seam_value {R A A' : RibbonTangle Lab} {F : ℝ × ℝ → ℝ}
    (hF : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F) (hFpos : ∀ p, 0 < fderiv ℝ F p (1, 0))
    (hA : A.target = A'.source)
    (hsubA : flagMap (lowPlace fun q => F (q.1, q.2 / 2)) '' ⋃ c, A.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    (hsubA' : flagMap (highPlace fun q => F (q.1, (1 + q.2) / 2)) '' ⋃ c, A'.flagsOf c ⊆
      ⋃ c, R.flagsOf c)
    {ε : ℝ} (hεA : StraightAt A ε) (hεA' : StraightAt A' ε) (hε : ε ≤ 1 / 2)
    {j : Fin R.annuli} {z₀ : Circle} (hh : (R.toFun (.inr (j, z₀, 0))).2.2 = 1 / 2)
    (hcase : (∃ W, R.toFun (.inr (j, z₀, 0)) = lowPlace (fun q => F (q.1, q.2 / 2)) (A.toFun W))
      ∨ ∃ W, R.toFun (.inr (j, z₀, 0)) =
        highPlace (fun q => F (q.1, (1 + q.2) / 2)) (A'.toFun W)) :
    ∃ (k : Fin A.target.length) (d : Bool), R.toFun (.inr (j, z₀, 0)) =
      (F ((k : ℝ) + (if d then 1 / 4 else -1 / 4), 1 / 2), 0, 1 / 2) := by
  have hε0 := hεA.1
  have hlow : ∀ W, R.toFun (.inr (j, z₀, 0)) = lowPlace (fun q => F (q.1, q.2 / 2)) (A.toFun W) →
      ∃ (k : Fin A.target.length) (d : Bool), R.toFun (.inr (j, z₀, 0)) =
        (F ((k : ℝ) + (if d then 1 / 4 else -1 / 4), 1 / 2), 0, 1 / 2) := by
    intro W he
    have h1 : (A.toFun W).2.2 = 1 := by
      rw [he] at hh
      simp only [lowPlace] at hh
      linarith
    obtain ⟨k, hk⟩ := side_circle_seam_edge hF hFpos hA hsubA hsubA' hεA hεA' hε he h1
    have hy := (inRow_of_high hεA hε W (by rw [h1]; linarith)).2
    refine ⟨k, ?_⟩
    rcases hk with hk | hk
    · refine ⟨false, ?_⟩
      rw [he]
      simp only [lowPlace, hk, hy, h1, Bool.false_eq_true, if_false]
      norm_num
      ring_nf
    · refine ⟨true, ?_⟩
      rw [he]
      simp only [lowPlace, hk, hy, h1, if_true]
  rcases hcase with ⟨W, he⟩ | ⟨W, he⟩
  · exact hlow W he
  ·
    have h0 : (A'.toFun W).2.2 = 0 := by
      rw [he] at hh
      simp only [highPlace] at hh
      linarith
    have hlen : A.target.length = A'.source.length := congrArg List.length hA
    obtain ⟨⟨k, hk⟩, hy⟩ := inRow_of_low hεA' hε W (by rw [h0]; exact hε0)
    obtain ⟨W₀, hW₀⟩ := exists_of_high hεA hε (Fin.cast hlen.symm k) hk
      (by linarith) le_rfl
    apply hlow W₀
    rw [he, hW₀]
    have hW : A'.toFun W = ((A'.toFun W).1, 0, 0) := Prod.ext rfl (Prod.ext hy h0)
    rw [hW]
    simp only [lowPlace, highPlace]
    norm_num

/-- The side circle of every annulus of `R` leaves the middle plane: on the plane its points would
be among finitely many, so (the circle being connected) one point, against injectivity. -/
theorem interchange_side_off_seam {A B A' B' AA' BB' R : RibbonTangle Lab}
    {F₁ F₂ : ℝ × ℝ → ℝ}
    (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁) (hF₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₂)
    (hP₁ : ∀ p, 0 < fderiv ℝ F₁ p (1, 0)) (hP₂ : ∀ p, 0 < fderiv ℝ F₂ p (1, 0))
    (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hRa : R.IsAssembledFrom ((flagMap (fun p => (F₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, AA'.flagsOf c) ∪ (flagMap (fun p => (F₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, BB'.flagsOf c)))
    (hA : A.target = A'.source) (hB : B.target = B'.source)
    {η : ℝ} (hη2 : 4 * η ≤ 1 / 2) (hεA : StraightAt A (4 * η))
    (hεA' : StraightAt A' (4 * η)) (hεB : StraightAt B (4 * η)) (hεB' : StraightAt B' (4 * η))
    (j : Fin R.annuli) : ∃ z, (R.toFun (.inr (j, z, 0))).2.2 ≠ 1 / 2 := by
  by_contra hall
  push Not at hall
  have hRG := isAssembledFrom_of_isJuxt_stack hAA' hBB' hRa
  set V : Set ℝ := range (fun p : (Fin A.target.length × Bool) ⊕ (Fin B.target.length × Bool) =>
    match p with
    | .inl (k, d) => F₁ ((k : ℝ) + (if d then 1 / 4 else -1 / 4), 1 / 2)
    | .inr (k, d) => F₂ ((k : ℝ) + (if d then 1 / 4 else -1 / 4), 1 / 2)) with hVdef
  have hV : V.Finite := Set.finite_range _
  have hval : ∀ z, (R.toFun (.inr (j, z, 0))).1 ∈ V ∧ (R.toFun (.inr (j, z, 0))).2.1 = 0 := by
    intro z
    rcases const_mem_of_isAssembledFrom hRG (.inr (j, z, 0)) with (h | h) | (h | h)
    · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image h
      obtain ⟨k, d, e⟩ := side_circle_seam_value hF₁ hP₁ hA
        (fun q hq => hRG.1 (Or.inl (Or.inl hq))) (fun q hq => hRG.1 (Or.inr (Or.inl hq)))
        hεA hεA' hη2 (hall z) (Or.inl ⟨W, hW⟩)
      rw [e]
      exact ⟨⟨.inl (k, d), rfl⟩, rfl⟩
    · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image h
      obtain ⟨k, d, e⟩ := side_circle_seam_value hF₂ hP₂ hB
        (fun q hq => hRG.1 (Or.inl (Or.inr hq))) (fun q hq => hRG.1 (Or.inr (Or.inr hq)))
        hεB hεB' hη2 (hall z) (Or.inl ⟨W, hW⟩)
      rw [e]
      exact ⟨⟨.inr (k, d), rfl⟩, rfl⟩
    · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image h
      obtain ⟨k, d, e⟩ := side_circle_seam_value hF₁ hP₁ hA
        (fun q hq => hRG.1 (Or.inl (Or.inl hq))) (fun q hq => hRG.1 (Or.inr (Or.inl hq)))
        hεA hεA' hη2 (hall z) (Or.inr ⟨W, hW⟩)
      rw [e]
      exact ⟨⟨.inl (k, d), rfl⟩, rfl⟩
    · obtain ⟨W, hW, -⟩ := exists_of_const_mem_image h
      obtain ⟨k, d, e⟩ := side_circle_seam_value hF₂ hP₂ hB
        (fun q hq => hRG.1 (Or.inl (Or.inr hq))) (fun q hq => hRG.1 (Or.inr (Or.inr hq)))
        hεB hεB' hη2 (hall z) (Or.inr ⟨W, hW⟩)
      rw [e]
      exact ⟨⟨.inr (k, d), rfl⟩, rfl⟩
  have hcont : Continuous fun z : Circle => (R.toFun (.inr (j, z, 0))).1 :=
    continuous_fst.comp (R.toFun.continuous.comp (continuous_inr.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const))))
  have hS : IsPreconnected (range Circle.exp) := isPreconnected_range Circle.exp.continuous
  have hconst : (R.toFun (.inr (j, Circle.exp Real.pi, 0))).1 =
      (R.toFun (.inr (j, Circle.exp 0, 0))).1 :=
    hS.constant_of_mapsTo hV.isDiscrete hcont.continuousOn (fun z _ => (hval z).1) ⟨_, rfl⟩
      ⟨_, rfl⟩
  have heq : R.toFun (.inr (j, Circle.exp Real.pi, 0)) = R.toFun (.inr (j, Circle.exp 0, 0)) :=
    Prod.ext hconst (Prod.ext ((hval _).2.trans (hval _).2.symm)
      ((hall _).trans (hall _).symm))
  have := R.isEmbedding.injective heq
  simp only [Sum.inr.injEq, Prod.mk.injEq, and_true, true_and] at this
  rw [Circle.exp_zero, Circle.exp_eq_one] at this
  obtain ⟨m, hm⟩ := this
  have hpi := Real.pi_pos
  have h2 : (2 * m - 1 : ℝ) * Real.pi = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h' | h'
  · have : (2 * m - 1 : ℤ) = 0 := by exact_mod_cast h'
    omega
  · linarith

end TangleStacking

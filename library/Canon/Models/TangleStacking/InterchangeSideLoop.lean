import Canon.Models.TangleStacking.SeamFamily
import Canon.Models.TangleStacking.AnnulusSideLoop

open Set
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The side loop of every annulus of `R` is carried piecewise to forward paths by the
reparametrisation induced by the level map of the interchange law. -/
theorem interchange_sideLoopForward {A B A' B' AB A'B' L AA' BB' R : RibbonTangle Lab}
    {f₁ f₂ f₁' f₂' F₁ F₂ φ : ℝ × ℝ → ℝ} {gAB gA'B' : C(ℝ, ℝ)}
    (hf₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁) (hf₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂)
    (hf₁' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₁')
    (hf₂' : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f₂')
    (hF₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₁) (hF₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) F₂)
    (hp₁ : ∀ p, 0 < fderiv ℝ f₁ p (1, 0)) (hp₂ : ∀ p, 0 < fderiv ℝ f₂ p (1, 0))
    (hp₁' : ∀ p, 0 < fderiv ℝ f₁' p (1, 0)) (hp₂' : ∀ p, 0 < fderiv ℝ f₂' p (1, 0))
    (hP₁ : ∀ p, 0 < fderiv ℝ F₁ p (1, 0)) (hP₂ : ∀ p, 0 < fderiv ℝ F₂ p (1, 0))
    (hs₁ : ∀ x, f₁ ((A.toFun x).1, (A.toFun x).2.2) < gAB (A.toFun x).2.2)
    (hs₂ : ∀ x, gAB (B.toFun x).2.2 < f₂ ((B.toFun x).1, (B.toFun x).2.2))
    (hs₁' : ∀ x, f₁' ((A'.toFun x).1, (A'.toFun x).2.2) < gA'B' (A'.toFun x).2.2)
    (hs₂' : ∀ x, gA'B' (B'.toFun x).2.2 < f₂' ((B'.toFun x).1, (B'.toFun x).2.2))
    (hABa : AB.IsAssembledFrom ((flagMap (fun p => (f₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A.flagsOf c) ∪ (flagMap (fun p => (f₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B.flagsOf c)))
    (hA'B'a : A'B'.IsAssembledFrom ((flagMap (fun p => (f₁' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, A'.flagsOf c) ∪ (flagMap (fun p => (f₂' (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, B'.flagsOf c)))
    (hL : AB.IsStacking A'B' L) (hAA' : A.IsStacking A' AA') (hBB' : B.IsStacking B' BB')
    (hRa : R.IsAssembledFrom ((flagMap (fun p => (F₁ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, AA'.flagsOf c) ∪ (flagMap (fun p => (F₂ (p.1, p.2.2), p.2.1, p.2.2)) ''
      ⋃ c, BB'.flagsOf c)))
    (hA : A.target = A'.source) (hB : B.target = B'.source)
    (hABt : AB.target = A.target ++ B.target) (hA'B's : A'B'.source = A'.source ++ B'.source)
    {η : ℝ} (hη : 0 < η) (hη2 : 4 * η ≤ 1 / 2) (hεA : StraightAt A (4 * η))
    (hεA' : StraightAt A' (4 * η)) (hεB : StraightAt B (4 * η)) (hεB' : StraightAt B' (4 * η))
    (hεAB : StraightAt AB (4 * η)) (hεA'B' : StraightAt A'B' (4 * η))
    (eA : ∀ x, φ (F₁ ((AA'.toFun x).1, (AA'.toFun x).2.2), (AA'.toFun x).2.2) =
      seamBlend f₁ f₁' 0 η ((AA'.toFun x).1, (AA'.toFun x).2.2))
    (eB : ∀ y, φ (F₂ ((BB'.toFun y).1, (BB'.toFun y).2.2), (BB'.toFun y).2.2) =
      seamBlend f₂ f₂' (A.target.length : ℝ) η ((BB'.toFun y).1, (BB'.toFun y).2.2))
    (j : Fin R.annuli) (j' : Fin L.annuli) (ρ : Circle × I ≃ₜ Circle × I)
    (hρ : ∀ q, levelMap φ (R.toFun (.inr (j, q))) = L.toFun (.inr (j', ρ q))) :
    SideLoopForward ρ := by
  have hLG := isAssembledFrom_of_isStacking_juxt hABa hA'B'a hL
  have hRG := isAssembledFrom_of_isJuxt_stack hAA' hBB' hRa
  have hlenA : A.target.length = A'.source.length := congrArg List.length hA
  have hrowA : ∀ h, 1 - 4 * η < h → h ≤ 1 → ∀ k : Fin A.target.length,
      f₁ ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + 0 ∧
        f₁ ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + 0 := fun h hh h1 k => by
    obtain ⟨-, hl, hr⟩ :=
      (juxt_row_high hf₁ hf₂ hp₁ hp₂ hs₁ hs₂ hABa hABt hεA hεB hεAB hη2 hh h1).1 k
    exact ⟨by rw [hl]; ring, by rw [hr]; ring⟩
  have hrowB : ∀ h, 1 - 4 * η < h → h ≤ 1 → ∀ k : Fin B.target.length,
      f₂ ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + (A.target.length : ℝ) ∧
        f₂ ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + (A.target.length : ℝ) := fun h hh h1 k => by
    obtain ⟨-, hl, hr⟩ :=
      (juxt_row_high hf₁ hf₂ hp₁ hp₂ hs₁ hs₂ hABa hABt hεA hεB hεAB hη2 hh h1).2 k
    refine ⟨by rw [hl]; push_cast; ring, by rw [hr]; push_cast; ring⟩
  have hrowA' : ∀ h, 0 ≤ h → h < 4 * η → ∀ k : Fin A'.source.length,
      f₁' ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + 0 ∧
        f₁' ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + 0 := fun h h0 hh k => by
    obtain ⟨-, hl, hr⟩ :=
      (juxt_row_low hf₁' hf₂' hp₁' hp₂' hs₁' hs₂' hA'B'a hA'B's hεA' hεB' hεA'B' hη2 h0 hh).1 k
    exact ⟨by rw [hl]; ring, by rw [hr]; ring⟩
  have hrowB' : ∀ h, 0 ≤ h → h < 4 * η → ∀ k : Fin B'.source.length,
      f₂' ((k : ℝ) - 1 / 4, h) = (k : ℝ) - 1 / 4 + (A.target.length : ℝ) ∧
        f₂' ((k : ℝ) + 1 / 4, h) = (k : ℝ) + 1 / 4 + (A.target.length : ℝ) :=
    fun h h0 hh k => by
      obtain ⟨-, hl, hr⟩ :=
        (juxt_row_low hf₁' hf₂' hp₁' hp₂' hs₁' hs₂' hA'B'a hA'B's hεA' hεB' hεA'B' hη2 h0 hh).2 k
      refine ⟨by rw [hl, hlenA]; push_cast; ring, by rw [hr, hlenA]; push_cast; ring⟩
  set θ : C(I, ℝ) := ⟨fun w => 2 * Real.pi * (w : ℝ), by fun_prop⟩ with hθdef
  have hθ : Monotone θ := fun w w' hww' => by
    have : (w : ℝ) ≤ w' := hww'
    have := Real.pi_pos
    show 2 * Real.pi * (w : ℝ) ≤ 2 * Real.pi * (w' : ℝ)
    nlinarith
  set γ : I → (Fin R.bands × I × I) ⊕ (Fin R.annuli × Circle × I) :=
    fun v => .inr (j, Circle.exp (θ v), (ContinuousMap.const I (0 : I)) v) with hγ
  have hq : (R.toFun ∘ γ, R.label (.inr j)) ∈ ⋃ c, R.flagsOf c :=
    mem_iUnion.2 ⟨.inr j, γ, ⟨θ, ContinuousMap.const I 0, hθ, monotone_const, rfl⟩, rfl⟩
  obtain ⟨m, u, hu, h0, h1, hp⟩ := hRG.2 _ hq
  refine ⟨m, u, hu, h0, h1, fun i => ?_⟩
  set pw := pieceParam (u i.castSucc) (u i.succ) with hpw
  have hRγ : ∀ v, R.toFun (.inr (j, Circle.exp (2 * Real.pi * (pw v : ℝ)), 0)) =
      R.toFun (γ (pw v)) := fun v => rfl
  rcases hp i with (h | h) | (h | h)
  · obtain ⟨q₀, hq₀, e⟩ := h
    obtain ⟨c, γ₀, hγ₀, rfl⟩ := mem_iUnion.1 hq₀
    have he : ∀ v, lowPlace (fun q => F₁ (q.1, q.2 / 2)) (A.toFun (γ₀ v)) =
        R.toFun (γ (pw v)) := fun v => congrFun (congrArg Prod.fst e) v
    obtain ⟨c', γ', hγ', e'⟩ := mem_iUnion.1
      (hLG.1 (Or.inl (Or.inl ⟨_, mem_iUnion.2 ⟨c, γ₀, hγ₀, rfl⟩, rfl⟩)))
    exact forward_piece_of_flag (M := levelMap φ) (θ := θ) (s := ContinuousMap.const I 0)
      (pw := pw) hρ hγ' (fun v => by
        have e'v : L.toFun (γ' v) = lowPlace f₁ (A.toFun (γ₀ v)) :=
          (congrFun (congrArg Prod.fst e') v).symm
        rw [e'v]
        show _ = levelMap φ (R.toFun (γ (pw v)))
        rw [← he v]
        exact (side_circle_low_exact hF₁ hP₁ hη hη2 hAA' hA eA
          (fun q hq => hRG.1 (Or.inl (Or.inl hq))) (fun q hq => hRG.1 (Or.inr (Or.inl hq)))
          hεA hεA' hrowA (γ₀ v) (he v).symm).symm)
  · obtain ⟨q₀, hq₀, e⟩ := h
    obtain ⟨c, γ₀, hγ₀, rfl⟩ := mem_iUnion.1 hq₀
    have he : ∀ v, lowPlace (fun q => F₂ (q.1, q.2 / 2)) (B.toFun (γ₀ v)) =
        R.toFun (γ (pw v)) := fun v => congrFun (congrArg Prod.fst e) v
    obtain ⟨c', γ', hγ', e'⟩ := mem_iUnion.1
      (hLG.1 (Or.inl (Or.inr ⟨_, mem_iUnion.2 ⟨c, γ₀, hγ₀, rfl⟩, rfl⟩)))
    exact forward_piece_of_flag (M := levelMap φ) (θ := θ) (s := ContinuousMap.const I 0)
      (pw := pw) hρ hγ' (fun v => by
        have e'v : L.toFun (γ' v) = lowPlace f₂ (B.toFun (γ₀ v)) :=
          (congrFun (congrArg Prod.fst e') v).symm
        rw [e'v]
        show _ = levelMap φ (R.toFun (γ (pw v)))
        rw [← he v]
        exact (side_circle_low_exact hF₂ hP₂ hη hη2 hBB' hB eB
          (fun q hq => hRG.1 (Or.inl (Or.inr hq))) (fun q hq => hRG.1 (Or.inr (Or.inr hq)))
          hεB hεB' hrowB (γ₀ v) (he v).symm).symm)
  · obtain ⟨q₀, hq₀, e⟩ := h
    obtain ⟨c, γ₀, hγ₀, rfl⟩ := mem_iUnion.1 hq₀
    have he : ∀ v, highPlace (fun q => F₁ (q.1, (1 + q.2) / 2)) (A'.toFun (γ₀ v)) =
        R.toFun (γ (pw v)) := fun v => congrFun (congrArg Prod.fst e) v
    obtain ⟨c', γ', hγ', e'⟩ := mem_iUnion.1
      (hLG.1 (Or.inr (Or.inl ⟨_, mem_iUnion.2 ⟨c, γ₀, hγ₀, rfl⟩, rfl⟩)))
    exact forward_piece_of_flag (M := levelMap φ) (θ := θ) (s := ContinuousMap.const I 0)
      (pw := pw) hρ hγ' (fun v => by
        have e'v : L.toFun (γ' v) = highPlace f₁' (A'.toFun (γ₀ v)) :=
          (congrFun (congrArg Prod.fst e') v).symm
        rw [e'v]
        show _ = levelMap φ (R.toFun (γ (pw v)))
        rw [← he v]
        exact (side_circle_high_exact hF₁ hP₁ hη hη2 hAA' hA eA
          (fun q hq => hRG.1 (Or.inl (Or.inl hq))) (fun q hq => hRG.1 (Or.inr (Or.inl hq)))
          hεA hεA' hrowA' (γ₀ v) (he v).symm).symm)
  · obtain ⟨q₀, hq₀, e⟩ := h
    obtain ⟨c, γ₀, hγ₀, rfl⟩ := mem_iUnion.1 hq₀
    have he : ∀ v, highPlace (fun q => F₂ (q.1, (1 + q.2) / 2)) (B'.toFun (γ₀ v)) =
        R.toFun (γ (pw v)) := fun v => congrFun (congrArg Prod.fst e) v
    obtain ⟨c', γ', hγ', e'⟩ := mem_iUnion.1
      (hLG.1 (Or.inr (Or.inr ⟨_, mem_iUnion.2 ⟨c, γ₀, hγ₀, rfl⟩, rfl⟩)))
    exact forward_piece_of_flag (M := levelMap φ) (θ := θ) (s := ContinuousMap.const I 0)
      (pw := pw) hρ hγ' (fun v => by
        have e'v : L.toFun (γ' v) = highPlace f₂' (B'.toFun (γ₀ v)) :=
          (congrFun (congrArg Prod.fst e') v).symm
        rw [e'v]
        show _ = levelMap φ (R.toFun (γ (pw v)))
        rw [← he v]
        exact (side_circle_high_exact hF₂ hP₂ hη hη2 hBB' hB eB
          (fun q hq => hRG.1 (Or.inl (Or.inr hq))) (fun q hq => hRG.1 (Or.inr (Or.inr hq)))
          hεB hεB' hrowB' (γ₀ v) (he v).symm).symm)

end TangleStacking

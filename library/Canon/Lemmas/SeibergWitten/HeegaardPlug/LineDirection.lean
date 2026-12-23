/-
The direction of the fields that follow a holomorphic disc, in coordinates along lines.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuideLength
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStripFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineStructure
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestingField

/-!
# The direction of a guided field

Fields that follow a holomorphic disc are known in the coordinates along the lines behind the pages,
up to their length. We show that the direction of such a field depends smoothly on the point and the
time, also where the lines leave the pages.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.contDiffOn_direction`: the direction.
-/

open Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField.IsGuided

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {G : ℝ → ExactField o} {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ}
  {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- **The direction of a guided field** `v` in the coordinates of the lines: it is smooth on the
open set of the points near which `v` is the direction of the field. -/
theorem contDiffOn_direction [T2Space M] (h : N.IsGuided K κ ℓ η q G ξ V) (hμ : 0 < μ) (hδ : 0 < δ)
    (j : Fin g ⊕ Fin g) (hν : ContDiffOn ℝ ∞ (N.turn j) ({z | |z.im| < δ} ×ˢ univ))
    {v : ℝ → M → Fin 3 → ℝ} (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {U : ℝ × ℂ × ℝ → ℂ × ℝ}
    (hU : ∀ x, U x = if x.2.2 ≤ 0 then (0, 1)
      else (√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x) {W : Set (ℝ × ℂ × ℝ)}
    (hW : ∀ x, x ∈ W ↔ x.2 ∈ lineDomain δ μ (-δ) (N.delay j) ∧
      (x.2.2 < 0 ∨ |x.2.1.im| < η * N.height j x.2.2) ∧
      ∀ᶠ y : ℝ × M in 𝓝 (x.1, N.line j x.2), ∃ k : ℝ, 0 < k ∧ (G y.1).field y.2 = k • v y.1 y.2) :
    IsOpen W ∧ ContDiffOn ℝ ∞ U W ∧ ∀ x ∈ W, |x.2.1.im| < δ ∧
      N.IsLineMap (-zeroSign j) (N.turn j x.2) (N.line j) x.2 ∧
      N.vector (v x.1 (N.line j x.2)) (N.line j x.2) =
        -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) x.2 (U x) := by
  have hσ : -zeroSign j = 1 ∨ -zeroSign j = -1 := by cases j <;> simp [zeroSign]
  have hσσ : -zeroSign j * -zeroSign j = 1 := by rcases hσ with h1 | h1 <;> rw [h1] <;> norm_num
  have hD := N.lt_delay j
  have hstrip (x) (hx : x ∈ W) (ht : 0 < x.2.2) : x.2 ∈ N.strip η j := by
    obtain ⟨h1, h2, -⟩ := (hW x).1 hx
    exact ⟨⟨ht, h1.1.2⟩, h2.resolve_left ht.not_gt⟩
  have hL (x) (hx : x ∈ W) : N.IsLineMap (-zeroSign j) (N.turn j x.2) (N.line j) x.2 := by
    rcases lt_or_ge 0 x.2.2 with ht | ht
    · exact h.isLineMap j x.2 (hstrip x hx ht)
    · obtain ⟨h1, -⟩ := (hW x).1 hx
      have h2 : N.turn j x.2 = ν j (x.2.1, x.2.2 / μ) := if_pos (ht.trans_lt hμ)
      rw [h2]
      exact N.isLineMap j x.2.1 x.2.2 ⟨h1.1.1, by linarith⟩ h1.2
  have hGN (s : ℝ) (u : Fin 3 → ℝ) (y : M) : (G s).vector u y = N.vector u y := by
    simp only [ExactField.vector, h.frame_eq s]
  -- the length of the field
  have hk (x) (hx : x ∈ W) : (G x.1).field (N.line j x.2) =
      √((G x.1).field (N.line j x.2) ⬝ᵥ (G x.1).field (N.line j x.2)) • v x.1 (N.line j x.2) ∧
        0 < (G x.1).field (N.line j x.2) ⬝ᵥ (G x.1).field (N.line j x.2) := by
    obtain ⟨k, hk, h1⟩ := ((hW x).1 hx).2.2.self_of_nhds
    have h2 : (G x.1).field (N.line j x.2) ⬝ᵥ (G x.1).field (N.line j x.2) = k * k := by
      rw [h1, smul_dotProduct, dotProduct_smul, hv1, smul_eq_mul, smul_eq_mul, mul_one]
    rw [h2, Real.sqrt_mul_self hk.le]
    exact ⟨h1, mul_pos hk hk⟩
  -- behind the pages
  have hpos (x) (hx : x ∈ W) (ht : 0 < x.2.2) : 0 < turnSq (N.turn j x.2) (V j x) ∧
      N.vector (v x.1 (N.line j x.2)) (N.line j x.2) = -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3)
        (N.line j) x.2 ((√(turnSq (N.turn j x.2) (V j x)))⁻¹ • V j x) := by
    have h1 := h.vector_field j x.1 x.2 (hstrip x hx ht)
    have h2 := (hL x hx).dotProduct_eq_turnSq (h.frame_eq _) hσ (hL x hx).im_pos h1
    obtain ⟨h3, h4⟩ := hk x hx
    rw [← h2]
    refine ⟨h4, ?_⟩
    have h5 := (Real.sqrt_pos.2 h4).ne'
    rw [hGN, h3, ← N.coord_symm_apply, map_smul, N.coord_symm_apply] at h1
    exact (inv_smul_smul₀ h5 _).symm.trans ((congrArg _ h1).trans
      ((smul_comm _ _ _).trans (congrArg _ (map_smul _ _ _).symm)))
  -- near the page
  have hpage (x) (hx : x ∈ W) (ht : x.2.2 < μ / 16) : U x = (0, 1) ∧
      N.vector (v x.1 (N.line j x.2)) (N.line j x.2) =
        -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) x.2 ((0 : ℂ), (1 : ℝ)) := by
    have h1 := (h.eventually_field_eq_line hμ ((hW x).1 hx).1
      fun h1 => h1.1.not_gt ht).self_of_nhds x.1
    have h2 := (hk x hx).1
    rw [h1, (hL x hx).dotProduct_self, Real.sqrt_one, one_smul] at h2
    have h3 : N.vector (N.field (N.line j x.2)) (N.line j x.2) =
        -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) x.2 ((0 : ℂ), (1 : ℝ)) := by
      refine ((congrArg _ (hL x hx).mfderiv_apply).trans ?_).symm
      rw [smul_smul, hσσ, one_smul]
    refine ⟨?_, h2 ▸ h3⟩
    rw [hU]
    split_ifs with ht0
    · rfl
    · have h4 := h.vector_field j x.1 x.2 (hstrip x hx (not_le.1 ht0))
      rw [hGN, h1, h3] at h4
      have h5 := (((N.isLineStrip j).isLocalDiffeomorphAt (left_ne_zero_of_mul_eq_one hσσ)
        ((hW x).1 hx).1).mfderivToContinuousLinearEquiv (by simp)).injective
          (smul_right_injective _ (left_ne_zero_of_mul_eq_one hσσ) h4)
      have h6 : V j x = (0, 1) := h5.symm
      rw [h6]
      simp [turnSq, quarterTurn]
  have hWo : IsOpen W := by
    obtain ⟨O, hO, hOG⟩ : ∃ O : Set (ℝ × M), IsOpen O ∧ ∀ p, p ∈ O ↔ ∀ᶠ y : ℝ × M in 𝓝 p,
        ∃ k : ℝ, 0 < k ∧ (G y.1).field y.2 = k • v y.1 y.2 :=
      ⟨_, isOpen_setOfPred_eventually_nhds, fun _ => Iff.rfl⟩
    have hh : Continuous (N.height j) := (contDiff_neckHeight H.contDiff_stretch).continuous
    have h1 : IsOpen {x : ℝ × ℂ × ℝ | x.2 ∈ lineDomain δ μ (-δ) (N.delay j) ∧
        (x.2.2 < 0 ∨ |x.2.1.im| < η * N.height j x.2.2)} :=
      ((isOpen_lineDomain _ _ _ _).preimage continuous_snd).inter
        ((isOpen_lt (f := fun x : ℝ × ℂ × ℝ => x.2.2) (by fun_prop) continuous_const).union
          (isOpen_lt (f := fun x : ℝ × ℂ × ℝ => |x.2.1.im|) (by fun_prop) (by fun_prop)))
    have h2 : ContinuousOn (fun x : ℝ × ℂ × ℝ => (x.1, N.line j x.2))
        {x | x.2 ∈ lineDomain δ μ (-δ) (N.delay j) ∧
          (x.2.2 < 0 ∨ |x.2.1.im| < η * N.height j x.2.2)} := fun x hx =>
      (continuousAt_fst.prodMk (((N.isLineStrip j).contMDiffAt x.2 hx.1).continuousAt.comp
        continuousAt_snd)).continuousWithinAt
    convert h2.isOpen_inter_preimage h1 hO using 1
    ext x
    rw [hW, mem_inter_iff, mem_preimage, hOG]
    exact and_assoc.symm
  have hδx (x) (hx : x ∈ W) : |x.2.1.im| < δ :=
    ((hW x).1 hx).1.2.trans_le (mul_exp_max_le hδ.le hμ _)
  refine ⟨hWo, fun x hx => ContDiffAt.contDiffWithinAt ?_, fun x hx => ⟨hδx x hx, hL x hx, ?_⟩⟩
  · rcases lt_or_ge x.2.2 (μ / 16) with ht | ht
    · refine (contDiffAt_const (c := ((0 : ℂ), (1 : ℝ)))).congr_of_eventuallyEq ?_
      filter_upwards [hWo.mem_nhds hx, (isOpen_lt (f := fun x : ℝ × ℂ × ℝ => x.2.2) (by fun_prop)
        continuous_const).mem_nhds ht] with y hy hyt using (hpage y hy hyt).1
    · have ht0 : 0 < x.2.2 := (by positivity : 0 < μ / 16).trans_le ht
      have h1 : W ∩ {x | 0 < x.2.2} ∈ 𝓝 x := (hWo.inter (isOpen_lt continuous_const
        (g := fun x : ℝ × ℂ × ℝ => x.2.2) (by fun_prop))).mem_nhds ⟨hx, ht0⟩
      have h2 : ContDiffAt ℝ ∞ (V j) x := ((h.isGuide j).contDiffOn_field.mono
        fun y hy => ⟨trivial, hstrip y hy.1 hy.2⟩).contDiffAt h1
      have h3 : ContDiffAt ℝ ∞ (fun x : ℝ × ℂ × ℝ => N.turn j x.2) x :=
        (hν.contDiffAt (((isOpen_lt (f := fun z : ℂ => |z.im|) (by fun_prop) continuous_const).prod
          isOpen_univ).mem_nhds ⟨hδx x hx, trivial⟩)).comp x contDiffAt_snd
      have h4 := (contDiffAt_turnSq (hL x hx).im_pos.ne' (V j x)).comp x (h3.prodMk h2)
      have h5 := (hpos x hx ht0).1
      refine (((h4.sqrt h5.ne').inv (Real.sqrt_pos.2 h5).ne').smul h2).congr_of_eventuallyEq ?_
      filter_upwards [h1] with y hy
      exact (hU y).trans (if_neg hy.2.not_ge)
  · rcases lt_or_ge x.2.2 (μ / 16) with ht | ht
    · rw [(hpage x hx ht).1]
      exact (hpage x hx ht).2
    · have ht0 : 0 < x.2.2 := (by positivity : 0 < μ / 16).trans_le ht
      rw [hU, if_neg ht0.not_ge]
      exact (hpos x hx ht0).2

end SeibergWitten.HeegaardPlug.AlignedField.IsGuided

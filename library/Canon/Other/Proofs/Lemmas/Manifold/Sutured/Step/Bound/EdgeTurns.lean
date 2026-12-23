import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Generic
import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves
import Canon.Other.Proofs.Lemmas.Topology.ComponentCount

/-!
# The rims of small turns of a sheet beyond a band

Beyond a straight band the rims of the small turns of a sheet are homeomorphic to that of the
sheet, so they have a bounded number of components.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_forall_card_rim_beyond`
* `Canon.Sutured.Piece.exists_finite_components_sutures`
* `Canon.Sutured.Piece.IsSheet.finite_components_rim`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [T2Space N] [IsManifold (𝓡 3) ∞ N] {P : Piece N} {φ₀ : N → ℂ} {δ : ℝ}

/-- The sutures have finitely many components. -/
theorem exists_finite_components_sutures :
    (range (connectedComponent : P.sutures → Set P.sutures)).Finite := by
  have : CompactSpace P.sutures := isCompact_iff_compactSpace.1 P.isCompact_sutures
  refine (oneManifoldBoundary_pairLevel (f := fun _ : N => (1 : ℝ)) P.isCompactSide.contMDiff
    P.contMDiff_sign contMDiff_const isOpen_univ (C := P.sutures) (by ext x; simp [sutures])
    (fun x hx => P.transverse x hx.1 (by simp [hx.2])) fun x _ h => ?_).finite_components
  exact absurd h one_ne_zero

/-- The rim of a sheet has finitely many components. -/
theorem IsSheet.finite_components_rim (h₀ : P.IsSheet φ₀) :
    (range (connectedComponent : P.rim φ₀ → Set (P.rim φ₀))).Finite := by
  have : CompactSpace (P.rim φ₀) := isCompact_iff_compactSpace.1 (P.isCompact_edge.inter_right
    (isClosed_eq h₀.contMDiff.continuous continuous_const))
  refine (oneManifoldBoundary_pairLevel (f := fun _ : N => (1 : ℝ))
    (O := {y | 0 < (φ₀ y).re}) h₀.contMDiff_im
    P.isCompactSide.contMDiff contMDiff_const
    (isOpen_lt continuous_const (Complex.continuous_re.comp h₀.contMDiff.continuous))
    (C := P.rim φ₀) ?_ (fun x hx => surjective_mfderiv_swap_pair
      (h₀.contMDiff_im.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (h₀.transverse x hx.1 hx.2))
    fun x _ h => absurd h one_ne_zero).finite_components
  ext x
  exact ⟨fun hx => ⟨by simp [hx.2], by simp [hx.2], hx.1, zero_le_one⟩,
    fun ⟨hxW, hi, h0, _⟩ => ⟨h0, h₀.eq_one_of_im_eq_zero h0.ge hi hxW.le⟩⟩

/-- The part of the rim of a small turn where a function is not negative has no more components
than that of the sheet, which are finitely many, if along the rim the function moves with the
height and the sheet fixed. -/
private theorem exists_forall_card_rimPart (h₀ : P.IsSheet φ₀) {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (htr : ∀ x ∈ P.rim φ₀, f x = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v) = 0 ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ₀ y).im) x v) = 0 ∧
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) ≠ 0) :
    ∃ η₂ > (0 : ℝ), η₂ ≤ 1 / 4 ∧ ∃ n : ℕ, ∀ η, |η| < η₂ →
      ∃ hfin : (range (connectedComponent :
        {x | x ∈ P.rim (turnedMap φ₀ η) ∧ 0 ≤ f x} →
          Set {x | x ∈ P.rim (turnedMap φ₀ η) ∧ 0 ≤ f x})).Finite, hfin.toFinset.card ≤ n := by
  set W : Set N := {y | 0 < (φ₀ y).re}
  have hW : IsOpen W :=
    isOpen_lt continuous_const (Complex.continuous_re.comp h₀.contMDiff.continuous)
  set q : N → ℝ := fun y => turn (φ₀ y)
  have hq : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ q W := fun y hy =>
    ((contDiffAt_turn (Complex.mem_slitPlane_iff.2 (Or.inl hy))).contMDiffAt.comp y
      (h₀.contMDiff y)).contMDiffWithinAt
  set G : N → ℝ × ℝ := fun y => (q y, P.height y)
  have hG : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ G W :=
    hq.prodMk_space P.isCompactSide.contMDiff.contMDiffOn
  set C : Set N := {x | x ∈ P.rim φ₀ ∧ 0 ≤ f x}
  have hCW : ∀ x ∈ C, x ∈ W := fun x hx => by simp [W, hx.1.2]
  have hCc : IsCompact C := P.isCompact_edge.of_isClosed_subset
    (((isClosed_eq P.continuous_height continuous_const).inter
      (isClosed_eq h₀.contMDiff.continuous continuous_const)).inter
      (isClosed_le continuous_const hf.continuous)) fun x hx => hx.1.1
  have hC : C = {x | x ∈ W ∧ 0 ≤ f x ∧ G x = 0} := by
    ext x
    refine ⟨fun hx => ⟨hCW x hx, hx.2, by simp [G, q, hx.1.1, hx.1.2, turn]⟩,
      fun ⟨_, hfx, h⟩ => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact ⟨⟨h2, eq_one_of_turn_eq_zero (h₀.norm_eq_one x h2.ge) h1⟩, hfx⟩
  have hh := fun x => (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  have hqd : ∀ x ∈ C, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) q x := fun x hx =>
    (hq.contMDiffAt (hW.mem_nhds (hCW x hx))).mdifferentiableAt (by simp)
  have him := fun x => (h₀.contMDiff_im x).mdifferentiableAt (n := ∞) (by simp)
  have hI : ∀ x ∈ C, ∀ u : TangentSpace (𝓡 3) x,
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ₀ y).im) x u) =
        2 * π * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x u) := fun x hx u => by
    rw [show (fun y => (φ₀ y).im) = fun y => (turnedMap φ₀ 0 y).im by simp [turnedMap],
      (hasMFDerivAt_im_turnedMap h₀.contMDiff (by norm_num)
        (show turnedMap φ₀ 0 x = 1 by simp [turnedMap, hx.1.2])).mfderiv]
    rfl
  have hreg : ∀ x ∈ C, Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x) := fun x hx p => by
    obtain ⟨p₁, p₂⟩ := (show ℝ × ℝ from p)
    obtain ⟨u, hu⟩ := h₀.transverse x hx.1.1 hx.1.2 ((p₂, 2 * π * p₁) : ℝ × ℝ)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hh x) (him x) u).symm.trans hu)
    exact ⟨u, (mfderiv_pair_apply (hqd x hx) (hh x) u).trans (Prod.ext
      (mul_left_cancel₀ Real.two_pi_pos.ne' ((hI x hx u).symm.trans h2)) h1)⟩
  have hregf : ∀ x ∈ C, f x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (G y, f y)) x) := fun x hx hf0 p => by
    obtain ⟨p₁₂, p₃⟩ := (show (ℝ × ℝ) × ℝ from p)
    obtain ⟨u, hu⟩ := hreg x hx p₁₂
    obtain ⟨v, hv1, hv2, hv3⟩ := htr x hx.1 hf0
    have hfd := (hf x).mdifferentiableAt (n := ∞) (by simp)
    set D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) G x
    set F : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x
    have hDv : D v = 0 := (mfderiv_pair_apply (hqd x hx) (hh x) v).trans (Prod.ext
      ((mul_eq_zero.1 ((hI x hx v).symm.trans hv2)).resolve_left Real.two_pi_pos.ne') hv1)
    set u' : EuclideanSpace ℝ (Fin 3) := u
    refine ⟨u' + ((p₃ - F u') / F v) • v, (mfderiv_pair_apply
      ((hG.contMDiffAt (hW.mem_nhds (hCW x hx))).mdifferentiableAt (by simp)) hfd _).trans
      (Prod.ext ?_ ?_)⟩
    · show D (u' + _) = p₁₂
      rw [map_add, map_smul, hDv, smul_zero, add_zero]
      exact hu
    · show F (u' + _) = p₃
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ (show F v ≠ 0 from hv3)]
      ring
  obtain ⟨O, hO, hCO, -, r, hr, hbox⟩ :=
    exists_productBox hW hG hf.contMDiffOn hC hCc hreg hregf
  obtain ⟨e, he, -⟩ := hbox r ⟨hr, le_rfl⟩
  obtain ⟨μ, hμ, hμO⟩ : ∃ μ > (0 : ℝ), ∀ x ∈ P.edge, 0 ≤ f x → ‖φ₀ x - 1‖ < μ → x ∈ O := by
    have hm : Continuous fun x => ‖φ₀ x - 1‖ :=
      (h₀.contMDiff.continuous.sub continuous_const).norm
    have hK : IsCompact ((P.edge ∩ {x | 0 ≤ f x}) \ O) :=
      (P.isCompact_edge.inter_right (isClosed_le continuous_const hf.continuous)).diff hO
    rcases ((P.edge ∩ {x | 0 ≤ f x}) \ O).eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, fun x hx hx' _ => by_contra fun h => (he.le ⟨⟨hx, hx'⟩, h⟩ :)⟩
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn hne hm.continuousOn
      exact ⟨‖φ₀ z - 1‖, norm_pos_iff.2 fun h =>
        hz.2 (hCO ⟨⟨hz.1.1, sub_eq_zero.1 h⟩, hz.1.2⟩), fun x hx hx' h1 =>
        by_contra fun h => (hmin ⟨⟨hx, hx'⟩, h⟩ : ‖φ₀ z - 1‖ ≤ ‖φ₀ x - 1‖).not_gt h1⟩
  have hfinC : (range (connectedComponent : C → Set C)).Finite := by
    have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
    refine (oneManifoldBoundary_pairLevel h₀.contMDiff_im P.isCompactSide.contMDiff hf hW
      (C := C) ?_ (fun x hx => surjective_mfderiv_swap_pair (him x) (hh x)
        (h₀.transverse x hx.1.1 hx.1.2)) fun x hx hf0 p => ?_).finite_components
    · ext x
      exact ⟨fun hx => ⟨hCW x hx, by simp [hx.1.2], hx.1.1, hx.2⟩, fun ⟨hxW, hi, hh0, hfx⟩ =>
        ⟨⟨hh0, h₀.eq_one_of_im_eq_zero hh0.ge hi hxW.le⟩, hfx⟩⟩
    · obtain ⟨⟨p₁, p₂⟩, p₃⟩ := (show (ℝ × ℝ) × ℝ from p)
      obtain ⟨u, hu⟩ := hregf x hx hf0 (((p₁ / (2 * π), p₂), p₃) : (ℝ × ℝ) × ℝ)
      have hfd := (hf x).mdifferentiableAt (n := ∞) (by simp)
      obtain ⟨e1, e3⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply
        ((hG.contMDiffAt (hW.mem_nhds (hCW x hx))).mdifferentiableAt (by simp))
          hfd u).symm.trans hu)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 ((mfderiv_pair_apply (hqd x hx) (hh x) u).symm.trans e1)
      refine ⟨u, (mfderiv_pair_apply ((him x).prodMk_space (hh x)) hfd u).trans (Prod.ext
        ((mfderiv_pair_apply (him x) (hh x) u).trans (Prod.ext ((hI x hx u).trans ?_) e2)) e3)⟩
      rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) q x u) = _ from e1]
      field_simp
  refine ⟨min (min r (1 / 4)) (μ / (2 * π)), lt_min (lt_min hr (by norm_num))
    (div_pos hμ Real.two_pi_pos), (min_le_left _ _).trans (min_le_right _ _),
    hfinC.toFinset.card, fun η hη => ?_⟩
  obtain ⟨hηr, hη4⟩ : |η| < r ∧ |η| < 1 / 4 := lt_min_iff.1 (lt_min_iff.1 hη).1
  have hημ : |η| * (2 * π) < μ := (lt_div_iff₀ Real.two_pi_pos).1 (lt_min_iff.1 hη).2
  have hη2 : |η| < 1 / 2 := hη4.trans (by norm_num)
  have hball : ((η, 0) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := by
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    exact ⟨hηr, by simpa using hr⟩
  set T : Set N := {x | x ∈ P.rim (turnedMap φ₀ η) ∧ 0 ≤ f x}
  have hback : ∀ x : {x | x ∈ O ∧ 0 ≤ f x ∧ G x ∈ ball (0 : ℝ × ℝ) r}, G x.1 = (η, 0) →
      (x : N) ∈ T := fun x hx => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hx
    refine ⟨⟨h2, turnedMap_eq_one_iff.2 ?_⟩, x.2.2.1⟩
    rw [← exp_turn (h₀.norm_eq_one x.1 h2.ge), show turn (φ₀ x.1) = η from h1]
  have hinv : ∀ c : C, G (e.symm (c, ⟨(η, 0), hball⟩)).1 = (η, 0) := fun c => by
    rw [← he, e.apply_symm_apply]
  refine exists_card_components_le (f := fun c : C =>
    (⟨(e.symm (c, ⟨(η, 0), hball⟩)).1, hback _ (hinv c)⟩ : T)) (by fun_prop) (fun x => ?_) hfinC
  have hxq : turn (φ₀ x.1) = η := by
    rw [turnedMap_eq_one_iff.1 x.2.1.2, turn_exp hη2]
  have hxG : G x.1 = (η, 0) := Prod.ext hxq x.2.1.1
  have hxO : x.1 ∈ O := hμO x.1 x.2.1.1 x.2.2 (by
    refine (norm_sub_one_le_turn (h₀.norm_eq_one x.1 (edge_subset_side x.2.1.1))).trans_lt ?_
    rw [hxq]
    linarith)
  set z := e ⟨x.1, hxO, x.2.2, hxG ▸ hball⟩
  refine ⟨z.1, Subtype.ext ?_⟩
  show (e.symm (z.1, ⟨(η, 0), hball⟩)).1 = x.1
  rw [show (z.1, (⟨(η, 0), hball⟩ : ball (0 : ℝ × ℝ) r)) = z from
    Prod.ext rfl (Subtype.ext ((he _).trans hxG).symm), e.symm_apply_apply]

/-- The rims of the small turns of a sheet have a bounded number of components beyond either end
of a straight band. -/
theorem IsSheet.exists_forall_card_rim_beyond (h₀ : P.IsSheet φ₀) (hs : P.IsStraight φ₀ δ) :
    ∃ η₂ > (0 : ℝ), η₂ ≤ 1 / 4 ∧ ∃ n : ℕ, ∀ η, |η| < η₂ → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      ∃ hfin : (range (connectedComponent :
        {x | x ∈ P.rim (turnedMap φ₀ η) ∧ 0 ≤ σ * P.sign x - δ} →
          Set {x | x ∈ P.rim (turnedMap φ₀ η) ∧ 0 ≤ σ * P.sign x - δ})).Finite,
        hfin.toFinset.card ≤ n := by
  have hδ := hs.1
  have key : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ x ∈ P.rim φ₀, σ * P.sign x - δ = 0 →
      ∃ v : EuclideanSpace ℝ (Fin 3),
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x v) = 0 ∧
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ₀ y).im) x v) = 0 ∧
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => σ * P.sign y - δ) x v) ≠ 0 := by
    intro σ hσ x hx hx0
    have hs' : P.sign x = σ * δ := by
      rcases hσ with rfl | rfl <;> linarith
    obtain ⟨γ, hγ0, hγc, hγ⟩ := hs.exists_fibre (x := x) hx.1 (by
      rw [hs']; rcases hσ with rfl | rfl <;> simp [abs_of_pos hδ])
    have hγd := (hγc 0).mdifferentiableAt (n := ∞) (by simp)
    subst hγ0
    set s : Set ℝ := {τ | P.sign (γ 0) + τ ∈ Icc (-δ) δ}
    have h0 : (0 : ℝ) ∈ s := by
      show P.sign (γ 0) + 0 ∈ Icc (-δ) δ
      rcases hσ with rfl | rfl <;> constructor <;> linarith
    have hu : UniqueDiffWithinAt ℝ s 0 := by
      have : s = Icc (-δ - P.sign (γ 0)) (δ - P.sign (γ 0)) := by
        ext τ; simp only [s, mem_ofPred_eq, mem_Icc]; constructor <;> intro h <;>
          constructor <;> linarith [h.1, h.2]
      rw [this]
      exact uniqueDiffOn_Icc (by linarith) 0 (this ▸ h0)
    have hfd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => σ * P.sign y - δ) (γ 0) :=
      (((contMDiff_const (c := σ)).mul P.contMDiff_sign).sub (contMDiff_const (c := δ))
        (γ 0)).mdifferentiableAt (n := ∞) (by simp)
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ), ?_, ?_, ?_⟩
    · exact mfderiv_curve_apply hγd ((P.isCompactSide.contMDiff _).mdifferentiableAt (n := ∞)
        (by simp)) hu h0 (g := fun _ => 0) (fun τ hτ => (hγ τ hτ).1) (hasDerivWithinAt_const ..)
    · exact mfderiv_curve_apply hγd ((h₀.contMDiff_im _).mdifferentiableAt (n := ∞) (by simp))
        hu h0 (g := fun _ => (φ₀ (γ 0)).im) (fun τ hτ => congrArg Complex.im (hγ τ hτ).2.2)
        (hasDerivWithinAt_const ..)
    · have hd : HasDerivWithinAt (fun τ => σ * (P.sign (γ 0) + τ) - δ) σ s 0 := by
        simpa using (((hasDerivWithinAt_id (0 : ℝ) s).const_add (P.sign (γ 0))).const_mul
          σ).sub_const δ
      rw [mfderiv_curve_apply hγd hfd hu h0 (fun τ hτ => by rw [(hγ τ hτ).2.1]) hd]
      rcases hσ with rfl | rfl <;> norm_num
  have hsm : ∀ σ : ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => σ * P.sign y - δ := fun σ =>
    ((contMDiff_const (c := σ)).mul P.contMDiff_sign).sub (contMDiff_const (c := δ))
  obtain ⟨ηa, ha, ha4, na, hna⟩ :=
    exists_forall_card_rimPart h₀ (hsm 1) (key 1 (Or.inl rfl))
  obtain ⟨ηb, hb, -, nb, hnb⟩ :=
    exists_forall_card_rimPart h₀ (hsm (-1)) (key (-1) (Or.inr rfl))
  refine ⟨min ηa ηb, lt_min ha hb, (min_le_left _ _).trans ha4, max na nb, fun η hη σ hσ => ?_⟩
  rcases hσ with rfl | rfl
  · obtain ⟨hf, hle⟩ := hna η (hη.trans_le (min_le_left _ _))
    exact ⟨hf, hle.trans (le_max_left _ _)⟩
  · obtain ⟨hf, hle⟩ := hnb η (hη.trans_le (min_le_right _ _))
    exact ⟨hf, hle.trans (le_max_right _ _)⟩

end Canon.Sutured.Piece

import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.AdaptedFlows
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CutEuler.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Basic

/-!
# Existence of collars adapted to a cut

Near the rim the height and the imaginary part of the sheet map are independent, near the sutures
the height and the suture function, and near the points where both meet the three. So there are
flows that raise one of them at unit speed and leave the others still where these are small; they
give the collar, the window and the band.

A level that is transverse to the edge, the rim and the sutures and misses their common points can
be kept by all three flows.

## Main results

* `Canon.Sutured.Piece.IsSheet.nonempty_cutCollar`: the coordinates exist.
* `Canon.Sutured.Piece.IsSheet.exists_cutCollar_level`: they can keep a transverse level.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.Sutured

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable {P : Piece N} {φ : N → ℂ}

namespace IsSheet

variable (hφ : P.IsSheet φ)
include hφ

/-- On the piece two values with positive real parts and one imaginary part are equal. -/
theorem apply_eq_apply {x y : N} (hx : 0 ≤ P.height x) (hy : 0 ≤ P.height y)
    (hi : (φ x).im = (φ y).im) (hrx : 0 < (φ x).re) (hry : 0 < (φ y).re) : φ x = φ y := by
  have h : ∀ z, 0 ≤ P.height z → (φ z).re * (φ z).re + (φ z).im * (φ z).im = 1 := fun z hz => by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hφ.norm_eq_one z hz, one_pow]
  refine Complex.ext ?_ hi
  have h1 := h x hx
  rw [hi] at h1
  nlinarith [h y hy]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

omit [T2Space N] in
/-- Where the imaginary part and the suture function are small on the edge, they and the height
are independent as far as needed. -/
theorem exists_pos_independent : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ x ∈ P.edge, |(φ x).im| ≤ δ →
    0 ≤ (φ x).re → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x) ∧
      (|P.sign x| ≤ δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y).im)) x)) := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hu := hφ.contMDiff_im
  let A : Set N := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
    (fun y => (P.height y, (φ y).im)) x)}
  let B : Set N := {x | Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
    (fun y => (P.height y, P.sign y, (φ y).im)) x)}
  have key : ∀ x ∈ P.edge, ∀ᶠ q in 𝓝 ((0 : ℝ), x), |(φ q.2).im| ≤ q.1 → 0 ≤ (φ q.2).re →
      q.2 ∈ A ∧ (|P.sign q.2| ≤ q.1 → q.2 ∈ B) := by
    intro x hx
    have hlim : ∀ {f : N → ℝ}, Continuous f → 0 < |f x| → ∀ᶠ q in 𝓝 ((0 : ℝ), x),
        q.1 < |f q.2| := fun {f} hf h =>
      (continuous_fst.tendsto _).eventually_lt ((hf.abs.comp continuous_snd).tendsto _) h
    by_cases hi : (φ x).im = 0
    swap
    · filter_upwards [hlim hu.continuous (abs_pos.2 hi)] with q hq h1
      exact absurd h1 hq.not_ge
    by_cases hr : 0 ≤ (φ x).re
    swap
    · filter_upwards [((Complex.continuous_re.comp (hφ.contMDiff.continuous.comp
        continuous_snd)).tendsto ((0 : ℝ), x)).eventually_lt_const (not_le.1 hr)] with q hq _ h2
      exact absurd h2 hq.not_ge
    have h1 : φ x = 1 := hφ.eq_one_of_im_eq_zero hx.ge hi hr
    have hA : ∀ᶠ q in 𝓝 ((0 : ℝ), x), q.2 ∈ A := (continuous_snd.tendsto _).eventually
      (eventually_surjective_mfderiv (hh.prodMk_space hu) (hφ.transverse x hx h1))
    by_cases hs : P.sign x = 0
    · filter_upwards [hA, (continuous_snd.tendsto ((0 : ℝ), x)).eventually
        (eventually_surjective_mfderiv (hh.prodMk_space (hσ.prodMk_space hu))
          (hφ.transverse_sutures x hx hs h1))] with q hq hqB _ _
      exact ⟨hq, fun _ => hqB⟩
    · filter_upwards [hA, hlim hσ.continuous (abs_pos.2 hs)] with q hq hqs _ _
      exact ⟨hq, fun h => absurd h hqs.not_ge⟩
  obtain ⟨r, hr, hrδ⟩ := Metric.eventually_nhds_iff.1
    (P.isCompact_edge.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun τ y => |(φ y).im| ≤ τ → 0 ≤ (φ y).re → y ∈ A ∧ (|P.sign y| ≤ τ → y ∈ B)) key)
  have hδ : dist (min (r / 2) (1 / 2)) 0 < r := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (by linarith) one_half_pos)]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨min (r / 2) (1 / 2), lt_min (by linarith) one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one, fun x hx => hrδ hδ x hx⟩

omit [T2Space N] in
/-- Near a level that is transverse to the edge, the rim and the sutures and off their common
points, the level function is independent of the height and of the small one of the two. -/
theorem exists_pos_independent_level {z : N → ℝ} (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {r : ℝ}
    (htr : ∀ x, P.height x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) x))
    (hrim : ∀ x, P.height x = 0 → φ x = 1 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x))
    (hsut : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hoff : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → z x ≠ r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ P.edge, |z x - r| ≤ δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) x) ∧
        (|(φ x).im| ≤ δ → 0 ≤ (φ x).re →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x) ∧
            δ < |P.sign x|) ∧
        (|P.sign x| ≤ δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, z y)) x)) := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hu := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have key : ∀ x ∈ P.edge, ∀ᶠ q in 𝓝 ((0 : ℝ), x), |z q.2 - r| ≤ q.1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) q.2) ∧
        (|(φ q.2).im| ≤ q.1 → 0 ≤ (φ q.2).re →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun y => (P.height y, (φ y).im, z y)) q.2) ∧ q.1 < |P.sign q.2|) ∧
        (|P.sign q.2| ≤ q.1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, z y)) q.2)) := by
    intro x hx
    have hlim : ∀ {f : N → ℝ}, Continuous f → 0 < |f x| → ∀ᶠ q in 𝓝 ((0 : ℝ), x),
        q.1 < |f q.2| := fun {f} hf h =>
      (continuous_fst.tendsto _).eventually_lt ((hf.abs.comp continuous_snd).tendsto _) h
    have hev : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        {g : N → V}, ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ g →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g x) → ∀ᶠ q in 𝓝 ((0 : ℝ), x),
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) g q.2) := fun hg h =>
      (continuous_snd.tendsto _).eventually (eventually_surjective_mfderiv hg h)
    by_cases hzr : z x = r
    swap
    · filter_upwards [hlim (hz.continuous.sub continuous_const)
        (abs_pos.2 (sub_ne_zero.2 hzr))] with q hq h1
      exact absurd h1 hq.not_ge
    have hA := hev (hh.prodMk_space hz) (htr x hx hzr)
    have hB : ∀ᶠ q in 𝓝 ((0 : ℝ), x), |(φ q.2).im| ≤ q.1 → 0 ≤ (φ q.2).re →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, (φ y).im, z y)) q.2) ∧ q.1 < |P.sign q.2| := by
      by_cases hi : (φ x).im = 0
      swap
      · filter_upwards [hlim hu.continuous (abs_pos.2 hi)] with q hq h1 _
        exact absurd h1 hq.not_ge
      by_cases hr : 0 ≤ (φ x).re
      swap
      · filter_upwards [((hre.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually_lt_const
          (not_le.1 hr)] with q hq _ h2
        exact absurd h2 hq.not_ge
      have h1 : φ x = 1 := hφ.eq_one_of_im_eq_zero hx.ge hi hr
      filter_upwards [hev (hh.prodMk_space (hu.prodMk_space hz)) (hrim x hx h1 hzr),
        hlim hσ.continuous (abs_pos.2 fun h => hoff x hx h h1 hzr)] with q hq hqs _ _
      exact ⟨hq, hqs⟩
    have hC : ∀ᶠ q in 𝓝 ((0 : ℝ), x), |P.sign q.2| ≤ q.1 → Surjective
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) q.2) := by
      by_cases hs : P.sign x = 0
      swap
      · filter_upwards [hlim hσ.continuous (abs_pos.2 hs)] with q hq h1
        exact absurd h1 hq.not_ge
      filter_upwards [hev (hh.prodMk_space (hσ.prodMk_space hz)) (hsut x hx hs hzr)] with q hq _
      exact hq
    filter_upwards [hA, hB, hC] with q h1 h2 h3 _
    exact ⟨h1, h2, h3⟩
  obtain ⟨R, hR, hRδ⟩ := Metric.eventually_nhds_iff.1
    (P.isCompact_edge.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun τ y => |z y - r| ≤ τ →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) y) ∧
          (|(φ y).im| ≤ τ → 0 ≤ (φ y).re → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun y => (P.height y, (φ y).im, z y)) y) ∧ τ < |P.sign y|) ∧
          (|P.sign y| ≤ τ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun y => (P.height y, P.sign y, z y)) y))) key)
  refine ⟨R / 2, half_pos hR, fun x hx => hRδ ?_ x hx⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hR)]
  linarith

variable [SigmaCompactSpace N]

/-- A flow with given speeds of the height, of the imaginary part where that is small and of the
suture function where that is small, that keeps the level where it is near. -/
theorem exists_adapted_flow {δ : ℝ} (hδ : δ < 1) {z : N → ℝ} (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z)
    {r : ℝ}
    (hlev : ∀ x ∈ P.edge, |z x - r| ≤ δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) x) ∧
        (|(φ x).im| ≤ δ → 0 ≤ (φ x).re →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x) ∧
            δ < |P.sign x|) ∧
        (|P.sign x| ≤ δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, z y)) x)))
    (hind : ∀ x ∈ P.edge, |(φ x).im| ≤ δ → 0 ≤ (φ x).re →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x) ∧
        (|P.sign x| ≤ δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, (φ y).im)) x)))
    {C : Set N} (hC : IsCompact C) (hCE : C ⊆ P.edge) (a b c : ℝ) :
    ∃ (Φ : ℝ → N → N) (X : N → EuclideanSpace ℝ (Fin 3)) (V : Set N), IsFlowOf Φ X ∧ IsOpen V ∧
      C ⊆ V ∧ ∀ y ∈ V, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y (X y) = a ∧
        (|(φ y).im| < δ → 0 < (φ y).re →
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun z => (φ z).im) y (X y) = b) ∧
        (|P.sign y| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y (X y) = c) ∧
        (|z y - r| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z y (X y) = (0 : ℝ)) := by
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hu := hφ.contMDiff_im
  let u : N → ℝ := fun z => (φ z).im
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = a ∧
      (|(φ y).im| < δ → 0 < (φ y).re → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y v = b) ∧
      (|P.sign y| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign y v = c) ∧
      (|z y - r| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z y v = (0 : ℝ))}
  have hQ : ∀ y, Convex ℝ (Q y) := by
    intro y v hv w hw s t _ _ hst
    have key : ∀ {f : N → ℝ} {e : ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y w = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (s • v + t • w) = e := fun {f e} h1 h2 => by
      rw [map_add, map_smul, map_smul, h1, h2]
      exact (add_smul s t e).symm.trans (by rw [hst, one_smul])
    exact ⟨key hv.1 hw.1, fun h1 h2 => key (hv.2.1 h1 h2) (hw.2.1 h1 h2),
      fun h => key (hv.2.2.1 h) (hw.2.2.1 h), fun h => key (hv.2.2.2 h) (hw.2.2.2 h)⟩
  have hfst : ∀ {f : N → ℝ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : N → V}
      {y : N}, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g y →
      ∀ {v : TangentSpace (𝓡 3) y} {p : ℝ × V},
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × V) (fun z => (f z, g z)) y v = p →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = p.1 ∧ mfderiv (𝓡 3) 𝓘(ℝ, V) g y v = p.2 :=
    fun {f V _ _ g y} hf hg {v p} h => by
      have h' := (hf.hasMFDerivAt.prodMk hg.hasMFDerivAt)
      have : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × V) (fun z => (f z, g z)) y
          ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y).prod (mfderiv (𝓡 3) 𝓘(ℝ, V) g y)) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact h'
      rw [this.mfderiv] at h
      exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ y,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f y := fun hf y => (hf y).mdifferentiableAt (by simp)
  refine exists_flow_mem_of_local hC Q hQ fun x hxC => ?_
  have hx := hCE hxC
  have hzc : Continuous fun y => |z y - r| := (hz.continuous.sub continuous_const).abs
  have hre : Continuous fun y => (φ y).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  by_cases hxz : |z x - r| ≤ δ
  · obtain ⟨h2, h3, h4⟩ := hlev x hx hxz
    by_cases hxu : |(φ x).im| ≤ δ ∧ 0 ≤ (φ x).re
    · obtain ⟨h3, h5⟩ := h3 hxu.1 hxu.2
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space (hu.prodMk_space hz)).contMDiffOn (mem_univ x) h3 (a, b, 0)
      refine ⟨U ∩ {y | δ < |P.sign y|}, Y,
        hU.inter (isOpen_lt continuous_const hσ.continuous.abs), ⟨hxU, h5⟩,
        hY.mono inter_subset_left, fun y hy => ?_⟩
      have h := hfst (hd hh y) (((hu.prodMk_space hz) y).mdifferentiableAt (by simp)) (hYv y hy.1)
      have h' := hfst (hd hu y) (hd hz y) h.2
      exact ⟨h.1, fun _ _ => h'.1, fun hs => absurd hy.2 hs.not_gt, fun _ => h'.2⟩
    have hW : IsOpen {y | δ < |(φ y).im| ∨ (φ y).re < 0} :=
      (isOpen_lt continuous_const hu.continuous.abs).union (isOpen_lt hre continuous_const)
    have hxW : x ∈ {y | δ < |(φ y).im| ∨ (φ y).re < 0} :=
      (not_and_or.1 hxu).imp not_le.1 not_le.1
    have hno : ∀ {y}, y ∈ {y | δ < |(φ y).im| ∨ (φ y).re < 0} → |(φ y).im| < δ →
        0 < (φ y).re → False := fun {y} hy h1 h2 => by
      rcases hy with h | h
      exacts [h.not_gt h1, h.not_gt h2]
    by_cases hxs : |P.sign x| ≤ δ
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space (hσ.prodMk_space hz)).contMDiffOn (mem_univ x) (h4 hxs) (a, c, 0)
      refine ⟨U ∩ _, Y, hU.inter hW, ⟨hxU, hxW⟩, hY.mono inter_subset_left, fun y hy => ?_⟩
      have h := hfst (hd hh y) (((hσ.prodMk_space hz) y).mdifferentiableAt (by simp)) (hYv y hy.1)
      have h' := hfst (hd hσ y) (hd hz y) h.2
      exact ⟨h.1, fun h1 h2 => (hno hy.2 h1 h2).elim, fun _ => h'.1, fun _ => h'.2⟩
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space hz).contMDiffOn (mem_univ x) h2 (a, 0)
      refine ⟨U ∩ ({y | δ < |(φ y).im| ∨ (φ y).re < 0} ∩ {y | δ < |P.sign y|}), Y,
        hU.inter (hW.inter (isOpen_lt continuous_const hσ.continuous.abs)),
        ⟨hxU, hxW, not_le.1 hxs⟩, hY.mono inter_subset_left, fun y hy => ?_⟩
      have h := hfst (hd hh y) (hd hz y) (hYv y hy.1)
      exact ⟨h.1, fun h1 h2 => (hno hy.2.1 h1 h2).elim, fun h' => absurd hy.2.2 h'.not_gt,
        fun _ => h.2⟩
  have hxZ : x ∈ {y | δ < |z y - r|} := not_le.1 hxz
  have hZ : IsOpen {y | δ < |z y - r|} := isOpen_lt continuous_const hzc
  by_cases hxu : |(φ x).im| ≤ δ ∧ 0 ≤ (φ x).re
  · obtain ⟨h2, h3⟩ := hind x hx hxu.1 hxu.2
    by_cases hxs : |P.sign x| ≤ δ
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space (hσ.prodMk_space hu)).contMDiffOn (mem_univ x) (h3 hxs) (a, c, b)
      refine ⟨U ∩ _, Y, hU.inter hZ, ⟨hxU, hxZ⟩, hY.mono inter_subset_left, fun y hy => ?_⟩
      have h := hfst (hd hh y) (((hσ.prodMk_space hu) y).mdifferentiableAt (by simp)) (hYv y hy.1)
      have h' := hfst (hd hσ y) (hd hu y) h.2
      exact ⟨h.1, fun _ _ => h'.2, fun _ => h'.1, fun h'' => absurd hy.2 h''.not_gt⟩
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space hu).contMDiffOn (mem_univ x) h2 (a, b)
      refine ⟨U ∩ ({y | δ < |P.sign y|} ∩ {y | δ < |z y - r|}), Y,
        hU.inter ((isOpen_lt continuous_const hσ.continuous.abs).inter hZ),
        ⟨hxU, not_le.1 hxs, hxZ⟩, hY.mono inter_subset_left, fun y hy => ?_⟩
      have h := hfst (hd hh y) (hd hu y) (hYv y hy.1)
      exact ⟨h.1, fun _ _ => h.2, fun h' => absurd hy.2.1 h'.not_gt,
        fun h' => absurd hy.2.2 h'.not_gt⟩
  · have hW : IsOpen {y | δ < |(φ y).im| ∨ (φ y).re < 0} :=
      (isOpen_lt continuous_const hu.continuous.abs).union
        (isOpen_lt (Complex.continuous_re.comp hφ.contMDiff.continuous) continuous_const)
    have hxW : x ∈ {y | δ < |(φ y).im| ∨ (φ y).re < 0} :=
      (not_and_or.1 hxu).imp not_le.1 not_le.1
    by_cases hxs : |P.sign x| ≤ δ
    · obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space hσ).contMDiffOn (mem_univ x) (P.transverse x hx (hxs.trans hδ.le)) (a, c)
      refine ⟨U ∩ ({y | δ < |(φ y).im| ∨ (φ y).re < 0} ∩ {y | δ < |z y - r|}), Y,
        hU.inter (hW.inter hZ), ⟨hxU, hxW, hxZ⟩, hY.mono inter_subset_left, fun y hy => ?_⟩
      have h := hfst (hd hh y) (hd hσ y) (hYv y hy.1)
      refine ⟨h.1, fun h1 h2 => ?_, fun _ => h.2, fun h' => absurd hy.2.2 h'.not_gt⟩
      rcases hy.2.1 with h' | h'
      exacts [absurd h' h1.not_gt, absurd h' h2.not_gt]
    · have h1 : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x) :=
        LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x).toLinearMap)
          fun h => P.isCompactSide.regular x hx (ContinuousLinearMap.coe_injective h)
      obtain ⟨U, Y, hU, hxU, -, hY, hYv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        hh.contMDiffOn (mem_univ x) h1 a
      refine ⟨U ∩ (({y | δ < |(φ y).im| ∨ (φ y).re < 0} ∩ {y | δ < |P.sign y|}) ∩
          {y | δ < |z y - r|}), Y,
        hU.inter ((hW.inter (isOpen_lt continuous_const hσ.continuous.abs)).inter hZ),
        ⟨hxU, ⟨hxW, not_le.1 hxs⟩, hxZ⟩, hY.mono inter_subset_left, fun y hy => ?_⟩
      refine ⟨hYv y hy.1, fun h1 h2 => ?_, fun h' => absurd hy.2.1.2 h'.not_gt,
        fun h' => absurd hy.2.2 h'.not_gt⟩
      rcases hy.2.1.1 with h' | h'
      exacts [absurd h' h1.not_gt, absurd h' h2.not_gt]

end IsSheet

end Piece

/-- Near time zero a condition that is open on the orbits of a compact set holds for all short
times. -/
theorem eventually_forall_mem_flow {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {Φ : ℝ → N → N}
    {X : N → EuclideanSpace ℝ (Fin 3)} (hΦ : IsFlowOf Φ X) {C O : Set N} (hC : IsCompact C)
    (hO : IsOpen O) (hCO : C ⊆ O) : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ x ∈ C, Φ τ x ∈ O :=
  hC.eventually_forall_of_forall_eventually fun x hx =>
    (hΦ.contMDiff.continuous.tendsto (0, x)).eventually_mem
      (hO.mem_nhds (by simpa [hΦ.map_zero] using hCO hx))

/-- For short times a continuous function changes little along the orbits of a compact set. -/
theorem eventually_forall_abs_sub_lt {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {Φ : ℝ → N → N}
    {X : N → EuclideanSpace ℝ (Fin 3)} (hΦ : IsFlowOf Φ X) {C : Set N} (hC : IsCompact C)
    {f : N → ℝ} (hf : Continuous f) {e : ℝ} (he : 0 < e) :
    ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ x ∈ C, |f (Φ τ x) - f x| < e :=
  hC.eventually_forall_of_forall_eventually fun x _ =>
    (((hf.comp hΦ.contMDiff.continuous).sub (hf.comp continuous_snd)).abs.tendsto
      ((0 : ℝ), x)).eventually_lt_const (by simpa [hΦ.map_zero] using he)

/-- Near time zero a property holds for all times up to a radius. -/
theorem exists_pos_forall_abs_le {P : ℝ → Prop} (h : ∀ᶠ τ in 𝓝 (0 : ℝ), P τ) :
    ∃ r > 0, ∀ τ, |τ| ≤ r → P τ := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1 h
  exact ⟨r / 2, half_pos hr, fun τ hτ => hP (by rw [Real.dist_eq, sub_zero]; linarith)⟩

/-- A number between zero and `τ` is no greater than `τ` in absolute value. -/
theorem abs_le_abs_of_mem_uIcc_zero {r τ : ℝ} (hr : r ∈ uIcc 0 τ) : |r| ≤ |τ| := by
  simpa using abs_sub_left_of_mem_uIcc hr

/-- A flow across the sheet in the piece: for short times it raises the imaginary part at unit
speed from where that is small, and keeps the height where that is small. -/
theorem Piece.IsSheet.exists_sheet_flow {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) :
    ∃ (G : ℝ → N → N) (Y : N → EuclideanSpace ℝ (Fin 3)) (η : ℝ), IsFlowOf G Y ∧ 0 < η ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ z ∈ P.side, |(φ z).im| ≤ η → 0 ≤ (φ z).re →
        (φ (G τ z)).im = (φ z).im + τ ∧ 0 < (φ (G τ z)).re ∧
          (P.height z ≤ η → P.height (G τ z) = P.height z) ∧
          (η < P.height z → η / 2 < P.height (G τ z)) := by
  set u : N → ℝ := fun z => (φ z).im
  have hh := P.isCompactSide.contMDiff
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hK : IsCompact P.side := P.isCompactSide.isCompact
  -- where the value is near one the differentials are as wanted
  have key : ∀ x ∈ P.side, ∀ᶠ q in 𝓝 ((0 : ℝ), x), |u q.2| ≤ q.1 → 0 ≤ (φ q.2).re →
      0 < (φ q.2).re ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u q.2) ∧
        (|P.height q.2| ≤ q.1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.height y, u y)) q.2)) := by
    intro x hx
    have hlim : ∀ {f : N → ℝ}, Continuous f → 0 < |f x| → ∀ᶠ q in 𝓝 ((0 : ℝ), x),
        q.1 < |f q.2| := fun {f} hf h =>
      (continuous_fst.tendsto _).eventually_lt ((hf.abs.comp continuous_snd).tendsto _) h
    by_cases hi : u x = 0
    swap
    · filter_upwards [hlim hu.continuous (abs_pos.2 hi)] with q hq h1
      exact absurd h1 hq.not_ge
    by_cases hr : 0 ≤ (φ x).re
    swap
    · filter_upwards [((hre.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually_lt_const
        (not_le.1 hr)] with q hq _ h2
      exact absurd h2 hq.not_ge
    have h1 : φ x = 1 := hφ.eq_one_of_im_eq_zero hx hi hr
    have hpos : ∀ᶠ q in 𝓝 ((0 : ℝ), x), 0 < (φ q.2).re :=
      ((hre.comp continuous_snd).tendsto ((0 : ℝ), x)).eventually_const_lt (by simp [h1])
    have hA : ∀ᶠ q in 𝓝 ((0 : ℝ), x), Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u q.2) :=
      (continuous_snd.tendsto _).eventually (eventually_surjective_mfderiv hu
        (LinearMap.surjective (f := (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x).toLinearMap)
          fun h => hφ.regular x hx h1 (ContinuousLinearMap.coe_injective h)))
    by_cases hh0 : P.height x = 0
    · filter_upwards [hpos, hA, (continuous_snd.tendsto ((0 : ℝ), x)).eventually
        (eventually_surjective_mfderiv (hh.prodMk_space hu) (hφ.transverse x hh0 h1))]
        with q hq hqA hqB _ _
      exact ⟨hq, hqA, fun _ => hqB⟩
    · filter_upwards [hpos, hA, hlim hh.continuous (abs_pos.2 hh0)] with q hq hqA hqh _ _
      exact ⟨hq, hqA, fun h => absurd h hqh.not_ge⟩
  obtain ⟨η, hη, hηP⟩ := exists_pos_forall_abs_le (hK.eventually_forall_of_forall_eventually
    (x₀ := (0 : ℝ)) (P := fun τ y => |u y| ≤ τ → 0 ≤ (φ y).re →
      0 < (φ y).re ∧ Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y) ∧
        (|P.height y| ≤ τ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
          (fun y => (P.height y, u y)) y))) key)
  have hind := hηP η (abs_of_pos hη).le
  set C : Set N := P.side ∩ {x | |u x| ≤ η ∧ 0 ≤ (φ x).re}
  have hC : IsCompact C := hK.inter_right
    ((isClosed_le hu.continuous.abs continuous_const).inter (isClosed_le continuous_const hre))
  let Q : (y : N) → Set (TangentSpace (𝓡 3) y) := fun y =>
    {v | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y v = (1 : ℝ) ∧
      (|P.height y| < η → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y v = (0 : ℝ))}
  have hQ : ∀ y, Convex ℝ (Q y) := by
    intro y v hv w hw s t _ _ hst
    have key : ∀ {f : N → ℝ} {e : ℝ}, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y v = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y w = e →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f y (s • v + t • w) = e := fun {f e} h1 h2 => by
      rw [map_add, map_smul, map_smul, h1, h2]
      exact (add_smul s t e).symm.trans (by rw [hst, one_smul])
    exact ⟨key hv.1 hw.1, fun h => key (hv.2 h) (hw.2 h)⟩
  obtain ⟨G, Y, V, hG, hV, hCV, hY⟩ := exists_flow_mem_of_local hC Q hQ fun x hx => by
    obtain ⟨-, h1, h2⟩ := hind x hx.1 hx.2.1 hx.2.2
    by_cases hxh : |P.height x| ≤ η
    · obtain ⟨U, Z, hU, hxU, -, hZ, hZv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        (hh.prodMk_space hu).contMDiffOn (mem_univ x) (h2 hxh) ((0 : ℝ), (1 : ℝ))
      refine ⟨U, Z, hU, hxU, hZ, fun y hy => ?_⟩
      have h' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (P.height z, u z)) y
          ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height y).prod (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u y)) := by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact ((hh y).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk
          ((hu y).mdifferentiableAt (by simp)).hasMFDerivAt
      have h := hZv y hy
      rw [h'.mfderiv] at h
      exact ⟨congrArg Prod.snd h, fun _ => congrArg Prod.fst h⟩
    · obtain ⟨U, Z, hU, hxU, -, hZ, hZv⟩ := exists_local_field_mfderiv_eq isOpen_univ
        hu.contMDiffOn (mem_univ x) h1 (1 : ℝ)
      exact ⟨U ∩ {y | η < |P.height y|}, Z,
        hU.inter (isOpen_lt continuous_const hh.continuous.abs), ⟨hxU, not_le.1 hxh⟩,
        hZ.mono inter_subset_left, fun y hy => ⟨hZv y hy.1, fun h => absurd hy.2 h.not_gt⟩⟩
  have hsmall : IsCompact (C ∩ {x | |P.height x| ≤ η / 2}) :=
    hC.inter_right (isClosed_le hh.continuous.abs continuous_const)
  obtain ⟨r, hr, hrP⟩ := exists_pos_forall_abs_le
    ((eventually_forall_mem_flow hG hC (hV.inter (isOpen_lt continuous_const hre))
      fun x hx => ⟨hCV hx, (hind x hx.1 hx.2.1 hx.2.2).1⟩).and <|
    (eventually_forall_mem_flow hG hsmall (isOpen_lt hh.continuous.abs continuous_const)
      fun x hx => show |P.height x| < η by linarith [show |P.height x| ≤ η / 2 from hx.2]).and
      (eventually_forall_abs_sub_lt hG hC hh.continuous (show 0 < η / 4 by positivity)))
  refine ⟨G, Y, η / 2, hG, half_pos hη, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with τ hτ z hz hzu hzr
  have hτ' : |τ| ≤ r := by simpa using (Metric.mem_ball.1 hτ).le
  have hzC : z ∈ C := ⟨hz, show |u z| ≤ η by linarith [show |u z| ≤ η / 2 from hzu], hzr⟩
  refine ⟨?_, ((hrP τ hτ').1 z hzC).2, fun hzh => ?_, fun hzh => ?_⟩
  · show u (G τ z) = u z + τ
    rw [hG.apply_eq_add_mul hu (c := 1) fun q hq => ?_, one_mul]
    exact (hY _ ((hrP q ((abs_le_abs_of_mem_uIcc_zero hq).trans hτ')).1 z hzC).1).1
  · rw [hG.apply_eq_add_mul hh (c := 0) fun q hq => ?_, zero_mul, add_zero]
    have hq' := hrP q ((abs_le_abs_of_mem_uIcc_zero hq).trans hτ')
    exact (hY _ (hq'.1 z hzC).1).2
      (hq'.2.1 z ⟨hzC, show |P.height z| ≤ η / 2 by
        rwa [abs_of_nonneg (show 0 ≤ P.height z from hz)]⟩)
  · linarith [(abs_lt.1 ((hrP τ hτ').2.2 z hzC)).1]

/-- A sheet has coordinates adapted to the cut along it that keep a given level which is
transverse to the edge, the rim and the sutures and misses their common points. -/
theorem Piece.IsSheet.exists_cutCollar_level {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ)
    {z : N → ℝ} (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ z) {r : ℝ}
    (htr : ∀ x, P.height x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) x))
    (hrimz : ∀ x, P.height x = 0 → φ x = 1 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x))
    (hsutz : ∀ x, P.height x = 0 → P.sign x = 0 → z x = r →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, z y)) x))
    (hoff : ∀ x, P.height x = 0 → P.sign x = 0 → φ x = 1 → z x ≠ r) :
    ∃ C : CutCollar P φ, (∀ x t, z (C.collar (x, t)) = r ↔ z x.1 = r) ∧
      (∀ l s, z (C.window (l, s)).1 = r ↔ z l.1 = r) ∧
      ∀ a s, z (C.band (a, s)).1 = r ↔ z a.1 = r := by
  obtain ⟨δ₁, hδ₁, hδ₁1, hind₁⟩ := hφ.exists_pos_independent
  obtain ⟨δ₂, hδ₂, hlev₂⟩ := hφ.exists_pos_independent_level hz htr hrimz hsutz hoff
  set δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ1 : δ < 1 := (min_le_left _ _).trans_lt hδ₁1
  have hl₁ : ∀ {t : ℝ}, t ≤ δ → t ≤ δ₁ := fun h => h.trans (min_le_left _ _)
  have hl₂ : ∀ {t : ℝ}, t ≤ δ → t ≤ δ₂ := fun h => h.trans (min_le_right _ _)
  have hind : ∀ x ∈ P.edge, |(φ x).im| ≤ δ → 0 ≤ (φ x).re →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x) ∧
        (|P.sign x| ≤ δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, (φ y).im)) x)) := fun x hx h1 h2 =>
    ⟨(hind₁ x hx (hl₁ h1) h2).1, fun h => (hind₁ x hx (hl₁ h1) h2).2 (hl₁ h)⟩
  have hlev : ∀ x ∈ P.edge, |z x - r| ≤ δ →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, z y)) x) ∧
        (|(φ x).im| ≤ δ → 0 ≤ (φ x).re →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, (φ y).im, z y)) x) ∧
            δ < |P.sign x|) ∧
        (|P.sign x| ≤ δ → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, z y)) x)) := fun x hx h => by
    obtain ⟨h1, h2, h3⟩ := hlev₂ x hx (hl₂ h)
    exact ⟨h1, fun h4 h5 => ⟨(h2 (hl₂ h4) h5).1,
      (min_le_right _ _).trans_lt (h2 (hl₂ h4) h5).2⟩, fun h4 => h3 (hl₂ h4)⟩
  -- a flow that keeps the near level keeps the level for short times
  have hkeep : ∀ {Φ : ℝ → N → N} {U : N → EuclideanSpace ℝ (Fin 3)} {V : Set N},
      IsFlowOf Φ U → IsOpen V →
      (∀ y ∈ V, |z y - r| < δ → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) z y (U y) = (0 : ℝ)) →
      ∀ {C : Set N}, IsCompact C → C ⊆ V → ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ x ∈ C,
        (z (Φ τ x) = r ↔ z x = r) := fun {Φ U V} hΦ hV hder {C} hC hCV => by
    obtain ⟨e, he, heP⟩ := exists_pos_forall_abs_le ((eventually_forall_mem_flow hΦ hC hV hCV).and
      (eventually_forall_abs_sub_lt hΦ hC hz.continuous (half_pos hδ)))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) he] with τ hτ x hx
    have hτ' : |τ| ≤ e := by simpa using (Metric.mem_ball.1 hτ).le
    by_cases hn : |z x - r| < δ / 2
    · rw [hΦ.apply_eq_add_mul hz (c := 0) fun q hq => ?_, zero_mul, add_zero]
      obtain ⟨h1, h2⟩ := heP q ((abs_le_abs_of_mem_uIcc_zero hq).trans hτ')
      refine hder _ (h1 x hx) ?_
      have h3 := h2 x hx
      rw [abs_lt] at hn h3 ⊢
      constructor <;> linarith
    · have h3 := (heP τ hτ').2 x hx
      rw [abs_lt] at h3
      constructor <;> intro h <;> refine absurd (abs_lt.2 ?_) hn <;> constructor <;> linarith
  set u : N → ℝ := fun z => (φ z).im
  have hh := P.isCompactSide.contMDiff
  have hσ := P.contMDiff_sign
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := hφ.contMDiff_im
  have hre : Continuous fun z => (φ z).re := Complex.continuous_re.comp hφ.contMDiff.continuous
  have hE := P.isCompact_edge
  have hg : Continuous (Piece.cutGauge φ) :=
    Complex.continuous_normSq.comp (hφ.contMDiff.continuous.sub continuous_const)
  -- the parts of the edge near the rim and near the sutures
  have hcl : ∀ e, IsClosed {x | |u x| ≤ e ∧ 0 ≤ (φ x).re} := fun e =>
    (isClosed_le hu.continuous.abs continuous_const).inter (isClosed_le continuous_const hre)
  set R : ℝ → Set N := fun e => P.edge ∩ {x | |u x| ≤ e ∧ 0 ≤ (φ x).re}
  set S : ℝ → Set N := fun e => P.edge ∩ {x | |P.sign x| ≤ e}
  have hR : ∀ e, IsCompact (R e) := fun e => hE.inter_right (hcl e)
  have hS : ∀ e, IsCompact (S e) := fun e =>
    hE.inter_right (isClosed_le hσ.continuous.abs continuous_const)
  have hrepos : ∀ e < 1, ∀ x ∈ R e, 0 < (φ x).re := fun e he x hx => by
    refine hx.2.2.lt_of_ne fun h0 => ?_
    have h1 := hφ.norm_eq_one x hx.1.ge
    have h2 : (φ x).re * (φ x).re + (φ x).im * (φ x).im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h1, one_pow]
    rw [← h0] at h2
    nlinarith [show |(φ x).im| ≤ e from hx.2.1, abs_mul_abs_self (φ x).im, abs_nonneg (φ x).im]
  set A : Set N := {x | |u x| < δ ∧ 0 < (φ x).re}
  set B : Set N := {x | |P.sign x| < δ}
  have hA : IsOpen A :=
    (isOpen_lt hu.continuous.abs continuous_const).inter (isOpen_lt continuous_const hre)
  have hB : IsOpen B := isOpen_lt hσ.continuous.abs continuous_const
  have hAhalf : R (δ / 2) ⊆ A := fun x hx =>
    ⟨hx.2.1.trans_lt (by linarith), hrepos _ (by linarith) x hx⟩
  have hBhalf : S (δ / 2) ⊆ B := fun x hx =>
    show |P.sign x| < δ by linarith [show |P.sign x| ≤ δ / 2 from hx.2]
  -- the three flows
  obtain ⟨F, X, VX, hF, hVX, hEVX, hX⟩ :=
    hφ.exists_adapted_flow hδ1 hz hlev hind hE subset_rfl 1 0 0
  obtain ⟨G, Y, VY, hG, hVY, hRVY, hY⟩ :=
    hφ.exists_adapted_flow hδ1 hz hlev hind (hR δ) inter_subset_left 0 1 0
  obtain ⟨H, Z, VZ, hH, hVZ, hSVZ, hZ⟩ :=
    hφ.exists_adapted_flow hδ1 hz hlev hind (hS δ) inter_subset_left 0 0 1
  obtain ⟨G', Y', η, hG', hη, hG'P⟩ := hφ.exists_sheet_flow
  -- the margin
  obtain ⟨m₁, hm₁, hm₁P⟩ := exists_pos_forall_abs_le
    (hkeep hH hVZ (fun y hy => (hZ y hy).2.2.2) (hS δ) hSVZ)
  obtain ⟨m₀, hm₀, hm₀P⟩ := exists_pos_forall_abs_le
    ((eventually_forall_mem_flow hH (hS δ) hVZ hSVZ).and <|
      (eventually_forall_mem_flow hH (hS (δ / 2)) hB hBhalf).and
      (eventually_forall_mem_flow hH (hR (δ / 2)) hA hAhalf))
  set m : ℝ := min (min m₀ m₁) (δ / 2)
  have hm : 0 < m := lt_min (lt_min hm₀ hm₁) (by linarith)
  have hmδ : m ≤ δ / 2 := min_le_right _ _
  have hmH := fun τ (hτ : |τ| ≤ m) =>
    hm₀P τ (hτ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hmz := fun τ (hτ : |τ| ≤ m) =>
    hm₁P τ (hτ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  -- the width
  obtain ⟨w₀, hw₀, hw₀P⟩ := exists_pos_forall_abs_le
    ((eventually_forall_mem_flow hG (hR δ) (hVY.inter (isOpen_lt continuous_const hre))
      fun x hx => ⟨hRVY hx, hrepos _ hδ1 x hx⟩).and <|
    (eventually_forall_mem_flow hG (hR (δ / 2)) hA hAhalf).and <|
    (eventually_forall_mem_flow hG ((hR δ).inter_right
        (isClosed_le hσ.continuous.abs (continuous_const (y := δ / 2)))) hB
      fun x hx => show |P.sign x| < δ from hx.2.trans_lt (by linarith)).and
      (eventually_forall_abs_sub_lt hG (hR δ) hσ.continuous (half_pos hm)))
  obtain ⟨w₁, hw₁, hw₁P⟩ := exists_pos_forall_abs_le hG'P
  obtain ⟨w₂, hw₂, hw₂P⟩ := exists_pos_forall_abs_le
    (hkeep hG hVY (fun y hy => (hY y hy).2.2.2) (hR δ) hRVY)
  set w : ℝ := min (min w₀ (min w₂ (δ / 2))) (min w₁ η)
  have hw : 0 < w := lt_min (lt_min hw₀ (lt_min hw₂ (by linarith))) (lt_min hw₁ hη)
  have hwδ : w ≤ δ / 2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hwz := fun τ (hτ : |τ| ≤ w) => hw₂P τ
    (hτ.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hwη : w ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hwG := fun τ (hτ : |τ| ≤ w) => hw₀P τ (hτ.trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hwS := fun τ (hτ : |τ| ≤ w) => hw₁P τ (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  -- low points of the piece
  obtain ⟨η₁, hη₁, hη₁P⟩ := exists_pos_forall_abs_le (P.isCompactSide.isCompact
    |>.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun τ z => P.height z ≤ τ → z ∈ VX) fun z hz => by
        rcases (show 0 ≤ P.height z from hz).eq_or_lt with h | h
        · filter_upwards [(continuous_snd.tendsto ((0 : ℝ), z)).eventually_mem
            (hVX.mem_nhds (hEVX h.symm))] with q hq _ using hq
        · filter_upwards [(continuous_fst.tendsto ((0 : ℝ), z)).eventually_lt
            ((hh.continuous.comp continuous_snd).tendsto _) h] with q hq h'
          exact absurd h' hq.not_ge)
  have hlow : IsCompact (P.side ∩ {z | P.height z ≤ η₁}) :=
    P.isCompactSide.isCompact.inter_right (isClosed_le hh.continuous continuous_const)
  -- the depth
  obtain ⟨d₁, hd₁, hd₁P⟩ := exists_pos_forall_abs_le
    (hkeep hF hVX (fun y hy => (hX y hy).2.2.2) hE hEVX)
  obtain ⟨d₀, hd₀, hd₀P⟩ := exists_pos_forall_abs_le
    ((eventually_forall_mem_flow hF hE hVX hEVX).and <|
    (eventually_forall_mem_flow hF (hR (δ / 2)) hA hAhalf).and <|
    (eventually_forall_mem_flow hF (hS (δ / 2)) hB hBhalf).and <|
    (eventually_forall_abs_sub_lt hF hE hσ.continuous (half_pos hm)).and
      ((eventually_forall_abs_sub_lt hF hE hg (show 0 < w ^ 2 / 2 by positivity)).and
        (eventually_forall_mem_flow hF hlow hVX fun z hz =>
          hη₁P η₁ (abs_of_pos hη₁).le z hz.1 hz.2)))
  set d : ℝ := min (min (d₀ / 3) d₁) (min η₁ η)
  have hd : 0 < d := lt_min (lt_min (by positivity) hd₁) (lt_min hη₁ hη)
  have hdd : d ≤ d₀ / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hdz := fun τ (hτ : |τ| ≤ d) =>
    hd₁P τ (hτ.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hdη₁ : d ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hdη : d ≤ η := (min_le_right _ _).trans (min_le_right _ _)
  have hdF := fun τ (hτ : |τ| ≤ d) => hd₀P τ (hτ.trans (by linarith))
  -- motion along the collar
  have hFh : ∀ x ∈ P.edge, ∀ τ, |τ| ≤ d₀ → P.height (F τ x) = τ := fun x hx τ hτ => by
    rw [hF.apply_eq_add_mul hh (c := 1) fun r hr =>
      (hX _ ((hd₀P r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)).1 x hx)).1,
      show P.height x = 0 from hx]
    ring
  set O : Set N := {z | |P.height z| < d ∧ ∀ τ ∈ Icc (-(2 * d)) (2 * d), F τ z ∈ VX}
  have hO : IsOpen O := (isOpen_lt hh.continuous.abs continuous_const).inter
    (isOpen_iff_mem_nhds.2 fun z hz => isCompact_Icc.eventually_forall_of_forall_eventually
      fun τ hτ => ((hF.contMDiff.continuous.comp continuous_swap).tendsto (z, τ)).eventually_mem
        (hVX.mem_nhds (hz τ hτ)))
  obtain ⟨C, hC, hCrange, hCv⟩ := isOpenEmbedding_flowProduct hF hh.continuous
    (S := P.edge) (T := univ) hO hd
    (fun x hx τ hτ => by
      refine ⟨⟨mem_univ _, ?_, fun r hr => ?_⟩, hFh x hx τ
        (hτ.le.trans (by linarith))⟩
      · rwa [hFh x hx τ (hτ.le.trans (by linarith))]
      · rw [← hF.map_add]
        refine (hd₀P _ ?_).1 x hx
        rw [abs_le]
        obtain ⟨h1, h2⟩ := abs_lt.1 hτ
        constructor <;> linarith [hr.1, hr.2])
    (fun z hz => ⟨hz.2.1, show P.height (F (-P.height z) z) = 0 by
      rw [hF.apply_eq_add_mul hh (c := 1) fun r hr => (hX _ (hz.2.2 r (by
        have := (abs_le_abs_of_mem_uIcc_zero hr).trans_eq (abs_neg _) |>.trans hz.2.1.le
        obtain ⟨h1, h2⟩ := abs_le.1 this
        constructor <;> linarith))).1]
      ring⟩)
  set collar : P.edge × Ioo (-1 : ℝ) 1 → N := fun p => (C p).1
  have hcv : ∀ x t, collar (x, t) = F (d * t) x := fun x t => hCv _
  have hdt : ∀ t : Ioo (-1 : ℝ) 1, |d * (t : ℝ)| ≤ d := fun t => by
    rw [abs_mul, abs_of_pos hd]
    exact mul_le_of_le_one_right hd.le (abs_lt.2 t.2).le
  have hwt : ∀ t : Ioo (-1 : ℝ) 1, |w * (t : ℝ)| < w := fun t => by
    rw [abs_mul, abs_of_pos hw]
    exact mul_lt_of_lt_one_right hw (abs_lt.2 t.2)
  have hmt : ∀ t : Ioo (-1 : ℝ) 1, |m * (t : ℝ)| < m := fun t => by
    rw [abs_mul, abs_of_pos hm]
    exact mul_lt_of_lt_one_right hm (abs_lt.2 t.2)
  -- motion along the window
  have hGR : ∀ x ∈ R δ, ∀ τ, |τ| ≤ w → G τ x ∈ P.edge ∧ 0 < (φ (G τ x)).re := fun x hx τ hτ => by
    refine ⟨?_, ((hwG τ hτ).1 x hx).2⟩
    show P.height _ = 0
    rw [hG.apply_eq_add_mul hh (c := 0) fun r hr =>
      (hY _ ((hwG r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)).1 x hx).1).1,
      show P.height x = 0 from hx.1, zero_mul, add_zero]
  have hRsub : R (δ / 2) ⊆ R δ := fun x hx => ⟨hx.1, hx.2.1.trans (by linarith), hx.2.2⟩
  have hGu : ∀ x ∈ R (δ / 2), ∀ τ, |τ| ≤ w → u (G τ x) = u x + τ := fun x hx τ hτ => by
    rw [hG.apply_eq_add_mul hu (c := 1) fun r hr => ?_, one_mul]
    have hr' := hwG r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)
    exact (hY _ (hr'.1 x (hRsub hx)).1).2.1 (hr'.2.1 x hx).1 (hr'.2.1 x hx).2
  have hrim : P.rim φ ⊆ R (δ / 2) := fun l hl => ⟨hl.1, by
    show |(φ l).im| ≤ δ / 2 ∧ 0 ≤ (φ l).re
    rw [hl.2, Complex.one_im, abs_zero, Complex.one_re]
    exact ⟨by linarith, zero_le_one⟩⟩
  have hu0 : ∀ l ∈ P.rim φ, u l = 0 := fun l hl => by simp [u, hl.2]
  obtain ⟨W, hW, hWrange, hWv⟩ := isOpenEmbedding_flowProduct hG hu.continuous
    (S := P.rim φ) (T := P.edge) (O := {z | |u z| < w ∧ 0 < (φ z).re})
    ((isOpen_lt hu.continuous.abs continuous_const).inter (isOpen_lt continuous_const hre)) hw
    (fun l hl τ hτ => by
      have h := hGu l (hrim hl) τ hτ.le
      rw [hu0 l hl, zero_add] at h
      obtain ⟨h1, h2⟩ := hGR l (hRsub (hrim hl)) τ hτ.le
      exact ⟨⟨h1, show |u (G τ l)| < w by rwa [h], h2⟩, h⟩)
    (fun z hz => by
      have hzR : z ∈ R (δ / 2) := ⟨hz.1, (hz.2.1.trans_le hwδ).le, hz.2.2.le⟩
      have hτ : |-u z| ≤ w := by rw [abs_neg]; exact hz.2.1.le
      obtain ⟨hE', hr'⟩ := hGR z (hRsub hzR) _ hτ
      refine ⟨hz.2.1, hE', hφ.eq_one_of_im_eq_zero hE'.ge ?_ hr'.le⟩
      have := hGu z hzR _ hτ
      rw [add_neg_cancel] at this
      exact this)
  -- motion across the sheet
  have hl0 : ∀ l ∈ P.sheet φ, u l = 0 := fun l hl => by simp [u, hl.2]
  have hGs : ∀ l ∈ P.sheet φ, ∀ τ, |τ| ≤ w → u (G' τ l) = u l + τ ∧ 0 < (φ (G' τ l)).re ∧
      (P.height l ≤ η → P.height (G' τ l) = P.height l) ∧
      (η < P.height l → η / 2 < P.height (G' τ l)) := fun l hl τ hτ =>
    hwS τ hτ l hl.1 (by rw [hl.2]; simp [hη.le]) (by rw [hl.2]; simp)
  have hSopen : IsOpen {z | 0 < P.height z ∧ |u z| < w ∧ 0 < (φ z).re} :=
    (isOpen_lt continuous_const hh.continuous).inter
      ((isOpen_lt hu.continuous.abs continuous_const).inter (isOpen_lt continuous_const hre))
  obtain ⟨B', hB', hBrange, hBv⟩ := isOpenEmbedding_flowProduct hG' hu.continuous
    (S := {l | l ∈ P.sheet φ ∧ 0 < P.height l}) (T := univ) hSopen hw
    (fun l hl τ hτ => by
      obtain ⟨h1, h2, h3, h4⟩ := hGs l hl.1 τ hτ.le
      rw [hl0 l hl.1, zero_add] at h1
      refine ⟨⟨mem_univ _, ?_, by rwa [h1], h2⟩, h1⟩
      rcases le_or_gt (P.height l) η with h | h
      · rw [h3 h]; exact hl.2
      · linarith [h4 h])
    (fun z ⟨_, hz, hzu, hzr⟩ => by
      obtain ⟨h1, h2, h3, h4⟩ := hwS (-u z) (by rw [abs_neg]; exact hzu.le) z hz.le
        (hzu.le.trans hwη) hzr.le
      have hpos : 0 < P.height (G' (-u z) z) := by
        rcases le_or_gt (P.height z) η with h | h
        · rwa [h3 h]
        · linarith [h4 h]
      exact ⟨hzu, ⟨hpos.le, hφ.eq_one_of_im_eq_zero hpos.le
        (h1.trans (add_neg_cancel _)) h2.le⟩, hpos⟩)
  set sband : {l // l ∈ P.sheet φ ∧ 0 < P.height l} × Ioo (-1 : ℝ) 1 → N := fun p => (B' p).1
  have hsv : ∀ p, sband p = G' (w * p.2) p.1 := fun p => hBv p
  -- motion along the band
  have hHS : ∀ x ∈ S δ, ∀ τ, |τ| ≤ m → H τ x ∈ P.edge := fun x hx τ hτ => by
    show P.height _ = 0
    rw [hH.apply_eq_add_mul hh (c := 0) fun r hr =>
      (hZ _ ((hmH r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)).1 x hx)).1,
      show P.height x = 0 from hx.1, zero_mul, add_zero]
  have hSsub : S (δ / 2) ⊆ S δ := fun x hx =>
    ⟨hx.1, show |P.sign x| ≤ δ by linarith [show |P.sign x| ≤ δ / 2 from hx.2]⟩
  have hHσ : ∀ x ∈ S (δ / 2), ∀ τ, |τ| ≤ m → P.sign (H τ x) = P.sign x + τ := fun x hx τ hτ => by
    rw [hH.apply_eq_add_mul hσ (c := 1) fun r hr => ?_, one_mul]
    have hr' := hmH r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)
    exact (hZ _ (hr'.1 x (hSsub hx))).2.2.1 (hr'.2.1 x hx)
  have hsut : P.sutures ⊆ S (δ / 2) := fun a ha =>
    ⟨ha.1, show |P.sign a| ≤ δ / 2 by rw [show P.sign a = 0 from ha.2, abs_zero]; linarith⟩
  obtain ⟨K, hK, hKrange, hKv⟩ := isOpenEmbedding_flowProduct hH hσ.continuous
    (S := P.sutures) (T := P.edge) (O := {z | |P.sign z| < m})
    (isOpen_lt hσ.continuous.abs continuous_const) hm
    (fun a ha τ hτ => by
      have h := hHσ a (hsut ha) τ hτ.le
      rw [show P.sign a = 0 from ha.2, zero_add] at h
      exact ⟨⟨hHS a (hSsub (hsut ha)) τ hτ.le, show |P.sign _| < m by rwa [h]⟩, h⟩)
    (fun z hz => by
      have hzS : z ∈ S (δ / 2) :=
        ⟨hz.1, show |P.sign z| ≤ δ / 2 from (show |P.sign z| < m from hz.2).le.trans hmδ⟩
      have hτ : |-P.sign z| ≤ m := by rw [abs_neg]; exact (show |P.sign z| < m from hz.2).le
      refine ⟨hz.2, hHS z (hSsub hzS) _ hτ, ?_⟩
      rw [hHσ z hzS _ hτ, add_neg_cancel])
  -- constancy along the three flows
  have hFu : ∀ x ∈ R (δ / 2), ∀ τ, |τ| ≤ d → u (F τ x) = u x ∧ 0 < (φ (F τ x)).re := by
    intro x hx τ hτ
    refine ⟨?_, ((hdF τ hτ).2.1 x hx).2⟩
    rw [hF.apply_eq_add_mul hu (c := 0) fun r hr => ?_, zero_mul, add_zero]
    have hr' := hdF r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)
    exact (hX _ (hr'.1 x hx.1)).2.1 (hr'.2.1 x hx).1 (hr'.2.1 x hx).2
  have hFσ : ∀ x ∈ S (δ / 2), ∀ τ, |τ| ≤ d → P.sign (F τ x) = P.sign x := fun x hx τ hτ => by
    rw [hF.apply_eq_add_mul hσ (c := 0) fun r hr => ?_, zero_mul, add_zero]
    have hr' := hdF r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)
    exact (hX _ (hr'.1 x hx.1)).2.2.1 (hr'.2.2.1 x hx)
  have hGσ : ∀ x ∈ R δ, |P.sign x| ≤ δ / 2 → ∀ τ, |τ| ≤ w → P.sign (G τ x) = P.sign x :=
    fun x hx hxs τ hτ => by
      rw [hG.apply_eq_add_mul hσ (c := 0) fun r hr => ?_, zero_mul, add_zero]
      have hr' := hwG r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)
      exact (hY _ (hr'.1 x hx).1).2.2.1 (hr'.2.2.1 x ⟨hx, hxs⟩)
  have hHu : ∀ x ∈ S δ, x ∈ R (δ / 2) → ∀ τ, |τ| ≤ m →
      u (H τ x) = u x ∧ 0 < (φ (H τ x)).re := fun x hx hxR τ hτ => by
    refine ⟨?_, ((hmH τ hτ).2.2 x hxR).2⟩
    rw [hH.apply_eq_add_mul hu (c := 0) fun r hr => ?_, zero_mul, add_zero]
    have hr' := hmH r ((abs_le_abs_of_mem_uIcc_zero hr).trans hτ)
    exact (hZ _ (hr'.1 x hx)).2.1 (hr'.2.2 x hxR).1 (hr'.2.2 x hxR).2
  have hmemW : ∀ x : P.edge, x ∈ range W ↔ |u x.1| < w ∧ 0 < (φ x.1).re := fun x => by
    rw [hWrange]; rfl
  have hfix : ∀ {Φ : ℝ → N → N} {U : N → EuclideanSpace ℝ (Fin 3)}, IsFlowOf Φ U →
      ∀ (c : ℝ) x, Φ (c * ((⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) : ℝ)) x = x := fun h c x => by
    rw [mul_zero, h.map_zero]
  refine ⟨{
    depth := d
    depth_pos := hd
    width := w
    width_pos := hw
    width_lt_one := by linarith
    margin := m
    margin_pos := hm
    margin_le_one := by linarith
    collar := collar
    isOpenEmbedding_collar := isOpen_univ.isOpenEmbedding_subtypeVal.comp hC
    mem_range_collar := fun z hz0 hz => by
      rw [show range collar = Subtype.val '' range C from range_comp' _ _, hCrange]
      refine ⟨⟨z, mem_univ z⟩, ⟨show |P.height z| < d by rwa [abs_of_nonneg hz0], fun τ hτ => ?_⟩,
        rfl⟩
      exact (hd₀P τ ((abs_le.2 hτ).trans (by linarith))).2.2.2.2.2 z
        ⟨hz0, show P.height z ≤ η₁ by linarith⟩
    sheetBand := sband
    isOpenEmbedding_sheetBand := isOpen_univ.isOpenEmbedding_subtypeVal.comp hB'
    sheetBand_zero := fun l => (hsv _).trans (hfix hG' w _)
    im_sheetBand := fun l s => by
      rw [hsv]
      exact (hGs l.1 l.2.1 _ (hwt s).le).1.trans (by rw [hl0 l.1 l.2.1, zero_add])
    re_sheetBand_pos := fun l s => by
      rw [hsv]
      exact (hGs l.1 l.2.1 _ (hwt s).le).2.1
    mem_range_sheetBand := fun z h1 h2 h3 => by
      rw [show range sband = Subtype.val '' range B' from range_comp' _ _, hBrange]
      exact ⟨⟨z, mem_univ z⟩, ⟨h1, h2, h3⟩, rfl⟩
    height_sheetBand_eq := fun l s h => by
      rw [hsv]
      exact (hGs l.1 l.2.1 _ (hwt s).le).2.2.1 (by linarith)
    depth_le_height_sheetBand := fun l s h => by
      rw [hsv]
      obtain ⟨-, -, h1, h2⟩ := hGs l.1 l.2.1 _ (hwt s).le
      rcases le_or_gt (P.height l.1) η with h' | h'
      · rw [h1 h']
        linarith
      · linarith [h2 h']
    collar_zero := fun x => (hcv x _).trans (hfix hF d _)
    height_collar := fun x t => by
      rw [hcv]
      exact hFh x.1 x.2 _ ((hdt t).trans (by linarith))
    window := W
    isOpenEmbedding_window := hW
    window_zero := fun l => (hWv _).trans (hfix hG w _)
    im_window := fun l s => by
      show u (W (l, s)).1 = _
      rw [hWv, hGu l.1 (hrim l.2) _ (hwt s).le, hu0 l.1 l.2, zero_add]
    re_window_pos := fun l s => ((hmemW _).1 (mem_range_self (l, s))).2
    mem_range_window := fun x h1 h2 => (hmemW x).2 ⟨h1, h2⟩
    apply_collar := fun l s t ht => by
      obtain ⟨h1, h2⟩ := (hmemW _).1 (mem_range_self (l, s))
      obtain ⟨h3, h4⟩ := hFu _ ⟨(W (l, s)).2, h1.le.trans hwδ, h2.le⟩ _ (hdt t)
      rw [hcv]
      refine hφ.apply_eq_apply ?_ (W (l, s)).2.ge h3 h4 h2
      rw [hFh _ (W (l, s)).2 _ ((hdt t).trans (by linarith))]
      positivity
    gauge_collar := fun x t hx ht => by
      rw [hcv]
      have h1 := (hdF _ (hdt t)).2.2.2.2.1 x.1 x.2
      have h2 : w ^ 2 ≤ Piece.cutGauge φ x.1 := by
        have hn := hφ.norm_eq_one x.1 (show P.height x.1 = 0 from x.2).ge
        have hn' : (φ x.1).re * (φ x.1).re + (φ x.1).im * (φ x.1).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
        simp only [Piece.cutGauge, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.one_re, Complex.one_im, sub_zero]
        rcases le_or_gt w |u x.1| with h | h
        · nlinarith [abs_mul_abs_self (φ x.1).im, mul_self_nonneg ((φ x.1).re - 1),
            show w ≤ |(φ x.1).im| from h]
        · have : ¬0 < (φ x.1).re := fun hr => hx ((hmemW x).2 ⟨h, hr⟩)
          nlinarith [not_lt.1 this]
      linarith [(abs_lt.1 h1).1]
    band := K
    isOpenEmbedding_band := hK
    band_zero := fun a => (hKv _).trans (hfix hH m _)
    sign_band := fun a s => by
      rw [hKv, hHσ a.1 (hsut a.2) _ (hmt s).le, show P.sign a.1 = 0 from a.2.2, zero_add]
    mem_range_band := fun x h => by rw [hKrange]; exact h
    apply_band := fun a s h => by
      have hb : (K (a, s)).1 = H (m * s) a.1 := hKv _
      obtain ⟨h1, h2, h3⟩ : u (K (a, s)).1 = u a.1 ∧ 0 < (φ (K (a, s)).1).re ∧
          0 < (φ a.1).re := by
        rcases h with h | h
        · have := hHu a.1 (hSsub (hsut a.2)) ⟨a.2.1, h.1.le.trans hwδ, h.2.le⟩ _ (hmt s).le
          rw [hb]
          exact ⟨this.1, this.2, h.2⟩
        · obtain ⟨h1, h2⟩ := (hmemW _).1 h
          have hzS : (K (a, s)).1 ∈ S δ := ⟨(K (a, s)).2, by
            show |P.sign _| ≤ δ
            rw [hb, hHσ a.1 (hsut a.2) _ (hmt s).le, show P.sign a.1 = 0 from a.2.2, zero_add]
            linarith [hmt s]⟩
          have := hHu _ hzS ⟨(K (a, s)).2, h1.le.trans hwδ, h2.le⟩ (-(m * s))
            (by rw [abs_neg]; exact (hmt s).le)
          rw [hb, ← hH.map_add, neg_add_cancel, hH.map_zero] at this
          rw [hb] at h2 ⊢
          exact ⟨this.1.symm, h2, this.2⟩
      exact hφ.apply_eq_apply (show P.height _ = 0 from (K (a, s)).2).ge
        (show P.height a.1 = 0 from a.2.1).ge h1 h2 h3
    sign_collar_eq := fun x t h => by
      rw [hcv]
      exact hFσ x.1 ⟨x.2, h.le.trans hmδ⟩ _ (hdt t)
    margin_le_sign_collar := fun x t h => by
      rw [hcv]
      linarith [(abs_lt.1 ((hdF _ (hdt t)).2.2.2.1 x.1 x.2)).1]
    sign_collar_le := fun x t h => by
      rw [hcv]
      linarith [(abs_lt.1 ((hdF _ (hdt t)).2.2.2.1 x.1 x.2)).2]
    sign_window_eq := fun l s h => by
      rw [hWv]
      exact hGσ l.1 (hRsub (hrim l.2)) (h.le.trans hmδ) _ (hwt s).le
    margin_le_sign_window := fun l s h => by
      rw [hWv]
      linarith [(abs_lt.1 ((hwG _ (hwt s).le).2.2.2 l.1 (hRsub (hrim l.2)))).1]
    sign_window_le := fun l s h => by
      rw [hWv]
      linarith [(abs_lt.1 ((hwG _ (hwt s).le).2.2.2 l.1 (hRsub (hrim l.2)))).2]
    exists_speed := fun f hf => ?_ },
    fun x t => by
      show z (collar (x, t)) = r ↔ _
      rw [hcv]
      exact hdz _ (hdt t) x.1 x.2,
    fun l s => by
      show z (W (l, s)).1 = r ↔ _
      rw [hWv]
      exact hwz _ (hwt s).le l.1 (hRsub (hrim l.2)),
    fun a s => by
      show z (K (a, s)).1 = r ↔ _
      rw [hKv]
      exact hmz _ (hmt s).le a.1 (hSsub (hsut a.2))⟩
  -- the speeds of a smooth function in the coordinates
  have hflow : ∀ {Φ : ℝ → N → N} {U : N → EuclideanSpace ℝ (Fin 3)}, IsFlowOf Φ U →
      ∀ {g : (ℝ × ℝ) × N → N}, ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 3)) (𝓡 3) ∞ g →
      ∀ {t : (ℝ × ℝ) × N → ℝ}, ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 3)) 𝓘(ℝ) ∞ t →
      ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 3)) (𝓡 3) ∞ fun q => Φ (t q) (g q) :=
    fun h g hg t ht => h.contMDiff.comp (ht.prodMk hg)
  have hτ : ∀ c : ℝ, ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : (ℝ × ℝ) × N => c * q.1.1 := fun c =>
    contMDiff_const.mul (contMDiff_fst.comp contMDiff_fst)
  have hs : ∀ c : ℝ, ContMDiff ((𝓘(ℝ).prod 𝓘(ℝ)).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun q : (ℝ × ℝ) × N => c * q.1.2 := fun c =>
    contMDiff_const.mul (contMDiff_snd.comp contMDiff_fst)
  obtain ⟨C₁, hC₁⟩ := exists_speed_bound (F := fun _ s x => f (F (d * s) x))
    (hf.comp (hflow hF contMDiff_snd (hs d))) hE
  obtain ⟨C₂, hC₂⟩ := exists_speed_bound (F := fun τ s x => f (F (d * τ) (G (w * s) x)))
    (hf.comp (hflow hF (hflow hG contMDiff_snd (hs w)) (hτ d))) hE
  obtain ⟨C₃, hC₃⟩ := exists_speed_bound (F := fun τ s x => f (F (d * τ) (H (m * s) x)))
    (hf.comp (hflow hF (hflow hH contMDiff_snd (hs m)) (hτ d))) hE
  obtain ⟨C₄, hC₄⟩ := exists_speed_bound (F := fun _ s x => f (G' (w * s) x))
    (hf.comp (hflow hG' contMDiff_snd (hs w))) P.isCompactSide.isCompact
  refine ⟨max (max C₁ C₄) (max C₂ C₃), fun x t t' => ?_, fun l s s' t => ?_, fun a s s' t => ?_,
    fun l s s' => ?_⟩
  · rw [hcv, hcv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (abs_nonneg _))
    exact hC₁ x.1 x.2 0 (by norm_num) _ (Ioo_subset_Icc_self t.2) _ (Ioo_subset_Icc_self t'.2)
  · rw [hcv, hcv, hWv, hWv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (abs_nonneg _))
    exact hC₂ l.1 l.2.1 _ (Ioo_subset_Icc_self t.2) _ (Ioo_subset_Icc_self s.2) _
      (Ioo_subset_Icc_self s'.2)
  · rw [hcv, hcv, hKv, hKv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_right _ _)) (abs_nonneg _))
    exact hC₃ a.1 a.2.1 _ (Ioo_subset_Icc_self t.2) _ (Ioo_subset_Icc_self s.2) _
      (Ioo_subset_Icc_self s'.2)
  · rw [hsv, hsv]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (abs_nonneg _))
    exact hC₄ l.1 l.2.1.1 0 (by norm_num) _ (Ioo_subset_Icc_self s.2) _
      (Ioo_subset_Icc_self s'.2)

/-- A sheet has coordinates adapted to the cut along it. -/
theorem Piece.IsSheet.nonempty_cutCollar {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) :
    Nonempty (CutCollar P φ) :=
  have ⟨C, _⟩ := hφ.exists_cutCollar_level (z := fun _ => 0) (r := 1) contMDiff_const
    (fun _ _ h => absurd h zero_ne_one) (fun _ _ _ h => absurd h zero_ne_one)
    (fun _ _ _ h => absurd h zero_ne_one) fun _ _ _ _ => zero_ne_one
  ⟨C⟩

end Canon.Sutured

end

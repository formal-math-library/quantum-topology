/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.TrivialArc
import Canon.Lemmas.SLnSkein.HalfEdges
import Canon.Lemmas.Skein.SLnCounit.HalfPlaneEvaluation
import Canon.Lemmas.Skein.SLnCut.VertexValue
import Canon.Lemmas.Skein.Wall.HalfPlaneSqueeze

/-!
# A crossing in front of a sink

Two strands run from the wall of the thickened half-plane into a sink, once parallel and once
crossing.  The second web is isotopic to a sink with straight edges whose heights are exchanged,
which differs from the first one by a half turn of the framing.  The stated skein with `q = 1`
has opposite values on the two webs, so they are not isotopic.

## Main results

* `Skein.WebPicture.not_isotopic_sunkCrossing`: the two webs are not isotopic.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace Skein.WebPicture

open WallTangle

/-- The second coordinates, up to a factor, of edges into a sink: for `r = 0` parallel if `σ = 1`
and crossing if `σ = -1`, and straight for `r = 1`. -/
def sinkProfile (σ r u : ℝ) : ℝ :=
  (1 - r) * ((σ + (1 - σ) * smoothTransition (5 - 6 * u)) * fan (6 * u)) + r * fan (2 * u)

/-- The heights of these edges, up to a factor. -/
def sinkHeight (r u : ℝ) : ℝ :=
  (1 - r) * smoothTransition (6 * u - 7 / 2) + r * spreadProfile u

/-- Edges into a sink, as functions of the time from it. -/
def sinkPath (σ r : ℝ) (a : Fin 2) : ℝ → ModelVec :=
  rayCurve ((3 - r) / 2) 0 (-strandPos 2 a) (sinkProfile σ r)
    fun u => -σ * strandPos 2 a * sinkHeight r u

/-- The coordinates depend smoothly on all parameters. -/
theorem contDiff_sinkProfile (σ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => sinkProfile σ p.1 p.2 := by
  have hF : ∀ k : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℝ => fan (k * p.2) := fun k =>
    (contDiff_fan_mul k).comp contDiff_snd
  exact ((contDiff_const.sub contDiff_fst).mul ((contDiff_const.add (contDiff_const.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_snd))))).mul
      (hF 6))).add (contDiff_fst.mul (hF 2))

/-- The heights depend smoothly on all parameters. -/
theorem contDiff_sinkHeight : ContDiff ℝ ∞ fun p : ℝ × ℝ => sinkHeight p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul (smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_snd).sub contDiff_const))).add
      (contDiff_fst.mul (contDiff_spreadProfile.comp contDiff_snd))

/-- The edges leave the sink in different directions. -/
theorem deriv_sinkProfile (σ r : ℝ) : deriv (sinkProfile σ r) 0 = 6 - 4 * r := by
  have hd : ∀ k : ℝ, HasDerivAt (fun u => fan (k * u)) k 0 := fun k =>
    ((contDiff_fan_mul k).differentiable (by simp) 0).hasDerivAt.congr_deriv (deriv_fan_mul k)
  have hA : HasDerivAt (fun u : ℝ => σ + (1 - σ) * smoothTransition (5 - 6 * u))
      (deriv (fun u : ℝ => σ + (1 - σ) * smoothTransition (5 - 6 * u)) 0) 0 :=
    ((contDiff_const.add (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul contDiff_id))))).differentiable
        (n := (∞ : WithTop ℕ∞)) (by simp) 0).hasDerivAt
  refine ((((hA.fun_mul (hd 6)).const_mul (1 - r)).fun_add ((hd 2).const_mul r)).deriv).trans ?_
  rw [mul_zero, fan_zero, mul_zero, smoothTransition.one_of_one_le (by norm_num)]
  ring

/-- The edges are bounded. -/
theorem abs_sinkProfile_le {σ r u : ℝ} (hσ : |σ| = 1) (hr : r ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) :
    |sinkProfile σ r u| ≤ 3 := by
  obtain ⟨a0, a1⟩ := fan_mem (show 0 ≤ 6 * u by linarith)
  obtain ⟨b0, b1⟩ := fan_mem (show 0 ≤ 2 * u by linarith)
  have c0 := smoothTransition.nonneg (5 - 6 * u)
  have c1 := smoothTransition.le_one (5 - 6 * u)
  have h1 : |σ + (1 - σ) * smoothTransition (5 - 6 * u)| ≤ 1 := by
    rw [abs_le]
    rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl <;> constructor <;> nlinarith
  have h2 : |(σ + (1 - σ) * smoothTransition (5 - 6 * u)) * fan (6 * u)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg a0]
    exact mul_le_one₀ h1 a0 a1
  exact (abs_interp_le (h2.trans (by norm_num)) ((abs_of_nonneg b0).trans_le
    (b1.trans (by norm_num))) hr)

/-- The heights are bounded. -/
theorem sinkHeight_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    sinkHeight r u ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨b0, b1⟩ := spreadProfile_mem u
  have c0 := smoothTransition.nonneg (6 * u - 7 / 2)
  have c1 := smoothTransition.le_one (6 * u - 7 / 2)
  rw [sinkHeight, mem_Icc]
  constructor <;> nlinarith [hr.1, hr.2]

/-- Away from the sink the edges are apart. -/
theorem sinkProfile_ne_zero_or {σ r u : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hu : 0 < u) :
    sinkProfile σ r u ≠ 0 ∨ sinkHeight r u ≠ 0 := by
  have h2 := fan_pos (show 0 < 2 * u by linarith)
  have h6 := fan_pos (show 0 < 6 * u by linarith)
  rcases hr.2.lt_or_eq with h | rfl
  · by_cases h7 : 7 / 2 < 6 * u
    · have h1 := smoothTransition.pos_of_pos (x := 6 * u - 7 / 2) (by linarith)
      exact .inr (add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) h1)
        (mul_nonneg hr.1 (spreadProfile_mem u).1)).ne'
    · refine .inl (ne_of_gt ?_)
      rw [sinkProfile, smoothTransition.one_of_one_le (by linarith)]
      have := mul_pos (sub_pos.2 h) h6
      nlinarith [mul_nonneg hr.1 h2.le]
  · exact .inl (by simpa [sinkProfile] using h2.ne')

/-- **The edges form a fan at the sink** at all times. -/
theorem isFan_sinkPath {σ r : ℝ} (hσ : |σ| = 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    IsFan (sinkPath σ r) fun a u =>
      ((!₂[-((3 - r) / 2), -strandPos 2 a * deriv (sinkProfile σ r) u],
        deriv (fun u => -σ * strandPos 2 a * sinkHeight r u) u) : ModelVec) := by
  have hi : ContDiff ℝ ∞ fun u : ℝ => (r, u) := contDiff_const.prodMk contDiff_id
  have hP : ContDiff ℝ ∞ (sinkProfile σ r) := (contDiff_sinkProfile σ).comp hi
  have hH : ContDiff ℝ ∞ (sinkHeight r) := contDiff_sinkHeight.comp hi
  have hc : 0 < (3 - r) / 2 := by linarith [hr.2]
  have hs : ∀ a : Fin 2, |strandPos 2 a| ≤ 1 := fun a => (abs_strandPos_lt_one a).le
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have h1 : sinkHeight r 1 = 1 := by
    rw [sinkHeight, spreadProfile_one, smoothTransition.one_of_one_le (by norm_num)]
    ring
  have h0 : sinkProfile σ r 0 = 0 ∧ sinkHeight r 0 = 0 := by
    simp [sinkProfile, sinkHeight, fan_zero, spreadProfile_zero,
      smoothTransition.zero_of_nonpos (x := (-(7 / 2) : ℝ)) (by norm_num)]
  refine ⟨fun a u => hasDerivAt_ray (hP.differentiable (by simp) u)
    ((hH.differentiable (by simp) u).const_mul _), fun a => contDiff_ray contDiff_const
      contDiff_const contDiff_const hP (contDiff_const.mul hH) contDiff_id, fun a a' => ?_,
    fun a u hu => mul_pos hc (sub_pos.2 hu.2), fun a => ?_, fun a u hu => ⟨?_, fun l => ?_, ?_⟩,
    fun a u _ h => ?_, fun a a' u hu u' hu' he => ?_, fun a a' hne c _ h => ?_, fun a a' h => ?_⟩
  · simp [sinkPath, rayCurve, h0]
  · show (3 - r) / 2 * (1 - 1) = 0
    ring
  · exact mul_nonneg hc.le (sub_nonneg.2 hu.2)
  · fin_cases l
    · show |(3 - r) / 2 * (1 - u)| ≤ 3
      rw [abs_of_nonneg (mul_nonneg hc.le (sub_nonneg.2 hu.2))]
      nlinarith [hu.1, hu.2, hr.1, hr.2]
    · show |0 + -strandPos 2 a * sinkProfile σ r u| ≤ 3
      rw [zero_add, abs_mul, abs_neg]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hs a)).trans (abs_sinkProfile_le hσ hr hu.1)
  · show |-σ * strandPos 2 a * sinkHeight r u| ≤ 3
    obtain ⟨k0, k1⟩ := sinkHeight_mem hr u
    rw [abs_mul, abs_mul, abs_neg, hσ, one_mul, abs_of_nonneg k0]
    exact (mul_le_one₀ (hs a) k0 k1).trans (by norm_num)
  · exact hc.ne' (neg_eq_zero.1 (congrArg (fun z => z 0) h))
  · have hx : (3 - r) / 2 * (1 - u) = (3 - r) / 2 * (1 - u') := congrArg (fun z => z.1 0) he
    obtain rfl : u = u' := by linarith [mul_left_cancel₀ hc.ne' hx]
    rcases hu.1.lt_or_eq with hpos | hz
    · refine .inl ⟨strandPos_injective 2 ?_, rfl⟩
      rcases sinkProfile_ne_zero_or (σ := σ) hr hpos with h | h
      · have hY : 0 + -strandPos 2 a * sinkProfile σ r u =
            0 + -strandPos 2 a' * sinkProfile σ r u := congrArg (fun z => z.1 1) he
        exact neg_injective (mul_right_cancel₀ h (add_left_cancel hY))
      · have hZ : -σ * strandPos 2 a * sinkHeight r u = -σ * strandPos 2 a' * sinkHeight r u :=
          congrArg (fun z => z.2) he
        exact mul_left_cancel₀ (neg_ne_zero.2 hσ0) (mul_right_cancel₀ h hZ)
    · exact .inr ⟨hz.symm, hz.symm⟩
  · have e1 : -((3 - r) / 2) = c * -((3 - r) / 2) := congrArg (fun z => z 0) h
    have e2 : -strandPos 2 a' * deriv (sinkProfile σ r) 0 =
        c * (-strandPos 2 a * deriv (sinkProfile σ r) 0) := congrArg (fun z => z 1) h
    obtain rfl : c = 1 := mul_right_cancel₀ (neg_ne_zero.2 hc.ne') (by rw [one_mul, ← e1])
    rw [one_mul] at e2
    have e3 : deriv (sinkProfile σ r) 0 ≠ 0 := by
      rw [deriv_sinkProfile]
      linarith [hr.2]
    exact hne (strandPos_injective 2 (neg_injective (mul_right_cancel₀ e3 e2)).symm)
  · have hZ : -σ * strandPos 2 a * sinkHeight r 1 = -σ * strandPos 2 a' * sinkHeight r 1 := h
    rw [h1, mul_one, mul_one] at hZ
    exact strandPos_injective 2 (mul_left_cancel₀ (neg_ne_zero.2 hσ0) hZ)

/-- The half-plane stretched away from the wall is a half-disc. -/
theorem isOrientedHalfDisc_stretched :
    IsOrientedHalfDisc halfPlaneOrientation (halfPlaneSqueeze 2) :=
  ⟨(contMDiff_preserves_halfPlaneSqueeze two_ne_zero).1,
    (contMDiff_preserves_halfPlaneSqueeze two_ne_zero).2,
    (injective_halfPlaneSqueeze two_ne_zero).injOn, fun x =>
      (mem_boundary_halfPlane _).trans (halfPlaneSqueeze_val_zero_eq_zero_iff two_ne_zero x)⟩

/-- The empty web has room for webs in the stretched half-box. -/
theorem isBase_stretched : IsBase halfPlaneOrientation (halfPlaneSqueeze 2) id 2
    (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
    (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
    (Fin.elim0 : Fin 0 → Fin 0 × Bool) Fin.elim0 Fin.elim0 :=
  FurtherTheorems.SLnInjective.isBase_empty halfPlaneOrientation 2 isOrientedHalfDisc_stretched

/-- **Webs of two edges into a sink as tangles in a half-box.** -/
theorem plug_eq_halfWeb {g k : Fin 2 → ℝ → ℝ} (h : IsSinkPair 0 g k) (s : Fin 2 → Fin 2)
    {γ : Fin 2 → ℝ → ModelVec} (σ : Equiv.Perm (Fin 2))
    (hT : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2) Fin.elim0
      (bandTangle true γ (s ∘ σ) (s ∘ σ)))
    (hγ : ∀ a t, γ a (1 - t) = (!₂[3 / 2 * t, g (σ a) (6 * t)], k (σ a) (6 * t))) :
    isBase_stretched.plug Fin.elim0 hT = halfWeb h s := by
  have hp : ∀ t y : ℝ, halfPlaneSqueeze 2 (halfPoint (3 / 2 * t) y) = halfPoint (6 * t) y := by
    intro t y
    refine PuncturedHalfPlane.ext_val ?_ rfl
    rw [halfPlaneSqueeze_val_zero]
    show 2 ^ 2 * max (3 / 2 * t) 0 = max (6 * t) 0
    rw [mul_max_of_nonneg _ _ (by norm_num)]
    congr 1 <;> ring
  have he : ∀ a : Fin 2, pieceCurve (I := 𝓡∂ 2) (halfPlaneSqueeze 2) id
      (bandTangle true γ (s ∘ σ) (s ∘ σ)) (.inr a) = halfEdge 0 (g (σ a)) (k (σ a)) := by
    intro a
    funext t
    have ht : (6 : ℝ) * t = affineTime 0 6 t := by simp [affineTime, mul_comm]
    refine tangentBundle_ext ?_ ?_
    · show (halfPlaneSqueeze 2 (modelPoint (γ a (1 - t))).1, (modelPoint (γ a (1 - t))).2) =
        (halfPoint (affineTime 0 6 t) (g (σ a) (affineTime 0 6 t)), k (σ a) (affineTime 0 6 t))
      rw [hγ, ← ht, ← hp]
      rfl
    · show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (halfPlaneSqueeze 2) id) (modelPoint (γ a (1 - t)))
          ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1)
      rw [mfderiv_prodMap (isOrientedHalfDisc_stretched.1.mdifferentiableAt (by simp))
        mdifferentiableAt_id, mfderiv_id]
      exact Prod.ext (ContinuousLinearMap.map_zero
        (mfderiv (𝓡∂ 2) (𝓡∂ 2) (halfPlaneSqueeze 2) _)) rfl
  have he' : plugEdge (I := 𝓡∂ 2) (halfPlaneSqueeze 2) id (Fin.elim0 : Fin 0 → ℝ →
        TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ))
        (Fin.elim0 : Fin 0 → Fin 0 × Bool) Fin.elim0 (bandTangle true γ (s ∘ σ) (s ∘ σ)) =
      fun j : Fin 2 => halfEdge 0 (g (σ j)) (k (σ j)) := by
    refine funext fun j : Fin 2 => ?_
    have hj : (j : Fin (0 + 2)) = Fin.natAdd 0 j := Fin.ext (Nat.zero_add _).symm
    refine ((congrArg _ hj).trans (Fin.append_right _ _ j)).trans (he j)
  have hs : plugState (Fin.elim0 : Fin 0 → Bool → Fin 2) (Fin.elim0 : Fin 0 → Fin 0 × Bool)
      (bandTangle true γ (s ∘ σ) (s ∘ σ)) = fun (j : Fin 2) _ => s (σ j) := by
    refine funext fun j : Fin 2 => ?_
    have hj : (j : Fin (0 + 2)) = Fin.natAdd 0 j := Fin.ext (Nat.zero_add _).symm
    refine ((congrArg _ hj).trans (Fin.append_right _ _ j)).trans (funext fun b => ?_)
    cases b <;> rfl
  refine FramedWeb.ext ?_ ?_ ?_
  · exact (congrArg (webFrames Fin.elim0) he').trans (congrArg (_ ∪ ·)
      (σ.surjective.iUnion_comp fun j => framedPoints (halfEdge 0 (g j) (k j)) (Icc 0 1)))
  · refine (congrArg webVertices he').trans (Set.ext fun p => and_congr_right fun _ =>
      ⟨fun ⟨x, hx⟩ => ⟨(σ x.1, x.2), hx⟩, fun ⟨x, hx⟩ => ⟨(σ.symm x.1, x.2), ?_⟩⟩)
    simpa [endFrame] using hx
  · refine (congrArg₂ webStates he' hs).trans (funext fun l => Set.ext fun p => and_congr_right
      fun _ => ⟨fun ⟨x, hx⟩ => ⟨(σ x.1, x.2), hx⟩, fun ⟨x, hx⟩ => ⟨(σ.symm x.1, x.2), ?_⟩⟩)
    simpa [endFrame] using hx

/-- The coordinates of the strands from the wall. -/
theorem wallPair_apply (b : ℝ) (i : Fin 2) (t : ℝ) :
    wallPairY b i t = (strandPos 2 i + (-2 * b - 1) * strandPos 2 i * smoothTransition (t - 1)) *
      fan (6 - t) ∧ wallPairZ i t = strandPos 2 i * smoothTransition (5 / 2 - t) := by
  have h0 : strandPos 2 0 = -1 / 2 := by norm_num [strandPos]
  have h1 : strandPos 2 1 = 1 / 2 := by norm_num [strandPos]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [h0]
    exact ⟨show sunkStrand (-1 / 2) b t = _ by rw [sunkStrand]; ring, rfl⟩
  · rw [h1]
    exact ⟨show sunkStrand (1 / 2) (-b) t = _ by rw [sunkStrand]; ring, rfl⟩

/-- **The value of two strands from the wall into a sink**, parallel or crossing. -/
theorem mk_halfWeb_wall {R : Type*} [CommRing R] {v : Rˣ} {σ b : ℝ} {d : ℕ}
    {p : Equiv.Perm (Fin 2)} (hσ : |σ| = 1) (hb : σ = -2 * b)
    (hp : ∀ a, strandPos 2 (p a) = -σ * strandPos 2 a) (hd : Garside.Perm.invCount p + d = 1)
    (h : IsSinkPair 0 (wallPairY b) wallPairZ) (s : Fin 2 → Fin 2) :
    StatedSLnSkein.mk halfPlaneOrientation R v (halfWeb h s) =
      (((exchangeFactor 2 v ^ d : Rˣ) : R) * starValue v s) • 1 := by
  have hT : ∀ r ∈ Icc (0 : ℝ) 1, IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2)
      Fin.elim0 (bandTangle true (sinkPath σ r) (s ∘ p) (s ∘ p)) := fun r hr =>
    (isFan_sinkPath hσ hr).isTangle
  have h1 : sinkPath σ 1 = spreadCurve 2 (strandPos 2 ∘ p) := by
    funext a u
    simp [sinkPath, spreadCurve, rayCurve, sinkProfile, sinkHeight, hp]
    norm_num
  have h₀ := isTangle_level (side := fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2)
    (line := Fin.elim0) (a := Fin.elim0) (h := Fin.elim0) (st := (Fin.elim0 : Fin 0 → Fin 2))
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
  have h5 : isBase_stretched.plug Fin.elim0 h₀ = ∅ := by
    refine FramedWeb.ext ?_ ?_ ?_
    · refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      rcases hx with hx | hx <;> obtain ⟨i, -⟩ := mem_iUnion.1 hx <;> exact i.elim0
    · exact eq_empty_iff_forall_notMem.2 fun x ⟨_, y, _⟩ => y.1.elim0
    · exact funext fun k => eq_empty_iff_forall_notMem.2 fun x ⟨_, y, _⟩ => y.1.elim0
  have h6 : StatedSLnSkein.mk halfPlaneOrientation R v
      (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) 2) = 1 :=
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hs : IsTangle (fun i => ((Fin.elim0 : Fin 0 → Fin 0 × Bool) i).2) Fin.elim0
      (spreadStar 2 true (strandPos 2 ∘ p) (s ∘ p)) := by
    rw [spreadStar, ← h1]
    exact hT 1 h11
  have h7 := isBase_stretched.mk_plug_spread_perm (R := R) (v := v) (m := 1) Fin.elim0 true h₀ d p
    hd s hs
  rw [h5, h6] at h7
  rw [← plug_eq_halfWeb h s p (hT 0 h01) fun a t => ?_]
  · refine (isBase_stretched.mk_plug_band_congr Fin.elim0 (G := sinkPath σ) hT (fun a => ?_) rfl h1
      (hT 0 h01) hs).trans h7
    exact (contDiff_ray ((contDiff_const.sub contDiff_fst).div_const 2) contDiff_const
      contDiff_const (contDiff_sinkProfile σ) (contDiff_const.mul contDiff_sinkHeight)
      contDiff_snd).contDiffOn
  · have hq : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    obtain ⟨e1, e2⟩ := wallPair_apply b (p a) (6 * t)
    rw [e1, e2, hp, ← hb]
    refine Prod.ext ?_ ?_
    · ext l
      fin_cases l
      · show (3 - 0) / 2 * (1 - (1 - t)) = 3 / 2 * t
        ring
      · show 0 + -strandPos 2 a * sinkProfile σ 0 (1 - t) = (-σ * strandPos 2 a + (σ - 1) *
          (-σ * strandPos 2 a) * smoothTransition (6 * t - 1)) * fan (6 - 6 * t)
        rw [sinkProfile, show 5 - 6 * (1 - t) = 6 * t - 1 by ring,
          show 6 * (1 - t) = 6 - 6 * t by ring]
        linear_combination strandPos 2 a * fan (6 - 6 * t) * smoothTransition (6 * t - 1) * hq
    · show -σ * strandPos 2 a * sinkHeight 0 (1 - t) = _
      rw [sinkHeight, show 6 * (1 - t) - 7 / 2 = 5 / 2 - 6 * t by ring]
      ring

/-- **The two webs with one coefficient**: with `q = 1` a crossing changes the sign. -/
theorem mk_sunk_neg {R : Type*} [CommRing R] :
    StatedSLnSkein.mk halfPlaneOrientation R 1 (sunkParallel ![0, 1]) = 1 ∧
      StatedSLnSkein.mk halfPlaneOrientation R 1 (sunkCrossing ![0, 1]) = -1 := by
  have h1 : starValue (1 : Rˣ) ![(0 : Fin 2), 1] = 1 := by
    have h := starValue_perm (v := (1 : Rˣ)) (m := 1) 1
    have h2 : ⇑(1 : Equiv.Perm (Fin (1 + 1))) = ![(0 : Fin 2), 1] := by decide
    rw [h2] at h
    rw [h]
    simp
  constructor
  · rw [sunkParallel, mk_halfWeb_wall (σ := 1) (d := 0) (p := Fin.revPerm) abs_one (by norm_num)
      (fun a => by rw [Fin.revPerm_apply, strandPos_rev]; ring) (invCount_rev 1), h1]
    simp
  · rw [sunkCrossing, mk_halfWeb_wall (σ := -1) (d := 1) (p := 1) (by simp) (by norm_num)
      (fun a => by simp) (by simp), h1]
    simp [exchangeFactor, SLnSkein.qParam]

/-- **A crossing in front of a sink is no isotopy**: the web of two strands that cross on their way
from the wall into a sink is not isotopic to the one with parallel strands. -/
theorem not_isotopic_sunkCrossing :
    ¬ (sunkCrossing ![0, 1]).Isotopic (sunkParallel ![0, 1]) := fun h => by
  obtain ⟨ε, hε, -⟩ := SLnCounit.exists_isEvaluation (R := ℚ) (n := 2) 1 le_rfl
  obtain ⟨h1, h2⟩ := mk_sunk_neg (R := ℚ)
  have h3 := congrArg ε (h2.symm.trans ((StatedSLnSkein.mk_eq_of_isotopic h).trans h1))
  rw [map_neg, hε.map_one] at h3
  norm_num at h3

end Skein.WebPicture

end

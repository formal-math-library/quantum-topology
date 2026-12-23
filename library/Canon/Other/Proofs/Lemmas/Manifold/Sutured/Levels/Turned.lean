import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.Width
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials
import Canon.Other.Proofs.Lemmas.Analysis.RegularParameter
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# A sheet turned near the edge

A smooth family of angles, zero at the start, turns a sheet. If on the edge every stage of the turn
is transversal to the edge and to the sutures and leaves the filled sutures off one, a path of
sheets makes it: the turn is cut off in the family parameter by a function of the height, so along
vectors tangent to a level of the height the cut-off turn moves like one stage of the full one.

## Main results

* `Canon.Sutured.Piece.IsSheet.exists_turned`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A member of a family read at a varying parameter moves along a vector that keeps the parameter
as the member itself. -/
private theorem mvfderiv_comp_param {G : ℝ × N → ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ G) {a : N → ℝ}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a) {x : N} {w : TangentSpace (𝓡 3) x}
    (hw : mvfderiv (𝓡 3) a x w = 0) :
    mvfderiv (𝓡 3) (fun y => G (a y, y)) x w = mvfderiv (𝓡 3) (fun y => G (a x, y)) x w := by
  have hGd := ((hG (a x, x)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hGd.comp x (f := fun y => (a y, y))
    (((ha x).mdifferentiableAt (by simp)).hasMFDerivAt.prodMk (hasMFDerivAt_id x))
  have h2 := hGd.comp x (f := fun y => (a x, y))
    ((hasMFDerivAt_const (I := 𝓡 3) (I' := 𝓘(ℝ)) (a x) x).prodMk (hasMFDerivAt_id x))
  refine (DFunLike.congr_fun h1.mfderiv w).trans
    (Eq.trans ?_ (DFunLike.congr_fun h2.mfderiv w).symm)
  refine congrArg (mfderiv (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) G (a x, x)) ?_
  exact Prod.ext hw rfl

variable [IsManifold (𝓡 3) ∞ N]

/-- Joint submersion with the members of a family is open in parameter and point. -/
private theorem eventually_surjective_prod_family {h : N → ℝ}
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {G : ℝ × N → ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ G) {v₀ : ℝ} {x : N}
    (hx : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, G (v₀, y))) x)) :
    ∀ᶠ p : ℝ × N in 𝓝 (v₀, x),
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, G (p.1, y))) p.2) := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hes := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 3) (n := ∞)
    (IsManifold.chart_mem_maximalAtlas x)
  set g : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ × ℝ :=
    fun q => (h (e.symm q.2), G (q.1, e.symm q.2))
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ e.target) := isOpen_univ.prod e.open_target
  have hg : ContDiffOn ℝ ∞ g (univ ×ˢ e.target) := by
    have hs := hes.comp contDiff_snd.contMDiff.contMDiffOn
      (fun q (hq : q ∈ (univ : Set ℝ) ×ˢ e.target) => hq.2)
    exact contMDiffOn_iff_contDiffOn.1 ((hh.comp_contMDiffOn hs).prodMk_space
      (hG.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk hs)))
  have hd : ∀ (v : ℝ) {y : N}, y ∈ e.source →
      fderiv ℝ ((fun y => (h y, G (v, y))) ∘ e.symm) (e y) = (fderiv ℝ g (v, e y)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3))) := fun v y hy => by
    have hgd := ((hg.contDiffAt (x := (v, e y))
      (hopen.mem_nhds ⟨mem_univ v, e.map_source hy⟩)).differentiableAt (by simp)).hasFDerivAt
    exact (hgd.comp (e y) (hasFDerivAt_prodMk_right v (e y))).fderiv
  have hmd : ∀ (v : ℝ) (y : N),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, G (v, y))) y := fun v y =>
    ((hh.prodMk_space (hG.comp (contMDiff_const.prodMk contMDiff_id))) y).mdifferentiableAt
      (by simp)
  have h0 := (surjective_mfderiv_iff x hxe (hmd v₀ x)).1 hx
  rw [hd v₀ hxe] at h0
  have hc : ContinuousAt (fun p : ℝ × N => (fderiv ℝ g (p.1, e p.2)).comp
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) (v₀, x) :=
    (((hg.continuousOn_fderiv_of_isOpen hopen (by simp)).continuousAt
      (hopen.mem_nhds ⟨mem_univ v₀, e.map_source hxe⟩)).comp_of_eq
        (continuousAt_fst.prodMk ((e.continuousAt hxe).comp continuousAt_snd)) rfl).clm_comp
      continuousAt_const
  filter_upwards [hc.eventually_mem (isOpen_setOf_surjective.mem_nhds h0),
    continuousAt_snd.eventually_mem (e.open_source.mem_nhds hxe)] with p hp hpe
  refine (surjective_mfderiv_iff x hpe (hmd p.1 p.2)).2 ?_
  rw [hd p.1 hpe]
  exact hp

namespace Piece.IsSheet

variable [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ : N → ℂ}

/-- A sheet is turned by a family of angles: if on the edge every stage of the turn is transversal
to edge and sutures and off one at the filled sutures, a path of sheets makes it. -/
theorem exists_turned (hφ : P.IsSheet φ) {D : ℝ × N → ℝ}
    (hD : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ D) (hD0 : ∀ x, D (0, x) = 0)
    (hrim : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, P.height x = 0 →
      φ x * (Circle.exp (D (u, x)) : ℂ) = 1 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
        (fun y => (P.height y, (φ y * (Circle.exp (D (u, y)) : ℂ)).im)) x) ∧
      (P.sign x = 0 → Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
        (fun y => (P.height y, P.sign y, (φ y * (Circle.exp (D (u, y)) : ℂ)).im)) x)))
    (hfilled : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.filled, φ x * (Circle.exp (D (u, x)) : ℂ) ≠ 1)
    {O : Set N} (hO : IsOpen O) (hEO : P.edge ⊆ O) :
    ∃ Φ : ℝ → N → ℂ, P.IsSheetPath Φ ∧ Φ 0 = φ ∧
      (∀ u, ∀ x ∈ P.edge, Φ u x = φ x * (Circle.exp (D (u, x)) : ℂ)) ∧
      (∃ U, IsOpen U ∧ P.edge ⊆ U ∧ ∀ x ∈ U, Φ 1 x = φ x * (Circle.exp (D (1, x)) : ℂ)) ∧
      ∀ u x, (x ∉ O ∨ ∀ v, D (v, x) = 0) → Φ u x = φ x := by
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have hh := P.isCompactSide.contMDiff
  set ψ : ℝ × N → ℂ := fun p => φ p.2 * (Circle.exp (D p) : ℂ)
  have hψ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ ψ := by
    have hF : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * Complex.exp (p.2 * Complex.I) :=
      contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
    refine (hF.contMDiff.comp ((hφ.contMDiff.comp contMDiff_snd).prodMk_space hD)).congr
      fun p => ?_
    simp [ψ, Circle.coe_exp]
  set G : ℝ × N → ℝ := fun p => (ψ p).im
  have hG : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ G :=
    Complex.imCLM.contDiff.contMDiff.comp hψ
  have hedge : IsCompact P.edge :=
    P.isCompact_side.of_isClosed_subset (isClosed_eq hh.continuous continuous_const)
      fun x (hx : P.height x = 0) => hx.ge
  -- near the edge every stage is transversal to the levels of the height where it is one
  obtain ⟨I, W, -, hW, hI, hEW, hIW⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hedge
    (n := interior {p : ℝ × N | ψ p = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, G (p.1, y))) p.2)})
    isOpen_interior (fun p hp => by
      rw [mem_interior_iff_mem_nhds]
      by_cases h1 : ψ p = 1
      · exact mem_of_superset
          (eventually_surjective_prod_family hh hG ((hrim p.1 hp.1 p.2 hp.2 h1).1))
          fun q hq _ => hq
      · exact mem_of_superset (hψ.continuous.continuousAt.eventually_ne h1)
          fun q hq h => absurd h hq)
  obtain ⟨ρ, hρ, hρ0, hρI⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := (⊤ : ℕ∞))
    (s := P.edge) (t := O) hedge.isClosed (hEO.trans (subset_of_eq hO.interior_eq.symm))
  obtain ⟨U₁, hU₁, hEU₁, hρ1⟩ := eventually_nhdsSet_iff_exists.1 hρ
  obtain ⟨η, hη0, hη⟩ : ∃ η > (0 : ℝ), ∀ y ∈ P.side, P.height y ≤ η → y ∈ W ∩ U₁ := by
    have hsmall : ∀ᶠ η : ℝ in 𝓝 0, ∀ y ∈ P.side, P.height y ≤ |η| → y ∈ W ∩ U₁ :=
      P.isCompact_side.eventually_forall_of_forall_eventually fun y hy => by
        by_cases hy0 : P.height y = 0
        · filter_upwards [continuous_snd.continuousAt.eventually
            ((hW.inter hU₁).mem_nhds ⟨hEW hy0, hEU₁ hy0⟩)] with p hp _ using hp
        · have hc : ContinuousAt (fun p : ℝ × N => P.height p.2 - |p.1|) (0, y) :=
            ((hh.continuous.comp continuous_snd).sub continuous_fst.abs).continuousAt
          filter_upwards [hc.eventually (lt_mem_nhds (show (0 : ℝ) < P.height y - |(0 : ℝ)| by
            rw [abs_zero, sub_zero]; exact lt_of_le_of_ne hy (Ne.symm hy0)))] with p hp h
          exact absurd h (by linarith)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hsmall
    exact ⟨δ / 2, half_pos hδ, fun y hy hyh => hball (y := δ / 2)
      (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
      y hy (hyh.trans (le_abs_self _))⟩
  -- the cut-off
  set c : ℝ → ℝ := fun b => Real.smoothTransition (2 - 2 * (b / η))
  have hc : ContDiff ℝ ∞ c := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const η)))
  set χ : N → ℝ := fun y => ρ y * c (P.height y)
  have hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ := ρ.contMDiff.mul (hc.contMDiff.comp hh)
  have hc1 : ∀ b, b ≤ η / 2 → c b = 1 := fun b hb =>
    Real.smoothTransition.one_of_one_le (by
      have : b / η ≤ 1 / 2 := by rw [div_le_iff₀ hη0]; linarith
      linarith)
  have hc0 : ∀ b, η ≤ b → c b = 0 := fun b hb =>
    Real.smoothTransition.zero_of_nonpos (by
      have : 1 ≤ b / η := by rw [le_div_iff₀ hη0]; linarith
      linarith)
  set U := U₁ ∩ P.height ⁻¹' Iio (η / 2)
  have hU : IsOpen U := hU₁.inter (isOpen_Iio.preimage hh.continuous)
  have hEU : P.edge ⊆ U := fun x (hx : P.height x = 0) =>
    ⟨hEU₁ hx, show P.height x < η / 2 by rw [hx]; exact half_pos hη0⟩
  have hχ1 : ∀ y ∈ U, χ y = 1 := fun y hy => by
    simp [χ, hρ1 y hy.1, hc1 _ (le_of_lt hy.2)]
  set Φ : ℝ → N → ℂ := fun u y => ψ (u * χ y, y)
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × N => Φ p.1 p.2 :=
    hψ.comp ((contMDiff_fst.mul (hχ.comp contMDiff_snd)).prodMk contMDiff_snd)
  have hΦU : ∀ u, ∀ y ∈ U, Φ u y = φ y * (Circle.exp (D (u, y)) : ℂ) := fun u y hy => by
    simp [Φ, ψ, hχ1 y hy]
  have hΦ0 : ∀ u y, χ y = 0 → Φ u y = φ y := fun u y hy => by simp [Φ, ψ, hy, hD0]
  have hev : ∀ u, ∀ x ∈ P.edge, (fun y => (Φ u y).im) =ᶠ[𝓝 x]
      fun y => (φ y * (Circle.exp (D (u, y)) : ℂ)).im := fun u x hx => by
    filter_upwards [hU.mem_nhds (hEU hx)] with y hy
    rw [hΦU u y hy]
  refine ⟨Φ, ⟨hΦ, fun u hu => ⟨hΦ.comp (contMDiff_const.prodMk contMDiff_id), fun x hx => ?_,
    fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hs h1 => ?_, fun x hx => ?_⟩⟩,
    funext fun y => by simp [Φ, ψ, hD0], fun u x hx => hΦU u x (hEU hx),
    ⟨U, hU, hEU, hΦU 1⟩, fun u x hx => ?_⟩
  · simp only [Φ, ψ, norm_mul, Circle.norm_coe, mul_one]
    exact hφ.norm_eq_one x hx
  · rcases lt_or_ge η (P.height x) with hlt | hle
    · have hev : (fun y => (Φ u y).im) =ᶠ[𝓝 x] fun y => (φ y).im := by
        filter_upwards [hh.continuous.continuousAt.eventually (lt_mem_nhds hlt)] with y hy
        rw [hΦ0 u y (by simp [χ, hc0 _ hy.le])]
      rw [hev.mfderiv_eq]
      exact hφ.regular x hx ((hΦ0 u x (by simp [χ, hc0 _ hlt.le])).symm.trans h1)
    · obtain ⟨hxW, hxU⟩ := hη x hx hle
      have hmem : u * χ x ∈ Icc (0 : ℝ) 1 := by
        have h01 : χ x ∈ Icc (0 : ℝ) 1 := by
          simp only [χ, hρ1 x hxU, one_mul]
          exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
        exact ⟨mul_nonneg hu.1 h01.1, mul_le_one₀ hu.2 h01.1 h01.2⟩
      obtain ⟨w, hw⟩ := interior_subset (hIW (mk_mem_prod (hI hmem) hxW)) h1 ((0 : ℝ), (1 : ℝ))
      have hGx : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => G (u * χ x, y) :=
        hG.comp (contMDiff_const.prodMk contMDiff_id)
      have hw' := (mfderiv_pair_apply ((hh x).mdifferentiableAt (by simp))
        ((hGx x).mdifferentiableAt (by simp)) w).symm.trans hw
      have hwh : mvfderiv (𝓡 3) P.height x w = 0 := congrArg Prod.fst hw'
      have hwG : mvfderiv (𝓡 3) (fun y => G (u * χ x, y)) x w = 1 := congrArg Prod.snd hw'
      -- along `w` the cut-off does not change
      have hwχ : mvfderiv (𝓡 3) (fun y => u * χ y) x w = 0 := by
        have hev : (fun y => u * χ y) =ᶠ[𝓝 x] (fun b => u * c b) ∘ P.height := by
          filter_upwards [hU₁.mem_nhds hxU] with y hy
          simp [χ, hρ1 y hy]
        have hd : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ((fun b => u * c b) ∘ P.height) x w = 0 := by
          rw [mfderiv_comp x (((contDiff_const.mul hc).differentiable (by simp)).differentiableAt
            |>.mdifferentiableAt) ((hh x).mdifferentiableAt (by simp))]
          exact (congrArg _ hwh).trans (ContinuousLinearMap.map_zero _)
        simp only [mvfderiv, hev.mfderiv_eq]
        exact hd
      intro h0
      have hne : mvfderiv (𝓡 3) (fun y => G (u * χ y, y)) x w = 1 :=
        (mvfderiv_comp_param hG (a := fun y => u * χ y) (contMDiff_const.mul hχ) hwχ).trans hwG
      exact one_ne_zero ((hne.symm.trans (DFunLike.congr_fun h0 w) : (1 : ℝ) = 0))
  · rw [(EventuallyEq.rfl.prodMk (hev u x hx) : (fun y => (P.height y, (Φ u y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, (φ y * (Circle.exp (D (u, y)) : ℂ)).im)).mfderiv_eq]
    exact (hrim u hu x hx ((hΦU u x (hEU hx)).symm.trans h1)).1
  · rw [(EventuallyEq.rfl.prodMk (EventuallyEq.rfl.prodMk (hev u x hx)) :
      (fun y => (P.height y, P.sign y, (Φ u y).im)) =ᶠ[𝓝 x]
      fun y => (P.height y, P.sign y, (φ y * (Circle.exp (D (u, y)) : ℂ)).im)).mfderiv_eq]
    exact (hrim u hu x hx ((hΦU u x (hEU hx)).symm.trans h1)).2 hs
  · rw [hΦU u x (hEU (P.filled_subset hx).1)]
    exact hfilled u hu x hx
  · rcases hx with hx | hx
    · exact hΦ0 u x (by simp [χ, hρ0 x hx])
    · simp [Φ, ψ, hx]

end Piece.IsSheet

end Canon.Sutured

end

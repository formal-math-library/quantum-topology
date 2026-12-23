/-
Contracting the arcs of a simple closed curve inside the cells of a cut system of a surface.
-/
import Canon.Lemmas.Skein.Fibred.CoreFamily
import Canon.Lemmas.Skein.Fibred.PeriodicPartition
import Canon.Lemmas.Skein.Height
import Canon.Lemmas.Skein.Sawtooth

/-!
# Contracting a curve inside the cells of a cut system

Let the surface `F` be cut along a graph into cells, each of which has radial scalings `σ r`
towards a centre.  A simple closed curve `K` of `F`, read in the thickened surface `F × ℝ` at the
height `0`, can be moved, through cores of framed links, onto a curve which depends only on the
germs of `K` at its crossings with the graph and on the cells its arcs run through: give `K` a
height which rises along the curve, except near one crossing where it falls, and contract the
arcs inside the cells onto the centres.  A point that moves has a height of its own, so the
curves of the family are embedded, and their velocity has a vertical part, so they are immersed;
the short arc on which the height falls does not move and is missed by everything that does,
because what moves stays in a compact part of the cells.

Consequently two simple closed curves which agree near their crossings with the graph and run
through the same cells in between carry the same span of classes of framed links in the skein
module.  This is the step of the finite generation of the skein algebra which shows that the
simple closed curves meeting the graph in a bounded number of points give finitely many classes.

## Main results

* `Skein.Fibred.IsCoreSystem.prodMk`: simple closed curves of the surface with any heights are
  cores of the thickened surface.
* `Skein.Fibred.isCoreFamily_prodMk_of_heights`: a family of curves whose moving points are
  told apart by their heights is a family of cores.
* `Skein.Fibred.exists_periodic_cutoff`, `Skein.Fibred.exists_sawtooth_height`: the cut-off and
  the height used in the contraction.
* `Skein.Fibred.coreSpan_eq_contraction`: the span of the framed links on a curve and on its
  contraction.
* `Skein.Fibred.coreSpan_eq_of_eqOn_nhds`: curves which agree near their crossings with the cut
  locus span the same submodule.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The differential of a curve `s ↦ (k s, h s)` of the thickened surface is injective as soon as
the differential of its shadow `k` is. -/
theorem injective_mfderiv_prodMk_of_fst {k : ℝ → F} {h : ℝ → ℝ} {s : ℝ}
    (hk : MDifferentiableAt 𝓘(ℝ, ℝ) I k s) (hh : DifferentiableAt ℝ h s)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, ℝ) I k s)) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => (k r, h r)) s) := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => (k r, h r)) s :=
    hk.prodMk hh.mdifferentiableAt
  have h1 : (Prod.fst : F × ℝ → F) ∘ (fun r => (k r, h r)) = k := rfl
  have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ)) (I'' := I)
    (g := (Prod.fst : F × ℝ → F)) (f := fun r => (k r, h r)) s mdifferentiableAt_fst hc
  rw [h1] at h2
  rw [h2] at hinj
  exact Function.Injective.of_comp hinj

/-- The differential of a curve `s ↦ (k s, h s)` of the thickened surface is injective as soon as
the derivative of its height `h` does not vanish. -/
theorem injective_mfderiv_prodMk_of_snd {k : ℝ → F} {h : ℝ → ℝ} {s : ℝ}
    (hk : MDifferentiableAt 𝓘(ℝ, ℝ) I k s) (hh : DifferentiableAt ℝ h s)
    (hne : deriv h s ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => (k r, h r)) s) := by
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (fun r => (k r, h r)) s :=
    hk.prodMk hh.mdifferentiableAt
  have h1 : (Prod.snd : F × ℝ → ℝ) ∘ (fun r => (k r, h r)) = h := rfl
  have h2 := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ))
    (g := (Prod.snd : F × ℝ → ℝ)) (f := fun r => (k r, h r)) s mdifferentiableAt_snd hc
  rw [h1] at h2
  have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) h s) := by
    rw [mfderiv_eq_fderiv]
    have key : ∀ w : ℝ, (fderiv ℝ h s) w = 0 → w = 0 := by
      intro w hw
      rw [fderiv_eq_smul_deriv, smul_eq_mul] at hw
      exact (mul_eq_zero.1 hw).resolve_right hne
    exact (injective_iff_map_eq_zero (fderiv ℝ h s)).2 key
  rw [h2] at h3
  exact Function.Injective.of_comp h3

/-- A system of disjoint simple closed curves of the surface `F`, lifted to the thickened surface
`F × ℝ` with any smooth heights of period `1`, is a core system. -/
theorem IsCoreSystem.prodMk {n : ℕ} {k : Fin n → ℝ → F} (hk : IsCoreSystem I k)
    {h : Fin n → ℝ → ℝ} (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hper : ∀ i s, h i (s + 1) = h i s) :
    IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun i s => (k i s, h i s)) := by
  obtain ⟨hsm, hkper, hinj, hsep, hint⟩ := hk
  refine ⟨fun i => (hsm i).prodMk (hh i).contMDiff, fun i s => by
      show (k i (s + 1), h i (s + 1)) = (k i s, h i s)
      rw [hkper, hper],
    fun i s => ?_, fun i j s s' hss' => hsep i j s s' (congrArg Prod.fst hss'), fun i s => ?_⟩
  · exact injective_mfderiv_prodMk_of_fst ((hsm i s).mdifferentiableAt (by simp))
      ((hh i).differentiable (by simp) s) (hinj i s)
  · exact Height.mem_interior_prod_real_iff.2 (hint i s)

/-- **Heights protect a moving shadow.**  Let `(k, h)` be a closed core curve of the thickened
surface `F × ℝ` and `G u`, for `0 ≤ u ≤ 1`, a smooth family of closed curves of `F`.  Let `J` be a
set of parameters such that `G u` agrees with `k` near every parameter outside `J`, the height `h`
has nonvanishing derivative on `J` and takes different values at different parameter points of
`J`, and no point `G u s'` with `s'` in `J` is a point of `k` with parameter outside `J`.  Then
the curves `(G u, h)` form a family of core systems: a point that moves has a height of its own,
and its velocity has a vertical part. -/
theorem isCoreFamily_prodMk_of_heights {k : ℝ → F} {h : ℝ → ℝ} {G : ℝ → ℝ → F} {J : Set ℝ}
    (hk : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun (_ : Fin 1) s => (k s, h s)))
    (hh : ContDiff ℝ ∞ h)
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => G q.1 q.2))
    (hGper : ∀ u s, G u (s + 1) = G u s)
    (hGint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, I.IsInteriorPoint (G u s))
    (hfix : ∀ s ∉ J, ∀ᶠ s' in 𝓝 s, ∀ u ∈ Icc (0 : ℝ) 1, G u s' = k s')
    (hderiv : ∀ s ∈ J, deriv h s ≠ 0)
    (hinj : ∀ s ∈ J, ∀ s' ∈ J, h s = h s' → ∃ m : ℤ, s' = s + m)
    (havoid : ∀ s ∉ J, ∀ s' ∈ J, ∀ u ∈ Icc (0 : ℝ) 1, G u s' ≠ k s) :
    IsCoreFamily (I.prod 𝓘(ℝ, ℝ)) (fun u (_ : Fin 1) s => (G u s, h s)) := by
  obtain ⟨hsm, hkper, hkinj, hksep, hkint⟩ := hk
  have hhper : ∀ s, h (s + 1) = h s := fun s => congrArg Prod.snd (hkper 0 s)
  have hGu : ∀ u, ContMDiff 𝓘(ℝ, ℝ) I ∞ (G u) := fun u =>
    hG.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hself : ∀ s ∉ J, ∀ u ∈ Icc (0 : ℝ) 1, G u s = k s := fun s hs =>
    (hfix s hs).self_of_nhds
  refine ⟨fun _ => hG.prodMk (hh.comp contDiff_snd).contMDiff, fun u hu =>
    ⟨fun _ => (hGu u).prodMk hh.contMDiff, fun _ s => Prod.ext (hGper u s) (hhper s),
      fun _ s => ?_, fun _ _ s s' hss' => ⟨Subsingleton.elim _ _, ?_⟩, fun _ s =>
      Height.mem_interior_prod_real_iff.2 (hGint u hu s)⟩⟩
  · by_cases hs : s ∈ J
    · exact injective_mfderiv_prodMk_of_snd ((hGu u s).mdifferentiableAt (by simp))
        (hh.differentiable (by simp) s) (hderiv s hs)
    · have heq : (fun r => (G u r, h r)) =ᶠ[𝓝 s] fun r => (k r, h r) :=
        (hfix s hs).mono fun s' hs' => by
          show (G u s', h s') = (k s', h s')
          rw [hs' u hu]
      rw [heq.mfderiv_eq]
      exact hkinj 0 s
  · have h1 : G u s = G u s' := congrArg Prod.fst hss'
    have h2 : h s = h s' := congrArg Prod.snd hss'
    by_cases hs : s ∈ J <;> by_cases hs' : s' ∈ J
    · exact hinj s hs s' hs' h2
    · exact absurd (h1.trans (hself s' hs' u hu)) (havoid s' hs' s hs u hu)
    · exact absurd (h1.symm.trans (hself s hs u hu)) (havoid s hs s' hs' u hu)
    · refine (hksep 0 0 s s' (Prod.ext ?_ h2)).2
      show k s = k s'
      rw [← hself s hs u hu, ← hself s' hs' u hu, h1]

/-- **A periodic cut-off.**  Let `N` be an open set of parameters, invariant under `s ↦ s + 1`,
containing the finitely many parameters `z t`.  There is a smooth function of period `1` with
values in `[0, 1]` which vanishes near every `z t` and is `1` outside `N`. -/
theorem exists_periodic_cutoff {l : ℕ} (z : Fin l → ℝ) {N : Set ℝ} (hN : IsOpen N)
    (hNper : ∀ s, s + 1 ∈ N ↔ s ∈ N) (hz : ∀ t, z t ∈ N) :
    ∃ γ : ℝ → ℝ, ContDiff ℝ ∞ γ ∧ (∀ s, γ (s + 1) = γ s) ∧ (∀ s, γ s ∈ Icc (0 : ℝ) 1) ∧
      (∀ t, ∀ᶠ s in 𝓝 (z t), γ s = 0) ∧ ∀ s, s ∉ N → γ s = 1 := by
  choose b hb hbN using fun t => exists_pos_sin_sq_le_subset hN (hz t) hNper
  set e : Fin l → ℝ → ℝ := fun t s => Real.sin (Real.pi * (s - z t)) ^ 2 with he
  have hesm : ∀ t, ContDiff ℝ ∞ (e t) := fun t =>
    (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).pow 2
  have heper : ∀ t s, e t (s + 1) = e t s := by
    intro t s
    simp only [he]
    rw [show Real.pi * (s + 1 - z t) = Real.pi * (s - z t) + Real.pi by ring, Real.sin_add_pi,
      neg_sq]
  set g : Fin l → ℝ → ℝ := fun t s => Real.smoothTransition (2 * e t s / b t - 1) with hg
  have hgsm : ∀ t, ContDiff ℝ ∞ (g t) := fun t =>
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul (hesm t)).div_const _).sub contDiff_const)
  refine ⟨fun s => ∏ t, g t s, contDiff_prod fun t _ => hgsm t, fun s => ?_, fun s => ⟨?_, ?_⟩,
    fun t => ?_, fun s hs => ?_⟩
  · refine Finset.prod_congr rfl fun t _ => ?_
    simp only [hg]
    rw [heper]
  · exact Finset.prod_nonneg fun t _ => Real.smoothTransition.nonneg _
  · exact Finset.prod_le_one (fun t _ => Real.smoothTransition.nonneg _)
      fun t _ => Real.smoothTransition.le_one _
  · have hopen : IsOpen {s | e t s < b t / 2} := isOpen_lt (hesm t).continuous continuous_const
    have hmem : z t ∈ {s | e t s < b t / 2} := by
      show e t (z t) < b t / 2
      simp only [he, sub_self, mul_zero, Real.sin_zero]
      have := hb t
      norm_num
      linarith
    filter_upwards [hopen.mem_nhds hmem] with s hs
    refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
    refine Real.smoothTransition.zero_of_nonpos ?_
    have hs' : e t s < b t / 2 := hs
    have : 2 * e t s / b t < 1 := by
      rw [div_lt_one (hb t)]
      linarith
    linarith
  · refine Finset.prod_eq_one fun t _ => ?_
    refine Real.smoothTransition.one_of_one_le ?_
    have hs' : b t < e t s := by
      by_contra hcon
      exact hs (hbN t (not_lt.1 hcon))
    have : 2 ≤ 2 * e t s / b t := by
      rw [le_div_iff₀ (hb t)]
      linarith
    linarith

/-- **Heights for a contraction.**  For `0 < δ < 1/4` there are a smooth height function of
period `1` and a set `J` of parameters, invariant under `s ↦ s + 1`, such that on `J` the
derivative of the height does not vanish and the height takes different values at different
parameter points, and such that every parameter outside `J` is within `δ` of a translate of `z₀`
by an integer: the height is a sawtooth which rises on `J` and falls near `z₀`. -/
theorem exists_sawtooth_height (z₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∃ (h : ℝ → ℝ) (J : Set ℝ), ContDiff ℝ ∞ h ∧ (∀ s, h (s + 1) = h s) ∧
      (∀ s, s + 1 ∈ J ↔ s ∈ J) ∧ (∀ s ∈ J, deriv h s ≠ 0) ∧
      (∀ s ∈ J, ∀ s' ∈ J, h s = h s' → ∃ m : ℤ, s' = s + m) ∧
      ∀ s ∉ J, ∃ m : ℤ, |s - z₀ - m| ≤ δ := by
  have hpi := Real.pi_pos
  set r : ℝ := Real.cos (2 * Real.pi * δ) with hr
  have hr0 : 0 < r := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  have hr1 : r < 1 := by
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * δ) le_rfl
      (by nlinarith) (by positivity)
    rwa [Real.cos_zero] at this
  -- the parameters reduced to one period
  have hfr : ∀ s : ℝ, Real.cos (2 * Real.pi * (s - z₀)) =
      Real.cos (2 * Real.pi * Int.fract (s - z₀)) := by
    intro s
    have h1 : 2 * Real.pi * (s - z₀) =
        2 * Real.pi * Int.fract (s - z₀) + (⌊s - z₀⌋ : ℝ) * (2 * Real.pi) := by
      have := Int.floor_add_fract (s - z₀)
      nlinarith
    rw [h1, Real.cos_add_int_mul_two_pi]
  have hsaw : ∀ s : ℝ, sawtooth r (s - z₀) = sawtooth r (Int.fract (s - z₀)) := by
    intro s
    have h1 : s - z₀ = Int.fract (s - z₀) + (⌊s - z₀⌋ : ℝ) := by
      have := Int.floor_add_fract (s - z₀)
      linarith
    conv_lhs => rw [h1]
    exact sawtooth_add_int r _ _
  have hmem : ∀ x : ℝ, 0 ≤ x → x < 1 → Real.cos (2 * Real.pi * x) < r → δ < x ∧ x < 1 - δ := by
    intro x hx0 hx1 hx
    constructor
    · by_contra hcon
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * x) (y := 2 * Real.pi * δ)
        (by positivity) (by nlinarith) (by nlinarith [not_lt.1 hcon])
      exact absurd hx (not_lt.2 this)
    · by_contra hcon
      have h2 : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (1 - x)) := by
        rw [show 2 * Real.pi * (1 - x) = 2 * Real.pi - 2 * Real.pi * x by ring,
          Real.cos_two_pi_sub]
      have := Real.cos_le_cos_of_nonneg_of_le_pi (x := 2 * Real.pi * (1 - x))
        (y := 2 * Real.pi * δ) (by nlinarith) (by nlinarith) (by nlinarith [not_lt.1 hcon])
      rw [← h2] at this
      exact absurd hx (not_lt.2 this)
  have hmono : StrictMonoOn (sawtooth r) (Ioo δ (1 - δ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (contDiff_sawtooth hr0.le hr1).continuous.continuousOn fun x hx => ?_
    rw [interior_Ioo] at hx
    exact deriv_sawtooth_pos hr0 hr1 (cos_two_pi_mul_lt_cos_of_lt hδ.le hx.1 hx.2)
  refine ⟨fun s => sawtooth r (s - z₀), {s | Real.cos (2 * Real.pi * (s - z₀)) < r},
    (contDiff_sawtooth hr0.le hr1).comp (contDiff_id.sub contDiff_const), fun s => ?_,
    fun s => ?_, fun s hs => ?_, fun s hs s' hs' hss' => ?_, fun s hs => ?_⟩
  · show sawtooth r (s + 1 - z₀) = sawtooth r (s - z₀)
    rw [show s + 1 - z₀ = s - z₀ + 1 by ring, sawtooth_add_one]
  · show Real.cos (2 * Real.pi * (s + 1 - z₀)) < r ↔ Real.cos (2 * Real.pi * (s - z₀)) < r
    rw [show 2 * Real.pi * (s + 1 - z₀) = 2 * Real.pi * (s - z₀) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  · have hs' : Real.cos (2 * Real.pi * (s - z₀)) < r := hs
    rw [show (fun s => sawtooth r (s - z₀)) = fun s => sawtooth r (s - z₀) from rfl,
      deriv_comp_sub_const (f := sawtooth r)]
    exact (deriv_sawtooth_pos hr0 hr1 hs').ne'
  · have h1 : Real.cos (2 * Real.pi * (s - z₀)) < r := hs
    have h2 : Real.cos (2 * Real.pi * (s' - z₀)) < r := hs'
    rw [hfr] at h1 h2
    have h3 := hmem _ (Int.fract_nonneg _) (Int.fract_lt_one _) h1
    have h4 := hmem _ (Int.fract_nonneg _) (Int.fract_lt_one _) h2
    have h5 : sawtooth r (Int.fract (s - z₀)) = sawtooth r (Int.fract (s' - z₀)) := by
      rw [← hsaw, ← hsaw]
      exact hss'
    have h6 := hmono.injOn h3 h4 h5
    refine ⟨⌊s' - z₀⌋ - ⌊s - z₀⌋, ?_⟩
    have h7 := Int.floor_add_fract (s - z₀)
    have h8 := Int.floor_add_fract (s' - z₀)
    push_cast
    linarith
  · have hs' : ¬ Real.cos (2 * Real.pi * (s - z₀)) < r := hs
    rw [hfr] at hs'
    have h7 := Int.floor_add_fract (s - z₀)
    have h0 := Int.fract_nonneg (s - z₀)
    have h1 := Int.fract_lt_one (s - z₀)
    by_cases hx : Int.fract (s - z₀) ≤ δ
    · refine ⟨⌊s - z₀⌋, ?_⟩
      rw [abs_le]
      constructor <;> linarith
    · by_cases hx' : 1 - δ ≤ Int.fract (s - z₀)
      · refine ⟨⌊s - z₀⌋ + 1, ?_⟩
        rw [abs_le]
        push_cast
        constructor <;> linarith
      · exact absurd (cos_two_pi_mul_lt_cos_of_lt hδ.le (not_le.1 hx) (not_le.1 hx')) hs'

/-- **The cone over the moving part is missed near a point outside the cell.**  Let `σ r` be
maps of the open set `U` of `F` into itself, continuous in `(r, q)`, and `K` a closed curve with
`K z₀` outside `U`.  Let `W` be a closed set of parameters, invariant under translations by
integers, which `K` maps into `U`.  Then for `x` small the point `K (z₀ + x)` is none of the
points `σ r (K s')` with `0 ≤ r ≤ 1` and `s'` in `W`: these points form a compact subset of
`U`. -/
theorem exists_pos_forall_cone_ne [T2Space F] {U : Set F} {σ : ℝ → F → F}
    (hσ : ContinuousOn (fun p : ℝ × F => σ p.1 p.2) (univ ×ˢ U))
    (hσU : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, σ r q ∈ U) {K : ℝ → F} (hK : Continuous K)
    (hKper : ∀ s, K (s + 1) = K s) {W : Set ℝ} (hW : IsClosed W)
    (hWint : ∀ s (n : ℤ), s ∈ W → s + n ∈ W) (hWU : ∀ s ∈ W, K s ∈ U) {z₀ : ℝ}
    (hz₀ : K z₀ ∉ U) :
    ∃ δ > 0, ∀ x, |x| < δ → ∀ s' ∈ W, ∀ r ∈ Icc (0 : ℝ) 1, σ r (K s') ≠ K (z₀ + x) := by
  set Q : Set F := (fun p : ℝ × ℝ => σ p.1 (K p.2)) '' (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∩ W))
    with hQ
  have hcont : ContinuousOn (fun p : ℝ × ℝ => σ p.1 (K p.2))
      (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∩ W)) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => ((p.1, K p.2) : ℝ × F))
        (Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ∩ W)) :=
      (continuous_fst.prodMk (hK.comp continuous_snd)).continuousOn
    exact hσ.comp h1 fun p hp => ⟨mem_univ _, hWU _ hp.2.2⟩
  have hQc : IsCompact Q :=
    (isCompact_Icc.prod (isCompact_Icc.inter_right hW)).image_of_continuousOn hcont
  have hQU : Q ⊆ U := by
    rintro _ ⟨p, hp, rfl⟩
    exact hσU _ hp.1 _ (hWU _ hp.2.2)
  have hnhds : Qᶜ ∈ 𝓝 (K (z₀ + 0)) := by
    rw [add_zero]
    exact hQc.isClosed.isOpen_compl.mem_nhds fun h => hz₀ (hQU h)
  have hcont' : Continuous fun x : ℝ => K (z₀ + x) := hK.comp (continuous_const.add continuous_id)
  obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhds_iff.1 (hcont'.continuousAt.preimage_mem_nhds hnhds)
  refine ⟨δ, hδ, fun x hx s' hs' r hr heq => ?_⟩
  have hxQ : K (z₀ + x) ∈ Qᶜ := hδQ (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])
  refine hxQ ?_
  rw [← heq]
  refine ⟨(r, Int.fract s'), ⟨hr, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩, ?_⟩
  · have := hWint s' (-⌊s'⌋) hs'
    rwa [show s' + ((-⌊s'⌋ : ℤ) : ℝ) = Int.fract s' by
      rw [Int.fract]; push_cast; ring] at this
  · show σ r (K (Int.fract s')) = σ r (K s')
    have h1 : s' = Int.fract s' + (⌊s'⌋ : ℝ) := by
      rw [Int.fract]; ring
    conv_rhs => rw [h1, apply_add_int_of_periodic_curve hKper]

variable [IsManifold I ∞ F]

/-- **Contracting the part of a curve inside a cell.**  Let `U` be an open set of interior points
of the surface `F` and `σ r`, for real `r`, maps of `F` which map `U` into itself for
`0 ≤ r ≤ 1`, jointly smooth on `U`, with `σ 1` the identity: the radial scalings of a cell.  Let
`K` be a simple closed curve of `F`, `γ` a cut-off with values in `[0, 1]` which vanishes near
the parameters of the points of `K` outside `U`, and `h` a height function whose derivative does
not vanish on a set `J` of parameters, on which it takes different values at different parameter
points, `γ` vanishing near the parameters outside `J`.  If no point `σ r (K s')` with
`0 ≤ r ≤ 1` and `γ s' ≠ 0` is a point of `K` with parameter outside `J`, then the framed links
of `F × ℝ` whose core is `K` at the height `0` span the same submodule of the skein module as
those whose core is the curve `s ↦ (σ (1 - γ s) (K s), h s)`. -/
theorem coreSpan_eq_contraction [T2Space F] (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (R : Type*) [CommRing R] (A : Rˣ) {U : Set F} (hU : IsOpen U)
    (hUint : ∀ q ∈ U, I.IsInteriorPoint q) {σ : ℝ → F → F}
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => σ p.1 p.2) (univ ×ˢ U))
    (hσ1 : ∀ q, σ 1 q = q) (hσU : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, σ r q ∈ U) {K : ℝ → F}
    (hK : IsCoreSystem I (fun _ : Fin 1 => K)) {γ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ)
    (hγper : ∀ s, γ (s + 1) = γ s) (hγ01 : ∀ s, γ s ∈ Icc (0 : ℝ) 1) {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hhper : ∀ s, h (s + 1) = h s) {J : Set ℝ}
    (hJper : ∀ s, s + 1 ∈ J ↔ s ∈ J) (hderiv : ∀ s ∈ J, deriv h s ≠ 0)
    (hinj : ∀ s ∈ J, ∀ s' ∈ J, h s = h s' → ∃ m : ℤ, s' = s + m)
    (hγJ : ∀ s ∉ J, ∀ᶠ s' in 𝓝 s, γ s' = 0) (hγU : ∀ s, K s ∉ U → ∀ᶠ s' in 𝓝 s, γ s' = 0)
    (havoid : ∀ s ∉ J, ∀ s', γ s' ≠ 0 → ∀ r ∈ Icc (0 : ℝ) 1, σ r (K s') ≠ K s) :
    coreSpan o R A (fun (_ : Fin 1) s => (K s, (0 : ℝ))) =
      coreSpan o R A (fun (_ : Fin 1) s => (σ (1 - γ s) (K s), h s)) := by
  have hKsm : ContMDiff 𝓘(ℝ, ℝ) I ∞ K := hK.1 0
  have hKper : ∀ s, K (s + 1) = K s := hK.2.1 0
  -- first the heights
  have hvert : IsCoreFamily (I.prod 𝓘(ℝ, ℝ)) (fun u (_ : Fin 1) s => (K s, u * h s)) := by
    refine ⟨fun _ => (hKsm.comp contDiff_snd.contMDiff).prodMk
      (contDiff_fst.mul (hh.comp contDiff_snd)).contMDiff, fun u _ => ?_⟩
    exact IsCoreSystem.prodMk (k := fun _ : Fin 1 => K) (h := fun _ s => u * h s) hK
      (fun _ => contDiff_const.mul hh) fun _ s => by rw [hhper]
  have h01 := coreSpan_eq_of_isCoreFamily o R A hvert
  have hK0 : (fun (_ : Fin 1) s => (K s, (0 : ℝ) * h s)) = fun (_ : Fin 1) s => (K s, (0 : ℝ)) := by
    funext _ s
    rw [zero_mul]
  have hK1 : (fun (_ : Fin 1) s => (K s, (1 : ℝ) * h s)) = fun (_ : Fin 1) s => (K s, h s) := by
    funext _ s
    rw [one_mul]
  rw [hK0, hK1] at h01
  have hKh : IsCoreSystem (I.prod 𝓘(ℝ, ℝ)) (fun (_ : Fin 1) s => (K s, h s)) :=
    IsCoreSystem.prodMk (k := fun _ : Fin 1 => K) (h := fun _ => h) hK (fun _ => hh)
      fun _ => hhper
  -- then the contraction
  set G : ℝ → ℝ → F := fun u s => σ (1 - u * γ s) (K s) with hG
  have hG0 : ∀ u s, γ s = 0 → G u s = K s := by
    intro u s hs
    simp only [hG]
    rw [hs, mul_zero, sub_zero, hσ1]
  have hJint : ∀ (s : ℝ) (m : ℤ), s + m ∈ J ↔ s ∈ J := fun s m =>
    Iff.of_eq (apply_add_int_of_periodic_curve (f := fun s => s ∈ J)
      (fun s => propext (hJper s)) m s)
  have hmem01 : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, 1 - u * γ s ∈ Icc (0 : ℝ) 1 := by
    intro u hu s
    have h1 := (hγ01 s).1
    have h2 := (hγ01 s).2
    constructor
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2]
  have hKU : ∀ s, γ s ≠ 0 → K s ∈ U := by
    intro s hs
    by_contra hcon
    exact hs (hγU s hcon).self_of_nhds
  have hfam : IsCoreFamily (I.prod 𝓘(ℝ, ℝ)) (fun u (_ : Fin 1) s => (G u s, h s)) := by
    refine isCoreFamily_prodMk_of_heights (J := J) hKh hh ?_ ?_ ?_ ?_ hderiv hinj ?_
    · -- smoothness
      intro q
      by_cases hq : K q.2 ∈ U
      · have hin : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ).prod I) ∞
            (fun q : ℝ × ℝ => ((1 - q.1 * γ q.2, K q.2) : ℝ × F)) :=
          (contDiff_const.sub (contDiff_fst.mul (hγ.comp contDiff_snd))).contMDiff.prodMk
            (hKsm.comp contDiff_snd.contMDiff)
        have hσq : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => σ p.1 p.2)
            ((1 - q.1 * γ q.2, K q.2) : ℝ × F) :=
          hσ.contMDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hq⟩)
        exact ContMDiffAt.comp (g := fun p : ℝ × F => σ p.1 p.2)
          (f := fun q : ℝ × ℝ => ((1 - q.1 * γ q.2, K q.2) : ℝ × F)) q hσq (hin q)
      · have hcomp : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => K q.2) q :=
          (hKsm.comp contDiff_snd.contMDiff) q
        refine hcomp.congr_of_eventuallyEq ?_
        have h1 : ∀ᶠ q' : ℝ × ℝ in 𝓝 q, γ q'.2 = 0 :=
          continuous_snd.continuousAt.eventually (hγU q.2 hq)
        filter_upwards [h1] with q' hq'
        exact hG0 _ _ hq'
    · intro u s
      simp only [hG]
      rw [hKper, hγper]
    · intro u hu s
      by_cases hγs : γ s = 0
      · rw [hG0 u s hγs]
        exact hK.2.2.2.2 0 s
      · exact hUint _ (hσU _ (hmem01 u hu s) _ (hKU s hγs))
    · intro s hs
      filter_upwards [hγJ s hs] with s' hs' u _
      exact hG0 u s' hs'
    · intro s hs s' hs' u hu heq
      by_cases hγs : γ s' = 0
      · rw [hG0 u s' hγs] at heq
        obtain ⟨m, hm⟩ := (hK.2.2.2.1 0 0 s' s heq).2
        exact hs (hm ▸ (hJint s' m).2 hs')
      · exact havoid s hs s' hγs _ (hmem01 u hu s') heq
  have h12 := coreSpan_eq_of_isCoreFamily o R A hfam
  have hG0' : (fun (_ : Fin 1) s => (G 0 s, h s)) = fun (_ : Fin 1) s => (K s, h s) := by
    funext _ s
    simp only [hG]
    rw [zero_mul, sub_zero, hσ1]
  have hG1 : (fun (_ : Fin 1) s => (G 1 s, h s)) =
      fun (_ : Fin 1) s => (σ (1 - γ s) (K s), h s) := by
    funext _ s
    simp only [hG]
    rw [one_mul]
  rw [hG0', hG1] at h12
  exact h01.trans h12

/-- **Simple closed curves which agree near their crossings with the cut locus.**  Let `U` be an
open set of interior points of the surface `F`, with maps `σ r` of `F` which map `U` into itself
for `0 ≤ r ≤ 1`, jointly smooth on `U`, `σ 1` being the identity: the cells of a cut system with
their radial scalings.  Let `K` and `K'` be simple closed curves of `F` which agree on an open
set `N` of parameters, invariant under `s ↦ s + 1`, containing finitely many parameters `z t`
away from the translates of which both curves lie in `U`, and let `σ 0` take the same value on
`K s` and `K' s` there: the two curves run through the same cells.  If `K (z 0)` is not in `U`,
then the framed links of `F × ℝ` with core `K` and those with core `K'`, both at the height `0`,
span the same submodule of the skein module.

Both curves are contracted onto the centres of the cells away from the parameters `z t`, at
heights which rise along the curve except near `z 0`; after the contraction they are the same
curve. -/
theorem coreSpan_eq_of_eqOn_nhds [T2Space F] (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (R : Type*) [CommRing R] (A : Rˣ) {U : Set F} (hU : IsOpen U)
    (hUint : ∀ q ∈ U, I.IsInteriorPoint q) {σ : ℝ → F → F}
    (hσ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × F => σ p.1 p.2) (univ ×ˢ U))
    (hσ1 : ∀ q, σ 1 q = q) (hσU : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, σ r q ∈ U) {K K' : ℝ → F}
    (hK : IsCoreSystem I (fun _ : Fin 1 => K)) (hK' : IsCoreSystem I (fun _ : Fin 1 => K'))
    {l : ℕ} (z : Fin (l + 1) → ℝ) {N : Set ℝ} (hN : IsOpen N) (hNper : ∀ s, s + 1 ∈ N ↔ s ∈ N)
    (hzN : ∀ t, z t ∈ N) (hKK' : ∀ s ∈ N, K s = K' s) (hz : K (z 0) ∉ U)
    (hKU : ∀ s, (∀ t (m : ℤ), s ≠ z t + m) → K s ∈ U ∧ K' s ∈ U)
    (hσ0 : ∀ s, (∀ t (m : ℤ), s ≠ z t + m) → σ 0 (K s) = σ 0 (K' s)) :
    coreSpan o R A (fun (_ : Fin 1) s => (K s, (0 : ℝ))) =
      coreSpan o R A (fun (_ : Fin 1) s => (K' s, (0 : ℝ))) := by
  obtain ⟨γ, hγ, hγper, hγ01, hγ0, hγ1⟩ := exists_periodic_cutoff z hN hNper hzN
  have hγint : ∀ (m : ℤ) (s : ℝ), γ (s + m) = γ s := fun m s =>
    apply_add_int_of_periodic_curve hγper m s
  have hNint : ∀ (s : ℝ) (m : ℤ), s + m ∈ N ↔ s ∈ N := fun s m =>
    Iff.of_eq (apply_add_int_of_periodic_curve (f := fun s => s ∈ N)
      (fun s => propext (hNper s)) m s)
  choose ε hε hεγ using fun t => Metric.eventually_nhds_iff.1 (hγ0 t)
  have hγwin : ∀ t (m : ℤ) (s : ℝ), |s - z t - m| < ε t → γ s = 0 := by
    intro t m s hs
    have h1 : γ (s - m) = 0 := hεγ t (by
      rw [Real.dist_eq]
      rwa [show s - m - z t = s - z t - m by ring])
    rw [← h1, ← hγint m (s - m)]
    congr 1
    ring
  have hγnhds : ∀ t (m : ℤ) (s : ℝ), |s - z t - m| < ε t → ∀ᶠ s' in 𝓝 s, γ s' = 0 := by
    intro t m s hs
    have hopen : IsOpen {s' : ℝ | |s' - z t - m| < ε t} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hs] with s' hs'
    exact hγwin t m s' hs'
  -- the parameters away from the crossings
  set W : Set ℝ := {s | ∀ t (m : ℤ), ε t ≤ |s - z t - m|} with hW
  have hWcl : IsClosed W := by
    simp only [hW, Set.ofPred_forall]
    exact isClosed_iInter fun t => isClosed_iInter fun m =>
      isClosed_le continuous_const (by fun_prop)
  have hWint : ∀ s (n : ℤ), s ∈ W → s + n ∈ W := by
    intro s n hs t m
    have := hs t (m - n)
    push_cast at this
    rwa [show s + n - z t - m = s - z t - (m - n) by ring]
  have hWγ : ∀ s, γ s ≠ 0 → s ∈ W := by
    intro s hs t m
    by_contra hcon
    exact hs (hγwin t m s (not_le.1 hcon))
  have hWne : ∀ s ∈ W, ∀ t (m : ℤ), s ≠ z t + m := by
    intro s hs t m heq
    have := hs t m
    rw [heq, show z t + m - z t - m = 0 by ring, abs_zero] at this
    exact absurd (hε t) (not_lt.2 this)
  have hKsm := hK.1 0
  have hK'sm := hK'.1 0
  have hKper : ∀ s, K (s + 1) = K s := hK.2.1 0
  have hK'per : ∀ s, K' (s + 1) = K' s := hK'.2.1 0
  have hz' : K' (z 0) ∉ U := by
    rw [← hKK' _ (hzN 0)]
    exact hz
  obtain ⟨δ₁, hδ₁, hav₁⟩ := exists_pos_forall_cone_ne hσ.continuousOn hσU hKsm.continuous hKper
    hWcl hWint (fun s hs => (hKU s (hWne s hs)).1) hz
  obtain ⟨δ₂, hδ₂, hav₂⟩ := exists_pos_forall_cone_ne hσ.continuousOn hσU hK'sm.continuous
    hK'per hWcl hWint (fun s hs => (hKU s (hWne s hs)).2) hz'
  set δ : ℝ := min (min δ₁ δ₂) (min (ε 0) (1 / 8)) / 2 with hδ
  have hmin : 0 < min (min δ₁ δ₂) (min (ε 0) (1 / 8)) :=
    lt_min (lt_min hδ₁ hδ₂) (lt_min (hε 0) (by norm_num))
  have hδ0 : 0 < δ := by positivity
  have hδle : δ < min (min δ₁ δ₂) (min (ε 0) (1 / 8)) := by
    rw [hδ]
    linarith
  have hδ1 : δ < δ₁ := lt_of_lt_of_le hδle ((min_le_left _ _).trans (min_le_left _ _))
  have hδ2 : δ < δ₂ := lt_of_lt_of_le hδle ((min_le_left _ _).trans (min_le_right _ _))
  have hδε : δ < ε 0 := lt_of_lt_of_le hδle ((min_le_right _ _).trans (min_le_left _ _))
  have hδ4 : δ < 1 / 4 := by
    have : δ < 1 / 8 := lt_of_lt_of_le hδle ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  obtain ⟨h, J, hh, hhper, hJper, hderiv, hinj, hJc⟩ := exists_sawtooth_height (z 0) hδ0 hδ4
  have hγJ : ∀ s ∉ J, ∀ᶠ s' in 𝓝 s, γ s' = 0 := by
    intro s hs
    obtain ⟨m, hm⟩ := hJc s hs
    exact hγnhds 0 m s (lt_of_le_of_lt hm hδε)
  have hcross : ∀ s, K s ∉ U ∨ K' s ∉ U → ∃ t, ∃ m : ℤ, s = z t + m := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have := hKU s hcon
    tauto
  have hγU : ∀ s, K s ∉ U ∨ K' s ∉ U → ∀ᶠ s' in 𝓝 s, γ s' = 0 := by
    intro s hs
    obtain ⟨t, m, rfl⟩ := hcross s hs
    refine hγnhds t m _ ?_
    rw [show z t + m - z t - m = 0 by ring, abs_zero]
    exact hε t
  have e1 := coreSpan_eq_contraction o R A hU hUint hσ hσ1 hσU hK hγ hγper hγ01 hh hhper hJper
    hderiv hinj hγJ (fun s hs => hγU s (Or.inl hs)) (by
      intro s hs s' hγs r hr
      obtain ⟨m, hm⟩ := hJc s hs
      have hKs : K s = K (z 0 + (s - z 0 - m)) := by
        rw [← apply_add_int_of_periodic_curve hKper m (z 0 + (s - z 0 - m))]
        congr 1
        ring
      rw [hKs]
      exact hav₁ _ (lt_of_le_of_lt hm hδ1) s' (hWγ s' hγs) r hr)
  have e2 := coreSpan_eq_contraction o R A hU hUint hσ hσ1 hσU hK' hγ hγper hγ01 hh hhper hJper
    hderiv hinj hγJ (fun s hs => hγU s (Or.inr hs)) (by
      intro s hs s' hγs r hr
      obtain ⟨m, hm⟩ := hJc s hs
      have hKs : K' s = K' (z 0 + (s - z 0 - m)) := by
        rw [← apply_add_int_of_periodic_curve hK'per m (z 0 + (s - z 0 - m))]
        congr 1
        ring
      rw [hKs]
      exact hav₂ _ (lt_of_le_of_lt hm hδ2) s' (hWγ s' hγs) r hr)
  have heq : (fun (_ : Fin 1) s => (σ (1 - γ s) (K s), h s)) =
      fun (_ : Fin 1) s => (σ (1 - γ s) (K' s), h s) := by
    funext _ s
    by_cases hs : s ∈ N
    · rw [hKK' s hs]
    · have hne : ∀ t (m : ℤ), s ≠ z t + m := by
        intro t m heq
        exact hs (heq ▸ (hNint (z t) m).2 (hzN t))
      rw [hγ1 s hs, sub_self, hσ0 s hne]
  rw [e1, heq, ← e2]

end Skein.Fibred

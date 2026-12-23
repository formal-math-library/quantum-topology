/-
A propagator is continued over the pairs of points of one solid torus.
-/
import Canon.Lemmas.Manifold.Propagator.DirectionForm
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.TubeSquare
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.DiagonalNonzero
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.ExtendForm
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.SelfDirection
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The blend on one solid torus

Let a closed antisymmetric two-form of pairs of distinct points be given except where both points
are in a small closed solid torus, and let it be near the diagonal the solid angle of a direction
map of a framing plus a form vanishing on the diagonal.  Then there are such a form, direction map
and correction everywhere on the pairs of distinct points of a larger solid torus, the same
outside the pairs of points of a closed solid torus in between.

## Main results

* `Knot.Tube.exists_selfBlend`: **the blend**.
* `Knot.Tube.exists_selfBlend_finset`: the blends on several solid tori.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric Module
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Knot.Tube

open Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} (T : Tube L) (i : Fin n)
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- An open solid torus is open. -/
theorem isOpen_image_tube (ρ : ℝ) : IsOpen (T i '' (univ ×ˢ ball (0 : ℂ) ρ)) :=
  T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)

omit [IsManifold (𝓡 3) ∞ M] in
/-- In the square of an open solid torus the diagonal is in the closure of its complement. -/
theorem mem_closure_offDiag_image_tube {ρ : ℝ} {x : M} (hx : x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ)) :
    (x, x) ∈ closure {p : M × M | p.1 ≠ p.2 ∧ p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ) ∧
      p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ)} := by
  obtain ⟨a, ha, rfl⟩ := hx
  set u : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine mem_closure_of_tendsto (f := fun k => (T i a, T i (a.1 + u k, a.2))) (b := atTop) ?_
    (Eventually.of_forall fun k => ⟨fun e => ?_, ⟨a, ha, rfl⟩,
      ⟨(a.1 + u k, a.2), ⟨mem_univ _, ha.2⟩, rfl⟩⟩)
  · have hc : Continuous fun s : ℝ => (T i a, T i (a.1 + s, a.2)) :=
      continuous_const.prodMk ((T.continuous i).comp
        ((continuous_const.add continuous_id).prodMk continuous_const))
    have := (hc.tendsto 0).comp hu
    simp only [add_zero, Prod.mk.eta] at this
    exact this
  · obtain ⟨-, -, l, hl⟩ := T.injective e
    have h0 : 0 < u k := by positivity
    have h1 : u k ≤ 1 := by
      rw [show u k = 1 / ((k : ℝ) + 1) from rfl, div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hπ := Real.two_le_pi
    rcases lt_trichotomy l 0 with hl' | rfl | hl'
    · have : (l : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hl'
      nlinarith
    · simp at hl
      linarith
    · have : (1 : ℝ) ≤ l := by exact_mod_cast hl'
      nlinarith

variable [T2Space M] [CompactSpace M]

/-- **The blend on one solid torus.** -/
theorem exists_selfBlend {U : Set M} (hU : IsOpen U)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun j p => τ p (EuclideanSpace.single j 1)) U)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 5 * ρ₀ < ρ₁)
    (hρU : ∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ₁ → T i (t, w) ∈ U)
    {Ω : Set (M × M)} (hΩ : IsOpen Ω) (hΩne : ∀ p ∈ Ω, p.1 ≠ p.2)
    (hΩswap : ∀ p ∈ Ω, p.swap ∈ Ω)
    (hΩT : ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁), ∀ y ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      x ≠ y → ¬(x ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀) ∧
        y ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀)) → (x, y) ∈ Ω)
    {η β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothFormOn I₂ Ω η)
    (hdη : ∀ p ∈ Ω, extDeriv I₂ η p = 0)
    (hsη : ∀ p ∈ Ω, pullback I₂ I₂ Prod.swap η p = -η p)
    {G : M × M → E₃} {Nη : Set (M × M)} (hN : IsOpen Nη) (hGs : ∀ p : M × M, G p.swap = -G p)
    (hNd : ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      x ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀) → (x, x) ∈ Nη)
    (hG : ∀ p ∈ Nη, ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G p)
    (hGd : ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      x ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀) → ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v)
    (hβ : IsSmoothFormOn I₂ Nη β)
    (heq : ∀ p ∈ Nη, p ∈ Ω → η p = directionAngle I₂ G p + β p)
    (hβd : ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      x ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀) →
        pullback (𝓡 3) I₂ (fun x : M => (x, x)) β x = 0) :
    ∃ (η' β' : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (G' : M × M → E₃)
      (N' : Set (M × M)),
      IsSmoothFormOn I₂ (Ω ∪ {p | p.1 ≠ p.2 ∧ p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)}) η' ∧
      (∀ p ∈ Ω ∪ {p | p.1 ≠ p.2 ∧ p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)}, extDeriv I₂ η' p = 0) ∧
      (∀ p ∈ Ω ∪ {p | p.1 ≠ p.2 ∧ p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)}, pullback I₂ I₂ Prod.swap η' p = -η' p) ∧
      (∀ p, p ∉ (T i '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀))) ×ˢ
        (T i '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀))) → η' p = η p ∧ G' p = G p ∧ β' p = β p) ∧
      IsOpen N' ∧
      (∀ p ∈ Nη, p ∉ (T i '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀))) ×ˢ
        (T i '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀))) → p ∈ N') ∧
      (∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁), (x, x) ∈ N') ∧
      (∀ p ∈ N', ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G' p) ∧ (∀ p : M × M, G' p.swap = -G' p) ∧
      (∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁), ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G' (x, y)) x (τ x v) = v) ∧
      IsSmoothFormOn I₂ N' β' ∧
      (∀ p ∈ N', p ∈ Ω ∪ {p | p.1 ≠ p.2 ∧ p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)} → η' p = directionAngle I₂ G' p + β' p) ∧
      ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
        pullback (𝓡 3) I₂ (fun x : M => (x, x)) β' x = 0 := by
  classical
  set B := T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) with hBdef
  set K : ℝ → Set M := fun r => T i '' (univ ×ˢ closedBall (0 : ℂ) r) with hKdef
  set Ω' := Ω ∪ {p : M × M | p.1 ≠ p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B}
  have hBo : IsOpen B := T.isOpen_image_tube i ρ₁
  have hKc : ∀ r, IsClosed (K r) := fun r => T.isClosed_image_tube i r
  have hKm : ∀ {r s : ℝ}, r ≤ s → K r ⊆ K s := fun h =>
    image_mono (prod_mono subset_rfl (closedBall_subset_closedBall h))
  have hKB : ∀ {r : ℝ}, r < ρ₁ → K r ⊆ B := fun h =>
    image_mono (prod_mono subset_rfl (closedBall_subset_ball h))
  have hKi : ∀ {r s : ℝ}, r < s → K r ⊆ interior (K s) := fun h =>
    (image_mono (prod_mono subset_rfl (closedBall_subset_ball h))).trans
      (interior_maximal (image_mono (prod_mono subset_rfl ball_subset_closedBall))
        (T.isOpen_image_tube i _))
  obtain ⟨h, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) (𝓡 3)
    (hKc (3 / 2 * ρ₀)) (hKi (show 3 / 2 * ρ₀ < 2 * ρ₀ by linarith))
  obtain ⟨q, q1, q0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) (𝓡 3)
    (hKc ρ₀) (hKi (show ρ₀ < 3 / 2 * ρ₀ by linarith))
  set H : M × M → ℝ := fun p => h p.1 * h p.2 with hHdef
  set Q : M × M → ℝ := fun p => q p.1 * q p.2 with hQdef
  have hHs : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ H :=
    (h.contMDiff.comp contMDiff_fst).mul (h.contMDiff.comp contMDiff_snd)
  have hQs : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ Q :=
    (q.contMDiff.comp contMDiff_fst).mul (q.contMDiff.comp contMDiff_snd)
  have hH1 : ∀ p ∈ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀), ∀ᶠ r in 𝓝 p, H r = 1 := fun p hp => by
    filter_upwards [(continuous_fst.tendsto p).eventually
        (eventually_nhdsSet_iff_forall.1 h1 _ hp.1),
      (continuous_snd.tendsto p).eventually (eventually_nhdsSet_iff_forall.1 h1 _ hp.2)] with r a b
    show h r.1 * h r.2 = 1
    rw [a, b, one_mul]
  have hQ1 : ∀ p ∈ K ρ₀ ×ˢ K ρ₀, ∀ᶠ r in 𝓝 p, Q r = 1 := fun p hp => by
    filter_upwards [(continuous_fst.tendsto p).eventually
        (eventually_nhdsSet_iff_forall.1 q1 _ hp.1),
      (continuous_snd.tendsto p).eventually (eventually_nhdsSet_iff_forall.1 q1 _ hp.2)] with r a b
    show q r.1 * q r.2 = 1
    rw [a, b, one_mul]
  have hH0 : ∀ p, p ∉ K (2 * ρ₀) ×ˢ K (2 * ρ₀) → H p = 0 := fun p hp => by
    rcases not_and_or.1 hp with hp | hp <;> simp [hHdef, h0 _ hp]
  have hQ0 : ∀ p, p ∉ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀) → Q p = 0 := fun p hp => by
    rcases not_and_or.1 hp with hp | hp <;> simp [hQdef, q0 _ hp]
  have hH0' : ∀ p, p ∉ K (2 * ρ₀) ×ˢ K (2 * ρ₀) → ∀ᶠ r in 𝓝 p, H r = 0 := fun p hp =>
    mem_of_superset (((hKc _).prod (hKc _)).isOpen_compl.mem_nhds hp) fun r hr => hH0 r hr
  have hQ0' : ∀ p, p ∉ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀) → ∀ᶠ r in 𝓝 p, Q r = 0 := fun p hp =>
    mem_of_superset (((hKc _).prod (hKc _)).isOpen_compl.mem_nhds hp) fun r hr => hQ0 r hr
  -- the direction map
  obtain ⟨G₂, hG₂s, hG₂, hG₂d⟩ := T.exists_chordDirection i hU hτ hρU
  set G' : M × M → E₃ := fun p => G p + Q p • (G₂ p - G p) with hG'def
  have hzero : ∀ {F : M × M → E₃}, (∀ p : M × M, F p.swap = -F p) → ∀ x, F (x, x) = 0 := by
    intro F hF x
    have := hF (x, x)
    rw [Prod.swap_prod_mk] at this
    exact (smul_eq_zero.1 ((two_smul ℝ (F (x, x))).trans
      (eq_neg_iff_add_eq_zero.1 this))).resolve_left two_ne_zero
  have hG's : ∀ p : M × M, G' p.swap = -G' p := fun p => by
    have e : Q p.swap = Q p := by simp [hQdef, mul_comm]
    simp only [hG'def, e, hGs, hG₂s]
    module
  have hG'eq : ∀ p, p ∉ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀) → G' =ᶠ[𝓝 p] G := fun p hp =>
    (hQ0' p hp).mono fun r hr => by simp [hG'def, hr]
  set NG : Set (M × M) := B ×ˢ B ∩ (Nη ∪ interior {p | Q p = 1})
  have hNGo : IsOpen NG := (hBo.prod hBo).inter (hN.union isOpen_interior)
  have hG'sm : ∀ p ∈ NG, ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G' p := by
    rintro p ⟨hpB, hp | hp⟩
    · exact (hG p hp).add ((hQs p).smul ((hG₂ p hpB).sub (hG p hp)))
    · refine (hG₂ p hpB).congr_of_eventuallyEq ?_
      filter_upwards [mem_interior_iff_mem_nhds.1 hp] with r hr
      simp [hG'def, show Q r = 1 from hr]
  have hG'd : ∀ x ∈ B, ∀ v : E₃, mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G' (x, y)) x (τ x v) = v := by
    intro x hx v
    by_cases hxK : x ∈ K ρ₀
    · have hev : (fun y => G' (x, y)) =ᶠ[𝓝 x] fun y => G₂ (x, y) :=
        ((continuous_const.prodMk continuous_id).tendsto x).eventually (hQ1 (x, x) ⟨hxK, hxK⟩)
          |>.mono fun y hy => by simp [hG'def, show Q (x, y) = 1 from hy]
      rw [hev.mfderiv_eq]
      exact hG₂d x hx v
    · have hι : ContMDiffAt (𝓡 3) I₂ ∞ (fun y : M => (x, y)) x :=
        contMDiffAt_const.prodMk contMDiffAt_id
      have hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x :=
        ((hG _ (hNd x hx hxK)).comp x hι).mdifferentiableAt (by simp)
      have hw : MDifferentiableAt (𝓡 3) 𝓘(ℝ, E₃) (fun y => G₂ (x, y)) x :=
        ((hG₂ _ ⟨hx, hx⟩).comp x hι).mdifferentiableAt (by simp)
      have ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Q (x, y)) x :=
        ((hQs _).comp x hι).mdifferentiableAt (by simp)
      let Ψ : ℝ × E₃ × E₃ → E₃ := fun z => z.2.1 + z.1 • (z.2.2 - z.2.1)
      let z₀ : ℝ × E₃ × E₃ := (Q (x, x), G (x, x), G₂ (x, x))
      have hΨ : HasFDerivAt Ψ _ z₀ := ((hasFDerivAt_snd (𝕜 := ℝ) (p := z₀)).fst).add
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := z₀)).smul
          (((hasFDerivAt_snd (𝕜 := ℝ) (p := z₀)).snd).sub
            ((hasFDerivAt_snd (𝕜 := ℝ) (p := z₀)).fst)))
      have hd := HasMFDerivAt.comp (I := 𝓡 3) (f := fun y =>
          ((Q (x, y), G (x, y), G₂ (x, y)) : ℝ × E₃ × E₃)) x hΨ.hasMFDerivAt
        ⟨ha.hasMFDerivAt.1.prodMk (hu.hasMFDerivAt.1.prodMk hw.hasMFDerivAt.1),
          ha.hasMFDerivAt.2.prodMk (hu.hasMFDerivAt.2.prodMk hw.hasMFDerivAt.2)⟩
      rw [show mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G' (x, y)) x = _ from hd.mfderiv]
      let ξ : TangentSpace (𝓡 3) x := τ x v
      let va : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Q (x, y)) x ξ
      let vu : E₃ := mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x ξ
      let vw : E₃ := mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G₂ (x, y)) x ξ
      show vu + (Q (x, x) • (vw - vu) + va • (G₂ (x, x) - G (x, x))) = v
      rw [show vu = v from hGd x hx hxK v, show vw = v from hG₂d x hx v, hzero hGs, hzero hG₂s]
      simp
  set R₀ : Set (M × M) := interior {p | p.1 ≠ p.2 → G' p ≠ 0}
  have hNGd : ∀ x ∈ B, (x, x) ∈ NG := fun x hx => by
    refine ⟨⟨hx, hx⟩, ?_⟩
    by_cases hxK : x ∈ K ρ₀
    · exact Or.inr (mem_interior_iff_mem_nhds.2 (hQ1 (x, x) ⟨hxK, hxK⟩))
    · exact Or.inl (hNd x hx hxK)
  have hR₀ : ∀ x ∈ B, (x, x) ∈ R₀ := fun x hx => by
    exact mem_interior_iff_mem_nhds.2 (eventually_ne_zero_of_mfderiv
      (hG'sm _ (hNGd x hx)) (Eventually.of_forall fun y => hzero hG's y) (hG'd x hx))
  -- the cut-off near the diagonal
  set R₁ : Set (M × M) := NG ∩ R₀
  set R₂ : Set (M × M) := R₁ ∩ Prod.swap ⁻¹' R₁
  have hR₁ : IsOpen R₁ := hNGo.inter isOpen_interior
  have hR₂ : IsOpen R₂ := hR₁.inter (hR₁.preimage continuous_swap)
  set D : Set (M × M) := (fun x : M => (x, x)) '' K (2 * ρ₀)
  have hDc : IsClosed D :=
    ((T.isCompact_image_tube i (2 * ρ₀)).image (continuous_id.prodMk continuous_id)).isClosed
  have hDR : D ⊆ R₂ := by
    rintro _ ⟨x, hx, rfl⟩
    have hxB := hKB (show 2 * ρ₀ < ρ₁ by linarith) hx
    exact ⟨⟨hNGd x hxB, hR₀ x hxB⟩, ⟨hNGd x hxB, hR₀ x hxB⟩⟩
  obtain ⟨V, hVo, hDV, hVR⟩ := normal_exists_closure_subset hDc hR₂ hDR
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞)) I₂ hDc
    (hDV.trans (interior_maximal subset_closure hVo))
  set χ : M × M → ℝ := fun p => f p * f p.swap with hχdef
  have hχ : ContMDiff I₂ 𝓘(ℝ, ℝ) ∞ χ :=
    f.contMDiff.mul (f.contMDiff.comp (contMDiff_snd.prodMk contMDiff_fst))
  have hχR : tsupport χ ⊆ R₂ := by
    refine (closure_minimal (fun p hp => ?_) isClosed_closure).trans hVR
    by_contra hpV
    exact hp (by simp [χ, hf0 p hpV])
  have hχ1 : ∀ p ∈ D, ∀ᶠ r in 𝓝 p, χ r = 1 := fun p hp => by
    have h1' := eventually_nhdsSet_iff_forall.1 hf1
    have hps : p.swap ∈ D := by
      obtain ⟨x, hx, rfl⟩ := hp
      exact ⟨x, hx, rfl⟩
    filter_upwards [h1' p hp, (continuous_swap.tendsto p).eventually (h1' _ hps)] with r a b
    show f r * f r.swap = 1
    rw [a, b, one_mul]
  -- the blend
  set A := directionAngle I₂ G'
  set S : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ := fun p => (H p * χ p) • A p
  set ηb : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ := fun p => (1 - H p) • η p + S p
  set βb : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ := fun p => (1 - H p) • β p
  have hΩ'ne : ∀ p ∈ Ω', p.1 ≠ p.2 := fun p hp => hp.elim (hΩne p) fun h => h.1
  have hΩ'swap : ∀ p ∈ Ω', p.swap ∈ Ω' := fun p hp =>
    hp.elim (fun h => Or.inl (hΩswap p h)) fun h => Or.inr ⟨h.1.symm, h.2.2, h.2.1⟩
  have hΩ'o : IsOpen Ω' := hΩ.union ((isOpen_ne_fun continuous_fst continuous_snd).inter
    ((hBo.preimage continuous_fst).inter (hBo.preimage continuous_snd)))
  have hΩ'_out : ∀ p ∈ Ω', p ∉ K ρ₀ ×ˢ K ρ₀ → p ∈ Ω := fun p hp hpK =>
    hp.elim id fun h => hΩT p.1 h.2.1 p.2 h.2.2 h.1 hpK
  have hK32 : K ρ₀ ×ˢ K ρ₀ ⊆ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀) :=
    prod_mono (hKm (by linarith)) (hKm (by linarith))
  have hA : IsSmoothFormOn I₂ (R₂ ∩ {p | p.1 ≠ p.2}) A :=
    isSmoothFormOn_directionAngle (hR₂.inter (isOpen_ne_fun continuous_fst continuous_snd))
      (fun p hp => hG'sm p hp.1.1.1)
      fun p hp => interior_subset (s := {p : M × M | p.1 ≠ p.2 → G' p ≠ 0}) hp.1.1.2 hp.2
  have hzeroform : ∀ {k : ℕ} (U' : Set (M × M)) p
      (α : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ),
      (∀ᶠ r in 𝓝 p, α r = 0) → p ∈ U' → IsSmoothFormOn I₂ {p} α := by
    intro k U' p α hα _ r hr
    obtain rfl : r = p := hr
    obtain ⟨Z, hZ0, hZo, hpZ⟩ := _root_.eventually_nhds_iff.1 hα
    exact (isSmoothFormOn_zero (U := Z)).congr hZo (fun s hs => hZ0 s hs) r hpZ
  have hSs : IsSmoothFormOn I₂ Ω' S := fun p hp => by
    by_cases hs : p ∈ tsupport χ
    · exact IsSmoothFormOn.smul_fun_at hA (fun r _ => (hHs r).mul (hχ r)) p
        ⟨hχR hs, hΩ'ne p hp⟩
    · refine hzeroform Ω' p S ?_ hp p rfl
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hs] with r hr
      show (H r * χ r) • A r = 0
      rw [image_eq_zero_of_notMem_tsupport hr, mul_zero, zero_smul]
  have hηbs : IsSmoothFormOn I₂ Ω' ηb := by
    refine IsSmoothFormOn.add (η := fun p => (1 - H p) • η p) (η' := S) (fun p hp => ?_) hSs
    by_cases hK : p ∈ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀)
    · refine hzeroform Ω' p (fun p => (1 - H p) • η p) ?_ hp p rfl
      filter_upwards [hH1 p hK] with r hr
      rw [hr, sub_self, zero_smul]
    · exact IsSmoothFormOn.smul_fun_at hη (fun r _ => contMDiffAt_const.sub (hHs r)) p
        (hΩ'_out p hp fun h => hK (hK32 h))
  set N₁ : Set (M × M) := R₂ ∩ interior {p | χ p = 1}
  set N₂ : Set (M × M) := Nη \ K (2 * ρ₀) ×ˢ K (2 * ρ₀)
  have hN₁ : IsOpen N₁ := hR₂.inter isOpen_interior
  have hN₂ : IsOpen N₂ := hN.sdiff ((hKc _).prod (hKc _))
  set N' := N₁ ∪ N₂
  have hN'o : IsOpen N' := hN₁.union hN₂
  have hN₁B : ∀ p ∈ N₁, p.1 ∈ B ∧ p.2 ∈ B := fun p hp => hp.1.1.1.1
  have hβbs : IsSmoothFormOn I₂ N' βb := by
    intro p hp
    by_cases hpN : p ∈ Nη
    · exact IsSmoothFormOn.smul_fun_at hβ (fun r _ => contMDiffAt_const.sub (hHs r)) p hpN
    · rcases hp with hp | hp
      · refine hzeroform N' p βb ?_ (Or.inl hp) p rfl
        have hQp : p ∈ interior {p | Q p = 1} := hp.1.1.1.2.resolve_left hpN
        have hK : p ∈ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀) := by
          by_contra hK
          have := interior_subset (s := {p | Q p = 1}) hQp
          rw [mem_ofPred_eq, hQ0 p hK] at this
          exact zero_ne_one this
        filter_upwards [hH1 p hK] with r hr
        show (1 - H r) • β r = 0
        rw [hr, sub_self, zero_smul]
      · exact absurd hp.1 hpN
  have hsplit : ∀ p ∈ N', p ∈ Ω' → ηb p = A p + βb p := by
    intro p hp hpΩ
    show (1 - H p) • η p + (H p * χ p) • A p = A p + (1 - H p) • β p
    rcases hp with hp | hp
    · rw [show χ p = 1 from interior_subset (s := {p | χ p = 1}) hp.2, mul_one]
      by_cases hK : p ∈ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀)
      · rw [(hH1 p hK).self_of_nhds, sub_self, zero_smul, zero_smul, one_smul, zero_add, add_zero]
      · have hpN : p ∈ Nη := hp.1.1.1.2.elim id fun hQp => by
          have := interior_subset (s := {p | Q p = 1}) hQp
          rw [mem_ofPred_eq, hQ0 p hK] at this
          exact absurd this zero_ne_one
        rw [heq p hpN (hΩ'_out p hpΩ fun h => hK (hK32 h)),
          show A p = directionAngle I₂ G p from directionAngle_congr (hG'eq p hK)]
        module
    · have hK : p ∉ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀) := fun h =>
        hp.2 (prod_mono (hKm (by linarith)) (hKm (by linarith)) h)
      rw [hH0 p hp.2, show A p = directionAngle I₂ G p from directionAngle_congr (hG'eq p hK),
        heq p hp.1 (hΩ'_out p hpΩ fun h => hK (hK32 h))]
      module
  -- its differential
  set C₂ := K (2 * ρ₀) ×ˢ K (2 * ρ₀)
  have hC₂ : IsClosed C₂ := (hKc _).prod (hKc _)
  set Θ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 3]→L[ℝ] ℝ := fun p =>
    if p ∈ N₁ then extDeriv I₂ βb p else if p ∈ C₂ then extDeriv I₂ ηb p else 0
  have hout : ∀ p ∈ Ω', p ∉ C₂ → extDeriv I₂ ηb p = 0 := fun p hp hpC => by
    have hpΩ : p ∈ Ω := hΩ'_out p hp fun h => hpC
      (prod_mono (hKm (by linarith)) (hKm (by linarith)) h)
    refine (extDeriv_congr_of_eqOn (η' := η) (hΩ.sdiff hC₂) (fun r hr => ?_)
      (show p ∈ Ω \ C₂ from ⟨hpΩ, hpC⟩)).trans (hdη p hpΩ)
    show (1 - H r) • η r + (H r * χ r) • A r = η r
    rw [hH0 r hr.2, sub_zero, one_smul, zero_mul, zero_smul, add_zero]
  have hdsplit : ∀ p ∈ N₁, p ∈ Ω' → extDeriv I₂ βb p = extDeriv I₂ ηb p := fun p hp hpΩ => by
    have hO : IsOpen (N₁ ∩ {p : M × M | p.1 ≠ p.2}) :=
      hN₁.inter (isOpen_ne_fun continuous_fst continuous_snd)
    have hAs : IsSmoothFormOn I₂ (N₁ ∩ {p : M × M | p.1 ≠ p.2}) A :=
      hA.mono fun r hr => ⟨hr.1.1, hr.2⟩
    have hp' : p ∈ N₁ ∩ {p : M × M | p.1 ≠ p.2} := ⟨hp, hΩ'ne p hpΩ⟩
    rw [extDeriv_congr_of_eqOn (η' := A + βb) hO (fun r hr => hsplit r (Or.inl hr.1)
        (Or.inr ⟨hr.2, hN₁B r hr.1⟩)) hp',
      hAs.extDeriv_add (hβbs.mono fun r hr => Or.inl hr.1) hp',
      show extDeriv I₂ A p = 0 from extDeriv_directionAngle hO
        (fun r hr => hG'sm r hr.1.1.1.1)
        (fun r hr => interior_subset (s := {p : M × M | p.1 ≠ p.2 → G' p ≠ 0}) hr.1.1.1.2 hr.2) hp',
      zero_add]
  have hC₂B : ∀ p ∈ C₂, p.1 ∈ B ∧ p.2 ∈ B := fun p hp =>
    ⟨hKB (by linarith) hp.1, hKB (by linarith) hp.2⟩
  have hC₂d : ∀ p ∈ C₂, p.1 = p.2 → p ∈ N₁ := fun p hp he => by
    have hpD : p ∈ D := ⟨p.1, hp.1, Prod.ext rfl he⟩
    exact ⟨hDR hpD, mem_interior_iff_mem_nhds.2 (hχ1 p hpD)⟩
  have hΘeq : ∀ p ∈ Ω', Θ p = extDeriv I₂ ηb p := fun p hp => by
    by_cases h1 : p ∈ N₁
    · exact (if_pos h1).trans (hdsplit p h1 hp)
    · by_cases h2 : p ∈ C₂
      · exact (if_neg h1).trans (if_pos h2)
      · exact ((if_neg h1).trans (if_neg h2)).trans (hout p hp h2).symm
  have hdiag : ∀ x ∈ B, (x, x) ∈ closure {p : M × M | p.1 ≠ p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B} :=
    fun _ hx => T.mem_closure_offDiag_image_tube i hx
  have hΘC : ∀ r ∈ N₁, r ∉ C₂ → extDeriv I₂ βb r = 0 := fun r hr1 hr => by
    have off : ∀ s ∈ N₁, s ∉ C₂ → s.1 ≠ s.2 → extDeriv I₂ βb s = 0 := fun s hs hsC hne =>
      (hdsplit s hs (Or.inr ⟨hne, hN₁B s hs⟩)).trans (hout s (Or.inr ⟨hne, hN₁B s hs⟩) hsC)
    by_cases hne : r.1 = r.2
    · have hU : IsOpen (N₁ ∩ C₂ᶜ) := hN₁.inter hC₂.isOpen_compl
      refine (((hβbs.mono subset_union_left).extDeriv hN₁).mono
        inter_subset_left).eq_of_mem_closure (isSmoothFormOn_zero (U := N₁ ∩ C₂ᶜ))
        (S := N₁ ∩ C₂ᶜ ∩ {p : M × M | p.1 ≠ p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B})
        (fun s hs => off s hs.1.1 hs.1.2 hs.2.1) ⟨hr1, hr⟩
        (hU.inter_closure ⟨⟨hr1, hr⟩, ?_⟩)
      have := hdiag r.1 (hN₁B r hr1).1
      rwa [show (r.1, r.1) = r from Prod.ext rfl hne] at this
    · exact off r hr1 hr hne
  have hΘ0 : ∀ p ∉ C₂, Θ p = 0 := fun p hp => by
    by_cases hp1 : p ∈ N₁
    · exact (if_pos hp1).trans (hΘC p hp1 hp)
    · exact (if_neg hp1).trans (if_neg hp)
  have hΘs : IsSmoothFormOn I₂ univ Θ := by
    intro p _
    by_cases h1 : p ∈ N₁
    · exact ((hβbs.mono subset_union_left).extDeriv hN₁).congr hN₁ (fun r hr => if_pos hr) p h1
    by_cases h2 : p ∈ C₂
    · have hp : p ∈ Ω' := Or.inr ⟨fun e => h1 (hC₂d p h2 e), hC₂B p h2⟩
      exact (hηbs.extDeriv hΩ'o).congr hΩ'o hΘeq p hp
    exact (isSmoothFormOn_zero (U := C₂ᶜ)).congr hC₂.isOpen_compl hΘ0 p h2
  have hdΘ : extDeriv I₂ Θ = 0 := funext fun p => by
    by_cases h1 : p ∈ N₁
    · rw [extDeriv_congr_of_eqOn (η' := extDeriv I₂ βb) hN₁ (fun r hr => if_pos hr) h1]
      exact extDeriv_extDeriv_apply hN₁ (hβbs.mono subset_union_left) h1
    by_cases h2 : p ∈ C₂
    · have hp : p ∈ Ω' := Or.inr ⟨fun e => h1 (hC₂d p h2 e), hC₂B p h2⟩
      rw [extDeriv_congr_of_eqOn (η' := extDeriv I₂ ηb) hΩ'o hΘeq hp]
      exact extDeriv_extDeriv_apply hΩ'o hηbs hp
    rw [extDeriv_congr_of_eqOn (η' := (0 : ℝ) • Θ) hC₂.isOpen_compl
      (fun r hr => (hΘ0 r hr).trans (zero_smul ℝ (Θ r)).symm) h2, Manifold.extDeriv_smul]
    exact zero_smul ℝ (extDeriv I₂ Θ p)
  have hsw : ContMDiff I₂ I₂ ∞ (Prod.swap : M × M → M × M) := contMDiff_snd.prodMk contMDiff_fst
  have hηba : ∀ p ∈ Ω', pullback I₂ I₂ Prod.swap ηb p = -ηb p := fun p hp => by
    have e1 : H p.swap = H p := mul_comm _ _
    have e2 : χ p.swap = χ p := by simp [hχdef, mul_comm]
    have hpb : pullback I₂ I₂ Prod.swap ηb p = (1 - H p.swap) • pullback I₂ I₂ Prod.swap η p +
        (H p.swap * χ p.swap) • pullback I₂ I₂ Prod.swap A p := by
      ext v
      rfl
    have ha : (H p * χ p) • pullback I₂ I₂ Prod.swap A p = (H p * χ p) • -A p := by
      by_cases hs : p ∈ tsupport χ
      · rw [pullback_directionAngle_apply ((hG'sm _ (hχR hs).2.1).mdifferentiableAt (by simp))
          ((hsw p).mdifferentiableAt (by simp)), show G' ∘ Prod.swap = fun r => -G' r from
            funext hG's, directionAngle_neg]
      · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero, zero_smul, zero_smul]
    have hb : (1 - H p) • pullback I₂ I₂ Prod.swap η p = (1 - H p) • -η p := by
      by_cases hK : p ∈ K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀)
      · rw [(hH1 p hK).self_of_nhds, sub_self, zero_smul, zero_smul]
      · rw [hsη p (hΩ'_out p hp fun h => hK (hK32 h))]
    show _ = -((1 - H p) • η p + (H p * χ p) • A p)
    rw [hpb, e1, e2, ha, hb]
    module
  have hΘa : pullback I₂ I₂ Prod.swap Θ = -Θ := funext fun p => by
    have hl : IsSmoothFormOn I₂ univ (pullback I₂ I₂ Prod.swap Θ) :=
      hΘs.pullback isOpen_univ (fun r _ => hsw r) (mapsTo_univ _ _)
    have hr : IsSmoothFormOn I₂ univ (-Θ) := neg_one_smul ℝ Θ ▸ hΘs.smul (-1)
    have hin : ∀ r ∈ Ω', pullback I₂ I₂ Prod.swap Θ r = (-Θ) r := fun r hr => by
      have e : pullback I₂ I₂ Prod.swap Θ r = pullback I₂ I₂ Prod.swap (extDeriv I₂ ηb) r := by
        ext v
        rw [pullback_apply, pullback_apply, hΘeq _ (hΩ'swap r hr)]
      rw [e, ← hηbs.extDeriv_pullback hΩ'o (fun s _ => hsw s) (fun s hs => hΩ'swap s hs) hr,
        extDeriv_congr_of_eqOn (η' := (-1 : ℝ) • ηb) hΩ'o
          (fun s hs => (hηba s hs).trans (neg_one_smul ℝ (ηb s)).symm) hr,
        Manifold.extDeriv_smul, Pi.smul_apply, ← hΘeq r hr, neg_one_smul, Pi.neg_apply]
    by_cases hpC : p ∈ C₂
    · by_cases he : p.1 = p.2
      · refine hl.eq_of_mem_closure hr (S := {p : M × M | p.1 ≠ p.2 ∧ p.1 ∈ B ∧ p.2 ∈ B})
          (fun r hr => hin r (Or.inr hr)) (mem_univ p) ?_
        have := hdiag p.1 (hC₂B p hpC).1
        rwa [show (p.1, p.1) = p from Prod.ext rfl he] at this
      · exact hin p (Or.inr ⟨he, hC₂B p hpC⟩)
    · ext v
      rw [pullback_apply, hΘ0 _ (fun h => hpC ⟨h.2, h.1⟩), Pi.neg_apply, hΘ0 p hpC, neg_zero]
      rfl
  -- the correction
  obtain ⟨π, hπ, hπd, hπa, hπ0⟩ := T.exists_squarePrimitive i
    (show (0 : ℝ) ≤ 2 * ρ₀ by linarith) (show 2 * (2 * ρ₀) < 5 * ρ₀ by linarith)
    hΘs.isSmoothForm hdΘ hΘa hΘ0
  have hπd0 : pullback (𝓡 3) I₂ (fun x : M => (x, x)) π = 0 := by
    have hd := ((contMDiff_id.prodMk contMDiff_id :
      ContMDiff (𝓡 3) I₂ ∞ fun x : M => (x, x))).mdifferentiable (by simp)
    have h : pullback (𝓡 3) I₂ (fun x : M => (x, x)) π =
        (-1 : ℝ) • pullback (𝓡 3) I₂ (fun x : M => (x, x)) π := by
      rw [← pullback_smul, neg_one_smul, ← hπa,
        ← pullback_comp (f := fun x : M => (x, x)) (hsw.mdifferentiable (by simp)) hd]
      rfl
    have h' : (2 : ℝ) • pullback (𝓡 3) I₂ (fun x : M => (x, x)) π = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      rw [neg_one_smul, neg_add_cancel]
    exact (smul_eq_zero.1 h').resolve_left two_ne_zero
  have hC5 : C₂ ⊆ K (5 * ρ₀) ×ˢ K (5 * ρ₀) := prod_mono (hKm (by linarith)) (hKm (by linarith))
  have h32C : K (3 / 2 * ρ₀) ×ˢ K (3 / 2 * ρ₀) ⊆ C₂ :=
    prod_mono (hKm (by linarith)) (hKm (by linarith))
  refine ⟨ηb - π, βb - π, G', N', hηbs.sub (hπ.isSmoothFormOn Ω'), fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_, hN'o, fun p hp hpK => Or.inr ⟨hp, fun h => hpK (hC5 h)⟩, fun x hx => ?_,
    fun p hp => ?_, hG's, hG'd, hβbs.sub (hπ.isSmoothFormOn N'), fun p hp hpΩ => ?_,
    fun x hx => ?_⟩
  · rw [hηbs.extDeriv_sub (hπ.isSmoothFormOn Ω') hp, hπd, hΘeq p hp, sub_self]
  · rw [Manifold.pullback_sub, Pi.sub_apply, hηba p hp, hπa, Pi.sub_apply, Pi.neg_apply]
    abel
  · have hpC : p ∉ C₂ := fun h => hp (hC5 h)
    refine ⟨?_, (hG'eq p fun h => hpC (h32C h)).self_of_nhds, ?_⟩
    · show (1 - H p) • η p + (H p * χ p) • A p - π p = η p
      rw [hH0 p hpC, hπ0 p hp]
      module
    · show (1 - H p) • β p - π p = β p
      rw [hH0 p hpC, hπ0 p hp]
      module
  · by_cases hxC : x ∈ K (2 * ρ₀)
    · exact Or.inl (hC₂d (x, x) ⟨hxC, hxC⟩ rfl)
    · exact Or.inr ⟨hNd x hx fun h => hxC (hKm (by linarith) h), fun h => hxC h.1⟩
  · rcases hp with hp | hp
    · exact hG'sm p hp.1.1.1
    · exact (hG p hp.1).congr_of_eventuallyEq (hG'eq p fun h => hp.2 (h32C h))
  · show ηb p - π p = A p + (βb p - π p)
    rw [hsplit p hp hpΩ]
    abel
  · have e : pullback (𝓡 3) I₂ (fun x : M => (x, x)) βb x =
        (1 - H (x, x)) • pullback (𝓡 3) I₂ (fun x : M => (x, x)) β x := by
      ext v
      rfl
    rw [Manifold.pullback_sub, Pi.sub_apply, hπd0, Pi.zero_apply, sub_zero, e]
    by_cases hxK : x ∈ K ρ₀
    · rw [(hH1 (x, x) (hK32 ⟨hxK, hxK⟩)).self_of_nhds, sub_self, zero_smul]
    · rw [hβd x hx hxK, smul_zero]


/-- **The blend on several solid tori.** -/
theorem exists_selfBlend_finset {U : Set M} (hU : IsOpen U)
    (hτ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun j p => τ p (EuclideanSpace.single j 1)) U)
    {ρ₀ ρ₁ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₁ : 5 * ρ₀ < ρ₁) (s : Finset (Fin n))
    (hρU : ∀ i ∈ s, ∀ (t : ℝ) (w : ℂ), ‖w‖ < ρ₁ → T i (t, w) ∈ U)
    {Ω : Set (M × M)} (hΩ : IsOpen Ω) (hΩne : ∀ p ∈ Ω, p.1 ≠ p.2)
    (hΩswap : ∀ p ∈ Ω, p.swap ∈ Ω)
    (hΩT : ∀ i ∈ s, ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      ∀ y ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      x ≠ y → ¬(x ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀) ∧
        y ∈ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀)) → (x, y) ∈ Ω)
    {η β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsSmoothFormOn I₂ Ω η)
    (hdη : ∀ p ∈ Ω, extDeriv I₂ η p = 0)
    (hsη : ∀ p ∈ Ω, pullback I₂ I₂ Prod.swap η p = -η p)
    {G : M × M → E₃} {Nη : Set (M × M)} (hN : IsOpen Nη) (hGs : ∀ p : M × M, G p.swap = -G p)
    (hNd : ∀ i ∈ s, ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      x ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀) → (x, x) ∈ Nη)
    (hG : ∀ p ∈ Nη, ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G p)
    (hGd : ∀ i ∈ s, ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      x ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀) → ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v)
    (hβ : IsSmoothFormOn I₂ Nη β)
    (heq : ∀ p ∈ Nη, p ∈ Ω → η p = directionAngle I₂ G p + β p)
    (hβd : ∀ i ∈ s, ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
      x ∉ T i '' (univ ×ˢ closedBall (0 : ℂ) ρ₀) →
        pullback (𝓡 3) I₂ (fun x : M => (x, x)) β x = 0) :
    ∃ (η' β' : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ) (G' : M × M → E₃)
      (N' : Set (M × M)),
      IsSmoothFormOn I₂ (Ω ∪ {p | p.1 ≠ p.2 ∧ ∃ i ∈ s, p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)}) η' ∧
      (∀ p ∈ Ω ∪ {p | p.1 ≠ p.2 ∧ ∃ i ∈ s, p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)}, extDeriv I₂ η' p = 0) ∧
      (∀ p ∈ Ω ∪ {p | p.1 ≠ p.2 ∧ ∃ i ∈ s, p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)}, pullback I₂ I₂ Prod.swap η' p = -η' p) ∧
      (∀ p, (∀ i ∈ s, p ∉ (T i '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀))) ×ˢ
        (T i '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀)))) → η' p = η p ∧ G' p = G p ∧ β' p = β p) ∧
      IsOpen N' ∧
      (∀ p ∈ Nη, (∀ i ∈ s, p ∉ (T i '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀))) ×ˢ
        (T i '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀)))) → p ∈ N') ∧
      (∀ i ∈ s, ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁), (x, x) ∈ N') ∧
      (∀ p ∈ N', ContMDiffAt I₂ 𝓘(ℝ, E₃) ∞ G' p) ∧ (∀ p : M × M, G' p.swap = -G' p) ∧
      (∀ i ∈ s, ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁), ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G' (x, y)) x (τ x v) = v) ∧
      IsSmoothFormOn I₂ N' β' ∧
      (∀ p ∈ N', p ∈ Ω ∪ {p | p.1 ≠ p.2 ∧ ∃ i ∈ s, p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧
        p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)} → η' p = directionAngle I₂ G' p + β' p) ∧
      ∀ i ∈ s, ∀ x ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁),
        pullback (𝓡 3) I₂ (fun x : M => (x, x)) β' x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : ∀ p : M × M, p ∈ Ω ∪ {p | p.1 ≠ p.2 ∧ ∃ i ∈ (∅ : Finset (Fin n)),
        p.1 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁) ∧ p.2 ∈ T i '' (univ ×ˢ ball (0 : ℂ) ρ₁)} →
        p ∈ Ω := fun p hp => hp.elim id fun h => by simpa using h.2
    exact ⟨η, β, G, Nη, hη.mono e, fun p hp => hdη p (e p hp), fun p hp => hsη p (e p hp),
      fun p _ => ⟨rfl, rfl, rfl⟩, hN, fun p hp _ => hp, by simp, hG, hGs, by simp, hβ,
      fun p hp hpΩ => heq p hp (e p hpΩ), by simp⟩
  | insert i s hi ih =>
    obtain ⟨η₁, β₁, G₁, N₁, h₁, hd₁, ha₁, hag₁, hN₁, hsub₁, hdiag₁, hG₁, hG₁s, hG₁d, hβ₁, heq₁,
        hβ₁d⟩ := ih (fun j hj => hρU j (Finset.mem_insert_of_mem hj))
      (fun j hj => hΩT j (Finset.mem_insert_of_mem hj))
      (fun j hj => hNd j (Finset.mem_insert_of_mem hj))
      (fun j hj => hGd j (Finset.mem_insert_of_mem hj))
      (fun j hj => hβd j (Finset.mem_insert_of_mem hj))
    set B : Fin n → Set M := fun j => T j '' (univ ×ˢ ball (0 : ℂ) ρ₁) with hB
    set K : Fin n → Set M := fun j => T j '' (univ ×ˢ closedBall (0 : ℂ) (5 * ρ₀)) with hK
    set Ω₁ := Ω ∪ {p : M × M | p.1 ≠ p.2 ∧ ∃ j ∈ s, p.1 ∈ B j ∧ p.2 ∈ B j}
    have hBK : ∀ j ∈ insert i s, ∀ x ∈ B j, ∀ l, l ≠ j → x ∉ K l := by
      rintro j - _ ⟨a, -, rfl⟩ l hlj ⟨b, -, hb⟩
      exact hlj (T.injective hb).1
    have hΩ₁o : IsOpen Ω₁ := by
      refine hΩ.union ?_
      have e : {p : M × M | p.1 ≠ p.2 ∧ ∃ j ∈ s, p.1 ∈ B j ∧ p.2 ∈ B j} =
          {p | p.1 ≠ p.2} ∩ ⋃ j ∈ s, B j ×ˢ B j := by
        ext p
        simp only [mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop, mem_prod]
      rw [e]
      exact (isOpen_ne_fun continuous_fst continuous_snd).inter
        (isOpen_biUnion fun j _ => (T.isOpen_image_tube j ρ₁).prod (T.isOpen_image_tube j ρ₁))
    obtain ⟨η₂, β₂, G₂, N₂, h₂, hd₂, ha₂, hag₂, hN₂, hsub₂, hdiag₂, hG₂, hG₂s, hG₂d, hβ₂, heq₂,
        hβ₂d⟩ := T.exists_selfBlend i hU hτ hρ₀ hρ₁ (hρU i (Finset.mem_insert_self i s)) hΩ₁o
      (fun p hp => hp.elim (hΩne p) fun h => h.1)
      (fun p hp => hp.elim (fun h => Or.inl (hΩswap p h)) fun h => Or.inr
        ⟨h.1.symm, h.2.imp fun j hj => ⟨hj.1, hj.2.2, hj.2.1⟩⟩)
      (fun x hx y hy hne hK' => Or.inl (hΩT i (Finset.mem_insert_self i s) x hx y hy hne hK'))
      h₁ hd₁ ha₁ hN₁ hG₁s
      (fun x hx hxK => hsub₁ _ (hNd i (Finset.mem_insert_self i s) x hx hxK) fun j hj h =>
        hBK i (Finset.mem_insert_self i s) x hx j (fun e => hi (e ▸ hj)) h.1)
      hG₁
      (fun x hx hxK v => by
        rw [show (fun y => G₁ (x, y)) = fun y => G (x, y) from funext fun y =>
          (hag₁ (x, y) fun j hj h =>
            hBK i (Finset.mem_insert_self i s) x hx j (fun e => hi (e ▸ hj)) h.1).2.1]
        exact hGd i (Finset.mem_insert_self i s) x hx hxK v)
      hβ₁ heq₁
      (fun x hx hxK => by
        refine Eq.trans (ContinuousAlternatingMap.ext fun v => ?_)
          (hβd i (Finset.mem_insert_self i s) x hx hxK)
        rw [pullback_apply, pullback_apply, (hag₁ (x, x) fun j hj h =>
          hBK i (Finset.mem_insert_self i s) x hx j (fun e => hi (e ▸ hj)) h.1).2.2])
    have e : ∀ p : M × M, p ∈ Ω ∪ {p | p.1 ≠ p.2 ∧ ∃ j ∈ insert i s, p.1 ∈ B j ∧ p.2 ∈ B j} →
        p ∈ Ω₁ ∪ {p | p.1 ≠ p.2 ∧ p.1 ∈ B i ∧ p.2 ∈ B i} := by
      rintro p (hp | ⟨hne, j, hj, hp⟩)
      · exact Or.inl (Or.inl hp)
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact Or.inr ⟨hne, hp⟩
        · exact Or.inl (Or.inr ⟨hne, j, hj, hp⟩)
    have off : ∀ p : M × M, (∀ j ∈ insert i s, p ∉ K j ×ˢ K j) →
        p ∉ K i ×ˢ K i ∧ ∀ j ∈ s, p ∉ K j ×ˢ K j := fun p h =>
      ⟨h i (Finset.mem_insert_self i s), fun j hj => h j (Finset.mem_insert_of_mem hj)⟩
    have far : ∀ j ∈ s, ∀ x ∈ B j, ∀ y, (x, y) ∉ K i ×ˢ K i := fun j hj x hx y h =>
      hBK j (Finset.mem_insert_of_mem hj) x hx i (fun e => hi (e ▸ hj)) h.1
    refine ⟨η₂, β₂, G₂, N₂, h₂.mono e, fun p hp => hd₂ p (e p hp), fun p hp => ha₂ p (e p hp),
      fun p hp => ?_, hN₂, fun p hp h => hsub₂ p (hsub₁ p hp (off p h).2) (off p h).1,
      fun j hj x hx => ?_, hG₂, hG₂s, fun j hj x hx v => ?_, hβ₂,
      fun p hp hpΩ => heq₂ p hp (e p hpΩ), fun j hj x hx => ?_⟩
    · obtain ⟨a, b, c⟩ := hag₂ p (off p hp).1
      obtain ⟨a', b', c'⟩ := hag₁ p (off p hp).2
      exact ⟨a.trans a', b.trans b', c.trans c'⟩
    all_goals rcases Finset.mem_insert.1 hj with rfl | hj
    · exact hdiag₂ x hx
    · exact hsub₂ _ (hdiag₁ j hj x hx) (far j hj x hx x)
    · exact hG₂d x hx v
    · rw [show (fun y => G₂ (x, y)) = fun y => G₁ (x, y) from funext fun y =>
        (hag₂ (x, y) (far j hj x hx y)).2.1]
      exact hG₁d j hj x hx v
    · exact hβ₂d x hx
    · refine Eq.trans (ContinuousAlternatingMap.ext fun v => ?_) (hβ₁d j hj x hx)
      rw [pullback_apply, pullback_apply, (hag₂ (x, x) (far j hj x hx x)).2.2]

end Knot.Tube

end

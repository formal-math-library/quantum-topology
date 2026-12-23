/-
The DeTurck equation pulled back by the flow of the DeTurck field, in coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.TimeFamily
import Canon.Lemmas.RicciFlow.DeTurck.Naturality

/-!
# DeTurck's trick in coordinates

If `∂G/∂t = -2 Ric(G) + L_W G` and the maps `Φ t` move with the velocity `-W` then the pullback
`Φ_t^* G_t` has the time derivative `-2 Ric` of itself: the Lie derivative cancels and the Ricci
tensor is natural.

* `Riemannian.DeTurck.hasDerivWithinAt_fderiv`: the linearised equation for `DΦ`.
* `Riemannian.DeTurck.hasDerivWithinAt_pullback`: the Ricci flow equation of the pullback.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian.DeTurck

open Coord

variable {n : ℕ} {I : Set ℝ} {U X' : Set (Space n)} {Φ : ℝ → Space n → Space n} {t : ℝ}
  {y : Space n}

/-- The derivative in time commutes with the derivative in space, for a map smooth in time and
space. -/
theorem hasDerivWithinAt_fderiv (hI : I.OrdConnected) (hI' : I.Nontrivial) (hX' : IsOpen X')
    (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => Φ p.1 p.2) (I ×ˢ X')) {Φ' : Space n → Space n}
    (ht : t ∈ I) (hy : y ∈ X') (hΦ'd : DifferentiableAt ℝ Φ' y)
    (hΦ' : ∀ z ∈ X', HasDerivWithinAt (fun s => Φ s z) (Φ' z) I t) (u : Space n) :
    HasDerivWithinAt (fun s => fderiv ℝ (Φ s) y u) (fderiv ℝ Φ' y u) I t := by
  -- a component of a derivative, in terms of the partial derivatives of the component
  have e : ∀ (f : Space n → Space n), DifferentiableAt ℝ f y → ∀ k,
      fderiv ℝ f y u k = ∑ i, u i * pd i (fun z => f z k) y := fun f hf k => by
    rw [← fderiv_apply_eq_sum (fun z => f z k) y u]
    exact (congrArg (fun L : Space n →L[ℝ] ℝ => L u)
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).hasFDerivAt.comp y hf.hasFDerivAt).fderiv).symm
  have hd : ∀ s ∈ I, DifferentiableAt ℝ (Φ s) y := fun s hs =>
    ((hΦ.comp (f := fun z : Space n => (s, z)) (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hz => ⟨hs, hz⟩).contDiffAt (hX'.mem_nhds hy)).differentiableAt (by simp)
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  intro k
  suffices hk : HasDerivWithinAt (fun s => fderiv ℝ (Φ s) y u k) (fderiv ℝ Φ' y u k) I t from
    hk.hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun r => by simp)
  have h1 : HasDerivWithinAt (fun s => ∑ i, u i * pd i (fun z => Φ s z k) y)
      (∑ i, u i * pd i (fun z => Φ' z k) y) I t :=
    HasDerivWithinAt.fun_sum fun i _ => (hasDerivWithinAt_pd (F := fun s z => Φ s z k) hI hI' hX'
      (contDiffOn_euclidean.1 hΦ k) ht hy
      (fun z hz => (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).hasFDerivAt.comp_hasDerivWithinAt t
        (hΦ' z hz)) i).const_mul (u i)
  exact (h1.congr (fun s hs => e (Φ s) (hd s hs) k) (e (Φ t) (hd t ht) k)).congr_deriv
    (e Φ' hΦ'd k).symm

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}
  {B m : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ}

/-- **DeTurck's trick in coordinates.** The pullback of a solution of the Ricci–DeTurck equation
by maps moving with the velocity `-W` evolves by `-2 Ric`. -/
theorem hasDerivWithinAt_pullback (hG : IsMetricFamilyOn G I U) (hB : IsMetricOn B U)
    (hGe : ∀ s ∈ I, ∀ z ∈ U, ∀ u v,
      HasDerivWithinAt (fun σ => G σ z u v) (operator (G s) B z u v) I s)
    (hX' : IsOpen X') (hΦ : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => Φ p.1 p.2) (I ×ˢ X'))
    (hmaps : ∀ s ∈ I, ∀ z ∈ X', Φ s z ∈ U)
    (hΦe : ∀ s ∈ I, ∀ z ∈ X', HasDerivWithinAt (fun σ => Φ σ z) (-field (G s) B (Φ s z)) I s)
    (ht : t ∈ I) (hy : y ∈ X') (hm : IsMetricOn m X')
    (hpb : ∀ z ∈ X', ∀ u v, m z u v = G t (Φ t z) (fderiv ℝ (Φ t) z u) (fderiv ℝ (Φ t) z v))
    (u v : Space n) :
    HasDerivWithinAt (fun s => G s (Φ s y) (fderiv ℝ (Φ s) y u) (fderiv ℝ (Φ s) y v))
      (-2 * ricci m y u v) I t := by
  set z := Φ t y with hz
  set W := field (G t) B
  set A := fderiv ℝ (Φ t) y
  have hzU : z ∈ U := hmaps t ht y hy
  have hΦt : ContDiffAt ℝ ∞ (Φ t) y :=
    (hΦ.comp (f := fun w : Space n => (t, w)) (contDiffOn_const.prodMk contDiffOn_id)
      fun _ hw => ⟨ht, hw⟩).contDiffAt (hX'.mem_nhds hy)
  have hAd : HasFDerivAt (Φ t) A y := (hΦt.differentiableAt (by simp)).hasFDerivAt
  have hW : HasFDerivAt W (fderiv ℝ W z) z :=
    (((contDiffOn_field (hG.isMetricOn t ht) hB).contDiffAt
      (hG.isOpen.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
  -- the linearised equation
  have hWd : HasFDerivAt (fun w => -W (Φ t w)) (-((fderiv ℝ W z).comp A)) y :=
    (hW.comp y hAd).neg
  have hD : ∀ a, HasDerivWithinAt (fun s => fderiv ℝ (Φ s) y a) (-fderiv ℝ W z (A a)) I t :=
    fun a => (hasDerivWithinAt_fderiv hG.ordConnected hG.nontrivial hX' hΦ ht hy
      hWd.differentiableAt (hΦe t ht) a).congr_deriv (by rw [hWd.fderiv]; rfl)
  -- the derivative of the coefficients along the moving point
  set S := I ×ˢ U
  set D := fderivWithin ℝ (fun p : ℝ × Space n => G p.1 p.2) S (t, z)
  have hGd : HasFDerivWithinAt (fun p : ℝ × Space n => G p.1 p.2) D S (t, z) :=
    ((hG.contDiffOn.differentiableOn (by simp)) (t, z) ⟨ht, hzU⟩).hasFDerivWithinAt
  have hG1 : HasDerivWithinAt (fun s => G s (Φ s y)) (D (1, -W z)) I t :=
    hGd.comp_hasDerivWithinAt (f := fun s => (s, Φ s y)) t
      ((hasDerivWithinAt_id t I).prodMk (hΦe t ht y hy)) fun s hs => ⟨hs, hmaps s hs y hy⟩
  have hval : ∀ a c, D (1, -W z) a c = operator (G t) B z a c - fderiv ℝ (G t) z (W z) a c := by
    intro a c
    have h1 : HasDerivWithinAt (fun s => G s z) (D (1, 0)) I t :=
      hGd.comp_hasDerivWithinAt (f := fun s => (s, z)) t
        ((hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I z)) fun s hs => ⟨hs, hzU⟩
    have h2 : fderiv ℝ (G t) z = D.comp (ContinuousLinearMap.inr ℝ ℝ (Space n)) :=
      ((hGd.comp z (f := fun w : Space n => (t, w))
        ((hasFDerivWithinAt_const t z U).prodMk (hasFDerivWithinAt_id z U))
        fun _ hw => ⟨ht, hw⟩).hasFDerivAt (hG.isOpen.mem_nhds hzU)).fderiv
    have h3 : HasDerivWithinAt (fun s => G s z a c) (D (1, 0) a c) I t := by
      simpa using (h1.clm_apply (hasDerivWithinAt_const t I a)).clm_apply
        (hasDerivWithinAt_const t I c)
    rw [← (hG.uniqueDiffWithinAt ht).eq_deriv _ h3 (hGe t ht z hzU a c), h2]
    have e : ((1 : ℝ), -W z) = ((1 : ℝ), (0 : Space n)) - ((0 : ℝ), W z) := by simp
    rw [e, map_sub]
    rfl
  have hder := (hG1.clm_apply (hD u)).clm_apply (hD v)
  refine hder.congr_deriv ?_
  -- the Lie derivative cancels
  have hric : ricci m y u v = ricci (G t) z (A u) (A v) :=
    (ricci_pullback hm (hG.isMetricOn t ht) hy hzU (hΦt.of_le (WithTop.coe_le_coe.2 le_top))
      (eventually_of_mem (hX'.mem_nhds hy) hpb) u v).symm
  rw [hric]
  simp only [add_apply, map_neg, neg_apply, ← hz, hval, operator, lieDeriv]
  ring

end Riemannian.DeTurck

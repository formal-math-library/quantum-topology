/-
Changing a split propagator by cut-off one-forms made antisymmetric.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Normalised.TubeStep

/-!
# Cut-off steps

A one-form on a product of open sets times a function of each point with support in these sets is
a form on all pairs.  A split propagator less the derivative of a sum of such forms made
antisymmetric is split again, if they vanish on the diagonal and the lines at infinity.  Where
the sum is the form of the step along a solid torus plus a form of the second point alone, the
result is shaped along the solid torus.

## Main definitions and results

* `Manifold.SplitPropagator.cutForm`, `Manifold.SplitPropagator.antisymmForm`.
* `Manifold.SplitPropagator.sub_antisymmForm`: the changed propagator, with
  `Manifold.SplitPropagator.antisymmForm_sum_eventually_zero` for locality.
* `Manifold.SplitPropagator.isTubeShaped_sub_extDeriv`: the shape.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SplitPropagator

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The model of covered pairs. -/
private abbrev J₀ : ModelWithCorners ℝ ((E₃ × ℂ) × ℝ) (ModelProd (ModelProd E₃ ℂ) ℝ) :=
  ((𝓡 3).prod 𝓘(ℝ, ℂ)).prod 𝓘(ℝ)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M] {k : ℕ}

/-- A form on pairs cut off by a function of each point. -/
def cutForm (χ κ : M → ℝ) (ξ : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ) :
    (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ :=
  fun p => (χ p.1 * κ p.2) • ξ p

/-- A form on pairs made antisymmetric. -/
def antisymmForm (F : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ) :
    (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ :=
  F - pullback I₂ I₂ Prod.swap F

/-- The cut-off form is smooth everywhere. -/
theorem isSmoothForm_cutForm {A Y : Set M}
    {ξ : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ}
    (hξ : IsSmoothFormOn I₂ (A ×ˢ Y) ξ) {χ κ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (hκ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ κ) (hχA : tsupport χ ⊆ A) (hκY : tsupport κ ⊆ Y) :
    IsSmoothForm I₂ (cutForm χ κ ξ) := by
  have hs : tsupport (fun p : M × M => χ p.1 * κ p.2) ⊆ A ×ˢ Y :=
    (closure_minimal (t := tsupport χ ×ˢ tsupport κ) (fun p hp => ⟨subset_tsupport _ (left_ne_zero_of_mul hp),
      subset_tsupport _ (right_ne_zero_of_mul hp)⟩)
      ((isClosed_tsupport χ).prod (isClosed_tsupport κ))).trans (prod_mono hχA hκY)
  have h : IsSmoothFormOn I₂ univ (fun p => (χ p.1 * κ p.2) • ξ p) :=
    IsSmoothFormOn.fun_smul (by rwa [univ_inter])
      ((hχ.comp contMDiff_fst).mul (hκ.comp contMDiff_snd)) hs
  exact h.isSmoothForm

/-- The form made antisymmetric is smooth. -/
theorem isSmoothForm_antisymmForm {F : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ}
    (hF : IsSmoothForm I₂ F) : IsSmoothForm I₂ (antisymmForm F) :=
  ((hF.isSmoothFormOn univ).sub ((hF.isSmoothFormOn univ).pullback isOpen_univ
    (fun p _ => contMDiff_swap p) fun _ _ => mem_univ _)).isSmoothForm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The values of the form made antisymmetric. -/
theorem antisymmForm_apply (F : (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ) (p : M × M)
    (v : Fin k → E₃ × E₃) :
    antisymmForm F p v = F p v - F (p.2, p.1) fun l => ((v l).2, (v l).1) :=
  (ContinuousAlternatingMap.sub_apply _ _ v).trans
    (congrArg (fun a : ℝ => F p v - a) (pullback_swap_apply F p v))

variable {ι : Type*} [Fintype ι] {F : ι → (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The values of a sum of forms made antisymmetric. -/
theorem sum_antisymmForm_apply (F : ι → (p : M × M) → TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ)
    (p : M × M) (v : Fin k → E₃ × E₃) :
    (∑ a, antisymmForm (F a)) p v =
      ∑ a, (F a p v - F a (p.2, p.1) fun l => ((v l).2, (v l).1)) := by
  refine Eq.trans ?_ ((ContinuousAlternatingMap.sum_apply _ v).trans
    (Finset.sum_congr rfl fun a _ => antisymmForm_apply (F a) p v))
  exact congrArg (fun A : TangentSpace I₂ p [⋀^Fin k]→L[ℝ] ℝ => A v) (Finset.sum_apply _ _ _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The sum vanishes near a pair near which, and near whose exchange, all forms vanish. -/
theorem antisymmForm_sum_eventually_zero {p : M × M}
    (h : ∀ a, ∀ᶠ q in 𝓝 p, F a q = 0 ∧ F a (q.2, q.1) = 0) :
    ∀ᶠ q in 𝓝 p, (∑ a, antisymmForm (F a)) q = 0 := by
  filter_upwards [eventually_all.2 h] with q hq
  refine ContinuousAlternatingMap.ext fun v => (sum_antisymmForm_apply F q v).trans ?_
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [(hq a).1, (hq a).2]
  exact sub_zero 0

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {S β : (p : M × M) → TangentSpace I₂ p [⋀^Fin 2]→L[ℝ] ℝ} {G : M × M → E₃} {N : Set (M × M)}

/-- **The change by cut-off forms**: if they vanish on the diagonal and on the lines at infinity,
the propagator less the derivative of the sum of the forms made antisymmetric is split. -/
theorem sub_antisymmForm (h : SplitPropagator o e r τ S β G N)
    (hF : ∀ a, IsSmoothForm I₂ (F a)) (hd : ∀ a x, F a (x, x) = 0)
    (hl : ∀ a y, F a (e 0, y) = 0) (hr : ∀ a x (u : E₃), F a (x, e 0) ![(u, 0)] = 0) :
    SplitPropagator o e r τ S (β - extDeriv I₂ (∑ a, antisymmForm (F a))) G N := by
  have hsum : ∀ {v : Fin 1 → E₃ × E₃} {p : M × M},
      (∀ a, F a p v = 0 ∧ F a (p.2, p.1) (fun l => ((v l).2, (v l).1)) = 0) →
        (∑ a, antisymmForm (F a)) p v = 0 := fun hz => by
    refine (sum_antisymmForm_apply F _ _).trans (Finset.sum_eq_zero fun a _ => ?_)
    rw [(hz a).1, (hz a).2, sub_zero]
  refine h.sub_extDeriv
    (isSmoothFormOn_sum Finset.univ fun a _ =>
      (isSmoothForm_antisymmForm (hF a)).isSmoothFormOn univ).isSmoothForm
    ?_ (funext fun y => ContinuousAlternatingMap.ext fun v => ?_)
    (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
    (funext fun x => ContinuousAlternatingMap.ext fun v => ?_)
  · funext p
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (pullback_swap_apply _ p v).trans ((sum_antisymmForm_apply F _ _).trans ?_)
    refine Eq.trans ?_ (congrArg (fun a : ℝ => -a) (sum_antisymmForm_apply F p v)).symm
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => (neg_sub _ _).symm
  · refine (pullback_apply _ _ y v).trans ?_
    rw [mfderiv_prod_right]
    refine hsum fun a => ⟨by rw [hl]; rfl, ?_⟩
    refine Eq.trans (congrArg (F a (y, e 0)) (funext fun l => ?_)) (hr a y (v 0))
    obtain rfl := Subsingleton.elim l 0
    rfl
  · refine (pullback_apply _ _ x v).trans ?_
    rw [mfderiv_prod_left]
    refine hsum fun a => ⟨?_, by rw [hl]; rfl⟩
    refine Eq.trans (congrArg (F a (x, e 0)) (funext fun l => ?_)) (hr a x (v 0))
    obtain rfl := Subsingleton.elim l 0
    rfl
  · refine (pullback_apply _ _ x v).trans (hsum fun a => ⟨?_, ?_⟩) <;>
    · rw [hd]
      rfl

variable {n : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {i : Fin n} {ρ b : ℝ} {Y A B : Set M}
  {g : M → ℝ} [T2Space M]

/-- **The shape**: where the form subtracted is the form of the step plus a form of the second
point alone, the propagator is shaped along the solid torus. -/
theorem isTubeShaped_sub_extDeriv (h : SplitPropagator o e r τ S β G N)
    (hfar : ∀ (θ : ℝ) (w : ℂ), ‖w‖ < 1 → T i (θ, w) ∉ e '' closedBall 0 (r / 2))
    (hρ0 : 0 < ρ) (hρ : ρ < 1) (hY : IsOpen Y) (hYT : Y ⊆ (T i '' (univ ×ˢ closedBall 0 ρ))ᶜ)
    (hg : ∀ y ∈ Y, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ g y) (hb0 : 0 < b) (hbρ : b ≤ ρ) (hA : IsOpen A)
    (hAb : T i '' (univ ×ˢ ball (0 : ℂ) b) ⊆ A) (hB : IsOpen B) (hBY : B ⊆ Y)
    (hBe : e 0 ∉ B) {Ξ : (p : M × M) → TangentSpace I₂ p [⋀^Fin 1]→L[ℝ] ℝ}
    {ν : (y : M) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} (hν : IsSmoothFormOn (𝓡 3) B ν)
    (heq : ∀ q ∈ A ×ˢ B, Ξ q = tubeStepForm T i e S β ρ Y g q + pullback I₂ (𝓡 3) Prod.snd ν q) :
    T.IsTubeShaped i b B (S + (β - extDeriv I₂ Ξ))
      (coreIntegral T i e S β - extDeriv (𝓡 3) (zeroForm (𝓡 3) g)) := by
  set ψ' := coreIntegral T i e S β - extDeriv (𝓡 3) (zeroForm (𝓡 3) g) with hψ'
  set W : Set (M × M) := (A ∩ T i '' (univ ×ˢ ball (0 : ℂ) ρ)) ×ˢ B with hWdef
  have hρimg : IsOpen (T i '' (univ ×ˢ ball (0 : ℂ) ρ)) :=
    T.isOpenMap i _ (isOpen_univ.prod isOpen_ball)
  have hW : IsOpen W := (hA.inter hρimg).prod hB
  have hξ : IsSmoothFormOn I₂ W (tubeStepForm T i e S β ρ Y g) :=
    (isSmoothFormOn_tubeStepForm h hfar hρ0 hρ hY hYT hg).mono
      (prod_mono inter_subset_right hBY)
  have hν2 : IsSmoothFormOn I₂ W (pullback I₂ (𝓡 3) Prod.snd ν) :=
    hν.pullback hW (fun q _ => contMDiffAt_snd) fun q hq => hq.2
  have hdΞ : ∀ q ∈ W, extDeriv I₂ Ξ q = extDeriv I₂ (tubeStepForm T i e S β ρ Y g) q +
      pullback I₂ (𝓡 3) Prod.snd (extDeriv (𝓡 3) ν) q := fun q hq => by
    rw [extDeriv_congr_of_eqOn hW (fun z hz => heq z ⟨hz.1.1, hz.2⟩) hq]
    exact (hξ.extDeriv_add hν2 hq).trans (congrArg (fun Z => _ + Z)
      (hν.extDeriv_pullback hW (fun z _ => contMDiffAt_snd) (fun z hz => hz.2) hq))
  refine Knot.Tube.IsTubeShaped.of_pullback fun y hy w θ hw => ?_
  set p : (M × ℂ) × ℝ := ((y, w), θ) with hp
  have hye : p.1.1 ≠ e 0 := fun he => hBe (he ▸ hy)
  have hwρ : w ∈ ball (0 : ℂ) ρ := mem_ball_zero_iff.2 (hw.trans_le hbρ)
  have hpW : T.pairMap i p ∈ W := ⟨⟨hAb ⟨(θ, w), ⟨mem_univ _, mem_ball_zero_iff.2 hw⟩, rfl⟩,
    ⟨(θ, w), ⟨mem_univ _, hwρ⟩, rfl⟩⟩, hy⟩
  have hbW : baseMap T i p ∈ W := ⟨⟨hAb ⟨(0, 0), ⟨mem_univ _, mem_ball_self hb0⟩, rfl⟩,
    ⟨(0, 0), ⟨mem_univ _, mem_ball_self hρ0⟩, rfl⟩⟩, hy⟩
  have hsnd : ∀ Φ : (M × ℂ) × ℝ → M × M, ContMDiff J₀ I₂ ∞ Φ → (∀ q, (Φ q).2 = q.1.1) →
      pullback J₀ I₂ Φ (pullback I₂ (𝓡 3) Prod.snd (extDeriv (𝓡 3) ν)) p =
        pullback J₀ (𝓡 3) (fun q : (M × ℂ) × ℝ => q.1.1) (extDeriv (𝓡 3) ν) p := by
    intro Φ hΦ h2
    rw [pullback_pullback_at (J := I₂) mdifferentiableAt_snd (hΦ.mdifferentiableAt (by simp)),
      show (fun q => (Φ q).2) = fun q : (M × ℂ) × ℝ => q.1.1 from funext h2]
  have hq0 : tubeCore (y, (0 : ℝ)) ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ) :=
    ⟨⟨hBY hy, mem_ball_self hρ0⟩, mem_univ _⟩
  have hslice : pullback (𝓡 3) J₀ (fun z : M => ((z, (0 : ℂ)), (0 : ℝ)))
      (pullback J₀ I₂ (T.pairMap i) (extDeriv I₂ (tubeStepForm T i e S β ρ Y g))) y = 0 := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (pullback_apply _ _ y v).trans ?_
    rw [pullback_extDeriv_tubeStepForm h hfar hρ0 hρ hY hYT hg
      (show ((y, (0 : ℂ)), (0 : ℝ)) ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ) from hq0)]
    refine (ContinuousAlternatingMap.sub_apply _ _ _).trans (sub_eq_zero.2 ?_)
    refine ((pullback_apply _ _ y v).symm.trans
      (congrArg (fun A : TangentSpace (𝓡 3) y [⋀^Fin 2]→L[ℝ] ℝ => A v)
        (pullback_slice_tubeDifference (T := T) (i := i) (e := e) (S := S) (β := β) y))).trans ?_
    refine Eq.symm ?_
    refine (tubeWedge_apply _ _ _).trans ((angleWedge_apply _ _ _).trans ?_)
    refine Finset.sum_eq_zero fun l _ => smul_eq_zero_of_right _ (mul_eq_zero_of_left ?_ _)
    rw [(((hasMFDerivAt_id (I := 𝓡 3) y).prodMk (hasMFDerivAt_const (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) y)).prodMk
      (hasMFDerivAt_const (I' := 𝓘(ℝ)) (0 : ℝ) y)).mfderiv (f := fun z : M => ((z, (0 : ℂ)), (0 : ℝ)))]
    exact zero_div _
  have hs0 : ContMDiff (𝓡 3) J₀ ∞ fun z : M => ((z, (0 : ℂ)), (0 : ℝ)) :=
    (contMDiff_id.prodMk contMDiff_const).prodMk contMDiff_const
  have hbase : pullback J₀ I₂ (baseMap T i) (extDeriv I₂ (tubeStepForm T i e S β ρ Y g)) p = 0 := by
    rw [show baseMap T i = fun q : (M × ℂ) × ℝ =>
        T.pairMap i ((fun z : M => ((z, (0 : ℂ)), (0 : ℝ))) q.1.1) from rfl,
      ← pullback_pullback_at (h := fun z : M => T.pairMap i ((z, (0 : ℂ)), (0 : ℝ)))
        (g := fun q : (M × ℂ) × ℝ => q.1.1) (J := 𝓡 3)
        (((T.contMDiff_pairMap i).comp hs0).mdifferentiableAt (by simp))
        ((show ContMDiff J₀ (𝓡 3) ∞ fun q : (M × ℂ) × ℝ => q.1.1 from
          contMDiff_fst.comp contMDiff_fst).mdifferentiableAt (by simp))]
    refine ContinuousAlternatingMap.ext fun v => (pullback_apply _ _ p v).trans ?_
    rw [← pullback_pullback_at (h := T.pairMap i) (g := fun z : M => ((z, (0 : ℂ)), (0 : ℝ)))
        (J := J₀) ((T.contMDiff_pairMap i).mdifferentiableAt (by simp))
        (hs0.mdifferentiableAt (by simp)), show p.1.1 = y from rfl, hslice]
    rfl
  refine ContinuousAlternatingMap.ext fun v => ?_
  have e1 : ∀ (Φ : (M × ℂ) × ℝ → M × M), ContMDiff J₀ I₂ ∞ Φ → (∀ q, (Φ q).2 = q.1.1) →
      Φ p ∈ W → pullback J₀ I₂ Φ (S + (β - extDeriv I₂ Ξ)) p v =
        pullback J₀ I₂ Φ (S + β) p v -
          (pullback J₀ I₂ Φ (extDeriv I₂ (tubeStepForm T i e S β ρ Y g)) p v +
            pullback J₀ (𝓡 3) (fun q : (M × ℂ) × ℝ => q.1.1) (extDeriv (𝓡 3) ν) p v) := by
    intro Φ hΦ h2 hm
    rw [← hsnd Φ hΦ h2]
    simp only [pullback_apply]
    rw [show (S + (β - extDeriv I₂ Ξ)) (Φ p) = (S + β) (Φ p) - extDeriv I₂ Ξ (Φ p) from
      (add_sub_assoc _ _ _).symm, hdΞ _ hm]
    rfl
  rw [ContinuousAlternatingMap.add_apply, e1 _ (T.contMDiff_pairMap i) (fun _ => rfl) hpW]
  refine Eq.trans ?_ (congrArg (fun x : ℝ => x + _)
    (e1 _ (contMDiff_baseMap (T := T) (i := i)) (fun _ => rfl) hbW).symm)
  rw [pullback_pairMap_eq (T := T) (i := i) hye,
    pullback_extDeriv_tubeStepForm h hfar hρ0 hρ hY hYT hg
      (show p ∈ (Y ×ˢ ball (0 : ℂ) ρ) ×ˢ (univ : Set ℝ) from ⟨⟨hBY hy, hwρ⟩, mem_univ _⟩),
    hbase]
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply]
  rw [show pullback J₀ ((𝓡 3).prod 𝓘(ℝ)) tubeProj (angleWedge ψ') p v = tubeWedge ψ' p v from rfl]
  simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  ring

end Manifold.SplitPropagator

end

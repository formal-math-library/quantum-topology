/-
A standard smoothing of a system of closed curves and arcs has the half-twist number of the
crossing.
-/
import Canon.Lemmas.Skein.Fibred.StandardRegular
import Canon.Lemmas.Skein.Fibred.StripTwist
import Canon.Lemmas.Skein.RelFibred.SameGermsRel
import Canon.Lemmas.Skein.RelFibred.StandardGerm

/-!
# The half-twist number of the standard germs with arcs

Let `p : W → F` be a fibred map with a section from an oriented three-manifold to a surface with
boundary.  Over a square of a fibre chart a standard crossing and its standard smoothings are
bands which are nowhere vertical, and away from the square a smoothing has the germs of the
crossing.  The half-twist number of a system of germs is the sum of its parts over a set and
over the complement of the set, and the part over the complement is the same for two systems
with the same germs there.  So the links of a relative skein triple in standard position have
the same half-twist number.

## Main results

* `Skein.RelFibred.IsHalfTwistNumberOnOver.eq_zero`: a system without vertical points over a
  set has half-twist number `0` over it.
* `Skein.RelFibred.SameGermsOver.halfTwistNumber_eq`: two systems with the same germs off a set
  over which neither is vertical have the same half-twist number.
* `Skein.RelFibred.IsCrossingGermOn.twistDet_ne_zero`: a standard crossing is not vertical over
  its square.
* `Skein.RelFibred.IsSmoothingGermOn.halfTwistNumber_eq`: a standard smoothing of a relative
  band germ has the half-twist number of the crossing.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-! ### Systems with the same germs off a set over which they are not vertical -/

section General

variable {o : Manifold.Orientation I M} {p : M → F} {K : Set F} {N N' : ℕ}
  {g : Fin N → ℝ × ℝ → M} {per : Fin N → Bool} {g' : Fin N' → ℝ × ℝ → M} {per' : Fin N' → Bool}

/-- A system of germs without vertical points over a set has half-twist number `0` over it. -/
theorem IsHalfTwistNumberOnOver.eq_zero {h : ℤ} (hh : IsHalfTwistNumberOnOver o p g per K h)
    (hK : ∀ x, ∀ s ∈ countWindow per x, p (g x (s, 0)) ∈ K → ¬ IsVerticalAt o p g x s) :
    h = 0 := by
  obtain ⟨V, σ, hV, -, rfl⟩ := hh
  have hV0 : V = ∅ := Finset.eq_empty_of_forall_notMem fun x hx =>
    hK x.1 x.2 ((hV x).1 hx).1 ((hV x).1 hx).2.2 ((hV x).1 hx).2.1
  rw [hV0, Finset.sum_empty]

/-- **Two systems with the same germs off a set over which neither is vertical have the same
half-twist number.**  Let the systems `g` and `g'` of germs of closed curves and arcs have the
same germs over the complement of `K` and no vertical point over `K`, let no fibre chart see an
end of an arc of `g'`, and let the twist function of `g'` vanish at its vertical points in every
fibre chart.  Then the half-twist numbers of `g` and `g'` are equal. -/
theorem SameGermsOver.halfTwistNumber_eq (hS : SameGermsOver p Kᶜ g per g' per')
    (hg : IsGermSystem I g per) (hg' : IsGermSystem I g' per')
    (hend' : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per' x,
      p (g' x (σ, 0)) ∈ e.source → window per' x ∈ 𝓝 σ)
    (hvert' : ∀ e ψ, IsFibreChart o p e ψ → ∀ x, ∀ σ ∈ window per' x,
      p (g' x (σ, 0)) ∈ e.source → IsVerticalAt o p g' x σ → twistDet p e g' x σ = 0)
    (hK : ∀ x, ∀ s ∈ countWindow per x, p (g x (s, 0)) ∈ K → ¬ IsVerticalAt o p g x s)
    (hK' : ∀ x, ∀ s ∈ countWindow per' x, p (g' x (s, 0)) ∈ K → ¬ IsVerticalAt o p g' x s)
    {k k' : ℤ} (hk : IsHalfTwistNumberOn o p g per k)
    (hk' : IsHalfTwistNumberOn o p g' per' k') : k = k' := by
  obtain ⟨a, b, ha, hb, rfl⟩ := hk.exists_add_compl K
  obtain ⟨a', b', ha', hb', rfl⟩ := hk'.exists_add_compl K
  rw [ha.eq_zero hK, ha'.eq_zero hK',
    ((hS.isHalfTwistNumberOnOver_iff hg hg' hend' hvert' subset_rfl).1 hb).unique hb']

/-- A standard crossing is not vertical over its square. -/
theorem IsCrossingGermOn.twistDet_ne_zero
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ : ℝ} (h : IsCrossingGermOn o p e ψ ρ g per) {x : Fin N} {s : ℝ} (hs : s ∈ window per x)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| < ρ) (h1 : |q 1| < ρ) (hq : g x (s, 0) = ψ q) :
    twistDet p e g x s ≠ 0 := by
  obtain ⟨σ, a, w, ε, hσ, hw, hε, hev⟩ := h.strip x s hs q h0 h1 hq
  have hε0 : ε ≠ 0 := fun h' => by
    rw [h', abs_zero] at hε
    exact zero_ne_one hε
  have hθ : HasDerivAt (fun r : ℝ => a + w * r) w s := by
    simpa using ((hasDerivAt_id' s).const_mul w).const_add a
  have hσd : DifferentiableAt ℝ σ (a + w * s, 0) := by
    rcases hσ with rfl | rfl
    · exact contDiff_overStrip.differentiable (by simp) _
    · exact contDiff_underStrip.differentiable (by simp) _
  rw [h.chart.twistDet_eq_of_eventually_eq (θ := fun r => a + w * r) hσd
    hθ.differentiableAt hev, hθ.deriv]
  rcases hσ with rfl | rfl
  · rw [planeDet_fderiv_overStrip]
    exact mul_ne_zero (mul_ne_zero hw hε0) (by norm_num)
  · rw [planeDet_fderiv_underStrip]
    exact mul_ne_zero (mul_ne_zero hw hε0) (by norm_num)

end General

/-! ### Standard smoothings of relative band germs -/

variable {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W]
  [ChartedSpace (EuclideanHalfSpace 2) F] {o : Manifold.Orientation I W} {p : W → F} {s : F → W}
  {k : ℕ} {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}

/-- A relative band germ with ends in standard position is not vertical at a parameter whose
point lies over an open square of a fibre chart, if its twist function in this chart does not
vanish at the parameters whose point is a point of the chart over the square. -/
theorem IsRelBandGerm.not_isVerticalAt_of_mem_square {δ : ℝ} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} (hba : IsRelBandGerm I s χ δ b a) (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) (hψ : IsFibreChart o p e ψ) {ρ : ℝ}
    (hne : ∀ x, ∀ σ ∈ window (relPer n m) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < ρ →
      |q 1| < ρ → relGerm b a x (σ, 0) = ψ q → twistDet p e (relGerm b a) x σ ≠ 0)
    {x : Fin (n + m)} {σ : ℝ} (hσ : σ ∈ window (relPer n m) x)
    (hsq : p (relGerm b a x (σ, 0)) ∈ e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ}) :
    ¬ IsVerticalAt o p (relGerm b a) x σ := by
  intro hv
  have hsrc : p (relGerm b a x (σ, 0)) ∈ e.source := (hψ.mem_symm_image_iff.1 hsq).1
  obtain ⟨q, h0, h1, hq⟩ := hψ.exists_eq_of_proj_mem_square
    (hba.isInteriorPoint_relGerm (hba.window_mem_nhds_of_mem_source hps hst hψ hσ hsrc)) hsq
  exact hne x σ hσ q h0 h1 hq (hba.twistDet_eq_zero_of_isVerticalAt hps hst hψ hσ hsrc hv)

/-- **A standard smoothing has the half-twist number of the crossing.**  Let the relative band
germ `(b, a)` with ends in standard position be a standard crossing over the square of half side
`ρ > 5/2` of a fibre chart and the relative band germ `(b', a')` a standard smoothing of it.
Then the two have the same half-twist number: neither is vertical over the closed square of
half side `5/2`, and over its complement they have the same germs. -/
theorem IsSmoothingGermOn.halfTwistNumber_eq (hps : IsSectioned I (𝓡∂ 2) p s)
    (hst : IsStandardEnds s ξ χ) {ρ : ℝ} (hρ : 5 / 2 < ρ)
    {C : Set (EuclideanSpace ℝ (Fin 3))} {n m n' m' : ℕ} {b : Fin n → ℝ × ℝ → W}
    {a : Fin m → ℝ × ℝ → W} {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} {δ δ' : ℝ}
    (hba : IsRelBandGerm I s χ δ b a) (hba' : IsRelBandGerm I s χ δ' b' a')
    (hc : IsCrossingGermOn o p e ψ ρ (relGerm b a) (relPer n m))
    (h : IsSmoothingGermOn p e ψ ρ C (relGerm b a) (relPer n m) (relGerm b' a') (relPer n' m'))
    {h₁ h₂ : ℤ} (hh₁ : IsHalfTwistNumberOn o p (relGerm b a) (relPer n m) h₁)
    (hh₂ : IsHalfTwistNumberOn o p (relGerm b' a') (relPer n' m') h₂) : h₁ = h₂ := by
  have hsub : e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} ⊆
      e.symm '' {v | |v 0| < ρ ∧ |v 1| < ρ} :=
    image_mono fun v hv => ⟨hv.1.trans_lt hρ, hv.2.trans_lt hρ⟩
  refine (h.sameGermsOver.halfTwistNumber_eq hba'.isGermSystem hba.isGermSystem
    (fun _ _ hψ' _ _ => hba.window_mem_nhds_of_mem_source hps hst hψ')
    (fun _ _ hψ' _ _ => hba.twistDet_eq_zero_of_isVerticalAt hps hst hψ')
    (fun x σ hσ hK => ?_) (fun x σ hσ hK => ?_) hh₂ hh₁).symm
  · exact hba'.not_isVerticalAt_of_mem_square hps hst hc.chart h.twist
      (countWindow_subset_window _ x hσ) (hsub hK)
  · exact hba.not_isVerticalAt_of_mem_square hps hst hc.chart
      (fun y τ hτ q h0 h1 hq => hc.twistDet_ne_zero hτ h0 h1 hq)
      (countWindow_subset_window _ x hσ) (hsub hK)

end Skein.RelFibred

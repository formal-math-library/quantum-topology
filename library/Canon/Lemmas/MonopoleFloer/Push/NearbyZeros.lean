/-
Regular zeros of semilinear equations persist.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Canon.Lemmas.MonopoleFloer.Reducible.DetectedZeros
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SpectralFlow.RegularScale.Semilinear.Basic

/-!
# Zeros that persist

Let `T` be a solvable operator and `N t` maps of smooth vectors with extensions to every order that
are smooth in the vector and in the parameter `t`.  A zero of `T + N 0` where the derivative is
injective then belongs to a family of zeros of `T + N t`.  They converge in every order, the
derivatives at them are injective too, and there are no others near by.

## Main definition and results

* `MonopoleFloer.IsSmoothFamilyTerm hT N`: the maps.
* `MonopoleFloer.exists_embed_eq`: points whose image gains an order are smooth.
* `MonopoleFloer.IsSmoothFamilyTerm.exists_zeros`: the family of zeros.
-/

open Set Module Filter Topology UniformSpace Function
open SpectralFlow (SolvableOperator)
open FurtherProofs.InstantonKnot (HasSmoothCore)
open scoped ContDiff

noncomputable section

namespace MonopoleFloer

/-- Injective operators of index zero are invertible. -/
theorem isInvertible_of_injective {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z] {A : X →L[ℝ] Z}
    (hA : A.IsFredholm) (hi : A.toLinearMap.index = 0) (h : Injective A) : A.IsInvertible := by
  have := hA.finite_coker
  rw [LinearMap.index_of_injective (f := A.toLinearMap) h, neg_eq_zero, Int.natCast_eq_zero,
    finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at hi
  exact ⟨.ofBijective A (LinearMap.ker_eq_bot.2 h) hi, rfl⟩

variable {S P : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The maps `N t` of smooth vectors extend to every order from the second on, smoothly in the
vector and in `t`. -/
def IsSmoothFamilyTerm (hT : SolvableOperator T) (N : P → S → S) : Prop :=
  ∀ n, 2 ≤ n → ∃ G : P × Completion S → Completion S, ContDiff ℝ ∞ G ∧
    ∀ t w, G (t, hT.embed n w) = hT.embed n (N t w)

variable {hT : SolvableOperator T}

/-- A point is smooth if its image under the operator has one order more than the point. -/
theorem exists_embed_eq (hc : HasSmoothCore hT) {x : Completion S}
    (h : ∀ n, x ∈ (hT.inclusion ^ n).range → hT.baseMap x ∈ (hT.inclusion ^ (n + 1)).range)
    (m : ℕ) : ∃ w, hT.embed m w = x := by
  obtain ⟨s, rfl⟩ := hc x fun n => by
    induction n with
    | zero => exact ⟨x, rfl⟩
    | succ n ih => exact hT.mem_range_inclusion_pow (n + 1) (h n ih)
  exact ⟨(hT.shiftEquiv ^ m).symm s, by rw [hT.embed_apply, LinearEquiv.apply_symm_apply]⟩

omit [NormedSpace ℝ P] in
/-- The extensions to different orders agree. -/
theorem inclusion_pow_apply {N : P → S → S} {m n : ℕ} {G G' : P × Completion S → Completion S}
    (hG : Continuous G) (hG' : Continuous G') (h : ∀ t w, G (t, hT.embed n w) = hT.embed n (N t w))
    (h' : ∀ t w, G' (t, hT.embed (n + m) w) = hT.embed (n + m) (N t w)) (t : P) (x : Completion S) :
    (hT.inclusion ^ m) (G' (t, x)) = G (t, (hT.inclusion ^ m) x) := by
  induction x using (hT.denseRange_embed (n + m)).induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih w => rw [h', hT.inclusion_pow_embed, hT.inclusion_pow_embed, h]

variable {N : P → S → S} (hN : IsSmoothFamilyTerm hT N)

include hN

/-- **Zeros of a semilinear equation are smooth.** -/
theorem IsSmoothFamilyTerm.exists_embed_eq_of_zero (hc : HasSmoothCore hT)
    {G : P × Completion S → Completion S} (hG : Continuous G)
    (hGN : ∀ t w, G (t, hT.embed 2 w) = hT.embed 2 (N t w)) {t : P} {x : Completion S}
    (hx : hT.baseMap x + hT.inclusion (G (t, x)) = 0) : ∃ w, hT.embed 2 w = x := by
  refine exists_embed_eq hc (fun n ⟨y, hy⟩ => ?_) 2
  obtain ⟨G', hG', h'⟩ := hN (2 + n) (by omega)
  have h1 := inclusion_pow_apply hG hG'.continuous hGN h' t y
  refine ⟨-G' (t, y), ?_⟩
  rw [eq_neg_of_add_eq_zero_left hx, ← hy, map_neg, pow_succ']
  exact congrArg (fun z => -hT.inclusion z) h1

omit hN in
/-- The derivative of a smooth extension along a line. -/
private theorem hasDerivAt_line {G : P × Completion S → Completion S} (hG : ContDiff ℝ ∞ G)
    (t : P) (x v : Completion S) :
    HasDerivAt (fun s : ℝ => G (t, x + s • v)) (fderiv ℝ G (t, x) (0, v)) 0 := by
  simpa [HasLineDerivAt] using
    (hG.differentiable (by simp) (t, x)).hasFDerivAt.hasLineDerivAt (0, v)

/-- The kernel of the derivative at a smooth vector is smooth. -/
private theorem exists_embed_eq_of_ker (hc : HasSmoothCore hT)
    {G : P × Completion S → Completion S} (hG : ContDiff ℝ ∞ G)
    (hGN : ∀ t w, G (t, hT.embed 2 w) = hT.embed 2 (N t w)) {t : P} {z : S} {x : Completion S}
    (hx : hT.baseMap x + hT.inclusion (fderiv ℝ G (t, hT.embed 2 z) (0, x)) = 0) :
    ∃ w, hT.embed 2 w = x := by
  refine exists_embed_eq hc (fun n ⟨y, hy⟩ => ?_) 2
  obtain ⟨G', hG', h'⟩ := hN (2 + n) (by omega)
  have h1 : (hT.inclusion ^ n) (fderiv ℝ G' (t, hT.embed (2 + n) z) (0, y)) =
      fderiv ℝ G (t, hT.embed 2 z) (0, x) := by
    refine ((hT.inclusion ^ n).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_line hG' t _ y)).unique
      ((hasDerivAt_line hG t (hT.embed 2 z) x).congr_of_eventuallyEq (.of_forall fun s => ?_))
    refine (inclusion_pow_apply hG.continuous hG'.continuous hGN h' t _).trans ?_
    rw [map_add, map_smul, hT.inclusion_pow_embed]
    exact congrArg (fun w => G (t, hT.embed 2 z + s • w)) hy
  refine ⟨-fderiv ℝ G' (t, hT.embed (2 + n) z) (0, y), ?_⟩
  rw [eq_neg_of_add_eq_zero_left hx, ← h1, map_neg, pow_succ']
  rfl

/-- **Regular zeros persist.**  A zero of `T + N 0` where the derivative is injective belongs to a
family of zeros of `T + N t`, which converge in every order.  The derivatives at them are injective,
and there are no other zeros near by. -/
theorem IsSmoothFamilyTerm.exists_zeros [CompleteSpace P] (hc : HasSmoothCore hT) {z₀ : S}
    (h0 : T z₀ + N 0 z₀ = 0) {L : S → S}
    (hL : ∀ v, HasDerivAt (fun s : ℝ => hT.embed 2 (N 0 (z₀ + s • v))) (hT.embed 2 (L v)) 0)
    (hi : ∀ v, T v + L v = 0 → v = 0) :
    ∃ z : P → S, (∀ n, Tendsto (fun t => hT.embed n (z t)) (𝓝 0) (𝓝 (hT.embed n z₀))) ∧
      (∀ᶠ t in 𝓝 0, T (z t) + N t (z t) = 0 ∧ ∀ v v', HasDerivAt
        (fun s : ℝ => hT.embed 2 (N t (z t + s • v))) (hT.embed 2 v') 0 → T v + v' = 0 → v = 0) ∧
      ∀ᶠ p in 𝓝 ((0 : P), hT.embed 2 z₀), ∀ w, hT.embed 2 w = p.2 → T w + N p.1 w = 0 →
        w = z p.1 := by
  obtain ⟨G, hG, hGN⟩ := hN 2 le_rfl
  set x₀ := hT.embed 2 z₀
  let F : P × Completion S → Completion S := fun p => hT.baseMap p.2 + hT.inclusion (G p)
  have hF : ContDiff ℝ ∞ F := (hT.baseMap.contDiff.comp contDiff_snd).add
    (hT.inclusion.contDiff.comp hG)
  have hF0 (t : P) (w : S) : F (t, hT.embed 2 w) = hT.embed 1 (T w + N t w) := by
    simp only [F, hGN, hT.baseMap_embed 1, hT.inclusion_embed 1, map_add]
  have hFd (p : P × Completion S) : fderiv ℝ F p ∘L .inr ℝ P (Completion S) =
      hT.baseMap + hT.inclusion ∘L (fderiv ℝ G p ∘L .inr ℝ P (Completion S)) := by
    have h1 := (hT.baseMap.hasFDerivAt.comp p hasFDerivAt_snd).add
      (hT.inclusion.hasFDerivAt.comp p (hG.differentiable (by simp) p).hasFDerivAt)
    rw [show fderiv ℝ F p = _ from h1.fderiv]
    ext v
    simp
  -- the derivative at the given zero is invertible
  have hinv : (fderiv ℝ F (0, x₀) ∘L .inr ℝ P (Completion S)).IsInvertible := by
    have h1 := isFredholm_baseMap_add hT (fderiv ℝ G (0, x₀) ∘L .inr ℝ P (Completion S))
    rw [hFd]
    set A := hT.baseMap + hT.inclusion ∘L (fderiv ℝ G (0, x₀) ∘L .inr ℝ P (Completion S))
    refine isInvertible_of_injective h1.1 h1.2 ((injective_iff_map_eq_zero A).2 fun x hx => ?_)
    obtain ⟨v, rfl⟩ := exists_embed_eq_of_ker hN hc hG hGN (t := 0) (z := z₀) (x := x) hx
    have h3 : fderiv ℝ G (0, x₀) (0, hT.embed 2 v) = hT.embed 2 (L v) :=
      (hasDerivAt_line hG 0 x₀ _).unique ((hL v).congr_of_eventuallyEq (.of_forall fun s => by
        simp only [← hGN, map_add, map_smul, x₀]))
    have h4 : hT.embed 1 (T v + L v) = 0 := by
      rw [map_add, ← hT.baseMap_embed 1, ← hT.inclusion_embed 1, ← h3]
      exact hx
    rw [hi v ((map_eq_zero_iff _ (hT.embed_injective 1)).1 h4), map_zero]
  have hu : F (0, x₀) = 0 := by rw [hF0, h0, map_zero]
  set ψ := hF.contDiffAt.implicitFunction (by simp) hinv
  have hψ : Tendsto ψ (𝓝 0) (𝓝 x₀) :=
    (hF.contDiffAt.hasStrictFDerivAt (by simp)).tendsto_implicitFunctionOfProdDomain hinv
  have hψ0 : ∀ᶠ t in 𝓝 0, F (t, ψ t) = 0 :=
    hu ▸ hF.contDiffAt.eventually_apply_implicitFunction (by simp) hinv
  have hψ1 : ∀ᶠ p in 𝓝 ((0 : P), x₀), F p = 0 → ψ p.1 = p.2 :=
    (hF.contDiffAt.eventually_apply_eq_iff_implicitFunction (by simp) hinv).mono fun p hp h =>
      hp.1 (h.trans hu.symm)
  -- the zeros are smooth
  set z : P → S := fun t => invFun (hT.embed 2) (ψ t)
  have hz : ∀ᶠ t in 𝓝 0, hT.embed 2 (z t) = ψ t := hψ0.mono fun t ht =>
    invFun_eq (hN.exists_embed_eq_of_zero hc hG.continuous hGN ht)
  have hz0 : ∀ᶠ t in 𝓝 0, T (z t) + N t (z t) = 0 := by
    filter_upwards [hz, hψ0] with t h1 h2
    rw [← h1, hF0] at h2
    exact (map_eq_zero_iff _ (hT.embed_injective 1)).1 h2
  refine ⟨z, fun n => ?_, ?_, ?_⟩
  · have h1 : ∀ m, 2 ≤ m → Tendsto (fun t => hT.embed m (z t)) (𝓝 0) (𝓝 (hT.embed m z₀)) :=
        fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => exact hψ.congr' (hz.mono fun t ht => ht.symm)
      | succ m hm ih =>
        obtain ⟨G', hG', h'⟩ := hN m hm
        have h2 {t : P} {w : S} (h : T w + N t w = 0) : hT.embed (m + 1) w =
            -G' (t, hT.embed m w) - hT.shiftConst • hT.embed m w := by
          rw [hT.embed_succ_eq, eq_neg_of_add_eq_zero_left h, map_neg, h']
        rw [h2 h0]
        refine Tendsto.congr' (hz0.mono fun t ht => (h2 ht).symm) (Tendsto.sub ?_ (ih.const_smul _))
        exact ((hG'.continuous.tendsto _).comp (tendsto_id.prodMk_nhds ih)).neg
    have h2 (w : S) : hT.embed n w = (hT.inclusion ^ 2) (hT.embed (n + 2) w) :=
      (hT.inclusion_pow_embed n 2 w).symm
    simp only [h2]
    exact ((hT.inclusion ^ 2).continuous.tendsto _).comp (h1 _ (by omega))
  · obtain ⟨A, hA⟩ := id hinv
    have h1 : Tendsto (fun t => fderiv ℝ F (t, ψ t) ∘L .inr ℝ P (Completion S)) (𝓝 0) (𝓝 A) := by
      rw [hA]
      exact (((hF.continuous_fderiv (by simp)).clm_comp continuous_const).tendsto (0, x₀)).comp
        (tendsto_id.prodMk_nhds hψ)
    filter_upwards [hz0, hz, h1.eventually A.nhds] with t ht0 ht ⟨B, hB⟩
    refine ⟨ht0, fun v v' hv h => ?_⟩
    have h2 : fderiv ℝ G (t, ψ t) (0, hT.embed 2 v) = hT.embed 2 v' :=
      (hasDerivAt_line hG t (ψ t) _).unique (hv.congr_of_eventuallyEq (.of_forall fun s => by
        simp only [← hGN, map_add, map_smul, ht]))
    have h3 : B (hT.embed 2 v) = 0 := by
      refine (DFunLike.congr_fun (hB.trans (hFd (t, ψ t))) (hT.embed 2 v)).trans ?_
      refine (congrArg (fun x => hT.baseMap (hT.embed 2 v) + hT.inclusion x) h2).trans ?_
      rw [hT.baseMap_embed 1, hT.inclusion_embed 1, ← map_add, h, map_zero]
    exact (map_eq_zero_iff _ (hT.embed_injective 2)).1 (B.map_eq_zero_iff.1 h3)
  · filter_upwards [hψ1] with p hp w hw h
    have h1 : F p = 0 := by
      have h2 := hF0 p.1 w
      rwa [h, map_zero, hw] at h2
    exact (leftInverse_invFun (hT.embed_injective 2) w).symm.trans (by rw [hw, ← hp h1])

end MonopoleFloer

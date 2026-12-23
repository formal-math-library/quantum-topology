/-
Regular linear equations on a union of punctured surfaces.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.TermBound
import Canon.Lemmas.FloerApplications.Taubes.Gluing.NearEnds
import Canon.Lemmas.FloerApplications.Taubes.Systems.SlowEnds
import Canon.Lemmas.FloerApplications.Taubes.Systems.SumOperators
import Canon.Lemmas.SeibergWitten.VortexSurface.DeformedOperators

/-!
# Regular equations on a union

A linear equation on a union of punctured surfaces is uniquely solvable if its parts are, where one
of them has a further equation.

## Main results

* `FarFloer.Taubes.squareForm_conj`: the equation that is given by a weight.
* `FarFloer.Taubes.bijective_of_isRegularTerm`: one surface.
* `FarFloer.Taubes.exists_isRegular_onSum`: **the union.**
-/

universe u

open Complex EmbeddedContact Filter Function Manifold MeasureTheory Set
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

section One

variable {M : Type u} {v : Parametrisation M} [CompactSpace v.Domain] [T2Space v.Domain]
  [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {Y : v.Domain → ℂ}
  {hY : IsSurfaceField v σ l Y} {θ : v.Domain → ℂ} {B : v.Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}

/-- The equation that is given by a weight. -/
theorem squareForm_conj (hθ : Continuous θ) (hθ' : tsupport θ ⊆ v.interior) (K : SobolevField hY) :
    squareForm hY (fun z => conj (θ z)) K =
      ∫ z : surface v, (θ z * (weakJet hY K z).1).re ∂(surfaceMetric hY).volume := by
  have h1 : MemLp (fun z : surface v => conj (θ z)) 2 (surfaceMetric hY).volume :=
    (memLp_of_tsupport_subset hY hθ hθ' 2).star
  have h2 : squareVector hY (fun z => conj (θ z)) = h1.toLp _ := dif_pos h1
  refine (L2.inner_def _ _).trans (integral_congr_ae ?_)
  rw [h2]
  filter_upwards [h1.coeFn_toLp] with z h3
  rw [h3, Complex.inner, conj_conj, mul_comm]
  rfl

/-- A regular equation with its further equation. -/
theorem bijective_of_isRegularTerm (h : IsRegularTerm hY θ B) (hB : IsBoundedTerm v B)
    (hθ : Continuous θ) (hθ' : tsupport θ ⊆ v.interior) :
    Bijective fun K => (termOperator hY hB K, squareForm hY (fun z => conj (θ z)) K) := by
  refine (bijective_iff_existsUnique _).2 fun ⟨g, c⟩ => ?_
  refine (existsUnique_congr fun K => ?_).1 (h g c)
  rw [Prod.mk.injEq, termOperator_eq_iff, squareForm_conj hθ hθ']

end One

section Union

variable {M : Type u} {n : ℕ} {u : Fin n → Parametrisation M} [∀ k, CompactSpace (u k).Domain]
  [∀ k, T2Space (u k).Domain] [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain]
  {σ : (k : Fin n) → (u k).Domain → ℤˣ} {l : (k : Fin n) → (u k).Domain → ℤ}
  {X : (k : Fin n) → (u k).Domain → ℂ} {B : (k : Fin n) → (u k).Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
  {A : (k : Fin n) → (u k).Domain → ℝ → ℂ →L[ℝ] ℂ}

omit [∀ k, CompactSpace (u k).Domain] [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain] in
/-- Bounded equations on the parts. -/
theorem isBoundedTerm_onSum (hB : ∀ k, IsBoundedTerm (u k) (B k)) :
    IsBoundedTerm (sumCurve (.refl _) u) (onSum (.refl _) B) := by
  choose C hC using fun k => (hB k).exists_norm_le
  obtain ⟨D, hD⟩ := (finite_range C).bddAbove
  rw [mem_upperBounds, forall_mem_range] at hD
  exact ⟨SeibergWitten.VortexSurface.continuousOn_onSum fun k => (hB k).continuousOn, D,
    fun ⟨k, z⟩ hz => (hC k z (toSum_mem_interior.1 hz)).trans (hD k)⟩

omit [∀ k, CompactSpace (u k).Domain] [∀ k, T2Space (u k).Domain]
  [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain] in
/-- The limits of equations on the parts. -/
theorem hasEndLoops_onSum (h : ∀ k, HasEndLoops (σ k) (l k) (A k) (B k)) :
    HasEndLoops (v := sumCurve (.refl _) u) (onSum (.refl _) σ) (onSum (.refl _) l)
      (onSum (.refl _) A) (onSum (.refl _) B) := by
  rintro ⟨k, p⟩ hp ε hε
  change ∀ᶠ z in 𝓝[≠] toSum (.refl _) u k p, _
  rw [nhdsNE_toSum, eventually_map]
  filter_upwards [h k p (toSum_mem_punctures.1 hp) ε hε] with z hz q
  refine Eq.trans_le ?_ (hz q)
  exact congrArg₂ (fun (a b : ℂ) => ‖a * B k z q + A k p b.im q.1‖)
    (endTurn_sumCurve (e := .refl _) k p z (σ k p) (l k p))
    (endCoordinate_sumCurve (e := .refl _) k p z (σ k p))

omit [∀ k, CompactSpace (u k).Domain] [∀ k, IsManifold 𝓘(ℂ) ω (u k).Domain] in
/-- Slow changes of the equations on the parts. -/
theorem isSlowChange_onSum {A : (k : Fin n) → (u k).Domain → ℝ → ℝ → ℂ →L[ℝ] ℂ} {N R : ℝ}
    {φ : ℝ → ℝ}
    {B' : (k : Fin n) → (u k).Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    {D : (k : Fin n) → ℝ → (u k).Domain → ℂ × ℂ × ℂ →L[ℝ] ℂ}
    (h : ∀ k, IsSlowChange (σ k) (l k) (A k) N φ R (B k) (B' k) (D k)) :
    IsSlowChange (v := sumCurve (.refl _) u) (onSum (.refl _) σ) (onSum (.refl _) l)
      (onSum (.refl _) A) N φ R (onSum (.refl _) B) (onSum (.refl _) B')
        fun x => onSum (.refl _) fun k => D k x where
  exists_forall_norm_sub_le ε hε := by
    choose δ hδ h1 using fun k => (h k).exists_forall_norm_sub_le ε hε
    obtain ⟨δ₀, h2, h3⟩ : ∃ δ₀ : ℝ, (∀ k, δ₀ ≤ δ k) ∧ 0 < δ₀ :=
      ((eventually_all.2 fun k => Filter.mem_of_superset (Ioc_mem_nhdsGT (hδ k)) fun c hc =>
        hc.2).and self_mem_nhdsWithin).exists
    exact ⟨δ₀, h3, fun x hx y hy hxy ⟨k, z⟩ hz =>
      h1 k x hx y hy (hxy.trans_le (h2 k)) z (toSum_mem_interior.1 hz)⟩
  isBoundedTerm x hx := isBoundedTerm_onSum fun k => (h k).isBoundedTerm x hx
  norm_le := fun x ⟨k, z⟩ P hx hz => (h k).norm_le x z P hx (toSum_mem_interior.1 hz)
  hasEndLoops x hx := hasEndLoops_onSum fun k => (h k).hasEndLoops x hx
  one_eq := fun ⟨k, z⟩ hz => (h k).one_eq z (toSum_mem_interior.1 hz)
  zero_eq := fun ⟨k, z⟩ hz h1 => (h k).zero_eq z (toSum_mem_interior.1 hz) fun p hp hzp => by
    have h2 := h1 (toSum (.refl _) u k p) (toSum_mem_punctures.2 hp) (toSum_mem_source.2 hzp)
    refine Eq.trans_le ?_ h2
    exact congrArg (fun x : ℂ => (σ k p : ℤ) * x.re)
      (endCoordinate_sumCurve (e := .refl _) k p z (σ k p)).symm
  mul_zero_eq := by
    rintro ⟨k, p⟩ _ q hp hz ⟨z, hzp, rfl⟩ hR
    have h1 : endCoordinate (sumCurve (.refl _) u) ⟨k, p⟩ (σ k p) ⟨k, z⟩ =
        endCoordinate (u k) p (σ k p) z := endCoordinate_sumCurve k p z (σ k p)
    have h2 : endTurn (sumCurve (.refl _) u) ⟨k, p⟩ (σ k p) (l k p) ⟨k, z⟩ =
        endTurn (u k) p (σ k p) (l k p) z := endTurn_sumCurve k p z (σ k p) (l k p)
    have h3 := (h k).mul_zero_eq p z q (toSum_mem_punctures.1 hp) (toSum_mem_interior.1 hz) hzp
      (hR.trans_eq (congrArg (fun x : ℂ => (σ k p : ℤ) * x.re) h1))
    rw [← h1, ← h2] at h3
    exact h3

variable [CompactSpace (sumCurve (.refl _) u).Domain] [T2Space (sumCurve (.refl _) u).Domain]
  [IsManifold 𝓘(ℂ) ω (sumCurve (.refl _) u).Domain]

/-- **Equations on a union** are uniquely solvable if those on the parts are, one of them with a
further equation. -/
theorem exists_isRegular_onSum (hX : ∀ k, IsSurfaceField (u k) (σ k) (l k) (X k))
    (hX' : IsSurfaceField (sumCurve (.refl _) u) (onSum (.refl _) σ) (onSum (.refl _) l)
      (onSum (.refl _) X)) (hB : ∀ k, IsBoundedTerm (u k) (B k))
    (hP : ∀ k, ∀ z ∈ (u k).interior, ∀ P, ‖B k z (0, P)‖ ≤ 1 / 4 * ‖P‖)
    (hA : ∀ k, ∀ p ∈ (u k).punctures,
      Ends.IsSymmetricLoop (A k p) ∧ IsNondegeneratePotential (A k p))
    (hE : ∀ k, HasEndLoops (σ k) (l k) (A k) (B k)) {k₀ : Fin n} {θ : (u k₀).Domain → ℂ}
    (hθ : Continuous θ) (hθ' : tsupport θ ⊆ (u k₀).interior) (h0 : IsRegularTerm (hX k₀) θ (B k₀))
    (h1 : ∀ k ≠ k₀, Bijective (termOperator (hX k) (hB k))) {f : (k : Fin n) → (u k).Domain → ℂ}
    (hf : f k₀ = fun z => conj (θ z)) (hf' : ∀ k ≠ k₀, f k = 0) :
    ∃ κ, SurfaceSystem.IsRegular ⟨onSum (.refl _) B, onSum (.refl _) A, 0, 1, Fin.elim0,
      fun _ => onSum (.refl _) f⟩ hX' κ := by
  have hB' := isBoundedTerm_onSum hB
  set S : SurfaceSystem (sumCurve (.refl _) u) := ⟨onSum (.refl _) B, onSum (.refl _) A, 0, 1,
    Fin.elim0, fun _ => onSum (.refl _) f⟩ with hS
  have hfk (k : Fin n) : Continuous (f k) ∧ ∀ p ∈ (u k).punctures, f k =ᶠ[𝓝 p] 0 := by
    obtain rfl | hk := eq_or_ne k k₀
    · rw [hf]
      refine ⟨continuous_conj.comp hθ, fun p hp => ?_⟩
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hθ' h hp] with z hz
      rw [hz, Pi.zero_apply, map_zero]
    · rw [hf' k hk]
      exact ⟨continuous_zero, fun _ _ => .rfl⟩
  have hfm : MemLp (fun z : surface (sumCurve (.refl _) u) => onSum (.refl _) f z.1) 2
      (surfaceMetric hX').volume := by
    refine memLp_of_tsupport_subset hX' (continuous_iff_continuousAt.2 fun ⟨k, z⟩ => ?_)
      (fun ⟨k, z⟩ hz hp => notMem_tsupport_iff_eventuallyEq.2 ?_ hz) 2
    · have h1 : ContinuousAt (onSum (.refl _) f ∘ toSum (.refl _) u k) z := (hfk k).1.continuousAt
      exact isOpenEmbedding_toSum.continuousAt_iff.1 h1
    · change ∀ᶠ z in 𝓝 (toSum (.refl _) u k z), _
      rw [← isOpenEmbedding_toSum.map_nhds_eq, eventually_map]
      exact (hfk k).2 z (toSum_mem_punctures.1 hp)
  obtain ⟨a, b, h2, h3⟩ := exists_sumEquiv hX hX'
  obtain ⟨-, h4⟩ := h2 f hfm
  have h5 := bijective_of_isRegularTerm h0 (hB k₀) hθ hθ'
  rw [← hf] at h5
  have hS (x) : S.operator hX' hB' x = (termOperator hX' hB' x.1,
      fun _ => ∑ k, squareForm (hX k) (f k) (a x.1 k)) := by
    refine (borderedBy_apply _ _ _ _ x).trans (Prod.ext ?_ (funext fun j => ?_))
    · simp
    · rw [← h4, Matrix.zero_mulVec, add_zero]
  have h6 : Bijective (S.operator hX' hB') := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun ⟨g, y⟩ => ?_⟩
    · obtain ⟨K, y⟩ := x
      have k1 := (hS (K, y)).symm.trans hx
      have k2 : termOperator hX' hB' K = 0 := congrArg Prod.fst k1
      have k3 : ∑ k, squareForm (hX k) (f k) (a K k) = 0 := congrFun (congrArg Prod.snd k1) 0
      have k4 (k : Fin n) : termOperator (hX k) (hB k) (a K k) = 0 := by
        rw [← congrFun (h3 hB' hB K) k, k2, map_zero]
        rfl
      have k5 (k : Fin n) (hk : k ≠ k₀) : a K k = 0 :=
        (h1 k hk).1 ((k4 k).trans (map_zero _).symm)
      rw [Finset.sum_eq_single k₀ (fun k _ hk => by rw [k5 k hk, map_zero]) (by simp)] at k3
      have k6 : a K = 0 := funext fun k => by
        obtain rfl | hk := eq_or_ne k k₀
        · exact h5.1 (Prod.ext ((k4 k).trans (map_zero _).symm) (k3.trans (map_zero _).symm))
        · exact k5 k hk
      exact Prod.ext (a.injective (k6.trans (map_zero a).symm)) (Subsingleton.elim _ _)
    · have k1 (k : Fin n) : ∃ K, termOperator (hX k) (hB k) K = b g k ∧
          squareForm (hX k) (f k) K = if k = k₀ then y 0 else 0 := by
        obtain rfl | hk := eq_or_ne k k₀
        · obtain ⟨K, hK⟩ := h5.2 (b g k, y 0)
          exact ⟨K, congrArg Prod.fst hK, (congrArg Prod.snd hK).trans (if_pos rfl).symm⟩
        · obtain ⟨K, hK⟩ := (h1 k hk).2 (b g k)
          have k2 : squareVector (hX k) 0 = 0 := by
            rw [squareVector]
            split_ifs with h
            exacts [MemLp.toLp_zero h, rfl]
          refine ⟨K, hK, ?_⟩
          rw [hf' k hk, if_neg hk, squareForm, k2, map_zero, ContinuousLinearMap.zero_comp]
          rfl
      choose K hK hK' using k1
      refine ⟨(a.symm K, 0), (hS _).trans (Prod.ext (b.injective ?_) (funext fun j => ?_))⟩
      · rw [h3 hB' hB, a.apply_symm_apply]
        exact funext hK
      · simp only [a.apply_symm_apply, hK', Finset.sum_ite_eq', Finset.mem_univ, if_true]
        rw [Subsingleton.elim j 0]
  have h6 : (S.operator hX' hB').IsInvertible :=
    ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h6.1) (LinearMap.range_eq_top.2 h6.2), rfl⟩
  have h7 : 0 < ‖(S.operator hX' hB').inverse‖ + 1 := by positivity
  exact ⟨(‖(S.operator hX' hB').inverse‖ + 1)⁻¹,
    { isBoundedTerm := hB'
      norm_le := fun ⟨k, z⟩ P hz => hP k z (toSum_mem_interior.1 hz) P
      isSymmetricLoop := fun ⟨k, p⟩ hp => (hA k p (toSum_mem_punctures.1 hp)).1
      isNondegeneratePotential := fun ⟨k, p⟩ hp => (hA k p (toSum_mem_punctures.1 hp)).2
      hasEndLoops := hasEndLoops_onSum hE
      even := ⟨0, rfl⟩
      isInvertible := h6
      pos := inv_pos.2 h7
      le_norm := fun x => by
        rw [inv_mul_le_iff₀ h7]
        have h8 := (S.operator hX' hB').inverse.le_opNorm (S.operator hX' hB' x)
        rw [h6.inverse_apply_self] at h8
        exact h8.trans (by gcongr; linarith) }⟩

end Union

end FarFloer.Taubes

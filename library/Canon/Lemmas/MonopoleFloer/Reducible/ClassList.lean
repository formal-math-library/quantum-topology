/-
The list of the reducible critical classes.
-/
import Canon.Lemmas.MonopoleFloer.Push.GaugeLimits
import Canon.Lemmas.MonopoleFloer.Reducible.Eigenbasis
import Canon.Lemmas.MonopoleFloer.Reducible.FiniteClasses
import Canon.Lemmas.MonopoleFloer.Reducible.SpinorPlane

/-!
# The reducible critical classes

If all critical points are non-degenerate, those on the boundary of the blow-up lie over finitely
many connections up to gauge.  Above each of them they are listed by the integers, in the order of
their rates.

## Main results

* `MonopoleFloer.exists_forall_isCriticalPoint`: the critical points above one connection.
* `MonopoleFloer.exists_reducibleClasses`: the critical classes.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory Filter
open FurtherProofs.MonopoleKnot hiding clifford
open SeibergWitten (direction spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c)

include hu hu0 hq hc

/-- **The critical points above one connection** are listed by the integers in the order of their
rates, up to gauge transformations. -/
theorem exists_forall_isCriticalPoint {a : Y → Fin 3 → ℝ} (ha : IsReducibleZero he u q a) :
    ∃ φ : ℤ → Y → ℍ[ℝ], (∀ k, IsCriticalPoint he u q ⟨a, 0, φ k⟩) ∧
      StrictMono (fun k => rate he u q ⟨a, 0, φ k⟩) ∧
      Tendsto (fun k => rate he u q ⟨a, 0, φ k⟩) atTop atTop ∧
      Tendsto (fun k => rate he u q ⟨a, 0, φ k⟩) atBot atBot ∧
      ∀ ψ, IsCriticalPoint he u q ⟨a, 0, ψ⟩ →
        ∃ k, AreGaugeEquivalent he u ⟨a, 0, φ k⟩ ⟨a, 0, ψ⟩ := by
  obtain ⟨φ, μ, h1, h2, h3, h4, h5, h6, h7⟩ := exists_eigenbasis hu hu0 hq ha.1
  have hφ (k : ℤ) : ∫ y, ‖φ k y‖ ^ 2 ∂frameVolume e = 1 := by
    simpa only [if_true, real_inner_self_eq_norm_sq] using h5 k k
  have h8 (k : ℤ) := isCriticalPoint_reducible ha.1 (h4 k).1 ha.2 (hφ k) (h4 k).2
  have h9 (k : ℤ) := ((isNondegenerate_reducible_iff hu hu0 hq (h8 k).1).1 (hc _ (h8 k).1)).2.2
  have hI (k : ℤ) := contMDiff_spinorSMul (contMDiff_direction he u hu hu0)
    (contMDiff_const (c := Complex.I)) (h4 k).1
  have hμ : (fun k => rate he u q ⟨a, 0, φ k⟩) = μ := funext fun k => (h8 k).2
  refine ⟨φ, fun k => (h8 k).1, ?_, hμ ▸ h2, hμ ▸ h3, fun ψ hψ => ?_⟩
  · refine hμ ▸ h1.strictMono_of_injective fun j k hjk => not_not.1 fun hne => ?_
    obtain ⟨z, hz⟩ := h9 j (φ k) (h4 k).1 (by rw [(h8 j).2, hjk]; exact (h4 k).2)
    have h10 := h5 k k
    rw [if_pos rfl] at h10
    refine one_ne_zero (h10.symm.trans ?_)
    have hint {χ : Y → ℍ[ℝ]} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ) (r : ℝ) :
        Integrable (fun y => r * ⟪χ y, φ k y⟫) (frameVolume e) :=
      (integrable_frameVolume he (hχ.continuous.inner (h4 k).1.continuous)).const_mul r
    have h11 (y : Y) : ⟪φ k y, φ k y⟫ = z.re * ⟪φ j y, φ k y⟫ +
        z.im * ⟪spinorSMul (direction he u y) Complex.I (φ j y), φ k y⟫ := by
      rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, ← spinorSMul_re_add_im]
      exact congrArg (⟪·, φ k y⟫) (congrFun hz y)
    simp only [h11]
    rw [integral_add (hint (h4 j).1 _) (hint (hI j) _), integral_const_mul, integral_const_mul, h5,
      h6, if_neg hne, mul_zero, mul_zero, add_zero]
  · obtain ⟨k, hk⟩ : ∃ k, μ k = rate he u q ⟨a, 0, ψ⟩ := by
      by_contra! hne
      refine spinor_ne_zero hψ.1 (h7 ψ hψ.1.1.2 fun k => ⟨?_, ?_⟩)
      · exact integral_inner_eq_zero_of_ne hu hu0 hq ha.1 (h4 k).1 hψ.1.1.2 (hne k) (h4 k).2
          hψ.reducibleDirac_eq
      · refine integral_inner_eq_zero_of_ne hu hu0 hq ha.1 (hI k) hψ.1.1.2 (hne k) ?_
          hψ.reducibleDirac_eq
        rw [reducibleDirac_spinorSMul hu hu0 hq ha.1 (h4 k).1, (h4 k).2]
        exact funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _
    obtain ⟨z, rfl⟩ := h9 k ψ hψ.1.1.2 (by rw [(h8 k).2, hk]; exact hψ.reducibleDirac_eq)
    have h10 : ‖z‖ = 1 := by
      have h11 : ∫ y, ‖spinorSMul (direction he u y) z (φ k y)‖ ^ 2 ∂frameVolume e = 1 := hψ.1.2.2
      simp only [SeibergWitten.Cylinder.norm_spinorSMul_eq
        (SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 _)), mul_pow, integral_const_mul, hφ,
        mul_one] at h11
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 h11
    exact ⟨k, fun _ => z, const_mem_gaugeGroup h10, BlownUp.ext (funext fun y => funext fun k => by
      simp [BlownUp.gauge, gaugeField, FrameHodge.frameDeriv_constant]) rfl rfl⟩

/-- **The reducible critical classes** lie over a finite set `Z` of connections, no two of which are
gauge equivalent.  Above the connection `a` they are the classes `s a k` of the spinors `φ a k`, in
the order of their rates. -/
theorem exists_reducibleClasses : ∃ (Z : Set (Y → Fin 3 → ℝ)) (φ : Z → ℤ → Y → ℍ[ℝ])
    (s : Z → ℤ → CriticalClass he u q), Z.Finite ∧
      (∀ a : Z, (∀ k, (s a k).IsRepresentedBy he u q ⟨a, 0, φ a k⟩) ∧
        StrictMono (fun k => rate he u q ⟨a, 0, φ a k⟩) ∧
        Tendsto (fun k => rate he u q ⟨a, 0, φ a k⟩) atTop atTop ∧
        Tendsto (fun k => rate he u q ⟨a, 0, φ a k⟩) atBot atBot ∧
        ∀ ψ, IsCriticalPoint he u q ⟨a, 0, ψ⟩ → ∃ k, (s a k).IsRepresentedBy he u q ⟨a, 0, ψ⟩) ∧
      (∀ x c, CriticalClass.IsRepresentedBy he u q x c → c.radius = 0 → ∃ a k, x = s a k) ∧
      ∀ a b k l c c', (s a k).IsRepresentedBy he u q c → (s b l).IsRepresentedBy he u q c' →
        c.form = c'.form → a = b := by
  obtain ⟨S, hS⟩ := (isMorse_of_isNondegenerate hu hu0 hq hc).exists_isStationarySystem hu hu0 hq
  have hZ (a : {a | ((a, 0) : Field Y) ∈ S}) : IsReducibleZero he u q a :=
    ⟨(hS.isStationary _ a.2).smooth.1, (hS.isStationary _ a.2).gradient_eq_zero⟩
  choose φ hφ h1 h2 h3 h4 using fun a => exists_forall_isCriticalPoint hu hu0 hq hc (hZ a)
  let s (a : {a | ((a, 0) : Field Y) ∈ S}) (k : ℤ) : CriticalClass he u q := Quot.mk _ ⟨_, hφ a k⟩
  have hs (a : {a | ((a, 0) : Field Y) ∈ S}) (k : ℤ) : (s a k).IsRepresentedBy he u q
      ⟨a, 0, φ a k⟩ := ⟨hφ a k, rfl⟩
  have h5 {c : BlownUp Y} (h : c.radius = 0) : c.blowDown = (c.form, 0) :=
    Prod.ext rfl (by rw [BlownUp.blowDown, h, zero_smul])
  have h6 (a : {a | ((a, 0) : Field Y) ∈ S}) (ψ : Y → ℍ[ℝ])
      (hψ : IsCriticalPoint he u q ⟨a, 0, ψ⟩) :
      ∃ k, (s a k).IsRepresentedBy he u q ⟨a, 0, ψ⟩ := by
    obtain ⟨k, g, hg, hk⟩ := h4 a ψ hψ
    exact ⟨k, hk ▸ (hs a k).gauge hu hu0 hq hg⟩
  refine ⟨{a | ((a, 0) : Field Y) ∈ S}, φ, s, hS.finite.preimage (Prod.mk_left_injective 0).injOn,
    fun a => ⟨hs a, h1 a, h2 a, h3 a, h6 a⟩, fun x c hx hr => ?_, fun a b k l c c' hc hc' h => ?_⟩
  · obtain ⟨y, ⟨hy, g, hg, hgy⟩, -⟩ :=
      hS.existsUnique _ (mem_univ _) (isStationary_blowDown hu hu0 hq hx.1)
    have h7 := hx.gauge hu hu0 hq hg
    rw [← blowDown_gauge, h5 (c := c.gauge he u g) hr] at hgy
    obtain ⟨a, r, ψ⟩ := c
    obtain rfl : r = 0 := hr
    subst hgy
    obtain ⟨k, hk⟩ := h6 ⟨_, hy⟩ _ h7.1
    exact ⟨_, k, h7.unique hk⟩
  · have h7 {a k c} (hc : (s a k).IsRepresentedBy he u q c) :
        c.radius = 0 ∧ ∃ g ∈ gaugeGroup Y, gaugeField he u g c.blowDown = (a.1, 0) := by
      obtain ⟨g, hg, h⟩ := hc.areGaugeEquivalent hu0 (hs a k)
      have h8 : 0 = c.radius := congrArg BlownUp.radius h
      exact ⟨h8.symm, g, hg, by rw [← blowDown_gauge, ← h, h5 rfl]⟩
    obtain ⟨h8, h9⟩ := h7 hc
    obtain ⟨h10, h11⟩ := h7 hc'
    rw [h5 h10, ← h, ← h5 h8] at h11
    exact Subtype.ext (congrArg Prod.fst ((hS.existsUnique _ (mem_univ _)
      (isStationary_blowDown hu hu0 hq hc.1)).unique ⟨a.2, h9⟩ ⟨b.2, h11⟩))

end MonopoleFloer

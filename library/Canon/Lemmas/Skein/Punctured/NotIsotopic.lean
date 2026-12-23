/-
Systems of curves of the once-punctured torus up to homeomorphisms homotopic to the identity.
-/
import Canon.Lemmas.Skein.Punctured.Character
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# Lifted curves up to homeomorphisms homotopic to the identity

A curve of the once-punctured torus covered by a lifted curve which does not close up in the
plane is not contractible.  A homeomorphism of the once-punctured torus which is homotopic to
the identity and carries one system of curves to another matches the curves in such a way that
the same integer vectors are orthogonal to the periods of matched curves.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

/-- A curve covered by a lifted simple closed curve which does not close up in the plane is not
contractible. -/
theorem not_isContractibleCurve_of_period_ne_zero {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ}
    (hc : IsPLoop c w) (hw : w ≠ 0) :
    ¬ Surface.IsContractibleCurve (range fun s => proj (c s)) := by
  intro h
  have h1 := (hasClosedLifts_pchar_iff hc w).1 (h.hasClosedLifts (pchar w))
  obtain ⟨h2, h3⟩ := mul_self_add_mul_self_eq_zero.1 h1
  exact hw (Prod.ext h2 h3)

/-- The point of the punctured torus under a lifted curve is a periodic function of the
parameter. -/
theorem IsPLoop.periodic_proj {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    Function.Periodic (fun s => proj (c s)) 1 := by
  intro s
  change proj (c (s + 1)) = proj (c s)
  rw [proj_eq_proj_iff (hc.2.2.2.1 _) (hc.2.2.2.1 _), hc.2.1, add_sub_cancel_left]
  exact ⟨w, rfl⟩

/-- The point of the punctured torus under a lifted curve is a continuous function of the
parameter. -/
theorem IsPLoop.continuous_proj {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    Continuous fun s => proj (c s) :=
  (contMDiff_proj_comp hc.1.contMDiff hc.2.2.2.1).continuous

/-- The curve of the punctured torus covered by a lifted curve is connected. -/
theorem IsPLoop.isConnected_range_proj {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    IsConnected (range fun s => proj (c s)) :=
  isConnected_range hc.continuous_proj

/-- The curve of the punctured torus covered by a lifted curve is closed: it is the image of
one period. -/
theorem IsPLoop.isClosed_range_proj {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) :
    IsClosed (range fun s => proj (c s)) := by
  rw [← hc.periodic_proj.image_Icc one_pos 0]
  exact (isCompact_Icc.image hc.continuous_proj).isClosed

/-- The curves of the punctured torus covered by the curves of a system of lifted curves are
pairwise disjoint. -/
theorem IsPMulti.pairwise_disjoint_range_proj {n : ℕ} {γ : Fin n → ℝ → ℝ × ℝ}
    (hγ : IsPMulti γ) :
    Pairwise (Function.onFun Disjoint fun i => range fun s => proj (γ i s)) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_left]
  rintro _ ⟨s, rfl⟩ ⟨s', hs'⟩
  obtain ⟨wi, hwi⟩ := hγ.1 i
  obtain ⟨wj, hwj⟩ := hγ.1 j
  exact hij (hγ.2 i j s s' ((proj_eq_proj_iff (hwi.2.2.2.1 s) (hwj.2.2.2.1 s')).1 hs'.symm))

/-- **Homeomorphisms homotopic to the identity preserve the periods up to proportionality.**
If a homeomorphism of the once-punctured torus which is homotopic to the identity carries the
set covered by one system of lifted curves to the set covered by another, there is a bijection
between the curves of the two systems such that the same integer vectors are orthogonal to the
periods of matched curves. -/
theorem exists_equiv_of_homotopic_id {n n' : ℕ} {γ : Fin n → ℝ → ℝ × ℝ}
    {γ' : Fin n' → ℝ → ℝ × ℝ} {w : Fin n → ℤ × ℤ} {w' : Fin n' → ℤ × ℤ} (hγ : IsPMulti γ)
    (hγ' : IsPMulti γ') (hw : ∀ i, IsPLoop (γ i) (w i)) (hw' : ∀ i, IsPLoop (γ' i) (w' i))
    (φ : Surface.puncturedTorus ≃ₜ Surface.puncturedTorus)
    (hφ : (φ : C(Surface.puncturedTorus, Surface.puncturedTorus)).Homotopic
      (ContinuousMap.id Surface.puncturedTorus))
    (h : φ '' pSet γ = pSet γ') :
    ∃ σ : Fin n ≃ Fin n', ∀ (i : Fin n) (v : ℤ × ℤ),
      v.1 * (w i).1 + v.2 * (w i).2 = 0 ↔ v.1 * (w' (σ i)).1 + v.2 * (w' (σ i)).2 = 0 := by
  have hsymm : (φ.symm : C(Surface.puncturedTorus, Surface.puncturedTorus)).Homotopic
      (ContinuousMap.id Surface.puncturedTorus) := by
    have h1 := (ContinuousMap.Homotopic.refl
      (φ.symm : C(Surface.puncturedTorus, Surface.puncturedTorus))).comp hφ
    rw [Homeomorph.symm_comp_toContinuousMap, ContinuousMap.comp_id] at h1
    exact h1.symm
  obtain ⟨σ, hσ⟩ := exists_equiv_image_eq_of_image_iUnion
    (K := fun i => range fun s => proj (γ i s)) (K' := fun i => range fun s => proj (γ' i s))
    (fun i => (hw i).isConnected_range_proj) (fun i => (hw i).isClosed_range_proj)
    hγ.pairwise_disjoint_range_proj (fun i => (hw' i).isConnected_range_proj)
    (fun i => (hw' i).isClosed_range_proj) hγ'.pairwise_disjoint_range_proj φ h
  refine ⟨σ, fun i v => ?_⟩
  rw [← hasClosedLifts_pchar_iff (hw i) v, ← hasClosedLifts_pchar_iff (hw' (σ i)) v, ← hσ i]
  constructor
  · intro h1
    refine Surface.HasClosedLifts.of_image_of_homotopic hsymm ?_
    have h2 : (φ.symm : C(Surface.puncturedTorus, Surface.puncturedTorus)) ''
        (φ '' range fun s => proj (γ i s)) = range fun s => proj (γ i s) :=
      φ.symm_image_image _
    rwa [h2]
  · intro h1
    exact Surface.HasClosedLifts.of_image_of_homotopic hφ h1

end Skein.Punctured

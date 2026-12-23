import Canon.Other.Proofs.Lemmas.Manifold.InverseOn
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension

/-!
# Meridians off a closed set that meets the curve in finitely many points

A meridian is homologous, off the set, to the unit circle of a copy of space on the same axis that
misses a given closed set which meets the set in finitely many points only.

## Main results

* `Canon.IsMeridianLoop.exists_chart_off`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {K C : Set M} {a : ℝ → M} {D : Set ℝ}

/-- A meridian is homologous off `K` to the circle of a copy of space on the same curve that
misses a closed set meeting `K` in finitely many points. -/
theorem IsMeridianLoop.exists_chart_off {γ : C(Circle, ↥Kᶜ)} (hγ : IsMeridianLoop o K a D γ)
    (hC : IsClosed C) (hfin : (C ∩ K).Finite) :
    ∃ (γ' : C(Circle, ↥Kᶜ)) (φ : E3 → M) (s : ℝ → ℝ), IsMeridianChart o K a φ s ∧
      (∀ z, s z ∈ D) ∧ (∀ x, φ x ∉ C) ∧
      (∀ w : Circle, (γ' w : M) = φ !₂[(w : ℂ).re, (w : ℂ).im, 0]) ∧
      loopHomologyClass γ' = loopHomologyClass γ := by
  obtain ⟨φ, hl, hi, ho, hK, ⟨s, hs, hsc, hsa⟩, hw⟩ := hγ
  have hax : Injective fun z : ℝ ↦ φ !₂[0, 0, z] := fun z z' e ↦ by
    simpa using congrArg (fun x : E3 ↦ x 2) (hi e)
  obtain ⟨z₀, hz₀⟩ : ∃ z, φ !₂[0, 0, z] ∉ C := by
    by_contra h
    push Not at h
    exact Set.infinite_univ ((hfin.preimage hax.injOn).subset fun z _ ↦
      ⟨h z, (hK _).2 ⟨by simp, by simp⟩⟩)
  set v : E3 := !₂[0, 0, z₀] with hv
  have hτ : ∀ y : E3, HasFDerivAt (fun x : E3 ↦ x + v) (ContinuousLinearMap.id ℝ E3) y := fun y ↦
    (hasFDerivAt_id y).add_const v
  have hτl : ∀ y, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (fun x : E3 ↦ x + v) y := fun y ↦
    InvOn.isLocalDiffeomorphAt (g := fun x : E3 ↦ x - v) (U := univ) (V := univ)
      ⟨fun x _ ↦ add_sub_cancel_right x v, fun x _ ↦ sub_add_cancel x v⟩ isOpen_univ isOpen_univ
      (mapsTo_univ _ _) (mapsTo_univ _ _)
      (contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)).contMDiffOn
      (contMDiff_iff_contDiff.2 (contDiff_id.sub contDiff_const)).contMDiffOn (mem_univ y)
  have hτo : ∀ y, PreservesOrientationAt (standardOrientation 3) (standardOrientation 3)
      (fun x : E3 ↦ x + v) y := fun y ↦ by
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv, (hτ y).fderiv]
    show 0 < LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
    simp
  have hφ₁ : IsMeridianChart o K a (φ ∘ fun x ↦ x + v) (fun z ↦ s (z + z₀)) :=
    { localDiffeomorph := fun x ↦ (hτl x).comp (K := 𝓡 3) (P := M) (hl _)
      injective := hi.comp fun x y e ↦ add_right_cancel e
      oriented := fun x ↦ PreservesOrientationAt.comp (f := fun y : E3 ↦ y + v) (g := φ) (ho _)
        (hτo x) ((hl _).mdifferentiableAt (by simp)) ((hτl x).mdifferentiableAt (by simp))
      mem_iff := fun x ↦ (hK _).trans (by simp [hv])
      strictMono := hs.comp fun z z' h ↦ by linarith
      continuous_param := hsc.comp (continuous_id.add continuous_const)
      axis := fun z ↦ by
        refine Eq.trans ?_ (hsa (z + z₀)).2
        show φ (!₂[0, 0, z] + v) = _
        congr 1
        ext k; fin_cases k <;> simp [hv] }
  obtain ⟨φ', s', hφ', -, c, hc, hcx⟩ := hφ₁.exists_union hC
    (show φ (0 + v) ∉ C by rwa [zero_add])
  have hval : ∀ x, φ' x = φ (c x • x + v) := fun x ↦ (hcx x).2.1
  have hoff : ∀ x, φ' x ∉ C := fun x h ↦
    (hcx x).2.2 (c x) ⟨(hcx x).1.le, le_rfl⟩ (show φ (c x • x + v) ∈ C from hval x ▸ h)
  let k : ℝ → ℝ := fun z ↦ c !₂[0, 0, z] * z
  have hkc : Continuous k := (hc.comp ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j ↦ by fin_cases j <;> simp <;> fun_prop))).mul continuous_id
  have hk : ∀ z, φ' !₂[0, 0, z] = φ !₂[0, 0, k z + z₀] := fun z ↦ by
    rw [hval]
    congr 1
    ext j; fin_cases j <;> simp [hv, k]
  have hki : Injective k := fun z z' e ↦ by
    have h := hφ'.injective ((hk z).trans ((congrArg (fun u ↦ φ !₂[0, 0, u + z₀]) e).trans
      (hk z').symm))
    simpa using congrArg (fun x : E3 ↦ x 2) h
  have hkm : StrictMono k := (hkc.strictMono_of_inj hki).resolve_right fun hanti ↦ by
    have h := hanti one_pos
    simp only [k, mul_zero, mul_one] at h
    linarith [(hcx !₂[0, 0, 1]).1]
  let p : Circle → E3 := fun w ↦ !₂[(w : ℂ).re, (w : ℂ).im, 0]
  have hp : Continuous p :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ by fin_cases j <;> simp <;> fun_prop)
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun x ↦
    (hl x).contMDiffAt.continuousAt
  have hm : ∀ q : unitInterval × Circle,
      φ (((1 - (q.1 : ℝ)) * c (p q.2) + q.1) • p q.2 + (1 - (q.1 : ℝ)) • v) ∈ Kᶜ := fun q h ↦ by
    have hpos : 0 < (1 - (q.1 : ℝ)) * c (p q.2) + q.1 := by
      rcases q.1.2.1.lt_or_eq with h0 | h0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [q.1.2.2]) (hcx _).1.le) h0
      · simpa [← h0] using (hcx (p q.2)).1
    obtain ⟨h0, h1⟩ := (hK _).1 h
    simp [hv, p, hpos.ne'] at h0 h1
    exact Circle.coe_ne_zero q.2 (Complex.ext h0 h1)
  let γ' : C(Circle, ↥Kᶜ) := ⟨fun w ↦ ⟨φ' (p w), fun h ↦ by
      obtain ⟨h0, h1⟩ := (hφ'.mem_iff _).1 (Or.inl h)
      simp [p] at h0 h1
      exact Circle.coe_ne_zero w (Complex.ext h0 h1)⟩,
    (hφ'.continuous.comp hp).subtype_mk _⟩
  refine ⟨γ', φ', fun z ↦ s (k z + z₀),
    { localDiffeomorph := hφ'.localDiffeomorph
      injective := hφ'.injective
      oriented := hφ'.oriented
      mem_iff := fun x ↦ (or_iff_left (hoff x)).symm.trans (hφ'.mem_iff x)
      strictMono := hs.comp fun z z' h ↦ add_lt_add_left (hkm h) z₀
      continuous_param := hsc.comp (hkc.add continuous_const)
      axis := fun z ↦ (hk z).trans (hsa _).2 },
    fun z ↦ (hsa _).1, hoff, fun w ↦ rfl, loopHomologyClass_eq_of_homotopic ⟨?_⟩⟩
  exact
    { toFun := fun q ↦ ⟨_, hm q⟩
      continuous_toFun := Continuous.subtype_mk (hφc.comp (by fun_prop)) _
      map_zero_left := fun w ↦ Subtype.ext (by simp [γ', hval])
      map_one_left := fun w ↦ Subtype.ext (by simp [hw, p]) }

end Canon

end

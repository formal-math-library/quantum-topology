import Canon.Bridge.Proofs.Hennings.KerlerValue
import Canon.Bridge.Proofs.Hennings.LinkValueExists
import Canon.Bridge.Proofs.Surgery.Converse
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Hennings.ManifoldInvariance

/-!
# The Hennings invariant of a closed oriented 3-manifold

`Canon.IsHenningsValue` evaluates diagrams with a left integral `χ`, positive crossings carrying the
R-matrix `R`. `Hennings.IsValue` uses a right integral `lam` and the opposite convention for the
crossings. For a finite-dimensional ribbon Hopf algebra over a field, the first invariant for
`(R, v)` and `χ = lam ∘ S` is the second one for the ribbon structure `(R₂₁⁻¹, v⁻¹)` and `lam`.

## Main results

* `Published3.Links.HenningsValue.isHenningsValue_iff_isValue`
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open HopfAlgebra Metric

namespace Published3.Links.HenningsValue

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {R : H ⊗[k] H} {v : H}

/-- A functional is a right integral when its composition with the antipode is a left integral. -/
theorem isRightIntegral_of_comp_antipode {lam : H →ₗ[k] k}
    (h : Canon.IsLeftIntegral (lam ∘ₗ antipode k)) : Canon.IsRightIntegral lam := fun x => by
  obtain ⟨y, rfl⟩ := (Canon.antipode_bijective (k := k) (H := H)).2 x
  have hy := congrArg (antipode k) (h y)
  rw [map_smul, antipode_one, LinearMap.comp_apply] at hy
  rw [Canon.comul_antipode, ← hy]
  generalize Coalgebra.comul (R := k) y = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [Canon.tensorFlip]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- **Hennings invariants agree.** Let `lam` be a functional on a finite-dimensional ribbon Hopf
algebra `(H, R, v)` over a field, with `R₂₁⁻¹ = ∑ j, s j ⊗ t j` and balancing element `G`. On closed
oriented 3-manifolds, the Hennings invariant for `(R, v)` and `lam ∘ S` that puts `R` on positive
crossings is the one for `(R₂₁⁻¹, v⁻¹)` and `lam` that puts the inverse on positive crossings. -/
theorem isHenningsValue_iff_isValue (hv : Canon.IsRibbonElement R v) {ι : Type*} [Fintype ι]
    {s t : ι → H} (hst : ∑ j, s j ⊗ₜ[k] t j = TensorProduct.comm k H H (Ring.inverse R)) {G : Hˣ}
    (hG : (G : H) = Canon.balancedElement hv) (lam : H →ₗ[k] k)
    (M : Canon.ClosedOrientedManifold 3) (z : k) :
    Canon.IsHenningsValue hv (lam ∘ₗ antipode k) M.orientation z ↔
      Hennings.IsValue lam G s t (Ring.inverse v) M.carrier
        (Manifold.Orientation.ofOther M.orientation) z := by
  have hw := Hopf.IsRibbonElement.ofOther hv
  have happ : ∀ x, (lam ∘ₗ antipode k) x = lam (antipode k x) := fun _ => rfl
  -- the values of the second invariant are values of the first
  have hback : ∀ y, Hennings.IsValue lam G s t (Ring.inverse v) M.carrier
      (Manifold.Orientation.ofOther M.orientation) y →
        Canon.IsHenningsValue hv (lam ∘ₗ antipode k) M.orientation y := by
    intro y hy
    obtain ⟨n, K, hK, -, -, -, -, hlam, hne⟩ := id hy
    rw [hw.ringInverse_ringInverse] at hne
    have hχ : Canon.IsHenningsIntegral hv (lam ∘ₗ antipode k) := by
      refine (Canon.isHenningsIntegral_iff hv).2 ⟨hlam.toOther.comp_antipode, ?_, ?_⟩
      · rw [happ, hv.antipode_eq]
        exact right_ne_zero_of_mul hne
      · rw [← hw.ringInverse_eq, happ, hw.mirror.antipode_eq]
        exact left_ne_zero_of_mul hne
    obtain ⟨N, hNM, _, F, d, hN, hd, hval⟩ := hy.exists_isHenningsValue_other hw hχ
      (fun n K y hL => by
        have := hL.exists_isHenningsAlgorithmValue hw.mirror hst.symm hχ.1
        rwa [hw.ringInverse_ringInverse] at this)
      ⟨_, Manifold.Orientation.preserves_diffeomorph_refl _⟩
    have := hN.connectedSpace
    have : ConnectedSpace M.carrier := by
      obtain ⟨f, -⟩ := hNM
      exact f.surjective.connectedSpace f.continuous
    obtain ⟨f, hf⟩ := hNM.exists_diffeomorph
    exact ⟨hχ, F, d, hN.map_diffeomorph f hf, hd, hval⟩
  refine ⟨fun h => ?_, hback z⟩
  obtain ⟨hχ, F, d, hF, -, -⟩ := id h
  have hne : lam (Ring.inverse v) * lam (Ring.inverse (Ring.inverse v)) ≠ 0 := by
    obtain ⟨-, h₁, h₂⟩ := (Canon.isHenningsIntegral_iff hv).1 hχ
    rw [happ, hv.antipode_eq] at h₁
    rw [← hw.ringInverse_eq, happ, hw.mirror.antipode_eq] at h₂
    rw [hw.ringInverse_ringInverse]
    exact mul_ne_zero h₂ h₁
  obtain ⟨y, hy⟩ := Hennings.exists_isLinkValue (s := s) (t := t) (G := G)
    (L := (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere)
    (hst ▸ hw.mirror) (by rw [hst, Hopf.balancingElement_mirror hw, hG,
      Hopf.balancingElement_eq_balancedElement hw])
    (isRightIntegral_of_comp_antipode hχ.2.1) hne
  have hy' : Hennings.IsValue lam G s t (Ring.inverse v) M.carrier
      (Manifold.Orientation.ofOther M.orientation) y :=
    ⟨_, _, hF.isSurgery_ofPeriodOne (Equiv.refl _), hy⟩
  rwa [h.unique (hback y hy')]

end Published3.Links.HenningsValue

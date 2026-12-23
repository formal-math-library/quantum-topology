/-
The Pontryagin number of a framing and the signature formula of closed four-manifolds.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.InteriorSignature
import Canon.Lemmas.Manifold.Pontryagin.ConnectionIndependence
import Canon.Lemmas.Manifold.Pontryagin.Gluing
import Canon.Lemmas.Manifold.Pontryagin.SphereFilling
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Uniqueness

/-!
# Independence of the bounding manifold

Two bounding manifolds of a framed three-manifold glue along the boundary to a closed
four-manifold, whose Pontryagin integral and signature are the differences of theirs.  The
Pontryagin number of the framing is therefore independent of the bounding manifold as soon as
the Pontryagin integral of every closed oriented four-manifold is three times its signature.

## Main results

* `Manifold.IsFramingNumber.exists_sub_eq`, with no hypothesis: two numbers differ by the defect
  of a closed four-manifold.
* `Manifold.IsFramingNumber.eq_of_signatureFormula`.
* `Manifold.IsAsymptoticFramingNumber.eq_of_signatureFormula`: nor does the asymptotic number
  depend on the filling of the point at infinity or on the parametrisations of the sphere.
-/

open scoped Manifold ContDiff Topology
open Set Function Module TopologicalSpace
open BordismPresentation.Signature (IsInterior exists_isInterior signature_double_eq_sub)

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [Nonempty M] {o : Orientation (𝓡 3) M}

/-- **Two Pontryagin numbers of a framing differ by the defect of a closed four-manifold**: the
double of the two bounding manifolds, for which the Pontryagin integral minus three times the
signature is the difference. -/
theorem IsFramingNumber.exists_sub_eq
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p p' : ℝ}
    (hp : IsFramingNumber o τ p) (hp' : IsFramingNumber o τ p') :
    ∃ (n : ℕ) (V : BordismB.ClosedOrientedManifold 4)
      (D : TangentData (𝓡 4) V.carrier
        ((ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin n → EuclideanSpace ℝ (Fin 4)))),
      p - p' =
        integral (𝓡 4) V.orientation D.form -
          3 * (BordismPresentation.Signature.signature V : ℝ) := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨-, hτ, W, s, cov, hs, hcov, hpar, rfl⟩ := hp
  obtain ⟨-, -, W', s', cov', hs', hcov', hpar', rfl⟩ := hp'
  let Y : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : Nonempty Y.carrier := ‹Nonempty M›
  have hid : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (id : M → M) :=
    (Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph
  obtain ⟨A, j, hA⟩ := exists_isInterior (Y := Y) W finrank_euclideanSpace_fin hid injective_id
    (Orientation.Preserves.id o) (U := ⊤) isClosed_univ fun x =>
      ⟨fun _ => ⟨x, rfl⟩, fun _ => trivial⟩
  obtain ⟨B, j', hB⟩ := exists_isInterior (Y := Y) W' finrank_euclideanSpace_fin hid injective_id
    (Orientation.Preserves.id o) (U := ⊤) isClosed_univ fun x =>
      ⟨fun _ => ⟨x, rfl⟩, fun _ => trivial⟩
  obtain ⟨n, D, c, c', hc, hcp, hc', hcp', hD⟩ :=
    exists_connections_integral_double_eq_sub (Y := Y) (τ := τ) W W' hτ hA hB
  refine ⟨n, A.double B, D, ?_⟩
  rw [signature_double_eq_sub hA hB hs hs', hD,
    ← integral_pontryaginForm_eq_of_isParallelNearBoundary W hτ hc hcov hcp hpar,
    ← integral_pontryaginForm_eq_of_isParallelNearBoundary W' hτ hc' hcov' hcp' hpar']
  push_cast
  ring

/-- **A framing of a closed manifold has one Pontryagin number**, when the Pontryagin integral of
every closed oriented four-manifold is three times its signature. -/
theorem IsFramingNumber.eq_of_signatureFormula
    (hH : ∀ (n : ℕ) (V : BordismB.ClosedOrientedManifold 4)
      (D : TangentData (𝓡 4) V.carrier
        ((ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin n → EuclideanSpace ℝ (Fin 4)))),
      integral (𝓡 4) V.orientation D.form =
        3 * (BordismPresentation.Signature.signature V : ℝ))
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p p' : ℝ}
    (hp : IsFramingNumber o τ p) (hp' : IsFramingNumber o τ p') : p = p' := by
  obtain ⟨n, V, D, hD⟩ := hp.exists_sub_eq hp'
  rw [hH n V D, sub_self] at hD
  exact sub_eq_zero.1 hD

/-- **A framing standard at infinity has one Pontryagin number**, when the Pontryagin integral of
every closed oriented four-manifold is three times its signature: the filling of the point at
infinity and the parametrisations of the sphere do not matter. -/
theorem IsAsymptoticFramingNumber.eq_of_signatureFormula
    (hH : ∀ (n : ℕ) (V : BordismB.ClosedOrientedManifold 4)
      (D : TangentData (𝓡 4) V.carrier
        ((ℝ × EuclideanSpace ℝ (Fin 3)) × (Fin n → EuclideanSpace ℝ (Fin 4)))),
      integral (𝓡 4) V.orientation D.form =
        3 * (BordismPresentation.Signature.signature V : ℝ))
    {e : EuclideanSpace ℝ (Fin 3) → M} {r : ℝ}
    {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {p p' : ℝ}
    (hp : IsAsymptoticFramingNumber o e r τ p) (hp' : IsAsymptoticFramingNumber o e r τ p') :
    p = p' := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  refine Manifold3.KKT.eq_of_isAsymptoticFramingNumber
    (fun _ _ _ h h' => h.eq_of_signatureFormula hH h')
    (fun _ _ _ h h' => h.eq_of_signatureFormula hH h')
    (fun ρ h e₀ φ₀ e₀' φ₀' τ₀ τ₀' σ σ' q hρ hρ1 he hd hi hr hv ht he' hd' hi' hr' hv' ht' hf hf'
      hq => ?_) hp hp'
  exact hq.of_endChart he he' hd hi hr hv hd' hi' hr' hv' ht ht' hρ.le hρ1 hf hf'

end Manifold

end

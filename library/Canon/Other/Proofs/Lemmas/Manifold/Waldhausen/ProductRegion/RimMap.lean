import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceIndex
import Canon.Other.Proofs.Lemmas.Manifold.Surface.RimCollarMap

/-!
# The homeomorphism of two parts with the same classes between rim points

Let two compact connected surface parts with collared rims be mapped to a space, agreeing on the
rims, injectively on the path classes between rim points, and let each such class of the second be
one of the first. By the index one step for surfaces the classes correspond bijectively, so the
parts are homeomorphic along the rims and by a product near them, inducing this correspondence.

## Main results

* `Canon.RimCollar.exists_homeomorph_of_injective_classes`
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)

namespace Canon

variable {Y Y' R : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [TopologicalSpace R]
  [T2Space Y] [SecondCountableTopology Y] [T2Space Y'] [SecondCountableTopology Y']
  {κ : R × ℝ → Y} {κ' : R × ℝ → Y'} {Q : Set Y} {Q' : Set Y'}
  {ι : Type} [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
  {W : Type*} [TopologicalSpace W]

/-- Two compact connected parts mapped to a space, equally on their rims and injectively on the
classes between rim points, those of the second among those of the first, are homeomorphic along
the rims, and by a product near them, so that the classes between rim points are kept. -/
theorem RimCollar.exists_homeomorph_of_injective_classes (h : RimCollar κ Q)
    (h' : RimCollar κ' Q') (hY : HasPlaneCharts Y) (hY' : HasPlaneCharts Y')
    (hYo : IsOrientableManifold 2 Y) (hYo' : IsOrientableManifold 2 Y') (e : ι × Circle ≃ₜ R)
    [Nonempty R] (hQ : IsCompact Q) (hQ' : IsCompact Q') (hQc : IsConnected Q)
    (hQc' : IsConnected Q') {jQ : C(Q, W)} {jP : C(Q', W)}
    (hj : ∀ p, jP (h'.rimIncl p) = jQ (h.rimIncl p))
    (hQi : ∀ p q, Injective fun γ : Quotient (h.rimIncl p) (h.rimIncl q) => γ.map jQ)
    (hPi : ∀ p q, Injective fun γ : Quotient (h'.rimIncl p) (h'.rimIncl q) => γ.map jP)
    (hclass : ∀ p q (γ : Quotient (h'.rimIncl p) (h'.rimIncl q)),
      ∃ η : Quotient (h.rimIncl p) (h.rimIncl q),
        η.map jQ = (γ.map jP).cast (hj p).symm (hj q).symm) :
    ∃ (g : Q ≃ₜ Q') (hg : ∀ p, g (h.rimIncl p) = h'.rimIncl p),
      (∀ p t (ht : t ∈ Icc (0 : ℝ) 1), (g ⟨κ (p, t), (h.mem_iff _).2 ht.1⟩ : Y') = κ' (p, t)) ∧
      ∀ p q γ, ((quotientHomeomorphEquiv g (hg p) (hg q) γ).map jP).cast (hj p).symm (hj q).symm =
        γ.map jQ := by
  choose φ hφ using hclass
  obtain ⟨Θ, hΘ⟩ := exists_boundaryPathIso_of_injective (b := Homeomorph.refl R)
    (fun p => (h'.boundaryData hY' hYo' e hQ' hQc' p).1)
    (fun p => (h.boundaryData hY hYo e hQ hQc p).2) φ
    (fun x y z γ δ => hQi x z (by
      show (φ x z (γ.trans δ)).map jQ = ((φ x y γ).trans (φ y z δ)).map jQ
      rw [hφ, quotient_map_trans, quotient_map_trans, hφ, hφ]
      exact quotient_cast_trans _ _ (hj x).symm (hj y).symm (hj z).symm))
    (fun x y α => hQi x y (by
      show (φ x y (α.map h'.rimIncl)).map jQ = _
      rw [hφ]
      induction α using Path.Homotopic.Quotient.ind with | mk a => ?_
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hj (a t)))))
    (fun x y γ γ' hγ => hPi x y (by
      have h₁ := congrArg (fun η => Path.Homotopic.Quotient.map η jQ) hγ
      simp only [hφ] at h₁
      simpa using congrArg (fun η => Path.Homotopic.Quotient.cast η (hj x) (hj y)) h₁))
  obtain ⟨g₀, hg₀, hg₀Θ⟩ :=
    h'.exists_homeomorph_of_boundaryPathIso h hY' hY hYo' hYo e hQ' hQ hQc' hQc Θ
  have : CompactSpace R := e.compactSpace
  obtain ⟨G, hG, hGc, hGΘ⟩ :=
    h'.exists_homeomorph_collar h hQ' hQ (Homeomorph.refl R) g₀ hg₀
  refine ⟨G.symm, fun p => G.symm_apply_eq.2 (hG p).symm, fun p t ht => ?_, fun p q γ => ?_⟩
  · exact congrArg Subtype.val (G.symm_apply_eq.2 (Subtype.ext (hGc p t ht).symm) :
      G.symm ⟨κ (p, t), (h.mem_iff _).2 ht.1⟩ = ⟨κ' (p, t), (h'.mem_iff _).2 ht.1⟩)
  · obtain ⟨δ, rfl⟩ := (quotientHomeomorphEquiv G (hG p) (hG q)).surjective γ
    have hback : quotientHomeomorphEquiv G.symm (G.symm_apply_eq.2 (hG p).symm)
        (G.symm_apply_eq.2 (hG q).symm) (quotientHomeomorphEquiv G (hG p) (hG q) δ) = δ :=
      (quotientHomeomorphEquiv G (hG p) (hG q)).symm_apply_apply δ
    refine (congrArg (fun η => (Path.Homotopic.Quotient.map η jP).cast (hj p).symm (hj q).symm)
      hback).trans ((hφ p q δ).symm.trans (congrArg (fun η => Path.Homotopic.Quotient.map η jQ) ?_))
    exact ((hΘ p q δ).symm.trans (hg₀Θ p q δ)).trans (hGΘ p q δ).symm

end Canon

end

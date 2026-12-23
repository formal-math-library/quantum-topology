/-
The twist by a commuting pair on the germs of functions on the torus of a covering group.
-/
import Canon.Lemmas.StatementNotions.CommutingPairs.FiniteOrderDensity
import Canon.Lemmas.StatementNotions.GenusOne.CoveringTwist
import Canon.Lemmas.StatementNotions.GenusOne.GermTwist

/-!
# Conjugation on the germs at a point of a torus

A point `x` of a group over a complete ring lies near a point `s` of the torus, and an endomorphism
of the ring conjugates it by a point near an element of the normaliser of the torus.  On the germs
at `s` of functions on the torus of a covering group, this is the action of an element of the Weyl
group.

## Main results

* `StatementNotions.GenusOne.apply_germ_eq`
-/

noncomputable section

open AddMonoidAlgebra AffineGroup IsLocalRing SatakeCategory StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

/-- **Conjugation on the germs at a point of a torus** is the action of an element of the Weyl
group. -/
theorem apply_germ_eq {H H' : Type} [CommRing H] [HopfAlgebra ℂ H] [CommRing H']
    [HopfAlgebra ℂ H'] [Algebra.FiniteType ℂ H'] [IsDomain H'] {ι : H →ₐc[ℂ] H'}
    (hι : Function.Injective ι) [Algebra H H'] (hιH : ∀ a, ι a = algebraMap H H' a)
    [IsScalarTower ℂ H H'] [Module.Finite H H'] [Algebra.Etale H H']
    -- the tori
    {Λ M : Type} [AddCommGroup Λ] [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {φ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ} {φ' : H' →ₐc[ℂ] AddMonoidAlgebra ℂ M} {f : Λ →+ M}
    (hf : ∀ a, φ' (ι a) = mapDomain f (φ a))
    (hcl : ∀ a ∈ classFunctions ℂ H', φ' a = 0 → a = 0) {W : Subgroup (M ≃ₗ[ℤ] M)} [Finite W]
    (hcl' : (classFunctions ℂ H').map (φ' : H' →ₐ[ℂ] AddMonoidAlgebra ℂ M) = torusInvariants ℂ W)
    (hW : ∀ w ∈ W, ∀ y, w y - y ∈ f.range)
    -- the element of the normaliser
    {v : M ≃ₗ[ℤ] M} (hvW : v ∈ W) {v₀ : Λ ≃ₗ[ℤ] Λ} (hv : ∀ x, v (f x) = f (v₀ x))
    {t : Points ℂ H ℂ} (ht : ∀ l : Λ →+ ℂ, PointDerivation.adjoint t.hom (torusLie φ l) =
      torusLie φ (l.comp (v₀ : Λ →+ Λ)))
    {s : Points ℂ (AddMonoidAlgebra ℂ M) ℂ}
    (hs : ∀ x, s.hom (single (f (v₀ x)) 1) = s.hom (single (f x) 1))
    -- the points near `s` and `t`
    {S : Type*} [CommRing S] [Algebra ℂ S] {J : Ideal S} [IsAdicComplete J S] {x : Points ℂ H' S}
    (hx : ∀ a, x.hom a - algebraMap ℂ S ((torusPoints φ' s).hom a) ∈ J) {g : Points ℂ H S}
    (hg : ∀ a, g.hom a - algebraMap ℂ S (t.hom a) ∈ J) {ψ : S →ₐ[ℂ] S} (hψJ : ∀ a ∈ J, ψ a ∈ J)
    (hψ : ∀ a, ψ (x.hom (ι a)) = (g * .of (x.hom.comp (ι : H →ₐ[ℂ] H')) * g⁻¹).hom a)
    -- the germs
    {m : ℕ} (hm : m ≠ 0) {h : stableGerms W (torusCharacter s) →+* S}
    (hh : ∀ y ∈ maximalIdeal (stableGerms W (torusCharacter s)), h y ∈ J)
    (hhx : ∀ (F : torusInvariants ℂ W), ∀ a ∈ classFunctions ℂ H', φ' a = F →
      h (expandInvariants W (torusCharacter s) m F) = x.hom a)
    {y y' : stableGerms W (torusCharacter s)}
    (hy : (y' : torusGerm ℂ M) = v • (y : torusGerm ℂ M)) : ψ (h y) = h y' := by
  refine apply_eq_of_forall_expandInvariants (L := f.range) (v := v) (J := J)
    (h' := (ψ : S →+* S).comp h) hW hvW ?_ hm (fun y hy => ⟨hh y hy, hψJ _ (hh y hy)⟩)
    (fun F F' hF => ?_) hy
  · rintro _ ⟨x, rfl⟩
    rw [hv]
    exact Units.ext (hs x)
  · obtain ⟨a, ha, haF⟩ := hcl'.ge F.2
    obtain ⟨b, hb, hbF⟩ := hcl'.ge F'.2
    rw [RingHom.comp_apply, hhx F a ha haF, hhx F' b hb hbF]
    refine apply_hom_eq_of_etale hι hιH hf hcl hv ht hs hx hg hψJ hψ ha hb fun y => ?_
    rw [show φ' a = F.1 from haF, show φ' b = F'.1 from hbF]
    exact hF y

end StatementNotions.GenusOne

end

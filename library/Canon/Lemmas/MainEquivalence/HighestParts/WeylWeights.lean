import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.WeylChambers

/-!
# Highest weights for two Borel subgroups

Let two pairs of dual pinnings of a group and its dual group have the same tori. An element of the
Weyl group carries the highest weights for one pair to those for the other.

## Main results

* `SatakeTheory.MainEquivalence.exists_weylEquiv`: the element of the Weyl group.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H A : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] (hH : HopfAlgebra.IsReductive k H)
  (hA : HopfAlgebra.IsReductive k A) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P Q : Pinning k H Λ} {Pd Qd : Pinning k A (Module.Dual ℤ Λ)}
  (hP : P.IsDual Pd) (hQ : Q.IsDual Qd) (ht : Q.torus = P.torus) (htd : Qd.torus = Pd.torus)

include hH hA hP hQ ht htd

/-- An element of the Weyl group carries the dominant cocharacters and the highest weights for one
pair of dual pinnings to those for another. -/
theorem exists_weylEquiv : ∃ w : (Λ →+ ℤ) ≃+ (Λ →+ ℤ),
    (∀ l, ∃ a : ArcGroup k H k, P.toBorelTorus.loopPoint (w l) = ArcGroup.toLoopGroup k H k a *
      P.toBorelTorus.loopPoint l * (ArcGroup.toLoopGroup k H k a)⁻¹) ∧
    (∀ l, P.IsDominant (w l) ↔ Q.IsDominant l) ∧
    (∀ l m, P.DominanceLE (w l) (w m) ↔ Q.DominanceLE l m) ∧
    ∀ (V : FDComod.{u, u} k A) [Simple V] (l : Λ →+ ℤ), Qd.IsHighestWeight V l.toIntLinearMap →
      Pd.IsHighestWeight V (w l).toIntLinearMap := by
  have := hH.1
  have := hA.1
  have : Algebra.FiniteType k H := inferInstance
  have : Algebra.FiniteType k A := inferInstance
  obtain ⟨ι, _, D, b, F, htor, -, -, _, hev, -, -, -, hR, hpos⟩ :=
    P.toBorelTorus.exists_cellDatum hH
  obtain ⟨b', hR', hpos'⟩ : ∃ b' : D.P.Base, Q.toBorelTorus.HasBasedRootDatum D.P b' ∧
      Q.toBorelTorus.positiveRoots = D.P.root '' {i | b'.IsPos i} := by
    obtain ⟨b', hb'⟩ := (ht ▸ F : RootDecomposition Q.torus D.P).exists_base_borel_eq
      (P := Q.toBorelTorus)
    exact ⟨b', RootDecomposition.hasBasedRootDatum _ hb', RootDecomposition.positiveRoots_eq _ hb'⟩
  obtain ⟨w, hw, hdom, hcone⟩ := b.exists_coweightWeyl_eq b'
  obtain ⟨a, ha⟩ := BorelTorus.exists_arc_conj_loopPoint hev htor hw
  refine ⟨w.toAddEquiv, fun l => ⟨a, ha l⟩, fun l => ?_, fun l m => ?_, fun V _ l hl => ?_⟩
  · exact (BorelTorus.isDominant_iff hev hpos).trans
      ((hdom l).trans (BorelTorus.isDominant_iff hev hpos').symm)
  · refine (BorelTorus.dominanceLE_iff hev hR hpos).trans (Iff.trans ?_
      (BorelTorus.dominanceLE_iff hev hR' hpos').symm)
    rw [← hcone, map_sub]
    rfl
  obtain ⟨_, _, _, _, -, -, hRd⟩ := id hP
  obtain ⟨_, _, _, _, -, -, hRd'⟩ := id hQ
  obtain ⟨-, _, _, _, _, ⟨E⟩⟩ := SatakeCategory.exists_rootDecomposition_pinning hA hRd
  obtain ⟨_, T, -, -, hT⟩ := E.exists_triangularFrame_borelLie
  obtain ⟨m, hm, -⟩ := BorelTorus.existsUnique_isHighestWeight hT V
  have h₁ := (SatakeCategory.weightSpace_of_isHighestWeight hA hRd hm).1
  have h₂ := htd ▸ (SatakeCategory.weightSpace_of_isHighestWeight hA hRd' hl).1
  have h₃ : FDComod.weightSpace Pd.torus V (w l).toIntLinearMap ≠ ⊥ :=
    (hP.weightSpace_ne_bot_iff hH hev hR hA hw l).2 h₂
  have h₄ : FDComod.weightSpace Qd.torus V (w⁻¹ m.toAddMonoidHom).toIntLinearMap ≠ ⊥ :=
    htd ▸ (hP.weightSpace_ne_bot_iff hH hev hR hA (inv_mem hw) m.toAddMonoidHom).2 h₁
  have h₅ : m.toAddMonoidHom - w l ∈ b.corootCone :=
    hP.sub_mem_corootCone hH hev hR hA (m := (w l).toIntLinearMap) hm h₃
  have h₆ : l - w⁻¹ m.toAddMonoidHom ∈ b'.corootCone :=
    hQ.sub_mem_corootCone hH hev hR' hA (m := (w⁻¹ m.toAddMonoidHom).toIntLinearMap) hl h₄
  rw [← hcone, map_sub, show w (w⁻¹ m.toAddMonoidHom) = m.toAddMonoidHom from
    w.apply_symm_apply _, ← neg_sub] at h₆
  have h := sub_eq_zero.1 (b.eq_zero_of_mem_corootCone h₅ h₆)
  exact h ▸ hm

end SatakeTheory.MainEquivalence

end

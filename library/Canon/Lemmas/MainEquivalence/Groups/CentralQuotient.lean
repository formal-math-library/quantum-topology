import Canon.Lemmas.MainEquivalence.Groups.DualIsogeny
import Canon.Lemmas.MainEquivalence.Groups.Sublattice
import Canon.Lemmas.MainEquivalence.OpenCell.BasedRootData
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Pinning

/-!
# Quotients of reductive groups by a part of the centre

Let `M` be a lattice of finite index in the characters of the torus of a connected reductive group
`G`, and let it contain the roots.  The quotient of `G` by the central subgroup on which the
characters in `M` are trivial is a connected reductive group with the characters `M`.  It has a dual
group, with an isogeny to the dual group of `G`.

## Main results

* `SatakeTheory.MainEquivalence.exists_isIsogeny_range`: the quotient and the two isogenies.
-/

noncomputable section

open HopfAlgebra Set
open _root_.MainEquivalence

universe u

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]

/-- **The quotient of a group by the part of the centre on which the characters in `M` are
trivial**, with its dual group. -/
theorem exists_isIsogeny_range (hG : IsReductive k H) {P : Pinning k H Λ} (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd) {M : AddSubgroup Λ}
    (hM : P.simpleRoots ⊆ M) [Finite (Λ ⧸ M)] :
    ∃ (H₂ Λ₂ Hd₂ : Type u) (_ : CommRing H₂) (_ : HopfAlgebra k H₂) (_ : Algebra.FiniteType k H₂)
      (_ : ConnectedSpace (PrimeSpectrum H₂)) (_ : AddCommGroup Λ₂) (_ : Module.Free ℤ Λ₂)
      (_ : Module.Finite ℤ Λ₂) (_ : CommRing Hd₂) (_ : HopfAlgebra k Hd₂)
      (_ : Algebra.FiniteType k Hd₂) (_ : ConnectedSpace (PrimeSpectrum Hd₂))
      (P₂ : Pinning k H₂ Λ₂) (Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)) (φ : H₂ →ₐc[k] H)
      (g : Λ₂ →+ Λ) (φd : Hd →ₐc[k] Hd₂), IsReductive k H₂ ∧ IsReductive k Hd₂ ∧ P₂.IsDual Pd₂ ∧
        IsIsogeny P P₂ φ g ∧ IsIsogeny Pd₂ Pd φd g.toIntLinearMap.dualMap.toAddMonoidHom ∧
          g.range = M := by
  obtain ⟨ι, _, R, b, -, hb, -⟩ := id hdual
  have : R.IsReduced := (hb.isReduced_and_positiveRoots_eq hG).1
  let S := AddSubgroup.toIntSubmodule M
  have hS (i : ι) : R.flip.coroot i ∈ S :=
    Submodule.span_le.2 (hb.image_support ▸ hM) (b.root_mem_span_int i)
  have : (sublatticeDatum S hS).IsReduced := isReduced_sublatticeDatum S hS
  obtain ⟨H₂, _, _, hG₂, _, P₂, hP₂⟩ := (sublatticeBase S hS b.flip).flip.exists_pinning k
  obtain ⟨Hd₂, _, _, hGd₂, _, Pd₂, hPd₂⟩ := (sublatticeBase S hS b.flip).exists_pinning k
  have : Algebra.Smooth k H := hG.1
  have : Algebra.Smooth k H₂ := hG₂.1
  have : Algebra.Smooth k Hd₂ := hGd₂.1
  have hdual₂ : P₂.IsDual Pd₂ := ⟨ι, ‹_›, _, _, fun x l => rfl, hP₂, hPd₂⟩
  let g : S →+ Λ := S.subtype.toAddMonoidHom
  have hg : g.range = M := M.range_subtype
  obtain ⟨φ, hφ⟩ := exists_isIsogeny (P₁ := P) (P₂ := P₂) (f := g) hG hG₂ Subtype.val_injective
    (hg ▸ ‹_›) (by
      rw [← hP₂.image_support, ← hb.image_support, image_image]
      rfl) fun α hα c hc => by
    obtain ⟨i, -, rfl⟩ := hP₂.image_support ▸ hα
    obtain rfl := hc.unique P.toBorelTorus (hb.isCoroot i)
    exact hP₂.isCoroot i
  obtain ⟨φd, hφd⟩ := hφ.exists_dual hG hG₂ hdual hdual₂ hGd hGd₂
  exact ⟨H₂, S, Hd₂, _, _, inferInstance, ‹_›, _, inferInstance, inferInstance, _, _, inferInstance,
    ‹_›, P₂, Pd₂, φ, g, φd, hG₂, hGd₂, hdual₂, hφ, hφd, hg⟩

end SatakeTheory.MainEquivalence

end

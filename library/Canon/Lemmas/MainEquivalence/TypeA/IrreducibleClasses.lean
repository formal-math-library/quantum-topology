import Canon.Lemmas.MainEquivalence.CurveClasses.Degrees
import Canon.Lemmas.MainEquivalence.CurveClasses.ReducibleMembers
import Canon.Lemmas.MainEquivalence.GenusZero.IrreducibleSystems
import Canon.Lemmas.MainEquivalence.TypeA.DualClasses

/-!
# Classes of irreducible local systems

If all local systems for the dual group in one class are irreducible, then a simple group is of type
`A`: otherwise each class of the dual group comes from a maximal Levi subgroup.

## Main results

* `SatakeTheory.MainEquivalence.exists_isTypeA_of_forall_isIrreducible`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra Opposite
open LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] [Algebra.FiniteType k Hd] [ConnectedSpace (PrimeSpectrum Hd)]

/-- **DICH**: a simple group is of type `A` if the dual group has a class without reducible local
systems. -/
theorem exists_isTypeA_of_forall_isIrreducible
    [LieAlgebra.IsKilling k (PointDerivation k Hd)] (hG : IsReductive k H) (hGd : IsReductive k Hd)
    {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    (hne : P.simpleRoots.Nonempty)
    (hconn : ∀ S ⊆ P.simpleRoots, S.Nonempty →
      (∀ α ∈ S, ∀ β ∈ P.simpleRoots \ S, ∀ c, P.IsCoroot α c → c β = 0) → S = P.simpleRoots)
    {A : LocalSystemPoint X (hopfGroup k Hd)}
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    (hA' : ∀ B : LocalSystemPoint X (hopfGroup k Hd),
      Function.Bijective (algebraMap k B.toBunPoint.algebra) →
        A.toBunPoint.SameClass B.toBunPoint → B.IsIrreducible) :
    ∃ (m : ℕ) (α : Fin (m + 1) → Λ), _root_.MainEquivalence.IsTypeA P α := by
  obtain ⟨ι, _, D, b, F, hD, -, -, _, hev, -, -, -, hb, hpos⟩ :=
    Pd.toBorelTorus.exists_cellDatum hGd
  let i : A.toBunPoint.algebra ⟶ .of k k :=
    CommAlgCat.ofHom (AlgEquiv.ofBijective (Algebra.ofId k A.toBunPoint.algebra) hA).symm.toAlgHom
  let T := A.toBunPoint.torsor.pullback (X ◁ (algSpec (.of k)).map i.op)
  let m : A.toBunPoint ⟶ (⟨.of k k, T⟩ : BunPoint X (hopfGroup k Hd)) := ⟨i, .ofPullback _ _⟩
  obtain ⟨d, hd⟩ := exists_isDegree T b hGd
  have hK := finiteIndex_closure_isCoroot hGd Pd.toBorelTorus
  obtain ⟨n, hn, -, hnd⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero hK.index_ne_zero d
  have hn' : (n : ℤ) ≠ 0 := by omega
  refine (exists_isTypeA_or_exists_simpleRoot hG hGd hdual hne hconn hn' (d := d)
    (by simpa using hnd)).resolve_right ?_
  rintro ⟨α, hα, c, hc, z, hz⟩
  have hX : 1 ≤ curveGenus X := by
    by_contra hX
    have := subsingleton_pointDerivation_of_isIrreducible hGd (by omega) hA (hA' A hA (.refl _))
    exact (Pd.rootVector_ne_zero_iff α).2 hα (Subsingleton.elim _ _)
  obtain ⟨B, hB, hB', h⟩ := exists_not_isIrreducible hX hGd hD hb hev hpos hd hα hc hn' hz
  exact hB' (hA' B hB ((BunPoint.joined_of_hom hA
    ⟨RingHom.injective _, fun x => ⟨x, rfl⟩⟩ m).sameClass.trans h))

end SatakeTheory.MainEquivalence

end

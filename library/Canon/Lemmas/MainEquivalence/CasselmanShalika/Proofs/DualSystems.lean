import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualRepresentations
import Canon.Lemmas.MainEquivalence.CasselmanShalika.DualWeights
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.SatakeTheory.Unique.Values.ComoduleDuals

/-!
# Intersection cohomology sheaves and duals

A monoidal functor from the representations of the dual group to the Satake category takes dual
representations to dual objects.  So if it takes the irreducible representations to the intersection
cohomology sheaves, that of the orbit of a dominant cocharacter is dual to that of the inverses of
its points.

See more: Section 7 of the paper of Mirković and Vilonen on the geometric Satake equivalence.

## Main results

* `SatakeTheory.MainEquivalence.exists_exactPairing_system`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry HopfAlgebra LanglandsStatement
  LanglandsSatake
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) {ρ : MatrixRealisation k H}
  {P : Pinning k H X} {ι : Type u} {D : CellDatum k H ι X (X →+ ℤ)}
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] (hA : IsReductive k A) {Pd : Pinning k A (Module.Dual ℤ X)}
  (hd : P.IsDual Pd) (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Monoidal]
  (hS : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V, Simple V →
    Pd.IsHighestWeight V l → ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom
      (S.obj V))

include hH hev htor hA hd hS in
/-- **The intersection cohomology sheaf of a dominant cocharacter is dual** to that of a dominant
cocharacter in whose orbit the inverses of its points are. -/
theorem exists_exactPairing_system {κ : X →+ ℤ} (hκ : P.IsDominant κ) :
    ∃ (κ' : X →+ ℤ) (V V' : ρ.SatakeCategory P.toBorelTorus) (_ : ExactPairing V' V),
      ρ.IsIntersectionCohomologySystem P.toBorelTorus κ V' ∧ P.IsDominant κ' ∧
        ρ.IsIntersectionCohomologySystem P.toBorelTorus κ' V ∧
          ∃ a c : ArcGroup k H k, D.tpow (ofAdd (-κ)) =
            ArcGroup.toLoopGroup k H k a * D.tpow (ofAdd κ') * ArcGroup.toLoopGroup k H k c := by
  have := hH.1
  have := hA.1
  obtain ⟨ιA, _, RA, -, _, ⟨FA⟩⟩ := hA.exists_rootDecomposition Pd.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero Pd.torus_surjective Pd.isMaximalTorus
      hA hξ
  obtain ⟨hss, hall, -, hex, -⟩ := BorelTorus.representations_of_rootDecomposition FA hA
  let _ : RightRigidCategory (FDComod.{u, u} k A) :=
    { rightDual := fun M => (FDComod.nonempty_hasRightDual M).some }
  obtain ⟨V₀, hV₀, hκ₀⟩ := hex κ.toIntLinearMap ((hd.isDominantWeight_iff hH hA).2 hκ)
  have hD : Simple (V₀ᘁ : FDComod.{u, u} k A) := simple_rightDual hss (V := V₀)
  obtain ⟨-, ⟨μ, hμ, -⟩, h₁⟩ := hall _ hD
  have hμd := (hd.isDominantWeight_iff hH hA).1 (h₁ μ hμ)
  obtain ⟨a, ha⟩ := hd.exists_loopPoint_neg_eq hH hA hκ₀ hμ
  rw [BorelTorus.loopPoint_eq_tpow hev htor, BorelTorus.loopPoint_eq_tpow hev htor] at ha
  exact ⟨μ.toAddMonoidHom, S.obj V₀ᘁ, S.obj V₀, Functor.Monoidal.mapExactPairing S V₀ V₀ᘁ,
    hS κ.toIntLinearMap hκ V₀ hV₀ hκ₀, hμd, hS μ hμd _ hD hμ, a, a⁻¹, by rw [map_inv]; exact ha⟩

end SatakeTheory.MainEquivalence

end

import Canon.Lemmas.MainEquivalence.CasselmanShalika.HigherPoles
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLevels
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerCrystals

/-!
# The smallest orbit

The orbit of `1` lies in a closed set of the affine Grassmannian that does not contain `t ^ ν`, for
each dominant `ν` that is not zero.

## Main result

* `SatakeTheory.MainEquivalence.exists_cutOut_orbitPoint_zero`
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra LanglandsTheory SatakeTheory.OneLabel
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u}
  [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hH hev htor hpos in
/-- **The orbit of `1` and `t ^ ν`**: there are closed sets that contain the orbit of `1`, but not
`t ^ ν`. -/
theorem exists_cutOut_orbitPoint_zero {ν : X →+ ℤ} (hν : P.IsDominant ν) (hν0 : ν ≠ 0) :
    ∃ S O, Kashiwara.CutOut (framedChains k H 1) S O ∧
      (∀ {a b : (framedChains k H 1).obj}, (a ⟶ b) → a ∈ S → b ∈ S) ∧
      (∀ z, (orbitPoint D b b.height (0 : X →+ ℤ)).obj z ∈ S) ∧
      (LoopFamily.ofGround (D.tpow (ofAdd ν))).point.obj (.of k k) ∈ O := by
  obtain ⟨w, hw, hνw⟩ := exists_isDominantWeight_pos hH P hν hν0
  obtain ⟨Z, hZ, hZ', h⟩ := exists_orbitLevels_of_isDominantWeight hH D hev htor hpos hw
  refine ⟨Z 0, _, hZ 0, hZ' 0, fun z => ?_, fun (Q : FramedChain k H 1) φ hQ' hQ => ?_⟩
  · let z₀ : (orbitSpace D b b.height (0 : X →+ ℤ)).obj := ⟨_, 𝟙 _⟩
    let f : z₀ ⟶ z :=
      CategoryOfElements.homMk _ _ z.2 (Category.id_comp (X := CommAlgCat.of k _) z.2)
    have : Nontrivial ((orbitPoint D b b.height (0 : X →+ ℤ)).obj z₀ : FramedChain k H 1).base :=
      inferInstanceAs (Nontrivial (MvPolynomial _ k))
    refine hZ' 0 ((orbitPoint D b b.height (0 : X →+ ℤ)).map f) ((h 0 (fun _ _ => le_rfl) _
      (AlgHom.id k _) ((congrArg (· ∈ _) ?_).mpr (one_mem _)) 0).2 le_rfl)
    exact inv_mul_eq_one.2 (DiscChange.loops_ofUnit_one (𝟙 (CommAlgCat.of k _)) _).symm
  · have : Nontrivial Q.base := hQ'
    refine hνw.not_ge ((h ν hν Q (MvPolynomial.aeval 0) ?_ 0).1 hQ)
    have e₁ := AlgebraicGeometry.map_constantLoop k H (CommAlgCat.ofHom (MvPolynomial.aeval (R := k)
      (0 : D.OrbitIndex b b.height ν → Q.base))) (D.tpow (ofAdd ν))
    have e₂ := (LoopFamily.ofGround (D.tpow (ofAdd ν))).loops_loop (z := .of k k) φ.base
    have e₃ := inv_mem (φ.isArc 0)
    rw [mul_inv_rev, inv_inv] at e₃
    rw [map_mul, D.map_orbitLoop_eq_one b (by simp), one_mul]
    exact (congrArg (·⁻¹ * Q.loop 0 ∈ _)
      (e₁.trans ((DiscChange.loops_ofUnit_one _ _).symm.trans e₂.symm))).mpr e₃

end SatakeTheory.MainEquivalence

end

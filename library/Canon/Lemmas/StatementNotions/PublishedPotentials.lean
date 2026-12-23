/-
The Ricci potentials of a closed moduli space and their constant.
-/
import Canon.Lemmas.FurtherNotions.HitchinOperator.RicciExists
import Canon.Lemmas.FurtherProofs.HitchinFlat.RicciConstant

/-!
# Ricci potentials of a closed moduli space

When all points of the moduli space of flat `SU(n)`-connections with holonomy `exp (2πi d/n)` around
a point are irreducible, each of its complex structures has a Ricci potential for the constant
`gcd(n, d)`, and for no other constant.

## Main results

* `StatementNotions.exists_hasRicciPotential`: the potentials.
* `StatementNotions.eq_gcd_of_hasRicciPotential`: the constant.
-/

open FurtherTheory.Faithful FlatConnection Manifold QuantumRep.SUn
open FurtherNotions.HitchinOperator
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace StatementNotions

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)
  (hirr : irreducibleModuli g n d = Set.univ) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  (hh : IsTeichmullerPoint h)
include hirr

/-- **Ricci potentials exist** for the constant `gcd(n, d)`, when the moduli space is closed. -/
theorem exists_hasRicciPotential :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli g n d) := borel _
    haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    ∃ F, HasRicciPotential (𝓡 (moduliDim g n)) Q.symplecticForm (Q.J h hh) (ricciConstant n d)
      F := by
  let := Q.charted
  let := Q.isManifold
  let : MeasurableSpace (irreducibleModuli g n d) := borel _
  have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
  have := connectedSpace_irreducibleModuli Q.two_le_genus Q.rank_pos hirr
  have := compactSpace_moduli (g := g) (n := n) (d := d)
  have : CompactSpace (irreducibleModuli g n d) :=
    isCompact_iff_compactSpace.1 (hirr ▸ isCompact_univ)
  obtain ⟨Φ, hΦ, hlevi⟩ := exists_quantumDensity (Q := Q) hirr (V := ℝ) (c := fun _ => h)
    (fun _ => hh) (fun _ _ _ => contDiff_const) (m := (n ^ 2 - 1) * (g - 1)) rfl
  obtain ⟨σ, hσ⟩ := exists_symplecticForm_eq Q
  obtain ⟨τ, hτ⟩ := exists_smul_symplecticForm σ Real.two_pi_pos.ne'
  obtain ⟨vol⟩ := nonempty_liouvilleMeasure (I := 𝓡 (moduliDim g n))
    (Ω := fun m : irreducibleModuli g n d => (2 * Real.pi) • Q.symplecticForm m)
  have := isFiniteMeasure_of_symplecticForm
    (fun x v w => (hτ x _).trans (congrArg _ (hσ x v w))) vol
  have hs : ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ) ∞ (Φ 0) :=
    hΦ.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨_, hasRicciPotential_of_levi Q rfl hh hs (fun {c} hc m hm => ?_) vol
    (hs.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))⟩
  have h1 := hlevi 0 c.symm (c m) (hc.isHolomorphicParam (c.map_source hm))
  push_cast at h1
  exact h1

/-- **The constant of a Ricci potential** on a closed moduli space is `gcd(n, d)`. -/
theorem eq_gcd_of_hasRicciPotential (hn : 2 ≤ n) {l : ℕ} {F : irreducibleModuli g n d → ℝ} :
    letI := Q.charted
    letI := Q.isManifold
    letI : MeasurableSpace (irreducibleModuli g n d) := borel _
    haveI : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    HasRicciPotential (𝓡 (moduliDim g n)) Q.symplecticForm (Q.J h hh) l F →
      l = Nat.gcd n d.val := fun hF => by
  have h1 : (l : ℝ) = Nat.gcd n d.val :=
      FurtherProofs.eq_gcd_of_solvesRicciEquation hirr hn hh <| by
    let := Q.charted
    let := Q.isManifold
    let : MeasurableSpace (irreducibleModuli g n d) := borel _
    have : BorelSpace (irreducibleModuli g n d) := ⟨rfl⟩
    obtain ⟨K, _, ric, hKJ, -, hR⟩ := hF
    exact ⟨K, ric, hKJ, hR.isRicciForm, hR.contMDiff, hR.ric_eq⟩
  exact_mod_cast h1

end StatementNotions

end

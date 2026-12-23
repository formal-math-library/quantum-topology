/-
Certificates that listed presentations map onto lattices, with finitely many exact data.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.ClausePrimrec

/-!
# The test of exact lattices

A side consists of exact matrices and finitely many lattice codes over one presentation.  Its
test, with further demands, passes only if at one real number the matrices give a representation
for which all codes are certificates and the further demands are met; at an algebraic number it
passes whenever that is so.

## Main definitions

* `LowDimensionalTopology.Exact.latticeTest`.

## Main results

* `LowDimensionalTopology.Exact.exists_of_latticeTest`, `LowDimensionalTopology.Exact.exists_latticeTest`,
  `LowDimensionalTopology.Exact.primrec_latticeTest`.
-/

open Real Hyperbolic Hyperbolic.HalfSpaceModel NormalSurfaces.Conjugacy
open FreeGroup (invRev)

noncomputable section

namespace LowDimensionalTopology.Exact

/-- Exact matrices and lattice codes. -/
abbrev Side : Type := List Mat × List LatticeCode

/-- The demands of all codes of a side with further ones. -/
def sideDemands (P : Presentation) (X : Side) (extra : Demands) : Demands :=
  (X.2.flatMap fun L => latticeDemands P X.1 L) ++ extra

/-- **The test of exact lattices.** -/
def latticeTest (P : Presentation) (X : Side) (extra : Demands)
    (cert : List Choice × RootCert) : Bool :=
  demandTest P (repObligations P X.1) (sideDemands P X extra) cert

variable {θ : ℝ} {P : Presentation}

/-- **A passing test gives a representation with strict certificates.** -/
theorem exists_of_latticeTest {X : Side} {extra : Demands} {cert : List Choice × RootCert}
    (h : latticeTest P X extra cert = true) :
    ∃ (θ : ℝ) (ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)), Realizes θ P X.1 ρ ∧
        Meets θ P extra ∧
      ∀ L ∈ X.2, ∀ K : Subgroup (listedGroup P),
        (∀ c ∈ L.cusps, listedVal P c.fstGen ∈ K) →
          (L.data θ P).IsStrictCertificate ρ K L.gridSide L.gridSize := by
  obtain ⟨θ, hrep, hm⟩ := exists_meets_of_demandTest h
  obtain ⟨ρ, hρ⟩ := exists_rep_of_holds hrep
  rw [sideDemands, meets_append, meets_flatMap] at hm
  exact ⟨θ, ρ, hρ, hm.2, fun L hL K hK => isStrictCertificate_of_meets L hρ (hm.1 L hL) hK⟩

/-- **Strict certificates at an algebraic number pass the test with suitable short lists.** -/
theorem exists_latticeTest {Ms : List Mat} {ρ : listedGroup P →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel
    2)}
    (hθ : IsAlgebraic ℚ θ) (hρ : Realizes θ P Ms ρ) {Ls : List LatticeCode}
    (hLs : ∀ L ∈ Ls, ∃ K : Subgroup (listedGroup P),
      (L.data θ P).IsStrictCertificate ρ K L.gridSide L.gridSize)
    {extra : Demands} (hextra : Meets θ P extra) :
    ∃ short : LatticeCode → List GenWord, ∃ cert,
      latticeTest P (Ms, Ls.map fun L => { L with shortList := short L }) extra cert = true := by
  classical
  refine ⟨fun L => if h : L ∈ Ls then
    (exists_meets_of_strict L hρ (hLs L h).choose_spec).choose else [], ?_⟩
  refine exists_demandTest hθ (holds_repObligations hρ) ?_
  rw [sideDemands, meets_append, meets_flatMap]
  refine ⟨fun L' hL' => ?_, hextra⟩
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hL'
  simp only [dif_pos hL]
  exact (exists_meets_of_strict L hρ (hLs L hL).choose_spec).choose_spec

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

/-- The demands of a side are primitive recursive. -/
theorem primrec_sideDemands :
    Primrec fun q : (Presentation × Side) × Demands => sideDemands q.1.1 q.1.2 q.2 :=
  list_append.comp
    (list_flatMap (snd.comp (snd.comp fst))
      (primrec_latticeDemands (fst.comp (fst.comp fst)) (fst.comp (snd.comp (fst.comp fst)))
        snd).to₂) snd

/-- **The test of exact lattices is primitive recursive.** -/
theorem primrec_latticeTest :
    Primrec fun q : ((Presentation × Side) × Demands) × (List Choice × RootCert) =>
      latticeTest q.1.1.1 q.1.1.2 q.1.2 q.2 := by
  have hrep : Primrec fun q : ((Presentation × Side) × Demands) × (List Choice × RootCert) =>
      repObligations q.1.1.1 q.1.1.2.1 :=
    primrec_repObligations.comp (fst.comp (fst.comp fst)) (fst.comp (snd.comp (fst.comp fst)))
  exact (primrec_demandTest.comp (Primrec.pair
    (Primrec.pair (fst.comp (fst.comp fst)) (Primrec.pair hrep (primrec_sideDemands.comp fst)))
    snd)).of_eq fun _ => rfl

end Computability

end LowDimensionalTopology.Exact

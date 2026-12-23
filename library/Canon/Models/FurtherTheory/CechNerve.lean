/-
The Čech nerve of a union of smooth varieties and its weight filtration.
-/
import Canon.Lemmas.FurtherTheory.Grassmannian.ClosedInterior
import Canon.Lemmas.FurtherTheory.Grassmannian.TruncationMap
import Canon.Models.FurtherTheory.SmoothCover

/-!
# The Čech nerve of a union of smooth varieties

Let `Z_1, …, Z_m` be smooth closed subvarieties of a Grassmannian all of whose intersections are
smooth.  The Čech nerve of the map of their disjoint union to their union `Z` is a hypercovering of
`Z` by smooth projective varieties.  A semi-simplicial smooth projective variety over `Z` maps to
it, as each of its points of the level `0` stays in one of the `Z_i` under small moves.  So the
weight filtration of `Z` is read off from the nerve.

## Main definition

* `FurtherTheory.cechNerve`: the nerve, truncated to finitely many levels.

## Main result

* `FurtherTheory.weightFiltration_eq_ker_cechNerve`.
-/

open Module Module.Grassmannian Set Topology AlgebraicTopology

namespace FurtherTheory

attribute [local instance] Grassmannian.classicalTopology

variable {n a m : ℕ} {Z : Fin m → Set (Grassmannian ℂ (Fin n → ℂ) a × Grassmannian ℂ (Fin n → ℂ) 0)}
  {lab : ∀ p : ℕ, (Fin (p + 1) → Fin m) → Grassmannian ℂ (Fin n → ℂ) 1}

/-- The **Čech nerve** of a union of smooth varieties, truncated: the level `p` is the disjoint
union of the intersections of `p + 1` of them, over all families of `p + 1` indices. -/
noncomputable def cechNerve (hZ : ∀ i, IsZariskiClosedPair (Z i))
    (hZ' : ∀ (p : ℕ) (I : Fin (p + 1) → Fin m), IsNonsingularPair (⋂ k, Z (I k)))
    (hlab : ∀ p, Function.Injective (lab p)) (r : ℕ) : SmoothTruncation (⋃ i, Z i) r :=
  coverTruncation (C := fun _ => univ) hZ (fun p I _ => hZ' p I) (fun _ _ _ _ => mem_univ _) hlab
    (subset_iUnion Z) r

variable (hZ : ∀ i, IsZariskiClosedPair (Z i))
  (hZ' : ∀ (p : ℕ) (I : Fin (p + 1) → Fin m), IsNonsingularPair (⋂ k, Z (I k)))
  (hlab : ∀ p, Function.Injective (lab p))
include hZ hZ' hlab

/-- A semi-simplicial smooth projective variety over the union maps to the Čech nerve. -/
theorem exists_comp_eq_cechNerve {r r' : ℕ} (h : r ≤ r') (D : SmoothTruncation (⋃ i, Z i) r) :
    ∃ φ : C(D.Realisation, (cechNerve hZ hZ' hlab r').Realisation),
      (cechNerve hZ hZ' hlab r').realisationMap.comp φ = D.realisationMap := by
  have key : ∀ h : 0 < r, ∃ c : (D.obj ⟨0, h⟩).points → Fin m, IsLocallyConstant c ∧
      ∀ x, (D.toBase ⟨0, h⟩ x).1 ∈ Z (c x) := fun h => by
    obtain ⟨c, hc, hcZ⟩ := exists_isLocallyConstant_mem (D.obj ⟨0, h⟩).isNonsingular (fun i =>
      PairVarietySanity.isZariskiClosedPair_preimage (D.isRegular_toBase ⟨0, h⟩)
        (D.obj ⟨0, h⟩).isZariskiClosed (hZ i)) fun W hW =>
          (mem_iUnion.1 (D.toBase ⟨0, h⟩ ⟨W, hW⟩).2).elim fun i hi => mem_iUnion.2 ⟨i, hW, hi⟩
    exact ⟨c, hc, fun x => (hcZ x).2⟩
  choose c hc hcZ using key
  have hmem : ∀ p hp (x : (D.obj ⟨p, hp⟩).points) k,
      (D.toBase ⟨p, hp⟩ x).1 ∈ Z (vertexValues D c p hp x k) :=
    vertexValues_mem (P := fun i y => y.1 ∈ Z i) D c hcZ
  refine exists_realisation_comp_eq h D (cechNerve hZ hZ' hlab r') (fun p hp x =>
    ⟨((D.toBase ⟨p, hp⟩ x).1.1, lab p (vertexValues D c p hp x)), mem_iUnion.2 ⟨⟨_, mem_univ _⟩,
      fun k => by simpa only [← eq_wholeSpace (D.toBase ⟨p, hp⟩ x).1.2] using! hmem p hp x k, rfl⟩⟩)
    (fun p hp => ?_) (fun p hp i x => ?_) fun p hp x => ?_
  · exact ((continuous_fst.comp (continuous_subtype_val.comp (D.continuous_toBase _))).prodMk
      ((isLocallyConstant_vertexValues D c hc p hp).comp (lab p)).continuous).subtype_mk _
  · refine Subtype.ext (Prod.ext (congrArg (fun y => y.1.1) (D.toBase_face p hp i x)).symm
      (congrArg (lab p) (funext fun k => ?_)))
    rw [vertexValues_face, Function.comp_apply]
    exact congrFun (coverIndex_eq hlab rfl) _
  · exact Subtype.ext (Prod.ext rfl (eq_wholeSpace _).symm)

/-- **The weight filtration of a union of smooth varieties**: a class has weight at most `k` when it
vanishes on the levels `p < i - k` of the Čech nerve. -/
theorem weightFiltration_eq_ker_cechNerve (i k : ℕ) :
    weightFiltration (⋃ i, Z i) (isZariskiClosedPair_iUnion hZ) i k =
      LinearMap.ker
        (singularCohomologyB.map ℚ ℚ i (cechNerve hZ hZ' hlab (i - k)).realisationMap) := by
  refine le_antisymm (iInf_le_of_le (i - k) (iInf_le_of_le le_rfl (iInf_le _ _))) fun c hc => ?_
  refine (Submodule.mem_iInf _).2 fun r => (Submodule.mem_iInf _).2 fun hr =>
    (Submodule.mem_iInf _).2 fun D => ?_
  obtain ⟨φ, hφ⟩ := exists_comp_eq_cechNerve hZ hZ' hlab hr D
  rw [LinearMap.mem_ker] at hc ⊢
  rw [← hφ, singularCohomologyB.map_comp, LinearMap.comp_apply, hc, map_zero]

end FurtherTheory

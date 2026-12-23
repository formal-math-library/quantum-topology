import Canon.Other.Proofs.Knot.SurgeryCoefficient
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CoreComplementHomology
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ChainVolume.Basic
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GroupCocycle
import Canon.Other.Proofs.Lemmas.Topology.SphereConnectivity

/-!
# The peripheral chain of a knot

The complement of a knot in the sphere has no second homology, so the classes of the pairs
`(m, l)` and `(l, m)` of meridian and longitude in the bar chains of the knot group modulo
boundaries are equal: the cocycle with values in this quotient is symmetric on the pair. A chain
that realises the equality is a peripheral chain of multiplicity one.

## Main results

* `Canon.exists_isPeripheralChain_of_subsingleton`
* `Canon.IsTube.exists_isPeripheralChain`
-/

noncomputable section

open Topology
open scoped Manifold

namespace Canon

section Group

variable (G : Type) [Group G]

/-- The boundary of bar three-chains, with trivial coefficients. -/
def barBoundary : ((G × G × G) →₀ ℤ) →+ ((G × G) →₀ ℤ) :=
  Finsupp.liftAddHom fun t => zmultiplesHom ((G × G) →₀ ℤ)
    (Finsupp.single (t.2.1, t.2.2) 1 - Finsupp.single (t.1 * t.2.1, t.2.2) 1 +
      Finsupp.single (t.1, t.2.1 * t.2.2) 1 - Finsupp.single (t.1, t.2.1) 1)

variable {G}

theorem barBoundary_single (g h k : G) :
    barBoundary G (Finsupp.single (g, h, k) 1) =
      Finsupp.single (h, k) 1 - Finsupp.single (g * h, k) 1 +
        Finsupp.single (g, h * k) 1 - Finsupp.single (g, h) 1 := by
  simp [barBoundary]

/-- A bar three-chain with boundary `(m, l) - (l, m)` gives, with vertices at the partial
products, a peripheral chain of multiplicity one. -/
theorem isPeripheralChain_mapDomain {m l : G} {b : (G × G × G) →₀ ℤ}
    (hb : barBoundary G b = Finsupp.single (m, l) 1 - Finsupp.single (l, m) 1) :
    IsPeripheralChain m l
      (b.mapDomain fun t => ![1, t.1, t.1 * t.2.1, t.1 * t.2.1 * t.2.2]) 1 := by
  intro f hf
  let F : ((G × G) →₀ ℤ) →+ ℝ :=
    Finsupp.liftAddHom fun p => zmultiplesHom ℝ (f ![1, p.1, p.1 * p.2])
  have hF : ∀ p : G × G, F (Finsupp.single p 1) = f ![1, p.1, p.1 * p.2] := fun p => by simp [F]
  -- left translation turns the face that leaves out the first vertex into a bar pair
  have h0 : ∀ g h k : G, f ![g, g * h, g * h * k] = f ![1, h, h * k] := fun g h k => by
    rw [← hf g ![1, h, h * k]]
    congr 1
    ext i
    fin_cases i <;> simp [mul_assoc]
  have hface : ∀ t : G × G × G,
      (∑ i : Fin 4, (-1 : ℝ) ^ (i : ℕ) *
        f (![1, t.1, t.1 * t.2.1, t.1 * t.2.1 * t.2.2] ∘ i.succAbove)) =
        F (barBoundary G (Finsupp.single t 1)) := by
    rintro ⟨g, h, k⟩
    simp only [barBoundary_single, map_sub, map_add, hF]
    have e : ∀ p q r s : G, ![p, q, r, s] ∘ (0 : Fin 4).succAbove = ![q, r, s] ∧
        ![p, q, r, s] ∘ (1 : Fin 4).succAbove = ![p, r, s] ∧
        ![p, q, r, s] ∘ (2 : Fin 4).succAbove = ![p, q, s] ∧
        ![p, q, r, s] ∘ (3 : Fin 4).succAbove = ![p, q, r] :=
      fun p q r s => ⟨by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl,
        by ext i; fin_cases i <;> rfl, by ext i; fin_cases i <;> rfl⟩
    obtain ⟨e0, e1, e2, e3⟩ := e 1 g (g * h) (g * h * k)
    rw [Fin.sum_univ_four, e0, e1, e2, e3, h0, mul_assoc g h k]
    simp
    ring
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
  have hsum : (b.sum fun t n => (n : ℝ) * F (barBoundary G (Finsupp.single t 1))) =
      F (barBoundary G b) := by
    conv_rhs => rw [← Finsupp.sum_single b]
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun t _ => ?_
    rw [← zsmul_eq_mul, ← map_zsmul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  simp only [hface]
  rw [hsum, hb, map_sub, hF, hF, Nat.cast_one, one_mul]

end Group

/-- In a path-connected space without second homology the two coordinate loops of a map of the
torus have a peripheral chain of multiplicity one. -/
theorem exists_isPeripheralChain_of_subsingleton {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] [Subsingleton (singularHomology 2 X)] (F : C(Circle × Circle, X)) :
    ∃ c : (Fin 4 → FundamentalGroup X (F (1, 1))) →₀ ℤ,
      IsPeripheralChain (G := FundamentalGroup X (F (1, 1)))
        (curveClass (F.comp ⟨fun w => (1, w), by fun_prop⟩))
        (curveClass (F.comp ⟨fun z => (z, 1), by fun_prop⟩)) c 1 := by
  let Q := ((FundamentalGroup X (F (1, 1)) × FundamentalGroup X (F (1, 1))) →₀ ℤ) ⧸
    (barBoundary (FundamentalGroup X (F (1, 1)))).range
  let φ : FundamentalGroup X (F (1, 1)) → FundamentalGroup X (F (1, 1)) → Q :=
    fun g h => QuotientAddGroup.mk (Finsupp.single (g, h) 1)
  have hφ : ∀ g h k, φ h k - φ (g * h) k + φ g (h * k) - φ g h = 0 := fun g h k =>
    (QuotientAddGroup.eq_zero_iff _).2 ⟨Finsupp.single (g, h, k) 1, barBoundary_single g h k⟩
  have h := GroupCocycle.apply_comm_of_torus F hφ
  obtain ⟨b, hb⟩ := QuotientAddGroup.eq_iff_sub_mem.1 h.symm
  exact ⟨_, isPeripheralChain_mapDomain hb⟩

/-- The meridian and the longitude of a tube in the sphere have a peripheral chain of
multiplicity one. -/
theorem IsTube.exists_isPeripheralChain {τ : SolidTorus → SphereThree} (hτ : IsTube τ) :
    ∃ c, IsPeripheralChain hτ.meridianClass hτ.longitudeClass c 1 := by
  have : SimplyConnectedSpace SphereThree := simplyConnectedSpace_sphere (by simp)
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) SphereThree
  have := isPathConnected_iff_pathConnectedSpace.1 hτ.isPathConnected_compl_tubeCore
  have := hτ.subsingleton_singularHomology_compl_tubeCore (n := 2) le_rfl
  exact exists_isPeripheralChain_of_subsingleton hτ.torusToCompl

end Canon

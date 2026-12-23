/-
Signed coefficients from one class in every system of orientations.
-/
import Canon.Lemmas.Supplements.TriangleRatio.AllFamilies
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.SignedLevelCount
import Canon.Lemmas.StatementNotions.SignedTriangleMap.DataSystems

/-!
# Signed coefficients from one class in every system

Let one class alone, of index zero, have its multiplicity at a point and no negative multiplicity at
points that see the discs, and let the complex structure have one immersed triangle in it, from
which no disc can split off.  Then in every system of orientations for the families with given paths
at the vertices the signed coefficient of the triangle map is one unit for all regular families.

## Main results

* `Supplements.TriangleRatio.exists_units_levelCount`: the unit.
-/

open Complex Set Metric HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open FurtherNotions.UnbrokenTriangles StatementNotions
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Supplements.TriangleRatio

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {𝒥ab 𝒥bc 𝒥ac :
    Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}

/-- **One unit in every system**: the signed coefficient of all regular families. -/
theorem exists_units_levelCount (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface}
    (hP : SeesDiscs D i j l P) {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {k : D.TriClass x y v} {z : D.Surface} (hz : z ∉ ⋃ a, familySet D.curve a) {n : ℤ}
    (hn : IsTriangleMultiplicity z k n)
    (huniq : ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      IsTriangleMultiplicity z ψ n → (∀ s ∈ P, ∀ m, IsTriangleMultiplicity s ψ m → 0 ≤ m) → ψ = k)
    (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) k = {u})
    (Λ : ImmersedTriangle (D.curve i) (D.curve j) (D.curve l) u)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (τ : TriangleOrientation oab obc oac Jab Jbc Jac (families Δ i j l Jab Jbc Jac) G) :
    ∃ c : ℤˣ, ∀ K ∈ families Δ i j l Jab Jbc Jac,
      (∀ w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 w) → τ.levelCount z K x y v n = c := by
  obtain ⟨_, _, _, h⟩ := exists_tamed_systems D hij hjl hil
  obtain ⟨o⟩ := h Jab (isTamedPath_of_mem Δ hij hab) Jbc (isTamedPath_of_mem Δ hjl hbc) Jac ∅
    subsingleton_empty
  obtain ⟨c, -, hc⟩ := FurtherNotions.UnbrokenTriangles.exists_units_levelCount Δ hij hjl hil hP hz hn
    huniq o hk hu Λ hp hp'
  have hμ := isTriangleIndex_of_immersed hu Λ
  let o' := restrictTriangles o subset_rfl subset_rfl subset_rfl
    (𝒦 := families Δ i j l Jab Jbc Jac) (fun _ => isTamedTriangleFamily_of_mem Δ) o.degree_eq_zero
  obtain ⟨ε, hε⟩ := exists_triangleSign_eq_mul Δ hij hjl hil hab hbc hac o' τ k
  refine ⟨ε * c, fun K hK hreg => ?_⟩
  obtain ⟨T, hT⟩ := id hK
  rw [levelCount_eq_finsum Δ hij hjl hil hP hz hn huniq τ hμ hT, Units.val_mul,
    ← hc ![Jab, Jbc, Jac] T K (Fin.forall_fin_succ.2 ⟨hab, Fin.forall_fin_succ.2
      ⟨hbc, Fin.forall_fin_one.2 hac⟩⟩) hT hreg,
    ← show o'.levelCount z K x y v n = o.levelCount z K x y v n from
      signedCount_restrictTriangles o _ _ _ _ _ hK _,
    levelCount_eq_finsum Δ hij hjl hil hP hz hn huniq o' hμ hT]
  simp only [hε K hK, mul_finsum_mem]

end Supplements.TriangleRatio

end

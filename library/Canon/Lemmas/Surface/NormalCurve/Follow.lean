/-
Normal multicurves of an ideal triangulation: the curves of two normal systems with the same
numbers of points on the edges correspond to each other.
-/
import Canon.Lemmas.Surface.NormalCurve.PartnerBijection
import Canon.Lemmas.Surface.NormalCurve.PartnerCurve
import Canon.Lemmas.Surface.NormalCurve.PartnerSurjection
import Canon.Lemmas.Surface.NormalCurve.Track

/-!
# Following the curves of two normal systems

For the uniqueness of the normal position of a multicurve with given numbers of points on the
edges (Bonahon–Wong, *Quantum traces*, Proposition 29).  Let two normal curve systems, cut at
the edges, have the same numbers of points on every side of every face.  The pieces of a normal
system in a face are paired as these numbers force it, and across an edge the rank of a point
is reversed.  So a curve of the first system and the curve of the second system through the
point of the same rank on the same side, run in the right direction, pass through the same
faces and sides, at points of the same ranks: they are aligned
(`Surface.IdealTriangulation.IsAligned`).  This partner map is a bijection of the curves of the
two systems.

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_isAligned`: every curve of the first system
  is aligned with a curve of the second, run forwards or backwards.
* `Surface.IdealTriangulation.IsNormalSystem.exists_equiv_isAligned`: the curves of the two
  systems correspond bijectively, each curve being aligned with its partner, run forwards or
  backwards.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {F E : Type*}
  {lam : IdealTriangulation S F E} {n n' : ℕ} {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S}
  {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F} {a b : Fin n → ℤ → Fin 3}
  {y : Fin n → ℤ → ℝ → Fin 3 → ℝ} {m' : Fin n' → ℕ} {t' : Fin n' → ℤ → ℝ}
  {f' : Fin n' → ℤ → F} {a' b' : Fin n' → ℤ → Fin 3} {y' : Fin n' → ℤ → ℝ → Fin 3 → ℝ}

/-- Every curve of the first of two cut normal systems with the same numbers of points on the
sides of the faces is aligned with a curve of the second, run forwards or backwards. -/
theorem IsNormalSystem.exists_isAligned (hn : lam.IsNormalSystem γ)
    (hn' : lam.IsNormalSystem γ')
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (m' i) (t' i) (f' i) (a' i) (b' i) (y' i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard =
      (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) (i : Fin n) :
    ∃ (i' : Fin n') (ε : ℝ) (t'' : ℤ → ℝ) (y'' : ℤ → ℝ → Fin 3 → ℝ), (ε = 1 ∨ ε = -1) ∧
      lam.IsAligned (⋃ i, range (γ i)) (⋃ i, range (γ' i)) (γ i) (fun s => γ' i' (ε * s))
        (m i) (t i) t'' (f i) (a i) (b i) (y i) y'' := by
  obtain ⟨i', ε, t'', f'', a'', b'', y'', hε, hcut, hF', h0f, h0a, h0⟩ :=
    hn'.exists_isCutStructure_rank_eq hcs hcs' hN i
  have hC : range (γ i) ⊆ ⋃ i, range (γ i) := subset_iUnion (fun i => range (γ i)) i
  have hC' : (range fun s => γ' i' (ε * s)) ⊆ ⋃ i, range (γ' i) := by
    rw [range_mul_eq hε]
    exact subset_iUnion (fun i => range (γ' i)) i'
  obtain ⟨hm, rfl, rfl, rfl, hs, hst⟩ := (hcs i).track hcut hC hC'
    (fun s s' hss => by
      obtain ⟨-, K, hK⟩ := hn.eq_imp i i s s' hss
      exact ⟨K, hK⟩)
    (fun s s' hss => hn'.toIsCurveSystem.eq_add_int_of_mul i' hε s s' hss)
    (IsNormalSystem.finite_sideParams hcs) (IsNormalSystem.finite_sideParams hcs') hN
    (fun j => (hn.isForcedPair hcs i j).1) hF' h0f h0a h0
  exact ⟨i', ε, t'', y'', hε, hcs i, hm ▸ hcut, hs, hst⟩

/-- **The curves of two normal systems with the same numbers of points correspond.**  If two
cut normal curve systems have the same numbers of points on every side of every face, then
their curves correspond bijectively, each curve of the first system being aligned with its
partner in the second, run forwards or backwards: the two run through the same faces and
sides, at points of the same ranks. -/
theorem IsNormalSystem.exists_equiv_isAligned (hn : lam.IsNormalSystem γ)
    (hn' : lam.IsNormalSystem γ')
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i))
    (hcs' : ∀ i, lam.IsCutStructure (γ' i) (m' i) (t' i) (f' i) (a' i) (b' i) (y' i))
    (hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard =
      (lam.sideParams (⋃ i, range (γ' i)) g k).ncard) :
    ∃ (σ : Fin n ≃ Fin n') (ε : Fin n → ℝ) (t'' : Fin n → ℤ → ℝ)
      (y'' : Fin n → ℤ → ℝ → Fin 3 → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i, lam.IsAligned (⋃ i, range (γ i)) (⋃ i, range (γ' i)) (γ i)
        (fun s => γ' (σ i) (ε i * s)) (m i) (t i) (t'' i) (f i) (a i) (b i) (y i) (y'' i) := by
  choose σ ε t'' y'' hε hal using fun i => hn.exists_isAligned hn' hcs hcs' hN i
  have hinj : Function.Injective σ :=
    IsAligned.injective hn.toIsCurveSystem (IsNormalSystem.finite_sideParams hcs) hε hal
  have hsurj : Function.Surjective σ := IsAligned.surjective hn'.toIsCurveSystem hcs' hN hal
  exact ⟨Equiv.ofBijective σ ⟨hinj, hsurj⟩, ε, t'', y'', hε, hal⟩

end IdealTriangulation

end Surface

/-
The second map of the surgery triangle of a frame, with absolute signs.
-/
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.SurgeryModels
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.TopCharacters
import Canon.Lemmas.RefinedNotions.SignedTriangle.Proofs.TwistedModels

/-!
# The second map of the surgery triangle of a frame

For small widths the tops of the surgery triangle cancel after a twist that changes the first
complex by signs of its generators only.  So where this complex is exact for the absolute signs the
second map is bijective on homology.

## Main result

* `RefinedNotions.SignedNaturality.exists_bijective_second`: the second map for small widths.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open Bruschlinsky Manifold3
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal Manifold Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] [Nonempty S] {t : ℕ} {F : TriangleFrame S t} {Q K : Set S}
  {circ : S → Fin (t + 1)} {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ}
  {q : S → ZMod 4 → S}

/-- **The second map for small widths.**  Let some map to the circle wind around the meridian, but
around no lower circle and no tunnel.  In every model of small width there are regular paths, as
near to the complex structure as one likes and with any generic properties, such that the second map
with absolute signs is bijective on homology wherever the first complex is exact. -/
theorem exists_bijective_second (hS : _root_.Surface.IsOfType S (t + 1) 0 0)
    (hcoarse : ∀ φ, IsPeriodicDomain univ (circleSet F.lower) (circleSet F.coarseSystem) {F.base}
      φ → (∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), 0 ≤ φ v) →
      ∀ v ∈ univ \ (circleSet F.lower ∪ circleSet F.coarseSystem), φ v = 0)
    (hfar : HS.IsFarData F.lower F.coarseSystem Q K circ lo hi ch q) :
    ∃ ε₀ > 0, ∀ ε (hε : 0 < ε) (hε' : ε ≤ 1), ε < ε₀ →
      ∀ (h : F.IsSmall Q K circ lo hi ch q hε hε')
        (hc : ∀ i, i ≠ 0 → IsPreconnected (circleSet (F.families hε hε' i))ᶜ),
        let M := F.quadruple h hS hc
        M.IsAdmissible → ∀ (Δ : MultiAnalyticData M) z O g, TriangleModel Δ F.coarseSystem Q K circ
            lo hi ch q z O (h.topFirst hS hc) (h.topSecond hS hc) g →
          (∃ V : C(S, Circle), (∀ l ∈ windingSpan (range (range ∘ F.lower)), l (cls V) = 0) ∧
            (∀ l ∈ windingSpan (range fun i => range (graphCircle (F.band i) 0)), l (cls V) = 0) ∧
            ∃ l ∈ windingSpan {range (graphCircle F.meridianChart 0)}, l (cls V) ≠ 0) →
          ∀ (m : Fin M.k), ∀ O' ∈ 𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d)),
          ∀ R : ∀ i j : Fin 4, i < j → M.PathOn → Prop,
            (∀ i j (hij : i < j), (Δ.pairData i j hij.ne).HoldsForGenericPath (R i j hij)) →
          ∃ J : Fin 4 → Fin 4 → M.PathOn, (∀ i j (hij : i < j),
              Δ.IsRegularPath 3 i j hij.ne (J i j) ∧ J i j ∈ O' ∧ R i j hij (J i j)) ∧
            ∀ (S₁ : Set (M.Generator 0 1)) (S₂ : Set (M.Generator 0 2))
                (S₃ : Set (M.Generator 0 3)),
              (∀ x v, Nonempty (M.TriClass x (h.topFirst hS hc) v) → (x ∈ S₁ ↔ v ∈ S₂)) →
              (∀ v y, Nonempty (M.TriClass v (h.topSecond hS hc) y) → (v ∈ S₂ ↔ y ∈ S₃)) →
              IsClassClosed (M.pair 0 1 (by decide)) S₁ →
              IsClassClosed (M.pair 0 2 (by decide)) S₂ →
              IsClassClosed (M.pair 0 3 (by decide)) S₃ →
              let σ := absoluteRule M.Surface M.d
              Function.Exact (σ.differential m (J 0 1) S₁) (σ.differential m (J 0 1) S₁) →
              ∃ L, Δ.IsRegularFamily 3 J 0 2 3 L ∧
                let f := matrixMap fun (v : S₂) (y : S₃) =>
                  σ.triangles m L v.1 (h.topSecond hS hc) y.1
                (∀ b, σ.differential m (J 0 2) S₂ b = 0 →
                  f b ∈ LinearMap.range (σ.differential m (J 0 3) S₃) →
                    b ∈ LinearMap.range (σ.differential m (J 0 2) S₂)) ∧
                ∀ c, σ.differential m (J 0 3) S₃ c = 0 →
                  ∃ b, σ.differential m (J 0 2) S₂ b = 0 ∧ f b = c := by
  obtain ⟨ε₁, hε₁, hmodel⟩ := exists_isSurgeryModel F hS hcoarse hfar
  refine ⟨min ε₁ (1 / 8), by positivity, ?_⟩
  intro ε hε hε' hlt h hc M hM Δ z O g T hV m O' hO' R hR
  obtain ⟨V, hV₁, hV₂, hV₃⟩ := hV
  obtain ⟨χ, hχ, h₂, h₃, ht, hu⟩ := exists_isTopCharacter h (hlt.trans_le (min_le_right _ _)) hS
  obtain ⟨u, hu⟩ := hu V hV₁ hV₂ hV₃
  obtain ⟨J, χ', hJ, hχ', H⟩ := hmodel ε hε hε' (hlt.trans_le (min_le_left _ _)) h hc Δ g
    T.windows m χ hχ O' hO' R hR
  refine ⟨J, fun i j hij => ⟨H.path i j hij, hJ i j hij⟩, fun S₁ S₂ S₃ h₁₂ h₂₃ c₁ c₂ c₃ h0 => ?_⟩
  rcases hχ' with rfl | rfl
  · exact H.exists_bijective_absolute T rfl hM (u := 1) (fun _ _ _ => (mul_one 1).symm)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) h₁₂ h₂₃ c₁ c₂ c₃ h0
  · exact H.exists_bijective_absolute T rfl hM (u := u) (fun _ _ φ => hu φ) (fun _ _ φ => h₂ φ)
      (fun _ _ φ => h₃ φ) (fun x v ψ => ht x _ v ψ) h₁₂ h₂₃ c₁ c₂ c₃ h0

end RefinedNotions.SignedNaturality

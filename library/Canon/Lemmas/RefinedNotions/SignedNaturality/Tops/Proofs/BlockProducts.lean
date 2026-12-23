/-
Products of signed triangles on a block keep the degree.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.HatSettings
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.MarkedHomology
import Canon.Lemmas.RefinedNotions.SignedNaturality.Tops.UnitDiagonal
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ModelTriples

/-!
# Degrees of signed products

On a block, whose families are joined by isotopies and handleslides, the signed triangles make
products of the chains of torsion generators that add the degrees, less half the number of circles.
So a cycle of that degree in the second corner gives maps of the homology in each degree.

## Main definitions

* `RefinedNotions.SignedNaturality.degreeChains`: the chains of one degree.

## Main results

* `RefinedNotions.SignedNaturality.SignRule.degree_of_triangles_ne_zero`: the degrees of the corners.
* `RefinedNotions.SignedNaturality.SignRule.IsLawful.isMarkedMap_right`: the maps.
-/

open Set HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality (HasProductDegree isTorsionAt_iff_isTorsionGenerator)
open FloerTheory.AbsoluteGrading (PointedDegree IsMoveDegree)
open FurtherProofs.FloerNaturality
open scoped ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N} {δ : PointedDegree}

/-- The chains of the torsion generators of degree `e`. -/
def degreeChains (δ : PointedDegree) {D : MultiDiagram N} (m : Fin D.k) {i j : Fin N} (hij : i ≠ j)
    (e : ℚ) : Submodule ℤ (torsionGenerators D m i j →₀ ℤ) :=
  Finsupp.supported ℤ ℤ {x | δ (D.pair i j hij) x.1 = e}

namespace SignRule

variable {σ : SignRule D.Surface D.d} (hB : IsBlock D) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}

include hB

/-- **The degrees of the corners of a triangle.** -/
theorem degree_of_triangles_ne_zero (hp : HasProductDegree δ) {K : D.FamilyOn}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (hx : x ∈ torsionGenerators D m i j) (hy : y ∈ torsionGenerators D m j l)
    (h : σ.triangles m K x y v ≠ 0) : v ∈ torsionGenerators D m i l ∧
      δ (D.pair i l hil) v = δ (D.pair i j hij) x + (δ (D.pair j l hjl) y - D.d / 2) := by
  obtain ⟨u, ψ, hw, hμ, -⟩ := nonempty_rigidTriangles hB.k_eq hij hjl hil h
  obtain ⟨hvt, hvd⟩ := hp (D.pair i j hij) (isDiagramFamily_curve D hij i)
    (isDiagramFamily_curve D hij j) (isDiagramFamily_curve D hij l) (D.transverse i j hij)
    (D.transverse j l hjl) (D.transverse i l hil) m x y v ψ 0 0 hB.k_eq
    (D.no_triple_point i j l hij hjl hil)
    (windingSpan_eq_of_systemsJoined (hB.joined j l))
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair i j hij) hB.k_eq m x).2 hx)
    ((isTorsionAt_iff_isTorsionGenerator (E := D.pair j l hjl) hB.k_eq m y).2 hy)
    ((hμ 0).2 rfl) ((hw m 0).2 rfl)
  refine ⟨(isTorsionAt_iff_isTorsionGenerator (E := D.pair i l hil) hB.k_eq m v).1 hvt, ?_⟩
  have e : δ (D.pair i l hil) v - δ (D.pair i j hij) x =
    δ (D.pair j l hjl) y - (D.d : ℚ) / 2 - ((0 - 2 * 0 : ℤ) : ℚ) := hvd
  push_cast at e
  linarith

/-- **The degree of a product.** -/
theorem product_mem_degreeChains (hp : HasProductDegree δ) {K : D.FamilyOn} {e e' : ℚ}
    {s : torsionGenerators D m i j →₀ ℤ} {t : torsionGenerators D m j l →₀ ℤ}
    (hs : s ∈ degreeChains δ m hij e) (ht : t ∈ degreeChains δ m hjl e') :
    σ.product m K _ _ (torsionGenerators D m i l) s t ∈
      degreeChains δ m hil (e + (e' - D.d / 2)) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  refine (Finsupp.mem_supported' _ _).2 fun v hv => ?_
  rw [product, productMap_apply]
  refine finsum_eq_zero_of_forall_eq_zero fun x => ?_
  rw [matrixMap_apply]
  by_cases hx : δ (D.pair i j hij) x.1 = e
  · refine mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun y => ?_)
    by_cases hy : δ (D.pair j l hjl) y.1 = e'
    · refine mul_eq_zero_of_right _ (by_contra fun hne => hv ?_)
      rw [mem_ofPred_eq, (degree_of_triangles_ne_zero (hij := hij) (hjl := hjl) hB hp x.2 y.2
        hne).2, hx, hy]
    · rw [(Finsupp.mem_supported' _ _).1 ht y hy, zero_mul]
  · rw [(Finsupp.mem_supported' _ _).1 hs x hx, zero_mul]

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D} (hσ : σ.IsLawful m)
  (hp : HasProductDegree δ) {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
  (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
  (h₃ : Δ.IsRegularPath 3 i l hil (J i l)) (hK : Δ.IsRegularFamily 3 J i j l K)

include hσ hp h₁ h₂ h₃ hK

/-- **A cycle in the second corner** whose degree is half the number of circles gives maps of the
homology in each degree. -/
theorem IsLawful.isMarkedMap_right {t : torsionGenerators D m j l →₀ ℤ}
    (ht : t ∈ degreeChains δ m hjl (D.d / 2)) (ht0 : σ.differential m (J j l) _ t = 0) (e : ℚ) :
    IsMarkedMap (σ.differential m (J i j) _) (degreeChains δ m hij e)
      (σ.differential m (J i l) _) (degreeChains δ m hil e)
      ((σ.product m K _ _ (torsionGenerators D m i l)).flip t) := by
  have hd := fun s => hσ.differential_product_right hB.k_eq hB.isAdmissible h₁ h₂ h₃ hK
    (isClassClosed_torsionGenerators m hij) (isClassClosed_torsionGenerators m hjl)
    (isClassClosed_torsionGenerators m hil) s ht0
  refine ⟨fun {s} hs _ => ?_, fun {s} _ hs0 => ?_, ?_⟩
  · have := product_mem_degreeChains (σ := σ) (K := K) (hil := hil) hB hp hs ht
    rwa [sub_self, add_zero] at this
  · rw [LinearMap.flip_apply, hd, hs0, map_zero, LinearMap.zero_apply]
  · rintro _ - - ⟨b, rfl⟩
    exact ⟨_, hd b⟩

/-- **Products of cycles** whose degree is half the number of circles. -/
theorem IsLawful.isMarkedProduct : IsMarkedProduct (σ.differential m (J i j) _)
    (degreeChains δ m hij (D.d / 2)) (σ.differential m (J j l) _) (degreeChains δ m hjl (D.d / 2))
    (σ.differential m (J i l) _) (degreeChains δ m hil (D.d / 2))
    (σ.product m K _ _ (torsionGenerators D m i l)) where
  left {s} hs hs0 := by
    have hd := fun t => hσ.differential_product_left hB.k_eq hB.isAdmissible h₁ h₂ h₃ hK
      (isClassClosed_torsionGenerators m hij) (isClassClosed_torsionGenerators m hjl)
      (isClassClosed_torsionGenerators m hil) hs0 t
    refine ⟨fun {t} ht ht0 => ?_, fun {t} ht ht0 => ?_, ?_⟩
    · exact (hσ.isMarkedMap_right hB hp h₁ h₂ h₃ hK ht ht0 _).mem hs hs0
    · exact (hσ.isMarkedMap_right hB hp h₁ h₂ h₃ hK ht ht0 _).map_eq_zero hs hs0
    · rintro _ - - ⟨b, rfl⟩
      exact ⟨_, hd b⟩
  right {t} ht ht0 := hσ.isMarkedMap_right hB hp h₁ h₂ h₃ hK ht ht0 _

end SignRule

section Four

variable {o : Fin N} {σ : SignRule D.Surface D.d} [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}
  {hij : i ≠ j} {hjl : j ≠ l} {hlo : l ≠ o} {hil : i ≠ l} {hjo : j ≠ o} {hio : i ≠ o}
  {J : Fin N → Fin N → D.PathOn} {K₁ K₂ K₃ K₄ : D.FamilyOn}

/-- **Products of cycles are associative** up to boundaries and signs. -/
theorem SignRule.IsLawful.exists_assoc (hσ : σ.IsLawful m) (hB : IsBlock D)
    (h₁ : Δ.IsRegularPath 3 i j hij (J i j)) (h₂ : Δ.IsRegularPath 3 j l hjl (J j l))
    (h₃ : Δ.IsRegularPath 3 l o hlo (J l o)) (h₄ : Δ.IsRegularPath 3 i l hil (J i l))
    (h₅ : Δ.IsRegularPath 3 j o hjo (J j o)) (h₆ : Δ.IsRegularPath 3 i o hio (J i o))
    (hK₁ : Δ.IsRegularFamily 3 J i j l K₁) (hK₂ : Δ.IsRegularFamily 3 J i l o K₂)
    (hK₃ : Δ.IsRegularFamily 3 J j l o K₃) (hK₄ : Δ.IsRegularFamily 3 J i j o K₄) :
    ∃ μ : ℤˣ, ∀ (s : torsionGenerators D m i j →₀ ℤ) (t : torsionGenerators D m j l →₀ ℤ)
      (u : torsionGenerators D m l o →₀ ℤ), σ.differential m (J i j) _ s = 0 →
        σ.differential m (J j l) _ t = 0 → σ.differential m (J l o) _ u = 0 →
          σ.product m K₂ (torsionGenerators D m i l) _ (torsionGenerators D m i o)
              (σ.product m K₁ _ _ _ s t) u +
            μ • σ.product m K₄ _ (torsionGenerators D m j o) _ s
              (σ.product m K₃ _ _ _ t ((σ.involution _ ^ D.d) u)) ∈
          LinearMap.range (σ.differential m (J i o) _) := by
  have hT : FurtherTheory.FloerNaturality.IsBlock D univ := fun a _ b _ =>
    windingSpan_eq_of_systemsJoined (hB.joined a b)
  exact hσ.exists_add_smul_mem_range hB.k_eq hij hjl hlo hil hjo hio h₁ h₂ h₃ h₄ h₅ h₆ hK₁ hK₂ hK₃
    hK₄ (isClassClosed_torsionGenerators m hij) (isClassClosed_torsionGenerators m hjl)
    (isClassClosed_torsionGenerators m hlo) (isClassClosed_torsionGenerators m hio)
    (fun x hx y hy _ _ _ _ p ⟨ψ⟩ _ => (mem_torsionGenerators_iff hB.k_eq m hij hjl hil hT
      (mem_univ _) (mem_univ _) hy ψ).1 hx)
    (fun _ _ y hy z hz _ _ q ⟨ψ⟩ _ => (mem_torsionGenerators_iff hB.k_eq m hjl hlo hjo hT
      (mem_univ _) (mem_univ _) hz ψ).1 hy)
    fun x _ y _ z _ v _ => hasRectangleAntichain_of_isAdmissible hB.isAdmissible hij hjl hlo hio x y
      z v

end Four

end RefinedNotions.SignedNaturality

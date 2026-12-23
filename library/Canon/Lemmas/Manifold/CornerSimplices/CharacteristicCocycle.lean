/-
Characteristic cocycles on simplices that may leave the boundary transversally.
-/
import Canon.ChernSimons.Classical.Operations
import Canon.Lemmas.Manifold.CornerSimplices.Characters
import Canon.Lemmas.StatementNotions.CurveArea.NullChain

/-!
# Characteristic cocycles and simplices smooth on the closed simplex

The characteristic cocycle `(f^*c, f^*h + η, w(Ω))` of a connection has cochains on the simplices
which extend to smooth maps of open sets.  If `c` and `h` are extended to all simplices of the
universal base that are smooth on the closed simplex, with `δh = w(Ω) - c`, the same formulas give
cochains on all such simplices, with the same equation and the same differential character.  There
are such extensions by `Manifold.DeRhamPeriods.exists_cochains_closedSmoothChains`.

## Main results

* `FurtherTheory.CharacteristicCocycle.extends_closedSmoothChains`: the extension of the cocycle.
* `ChernSimons.comp_inclCycles_eq_pullbackCharacter_iff`: the extension of the character.
-/

open Bundle Manifold Manifold.DeRhamPeriods SingularSubdivision StatementNotions.CurveArea
open scoped Manifold ContDiff

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : ChernSimons.UniversalData I G ξ lam}
  {EX HX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace HX]
  {IX : ModelWithCorners ℝ EX HX} {X : Type} [TopologicalSpace X] [ChartedSpace HX X]
  [IsManifold IX ∞ X] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} {P : PrincipalBundle.{0} G X}
  [ChartedSpace HP P.E] [IsManifold IP ∞ P.E] {hP : P.IsSmooth IX I IP}
  {A : ∀ p : P.E, TangentSpace IP p →L[ℝ] GroupLieAlgebra I G} {hA : P.IsConnection I IP hP A}

namespace FurtherTheory.CharacteristicCocycle

variable {n : ℕ} {γ : AlgebraicTopology.singularCohomologyB ℤ BG ℤ (n + 1)}
  {u : UniversalCocycle D γ} (x : CharacteristicCocycle D hA u)

/-- The map of bases as a continuous map. -/
def baseMap : C(X, D.B) := ⟨x.base, x.contMDiff_base.continuous⟩

/-- The map of bases keeps the chains of simplices that are smooth on the closed simplex. -/
theorem push_baseMap_mem_closedSmoothChains {k : ℕ} {C : SChain X k}
    (hC : C ∈ closedSmoothChains IX X k) :
    push x.baseMap k C ∈ closedSmoothChains D.IB D.B k := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτ)
  obtain ⟨g, hg, hgσ⟩ := hC hσ
  exact ⟨x.base ∘ g, x.contMDiff_base.comp_contMDiffOn hg, fun t => congrArg x.base (hgσ t)⟩

variable {c : SChain D.B (n + 1) →ₗ[ℤ] ℤ} {h : SChain D.B n →ₗ[ℤ] ℝ}

/-- The formula for the real cochain, on a smooth chain. -/
theorem cochain_toSChain (hh : ∀ C, h (toSChain n C) = u.cochain C)
    (C : SmoothSimplex IX X n →₀ ℤ) :
    h (push x.baseMap n (toSChain n C)) + formIntegral IX x.transgression (toSChain n C) =
      x.cochain C := by
  rw [baseMap, ← toSChain_pushChain x.contMDiff_base, hh, formIntegral_toSChain, x.cochain_eq]

/-- **Characteristic cocycles on simplices smooth on the closed simplex.**  If the universal
cochains are extended to all such simplices, with the same equation, then the formulas for the
characteristic cocycle extend its cochains, with the same equation. -/
theorem extends_closedSmoothChains (hc : ∀ C, c (toSChain (n + 1) C) = u.cocycle.1 C)
    (hh : ∀ C, h (toSChain n C) = u.cochain C)
    (hδ : ∀ C ∈ closedSmoothChains D.IB D.B (n + 1),
      h (sbdry D.B n C) = formIntegral D.IB u.curvature C - (c C : ℝ)) :
    (∀ C, c (push x.baseMap (n + 1) (toSChain (n + 1) C)) = x.cocycle.1 C) ∧
      (∀ C, h (push x.baseMap n (toSChain n C)) + formIntegral IX x.transgression (toSChain n C) =
        x.cochain C) ∧
      ∀ C ∈ closedSmoothChains IX X (n + 1),
        h (push x.baseMap n (sbdry X n C)) + formIntegral IX x.transgression (sbdry X n C) =
          formIntegral IX x.curvature C - (c (push x.baseMap (n + 1) C) : ℝ) := by
  have h₁ (C) : c (push x.baseMap (n + 1) (toSChain (n + 1) C)) = x.cocycle.1 C := by
    rw [baseMap, ← toSChain_pushChain x.contMDiff_base, hc, x.cocycle_eq]
  have h₂ := x.cochain_toSChain hh
  refine ⟨h₁, h₂, fun C hC => ?_⟩
  obtain ⟨d, hd⟩ := exists_toSChain_eq (flattenChain_mem_smoothChains hC)
  have hx := x.cochain_boundary d
  have hC' := x.push_baseMap_mem_closedSmoothChains hC
  rw [← h₁, ← h₂, ← sbdry_toSChain, ← formIntegral_toSChain, hd, formIntegral_flattenChain hC,
    sbdry_flattenChain, formIntegral_flattenChain (sbdry_mem_closedSmoothChains hC),
    ← sbdry_flattenChain, push_sbdry, push_flattenChain,
    hδ _ (smoothChains_le_closedSmoothChains (flattenChain_mem_smoothChains hC')),
    formIntegral_flattenChain hC'] at hx
  rw [push_sbdry, hδ _ hC']
  linarith

end FurtherTheory.CharacteristicCocycle

namespace ChernSimons

open FurtherTheory

/-- **The character of a connection on simplices smooth on the closed simplex.**  Let the universal
cochains be extended to all such simplices, with the same equation.  A character on the cycles of
such simplices restricts to the character of the connection exactly when its values are those of the
cochain `f^*h + η`, modulo the integers. -/
theorem comp_inclCycles_eq_pullbackCharacter_iff (x : CharacteristicCocycle D hA)
    {c : SChain D.B 4 →ₗ[ℤ] ℤ} {h : SChain D.B 3 →ₗ[ℤ] ℝ}
    (hh : ∀ C, h (toSChain 3 C) = D.cochain C)
    (hδ : ∀ C ∈ closedSmoothChains D.IB D.B 4,
      h (sbdry D.B 3 C) = formIntegral D.IB D.chernWeilForm C - (c C : ℝ))
    {β : closedSmoothCycles IX X 3 →+ AddCircle (1 : ℝ)} (hβ : IsClosedSmoothCharacter β) :
    β.comp (inclCycles IX X 3).toAddMonoidHom = (pullbackCharacter D x).1 ↔
      ∀ z, β z = ((h (push x.baseMap 3 z.1) + formIntegral IX x.transgression z.1 : ℝ) :
        AddCircle (1 : ℝ)) := by
  refine ⟨fun hβx z => ?_, fun hβx => AddMonoidHom.ext fun y => ?_⟩
  · obtain ⟨y, hy⟩ := exists_cyclesToSChain_eq_flattenChain z
    have hz : push x.baseMap 3 z.1 ∈ closedSmoothCycles D.IB D.B 3 :=
      ⟨x.push_baseMap_mem_closedSmoothChains z.2.1, LinearMap.mem_ker.2 (by
        rw [← push_sbdry, LinearMap.mem_ker.1 z.2.2, map_zero])⟩
    obtain ⟨q, hq, hqz, hq0, -⟩ := exists_sbdry_eq_flattenChain_sub hz
    have hcq := hδ q hq
    rw [hqz, hq0, map_sub, ← push_flattenChain, zero_sub, sub_eq_iff_eq_add] at hcq
    obtain ⟨d, hd, hβd⟩ : ∃ d : SmoothSimplex IX X 3 →₀ ℤ, toSChain 3 d = flattenChain X 3 z.1 ∧
        β z = (x.cochain d : ℝ) :=
      ⟨_, hy, (hβ.apply_eq hy).trans (DFunLike.congr_fun hβx y)⟩
    rw [hβd, ← x.cochain_toSChain hh, hd, formIntegral_flattenChain z.2.1, hcq, add_assoc,
      AddCircle.coe_add, add_eq_right]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨-c q, by simp⟩
  · exact (hβx _).trans (congrArg (fun t : ℝ => (t : AddCircle (1 : ℝ))) (x.cochain_toSChain hh _))

end ChernSimons

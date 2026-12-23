import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FieldInvariantAssembly
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Spider
import Canon.Other.Proofs.Manifold.Torsion.StiefelField

/-!
# The invariant of the field of an Euler structure

A local invariant of fields takes on a nonsingular field in the class of an Euler structure the
value of a singular field changed by the quotient of that structure by the one of a chain of the
indices of the singular fields. Read modulo the linking matrix this compares charges: the charge,
twice the invariant minus a constant, moves by twice the quotient.

## Main results

* `Canon.EulerSpider.exists_eulerChain_within`
* `Canon.IsLocalFieldInvariant.eq_add_quotient`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon

namespace EulerChain

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]
  [RelCWComplex.Finite (univ : Set X)]

/-- The quotient of Euler chains with the same points is the class of their difference. -/
theorem quotient_eq_cycleClass (ξ η : EulerChain X) (h : ξ.point = η.point)
    (hz : ξ.chain - η.chain ∈ singularCycles X 0) :
    quotient ξ η = cycleClass X 0 ⟨ξ.chain - η.chain, hz⟩ := by
  obtain ⟨c, p, hp, hb⟩ := ξ
  obtain ⟨d, p', hp', hb'⟩ := η
  obtain rfl : p = p' := h
  refine homologyClassHom_injective ?_
  rw [homologyClassHom_quotient, homologyClassHom_cycleClass, map_sub]
  exact add_eq_left.2 ((finsum_congr fun a => by
    rw [pathClass_cellSegment_self, zsmul_zero]).trans finsum_zero)

end EulerChain

/-- The structure of a spider with arcs in a set has an Euler chain in the set at the centres. -/
theorem EulerSpider.exists_eulerChain_within {X : Type} [TopologicalSpace X]
    [CWComplex (univ : Set X)] [RelCWComplex.Finite (univ : Set X)] {x : X} (s : EulerSpider X x)
    {B : Set X} (hB : ∀ a, ∃ γ : Path x (cellCenter a.1 a.2),
      Path.Homotopic.Quotient.mk γ = s.arc a ∧ ∀ t, γ t ∈ B) :
    ∃ ξ : EulerChain X, EulerStructure.mk ξ = s.eulerStructure ∧
      (∀ a, ξ.point a = cellCenter a.1 a.2) ∧ ξ.chain ∈ chainsWithin B 1 := by
  have := Fintype.ofFinite (Σ n, Cell X n)
  choose γ hγ hγB using hB
  let ξ : EulerChain X :=
    { chain := ∑ᶠ a : Σ n, Cell X n, cellSign a • Hurewicz.chain (Hurewicz.pathSimplex (γ a))
      point := fun a => cellCenter a.1 a.2
      point_mem := cellCenter_mem_openCell
      boundary_eq := by
        have h := s.sum_neg_one_pow
        simp only [finsum_eq_sum_of_fintype] at h ⊢
        simp only [map_sum, map_zsmul, EulerChain.singularBoundary_pathSimplex, zsmul_sub,
          Finset.sum_sub_distrib]
        rw [sub_eq_self]
        exact ((map_sum ((zmultiplesHom _) (Hurewicz.pointChain x)) _ _).symm.trans
          (congrArg _ h)).trans (map_zero _) }
  refine ⟨ξ, Quotient.sound ?_, fun a => rfl, ?_⟩
  · show EulerChain.quotient ξ s.toEulerChain = 0
    refine EulerChain.homologyClassHom_injective ?_
    rw [EulerChain.homologyClassHom_quotient, chainClass_toEulerChain, map_zero]
    simp only [ξ, finsum_eq_sum_of_fintype, map_sum, map_zsmul, EulerChain.chainClass_pathSimplex]
    have h : ∀ a, Hurewicz.pathClass (γ a) = Hurewicz.quotientClass (s.arc a) := fun a => by
      rw [← hγ]; rfl
    simp only [h, sub_self, zero_add]
    exact Finset.sum_eq_zero fun a _ =>
      (congrArg _ (EulerChain.pathClass_cellSegment_self (cellCenter_mem_openCell a))).trans
        (zsmul_zero _)
  · simp only [ξ, finsum_eq_sum_of_fintype]
    exact sum_mem fun a _ => zsmul_mem (toChain_mem_chainsOf (σ := Hurewicz.pathSimplex (γ a))
      (range_subset_iff.2 fun u => hγB a _)) _

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [ConnectedSpace M] [CWComplex (univ : Set M)]
  [RelCWComplex.Finite (univ : Set M)]

/-- A nonsingular field `v` in the class of the Euler structure `E` has the invariant of `Y` with
the chain `ξ` of indices plus the quotient of `E` by the structure of the Euler chain `E₀`, when
`E₀` is `ξ` less a chain `t` in segments off which the singular field of the triangulation is
homotopic to `Y` in arbitrarily thin regions. -/
theorem IsLocalFieldInvariant.eq_add_quotient {A : Set M}
    {Ind : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 0 → Prop}
    {G : Type*} [AddCommGroup G] {f : singularHomology 1 M →+ G}
    {κ : Type*} [Countable κ] {γ : κ → ℝ → M} {S : κ → Set ℝ} (hS : ∀ i, Convex ℝ (S i))
    (hγ : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡 3) ∞ (γ i) (S i)) (hA : IsCompact A)
    (hAγ : A ⊆ ⋃ i, γ i '' S i) (T : SmoothTriangulation 3 M)
    {v u : NonsingularVectorField 3 M} (hv : Ind v.toFun 0) (huv : u.IsHomologous v)
    {Y : ∀ x : M, TangentSpace (𝓡 3) x} {ξ : singularChains M 1} {gv gY : G}
    (hJ : ∀ O : Set M, IsOpen O → A ⊆ O → ∃ (A' : Set M)
      (J : (∀ x : M, TangentSpace (𝓡 3) x) → singularChains M 1 → G),
      IsCompact A' ∧ A' ⊆ O ∧ IsLocalFieldInvariant A' Ind f J ∧ J v.toFun 0 = gv ∧ J Y ξ = gY)
    {E : EulerStructure M} (hEu : T.Corresponds E u)
    (hTc : Continuous fun x => (⟨x, T.stiefelField x⟩ : TangentBundle (𝓡 3) M))
    (hT0 : ∀ x, T.stiefelField x = 0 → ∃ a : Σ k, Cell M k, x = cellCenter a.1 a.2)
    {E₀ : EulerChain M} (hE₀ : ∀ a, E₀.point a = cellCenter a.1 a.2)
    (hTInd : Ind T.stiefelField (singularBoundary M 0 E₀.chain))
    {ι : Type*} [Finite ι] {σ : ι → ℝ → M}
    (hσ : ∀ j, ContMDiffOn 𝓘(ℝ) (𝓡 3) 1 (σ j) (Icc 0 1))
    (hregions : ∀ C : Set M, IsClosed C → Disjoint C (⋃ j, σ j '' Icc 0 1) →
      ∃ (κ' : Type) (_ : Finite κ') (R K : κ' → Set M),
        (∀ i, IsPuncturedRegion (R i) (K i) ∧ Disjoint (R i) C) ∧
        Pairwise (fun i j => Disjoint (R i) (R j)) ∧
        (⋃ j, σ j '' Icc 0 1) ⊆ ⋃ i, K i ∧ AreHomotopicOn (⋃ i, K i)ᶜ T.stiefelField Y)
    {t : singularChains M 1} (ht : t ∈ chainsWithin (⋃ j, σ j '' Icc 0 1) 1)
    (hE₀ξ : E₀.chain + t = ξ) (hξ : ξ ∈ chainsWithin Aᶜ 1)
    (hYc : Continuous fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M))
    {P : Set M} (hPT : ∀ x ∈ P, ∃ a : Σ k, Cell M k, x = cellCenter a.1 a.2) (hPA : Disjoint P A)
    (hY0 : ∀ x, Y x = 0 → x ∈ P) (hξP : singularBoundary M 0 ξ ∈ chainsWithin P 0)
    (hYInd : Ind Y (singularBoundary M 0 ξ)) :
    gv = gY + f (EulerStructure.quotient E (EulerStructure.mk E₀)) := by
  obtain ⟨-, b, x₀, sp, hb, -, rfl, harc, hhom⟩ := hEu
  obtain ⟨g, R, hg, hgl, hR, hsub, -⟩ :=
    Smoothing.exists_isLocalDiffeomorph_closedBall_superset hb
  let e : EuclideanSpace ℝ (Fin 3) → M := g ∘ fun y => R • y
  let d : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearEquiv.smulLeft (Units.mk0 R hR.ne')).toDiffeomorph
  have hball : b '' closedBall 0 1 ⊆ e '' closedBall 0 1 := by
    rintro _ hy
    obtain ⟨y, hy', hyx⟩ := hsub hy
    refine ⟨R⁻¹ • y, ?_, ?_⟩
    · rw [mem_closedBall_zero_iff] at hy' ⊢
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le]
      exact (inv_mul_le_one₀ hR).2 hy'
    · show g (R • R⁻¹ • y) = _
      rw [smul_inv_smul₀ hR.ne', hyx]
  have hcentre : ∀ a : Σ k, Cell M k, cellCenter a.1 a.2 ∈ e '' closedBall 0 1 := fun a => by
    obtain ⟨p, -, hp⟩ := harc a
    exact hball (by simpa using hp 1)
  obtain ⟨Ξ, hΞ, hΞp, hΞB⟩ := sp.exists_eulerChain_within harc
  have hcyc : singularBoundary M 0 Ξ.chain = singularBoundary M 0 E₀.chain := by
    rw [Ξ.boundary_eq, E₀.boundary_eq]
    simp only [hΞp, hE₀]
  have hst : singularBoundary M 0 (Ξ.chain + t) = singularBoundary M 0 ξ := by
    rw [map_add, hcyc, ← map_add, hE₀ξ]
  have hPfin : P.Finite := ((Set.finite_range fun a : Σ k, Cell M k => cellCenter a.1 a.2).subset
    fun x hx => (hPT x hx).imp fun a h => h.symm)
  have h := IsLocalFieldInvariant.eq_add_class (e := e) hS hγ hA hAγ hv huv hJ
    (hg.comp d.toHomeomorph.isOpenEmbedding)
    (fun y => (d.isLocalDiffeomorph y).comp (K := 𝓡 3) (P := M) (hgl _)) hTc
    (fun x hx => by obtain ⟨a, rfl⟩ := hT0 x hx; exact hcentre a)
    (hhom.mono (compl_subset_compl.2 hball)) (chainsWithin_mono hball hΞB) (hcyc ▸ hTInd)
    hσ hregions ht hYc hPfin (fun x hx => by obtain ⟨a, rfl⟩ := hPT x hx; exact hcentre a)
    hPA hY0 (hst ▸ hξP) (hst ▸ hYInd) hξ hst.symm
  have hz : Ξ.chain - E₀.chain ∈ singularCycles M 0 := (map_sub _ _ _).trans (sub_eq_zero.2 hcyc)
  rw [h, ← hΞ, EulerStructure.quotient_mk,
    EulerChain.quotient_eq_cycleClass Ξ E₀ (funext fun a => (hΞp a).trans (hE₀ a).symm) hz]
  congr 3
  exact Subtype.ext (by subst hE₀ξ; exact add_sub_add_right_eq_sub _ _ _)

end Canon

end

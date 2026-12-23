/-
Cycles of the two-sphere, and cocycles of the two-sphere concentrated at a point.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.Manifold.LocalCycleAffine
import Canon.Lemmas.Manifold.RealFundamentalClass
import Canon.Lemmas.Manifold.RealFundamentalClass.Basic
import Canon.Lemmas.Duality.Oriented.ConvexChartTop
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Manifold.Orientation.Euclidean

/-!
# Point cocycles of the sphere `S²`

The second homology group of the sphere `S²` is infinite cyclic, and the class of a fundamental
cycle `μ` is not torsion.  In terms of finite combinations of singular simplices
(`AlgebraicTopology.singularChain`) and real cochains this file proves:

* `Manifold.exists_boundary_eq_zsmul_sub_zsmul_sphere`: a non-zero multiple of every singular
  `2`-cycle of `S²` is, up to a boundary, a multiple of `μ`;
* `Manifold.exists_cocycle_isVanishingOn_compl_singleton_sphere`: for every point `x` there is
  a real `2`-cocycle which vanishes on the simplices that miss `x` and has the value `1` on
  `μ` (a *point cocycle* at `x`);
* `Manifold.apply_affineSimplex_eq_one_or_neg_one`: the value of a point cocycle at `x` on a
  triangle around `x`, read through a parametrisation which is differentiable at the point over
  `x` with an invertible derivative, is `1` or `-1`;
* `Manifold.apply_affineSimplex_eq_one`, `Manifold.apply_affineSimplex_eq_neg_one`: it is `1`
  for a positive triangle and a parametrisation that preserves orientation at that point, and
  `-1` for a parametrisation that reverses it.

The first two are cases of statements about any space and any oriented manifold:

* `AlgebraicTopology.exists_boundary_eq_zsmul_sub_zsmul_of_linearEquiv`: if the homology of a
  space in a positive degree is infinite cyclic and the cycle `μ` does not bound, a non-zero
  multiple of every cycle of that degree is, up to a boundary, a multiple of `μ`;
* `Manifold.IsLocalCycleAt.exists_cocycle_isVanishingOn_compl_singleton`: for a chain `z` which
  represents the orientation at an interior point `x`, some real cocycle vanishes on the
  simplices that miss `x` and has the value `1` on `z`.  The homomorphism
  `n z + ∂w + s ↦ n`, for chains `s` that miss `x`, is well defined, because no non-zero
  multiple of `z` is homologous to zero relative to the complement of `x`, and it extends to
  all chains, because the real numbers are a divisible group.

For the third statement, the triangle, with a sign, and `μ` both represent the orientation at
`x`, so they are homologous relative to the complement of `x`, where the cocycle vanishes.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X]

/-- **Cycles in a degree where the homology is infinite cyclic.**  Let the integral singular
homology of `X` in the degree `n + 1`, as Mathlib defines it, be isomorphic to `ℤ`, and let `μ`
be a singular cycle of that degree, as a finite combination of singular simplices, which is not
a boundary.  Then for every cycle `e` of that degree there are integers `m ≠ 0` and `k` such
that `m e - k μ` is a boundary. -/
theorem exists_boundary_eq_zsmul_sub_zsmul_of_linearEquiv {n : ℕ}
    (f : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homology (n + 1) ≃ₗ[ℤ] ULift.{u} ℤ)
    {μ e : singularChain X (n + 1)} (hμ : singularChainBoundary X (n + 1) μ = 0)
    (hμ' : ∀ w : singularChain X (n + 2), singularChainBoundary X (n + 2) w ≠ μ)
    (he : singularChainBoundary X (n + 1) e = 0) :
    ∃ (m k : ℤ) (w : singularChain X (n + 2)), m ≠ 0 ∧
      singularChainBoundary X (n + 2) w = m • e - k • μ := by
  set K := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) with hK
  -- cycles and boundaries of finite chains, read in Mathlib's complex
  have hcyc : ∀ c : singularChain X (n + 1), singularChainBoundary X (n + 1) c = 0 →
      IsCycle ℤ K (n + 1) ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm c) := by
    intro c hc
    rw [isCycle_succ_iff]
    apply (singularChainLinearEquivFinsupp ℤ X n).injective
    have h1 := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n)
      ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm c)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    rw [← h1, hc, map_zero]
  have hbd : ∀ (c : singularChain X (n + 1)) (y : K.X (n + 2)),
      singularChainLinearEquivFinsupp ℤ X (n + 1) ((K.d (n + 2) (n + 1)).hom y) = c →
      singularChainBoundary X (n + 2) (singularChainLinearEquivFinsupp ℤ X (n + 2) y) = c := by
    intro c y hy
    have h1 := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) (n + 1)) y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
    rw [h1, hy]
  have hμc := hcyc μ hμ
  have hec := hcyc e he
  set xμ : K.X (n + 1) := (singularChainLinearEquivFinsupp ℤ X (n + 1)).symm μ with hxμ
  set xe : K.X (n + 1) := (singularChainLinearEquivFinsupp ℤ X (n + 1)).symm e with hxe
  set a : ℤ := (f (cycleClass ℤ K (n + 1) xμ)).down with ha
  set b : ℤ := (f (cycleClass ℤ K (n + 1) xe)).down with hb
  have ha0 : a ≠ 0 := by
    intro h0
    have h1 : cycleClass ℤ K (n + 1) xμ = 0 :=
      f.injective ((ULift.ext _ _ h0).trans (map_zero f).symm)
    obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (n + 1) _ hμc h1
    refine hμ' _ (hbd μ y ?_)
    rw [hy, hxμ, LinearEquiv.apply_symm_apply]
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (n + 1) _
    ((hec.smul ℤ (n + 1) a).sub ℤ (n + 1) (hμc.smul ℤ (n + 1) b)) (by
      refine f.injective ?_
      rw [cycleClass_sub ℤ (n + 1) _ _ (hec.smul ℤ (n + 1) a) (hμc.smul ℤ (n + 1) b),
        cycleClass_smul ℤ (n + 1) a _ hec, cycleClass_smul ℤ (n + 1) b _ hμc, map_sub,
        LinearEquiv.map_smul, LinearEquiv.map_smul, map_zero]
      apply ULift.ext
      change a * (f (cycleClass ℤ K (n + 1) xe)).down -
        b * (f (cycleClass ℤ K (n + 1) xμ)).down = 0
      rw [← ha, ← hb]
      ring)
  refine ⟨a, b, singularChainLinearEquivFinsupp ℤ X (n + 2) y, ha0, hbd _ y ?_⟩
  rw [hy, map_sub, LinearEquiv.map_smul, LinearEquiv.map_smul, hxe, hxμ,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end AlgebraicTopology

namespace Manifold

section Local

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Point cocycles.**  Let the chain `z` of an oriented manifold of positive dimension
represent the orientation at the interior point `x`.  Some real singular cocycle vanishes on the
simplices that miss `x` and takes the value `1` on `z`. -/
theorem IsLocalCycleAt.exists_cocycle_isVanishingOn_compl_singleton [T2Space M]
    [FiniteDimensional ℝ E] {o : Orientation I M} {d : ℕ} (hE : finrank ℝ E = d + 1)
    {z : singularChain M (d + 1)} {x : M} (hx : I.IsInteriorPoint x)
    (hz : IsLocalCycleAt o z x) :
    ∃ ρ : singularCochain M ℝ (d + 1), singularCoboundary ℝ M ℝ (d + 1) ρ = 0 ∧
      IsVanishingOn ρ {x}ᶜ ∧ Finsupp.linearCombination ℤ ρ z = 1 := by
  -- the chains `n z + ∂w + s`, with `s` carried by the complement of `x`, and the value `n`
  let D : singularChain M (d + 1 + 1) →ₗ[ℤ] singularChain M (d + 1) :=
    singularChainBoundary M (d + 1 + 1)
  let g : ℤ × singularChain M (d + 1 + 1) × singularChainsIn M {x}ᶜ (d + 1) →ₗ[ℤ]
      singularChain M (d + 1) :=
    (LinearMap.toSpanSingleton ℤ (singularChain M (d + 1)) z).coprod
      (D.coprod (singularChainsIn M {x}ᶜ (d + 1)).subtype)
  let f : ℤ × singularChain M (d + 1 + 1) × singularChainsIn M {x}ᶜ (d + 1) →ₗ[ℤ] ℝ :=
    (Int.castAddHom ℝ).toIntLinearMap.comp (LinearMap.fst ℤ _ _)
  have hg : ∀ (n : ℤ) (w : singularChain M (d + 1 + 1))
      (s : singularChainsIn M {x}ᶜ (d + 1)), g (n, w, s) = n • z + (D w + s) :=
    fun n w s => rfl
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible ℝ) g f (by
    rintro ⟨n, w, s⟩ hk
    rw [LinearMap.mem_ker, hg] at hk
    change (n : ℝ) = 0
    by_contra hn
    have hn0 : n ≠ 0 := fun h => hn (by rw [h, Int.cast_zero])
    refine IsLocalCycleAt.zsmul_not_homologousRel_zero hE hx hz hn0 ⟨w, s, s.2, ?_⟩
    rw [zero_sub, eq_sub_iff_add_eq]
    exact eq_neg_of_add_eq_zero_right hk)
  have he' : ∀ (n : ℤ) (w : singularChain M (d + 1 + 1))
      (s : singularChainsIn M {x}ᶜ (d + 1)), e (n • z + (D w + s)) = (n : ℝ) :=
    fun n w s => (congrArg e (hg n w s).symm).trans (LinearMap.congr_fun he (n, w, s))
  refine ⟨cochainOfLinearMap e, funext fun τ => ?_, fun σ hσ => ?_, ?_⟩
  · rw [singularCoboundary_cochainOfLinearMap_apply]
    have h1 := he' 0 (Finsupp.single τ 1) 0
    rw [zero_smul, zero_add, Submodule.coe_zero, add_zero, Int.cast_zero] at h1
    exact h1
  · have h1 := he' 0 0 ⟨Finsupp.single σ 1, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩
    rw [zero_smul, zero_add, map_zero, zero_add, Int.cast_zero] at h1
    exact h1
  · rw [linearCombination_cochainOfLinearMap]
    have h1 := he' 1 0 0
    rw [one_smul, map_zero, Submodule.coe_zero, add_zero, add_zero, Int.cast_one] at h1
    exact h1

end Local

/-- **The singular `2`-cycles of the sphere `S²` are rationally multiples of a fundamental
cycle.**  For a fundamental cycle `μ` and a singular `2`-cycle `e` of the sphere `S²` there are
integers `n ≠ 0` and `k` such that `n e - k μ` is a boundary: the second homology group of the
sphere is infinite cyclic, and `μ` does not bound. -/
theorem exists_boundary_eq_zsmul_sub_zsmul_sphere
    {o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : IsFundamentalCycle o μ)
    {e : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (he : singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2 e = 0) :
    ∃ (n k : ℤ) (w : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3), n ≠ 0 ∧
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3 w =
        n • e - k • μ := by
  have hne : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv (R := ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) (by norm_num)
  exact exists_boundary_eq_zsmul_sub_zsmul_of_linearEquiv (n := 1) f hμ.boundary_eq_zero
    (fun w hw => hμ.zsmul_ne_boundary one_ne_zero w (hw.trans (one_smul ℤ μ).symm)) he

/-- **Point cocycles of the sphere.**  For a fundamental cycle `μ` of the sphere `S²` and a
point `x` there is a real singular `2`-cocycle which vanishes on the simplices that miss `x` and
takes the value `1` on `μ`. -/
theorem exists_cocycle_isVanishingOn_compl_singleton_sphere
    {o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : IsFundamentalCycle o μ) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ ρ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2,
      singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ = 0 ∧
        IsVanishingOn ρ {x}ᶜ ∧ Finsupp.linearCombination ℤ ρ μ = 1 :=
  IsLocalCycleAt.exists_cocycle_isVanishingOn_compl_singleton (d := 1) hμ.1
    BoundarylessManifold.isInteriorPoint (hμ.2.2 x BoundarylessManifold.isInteriorPoint)

/-- **The value of a point cocycle on a triangle around the point.**  Let `ρ` be a real
`2`-cocycle of the sphere `S²` which vanishes on the simplices that miss the point `x` and has
the value `1` on a fundamental cycle.  Let `g` be a continuous map from the plane to the sphere
which sends only the point `c` to `x` and which, read in the preferred chart at `x`, is
differentiable at `c` with an invertible derivative.  Then the value of `ρ` on a non-degenerate
affine triangle with `c` in its open interior, read through `g`, is `1` or `-1`. -/
theorem apply_affineSimplex_eq_one_or_neg_one
    {o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : IsFundamentalCycle o μ) {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {ρ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2}
    (hρ : singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ = 0)
    (hρx : IsVanishingOn ρ {x}ᶜ) (hρμ : Finsupp.linearCombination ℤ ρ μ = 1)
    (g : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {c : EuclideanSpace ℝ (Fin 2)} (hgc : g c = x) (hg : ∀ u, g u = x → u = c)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : HasFDerivAt (fun u => extChartAt (𝓡 2) x (g u))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) c)
    (a : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (ha : LinearIndependent ℝ ![a 1 - a 0, a 2 - a 0])
    (t₀ : stdSimplex ℝ (Fin 3)) (ht₀ : ∀ k, 0 < t₀ k) (h₀ : SingularSimplex.affine a t₀ = c) :
    ρ (SingularSimplex.affineSimplex g a) = 1 ∨ ρ (SingularSimplex.affineSimplex g a) = -1 := by
  subst hgc
  have hx : (𝓡 2).IsInteriorPoint (g c) := BoundarylessManifold.isInteriorPoint
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  -- the image under the derivative of the frame of edge vectors of the triangle
  have hedge : ∀ j : Fin 2, ![a 1 - a 0, a 2 - a 0] j = a j.succ - a 0 := fun j => by
    fin_cases j <;> rfl
  have hli : LinearIndependent ℝ fun i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) =>
      L (![a 1 - a 0, a 2 - a 0] (finCongr hfin i)) :=
    (ha.map' (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (LinearMap.ker_eq_bot.2 L.injective)).comp _ (finCongr hfin).injective
  have hne : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨⟨0, by rw [hfin]; norm_num⟩⟩
  have hfd : FiniteDimensional ℝ (TangentSpace (𝓡 2) (g c)) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) (g c)) :=
    (basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _) :
      Basis _ ℝ (EuclideanSpace ℝ (Fin 2)))
  have hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (k : Fin 3),
      (k : ℕ) = i + 1 → b i = L (a k - a 0) := by
    intro i k hk
    have hk' : k = (finCongr hfin i).succ := Fin.ext (by simpa using hk)
    have hbi : b i = L (![a 1 - a 0, a 2 - a 0] (finCongr hfin i)) :=
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli (Fintype.card_fin _)) i
    rw [hbi, hedge, hk']
  obtain ⟨s, hs⟩ : ∃ s : ℤ, b.orientation = o.toFun (g c) ∧ s = 1 ∨
      b.orientation = -o.toFun (g c) ∧ s = -1 := by
    rcases _root_.Orientation.eq_or_eq_neg b.orientation (o.toFun (g c))
      (Fintype.card_fin _) with h | h
    · exact ⟨1, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨-1, Or.inr ⟨h, rfl⟩⟩
  -- the triangle, with its sign, represents the orientation at the point, as `μ` does
  have hloc := isLocalCycleAt_single_affineSimplexOn (o := o) hfin
    (g.continuous.continuousOn (s := Set.univ)) Filter.univ_mem hx (fun q _ h => hg q h) L hL a
    (fun _ => Set.mem_univ _) t₀ ht₀ h₀ b hb s hs
  have h1 := (IsLocalCycleAt.homologousRel hfin hx hloc (hμ.2.2 _ hx)).linearCombination_eq
    hρx hρ
  have hτ : affineSimplexOn (g.continuous.continuousOn (s := Set.univ)) a
      (fun _ => Set.mem_univ _) = SingularSimplex.affineSimplex g a := rfl
  rw [hρμ, Finsupp.linearCombination_single, hτ] at h1
  rcases hs with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · left
    rw [one_smul] at h1
    exact h1
  · right
    rw [neg_smul, one_smul] at h1
    exact neg_eq_iff_eq_neg.1 h1

/-- **The sign of the value of a point cocycle on a triangle.**  In the setting of
`Manifold.apply_affineSimplex_eq_one_or_neg_one`, if `g` preserves orientation at `c` and the
triangle is positively oriented, the value is `1`. -/
theorem apply_affineSimplex_eq_one
    {o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : IsFundamentalCycle o μ) {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {ρ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2}
    (hρ : singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ = 0)
    (hρx : IsVanishingOn ρ {x}ᶜ) (hρμ : Finsupp.linearCombination ℤ ρ μ = 1)
    (g : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {c : EuclideanSpace ℝ (Fin 2)} (hgc : g c = x) (hg : ∀ u, g u = x → u = c)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : HasFDerivAt (fun u => extChartAt (𝓡 2) x (g u))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) c)
    (hor : (Orientation.euclidean 2).PreservesAt o g c)
    (a : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (ha : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![a 1 - a 0, a 2 - a 0])
    (t₀ : stdSimplex ℝ (Fin 3)) (ht₀ : ∀ k, 0 < t₀ k) (h₀ : SingularSimplex.affine a t₀ = c) :
    ρ (SingularSimplex.affineSimplex g a) = 1 := by
  subst hgc
  obtain ⟨A, hA, hAo⟩ := hor
  have hx : (𝓡 2).IsInteriorPoint (g c) := BoundarylessManifold.isInteriorPoint
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  -- the differential of `g` at `c` is the derivative in the chart
  have hwr : writtenInExtChartAt (𝓡 2) (𝓡 2) c g = fun u => extChartAt (𝓡 2) (g c) (g u) := by
    funext u
    simp [writtenInExtChartAt, chartAt_self_eq]
  have hd : HasMFDerivAt (𝓡 2) (𝓡 2) g c
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    refine ⟨g.continuous.continuousAt, ?_⟩
    rw [hwr]
    simp [chartAt_self_eq] at hL ⊢
    exact hL.hasFDerivWithinAt
  have hAL : ∀ v, A v = L v := fun v => by
    rw [hA, hd.mfderiv]
    rfl
  -- the frame of edge vectors is positive
  have hli : LinearIndependent ℝ ![a 1 - a 0, a 2 - a 0] := by
    by_contra h
    exact ha.ne' (AlternatingMap.map_linearDependent _ _ h)
  let b₀ : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hb₀ : ⇑b₀ = ![a 1 - a 0, a 2 - a 0] :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli _
  have hb₀o : b₀.orientation = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation :=
    ((Basis.orientation_eq_iff_det_pos _ _).2 (hb₀.symm ▸ ha)).symm
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) (g c)) :=
    (b₀.reindex (finCongr hfin.symm)).map A
  have hb : ∀ (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) (k : Fin 3),
      (k : ℕ) = i + 1 → b i = L (a k - a 0) := by
    intro i k hk
    have hk' : k = (finCongr hfin i).succ := Fin.ext (by simpa using hk)
    change A (b₀.reindex (finCongr hfin.symm) i) = _
    refine (hAL _).trans ?_
    rw [Basis.reindex_apply, hb₀, hk']
    congr 1
    generalize hj : (finCongr hfin i : Fin 2) = j
    have hj' : (finCongr hfin.symm).symm i = j := hj
    rw [hj']
    fin_cases j <;> rfl
  have hbo : b.orientation = o.toFun (g c) := by
    refine (Basis.orientation_map _ _).trans ?_
    rw [Basis.orientation_reindex, hb₀o]
    exact (Orientation.reindex_finCongr_self _ _).symm.trans hAo
  -- the triangle represents the orientation at the point, as `μ` does
  have hloc := isLocalCycleAt_single_affineSimplexOn (o := o) hfin
    (g.continuous.continuousOn (s := Set.univ)) Filter.univ_mem hx (fun q _ h => hg q h) L hL a
    (fun _ => Set.mem_univ _) t₀ ht₀ h₀ b hb 1 (Or.inl ⟨hbo, rfl⟩)
  have h1 := (IsLocalCycleAt.homologousRel hfin hx hloc (hμ.2.2 _ hx)).linearCombination_eq
    hρx hρ
  rw [hρμ, Finsupp.linearCombination_single, one_smul] at h1
  exact h1

/-- In the setting of `Manifold.apply_affineSimplex_eq_one`, if `g` reverses orientation at `c`,
the value is `-1`. -/
theorem apply_affineSimplex_eq_neg_one
    {o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {μ : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hμ : IsFundamentalCycle o μ) {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {ρ : singularCochain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2}
    (hρ : singularCoboundary ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℝ 2 ρ = 0)
    (hρx : IsVanishingOn ρ {x}ᶜ) (hρμ : Finsupp.linearCombination ℤ ρ μ = 1)
    (g : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {c : EuclideanSpace ℝ (Fin 2)} (hgc : g c = x) (hg : ∀ u, g u = x → u = c)
    (L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hL : HasFDerivAt (fun u => extChartAt (𝓡 2) x (g u))
      (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) c)
    (hor : (Orientation.euclidean 2).PreservesAt (-o) g c)
    (a : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (ha : 0 < (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det ![a 1 - a 0, a 2 - a 0])
    (t₀ : stdSimplex ℝ (Fin 3)) (ht₀ : ∀ k, 0 < t₀ k) (h₀ : SingularSimplex.affine a t₀ = c) :
    ρ (SingularSimplex.affineSimplex g a) = -1 := by
  have h := apply_affineSimplex_eq_one (ρ := -ρ) hμ.neg_orientation
    (by rw [map_neg, hρ, neg_zero]) (fun σ hσ => by rw [Pi.neg_apply, hρx σ hσ, neg_zero])
    (by
      rw [map_neg]
      simp [Finsupp.linearCombination_apply] at hρμ ⊢
      simpa using hρμ)
    g hgc hg L hL hor a ha t₀ ht₀ h₀
  rw [Pi.neg_apply] at h
  exact neg_eq_iff_eq_neg.1 h

end Manifold

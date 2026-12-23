import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.LocalGenerator
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RealClassRelations
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityClosed

/-!
# The surfaces dual to a basis of first homology

On a closed oriented 3-manifold the cap products of a fundamental cycle with the cocycles dual to
cycles that generate first homology up to torsion have no integral relation up to boundaries, and
their real combinations are all two-cycles up to boundaries.

## Main results

* `Canon.eq_zero_of_sum_capOne_eq_boundary`
* `Canon.exists_sub_sum_capOne_eq_boundary`
-/

noncomputable section

open Finsupp Module
open scoped Manifold ContDiff

namespace Canon

section Space

variable {X : Type} [TopologicalSpace X] {n : ℕ} {R : Type} [CommRing R]

/-- Capping with a 1-cochain by first edge and opposite face is the cap product of the trivial
twist. -/
lemma cap_trivial_scalarChain (f : SingularSimplex X 1 → ℤ) (c : singularChains X (n + 1)) :
    (EdgeTwist.trivial X R).cap (Nat.add_comm 1 n) (fun σ => (f σ : R))
        (scalarChain R (n + 1) c) = scalarChain R n (capOne f n c) := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := ((EdgeTwist.trivial X R).cap (Nat.add_comm 1 n)
      (fun σ => (f σ : R))).toAddMonoidHom.comp (scalarChain R (n + 1)))
    (g := (scalarChain R n).comp (capOne f n)) fun σ => ?_) c
  have hfront : σ.comp (affineSimplex (simplexVertex ∘ frontIndex (show 1 ≤ n + 1 by omega))) =
      SingularSimplex.edge σ 0 1 := by
    refine ContinuousMap.ext fun t => congrArg σ ?_
    rw [show frontIndex (show 1 ≤ n + 1 by omega) = (![0, 1] : Fin 2 → Fin (n + 2)) from
      funext fun i => by fin_cases i <;> rfl]
    exact (map_eq_affineSimplex _ t).symm
  have hback : σ.comp (affineSimplex (simplexVertex ∘ backIndex (Nat.add_comm 1 n))) =
      σ.face 0 := by
    refine ContinuousMap.ext fun t => congrArg σ ?_
    rw [show backIndex (Nat.add_comm 1 n) = Fin.succAbove (0 : Fin (n + 2)) from
      funext fun i => Fin.ext (by simp [backIndex, add_comm])]
    exact (map_eq_affineSimplex _ t).symm
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, scalarChain_toChain,
    EdgeTwist.cap_single, EdgeTwist.realize_single, one_zsmul, capOne_toChain, map_zsmul, hfront,
    hback]
  rw [← Int.cast_smul_eq_zsmul R]
  exact congrArg _ (one_smul R _)

/-- The values of an integral cochain with scalars on an integral chain. -/
lemma evalChain_intCast (f : SingularSimplex X n → ℤ) (z : singularChains X n) :
    evalChain (fun σ => (f σ : R)) z = (evalChain f z : R) :=
  DFunLike.congr_fun (singularChains_addHom_ext
    (f := evalChain fun σ => (f σ : R))
    (g := (Int.castAddHom R).comp (evalChain f)) fun σ => by simp) z

/-- An integral cocycle with scalars is a cocycle. -/
lemma coboundary_intCast {f : SingularSimplex X n → ℤ}
    (hf : ∀ w, evalChain f (singularBoundary X n w) = 0) :
    (EdgeTwist.trivial X R).coboundary n (fun σ => (f σ : R)) = 0 := funext fun σ => by
  change linearCombination R (fun σ => (f σ : R)) _ = 0
  rw [← scalarChain_toChain R σ, boundary_scalarChain, linearCombination_scalarChain,
    evalChain_intCast, hf, Int.cast_zero]

/-- A cocycle for the trivial twist vanishes on boundaries. -/
lemma evalChain_boundary_eq_zero {φ : SingularSimplex X n → R}
    (hφ : (EdgeTwist.trivial X R).coboundary n φ = 0) (w : singularChains X (n + 1)) :
    evalChain φ (singularBoundary X n w) = 0 := by
  rw [← linearCombination_scalarChain, ← boundary_scalarChain,
    EdgeTwist.linearCombination_boundary, hφ]
  simp

end Space

section ThreeManifold

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {c : singularChains M 3} {b : ℕ}
  {h : Fin b → singularChains M 1} {f : Fin b → SingularSimplex M 1 → ℤ}

/-- The dual surfaces of dual cocycles have no relation up to boundaries. -/
theorem eq_zero_of_sum_capOne_eq_boundary (hc : IsFundamentalCycle o c)
    (hf : IsDualCocycles h f) (hh : ∀ i, singularBoundary M 0 (h i) = 0) (k : Fin b → ℤ)
    {w : singularChains M 3} (e : ∑ i, k i • capOne (f i) 2 c = singularBoundary M 2 w) :
    k = 0 := by
  have : IsManifold (𝓡 (1 + 2)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨hμ, hac⟩ := hc.isAcyclicOn_capTheory (m := 1) ℝ
  have hμ0 : (EdgeTwist.trivial M ℝ).boundary 2 (scalarChain ℝ 3 c) = 0 := by
    rw [boundary_scalarChain, show singularBoundary M 2 c = 0 from hc.isSingularCycle, map_zero]
  let φ : SingularSimplex M 1 → ℝ := ∑ i, (k i : ℝ) • fun σ => (f i σ : ℝ)
  have hφ : (EdgeTwist.trivial M ℝ).coboundary 1 φ = 0 := by
    simp only [φ, map_sum, map_smul, coboundary_intCast (hf.1 _), smul_zero, Finset.sum_const_zero]
  have hcap : (EdgeTwist.trivial M ℝ).cap (show 0 + 1 + 2 = 2 + 1 from rfl) φ
      (scalarChain ℝ 3 c) = scalarChain ℝ 2 (∑ i, k i • capOne (f i) 2 c) := by
    simp only [φ, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zsmul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Int.cast_smul_eq_zsmul]
      exact congrArg (k i • ·) (cap_trivial_scalarChain (f i) c)
  obtain ⟨g, hg⟩ := EdgeTwist.exists_coboundary_eq_of_cap_eq_boundary hμ0 hac
    (show 0 + 1 + 2 = 2 + 1 from rfl) hφ
    ⟨scalarChain ℝ 3 w, by rw [hcap, e, boundary_scalarChain]⟩
  funext j
  have h0 : evalChain φ (h j) = 0 := by
    rw [← hg, ← linearCombination_scalarChain, ← EdgeTwist.linearCombination_boundary,
      boundary_scalarChain, hh j, map_zero, map_zero]
  have hlin : evalChain φ (h j) = ∑ i, (k i : ℝ) * (evalChain (f i) (h j) : ℤ) := by
    refine (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain φ)
      (g := ∑ i, (AddMonoidHom.mulLeft (k i : ℝ)).comp (evalChain fun σ => (f i σ : ℝ)))
      fun σ => by simp [φ, Finset.sum_apply]) (h j)).trans ?_
    simp [evalChain_intCast]
  simpa [h0, hf.2 j, eq_comm] using hlin

/-- If cycles generate first homology up to torsion, every two-cycle is a real combination of
their dual surfaces up to a real boundary. -/
theorem exists_sub_sum_capOne_eq_boundary (hc : IsFundamentalCycle o c) (hf : IsDualCocycles h f)
    (hspan : ∀ z : singularChains M 1, singularBoundary M 0 z = 0 → ∃ (N : ℤ) (k : Fin b → ℤ) (w :
      singularChains M 2), N ≠ 0 ∧ N • z = ∑ i, k i • h i + singularBoundary M 1 w)
    {z : singularChains M 2} (hz : singularBoundary M 1 z = 0) :
    ∃ (a : Fin b → ℝ) (w : TwistedChains M ℝ 3),
      scalarChain ℝ 2 z - ∑ i, a i • scalarChain ℝ 2 (capOne (f i) 2 c) =
        (EdgeTwist.trivial M ℝ).boundary 2 w := by
  have : IsManifold (𝓡 (1 + 2)) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨hμ, hac⟩ := hc.isAcyclicOn_capTheory (m := 1) ℝ
  have hμ0 : (EdgeTwist.trivial M ℝ).boundary 2 (scalarChain ℝ 3 c) = 0 := by
    rw [boundary_scalarChain, show singularBoundary M 2 c = 0 from hc.isSingularCycle, map_zero]
  obtain ⟨φ, hφ, w₀, hw₀⟩ := EdgeTwist.exists_cap_sub_eq_boundary hμ0 hac
    (show 1 + (1 + 1) = 2 + 1 from rfl)
    (manifoldBoundary_eq_empty_iff.2 manifoldInterior_eq_univ_of_chartedSpace)
    (z := scalarChain ℝ 2 z) (by rw [boundary_scalarChain, hz, map_zero])
  let a : Fin b → ℝ := fun i => evalChain φ (h i)
  let g : SingularSimplex M 1 → ℝ := φ - ∑ i, a i • fun σ => (f i σ : ℝ)
  have hg : ∀ y ∈ singularCycles M 0, evalChain g y = 0 := fun y hy => by
    obtain ⟨N, k, w, hN, e⟩ := hspan y hy
    have hlin : ∀ x, evalChain g x = evalChain φ x - ∑ i, a i * (evalChain (f i) x : ℤ) :=
      fun x => by
        refine (DFunLike.congr_fun (singularChains_addHom_ext (f := evalChain g)
          (g := evalChain φ -
            ∑ i, (AddMonoidHom.mulLeft (a i)).comp (evalChain fun σ => (f i σ : ℝ)))
          fun σ => by simp [g, Finset.sum_apply]) x).trans ?_
        simp [evalChain_intCast]
    have hh : ∀ i, evalChain g (h i) = 0 := fun i => by simp [hlin, hf.2 i, a]
    have hN0 : N • evalChain g y = 0 := by
      rw [← map_zsmul, e, map_add, map_sum,
        Finset.sum_eq_zero fun i _ => by rw [map_zsmul, hh, zsmul_zero], zero_add]
      simp [hlin, hf.1, evalChain_boundary_eq_zero hφ]
    rw [zsmul_eq_mul] at hN0
    exact (mul_eq_zero.1 hN0).resolve_left (Int.cast_ne_zero.2 hN)
  obtain ⟨p, hp⟩ := exists_eq_sub_vertex hg
  have hgd : (EdgeTwist.trivial M ℝ).coboundary 0 p = g := funext fun σ => by
    have hface : ∀ k : Fin 2, σ.face k = σ.vertex (k.succAbove 0) := fun k =>
      ContinuousMap.ext fun t => congrArg σ (congrArg (fun q => stdSimplex.map q t)
        (funext fun x => congrArg _ (Subsingleton.elim (α := Fin 1) x 0)))
    rw [hp σ]
    simp [EdgeTwist.coboundary_apply, Fin.sum_univ_two, EdgeTwist.height, EdgeTwist.segment,
      EdgeTwist.trivial, sub_eq_add_neg, hface]
  refine ⟨a, -((EdgeTwist.trivial M ℝ).cap (show 0 + (2 + 1) = 0 + 2 + 1 from rfl) p
    (scalarChain ℝ 3 c)) - w₀, ?_⟩
  have hb := (EdgeTwist.trivial M ℝ).boundary_cap (k := 0) (m := 2) p (scalarChain ℝ 3 c)
  rw [pow_zero, one_smul, EdgeTwist.trivial_inv, hgd,
    show (EdgeTwist.trivial M ℝ).boundary (0 + 2) (scalarChain ℝ 3 c) = 0 from hμ0, map_zero,
    zero_sub] at hb
  rw [map_sub, map_neg, hb, neg_neg, hw₀]
  simp only [g, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply]
  rw [sub_sub_eq_add_sub]
  have hs : ∀ i, (EdgeTwist.trivial M ℝ).cap (show 0 + 1 + 2 = 0 + 2 + 1 by omega)
      (fun σ => (f i σ : ℝ)) (scalarChain ℝ 3 c) = scalarChain ℝ 2 (capOne (f i) 2 c) :=
    fun i => cap_trivial_scalarChain (f i) c
  simp only [hs]
  abel

end ThreeManifold

end Canon

end

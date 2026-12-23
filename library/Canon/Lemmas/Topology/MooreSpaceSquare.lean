/-
The cohomology modulo two of a Moore space and its second Steenrod square.
-/
import Canon.Topology.MooreSpace
import Canon.AlgebraicTopology.SteenrodSquare
import Canon.Lemmas.LinearAlgebra.FunctionalRelation
import Canon.Lemmas.Manifold.SphereFundamentalCycleUnique
import Canon.Lemmas.RelativeCohomology.TripleExact
import Canon.Lemmas.RelativeCohomology.TwoPoints
import Canon.Lemmas.SingularHomology.ReducedValues
import Mathlib.Algebra.Field.ZMod

/-!
# The second Steenrod square vanishes on Moore spaces

The cohomology modulo two of a Moore space `M(G, n)` relative to any of its points is zero
outside the degrees `n` and `n + 1`: a cocycle of another positive degree takes the value zero
on every chain with even boundary, so it is the coboundary of a cochain.  As no two of these
degrees differ by two, the square `Sq²` of a Moore space relative to a point is zero.

## Main results

* `Topology.IsMooreSpace.subsingleton_relativeCohomology_zmod_two`.
* `Topology.IsMooreSpace.steenrodSq_two_eq_zero`.
-/

noncomputable section

open CategoryTheory Limits Simplicial AlgebraicTopology

universe u

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X]

/-- The reduction of an integral chain modulo two. -/
def singularChainModTwo (k : ℕ) :
    singularChain X k →+ ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

/-- The boundary of chains modulo two. -/
def singularBoundaryModTwo (m : ℕ) :
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌ →₀ ZMod 2) →ₗ[ZMod 2]
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋m⦌ →₀ ZMod 2) :=
  ∑ i : Fin (m + 2), (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ZMod 2) •
    Finsupp.lmapDomain (ZMod 2) (ZMod 2) ((TopCat.toSSet.obj (TopCat.of X)).δ i)

/-- The boundary modulo two of a simplex is the combination of its faces. -/
theorem singularBoundaryModTwo_single (m : ℕ)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋m + 1⦌) (a : ZMod 2) :
    singularBoundaryModTwo m (Finsupp.single σ a) =
      ∑ i : Fin (m + 2), (((-1 : ℤ) ^ (i : ℕ) : ℤ) : ZMod 2) •
        Finsupp.single ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) a := by
  simp [singularBoundaryModTwo, LinearMap.sum_apply]

/-- Reduction modulo two commutes with the boundary. -/
theorem singularBoundaryModTwo_modTwo (m : ℕ) (c : singularChain X (m + 1)) :
    singularBoundaryModTwo m (singularChainModTwo (m + 1) c) =
      singularChainModTwo m (singularChainBoundary X (m + 1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single σ a =>
    simp only [singularChainModTwo, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      singularChainBoundary_single_succ, singularBoundaryModTwo_single]
    rw [← Finsupp.mapRange.addMonoidHom_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_single,
      ← Int.cast_smul_eq_zsmul (ZMod 2)]

/-- A chain that reduces to zero modulo two is twice a chain. -/
theorem exists_two_smul_of_modTwo_eq_zero {k : ℕ} {c : singularChain X k}
    (h : singularChainModTwo k c = 0) : ∃ d : singularChain X k, c = (2 : ℤ) • d := by
  refine ⟨c.mapRange (· / 2) (Int.zero_ediv 2), Finsupp.ext fun σ => ?_⟩
  have h1 := DFunLike.congr_fun h σ
  have h2 : (2 : ℤ) ∣ c σ := (ZMod.intCast_zmod_eq_zero_iff_dvd (c σ) 2).1 h1
  rw [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul, Int.mul_ediv_cancel' h2]

/-- The value of a cochain modulo two on the reduction of a chain is its value on the chain. -/
theorem linearCombination_modTwo {k : ℕ} (φ : singularCochain X (ZMod 2) k)
    (c : singularChain X k) :
    Finsupp.linearCombination (ZMod 2) φ (singularChainModTwo k c) =
      Finsupp.linearCombination ℤ φ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single σ a => simp [singularChainModTwo]

/-- **Universal coefficients modulo two, vanishing.**  Suppose that every cycle of degree
`m + 1` bounds and that a chain of degree `m` whose double bounds bounds itself.  Then every
cocycle modulo two of degree `m + 1` is a coboundary. -/
theorem exists_singularCoboundary_eq_modTwo {m : ℕ}
    (h₁ : ∀ z : singularChain X (m + 1), singularChainBoundary X (m + 1) z = 0 →
      ∃ b, singularChainBoundary X (m + 2) b = z)
    (h₀ : ∀ (d : singularChain X m) (c : singularChain X (m + 1)),
      singularChainBoundary X (m + 1) c = (2 : ℤ) • d → ∃ e, singularChainBoundary X (m + 1) e = d)
    {φ : singularCochain X (ZMod 2) (m + 1)}
    (hφ : singularCoboundary (ZMod 2) X (ZMod 2) (m + 1) φ = 0) :
    ∃ χ, singularCoboundary (ZMod 2) X (ZMod 2) m χ = φ := by
  have hker : LinearMap.ker (singularBoundaryModTwo (X := X) m) ≤
      LinearMap.ker (Finsupp.linearCombination (ZMod 2) φ) := by
    intro c₂ hc₂
    obtain ⟨c, rfl⟩ : ∃ c : singularChain X (m + 1), singularChainModTwo (m + 1) c = c₂ :=
      ⟨c₂.mapRange (fun a : ZMod 2 => (a.val : ℤ)) (by simp), Finsupp.ext fun σ => by
        simp [singularChainModTwo]⟩
    rw [LinearMap.mem_ker, singularBoundaryModTwo_modTwo] at hc₂
    obtain ⟨d, hd⟩ := exists_two_smul_of_modTwo_eq_zero hc₂
    obtain ⟨e, he⟩ := h₀ d c hd
    obtain ⟨b, hb⟩ := h₁ (c - (2 : ℤ) • e) (by rw [map_sub, map_zsmul, he, hd, sub_self])
    have h2 := linearCombination_singularCoboundary_eq (R := ZMod 2) (m + 1) φ b
    rw [hφ, hb, map_sub, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod 2)] at h2
    rw [LinearMap.mem_ker, linearCombination_modTwo]
    simpa [show (2 : ZMod 2) = 0 from rfl] using h2.symm
  obtain ⟨E, hE⟩ := LinearMap.exists_comp_eq_of_ker_le _ _ hker
  refine ⟨fun τ => E (Finsupp.single τ 1), funext fun σ => ?_⟩
  have h := LinearMap.congr_fun hE (Finsupp.single σ 1)
  rw [LinearMap.comp_apply, singularBoundaryModTwo_single, Finsupp.linearCombination_single,
    one_smul, map_sum] at h
  rw [← h, singularCoboundary_apply_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, Int.cast_smul_eq_zsmul (ZMod 2)]

/-- In a path-connected space a chain of degree zero whose double bounds bounds itself. -/
theorem exists_boundary_eq_of_two_smul_eq [PathConnectedSpace X] (x₀ : X) (d : singularChain X 0)
    (c : singularChain X 1) (hc : singularChainBoundary X 1 c = (2 : ℤ) • d) :
    ∃ e, singularChainBoundary X 1 e = d := by
  let ε : singularChain X 0 →ₗ[ℤ] ℤ := Finsupp.linearCombination ℤ fun _ => (1 : ℤ)
  have hε : ∀ w : singularChain X 1, ε (singularChainBoundary X 1 w) = 0 := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
    | single σ a =>
      rw [singularChainBoundary_single_succ 0 σ a, Fin.sum_univ_two]
      simp [ε]
  have hd : ε d = 0 := by
    have h := hε c
    rw [hc, map_zsmul, smul_eq_mul] at h
    omega
  choose pt hpt using SingularSimplex.exists_vertexAt (X := X)
  let P : singularChain X 0 →ₗ[ℤ] singularChain X 1 := Finsupp.lmapDomain ℤ ℤ fun v =>
    SingularSimplex.ofPath (PathConnectedSpace.somePath x₀ (pt v))
  have hP : ∀ w : singularChain X 0, singularChainBoundary X 1 (P w) =
      w - ε w • Finsupp.single (SingularSimplex.vertexAt x₀) 1 := fun w => by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, add_smul]; abel
    | single v a =>
      simp only [P, ε, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [singularChainBoundary_single_succ 0, Fin.sum_univ_two]
      erw [SingularSimplex.δ_zero_ofPath, SingularSimplex.δ_one_ofPath]
      simp [hpt, sub_eq_add_neg]
  exact ⟨P d, by rw [hP, hd, zero_smul, sub_zero]⟩

end AlgebraicTopology

namespace Topology.IsMooreSpace

variable {G : Type*} [AddCommGroup G] {n : ℕ} {X : Type} [TopologicalSpace X]

/-- In a positive degree other than `n` every cycle of a Moore space bounds. -/
theorem exists_boundary_eq (h : IsMooreSpace G n X) {k : ℕ} (hk : k + 1 ≠ n)
    {z : singularChain X (k + 1)} (hz : singularChainBoundary X (k + 1) z = 0) :
    ∃ b, singularChainBoundary X (k + 2) b = z := by
  refine exists_boundary_eq_of_subsingleton_homology k ?_ hz
  have : Subsingleton (TopCat.reducedSingularHomology ℤ (TopCat.of X) (k + 1)) :=
    h.2.2.2.2.1 _ hk
  have e₁ := TopCat.reducedSingularHomologySuccLinearEquiv ℤ X k
  have e₂ := (((singularHomologyFunctor (ModuleCat.{0} ℤ) (k + 1)).mapIso
    ((ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso)).app (TopCat.of X)).toLinearEquiv
  exact (e₂.trans e₁.symm).toEquiv.subsingleton

/-- A Moore space `M(G, n)` with `n ≠ 0` is path connected. -/
theorem pathConnectedSpace_of_ne_zero (h : IsMooreSpace G n X) (hn : n ≠ 0) :
    PathConnectedSpace X :=
  have := h.1
  TopCat.pathConnectedSpace_of_subsingleton_reducedSingularHomology_zero ℤ X
    (h.2.2.2.2.1 0 (Ne.symm hn))

/-- **Cohomology modulo two of a Moore space.**  Relative to a point it vanishes outside the
degrees `n` and `n + 1`. -/
theorem subsingleton_relativeCohomology_zmod_two (h : IsMooreSpace G n X) (x₀ : X) {k : ℕ}
    (hk : k ≠ n) (hk' : k ≠ n + 1) :
    Subsingleton (relativeCohomology (ZMod 2) X (ZMod 2) {x₀} k) := by
  have hrel : ∀ {φ : singularCochain X (ZMod 2) 0}, φ ∈ relativeCochains (ZMod 2) X (ZMod 2)
      {x₀} 0 ↔ φ (SingularSimplex.vertexAt x₀) = 0 := fun {φ} => by
    refine ⟨fun hφ => relativeCochains_zero_vertexAt hφ rfl, fun hφ => ?_⟩
    refine mem_relativeCochains_iff_forall.2 fun σ hσ => ?_
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have ha : a = x₀ := by simpa [SingularSimplex.vertexAt] using hσ default
    rw [ha, hφ]
  match k with
  | 0 =>
    have := h.pathConnectedSpace_of_ne_zero (Ne.symm hk)
    refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
    rw [mem_relativeCoboundaries_zero_iff]
    funext v
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt v
    have h1 := congrFun hφ.2 (SingularSimplex.ofPath (PathConnectedSpace.somePath x₀ a))
    rw [singularCoboundary_apply_eq_sum, Fin.sum_univ_two, SingularSimplex.δ_zero_ofPath,
      SingularSimplex.δ_one_ofPath, hrel.1 hφ.1] at h1
    simpa using h1
  | 1 =>
    have := h.pathConnectedSpace_of_ne_zero (by omega)
    refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
    obtain ⟨χ, hχ⟩ := exists_singularCoboundary_eq_modTwo
      (fun z hz => h.exists_boundary_eq hk hz) (exists_boundary_eq_of_two_smul_eq x₀) hφ.2
    refine mem_relativeCoboundaries_succ_iff.2
      ⟨χ - fun _ => χ (SingularSimplex.vertexAt x₀), hrel.2 (sub_self _), ?_⟩
    rw [map_sub, hχ, sub_eq_self]
    funext σ
    simp [singularCoboundary_apply_eq_sum, show (2 : ZMod 2) = 0 from rfl]
  | j + 2 =>
    have hid : Set.MapsTo (ContinuousMap.id X) ∅ ({x₀} : Set X) := Set.mapsTo_empty _ _
    have habs : Subsingleton (relativeCohomology (ZMod 2) X (ZMod 2) ∅ (j + 2)) := by
      refine relativeCohomology.subsingleton_of_forall fun φ hφ => ?_
      obtain ⟨χ, hχ⟩ := exists_singularCoboundary_eq_modTwo
        (fun z hz => h.exists_boundary_eq (k := j + 1) hk hz)
        (fun d c hc => h.exists_boundary_eq (k := j) (by omega) (by
          have h2 : (2 : ℤ) • singularChainBoundary X (j + 1) d = 0 := by
            rw [← map_zsmul, ← hc]
            exact singularChainBoundary_singularChainBoundary j c
          exact (smul_eq_zero.1 h2).resolve_left two_ne_zero)) hφ.2
      exact mem_relativeCoboundaries_succ_iff.2
        ⟨χ, LinearMap.mem_ker.2 (singularCochainMap_restrict_empty (ZMod 2) _ χ), hχ⟩
    have hpt : Subsingleton (relativeCohomology (ZMod 2) ↥({x₀} : Set X) (ZMod 2)
        (Subtype.val ⁻¹' ∅) (j + 1)) := by
      rw [Set.preimage_empty]
      exact relativeCohomology.subsingleton_empty_of_subsingleton _ _ (Nat.succ_ne_zero j)
    refine subsingleton_of_forall_eq 0 fun c => ?_
    obtain ⟨c', rfl⟩ := relativeCohomology.exists_connecting_eq_of_map_id_eq_zero (ZMod 2)
      (ZMod 2) (j + 1) hid c (Subsingleton.elim _ _)
    rw [Subsingleton.elim c' 0, map_zero]

/-- **The second Steenrod square of a Moore space relative to a point is zero.** -/
theorem steenrodSq_two_eq_zero (h : IsMooreSpace G n X) (x₀ : X) {l m : ℕ} (hlm : l + 2 = m) :
    steenrodSq 2 ({x₀} : Set X) hlm = 0 := by
  by_cases hl : l = n ∨ l = n + 1
  · have := h.subsingleton_relativeCohomology_zmod_two x₀ (k := m) (by omega) (by omega)
    exact LinearMap.ext fun c => Subsingleton.elim _ _
  · have := h.subsingleton_relativeCohomology_zmod_two x₀ (k := l) (by omega) (by omega)
    exact LinearMap.ext fun c => by rw [Subsingleton.elim c 0, map_zero, map_zero]

end Topology.IsMooreSpace

end

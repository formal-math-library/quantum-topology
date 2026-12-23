/-
Excluded symbols over the sphere: at most two cone points, and the multiplicities `(2, 2, n)`.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.TwoFibres
import Canon.Lemmas.Surface.ClosedTypesUnique
import Canon.Lemmas.Surface.PuncturedPlaneSphere
import Canon.Manifold3.SeifertInvariants

/-!
# Recognition of the excluded symbols over the sphere

A symbol over the sphere with at most two pairs is that of the 3-sphere, of a lens space or of
`S² × S¹`. A symbol over the sphere with three pairs, two of multiplicity 2, yields a system of
tubes with multiplicities `(2, 2, n)`.

## Main results

* `Manifold3.SeifertFibration.HasInvariants.sphere_or_lensSpace_or_product`
* `Manifold3.SeifertFibration.HasInvariants.exists_prism_system`
-/

open Set Topology
open scoped Manifold

namespace Manifold3.SeifertFibration

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M] {o : Manifold.Orientation (𝓡 3) M} {S : SeifertFibration M}
  {I : SeifertSymbol}

/-- A fibration over the sphere with a system of tubes about at most two exceptional fibres is
that of the 3-sphere, of a lens space or of `S² × S¹`. -/
theorem IsTubeSystem.sphere_or_lensSpace_or_product [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) {r : ℕ}
    {V : Fin (r + 1) → S.FibredTube} (hV : S.IsTubeSystem V) (hr : r ≤ 2)
    (hB : Surface.IsOfType (Quotient S.fibres) 0 0 0) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  have := S.t2Space_fibreSpace
  obtain ⟨_⟩ := S.nonempty_chartedSpace_fibreSpace
    (TopManifold.boundary_eq_empty_of_chartedSpace (n := 3))
  have : ConnectedSpace (Quotient S.fibres) :=
    S.fibreMk_surjective.connectedSpace S.continuous_fibreMk
  obtain ⟨f₀⟩ := Surface.nonempty_homeomorph_of_closedType (b := true) (by simpa using hB)
    (by simpa using Surface.isOfType_onePoint_complex)
  let tgt : Fin 2 → OnePoint ℂ := ![((0 : ℂ) : OnePoint ℂ), OnePoint.infty]
  have htgt : Function.Injective tgt := fun i i' e => by
    fin_cases i <;> fin_cases i' <;> simp_all [tgt]
  obtain ⟨g, -, hg'⟩ := SurfaceHomogeneous.exists_homeo_comp_eq
    (a := fun i : Fin r => S.fibreMk (V i.succ).centre)
    (b := fun i : Fin r => f₀.symm (tgt (Fin.castLE hr i)))
    (hV.injective_centre.comp (Fin.succ_injective r))
    (f₀.symm.injective.comp (htgt.comp (Fin.castLE_injective hr)))
  refine SeifertFibration.sphere_or_lensSpace_or_product o (g.trans f₀) fun b hb => ?_
  obtain ⟨i, rfl⟩ : ∃ i : Fin r, b = S.fibreMk (V i.succ).centre := by
    simpa [hV.mem_regularPart_iff] using hb
  simp only [Homeomorph.trans_apply, hg', f₀.apply_symm_apply]
  generalize Fin.castLE hr i = k
  fin_cases k <;> simp [tgt]

/-- A symbol over the sphere with at most two pairs is that of the 3-sphere, of a lens space or of
`S² × S¹`. -/
theorem HasInvariants.sphere_or_lensSpace_or_product [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (h : S.HasInvariants o I) (ho : I.orientableBase = true)
    (hg : I.genus = 0) (hc : Multiset.card I.pairs ≤ 2) :
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∨
      (∃ (p : ℕ) (q : ℤ), 2 ≤ p ∧ IsCoprime (p : ℤ) q ∧ Nonempty (M ≃ₜ LensSpace p q)) ∨
      Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  obtain ⟨hB, r, V, σ, β, hV, -, -, -, -, hpairs⟩ := h
  rw [if_pos ho, hg] at hB
  exact hV.sphere_or_lensSpace_or_product o (by simpa [hpairs] using hc) hB

omit [IsManifold (𝓡 3) 1 M] in
/-- A system of tubes may be renumbered, keeping the regular one first. -/
theorem IsTubeSystem.comp_perm {r : ℕ} {V : Fin (r + 1) → S.FibredTube}
    (hV : S.IsTubeSystem V) (e : Equiv.Perm (Fin r)) :
    S.IsTubeSystem fun i => V (Fin.cases 0 (fun k => (e k).succ) i) := by
  refine FurtherNotions.isTubeSystem_of_forall_regular (fun i k hik => hV.1 fun h => hik ?_) hV.2.1
    (fun i => by simpa using hV.2.2.1 (e i)) fun x hx =>
      FurtherNotions.exists_regular_of_isTubeSystem hV x fun i => by simpa using hx (e.symm i)
  cases i using Fin.cases <;> cases k using Fin.cases <;>
    simp_all [Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- A symbol over the sphere with three pairs, two of multiplicity 2, gives a system of tubes
with multiplicities `(2, 2, n)`. -/
theorem HasInvariants.exists_prism_system (h : S.HasInvariants o I)
    (ho : I.orientableBase = true) (hg : I.genus = 0) (hc : Multiset.card I.pairs = 3)
    (h2 : 2 ≤ Multiset.count 2 (I.pairs.map Prod.fst)) :
    ∃ (V : Fin 4 → S.FibredTube) (n : ℕ), 2 ≤ n ∧
      Surface.IsOfType (Quotient S.fibres) 0 0 0 ∧ S.IsTubeSystem V ∧
      (V 1).α = 2 ∧ (V 2).α = 2 ∧ (V 3).α = n := by
  obtain ⟨hB, r, V, σ, β, hV, -, -, -, -, hpairs⟩ := h
  rw [if_pos ho, hg] at hB
  obtain rfl : r = 3 := by simpa [hpairs] using hc
  have hcard : 2 ≤ (Finset.univ.filter fun i : Fin 3 => (V i.succ).α = 2).card := by
    rw [hpairs, Multiset.map_map, Multiset.count_map] at h2
    convert h2 using 2
    simp [Finset.filter, eq_comm]
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : Fin 3, a ≠ b ∧ (V a.succ).α = 2 ∧ (V b.succ).α = 2 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    exact ⟨a, b, hab, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2⟩
  obtain ⟨e, he0, he1⟩ : ∃ e : Equiv.Perm (Fin 3), e 0 = a ∧ e 1 = b := by
    clear ha hb hcard
    revert hab
    revert a b
    decide
  refine ⟨_, _, hV.2.2.1 (e 2), hB, hV.comp_perm e, ?_, ?_, rfl⟩
  · show (V (e 0).succ).α = 2
    rw [he0, ha]
  · show (V (e 1).succ).α = 2
    rw [he1, hb]

end Manifold3.SeifertFibration

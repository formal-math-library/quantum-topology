import Canon.Other.Proofs.Lemmas.FiniteGauge.PathClasses
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LiftCongr
import Canon.Other.Proofs.Lemmas.Topology.UniversalCoverMonodromy

/-!
# The differential between lifted cells with simply connected closures

A lifted cell with simply connected closed cell meets each fibre over that closed cell once, at
the end of the lift of any path inside from the centre. So an entry of the differential of the
maximal abelian covering is the incidence number times one loop class, read off two arcs and a
path in the closed cell between their ends.

## Main results

* `Canon.CellLift.monodromy_mem_range`: lifts of paths in the closed cell stay in the lifted cell;
* `Canon.CellularChainComplex.differential_eq_single_of_path`: the entries of the differential;
* `Canon.CellularChainComplex.differential_eq_zero_of_notMem`: the entries off the closed cell.
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [T2Space X] [CWComplex (univ : Set X)] {x : X}
  {P : MaximalAbelianCover X x}

namespace CellLift

variable {n : ℕ} {a : Cell X n} (L : CellLift P n a)

omit [T2Space X] in
/-- The image of the straight segment from the centre of the cube to one of its points. -/
def cellRay (a : Cell X n) (v : closedBall (0 : Fin n → ℝ) 1) :
    Path (cellCenter n a) (cellMap n a v) where
  toFun t := cellMap n a ⟨(t : ℝ) • (v : Fin n → ℝ),
    (convex_closedBall (0 : Fin n → ℝ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) v.2 t.2⟩
  continuous_toFun := (cellMap n a).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by simp [cellCenter]
  target' := by simp

omit [T2Space X] in
/-- The centre of a lifted cell, as a point over the centre of the cell. -/
def centerOver : P.proj ⁻¹' {cellCenter n a} :=
  ⟨L.center, L.proj_map _⟩

omit [T2Space X] in
/-- The image of a segment from the centre lies in the closed cell. -/
theorem range_cellRay_subset (v : closedBall (0 : Fin n → ℝ) 1) :
    range (cellRay a v) ⊆ RelCWComplex.closedCell n a := by
  rintro _ ⟨t, rfl⟩
  exact ⟨_, (convex_closedBall (0 : Fin n → ℝ) 1).smul_mem_of_zero_mem
    (mem_closedBall_self zero_le_one) v.2 t.2, rfl⟩

omit [T2Space X] in
/-- The lift of a segment from the centre is the segment in the lifted cell. -/
theorem monodromy_cellRay (v : closedBall (0 : Fin n → ℝ) 1) :
    (P.isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk (cellRay a v)) L.centerOver : P.Total) = L.map v := by
  have hcov := P.isQuotientCoveringMap.isCoveringMap
  let Γ : C(unitInterval, P.Total) :=
    ⟨fun t => L.map ⟨(t : ℝ) • (v : Fin n → ℝ),
      (convex_closedBall (0 : Fin n → ℝ) 1).smul_mem_of_zero_mem
        (mem_closedBall_self zero_le_one) v.2 t.2⟩,
      L.map.continuous.comp (Continuous.subtype_mk (by fun_prop) _)⟩
  have hΓ : Γ = hcov.liftPath (cellRay a v) (L.centerOver : P.Total)
      ((cellRay a v).source.trans L.centerOver.2.symm) :=
    (hcov.eq_liftPath_iff' _).mpr ⟨funext fun t => L.proj_map _, by
      simp [Γ, centerOver, CellLift.center]⟩
  rw [coe_monodromy_mk, ← hΓ]
  simp [Γ]

omit [T2Space X] in
/-- A path from the centre in a simply connected closed cell lifts to end at the point of the
lifted cell over any point of the cube over its end. -/
theorem monodromy_eq_map (hC : IsSimplyConnected (RelCWComplex.closedCell n a : Set X))
    {p : X} (γ : Path (cellCenter n a) p) (hγ : range γ ⊆ RelCWComplex.closedCell n a)
    (v : closedBall (0 : Fin n → ℝ) 1) (hv : cellMap n a v = p) :
    (P.isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk γ) L.centerOver : P.Total) = L.map v := by
  subst hv
  rw [PathClass.eq_of_range_subset hC hγ (range_cellRay_subset v), L.monodromy_cellRay]

omit [T2Space X] in
/-- A path in a simply connected closed cell from the centre lifts into the lifted cell. -/
theorem monodromy_mem_range (hC : IsSimplyConnected (RelCWComplex.closedCell n a : Set X))
    {p : X} (γ : Path (cellCenter n a) p) (hγ : range γ ⊆ RelCWComplex.closedCell n a) :
    (P.isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk γ) L.centerOver : P.Total) ∈ range L.map := by
  obtain ⟨v, hv, e⟩ := hγ ⟨1, γ.target⟩
  exact ⟨⟨v, hv⟩, (L.monodromy_eq_map hC γ hγ ⟨v, hv⟩ e).symm⟩

omit [T2Space X] in
/-- A lifted cell with simply connected closed cell meets each fibre once. -/
theorem eq_one_of_smul_mem_range (hC : IsSimplyConnected (RelCWComplex.closedCell n a : Set X))
    {y : P.Total} (hy : y ∈ range L.map) {g : Abelianization (FundamentalGroup X x)}
    (hg : g • y ∈ range L.map) : g = 1 := by
  obtain ⟨v, rfl⟩ := hy
  obtain ⟨v', hv'⟩ := hg
  have e : cellMap n a v' = cellMap n a v := by
    rw [← L.proj_map, ← L.proj_map, hv', P.isQuotientCoveringMap.map_smul]
  have h := L.monodromy_eq_map hC (cellRay a v) (range_cellRay_subset v)
  refine MaximalAbelianCover.smul_injective P (L.map v) ?_
  show g • L.map v = (1 : Abelianization (FundamentalGroup X x)) • L.map v
  rw [one_smul, ← hv', ← h v' e, ← h v rfl]

end CellLift

namespace CellularChainComplex

variable [RelCWComplex.Finite (univ : Set X)] (K : CellularChainComplex P) {i : ℕ}
  {k : Fin (K.complex.rank i)} {j : Fin (K.complex.rank (i + 1))}

/-- A translate of a lifted cell whose centre is off a lifted cell has coefficient zero in the
boundary of that one. -/
theorem coeff_differential_eq_zero {g : Abelianization (FundamentalGroup X x)}
    (h : g • (K.lift i k).center ∉ range (K.lift (i + 1) j).map) :
    (K.complex.differential i k j).coeff g = 0 := by
  have hsup : simplexChain ℤ (K.lift (i + 1) j).simplex ∈
      chainsSupportedIn ℤ (i + 1) (range (K.lift (i + 1) j).map) :=
    SingularChainsOver.simplexChain_mem fun y ⟨t, ht⟩ => ⟨_, ht⟩
  have hz : ((singularChainsOver ℤ P.Total).d (i + 1) i).hom
      ((K.orientation (i + 1) j : ℤ) • simplexChain ℤ (K.lift (i + 1) j).simplex) ∈
        chainsSupportedIn ℤ i (range (K.lift (i + 1) j).map) :=
    MaximalAbelianCover.mem_chainsSupportedIn_of_mem_chainsWithin P
      (singularBoundary_mem_chainsWithin (toIntChain_mem (zsmul_mem hsup _)))
  obtain ⟨w, hw, hd⟩ := (K.liftCongr_differential i j).symm
  have h0 := MaximalAbelianCover.coeff_eq_zero_of_sum_cellChain_sub (P := P)
    (K.order i).injective (K.lift i) _ hz hw hd h
  rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at h0
  exact (mul_eq_zero.1 h0).resolve_left (K.orientation i k).ne_zero

/-- A cell whose centre is off a closed cell has coefficient zero in the boundary of that one. -/
theorem differential_eq_zero_of_notMem
    (h : cellCenter i (K.order i k) ∉ RelCWComplex.closedCell (i + 1) (K.order (i + 1) j)) :
    K.complex.differential i k j = 0 := by
  refine MonoidAlgebra.ext (Finsupp.ext fun g => ?_)
  refine (K.coeff_differential_eq_zero fun ⟨v, hv⟩ => h ⟨v, v.2, ?_⟩).trans (by simp)
  have e := congrArg P.proj hv
  rw [(K.lift (i + 1) j).proj_map, P.isQuotientCoveringMap.map_smul] at e
  exact e.trans ((K.lift i k).proj_map _)

/-- In a simply connected closed cell the entry of a cell is its incidence number times the
translation taking its lift into the lifted cell. -/
theorem differential_eq_single_of_mem
    (hC : IsSimplyConnected (RelCWComplex.closedCell (i + 1) (K.order (i + 1) j) : Set X))
    {g : Abelianization (FundamentalGroup X x)}
    (hg : g • (K.lift i k).center ∈ range (K.lift (i + 1) j).map) :
    K.complex.differential i k j = MonoidAlgebra.single g
      ((K.orientation i k : ℤ) * (K.orientation (i + 1) j : ℤ) *
        cellIncidence (K.order (i + 1) j) (K.order i k)) := by
  have h0 : ∀ g', g' ≠ g → (K.complex.differential i k j).coeff g' = 0 := fun g' hne => by
    refine K.coeff_differential_eq_zero fun hm => hne ?_
    refine mul_inv_eq_one.1 ((K.lift (i + 1) j).eq_one_of_smul_mem_range hC hg ?_)
    rwa [← mul_smul, inv_mul_cancel_right]
  have e : K.complex.differential i k j =
      MonoidAlgebra.single g ((K.complex.differential i k j).coeff g) :=
    MonoidAlgebra.ext (Finsupp.ext fun g' => by
      rw [MonoidAlgebra.coeff_single]
      by_cases hg' : g' = g
      · subst hg'; simp
      · rw [Finsupp.single_eq_of_ne hg', h0 g' hg'])
  have hl := K.lift_differential i k j
  rw [e, MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, mul_one] at hl
  rw [e, hl]

/-- For lifts along arcs from a base point the translation is the loop that runs out along the arc
of the larger cell, through its closure, and back along the arc of the smaller one. -/
theorem differential_eq_single_of_path (x₀ : P.proj ⁻¹' {x})
    (arc : ∀ a : Σ n, Cell X n, Path.Homotopic.Quotient x (cellCenter a.1 a.2))
    (hlift : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (arc ⟨i, K.order i j⟩) x₀)
    (hC : IsSimplyConnected (RelCWComplex.closedCell (i + 1) (K.order (i + 1) j) : Set X))
    (γ : Path (cellCenter (i + 1) (K.order (i + 1) j)) (cellCenter i (K.order i k)))
    (hγ : range γ ⊆ RelCWComplex.closedCell (i + 1) (K.order (i + 1) j)) :
    K.complex.differential i k j = MonoidAlgebra.single
      (Abelianization.of (FundamentalGroup.fromPath
        (((arc ⟨i + 1, K.order (i + 1) j⟩).trans (Path.Homotopic.Quotient.mk γ)).trans
          (arc ⟨i, K.order i k⟩).symm)))
      ((K.orientation i k : ℤ) * (K.orientation (i + 1) j : ℤ) *
        cellIncidence (K.order (i + 1) j) (K.order i k)) := by
  refine K.differential_eq_single_of_mem hC ?_
  have hcov := P.isQuotientCoveringMap.isCoveringMap
  set A := arc ⟨i + 1, K.order (i + 1) j⟩
  set B := arc ⟨i, K.order i k⟩
  set ℓ := (A.trans (Path.Homotopic.Quotient.mk γ)).trans B.symm
  have e : (K.lift (i + 1) j).centerOver = hcov.monodromy A x₀ :=
    Subtype.ext (hlift (i + 1) j)
  have hl : (⟨Abelianization.of (FundamentalGroup.fromPath ℓ) • x₀.1,
      (P.isQuotientCoveringMap.map_smul _).trans x₀.2⟩ : P.proj ⁻¹' {x}) = hcov.monodromy ℓ x₀ :=
    Subtype.ext (P.monodromy_eq _ x₀).symm
  rw [hlift i k, ← coe_monodromy_smul P.isQuotientCoveringMap, hl, ← hcov.monodromy_trans_apply,
    show ℓ.trans B = A.trans (Path.Homotopic.Quotient.mk γ) by
      simp [ℓ, Path.Homotopic.Quotient.trans_assoc], hcov.monodromy_trans_apply, ← e]
  exact (K.lift (i + 1) j).monodromy_mem_range hC γ hγ

end CellularChainComplex

end Canon

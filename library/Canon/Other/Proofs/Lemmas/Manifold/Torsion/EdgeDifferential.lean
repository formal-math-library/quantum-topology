import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CircleComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.LiftCongr
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# The boundary of an edge in the maximal abelian covering

When the lifts of the cells are chosen along the arcs of a spider, an edge has as boundary its two
end vertices, each translated by the class of the loop that the two arcs and the half edge form.

## Main definitions

* `Canon.halfEdge`: the half of an edge from one end to the centre.
* `Canon.EulerSpider.endClass`: the class of the loop at an end of an edge.

## Main results

* `Canon.CellularChainComplex.differential_zero_apply`
-/

noncomputable section

open AlgebraicTopology CategoryTheory Metric Set Topology

namespace Canon

/-- An end of the interval `[-1, 1]`. -/
def cubeEnd (u : ℤˣ) : closedBall (0 : Fin 1 → ℝ) 1 :=
  ⟨fun _ => (u : ℤ), by rcases Int.units_eq_one_or u with rfl | rfl <;> simp⟩

theorem smul_cubeEnd_mem (u : ℤˣ) (t : unitInterval) :
    (1 - (t : ℝ)) • (cubeEnd u : Fin 1 → ℝ) ∈ closedBall (0 : Fin 1 → ℝ) 1 := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.2 t.2.2)]
  exact mul_le_one₀ (by linarith [t.2.1]) (norm_nonneg _)
    (mem_closedBall_zero_iff.1 (cubeEnd u).2)

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- The half of an edge from one of its ends to its centre. -/
def halfEdge (e : Cell X 1) (u : ℤˣ) : Path (cellMap 1 e (cubeEnd u)) (cellCenter 1 e) where
  toFun t := cellMap 1 e ⟨_, smul_cubeEnd_mem u t⟩
  continuous_toFun := (cellMap 1 e).continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by simp
  target' := by simp [cellCenter]

namespace MaximalAbelianCover

variable {x : X} {P : MaximalAbelianCover X x}

/-- The half of a lifted edge carries the lifted end to the lifted centre. -/
theorem monodromy_halfEdge {e : Cell X 1} (L : CellLift P 1 e) (u : ℤˣ) {y : X}
    (h : cellMap 1 e (cubeEnd u) = y) :
    P.isQuotientCoveringMap.isCoveringMap.monodromy
      (Path.Homotopic.Quotient.mk ((halfEdge e u).cast h.symm rfl))
      ⟨L.map (cubeEnd u), (L.proj_map _).trans h⟩ = ⟨L.center, L.proj_map _⟩ := by
  subst h
  let Γ : Path (L.map (cubeEnd u)) L.center :=
    { toFun := fun t => L.map ⟨_, smul_cubeEnd_mem u t⟩
      continuous_toFun := L.map.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
      source' := by simp
      target' := by simp [CellLift.center] }
  refine P.isQuotientCoveringMap.isCoveringMap.monodromy_eq_of_map_eq
    (Path.Homotopic.Quotient.mk Γ) ?_
  refine congrArg Path.Homotopic.Quotient.mk ?_
  ext t
  exact L.proj_map _

end MaximalAbelianCover

namespace EulerSpider

variable [RelCWComplex.Finite (univ : Set X)] {x : X}

/-- The class of the loop along the arc of an edge, back along its half to an end and back along
the arc of that vertex. -/
def endClass (s : EulerSpider X x) {e : Cell X 1} {u : ℤˣ} {v : Cell X 0}
    (h : cellMap 1 e (cubeEnd u) = cellCenter 0 v) : Abelianization (FundamentalGroup X x) :=
  Abelianization.of (FundamentalGroup.fromPath (((s.arc ⟨1, e⟩).trans
    (Path.Homotopic.Quotient.mk ((halfEdge e u).cast h.symm rfl)).symm).trans
      (s.arc ⟨0, v⟩).symm))

/-- An arc that runs along that of a vertex and then along the half edge closes up. -/
theorem endClass_eq_one (s : EulerSpider X x) {e : Cell X 1} {u : ℤˣ} {v : Cell X 0}
    (h : cellMap 1 e (cubeEnd u) = cellCenter 0 v)
    (he : s.arc ⟨1, e⟩ = (s.arc ⟨0, v⟩).trans
      (Path.Homotopic.Quotient.mk ((halfEdge e u).cast h.symm rfl))) : s.endClass h = 1 := by
  rw [endClass, he, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (γ₀ := Path.Homotopic.Quotient.mk _),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_symm]
  exact map_one Abelianization.of

end EulerSpider

variable [RelCWComplex.Finite (univ : Set X)] [T2Space X] {x : X} {P : MaximalAbelianCover X x}

namespace CellularChainComplex

open MaximalAbelianCover SingularChainsOver

/-- A lifted vertex translated by the class at an end is that end of the lifted edge. -/
theorem cellChain_endClass (K : CellularChainComplex P) (s : EulerSpider X x)
    {x₀ : P.proj ⁻¹' {x}} (hc : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, K.order i j⟩) x₀)
    {e : Fin (K.complex.rank 1)} {k : Fin (K.complex.rank 0)} {u : ℤˣ}
    (h : cellMap 1 (K.order 1 e) (cubeEnd u) = cellCenter 0 (K.order 0 k)) :
    P.cellChain (K.lift 0 k) (MonoidAlgebra.of ℤ _ (s.endClass h)) =
      simplexChain ℤ (ContinuousMap.const _ ((K.lift 1 e).map (cubeEnd u))) := by
  set g := s.endClass h with hg
  set cov := P.isQuotientCoveringMap.isCoveringMap
  rw [MonoidAlgebra.of_apply, cellChain_single, one_smul]
  congr 1
  ext t
  show g • (K.lift 0 k).map (simplexToCube 0 t) = (K.lift 1 e).map (cubeEnd u)
  rw [show (K.lift 0 k).map (simplexToCube 0 t) = (K.lift 0 k).center from
    congrArg _ (Subsingleton.elim _ _), hc 0 k]
  let γ : Path.Homotopic.Quotient (cellCenter 0 (K.order 0 k)) (cellCenter 1 (K.order 1 e)) :=
    Path.Homotopic.Quotient.mk ((halfEdge (K.order 1 e) u).cast h.symm rfl)
  let q : P.proj ⁻¹' {cellCenter 0 (K.order 0 k)} :=
    ⟨(K.lift 1 e).map (cubeEnd u), ((K.lift 1 e).proj_map _).trans h⟩
  have hmono : cov.monodromy (s.arc ⟨1, K.order 1 e⟩) x₀ = cov.monodromy γ q :=
    Subtype.ext ((hc 1 e).symm.trans
      (congrArg Subtype.val (monodromy_halfEdge (K.lift 1 e) u h)).symm)
  have hback : cov.monodromy ((s.arc ⟨1, K.order 1 e⟩).trans γ.symm) x₀ = q := by
    rw [cov.monodromy_trans_apply, hmono, ← cov.monodromy_trans_apply,
      Path.Homotopic.Quotient.trans_symm, cov.monodromy_refl, id]
  have h2 := congrArg Subtype.val (monodromy_eq_monodromy_smul P
    ((s.arc ⟨1, K.order 1 e⟩).trans γ.symm) (s.arc ⟨0, K.order 0 k⟩) x₀)
  rw [hback] at h2
  refine Eq.trans ?_ h2.symm
  exact (congrArg Subtype.val (P.isQuotientCoveringMap.monodromy_toPermFiber
    (γ := s.arc ⟨0, K.order 0 k⟩) (e := x₀) (g := g))).symm

/-- The boundary of an edge. -/
theorem differential_zero_apply (K : CellularChainComplex P) (s : EulerSpider X x)
    {x₀ : P.proj ⁻¹' {x}} (hc : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, K.order i j⟩) x₀)
    {e : Fin (K.complex.rank 1)} {head tail : Fin (K.complex.rank 0)} {u : ℤˣ}
    (hh : cellMap 1 (K.order 1 e) (cubeEnd u) = cellCenter 0 (K.order 0 head))
    (ht : cellMap 1 (K.order 1 e) (cubeEnd (-u)) = cellCenter 0 (K.order 0 tail))
    (k : Fin (K.complex.rank 0)) :
    K.complex.differential 0 k e = ((K.orientation 0 k * K.orientation 1 e * u : ℤˣ) : ℤ) •
      ((if head = k then MonoidAlgebra.of ℤ _ (s.endClass hh) else 0) -
        if tail = k then MonoidAlgebra.of ℤ _ (s.endClass ht) else 0) := by
  classical
  obtain ⟨w, hw, hmem⟩ := K.differential_spec 0 e
  let E : ℤˣ → (singularChainsOver ℤ P.Total).X 0 := fun v =>
    simplexChain ℤ (ContinuousMap.const _ ((K.lift 1 e).map (cubeEnd v)))
  have hface : ∀ i : Fin 2, (K.lift 1 e).simplex.comp (face i) =
      ContinuousMap.const _ ((K.lift 1 e).map (cubeEnd (if i = 0 then 1 else -1))) := fun i => by
    refine ContinuousMap.ext fun t => congrArg (K.lift 1 e).map (Subtype.ext (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [TorsionExample.simplexToCube_one]
    have ht1 : t.1 0 = 1 := by simpa using t.2.2
    show 2 * (stdSimplex.map i.succAbove t).1 1 - 1 = _
    rw [show (stdSimplex.map i.succAbove t).1 1 = if i = 0 then 1 else 0 by
      fin_cases i <;>
        simp [stdSimplex.map, FunOnFinite.linearMap_apply_apply, Finset.filter_singleton]]
    fin_cases i <;> norm_num [cubeEnd]
  have hd : ((singularChainsOver ℤ P.Total).d 1 0).hom (simplexChain ℤ (K.lift 1 e).simplex) =
      E 1 - E (-1) := by
    rw [d_simplexChain, Fin.sum_univ_two, hface, hface]
    simp [E, sub_eq_add_neg]
  have hu : E 1 - E (-1) = (u : ℤ) • (E u - E (-u)) := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  let f : Fin (K.complex.rank 0) → MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) :=
    fun k => (if head = k then MonoidAlgebra.of ℤ _ (s.endClass hh) else 0) -
      if tail = k then MonoidAlgebra.of ℤ _ (s.endClass ht) else 0
  have hf : ∑ k, P.cellChain (K.lift 0 k) (f k) = E u - E (-u) := by
    have hite : ∀ (a : Fin (K.complex.rank 0)) k c,
        P.cellChain (K.lift 0 k) (if a = k then c else 0) =
          if a = k then P.cellChain (K.lift 0 k) c else 0 := fun a k c => by
      split_ifs <;> simp [cellChain_zero]
    simp only [f, cellChain_sub, Finset.sum_sub_distrib, hite, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [cellChain_endClass K s hc hh, cellChain_endClass K s hc ht]
  have hz : ∀ (a : ℤ) k c, P.cellChain (K.lift 0 k) (a • c) = a • P.cellChain (K.lift 0 k) c :=
    fun a k c => map_zsmul (cellChainHom P (K.lift 0 k)) a c
  have key := LiftCongr.eq (K.order 0).injective (K.lift 0)
    (c := fun k => ((K.orientation 1 e * u : ℤˣ) : ℤ) • f k)
    (c' := fun k => (K.orientation 0 k : ℤ) • K.complex.differential 0 k e)
    ⟨w, hw, ?_⟩
  · have := congrArg ((K.orientation 0 k : ℤ) • ·) (congrFun key k)
    simp only [smul_smul, Int.units_coe_mul_self, one_smul] at this
    rw [← this, mul_assoc, Units.val_mul (K.orientation 0 k)]
  · simp only [hz]
    rw [show ∑ k, ((K.orientation 1 e * u : ℤˣ) : ℤ) • P.cellChain (K.lift 0 k) (f k) =
        ((K.orientation 1 e * u : ℤˣ) : ℤ) • (E u - E (-u)) by
      rw [← hf]
      exact (map_sum (zsmulAddGroupHom ((K.orientation 1 e * u : ℤˣ) : ℤ) :
        (singularChainsOver ℤ P.Total).X 0 →+ (singularChainsOver ℤ P.Total).X 0)
        (fun k => P.cellChain (K.lift 0 k) (f k)) Finset.univ).symm]
    rw [map_zsmul, hd, hu, smul_smul, ← Units.val_mul] at hmem
    exact hmem

end CellularChainComplex

end Canon

end

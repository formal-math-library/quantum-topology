import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Propagation
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.ManifoldDimension

/-!
# The tetrahedra of a simplicial cell structure on a three-manifold

On a closed connected oriented three-manifold with simplicial cells some combination of the affine
tetrahedra is a fundamental cycle, and stays one after a map homotopic to the identity. The facets
are named by cells, and an edge has a position in each tetrahedron containing it.

## Main definitions

* `Canon.IsSimplicialCells.facet`: the cell of a facet of a cell.

## Main results

* `Canon.IsFundamentalCycle.pushChain_of_homotopic`
* `Canon.IsSimplicialCells.exists_fundamentalCycle`
* `Canon.IsSimplicialCells.sum_facet_facet_eq_zero`
* `Canon.IsSimplicialCells.exists_edgePosition`
-/

noncomputable section

open Set Topology Module
open scoped Manifold

namespace Canon

/-- A map homotopic to the identity of a closed connected manifold carries fundamental cycles to
fundamental cycles. -/
theorem IsFundamentalCycle.pushChain_of_homotopic {m : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) M] [IsManifold (𝓡 (m + 1)) 1 M]
    {o : ManifoldOrientation (𝓡 (m + 1)) M} {c : singularChains M (m + 1)}
    (hc : IsFundamentalCycle o c) {Θ : C(M, M)} (hΘ : Θ.Homotopic (ContinuousMap.id M)) :
    IsFundamentalCycle o (pushChain Θ (m + 1) c) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨w, hw⟩ := exists_boundary_eq_sub_of_homotopic hΘ (n := m) hc.isSingularCycle
  rw [pushChain_id] at hw
  refine isFundamentalCycle_of_hasLocalOrientationClass ?_
    ((hc.hasLocalOrientationClass x).congr (hw ▸ isNullAway_boundary (A := {x}) w))
  show singularBoundary M m _ = 0
  rw [← pushChain_singularBoundary,
    show singularBoundary M m c = 0 from hc.isSingularCycle, map_zero]

/-- The signed sum over the double omissions from four of any quantity vanishes. -/
theorem sum_succAbove_succAbove_eq_zero (f : (Fin 2 → Fin 4) → ℤ) :
    ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (-1) ^ (j : ℕ) * f (k.succAbove ∘ j.succAbove) = 0 := by
  have h : ∀ (k : Fin 4) (j : Fin 3), k.succAbove ∘ j.succAbove =
      ![k.succAbove (j.succAbove 0), k.succAbove (j.succAbove 1)] := fun k j =>
    funext fun i => by fin_cases i <;> rfl
  simp [h, Fin.sum_univ_succ, Fin.succAbove]
  ring

variable {V : Type} [Fintype V] [LinearOrder V] {X : Type} [TopologicalSpace X] [T2Space X]
  [CWComplex (univ : Set X)] {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}

namespace IsSimplicialCells

variable (hs : IsSimplicialCells h face)
include hs

/-- The cell of the facet opposite a vertex. -/
def facet {n : ℕ} (a : Cell X (n + 1)) (p : Fin (n + 2)) : Cell X n :=
  (hs.exists_facet a p).choose

theorem face_facet {n : ℕ} (a : Cell X (n + 1)) (p : Fin (n + 2)) :
    face n (hs.facet a p) =
      (face (n + 1) a).erase ((face (n + 1) a).orderEmbOfFin (hs.card_face (n + 1) a) p) :=
  (hs.exists_facet a p).choose_spec.1

theorem face_simplexOf {n : ℕ} (a : Cell X (n + 1)) (p : Fin (n + 2)) :
    (hs.simplexOf a).face p = hs.simplexOf (hs.facet a p) :=
  (hs.exists_facet a p).choose_spec.2

/-- The vertices of a facet in increasing order. -/
theorem orderEmbOfFin_facet {n : ℕ} (a : Cell X (n + 1)) (p : Fin (n + 2)) :
    ((face n (hs.facet a p)).orderEmbOfFin (hs.card_face n _) : Fin (n + 1) → V) =
      (face (n + 1) a).orderEmbOfFin (hs.card_face (n + 1) a) ∘ p.succAbove :=
  (Finset.orderEmbOfFin_unique _ (fun q => by
      rw [hs.face_facet, Finset.mem_erase]
      exact ⟨((face (n + 1) a).orderEmbOfFin _).injective.ne (Fin.succAbove_ne p q),
        Finset.orderEmbOfFin_mem _ _ _⟩)
    (((face (n + 1) a).orderEmbOfFin _).strictMono.comp (Fin.strictMono_succAbove p))).symm

/-- A facet of a facet is a given edge exactly when it has its vertices. -/
theorem facet_facet_eq_iff (t : Cell X 3) (k : Fin 4) (j : Fin 3) (e : Cell X 1) :
    hs.facet (hs.facet t k) j = e ↔
      (face 3 t).orderEmbOfFin (hs.card_face 3 t) ∘ k.succAbove ∘ j.succAbove =
        (face 1 e).orderEmbOfFin (hs.card_face 1 e) := by
  have key : ((face 1 (hs.facet (hs.facet t k) j)).orderEmbOfFin (hs.card_face 1 _) : Fin 2 → V) =
      (face 3 t).orderEmbOfFin (hs.card_face 3 t) ∘ k.succAbove ∘ j.succAbove := by
    rw [hs.orderEmbOfFin_facet, hs.orderEmbOfFin_facet, Function.comp_assoc]
  refine ⟨fun he => by subst he; exact key.symm, fun he => ?_⟩
  have hr := congrArg range (key.trans he)
  rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin] at hr
  exact eq_of_heq (Sigma.mk.inj_iff.1
    (hs.face_injective (a₁ := ⟨1, _⟩) (a₂ := ⟨1, e⟩) (Finset.coe_injective hr))).2

/-- The incidences of an edge with the facets of a tetrahedron cancel. -/
theorem sum_facet_facet_eq_zero (t : Cell X 3) (e : Cell X 1) [DecidableEq (Cell X 1)] :
    ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (if hs.facet (hs.facet t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0 := by
  classical
  refine Eq.trans ?_ (sum_succAbove_succAbove_eq_zero fun c =>
    if (face 3 t).orderEmbOfFin (hs.card_face 3 t) ∘ c =
      ((face 1 e).orderEmbOfFin (hs.card_face 1 e) : Fin 2 → V) then 1 else 0)
  simp only [hs.facet_facet_eq_iff, mul_ite, mul_one, mul_zero]

/-- An edge has a position in the tetrahedra. Where it is a side of a triangle the position is
that of the side and carries its affine simplex, and an inner point of the edge lies on a
tetrahedron only there. -/
theorem exists_edgePosition (e : Cell X 1) :
    ∃ u : Cell X 3 → Fin 2 → Fin 4,
      (∀ t k j, hs.facet (hs.facet t k) j = e → k.succAbove ∘ j.succAbove = u t) ∧
      (∀ t k j P, hs.facet (hs.facet t k) j = e →
        hs.simplexOf t (stdSimplex.map (u t) P) = hs.simplexOf e P) ∧
      ∀ te : ClosedSimplex 1, (∀ i, 0 < te i) → ∀ t z, hs.simplexOf t z = hs.simplexOf e te →
        z = stdSimplex.map (u t) te ∧
          ∀ k, (∀ i, u t i ≠ k) → ∃ j, hs.facet (hs.facet t k) j = e := by
  classical
  let w : Fin 2 → V := (face 1 e).orderEmbOfFin (hs.card_face 1 e)
  let u : Cell X 3 → Fin 2 → Fin 4 := fun t =>
    if h : ∃ c : Fin 2 → Fin 4, (face 3 t).orderEmbOfFin (hs.card_face 3 t) ∘ c = w
    then h.choose else ![0, 1]
  have hu : ∀ t (c : Fin 2 → Fin 4), (face 3 t).orderEmbOfFin (hs.card_face 3 t) ∘ c = w →
      c = u t := fun t c hc => by
    have h : ∃ c : Fin 2 → Fin 4, (face 3 t).orderEmbOfFin (hs.card_face 3 t) ∘ c = w := ⟨c, hc⟩
    simp only [u, dif_pos h]
    exact ((face 3 t).orderEmbOfFin _).injective.comp_left (hc.trans h.choose_spec.symm)
  refine ⟨u, fun t k j hj => hu t _ ((hs.facet_facet_eq_iff t k j e).1 hj),
    fun t k j P hj => ?_, fun te hte t z hz => ?_⟩
  · have hc := (hs.facet_facet_eq_iff t k j e).1 hj
    refine hs.injective ?_
    rw [hs.simplexOf_apply, hs.simplexOf_apply, stdSimplex.map_comp_apply, ← hu t _ hc, hc]
  set v := (face 3 t).orderEmbOfFin (hs.card_face 3 t) with hv
  have hvw : ∀ x, (stdSimplex.map v z : V → ℝ) x = (stdSimplex.map w te : V → ℝ) x := fun x => by
    have := congrFun (congrArg h hz) x
    rwa [hs.simplexOf_apply, hs.simplexOf_apply] at this
  have hcoord : ∀ i, (stdSimplex.map v z : V → ℝ) (v i) = z i := fun i => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single_of_mem i (by simp)]
    intro l hl hli
    exact absurd (v.injective (Finset.mem_filter.1 hl).2) hli
  have hex : ∀ i, ∃ l, v l = w i := fun i => by
    by_contra! hne
    have h0 : (stdSimplex.map v z : V → ℝ) (w i) = 0 := by
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.sum_eq_zero fun l hl => absurd (Finset.mem_filter.1 hl).2 (hne l)
    have h1 : te i ≤ (stdSimplex.map w te : V → ℝ) (w i) := by
      rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
      exact Finset.single_le_sum (fun l _ => te.2.1 l)
        (Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩)
    linarith [hte i, hvw (w i)]
  choose c hc using hex
  have hcu : c = u t := hu t c (funext hc)
  subst hcu
  refine ⟨DFunLike.coe_injective (funext fun i => ?_), fun k hk => ?_⟩
  · rw [← hcoord i, hvw, stdSimplex.map_coe, stdSimplex.map_coe,
      FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp [← hc l, v.injective.eq_iff]
  · obtain ⟨l, hl⟩ : ∃ l : Fin 2 → Fin 3, ∀ i, k.succAbove (l i) = u t i :=
      ⟨fun i => (Fin.exists_succAbove_eq (hk i)).choose,
        fun i => (Fin.exists_succAbove_eq (hk i)).choose_spec⟩
    have hwm : w 0 < w 1 := ((face 1 e).orderEmbOfFin _).strictMono Fin.zero_lt_one
    have hlt : l 0 < l 1 := by
      rw [← hc 0, ← hc 1, v.lt_iff_lt, ← hl 0, ← hl 1] at hwm
      exact (Fin.strictMono_succAbove k).lt_iff_lt.1 hwm
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, j.succAbove = l := by
      have h2 : ∀ a b : Fin 3, a < b → ∃ j : Fin 3, j.succAbove 0 = a ∧ j.succAbove 1 = b := by
        decide
      obtain ⟨j, h0, h1⟩ := h2 _ _ hlt
      exact ⟨j, funext fun i => by fin_cases i <;> assumption⟩
    refine ⟨j, (hs.facet_facet_eq_iff t k j e).2 (funext fun i => ?_)⟩
    rw [Function.comp_apply, Function.comp_apply, hj, hl, hc]

/-- A point of a tetrahedron inside a facet or above it has positive weight off every set of
vertices that does not contain the facet. -/
theorem exists_pos_of_facet_not_subset {C : Finset V} {t : Cell X 3} {k : Fin 4}
    (hC : ¬face 2 (hs.facet t k) ⊆ C) {z : ClosedSimplex 3}
    (hz : ∀ i, 0 < z (k.succAbove i)) : ∃ x ∉ C, 0 < h (hs.simplexOf t z) x := by
  obtain ⟨x, hx, hxC⟩ := Finset.not_subset.1 hC
  obtain ⟨i, rfl⟩ : x ∈ range ((face 2 (hs.facet t k)).orderEmbOfFin (hs.card_face 2 _)) := by
    rwa [Finset.range_orderEmbOfFin]
  refine ⟨_, hxC, ?_⟩
  rw [hs.simplexOf_apply, hs.orderEmbOfFin_facet, stdSimplex.map_coe,
    FunOnFinite.linearMap_apply_apply]
  exact (hz i).trans_le (Finset.single_le_sum (fun l _ => z.2.1 l)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩))

variable [RelCWComplex.Finite (univ : Set X)]

/-- Affine simplices whose combination is congruent to zero have zero coefficients. -/
theorem eq_zero_of_cellCongr_sum_simplexOf {n : ℕ} [Fintype (Cell X n)] {u : Cell X n → ℤ}
    (hu : CellCongr (∑ a, u a • (hs.simplexOf a).toChain) 0) : u = 0 := by
  obtain ⟨m, hm, -⟩ := hs.exists_sign_cellCongr_simplexOf
  have h1 : CellCongr (cellSum fun a => u a * m n a) (cellSum (0 : Cell X n → ℤ)) := by
    rw [cellSum_zero]
    refine CellCongr.trans ?_ hu
    rw [cellSum, finsum_eq_sum_of_fintype]
    refine CellCongr.sum _ fun a _ => ?_
    rw [mul_zsmul]
    exact ((hm n a).zsmul _).symm
  funext a
  simpa using congrFun h1.eq a

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The boundary of a combination of affine simplices. -/
theorem singularBoundary_sum_simplexOf {n : ℕ} [Fintype (Cell X n)] [Fintype (Cell X (n + 1))]
    [DecidableEq (Cell X n)] (u : Cell X (n + 1) → ℤ) :
    singularBoundary X n (∑ a, u a • (hs.simplexOf a).toChain) =
      ∑ b, (∑ a, ∑ k : Fin (n + 2), if hs.facet a k = b then (-1) ^ (k : ℕ) * u a else 0) •
        (hs.simplexOf b).toChain := by
  have key : ∀ {A : Type} [AddCommGroup A] (w : Cell X n → A),
      ∑ a, u a • ∑ k : Fin (n + 2), (-1 : ℤ) ^ (k : ℕ) • w (hs.facet a k) =
        ∑ b, (∑ a, ∑ k : Fin (n + 2), if hs.facet a k = b then (-1) ^ (k : ℕ) * u a else 0) •
          w b := fun w => by
    simp only [Finset.sum_smul, ite_smul, zero_smul, Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm (t := Finset.univ (α := Cell X (n + 1)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  simp only [map_sum, map_zsmul, singularBoundary_toChain, hs.face_simplexOf]
  exact key fun b => (hs.simplexOf b).toChain

/-- On a closed connected oriented three-manifold some combination of the affine tetrahedra has
coefficients that cancel at every triangle and is a fundamental cycle after every map homotopic to
the identity. -/
theorem exists_fundamentalCycle [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] [IsManifold (𝓡 3) 1 X]
    (o : ManifoldOrientation (𝓡 3) X) [Fintype (Cell X 3)] [DecidableEq (Cell X 2)] :
    ∃ n : Cell X 3 → ℤ,
      (∀ F, ∑ t, ∑ k : Fin 4, (if hs.facet t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0) ∧
      ∀ Θ : C(X, X), Θ.Homotopic (ContinuousMap.id X) →
        IsFundamentalCycle o (∑ t, n t • SingularSimplex.toChain (Θ.comp (hs.simplexOf t))) := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) X
  have hM : IsTopologicalManifoldWithBoundary 3 X :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      manifoldInterior_eq_univ_of_chartedSpace
  have := finite_cell (X := X) 2
  have := Fintype.ofFinite (Cell X 2)
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 2) o
  obtain ⟨v, w, -, hw⟩ := exists_sub_sum_cells_mem (n := 3) (z := c)
    (by rw [skeletonLT_succ_eq_univ hM, chainsWithin_univ]; exact AddSubgroup.mem_top c)
    (by rw [show (singularChainComplex X).d 3 (3 - 1) c = 0 from hc.isSingularCycle]
        exact zero_mem _)
  obtain ⟨m, hm, -⟩ := hs.exists_sign_cellCongr_simplexOf
  choose W hW hWr using fun a => hm 3 a
  set n : Cell X 3 → ℤ := fun a => v a * m 3 a
  set S := ∑ a, n a • (hs.simplexOf a).toChain
  set r := c - S - singularBoundary X 3 (w - ∑ a, n a • W a)
  have hr : r ∈ chainsWithin (RelCWComplex.skeletonLT (univ : Set X) (3 : ℕ) : Set X) 3 := by
    have he : r = (c - ∑ a, v a • SingularSimplex.toChain ((cellMap 3 a).comp (simplexToCube 3)) -
        singularBoundary X 3 w) - ∑ a, n a • ((hs.simplexOf a).toChain -
          (m 3 a : ℤ) • SingularSimplex.toChain ((cellMap 3 a).comp (simplexToCube 3)) -
          singularBoundary X 3 (W a)) := by
      simp only [r, S, n, map_sub, map_sum, map_zsmul, zsmul_sub, Finset.sum_sub_distrib,
        ← mul_zsmul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
      abel
    rw [he]
    exact sub_mem hw (sum_mem fun a _ => zsmul_mem (hWr a) _)
  have hSr : singularBoundary X 2 S = -singularBoundary X 2 r := by
    simp only [r, map_sub, singularBoundary_boundary,
      show singularBoundary X 2 c = 0 from hc.isSingularCycle]
    abel
  have hcyc := hs.eq_zero_of_cellCongr_sum_simplexOf (n := 2)
    (u := fun b => ∑ a, ∑ k : Fin 4, if hs.facet a k = b then (-1) ^ (k : ℕ) * n a else 0)
    ⟨-r, neg_mem hr, by
      rw [← hs.singularBoundary_sum_simplexOf, hSr, map_neg, sub_zero, sub_self]
      exact zero_mem _⟩
  have hS0 : singularBoundary X 2 S = 0 := by
    rw [hs.singularBoundary_sum_simplexOf]
    exact Finset.sum_eq_zero fun b _ => by rw [congrFun hcyc b, Pi.zero_apply, zero_zsmul]
  obtain ⟨x, hx⟩ := (dense_compl_skeletonLT hM).nonempty
  have hf : IsFundamentalCycle o S := by
    refine isFundamentalCycle_of_hasLocalOrientationClass hS0
      ((hc.hasLocalOrientationClass x).congr (x := x) ?_)
    rw [← neg_sub]
    refine IsNullAway.neg ⟨w - ∑ a, n a • W a, chainsWithin_mono ?_ hr⟩
    exact fun y hy hyx => hx (mem_singleton_iff.1 hyx ▸ hy)
  refine ⟨n, congrFun hcyc, fun Θ hΘ => ?_⟩
  convert hf.pushChain_of_homotopic hΘ using 1
  simp only [S, map_sum, map_zsmul, pushChain_toChain]

end IsSimplicialCells

end Canon

end

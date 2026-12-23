/-
Closed edge paths of a triangulated space and their chains over the group ring.
-/
import Canon.Lemmas.Triangulation.UniversalChains.TwistedBlocks
import Canon.Lemmas.Triangulation.UniversalChains.Fine
import Canon.Lemmas.Torsion.BlockVectors
import Canon.Lemmas.Torsion.ExactBlocksIso
import Canon.FundamentalGroup.FreeLoop
import Canon.Torsion.Adjoint
import Mathlib.Topology.Subpath
import Mathlib.Topology.Homotopy.Product

/-!
# Closed edge paths

The lifts of a closed edge path give a chain over the group ring whose boundary is the class of
the loop less the unit.  Tensored with a vector that is parallel along the path it is the twisted
chain of the path.  The class is that of every loop which runs along the edges in turn, and freely
homotopic loops have conjugate classes.  A condition that moves along the edges of a connected
subcomplex holds at all its vertices, and signs that make the triangles of a subcomplex a cycle
make one of the twisted chain of a parallel vector.

* `TriangulationB.universalBoundary_mulVec_edgeWalkChain`: the boundary of the chain.
* `TriangulationB.edgeLoopChain_eq_blockVec`: the twisted chain of the path.
* `TriangulationB.edgeWalk_eq_fromPath`: the class of a loop along the path.
* `TriangulationB.exists_path_of_homotopicWith`: freely homotopic loops.
* `TriangulationB.forall_vertex_of_edges`: connected subcomplexes.
* `TriangulationB.twistedBoundary_mulVec_signing`: signed triangles.
-/

noncomputable section

open Matrix Set
open scoped Classical unitInterval

attribute [-simp] CategoryTheory.End.mul_def CategoryTheory.End.one_def

namespace TriangulationB

/-- The vertices of a simplex belong to it. -/
theorem Simplex.vertex_eq_or {X : Type*} [TopologicalSpace X] {K : TriangulationB X}
    {a b : Fin K.numVertices} {q : K.Simplex 1} (hq : q.1 = {a, b}) (hab : a < b) :
    q.vertex 0 = a ∧ q.vertex 1 = b := by
  have hmem : ∀ i, q.vertex i = a ∨ q.vertex i = b := fun i => by
    have h : q.vertex i ∈ q.1 := Finset.orderEmbOfFin_mem _ _ _
    simpa [hq] using h
  have hlt : q.vertex 0 < q.vertex 1 := q.vertex.strictMono (by decide)
  rcases hmem 0 with h0 | h0 <;> rcases hmem 1 with h1 | h1 <;> rw [h0, h1] at hlt
  · exact absurd hlt (lt_irrefl _)
  · exact ⟨h0, h1⟩
  · exact absurd hlt (lt_asymm hab)
  · exact absurd hlt (lt_irrefl _)

variable {X : Type*} [TopologicalSpace X] (K : TriangulationB X) {x₀ : X}
  (γ : ∀ x, Path.Homotopic.Quotient x₀ x) {m : ℕ} (v : Fin (m + 1) → Fin K.numVertices)

/-- The product of the loops of the first edges of a closed edge path. -/
def edgeWalk : ℕ → FundamentalGroup X x₀
  | 0 => 1
  | j + 1 => K.edgeLoop γ (v (Fin.ofNat (m + 1) j)) (v (Fin.ofNat (m + 1) (j + 1))) * edgeWalk j

/-- The places of a closed path from a number. -/
theorem ofNat_val_succ (k : Fin (m + 1)) :
    Fin.ofNat (m + 1) k = k ∧ Fin.ofNat (m + 1) ((k : ℕ) + 1) = k + 1 :=
  ⟨Fin.ext (Nat.mod_eq_of_lt k.2), Fin.ext (by simp [Fin.val_add])⟩

/-- The next product. -/
theorem edgeWalk_succ (k : Fin (m + 1)) :
    K.edgeWalk γ v ((k : ℕ) + 1) = K.edgeLoop γ (v k) (v (k + 1)) * K.edgeWalk γ v k := by
  rw [edgeWalk, (ofNat_val_succ k).1, (ofNat_val_succ k).2]

/-- **The chain over the group ring of a closed edge path.** -/
def edgeWalkChain : K.Simplex 1 → MonoidAlgebra ℤ (FundamentalGroup X x₀) := fun q =>
  ∑ k : Fin (m + 1), if q.1 = {v k, v (k + 1)} then
    (if v k < v (k + 1) then MonoidAlgebra.single (K.edgeWalk γ v k) 1
      else -MonoidAlgebra.single (K.edgeWalk γ v ((k : ℕ) + 1)) 1) else 0

/-- **The boundary of the chain of a closed edge path.** -/
theorem universalBoundary_mulVec_edgeWalkChain (hv : ∀ k, {v k, v (k + 1)} ∈ K.faces) :
    K.universalBoundary γ 0 *ᵥ K.edgeWalkChain γ v = fun p =>
      if p.vertex 0 = v 0 then MonoidAlgebra.single (K.edgeWalk γ v (m + 1)) 1 - 1 else 0 := by
  let G : ℕ → K.Simplex 0 → MonoidAlgebra ℤ (FundamentalGroup X x₀) := fun j p =>
    if p.vertex 0 = v (Fin.ofNat (m + 1) j) then MonoidAlgebra.single (K.edgeWalk γ v j) 1 else 0
  let col : Fin (m + 1) → K.Simplex 1 → MonoidAlgebra ℤ (FundamentalGroup X x₀) := fun k q =>
    if q.1 = {v k, v (k + 1)} then
      (if v k < v (k + 1) then MonoidAlgebra.single (K.edgeWalk γ v k) 1
        else -MonoidAlgebra.single (K.edgeWalk γ v ((k : ℕ) + 1)) 1) else 0
  have hcard : ∀ (p : K.Simplex 0) (q : K.Simplex 1) (i : Fin 2),
      q.face i = p ↔ p.vertex 0 = q.vertex (i.succAbove 0) := by
    intro p q i
    rw [← q.face_vertex]
    refine ⟨fun h => by rw [h], fun h => Subtype.ext ?_⟩
    have hs : ∀ s : K.Simplex 0, s.1 = {s.vertex 0} := fun s =>
      (Finset.eq_of_subset_of_card_le
        (Finset.singleton_subset_iff.2 (Finset.orderEmbOfFin_mem _ _ _))
        (by rw [s.2.2, Finset.card_singleton])).symm
    rw [hs, hs p, h]
  -- one step
  have hstep : ∀ k : Fin (m + 1),
      K.universalBoundary γ 0 *ᵥ col k = G ((k : ℕ) + 1) - G k := by
    intro k
    rcases lt_trichotomy (v k) (v (k + 1)) with hlt | heq | hgt
    · let q₀ : K.Simplex 1 := ⟨{v k, v (k + 1)}, hv k, Finset.card_pair hlt.ne⟩
      obtain ⟨h0, h1⟩ := Simplex.vertex_eq_or (q := q₀) rfl hlt
      have hcol : col k = Pi.single q₀ (MonoidAlgebra.single (K.edgeWalk γ v k) 1) := by
        funext q
        by_cases hq : q = q₀
        · simp [col, hq, q₀, hlt]
        · simp [col, hq, show q.1 ≠ {v k, v (k + 1)} from fun e => hq (Subtype.ext e)]
      rw [hcol, K.universalBoundary_mulVec_single (γ := γ), Fin.sum_univ_two]
      funext p
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Fin.val_zero, Fin.val_one, pow_zero,
        pow_one, one_smul, neg_one_smul, Pi.single_apply, @eq_comm _ p, hcard, q₀.face_vertex,
        show (0 : Fin 2).succAbove (0 : Fin 1) = 1 from rfl,
        show (1 : Fin 2).succAbove (0 : Fin 1) = 0 from rfl, h0, h1, K.edgeLoop_self, one_mul,
        ← sub_eq_add_neg, G, (ofNat_val_succ k).1, (ofNat_val_succ k).2, edgeWalk_succ]
    · have hcol : col k = 0 := by
        funext q
        refine if_neg fun hq => ?_
        have := q.2.2
        rw [hq, heq, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
          Finset.card_singleton] at this
        exact absurd this (by decide)
      rw [hcol, Matrix.mulVec_zero, eq_comm, sub_eq_zero]
      funext p
      simp only [G, (ofNat_val_succ k).1, (ofNat_val_succ k).2, edgeWalk_succ, heq,
        K.edgeLoop_self, one_mul]
    · let q₀ : K.Simplex 1 := ⟨{v k, v (k + 1)}, hv k, Finset.card_pair hgt.ne'⟩
      obtain ⟨h0, h1⟩ := Simplex.vertex_eq_or (q := q₀) (Finset.pair_comm _ _) hgt
      have hcol : col k =
          -Pi.single q₀ (MonoidAlgebra.single (K.edgeWalk γ v ((k : ℕ) + 1)) 1) := by
        funext q
        by_cases hq : q = q₀
        · simp [col, hq, q₀, hgt.not_gt]
        · simp [col, hq, show q.1 ≠ {v k, v (k + 1)} from fun e => hq (Subtype.ext e)]
      rw [hcol, Matrix.mulVec_neg, K.universalBoundary_mulVec_single (γ := γ), Fin.sum_univ_two]
      funext p
      have hinv : K.edgeLoop γ (v (k + 1)) (v k) * K.edgeWalk γ v ((k : ℕ) + 1) =
          K.edgeWalk γ v k := by
        rw [edgeWalk_succ, ← K.edgeLoop_inv γ (hv k), inv_mul_cancel_left]
      simp only [Pi.neg_apply, Pi.sub_apply, Fin.val_zero,
        Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul, Pi.single_apply, @eq_comm _ p,
        hcard, q₀.face_vertex, show (0 : Fin 2).succAbove (0 : Fin 1) = 1 from rfl,
        show (1 : Fin 2).succAbove (0 : Fin 1) = 0 from rfl, h0, h1, K.edgeLoop_self, one_mul,
        hinv, ← sub_eq_add_neg, G, (ofNat_val_succ k).1, (ofNat_val_succ k).2]
      exact neg_sub _ _
  have hchain : K.edgeWalkChain γ v = ∑ k, col k := by
    funext q
    rw [Finset.sum_apply]
    rfl
  rw [hchain, Matrix.mulVec_sum, Finset.sum_congr rfl fun k _ => hstep k,
    Fin.sum_univ_eq_sum_range (fun j => G (j + 1) - G j), Finset.sum_range_sub]
  funext p
  simp only [G, Pi.sub_apply, show Fin.ofNat (m + 1) (m + 1) = 0 from Fin.ext (Nat.mod_self _),
    show Fin.ofNat (m + 1) 0 = 0 from rfl, edgeWalk]
  split_ifs
  · rw [MonoidAlgebra.one_def]
  · rw [sub_zero]

section Parallel

variable {F : Type*} [CommRing F] {k : ℕ}
  (R : FundamentalGroup X x₀ →* Matrix (Fin k) (Fin k) F) (u : Fin K.numVertices → Fin k → F)
  (hu : ∀ j, R (K.edgeLoop γ (v j) (v (j + 1))) *ᵥ u (v j) = u (v (j + 1)))

include hu

/-- **A parallel vector is carried along the products.** -/
theorem mulVec_edgeWalk (j : ℕ) :
    R (K.edgeWalk γ v j) *ᵥ u (v 0) = u (v (Fin.ofNat (m + 1) j)) := by
  induction j with
  | zero => simp [edgeWalk]
  | succ j ih =>
    rw [edgeWalk, map_mul, ← Matrix.mulVec_mulVec, ih]
    have h : Fin.ofNat (m + 1) (j + 1) = Fin.ofNat (m + 1) j + 1 :=
      Fin.ext (by simp [Fin.val_add])
    rw [h]
    exact hu _

/-- The class of a closed path fixes a parallel vector. -/
theorem mulVec_edgeWalk_closed : R (K.edgeWalk γ v (m + 1)) *ᵥ u (v 0) = u (v 0) := by
  rw [mulVec_edgeWalk K γ v R u hu, show Fin.ofNat (m + 1) (m + 1) = 0 from
    Fin.ext (Nat.mod_self _)]

/-- The chain of a closed path tensored with the vector at its start. -/
theorem blockVec_edgeWalkChain (q : K.Simplex 1 × Fin k) :
    Torsion.blockVec (Torsion.representationBlocks R) (K.edgeWalkChain γ v) (u (v 0)) q =
      ∑ j, if q.1.1 = {v j, v (j + 1)} then
        (if v j < v (j + 1) then 1 else -1) * u (q.1.vertex 0) q.2 else 0 := by
  rw [Torsion.blockVec, edgeWalkChain, map_sum, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hq : q.1.1 = {v j, v (j + 1)}
  · rw [if_pos hq, if_pos hq]
    rcases lt_or_ge (v j) (v (j + 1)) with hlt | hge
    · rw [if_pos hlt, if_pos hlt, Torsion.representationBlocks_single, one_smul,
        mulVec_edgeWalk K γ v R u hu, (ofNat_val_succ j).1, (Simplex.vertex_eq_or hq hlt).1,
        one_mul]
    · have hne : v (j + 1) ≠ v j := fun e => by
        have := q.1.2.2
        rw [hq, e, Finset.insert_eq_of_mem (Finset.mem_singleton_self _),
          Finset.card_singleton] at this
        exact absurd this (by decide)
      have hgt : v (j + 1) < v j := lt_of_le_of_ne hge hne
      rw [if_neg hge.not_gt, if_neg hge.not_gt, map_neg, Torsion.representationBlocks_single,
        one_smul, Matrix.neg_mulVec, mulVec_edgeWalk K γ v R u hu, (ofNat_val_succ j).2,
        (Simplex.vertex_eq_or (hq.trans (Finset.pair_comm _ _)) hgt).1, Pi.neg_apply,
        neg_one_mul]
  · rw [if_neg hq, if_neg hq, map_zero, Matrix.zero_mulVec, Pi.zero_apply]

end Parallel

/-- **The twisted chain of a closed edge path** is its chain over the group ring tensored with
the vector at its start. -/
theorem edgeLoopChain_eq_blockVec (R : FundamentalGroup X x₀ →* Matrix (Fin 3) (Fin 3) ℂ)
    (u : Fin K.numVertices → Fin 3 → ℂ)
    (hu : ∀ j, R (K.edgeLoop γ (v j) (v (j + 1))) *ᵥ u (v j) = u (v (j + 1))) :
    K.edgeLoopChain v u =
      Torsion.blockVec (Torsion.representationBlocks R) (K.edgeWalkChain γ v) (u (v 0)) :=
  funext fun q => (blockVec_edgeWalkChain K γ v R u hu q).symm

/-- A closed simplex lies in those of larger vertex sets. -/
theorem carrier_mono {s t : Finset (Fin K.numVertices)} (h : s ⊆ t) :
    K.carrier s ⊆ K.carrier t :=
  image_mono fun _ hp => ⟨hp.1, fun i hi => hp.2 i fun his => hi (h his)⟩

/-- A path in a closed edge with the ends of the edge is homotopic to the edge. -/
theorem homotopic_edgePath {a b : Fin K.numVertices} (hab : {a, b} ∈ K.faces)
    (P : Path (K.vertex a) (K.vertex b)) (hP : ∀ s, P s ∈ K.carrier {a, b}) :
    P.Homotopic (K.edgePath hab) := by
  let P' : Path (K.complex.vertex a) (K.complex.vertex b) :=
    (P.map K.toHomeomorph.symm.continuous).cast (K.toHomeomorph.symm_apply_apply _).symm
      (K.toHomeomorph.symm_apply_apply _).symm
  have hP' : ∀ s, (P' s : Fin K.numVertices → ℝ) ∈
      AbstractSimplicialComplex.closedFace {a, b} := fun s => by
    obtain ⟨p, hp, hps⟩ := hP s
    show (K.toHomeomorph.symm (P s) : Fin K.numVertices → ℝ) ∈ _
    rw [← hps, Homeomorph.symm_apply_apply]
    exact hp
  have h := (K.complex.homotopic_of_mem_closedFace hab P'
    (K.complex.linePath _ _ (K.segment_vertex_mem_realization hab)) hP'
    fun s => K.linePath_vertex_mem_closedFace _ (by simp) (by simp) s).map
      (⟨K.toHomeomorph, K.toHomeomorph.continuous⟩ : C(_, X))
  have e : P'.map (⟨K.toHomeomorph, K.toHomeomorph.continuous⟩ : C(_, X)).continuous = P :=
    Path.ext (funext fun s => K.toHomeomorph.apply_symm_apply (P s))
  rw [e] at h
  exact h

/-- **The class of a loop along a closed edge path.** -/
theorem edgeWalk_eq_fromPath {A : Set X} {c : C(Circle, X)} (hc : K.IsEdgeLoop A v c)
    (ℓ : Path (K.vertex (v 0)) (K.vertex (v 0)))
    (hℓ : ∀ s : I, ℓ s = c (Circle.exp (2 * Real.pi * s))) :
    K.edgeWalk γ v (m + 1) =
      FundamentalGroup.fromPath
        ((γ _).trans ((Path.Homotopic.Quotient.mk ℓ).trans (γ _).symm)) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  let t : ℕ → I := fun j => Set.projIcc 0 1 zero_le_one ((j : ℝ) / (m + 1))
  have ht : ∀ j, j ≤ m + 1 → (t j : ℝ) = (j : ℝ) / (m + 1) := fun j hj => by
    have h1 : (j : ℝ) / (m + 1) ≤ 1 := (div_le_one hm).2 (by exact_mod_cast hj)
    simp [t, Set.projIcc_of_mem zero_le_one ⟨div_nonneg j.cast_nonneg hm.le, h1⟩]
  -- the place of the `j`th vertex
  have hvert : ∀ k : Fin (m + 1), ℓ (t k) = K.vertex (v k) := fun k => by
    rw [hℓ, ht _ k.2.le]
    exact (hc k).2.2.1
  have main : ∀ j, j ≤ m + 1 → ∀ b, b = v (Fin.ofNat (m + 1) j) → ∀ e : ℓ (t j) = K.vertex b,
      K.edgeWalk γ v j = FundamentalGroup.fromPath ((γ (K.vertex (v 0))).trans
        ((Path.Homotopic.Quotient.mk ((ℓ.subpath 0 (t j)).cast ℓ.source.symm e.symm)).trans
          (γ (K.vertex b)).symm)) := by
    intro j
    induction j with
    | zero =>
      rintro - b rfl e
      have h0 : (ℓ.subpath 0 (t 0)).cast ℓ.source.symm e.symm = Path.refl _ := by
        ext s
        have : t 0 = 0 := Subtype.ext (by simpa using ht 0 (Nat.zero_le _))
        show ℓ (Set.Icc.convexComb 0 (t 0) s) = _
        rw [this]
        simp
      rw [h0, Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
      exact (Path.Homotopic.Quotient.trans_symm _).symm
    | succ j ih =>
      rintro hj b rfl e
      have hjm : j < m + 1 := hj
      set k : Fin (m + 1) := Fin.ofNat (m + 1) j with hk
      have hkj : (k : ℕ) = j := Nat.mod_eq_of_lt hjm
      have hk1 : Fin.ofNat (m + 1) (j + 1) = k + 1 := by
        rw [← hkj]
        exact (ofNat_val_succ k).2
      have e₀ : ℓ (t j) = K.vertex (v k) := by
        rw [← hkj]
        exact hvert k
      rw [edgeWalk, ih hjm.le (v k) rfl e₀]
      generalize Fin.ofNat (m + 1) (j + 1) = k' at hk1 e
      subst hk1
      have hab := (hc k).1
      have hseg : (((ℓ.subpath (t j) (t (j + 1))).cast e₀.symm e.symm)).Homotopic
          (K.edgePath hab) := by
        refine K.homotopic_edgePath hab _ fun s => ?_
        show ℓ (Set.Icc.convexComb (t j) (t (j + 1)) s) ∈ _
        rw [hℓ, show ((Set.Icc.convexComb (t j) (t (j + 1)) s : I) : ℝ) =
          ((k : ℕ) + (s : ℝ)) / (m + 1) by
            rw [Set.Icc.coe_convexComb, ht _ hjm.le, ht _ hj, hkj]
            push_cast
            ring]
        exact (hc k).2.2.2 s
      rw [K.edgeLoop_of_mem γ hab, FundamentalGroup.mul_def,
        ← Path.Homotopic.Quotient.eq.2 hseg]
      have hsub : (Path.Homotopic.Quotient.mk
            ((ℓ.subpath 0 (t j)).cast ℓ.source.symm e₀.symm)).trans
          (Path.Homotopic.Quotient.mk ((ℓ.subpath (t j) (t (j + 1))).cast e₀.symm e.symm)) =
          Path.Homotopic.Quotient.mk ((ℓ.subpath 0 (t (j + 1))).cast ℓ.source.symm e.symm) := by
        rw [← Path.Homotopic.Quotient.mk_trans]
        refine Path.Homotopic.Quotient.eq.2 ?_
        rw [show ((ℓ.subpath 0 (t j)).cast ℓ.source.symm e₀.symm).trans
            ((ℓ.subpath (t j) (t (j + 1))).cast e₀.symm e.symm) =
          ((ℓ.subpath 0 (t j)).trans (ℓ.subpath (t j) (t (j + 1)))).cast ℓ.source.symm e.symm by
            ext s
            simp [Path.trans_apply]]
        exact Path.Homotopic.pathCast ⟨Path.Homotopy.subpathTransSubpath ℓ 0 (t j) (t (j + 1))⟩
          _ _
      rw [← hsub]
      simp only [FundamentalGroup.fromPath, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (γ (K.vertex (v k))).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  have ht1 : t (m + 1) = 1 := Subtype.ext (by
    rw [ht _ le_rfl]
    push_cast
    exact div_self hm.ne')
  have e : ℓ (t (m + 1)) = K.vertex (v 0) := by
    rw [ht1, ℓ.target]
  rw [main (m + 1) le_rfl (v 0) (congrArg v (Fin.ext (Nat.mod_self _)).symm) e]
  congr 4
  ext s
  show ℓ (Set.Icc.convexComb 0 (t (m + 1)) s) = ℓ s
  rw [ht1]
  congr 1
  ext
  simp

/-- **Freely homotopic loops in a set are conjugate by a path in the set.** -/
theorem exists_path_of_homotopicWith {B : Set X} {c c' : C(Circle, X)}
    (h : c.HomotopicWith c' fun l => ∀ θ, l θ ∈ B) :
    ∃ η : Path (c 1) (c' 1), (∀ s, η s ∈ B) ∧
      (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c)).trans
          (Path.Homotopic.Quotient.mk η) =
        (Path.Homotopic.Quotient.mk η).trans
          (Path.Homotopic.Quotient.mk (FundamentalGroup.circleLoop c')) := by
  obtain ⟨H⟩ := h
  let η : Path (c 1) (c' 1) :=
    { toFun := fun s => H (s, 1)
      continuous_toFun := by fun_prop
      source' := H.apply_zero 1
      target' := H.apply_one 1 }
  refine ⟨η, fun s => H.prop' s 1, ?_⟩
  -- two paths round the square
  let G : C(I × I, X) := ⟨fun z => H (z.1, Circle.exp (2 * Real.pi * z.2)), by fun_prop⟩
  let e : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let P := ((Path.refl (0 : I)).trans e).prod (e.trans (Path.refl 1))
  let Q := (e.trans (Path.refl (1 : I))).prod ((Path.refl 0).trans e)
  have hsc : ∀ p q : Path (0 : I) 1, p.Homotopic q := by
    have hI : Convex ℝ (Set.Icc (0 : ℝ) 1) := convex_Icc 0 1
    have := simplyConnectedSpace_of_convex hI (0 : I)
    exact fun p q => SimplyConnectedSpace.paths_homotopic p q
  have hPQ : P.Homotopic Q := by
    obtain ⟨a⟩ := hsc ((Path.refl (0 : I)).trans e) (e.trans (Path.refl 1))
    obtain ⟨b⟩ := hsc (e.trans (Path.refl 1)) ((Path.refl (0 : I)).trans e)
    exact ⟨Path.Homotopic.prodHomotopy a b⟩
  have hG := Path.Homotopic.Quotient.eq.2 ((hPQ.map G).pathCast
    (show c 1 = G (0, 0) by simp [G]) (show c' 1 = G (1, 1) by simp [G]))
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine (Eq.trans ?_ (hG.trans ?_))
  all_goals
    congr 1
    ext s
    simp only [P, Q, G, Path.trans_apply, Path.cast_coe, Path.map_coe, Function.comp_apply,
      Path.prod_coe, ContinuousMap.coe_mk]
    split_ifs
    all_goals
      simp [η, FundamentalGroup.circleLoop, e]
    all_goals rfl

/-- **A condition that moves along edges holds on a connected subcomplex.** -/
theorem forall_vertex_of_edges {A : Set X} (hA : IsPreconnected A)
    (hcov : ∀ x ∈ A, ∃ s ∈ K.faces, K.carrier s ⊆ A ∧ x ∈ K.carrier s)
    (P : Fin K.numVertices → Prop)
    (hstep : ∀ x y, {x, y} ∈ K.faces → K.carrier {x, y} ⊆ A → P x → P y)
    {a b : Fin K.numVertices} (ha : K.vertex a ∈ A) (hPa : P a) (hb : K.vertex b ∈ A) : P b := by
  let U : Prop → Set X := fun good => ⋃ s ∈ {s | s ∈ K.faces ∧ K.carrier s ⊆ A ∧
    ∀ i ∈ s, (P i ↔ good)}, K.carrier s
  have hclosed : ∀ good, IsClosed (U good) := fun good =>
    (Set.toFinite _).isClosed_biUnion fun s _ => K.toHomeomorph.isClosedMap _
      ((AbstractSimplicialComplex.isClosed_closedFace s).preimage continuous_subtype_val)
  have hvert : ∀ {i s}, K.vertex i ∈ K.carrier s → i ∈ s := by
    rintro i s ⟨p, hp, hps⟩
    rw [K.toHomeomorph.injective hps] at hp
    exact AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hp
      (by simp [AbstractSimplicialComplex.coe_vertex])
  have huniform : ∀ s ∈ K.faces, K.carrier s ⊆ A →
      (∀ i ∈ s, (P i ↔ True)) ∨ ∀ i ∈ s, (P i ↔ False) := by
    intro s hs hsA
    by_cases hex : ∃ i ∈ s, P i
    · obtain ⟨i, hi, hPi⟩ := hex
      refine Or.inl fun j hj => iff_true_intro ?_
      exact hstep i j (K.pair_mem_faces hs hi hj) ((K.carrier_mono
        (Finset.insert_subset hi (Finset.singleton_subset_iff.2 hj))).trans hsA) hPi
    · exact Or.inr fun j hj => iff_false_intro fun hP => hex ⟨j, hj, hP⟩
  have hsub : A ⊆ U True ∪ U False := by
    intro x hx
    obtain ⟨s, hs, hsA, hxs⟩ := hcov x hx
    rcases huniform s hs hsA with h | h
    · exact Or.inl (mem_iUnion₂.2 ⟨s, ⟨hs, hsA, h⟩, hxs⟩)
    · exact Or.inr (mem_iUnion₂.2 ⟨s, ⟨hs, hsA, h⟩, hxs⟩)
  by_contra hPb
  obtain ⟨x, -, hxT, hxF⟩ := isPreconnected_closed_iff.1 hA _ _ (hclosed True) (hclosed False) hsub
    (by
      refine ⟨K.vertex a, ha, ?_⟩
      rcases hsub ha with h | h
      · exact h
      · obtain ⟨s, ⟨-, -, h2⟩, hs⟩ := mem_iUnion₂.1 h
        exact ((h2 a (hvert hs)).1 hPa).elim)
    (by
      refine ⟨K.vertex b, hb, ?_⟩
      rcases hsub hb with h | h
      · obtain ⟨s, ⟨-, -, h2⟩, hs⟩ := mem_iUnion₂.1 h
        exact absurd ((h2 b (hvert hs)).2 trivial) hPb
      · exact h)
  obtain ⟨s, ⟨-, -, hs⟩, p, hp, rfl⟩ := mem_iUnion₂.1 hxT
  obtain ⟨s', ⟨-, -, hs'⟩, p', hp', hpp⟩ := mem_iUnion₂.1 hxF
  obtain rfl := K.toHomeomorph.injective hpp
  obtain ⟨i, hi⟩ := K.complex.exists_mem_openStar p'
  exact (hs' i (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hp'
    (ne_of_gt hi))).1 ((hs i (AbstractSimplicialComplex.mem_of_mem_closedFace_of_ne_zero hp
    (ne_of_gt hi))).2 trivial)

/-- **Signs that make the triangles of a subcomplex a cycle make one of the twisted chain of a
parallel vector.** -/
theorem twistedBoundary_mulVec_signing {F : Type*} [Field F] {k : ℕ}
    (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F) {A : Set X}
    (ε : K.Simplex 2 → ℤ) (hεA : ∀ s, ε s ≠ 0 → K.carrier s.1 ⊆ A)
    (hsum : ∀ e : Finset (Fin K.numVertices), ∑ s : K.Simplex 2, ∑ i ∈ s.1,
      (if s.1.erase i = e then ε s * (-1) ^ (s.1.filter (· < i)).card else 0) = 0)
    (u : Fin K.numVertices → Fin k → F)
    (hu : ∀ x y, {x, y} ∈ K.faces → K.carrier {x, y} ⊆ A →
      (ρ (K.edgeLoop γ x y) : Matrix (Fin k) (Fin k) F) *ᵥ u x = u y) :
    K.twistedBoundary ρ γ 1 *ᵥ (fun q => (ε q.1 : F) * u (q.1.vertex 0) q.2) = 0 := by
  funext p
  have key : ∀ q : K.Simplex 2,
      (∑ b, K.twistedBoundary ρ γ 1 p (q, b) * ((ε q : F) * u (q.vertex 0) b)) =
        ((∑ i ∈ q.1, if q.1.erase i = p.1.1 then ε q * (-1) ^ (q.1.filter (· < i)).card else 0 :
          ℤ) : F) * u (p.1.vertex 0) p.2 := by
    intro q
    simp only [twistedBoundary, Finset.sum_mul, Int.cast_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases he : q.1.erase i = p.1.1
    · simp only [if_pos he]
      rcases eq_or_ne (ε q) 0 with h0 | h0
      · simp [h0]
      · have hp0 : p.1.vertex 0 ∈ q.1 :=
          Finset.mem_of_mem_erase (a := i) (by rw [he]; exact Finset.orderEmbOfFin_mem _ _ _)
        have hq0 : q.vertex 0 ∈ q.1 := Finset.orderEmbOfFin_mem _ _ _
        rw [← hu _ _ (K.pair_mem_faces q.2.1 hq0 hp0) ((K.carrier_mono
          (Finset.insert_subset hq0 (Finset.singleton_subset_iff.2 hp0))).trans (hεA q h0)),
          Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        push_cast
        ring
    · simp [if_neg he]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply,
    Finset.sum_congr rfl fun q _ => key q, ← Finset.sum_mul, ← Int.cast_sum, hsum, Int.cast_zero,
    zero_mul]

section Blocks

variable {F : Type} [Field F] {k : ℕ}
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin k) F) {N d : ℕ → ℕ}
  (e : ∀ n, K.Simplex n × Fin k ≃ Fin (N n))

/-- **The twisted complex is the complex of the blocks**, with the same torsion in corresponding
bases of the homology. -/
theorem exists_blocks_basis
    (h : ∀ i, Module.Basis (Fin (d i)) F ((K.twistedChainComplex ρ γ).homology i)) :
    ∃ h' : ∀ i, Module.Basis (Fin (d i)) F ((Torsion.matrixComplex
        (fun n => Matrix.comp _ _ _ _ F
          ((K.universalBoundary γ n).map (Torsion.representationBlocks (coeffHom ρ))))
        (Torsion.comp_map_mul_eq_zero _ _ (K.universalBoundary_mul γ))).homology i),
      Torsion.torsion _ (Torsion.matrixBasis _ (Torsion.comp_map_mul_eq_zero _ _
          (K.universalBoundary_mul γ)) e) h' =
        Torsion.torsion _ (K.twistedBasis ρ γ e) h ∧
      ∀ i (z : (K.twistedChainComplex ρ γ).cycles i), ∃ z',
        ((Torsion.matrixComplex (fun n => Matrix.comp _ _ _ _ F
          ((K.universalBoundary γ n).map (Torsion.representationBlocks (coeffHom ρ))))
          (Torsion.comp_map_mul_eq_zero _ _
          (K.universalBoundary_mul γ))).iCycles i).hom z' =
            ((K.twistedChainComplex ρ γ).iCycles i).hom z ∧
        ∀ j, ((K.twistedChainComplex ρ γ).homologyπ i).hom z = h i j →
          ((Torsion.matrixComplex (fun n => Matrix.comp _ _ _ _ F
          ((K.universalBoundary γ n).map (Torsion.representationBlocks (coeffHom ρ))))
          (Torsion.comp_map_mul_eq_zero _ _
            (K.universalBoundary_mul γ))).homologyπ i).hom z' = h' i j :=
  Torsion.exists_matrixComplex_basis_of_eq (M := fun n => K.twistedBoundary ρ γ n)
    (fun n => K.twistedBoundary_mul_twistedBoundary ρ γ n) _
    (funext fun n => K.twistedBoundary_eq_comp ρ γ n) e h

/-- The same from the blocks to the twisted complex. -/
theorem exists_twisted_basis
    (h : ∀ i, Module.Basis (Fin (d i)) F ((Torsion.matrixComplex
        (fun n => Matrix.comp _ _ _ _ F
          ((K.universalBoundary γ n).map (Torsion.representationBlocks (coeffHom ρ))))
        (Torsion.comp_map_mul_eq_zero _ _ (K.universalBoundary_mul γ))).homology i)) :
    ∃ h' : ∀ i, Module.Basis (Fin (d i)) F ((K.twistedChainComplex ρ γ).homology i),
      Torsion.torsion _ (K.twistedBasis ρ γ e) h' =
        Torsion.torsion _ (Torsion.matrixBasis _ (Torsion.comp_map_mul_eq_zero _ _
          (K.universalBoundary_mul γ)) e) h ∧
      ∀ i (z : (Torsion.matrixComplex (fun n => Matrix.comp _ _ _ _ F
          ((K.universalBoundary γ n).map (Torsion.representationBlocks (coeffHom ρ))))
          (Torsion.comp_map_mul_eq_zero _ _
          (K.universalBoundary_mul γ))).cycles i), ∃ z',
        ((K.twistedChainComplex ρ γ).iCycles i).hom z' =
          ((Torsion.matrixComplex (fun n => Matrix.comp _ _ _ _ F
          ((K.universalBoundary γ n).map (Torsion.representationBlocks (coeffHom ρ))))
          (Torsion.comp_map_mul_eq_zero _ _
            (K.universalBoundary_mul γ))).iCycles i).hom z ∧
        ∀ j, ((Torsion.matrixComplex (fun n => Matrix.comp _ _ _ _ F
          ((K.universalBoundary γ n).map (Torsion.representationBlocks (coeffHom ρ))))
          (Torsion.comp_map_mul_eq_zero _ _
            (K.universalBoundary_mul γ))).homologyπ i).hom z = h i j →
          ((K.twistedChainComplex ρ γ).homologyπ i).hom z' = h' i j :=
  Torsion.exists_matrixComplex_basis_of_eq _
    (fun n => K.twistedBoundary_mul_twistedBoundary ρ γ n)
    (funext fun n => (K.twistedBoundary_eq_comp ρ γ n).symm) e h

end Blocks

end TriangulationB

end

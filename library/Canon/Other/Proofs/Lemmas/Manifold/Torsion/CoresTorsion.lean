import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreCut
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CorePolygon
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoreTorsion
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CycleBasis
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CellularComplexExists
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverExists
import Canon.Other.Proofs.Lemmas.Topology.CWComplex.LocallyPathConnected

/-!
# The torsion of a space that contains circles made of cells

Disjoint embedded circles made of cells are cut off a finite complex as a subcomplex with the
homology of the circles. A spider glued along their edges, in the directions of the circles, has
the torsion `(-1) ^ p (-1) ^ m / ∏ (T k - 1)` times the contribution of the other cells, `T k`
being the value of the homomorphism on the `k`-th circle and `(-1) ^ p` the sign of the cut.

## Main definitions

* `Canon.EulerSpider.CircleCut`: a complex cut along circles along which its spider is glued.

## Main results

* `Canon.EulerSpider.exists_circleCut`
* `Canon.EulerSpider.CircleCut.isTuraevTorsion`
-/

noncomputable section

open CategoryTheory Matrix Metric Module Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- An edge as a singular simplex, taken with a direction, is the difference of its halves. -/
theorem zsmul_class_cellMap_eq (e : Cell X 1) (u : ℤˣ) :
    (u : ℤ) • Hurewicz.class' ((cellMap 1 e).comp (simplexToCube 1)) =
      Hurewicz.pathClass (halfEdge e (-u)) - Hurewicz.pathClass (halfEdge e u) := by
  have h1 : Hurewicz.class' ((cellMap 1 e).comp (simplexToCube 1)) =
      Hurewicz.pathClass (halfEdge e (-1)) - Hurewicz.pathClass (halfEdge e 1) := by
    have hmem : ∀ t : unitInterval,
        ((fun _ => 2 * (t : ℝ) - 1) : Fin 1 → ℝ) ∈ closedBall (0 : Fin 1 → ℝ) 1 := fun t => by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      exact fun _ => abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have hcont : Continuous fun t : unitInterval =>
        (⟨_, hmem t⟩ : closedBall (0 : Fin 1 → ℝ) 1) :=
      Continuous.subtype_mk (by fun_prop) _
    let q : Path (cubeEnd (-1)) (cubeEnd 1) :=
      { toFun := fun t => ⟨_, hmem t⟩
        continuous_toFun := hcont
        source' := Subtype.ext (funext fun _ => by simp [cubeEnd])
        target' := Subtype.ext (funext fun _ => by norm_num [cubeEnd]) }
    rw [← pathClass_map_cellMap e 1 q]
    refine congrArg Hurewicz.class' (ContinuousMap.ext fun t => congrArg (cellMap 1 e)
      (Subtype.ext (funext fun i => ?_)))
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [TorsionExample.simplexToCube_one]
    rfl
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [h1]
  · rw [neg_neg]
    simp [h1]

variable [RelCWComplex.Finite (univ : Set X)] {x : X}

/-- The class at an end does not depend on how the cells are named. -/
theorem EulerSpider.endClass_congr (s : EulerSpider X x) {e e' : Cell X 1} {u u' : ℤˣ}
    {v v' : Cell X 0} (he : e = e') (hu : u = u') (hv : v = v')
    (h : cellMap 1 e (cubeEnd u) = cellCenter 0 v)
    (h' : cellMap 1 e' (cubeEnd u') = cellCenter 0 v') : s.endClass h = s.endClass h' := by
  subst he hu hv
  rfl

/-- Being glued does not depend on how the cells are named. -/
theorem EulerSpider.IsGlued.congr {s : EulerSpider X x} {e e' : Cell X 1} {u u' : ℤˣ}
    {v v' : Cell X 0} (he : e = e') (hu : u = u') (hv : v = v')
    {h : cellMap 1 e (cubeEnd u) = cellCenter 0 v}
    {h' : cellMap 1 e' (cubeEnd u') = cellCenter 0 v'} (hg : s.IsGlued h) : s.IsGlued h' := by
  subst he hu hv
  exact hg

namespace EulerSpider

open CellularChainComplex (realAugmentation)

variable [T2Space X]

open scoped Classical in
/-- A cellular complex along the arcs of a spider cut along circles made of cells, along the edges
of which the spider is glued: the part of the circles, with one vertex and the fundamental cycle
of each as the bases of its homology, and the part of the other cells. -/
structure CircleCut (s : EulerSpider X x) {m : ℕ} (δ : Fin m → C(Circle, X)) where
  /-- The maximal abelian covering. -/
  cover : MaximalAbelianCover X x
  /-- The point over the base point. -/
  base : cover.proj ⁻¹' {x}
  /-- The complex of the lifts along the arcs. -/
  complex : CellularChainComplex cover
  center_eq : ∀ i j, (complex.lift i j).center =
    cover.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, complex.order i j⟩) base
  orientation_eq : ∀ i j, complex.orientation i j = 1
  length_eq : complex.complex.length = 3
  /-- The subcomplex of the circles. -/
  circlePart : BasedChainComplex (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
  /-- The quotient on the other cells. -/
  restPart : BasedChainComplex (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
  circlePart_length : circlePart.length = 3
  restPart_length : restPart.length = 3
  circlePart_rank : ∀ i, 2 ≤ i → circlePart.rank i = 0
  /-- The splitting of the cells. -/
  split : ∀ i, Fin (complex.complex.rank i) ≃ Fin (circlePart.rank i) ⊕ Fin (restPart.rank i)
  /-- The boundaries of the other cells in the circles. -/
  mixed : ∀ i, Matrix (Fin (circlePart.rank i)) (Fin (restPart.rank (i + 1)))
    (MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)))
  submatrix_differential : ∀ i,
    (complex.complex.differential i).submatrix (split i).symm (split (i + 1)).symm =
      fromBlocks (circlePart.differential i) (mixed i) 0 (restPart.differential i)
  isLeft_split_iff : ∀ i j, (split i j).isLeft ↔
    ∃ k, RelCWComplex.openCell (C := (univ : Set X)) i (complex.order i j) ⊆ range (δ k)
  /-- The vertex at which an edge of a circle starts. -/
  tail : Fin (circlePart.rank 1) ≃ Fin (circlePart.rank 0)
  /-- The direction of an edge in its circle. -/
  direction : Fin (circlePart.rank 1) → ℤˣ
  isGlued_tail : ∀ e, ∃ h :
    cellMap 1 (complex.order 1 ((split 1).symm (.inl e))) (cubeEnd (-direction e)) =
      cellCenter 0 (complex.order 0 ((split 0).symm (.inl (tail e)))), s.IsGlued h
  /-- A circle runs along each of its edges from the tail to the head. -/
  exists_times : ∀ e, ∃ (k : Fin m) (a b : ℝ), a < b ∧ b ≤ a + 1 ∧
    RelCWComplex.openCell (C := (univ : Set X)) 1 (complex.order 1 ((split 1).symm (.inl e))) =
      (fun t => δ k (Circle.exp (2 * Real.pi * t))) '' Ioo a b ∧
    δ k (Circle.exp (2 * Real.pi * a)) =
      cellCenter 0 (complex.order 0 ((split 0).symm (.inl (tail e)))) ∧
    δ k (Circle.exp (2 * Real.pi * b)) =
      cellMap 1 (complex.order 1 ((split 1).symm (.inl e))) (cubeEnd (direction e))
  /-- The coefficients of the circles at their edges. -/
  core : Fin m → Fin (circlePart.rank 1) → ℤ
  core_eq : ∀ k e, core k e = if RelCWComplex.openCell (C := (univ : Set X)) 1
    (complex.order 1 ((split 1).symm (.inl e))) ⊆ range (δ k) then (direction e : ℤ) else 0
  homologyClassHom_eq : ∀ k, EulerChain.homologyClassHom (loopHomologyClass (δ k)) =
    ∑ e, core k e • Hurewicz.class'
      ((cellMap 1 (complex.order 1 ((split 1).symm (.inl e)))).comp (simplexToCube 1))
  core_mem_cycles : ∀ k, (fun e => (core k e : ℝ)) ∈
    (circlePart.baseChange realAugmentation).cycles 1
  /-- A vertex of each circle. -/
  point : Fin m → Fin (circlePart.rank 0)
  point_mem : ∀ k, cellCenter 0 (complex.order 0 ((split 0).symm (.inl (point k)))) ∈ range (δ k)
  betti_zero : (circlePart.baseChange realAugmentation).betti 0 = m
  betti_one : (circlePart.baseChange realAugmentation).betti 1 = m
  /-- The bases of the homology of the circles. -/
  basis : (circlePart.baseChange realAugmentation).HomologyBasis
  basis_zero : ∀ (j : Fin ((circlePart.baseChange realAugmentation).betti 0)) (k : Fin m),
    (j : ℕ) = k → basis 0 j = (circlePart.baseChange realAugmentation).homologyMk 0
      ⟨Pi.single (point k) 1, trivial⟩
  basis_one : ∀ (j : Fin ((circlePart.baseChange realAugmentation).betti 1)) (k : Fin m),
    (j : ℕ) = k → basis 1 j = (circlePart.baseChange realAugmentation).homologyMk 1
      ⟨_, core_mem_cycles k⟩
  sign_mul_torsion : ∀ {F : Type} [Field F]
    (φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F) (T : Fin m → F),
    (∀ k g, hurewiczHom x (Additive.ofMul g) = loopHomologyClass (δ k) →
      φ (MonoidAlgebra.of ℤ _ g) = T k) →
    (∀ k, T k ≠ 1) →
    ∃ h : (circlePart.baseChange φ).IsAcyclic,
      ((SignType.sign ((circlePart.baseChange realAugmentation).signRefinedTorsion basis) : ℤ) :
        F) * h.torsion = (-1) ^ m * (∏ k, (T k - 1))⁻¹

/-- The torsion of the Euler structure of a cut spider: the value of the circles times that of the
other cells, with the sign of the cut. -/
theorem CircleCut.isTuraevTorsion [ConnectedSpace X] {s : EulerSpider X x} {m : ℕ}
    {δ : Fin m → C(Circle, X)} (C : s.CircleCut δ) {F : Type} [Field F]
    {φ : MonoidAlgebra ℤ (Abelianization (FundamentalGroup X x)) →+* F} {T : Fin m → F}
    (hT : ∀ k g, hurewiczHom x (Additive.ofMul g) = loopHomologyClass (δ k) →
      φ (MonoidAlgebra.of ℤ _ g) = T k)
    (hT1 : ∀ k, T k ≠ 1) {ω : HomologyOrientation X} {hbC : C.complex.realComplex.HomologyBasis}
    (hp : C.complex.IsPositiveBasis ω hbC)
    {hbQ : (C.restPart.baseChange realAugmentation).HomologyBasis} {p : ℕ}
    (hpos : 0 < (-1) ^ p * ((BasedChainComplex.extensionSign C.split 3 : ℤ) : ℝ) *
      C.complex.realComplex.signRefinedTorsion hbC *
        ((C.circlePart.baseChange realAugmentation).signRefinedTorsion C.basis *
          (C.restPart.baseChange realAugmentation).signRefinedTorsion hbQ))
    {z : F} (hz : (¬(C.restPart.baseChange φ).IsAcyclic ∧ z = 0) ∨
      ∃ hQ : (C.restPart.baseChange φ).IsAcyclic,
        ((SignType.sign ((C.restPart.baseChange realAugmentation).signRefinedTorsion hbQ) : ℤ) :
          F) * hQ.torsion = z) :
    IsTuraevTorsion φ s.eulerStructure ω ((-1) ^ p * ((-1) ^ m * (∏ k, (T k - 1))⁻¹) * z) := by
  obtain ⟨hA, hval⟩ := C.sign_mul_torsion φ T hT hT1
  exact C.complex.isTuraevTorsion_of_linkingCut s C.center_eq C.split C.submatrix_differential
    C.length_eq.le C.circlePart_length.le C.restPart_length.le hp hpos φ hA hval hz

open CellularChainComplex BasedChainComplex Fin.NatCast in
/-- Disjoint circles made of cells in a complex of dimension three: some spider, glued along
their edges and agreeing with a given one elsewhere, is cut along them. -/
theorem exists_circleCut [ConnectedSpace X]
    (hdim : ∀ n, 3 < n → IsEmpty (Cell X n)) {m : ℕ} (δ : Fin m → C(Circle, X))
    (hδ : ∀ k, Function.Injective (δ k))
    (hdisj : Pairwise fun k l => Disjoint (range (δ k)) (range (δ l)))
    (hsub : ∀ k (a : Σ n, Cell X n),
      (RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ∩ range (δ k)).Nonempty →
        RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range (δ k))
    (s₀ : EulerSpider X x) :
    ∃ s : EulerSpider X x,
      (∀ a : Σ n, Cell X n, (a.1 = 1 → ∀ k,
        ¬ RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range (δ k)) →
          s.arc a = s₀.arc a) ∧
      Nonempty (s.CircleCut δ) := by
  classical
  choose n hn v e u htl hhd hvi hei hiff htimes hcls using fun k =>
    exists_polygon (δ k) (hδ k) (hsub k)
  let inCore : (Σ n, Cell X n) → Prop := fun a =>
    ∃ k, RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range (δ k)
  have huniq : ∀ (a : Σ n, Cell X n) {k l},
      RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range (δ k) →
      RelCWComplex.openCell (C := (univ : Set X)) a.1 a.2 ⊆ range (δ l) → k = l :=
    fun a k l hk hl => by
      by_contra h
      exact Set.disjoint_left.1 (hdisj h) (hk (cellCenter_mem_openCell a))
        (hl (cellCenter_mem_openCell a))
  -- the vertices and the edges of all the circles
  let vv : (Σ k, Fin (n k)) → Cell X 0 := fun q => v q.1 q.2
  let ee : (Σ k, Fin (n k)) → Cell X 1 := fun q => e q.1 q.2
  have hvk : ∀ q, RelCWComplex.openCell (C := (univ : Set X)) 0 (vv q) ⊆ range (δ q.1) :=
    fun q => (hiff q.1 ⟨0, _⟩).2 (Or.inl ⟨q.2, rfl⟩)
  have hek : ∀ q, RelCWComplex.openCell (C := (univ : Set X)) 1 (ee q) ⊆ range (δ q.1) :=
    fun q => (hiff q.1 ⟨1, _⟩).2 (Or.inr ⟨q.2, rfl⟩)
  have hvv : Function.Injective vv := by
    rintro ⟨k, i⟩ ⟨l, j⟩ h
    obtain rfl := huniq ⟨0, vv ⟨k, i⟩⟩ (hvk ⟨k, i⟩) (h ▸ hvk ⟨l, j⟩)
    obtain rfl := hvi k h
    rfl
  have hee : Function.Injective ee := by
    rintro ⟨k, i⟩ ⟨l, j⟩ h
    obtain rfl := huniq ⟨1, ee ⟨k, i⟩⟩ (hek ⟨k, i⟩) (h ▸ hek ⟨l, j⟩)
    obtain rfl := hei k h
    rfl
  have hcases : ∀ a, inCore a → (∃ q, a = ⟨0, vv q⟩) ∨ ∃ q, a = ⟨1, ee q⟩ :=
    fun a ⟨k, hk⟩ => ((hiff k a).1 hk).imp (fun ⟨j, hj⟩ => ⟨⟨k, j⟩, hj⟩)
      fun ⟨j, hj⟩ => ⟨⟨k, j⟩, hj⟩
  -- the spider, glued along the edges
  obtain ⟨s, hoff, hg⟩ := s₀.exists_isGlued hee (fun q => -u q.1 q.2) vv fun q => htl q.1 q.2
  refine ⟨s, fun a ha => hoff a fun q hq => ?_, ?_⟩
  · subst hq
    exact ha rfl q.1 (hek q)
  -- the complex of lifts
  have := locallyPathConnectedSpace_of_finite X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨P⟩ := MaximalAbelianCover.nonempty x
  obtain ⟨p₀, hp₀⟩ := P.isQuotientCoveringMap.surjective x
  let x₀ : P.proj ⁻¹' {x} := ⟨p₀, hp₀⟩
  obtain ⟨K₀, hor₀, hc₀⟩ := CellularChainComplex.exists_orientation_eq_one_center_eq P fun i a =>
    P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, a⟩) x₀
  let K : CellularChainComplex P :=
    { complex :=
        { length := 3
          rank := K₀.complex.rank
          rank_eq_zero := fun i hi => by
            have := hdim i hi
            simpa using Fintype.card_congr ((K₀.order i).trans (Equiv.equivEmpty _))
          differential := K₀.complex.differential
          differential_mul := K₀.complex.differential_mul }
      order := K₀.order
      orientation := K₀.orientation
      lift := K₀.lift
      differential_spec := K₀.differential_spec }
  have hc : ∀ i j, (K.lift i j).center =
      P.isQuotientCoveringMap.isCoveringMap.monodromy (s.arc ⟨i, K.order i j⟩) x₀ := hc₀
  have hor : ∀ i j, K.orientation i j = 1 := hor₀
  -- the cut
  let S : ∀ i, Finset (Fin (K.complex.rank i)) := fun i =>
    Finset.univ.filter fun j => ¬ inCore ⟨i, K.order i j⟩
  obtain ⟨A, Q, π, Y, hAL, hQL, hπS, hπ⟩ := K.complex.exists_split S fun i k hk j hj => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk hj
    rcases hcases _ hj with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact absurd (Sigma.mk.inj_iff.1 hq).1 (Nat.succ_ne_zero i)
    · obtain rfl : i = 0 := by have := (Sigma.mk.inj_iff.1 hq).1; omega
      have hje : K.order 1 j = ee q := eq_of_heq (Sigma.mk.inj_iff.1 hq).2
      have hne : ∀ q' : Σ k, Fin (n k), (K.order 0).symm (vv q') ≠ k := fun q' h =>
        hk ⟨q'.1, by rw [← h, Equiv.apply_symm_apply]; exact hvk q'⟩
      rw [differential_zero_apply K s hc (e := j) (u := u q.1 q.2)
        (head := (K.order 0).symm (vv ⟨q.1, finRotate _ q.2⟩)) (tail := (K.order 0).symm (vv q))
        (by rw [hje, Equiv.apply_symm_apply]; exact hhd q.1 q.2)
        (by rw [hje, Equiv.apply_symm_apply]; exact htl q.1 q.2),
        if_neg (hne _), if_neg (hne _), sub_zero, smul_zero]
  have hleft : ∀ i j, (π i j).isLeft ↔ inCore ⟨i, K.order i j⟩ := fun i j => by
    rw [← not_iff_not, Bool.not_eq_true, Sum.isLeft_eq_false, hπS]
    simp [S]
  have hA2 : ∀ i, 2 ≤ i → A.rank i = 0 := fun i hi => by
    by_contra h
    have j : Fin (A.rank i) := ⟨0, Nat.pos_of_ne_zero h⟩
    rcases hcases _ ((hleft i _).1 (by rw [Equiv.apply_symm_apply (π i) (.inl j)]; rfl)) with
      ⟨q, hq⟩ | ⟨q, hq⟩ <;> have := (Sigma.mk.inj_iff.1 hq).1 <;> omega
  -- the vertices and the edges of the circles as indices of the subcomplex
  have hcv : ∀ q, (π 0 ((K.order 0).symm (vv q))).isLeft := fun q =>
    (hleft 0 _).2 ⟨q.1, by rw [Equiv.apply_symm_apply]; exact hvk q⟩
  have hce : ∀ q, (π 1 ((K.order 1).symm (ee q))).isLeft := fun q =>
    (hleft 1 _).2 ⟨q.1, by rw [Equiv.apply_symm_apply]; exact hek q⟩
  let fV : (Σ k, Fin (n k)) → Fin (A.rank 0) := fun q => (π 0 _).getLeft (hcv q)
  let fE : (Σ k, Fin (n k)) → Fin (A.rank 1) := fun q => (π 1 _).getLeft (hce q)
  have hfV : ∀ q, K.order 0 ((π 0).symm (.inl (fV q))) = vv q := fun q => by simp [fV]
  have hfE : ∀ q, K.order 1 ((π 1).symm (.inl (fE q))) = ee q := fun q => by simp [fE]
  have bV : Function.Bijective fV := by
    refine ⟨fun q q' h => hvv ((hfV q).symm.trans (h ▸ hfV q')), fun j => ?_⟩
    rcases hcases _ ((hleft 0 ((π 0).symm (.inl j))).1 (by simp)) with ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨q, Sum.inl_injective ((π 0).symm.injective ((K.order 0).injective ?_))⟩
      exact (hfV q).trans (eq_of_heq (Sigma.mk.inj_iff.1 hq).2).symm
    · exact absurd (Sigma.mk.inj_iff.1 hq).1 Nat.zero_ne_one
  have bE : Function.Bijective fE := by
    refine ⟨fun q q' h => hee ((hfE q).symm.trans (h ▸ hfE q')), fun j => ?_⟩
    rcases hcases _ ((hleft 1 ((π 1).symm (.inl j))).1 (by simp)) with ⟨q, hq⟩ | ⟨q, hq⟩
    · exact absurd (Sigma.mk.inj_iff.1 hq).1 Nat.one_ne_zero
    · refine ⟨q, Sum.inl_injective ((π 1).symm.injective ((K.order 1).injective ?_))⟩
      exact (hfE q).trans (eq_of_heq (Sigma.mk.inj_iff.1 hq).2).symm
  let eV : (Σ k, Fin (n k)) ≃ Fin (A.rank 0) := Equiv.ofBijective fV bV
  let eE : (Σ k, Fin (n k)) ≃ Fin (A.rank 1) := Equiv.ofBijective fE bE
  let tail : Fin (A.rank 1) ≃ Fin (A.rank 0) := eE.symm.trans eV
  let rot : Equiv.Perm (Σ k, Fin (n k)) := Equiv.sigmaCongrRight fun k => finRotate (n k)
  let σ : Equiv.Perm (Fin (A.rank 1)) := eE.permCongr rot
  let c : Fin (A.rank 1) → Fin m := fun j => (eE.symm j).1
  let w : Fin (A.rank 1) → ℤˣ := fun j => u (eE.symm j).1 (eE.symm j).2
  have hrotpow : ∀ (i : ℕ) q, (rot ^ i) q = ⟨q.1, (finRotate (n q.1) ^ i) q.2⟩ := fun i q => by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]; rfl
  have hσpow : ∀ (i : ℕ) j, (σ ^ i) j = eE ((rot ^ i) (eE.symm j)) := fun i j => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      simp [σ, Equiv.permCongr_apply]
  have hσ : ∀ j j', σ.SameCycle j j' ↔ c j = c j' := fun j j' => by
    constructor
    · rintro h
      obtain ⟨i, rfl⟩ := h.exists_nat_pow_eq
      simp [c, hσpow, hrotpow]
    · intro h
      obtain ⟨⟨k, i⟩, rfl⟩ := eE.surjective j
      obtain ⟨⟨l, i'⟩, rfl⟩ := eE.surjective j'
      obtain rfl : k = l := by simpa [c] using h
      obtain ⟨r, hr⟩ : ∃ r : ℕ, (finRotate (n k) ^ r) i = i' := by
        have key : ∀ (N : ℕ) (i i' : Fin (N + 1)), ∃ r : ℕ, (finRotate (N + 1) ^ r) i = i' := by
          intro N i i'
          have : ∀ r : ℕ, (finRotate (N + 1) ^ r) i = i + (r : Fin (N + 1)) := fun r => by
            induction r with
            | zero => simp
            | succ r ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih, finRotate_apply]; simp [add_assoc]
          exact ⟨(i' - i).val, by rw [this, Fin.cast_val_eq_self, add_sub_cancel]⟩
        have key' : ∀ (N : ℕ), 0 < N → ∀ i i' : Fin N, ∃ r : ℕ, (finRotate N ^ r) i = i' := by
          rintro (_ | N) hN
          exacts [absurd hN (lt_irrefl 0), key N]
        exact key' _ (hn k) i i'
      exact ⟨r, by rw [zpow_natCast, hσpow, eE.symm_apply_apply, hrotpow, hr]⟩
  let last : Fin m → Fin (A.rank 1) := fun k => eE ⟨k, ⟨n k - 1, by have := hn k; omega⟩⟩
  have hlast : ∀ k, c (last k) = k := fun k => by simp [c, last]
  have hce' : ∀ j, K.order 1 ((π 1).symm (.inl j)) = ee (eE.symm j) := fun j => by
    rw [← hfE (eE.symm j)]
    congr
    exact (eE.apply_symm_apply j).symm
  have htailv : ∀ j, K.order 0 ((π 0).symm (.inl (tail j))) = vv (eE.symm j) := fun j => hfV _
  have hheadv : ∀ j, K.order 0 ((π 0).symm (.inl (tail (σ j)))) =
      vv ⟨(eE.symm j).1, finRotate _ (eE.symm j).2⟩ := fun j => by
    rw [htailv]
    simp [σ, rot, Equiv.permCongr_apply]
  have hh : ∀ j, cellMap 1 (K.order 1 ((π 1).symm (.inl j))) (cubeEnd (w j)) =
      cellCenter 0 (K.order 0 ((π 0).symm (.inl (tail (σ j))))) := fun j => by
    rw [hce', hheadv]
    exact hhd _ _
  have ht : ∀ j, cellMap 1 (K.order 1 ((π 1).symm (.inl j))) (cubeEnd (-w j)) =
      cellCenter 0 (K.order 0 ((π 0).symm (.inl (tail j)))) := fun j => by
    rw [hce', htailv]
    exact htl _ _
  have hgl : ∀ j, s.IsGlued (ht j) := fun j =>
    (hg (eE.symm j)).congr (hce' j).symm rfl (htailv j).symm
  -- the bases of the homology of the circles
  have hunit : ∀ j, ((((K.orientation 1 ((π 1).symm (.inl j)) * w j : ℤˣ) : ℤ)) : ℝ) =
      ((w j : ℤ) : ℝ) := fun j => by rw [hor, one_mul]
  have hdR : ∀ v j, (A.baseChange realAugmentation).differential 0 v j =
      (if tail (σ j) = v then ((w j : ℤ) : ℝ) else 0) -
        if tail j = v then ((w j : ℤ) : ℝ) else 0 := fun v j => by
    refine (congrArg realAugmentation
      (K.differential_zero_cores s hc π hπ tail σ w hh ht hgl (fun v => hor _ _) v j)).trans ?_
    rw [hor, one_mul]
    simp only [map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    congr 1 <;> split_ifs <;>
      simp only [map_zero, map_mul, map_intCast, MonoidAlgebra.lift_of, MonoidHom.one_apply,
        mul_one]
  obtain ⟨bA₀, bA₁, hbA, hb₀, hb₁⟩ := exists_homologyBasis_of_cycles
    (C := A.baseChange realAugmentation) hA2 tail σ c hσ last hlast (fun j => ((w j : ℤ) : ℝ))
    (fun j => intCast_units_ne_zero _) (fun v j => (hdR v j).trans (by congr!))
  have hinv : ∀ j, ((w j : ℤ) : ℝ)⁻¹ = ((w j : ℤ) : ℝ) := fun j => by
    rcases Int.units_eq_one_or (w j) with h | h <;> simp [h]
  let core : Fin m → Fin (A.rank 1) → ℤ := fun k j => if c j = k then (w j : ℤ) else 0
  have hcore : ∀ k, ∃ z : (A.baseChange realAugmentation).cycles 1,
      (z : (A.baseChange realAugmentation).Chains 1) = (fun j => (core k j : ℝ)) ∧
        (A.baseChange realAugmentation).homologyMk 1 z = hbA 1 (k.cast bA₁.symm) := fun k => by
    obtain ⟨z, hz, hze⟩ := hb₁ (k.cast bA₁.symm) k rfl
    refine ⟨z, funext fun j => (hze j).trans ?_, hz⟩
    split_ifs with h
    · rw [show core k j = (w j : ℤ) from if_pos h]
      exact hinv j
    · rw [show core k j = 0 from if_neg h, Int.cast_zero]
  have hcyc : ∀ k, (fun j => (core k j : ℝ)) ∈ (A.baseChange realAugmentation).cycles 1 :=
    fun k => by obtain ⟨z, hz, -⟩ := hcore k; exact hz ▸ z.2
  have hclass : ∀ k, EulerChain.homologyClassHom (loopHomologyClass (δ k)) = ∑ j, core k j •
      Hurewicz.class' ((cellMap 1 (K.order 1 ((π 1).symm (.inl j)))).comp (simplexToCube 1)) := by
    intro k
    rw [hcls, ← eE.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single k
      (fun l _ hl => Finset.sum_eq_zero fun i _ => by simp [core, c, hl]) (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hce']
    simp only [core, c, w]
    generalize hq : eE.symm (eE ⟨k, i⟩) = q
    obtain rfl : q = ⟨k, i⟩ := hq.symm.trans (eE.symm_apply_apply _)
    rw [if_pos rfl, zsmul_class_cellMap_eq]
    exact congrArg₂ (· - ·) (Hurewicz.pathClass_cast (halfEdge (e k i) _) _ _)
      (Hurewicz.pathClass_cast (halfEdge (e k i) _) _ _)
  refine ⟨{
    cover := P
    base := x₀
    complex := K
    center_eq := hc
    orientation_eq := hor
    length_eq := rfl
    circlePart := A
    restPart := Q
    circlePart_length := hAL
    restPart_length := hQL
    circlePart_rank := hA2
    split := π
    mixed := Y
    submatrix_differential := hπ
    isLeft_split_iff := hleft
    tail := tail
    direction := w
    isGlued_tail := fun j => ⟨ht j, hgl j⟩
    exists_times := fun j => by
      obtain ⟨a, b, hab, hb1, himg, ha, hb⟩ := htimes (eE.symm j).1 (eE.symm j).2
      exact ⟨_, a, b, hab, hb1, (congrArg _ (hce' j)).trans himg,
        ha.trans (congrArg _ (htailv j)).symm,
        hb.trans ((congrArg _ (hheadv j)).symm.trans (hh j).symm)⟩
    core := core
    core_eq := fun k j => if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    homologyClassHom_eq := hclass
    core_mem_cycles := hcyc
    point := fun k => tail (σ (last k))
    point_mem := fun k => ?_
    betti_zero := bA₀
    betti_one := bA₁
    basis := hbA
    basis_zero := hb₀
    basis_one := fun j k hjk => ?_
    sign_mul_torsion := fun {F} _ φ T hT hT1 => ?_ }⟩
  · rw [hce', ← h]
    exact hek _
  · rw [hce'] at h
    exact huniq ⟨1, _⟩ (hek _) h
  · have h := hvk ⟨(eE.symm (last k)).1, finRotate _ (eE.symm (last k)).2⟩
    rw [hheadv]
    exact (congrArg (fun l => range (δ l)) (hlast k)).subset (h (cellCenter_mem_openCell ⟨0, _⟩))
  · obtain ⟨z, hz, hmk⟩ := hcore k
    rw [show j = k.cast bA₁.symm from Fin.ext hjk, ← hmk]
    exact congrArg _ (Subtype.ext hz)
  obtain ⟨hiffA, hvalA⟩ := K.sign_mul_torsion_cores s hc π hπ hA2 tail σ c hσ last hlast w hh ht
    hgl (fun v => hor _ _) hbA hb₀
    (fun j k hjk => by
      obtain ⟨z, hz, hze⟩ := hb₁ j k hjk
      exact ⟨z, hz, fun e => (hze e).trans (if_congr Iff.rfl (congrArg (·⁻¹)
        (hunit e).symm) rfl)⟩) φ
  have hTk : ∀ k, φ (MonoidAlgebra.of ℤ _ (∏ j : {j // c j = k}, s.endClass (hh j))) = T k := by
    intro k
    refine hT k _ ?_
    let ψ : Fin (n k) ≃ {j // c j = k} :=
      Equiv.ofBijective (fun i => ⟨eE ⟨k, i⟩, by simp [c]⟩) ⟨fun i i' h => by simpa using h,
        fun ⟨j, hj⟩ => by
          obtain ⟨⟨l, i⟩, rfl⟩ := eE.surjective j
          obtain rfl : l = k := by simpa [c] using hj
          exact ⟨i, rfl⟩⟩
    rw [← s.hurewiczHom_prod_endClass (hh := hhd k) (fun i => hg ⟨k, i⟩) (hcls k),
      ← ψ.prod_comp]
    congr 2
    refine Finset.prod_congr rfl fun i _ => s.endClass_congr ?_ ?_ ?_ _ _
    · rw [hce']
      exact congrArg ee (eE.symm_apply_apply _)
    · exact congrArg (fun q : Σ k, Fin (n k) => u q.1 q.2) (eE.symm_apply_apply _)
    · rw [hheadv]
      have key : ∀ (q : Σ k, Fin (n k)), q = ⟨k, i⟩ →
          vv ⟨q.1, finRotate _ q.2⟩ = v k (finRotate _ i) := by rintro q rfl; rfl
      exact key _ (eE.symm_apply_apply _)
  have hA : (A.baseChange φ).IsAcyclic := hiffA.2 fun k => by rw [hTk]; exact hT1 k
  refine ⟨hA, ?_⟩
  rw [hvalA hA]
  congr 2
  exact Finset.prod_congr rfl fun k _ => by rw [hTk]

end EulerSpider

end Canon

end

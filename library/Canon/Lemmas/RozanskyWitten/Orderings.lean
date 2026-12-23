/-
The form of a diagram does not depend on the orderings used to write it.
-/
import Canon.Lemmas.RozanskyWitten.ContractedFields
import Canon.Jacobi.DiagramIsomorphism
import Canon.Jacobi.Space

/-!
# Orderings of the half-edges of a diagram

* `RozanskyWitten.orderedField σ φ e s`: the signed contraction for a list `s` of the half-edges by
  vertices and a list `e` by edges.
* It is unchanged by renaming the half-edges and by reordering the edges and their ends; for
  symmetric slots also by reordering the vertices and changed by the sign of the reorderings at
  each vertex.
* So for a symmetric slot the form is an invariant of the vertex oriented graph and obeys AS.
-/

open scoped ContDiff Topology Manifold
open Manifold Equiv

set_option maxSynthPendingDepth 3

noncomputable section

namespace RozanskyWitten

/-- A list by vertices turned into a list by edges. -/
def slotReindex (k : ℕ) : Fin (2 * k) × Fin 3 ≃ Fin (3 * k) × Fin 2 :=
  finProdFinEquiv.trans ((finCongr (by omega : 2 * k * 3 = 3 * k * 2)).trans finProdFinEquiv.symm)

/-- A reordering of edges and of their ends. -/
def edgeReorder {k : ℕ} (τ : Perm (Fin (3 * k))) (f : Fin (3 * k) → Perm (Fin 2)) :
    Perm (Fin (3 * k) × Fin 2) :=
  (prodCongrRight f).trans (prodCongrLeft fun _ => τ)

/-- A reordering of vertices and of the slots at each of them. -/
def vertexReorder {k : ℕ} (ρ : Perm (Fin (2 * k))) (p : Fin (2 * k) → Perm (Fin 3)) :
    Perm (Fin (2 * k) × Fin 3) :=
  (prodCongrRight p).trans (prodCongrLeft fun _ => ρ)

theorem edgeReorder_apply {k : ℕ} (τ : Perm (Fin (3 * k))) (f : Fin (3 * k) → Perm (Fin 2))
    (j : Fin (3 * k)) (a : Fin 2) : edgeReorder τ f (j, a) = (τ j, f j a) := rfl

theorem vertexReorder_apply {k : ℕ} (ρ : Perm (Fin (2 * k))) (p : Fin (2 * k) → Perm (Fin 3))
    (i : Fin (2 * k)) (a : Fin 3) : vertexReorder ρ p (i, a) = (ρ i, p i a) := rfl

theorem sign_edgeReorder {k : ℕ} (τ : Perm (Fin (3 * k))) (f : Fin (3 * k) → Perm (Fin 2)) :
    Perm.sign (edgeReorder τ f) = ∏ j, Perm.sign (f j) := by
  rw [edgeReorder, Perm.sign_trans, Perm.sign_prodCongrRight, Perm.sign_prodCongrLeft,
    Fin.prod_univ_two, Int.units_mul_self, one_mul]

theorem sign_vertexReorder {k : ℕ} (ρ : Perm (Fin (2 * k))) (p : Fin (2 * k) → Perm (Fin 3)) :
    Perm.sign (vertexReorder ρ p) = Perm.sign ρ * ∏ i, Perm.sign (p i) := by
  rw [vertexReorder, Perm.sign_trans, Perm.sign_prodCongrRight, Perm.sign_prodCongrLeft,
    Fin.prod_univ_three, Int.units_mul_self, one_mul]

theorem sign_addRight_three (r : Fin 3) : Perm.sign (Equiv.addRight r) = 1 := by
  revert r
  decide

variable {m k : ℕ} {H : Type*} [Fintype H] [DecidableEq H]

/-- The sign of passing from the list by vertices to the list by edges. -/
def orderSign (e : Fin (3 * k) × Fin 2 ≃ H) (s : Fin (2 * k) × Fin 3 ≃ H) : ℤˣ :=
  Perm.sign ((s.symm.trans ((slotReindex k).trans e)) : Perm H)

theorem orderSign_trans {H' : Type*} [Fintype H'] [DecidableEq H'] (e : Fin (3 * k) × Fin 2 ≃ H)
    (s : Fin (2 * k) × Fin 3 ≃ H) (g : H ≃ H') :
    orderSign (e.trans g) (s.trans g) = orderSign e s := by
  rw [orderSign, orderSign, ← Perm.sign_symm_trans_trans (s.symm.trans ((slotReindex k).trans e)) g]
  congr 1

theorem orderSign_edge (e : Fin (3 * k) × Fin 2 ≃ H) (s : Fin (2 * k) × Fin 3 ≃ H)
    (g : Perm (Fin (3 * k) × Fin 2)) :
    orderSign (g.trans e) s = Perm.sign g * orderSign e s := by
  have h : (s.symm.trans ((slotReindex k).trans (g.trans e)) : Perm H) =
      (s.symm.trans ((slotReindex k).trans e)).trans ((e.symm.trans g).trans e) := by
    ext x; simp
  rw [orderSign, h, Perm.sign_trans, Perm.sign_symm_trans_trans]
  rfl

theorem orderSign_vertex (e : Fin (3 * k) × Fin 2 ≃ H) (s : Fin (2 * k) × Fin 3 ≃ H)
    (g : Perm (Fin (2 * k) × Fin 3)) :
    orderSign e (g.trans s) = Perm.sign g * orderSign e s := by
  have h : ((g.trans s).symm.trans ((slotReindex k).trans e) : Perm H) =
      ((s.symm.trans g.symm).trans s).trans (s.symm.trans ((slotReindex k).trans e)) := by
    ext x; simp
  rw [orderSign, h, Perm.sign_trans, Perm.sign_symm_trans_trans, Perm.sign_symm, mul_comm]
  rfl

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}

variable (σ) in
/-- The signed contraction for lists of half-edges by edges and by vertices. -/
def orderedField (φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) 3)
    (e : Fin (3 * k) × Fin 2 ≃ H) (s : Fin (2 * k) × Fin 3 ≃ H) :
    (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin (2 * k)]→L[ℝ] ℂ :=
  ((orderSign e s : ℤ) : ℂ) •
    contractField σ (fun _ => 3) e (fun i a => s (i, a)) fun _ => φ

/-- The tensors of a slot are symmetric. -/
def IsSymmetricSlot (φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) 3) : Prop :=
  ∀ x u (p : Perm (Fin 3)) (v : Fin 3 → Coord m), φ x u (v ∘ p) = φ x u v

variable (φ : X → Coord m →L[ℝ] CovariantTensor (Coord m) 3)
  (e : Fin (3 * k) × Fin 2 ≃ H) (s : Fin (2 * k) × Fin 3 ≃ H)

theorem orderedField_apply (x : X) (v : Fin (2 * k) → Coord m) :
    formValue (orderedField σ φ e s) x v =
      ((orderSign e s : ℤ) : ℂ) * ∑ g : Perm (Fin (2 * k)), Perm.sign g •
        ∑ l : H → Fin m,
          (∏ j, bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x) (l (e (j, 0))) (l (e (j, 1)))) *
            ∏ i, φ x (v (g i)) fun a => EuclideanSpace.single (l (s (i, a))) (1 : ℂ) := by
  show ((orderSign e s : ℤ) : ℂ) • contractForm _ _ _ _ _ v = _
  rw [contractForm_apply, smul_eq_mul]
  simp only [contraction_apply, Matrix.of_apply]

theorem orderedField_trans {H' : Type*} [Fintype H'] [DecidableEq H'] (g : H ≃ H') :
    orderedField σ φ (e.trans g) (s.trans g) = orderedField σ φ e s := by
  refine form_ext fun x v => ?_
  rw [orderedField_apply, orderedField_apply, orderSign_trans]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact Fintype.sum_equiv (g.arrowCongr (Equiv.refl (Fin m))).symm _ _ fun l => rfl

theorem orderedField_edge (τ : Perm (Fin (3 * k))) (f : Fin (3 * k) → Perm (Fin 2)) :
    orderedField σ φ ((edgeReorder τ f).trans e) s = orderedField σ φ e s := by
  refine form_ext fun x v => ?_
  rw [orderedField_apply, orderedField_apply, orderSign_edge, sign_edgeReorder]
  have key : ∀ l : H → Fin m,
      ∏ j, bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x)
          (l ((edgeReorder τ f).trans e (j, 0))) (l ((edgeReorder τ f).trans e (j, 1))) =
        (∏ j, ((Perm.sign (f j) : ℤ) : ℂ)) *
          ∏ j, bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x)
            (l (e (j, 0))) (l (e (j, 1))) := fun l => by
    rw [← Equiv.prod_comp τ (fun j => bivectorInChart σ x _ (l (e (j, 0))) (l (e (j, 1)))),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [Equiv.trans_apply, edgeReorder_apply]
    have hf : f j = 1 ∨ f j = Equiv.swap 0 1 := by
      generalize f j = g
      revert g
      decide
    rcases hf with h | h <;> rw [h]
    · simp
    · rw [Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Equiv.swap_apply_left,
        Equiv.swap_apply_right, bivectorInChart_antisymm]
      simp
  simp only [key, Units.smul_def, zsmul_eq_mul, Finset.mul_sum, Units.val_mul, Int.cast_mul]
  have h : ((∏ j, Perm.sign (f j) : ℤˣ) : ℤ) * (∏ j, ((Perm.sign (f j) : ℤˣ) : ℤ)) = 1 := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h' : (((∏ j, Perm.sign (f j) : ℤˣ) : ℤ) : ℂ) * ∏ j, ((Perm.sign (f j) : ℤ) : ℂ) = 1 := by
    exact_mod_cast h
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun l _ => ?_
  linear_combination (norm := ring_nf) (((orderSign e s : ℤ) : ℂ) * ((Perm.sign g : ℤ) : ℂ) *
    ((∏ j, bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x) (l (e (j, 0))) (l (e (j, 1)))) *
      ∏ i, φ x (v (g i)) fun a => EuclideanSpace.single (l (s (i, a))) (1 : ℂ))) * h'

theorem orderedField_vertex (hφ : IsSymmetricSlot φ) (ρ : Perm (Fin (2 * k)))
    (p : Fin (2 * k) → Perm (Fin 3)) :
    orderedField σ φ e ((vertexReorder ρ p).trans s) =
      ((∏ i, Perm.sign (p i) : ℤˣ) : ℤ) • orderedField σ φ e s := by
  refine form_ext fun x v => ?_
  rw [formValue_zsmul]
  rw [orderedField_apply, orderedField_apply, orderSign_vertex, sign_vertexReorder]
  have key : ∀ (g : Perm (Fin (2 * k))) (l : H → Fin m),
      ∏ i, φ x (v (g i)) (fun a =>
          EuclideanSpace.single (l ((vertexReorder ρ p).trans s (i, a))) (1 : ℂ)) =
        ∏ i, φ x (v ((g * ρ⁻¹) i)) fun a => EuclideanSpace.single (l (s (i, a))) (1 : ℂ) := by
    intro g l
    rw [← Equiv.prod_comp ρ (fun i => φ x (v ((g * ρ⁻¹) i)) fun a =>
      EuclideanSpace.single (l (s (i, a))) (1 : ℂ))]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (g * ρ⁻¹) (ρ i) = g i by simp]
    exact hφ x _ (p i) fun a => EuclideanSpace.single (l (s (ρ i, a))) (1 : ℂ)
  simp only [key]
  rw [← Equiv.sum_comp (Equiv.mulRight ρ)]
  simp only [Equiv.coe_mulRight, map_mul, mul_inv_cancel_right, Units.smul_def, zsmul_eq_mul,
    Finset.mul_sum, Units.val_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  have h : ((Perm.sign ρ : ℤ) : ℂ) * ((Perm.sign ρ : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  linear_combination (norm := ring_nf) (((∏ i, ((Perm.sign (p i) : ℤ) : ℂ)) *
    ((orderSign e s : ℤ) : ℂ) * ((Perm.sign g : ℤ) : ℂ)) *
      ((∏ j, bivectorInChart σ x (extChartAt 𝓘(ℂ, Coord m) x x) (l (e (j, 0))) (l (e (j, 1)))) *
        ∏ i, φ x (v (g i)) fun a => EuclideanSpace.single (l (s (i, a))) (1 : ℂ))) * h

section Diagrams

variable {n : ℕ}

/-- The other half of an edge of a graph without legs. -/
def innerPair (D : Jacobi.Diagram (Fin n) Empty) : Perm (Fin n × Fin 3) :=
  (Equiv.sumEmpty (Fin n × Fin 3) Empty).permCongr D.pair

theorem pair_inl (D : Jacobi.Diagram (Fin n) Empty) (x : Fin n × Fin 3) :
    D.pair (Sum.inl x) = Sum.inl (innerPair D x) := by
  apply (Equiv.sumEmpty (Fin n × Fin 3) Empty).injective
  simp [innerPair, Equiv.permCongr_apply]

theorem innerPair_innerPair (D : Jacobi.Diagram (Fin n) Empty) (x : Fin n × Fin 3) :
    innerPair D (innerPair D x) = x :=
  Sum.inl_injective (β := Empty) (by rw [← pair_inl, ← pair_inl, D.pair_pair])

theorem innerPair_ne (D : Jacobi.Diagram (Fin n) Empty) (x : Fin n × Fin 3) :
    innerPair D x ≠ x := fun h => D.pair_ne (Sum.inl x) (by rw [pair_inl, h])

theorem innerPair_conj_swap (D : Jacobi.Diagram (Fin n) Empty) (a b x : Fin n × Fin 3) :
    innerPair (D.conj (Equiv.swap (Sum.inl a) (Sum.inl b))) x =
      Equiv.swap a b (innerPair D (Equiv.swap a b x)) := by
  refine Sum.inl_injective (β := Empty) ?_
  rw [← pair_inl]
  show (D.map _).pair _ = _
  rw [Jacobi.Diagram.map_pair, Equiv.symm_swap,
    show Equiv.swap (Sum.inl a : Jacobi.HalfEdge (Fin n) Empty) (Sum.inl b) (Sum.inl x) =
      Sum.inl (Equiv.swap a b x) from (Sum.inl_injective.swap_apply a b x), pair_inl,
    Sum.inl_injective.swap_apply]

theorem even_vertices (D : Jacobi.Diagram (Fin n) Empty) : Even n := by
  classical
  have h : ∑ _x : Fin n × Fin 3, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => innerPair D x) (fun _ _ => by decide)
      (fun x _ _ => innerPair_ne D x) (fun x _ => Finset.mem_univ _)
      fun x _ => innerPair_innerPair D x
  rw [Finset.sum_const, Finset.card_univ, nsmul_one, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, ZMod.natCast_eq_zero_iff_even] at h
  rw [Nat.even_iff] at h ⊢
  omega

theorem isIsomorphicTo_refl (D : Jacobi.Diagram (Fin n) Empty) : D.IsIsomorphicTo D := by
  refine ⟨Equiv.refl _, fun _ => 0, fun x => ?_⟩
  rcases x with x | x
  · simp [pair_inl]
  · exact x.elim

variable {k : ℕ}

theorem edge_zero_pair {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D) (j : Fin (3 * k)) :
    innerPair D (c.edge (j, 0)) = c.edge (j, 1) :=
  Sum.inl_injective (β := Empty) (by rw [← pair_inl, c.pair_edge])

theorem edge_one_pair {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D) (j : Fin (3 * k)) :
    innerPair D (c.edge (j, 1)) = c.edge (j, 0) := by
  rw [← edge_zero_pair c j, innerPair_innerPair]

/-- Two lists of the edges of one graph differ by a reordering of edges and ends. -/
theorem exists_edgeReorder {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c c' : Choices D) :
    ∃ τ f, c'.edge = (edgeReorder τ f).trans c.edge := by
  let g : Perm (Fin (3 * k) × Fin 2) := c'.edge.trans c.edge.symm
  have hg : ∀ p, c.edge (g p) = c'.edge p := fun p => c.edge.apply_symm_apply _
  have hflip : ∀ (j : Fin (3 * k)) (a : Fin 2),
      innerPair D (c.edge (j, a)) = c.edge (j, Equiv.swap 0 1 a) := fun j a => by
    fin_cases a
    · exact edge_zero_pair c j
    · exact edge_one_pair c j
  have h1 : ∀ j, g (j, 1) = ((g (j, 0)).1, Equiv.swap 0 1 (g (j, 0)).2) := fun j => by
    refine c.edge.injective ?_
    rw [hg, ← hflip, Prod.mk.eta, hg, edge_zero_pair]
  have hτ : Function.Injective fun j => (g (j, 0)).1 := fun j j' h => by
    rcases eq_or_ne (g (j, 0)).2 (g (j', 0)).2 with h2 | h2
    · exact congrArg Prod.fst (g.injective (Prod.ext h h2))
    · have : g (j', 1) = g (j, 0) := by
        rw [h1]
        refine Prod.ext h.symm ?_
        show Equiv.swap 0 1 (g (j', 0)).2 = (g (j, 0)).2
        revert h2
        generalize (g (j, 0)).2 = a
        generalize (g (j', 0)).2 = b
        revert a b
        decide
      simpa using (congrArg Prod.snd (g.injective this))
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hτ),
    fun j => Equiv.swap 0 (g (j, 0)).2, Equiv.ext fun p => ?_⟩
  obtain ⟨j, a⟩ := p
  rw [Equiv.trans_apply, edgeReorder_apply, Equiv.ofBijective_apply, ← hg (j, a)]
  congr 1
  fin_cases a
  · simp
  · rw [show ((⟨1, _⟩ : Fin 2)) = 1 from rfl, h1]
    refine Prod.ext rfl ?_
    simp only
    generalize (g (j, 0)).2 = b
    revert b
    decide

/-- Two lists by vertices of one graph differ by a reordering of vertices and rotations. -/
theorem exists_vertexReorder {D D' : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D)
    (c' : Choices D') : ∃ ρ : Perm (Fin (2 * k)), ∃ p : Fin (2 * k) → Fin 3,
      c'.vertexSlot = (vertexReorder ρ fun i => Equiv.addRight (p i)).trans c.vertexSlot := by
  refine ⟨c'.vertex.trans c.vertex.symm,
    fun i => c'.start (c'.vertex i) - c.start (c'.vertex i), Equiv.ext fun x => ?_⟩
  obtain ⟨i, a⟩ := x
  simp [vertexReorder_apply, Choices.vertexSlot, add_sub_assoc']

theorem weightForm_eq_orderedField
    (Φ : (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 1]→L[ℝ] CovariantTensor (Coord m) 3)
    (D : Jacobi.Diagram (Fin (2 * k)) Empty) (c : Choices D) :
    weightForm σ Φ D c = orderedField σ (slotOfForm Φ) c.edge c.vertexSlot := by
  refine form_ext fun x v => ?_
  rw [orderedField_apply, bivectorInChart_center]
  show ((Perm.sign c.shuffle : ℤ) : ℂ) • ContinuousMultilinearMap.alternatization
    (∑ l : Fin (2 * k) × Fin 3 → Fin m,
      (∏ j : Fin (3 * k), poissonBivector σ x (l (c.edge (j, 0))) (l (c.edge (j, 1)))) •
        (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin (2 * k)) ℂ).compContinuousLinearMap
          fun i => ((ContinuousMultilinearMap.apply ℂ (fun _ : Fin 3 => Coord m) ℂ
            fun a => EuclideanSpace.single (l (c.vertexSlot (i, a))) (1 : ℂ)).restrictScalars
              ℝ).comp (slotOfForm Φ x)) v = _
  rw [ContinuousMultilinearMap.alternatization_apply_apply, smul_eq_mul]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun g _ => ?_)
  simp only [sum_apply, smul_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, smul_eq_mul]
  rfl

/-- For a symmetric slot the form of a graph depends only on its isomorphism class. -/
theorem orderedField_eq_of_iso (hφ : IsSymmetricSlot φ)
    {D D' : Jacobi.Diagram (Fin (2 * k)) Empty} (h : D.IsIsomorphicTo D') (c : Choices D)
    (c' : Choices D') :
    orderedField σ φ c'.edge c'.vertexSlot = orderedField σ φ c.edge c.vertexSlot := by
  obtain ⟨f, r, hfr⟩ := h
  let g : Fin (2 * k) × Fin 3 ≃ Fin (2 * k) × Fin 3 :=
    { toFun := fun p => (f p.1, p.2 + r p.1)
      invFun := fun p => (f.symm p.1, p.2 - r (f.symm p.1))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hg : ∀ x, innerPair D' (g x) = g (innerPair D x) := fun x => by
    have := hfr (Sum.inl x)
    rw [Sum.map_inl, pair_inl, pair_inl] at this
    exact Sum.inl_injective this
  let c'' : Choices D' :=
    { vertex := c.vertex.trans f
      start := fun v => c.start (f.symm v) + r (f.symm v)
      edge := c.edge.trans g
      pair_edge := fun j => by
        rw [pair_inl, Equiv.trans_apply, hg, edge_zero_pair c j]
        rfl }
  have hs : c''.vertexSlot = c.vertexSlot.trans g := by
    refine Equiv.ext fun x => ?_
    simp [c'', g, Choices.vertexSlot, add_assoc]
  obtain ⟨τ, e₁, he⟩ := exists_edgeReorder c'' c'
  obtain ⟨ρ, p, hp⟩ := exists_vertexReorder c'' c'
  rw [he, hp, orderedField_edge, orderedField_vertex φ _ _ hφ]
  simp only [sign_addRight_three, Finset.prod_const_one, Units.val_one, one_smul]
  rw [hs]
  exact orderedField_trans φ c.edge c.vertexSlot g

/-- Orderings of a graph without legs exist. -/
theorem nonempty_choices (D : Jacobi.Diagram (Fin (2 * k)) Empty) : Nonempty (Choices D) := by
  classical
  let P := innerPair D
  let key : Fin (2 * k) × Fin 3 → Fin (2 * k * 3) := finProdFinEquiv
  let R := Finset.univ.filter fun x => key x < key (P x)
  have hcompl : Rᶜ = R.map P.toEmbedding := by
    ext x
    simp only [R, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map_equiv, not_lt]
    have hne : key (P x) ≠ key x := fun h => innerPair_ne D x (finProdFinEquiv.injective h)
    have hs : P.symm x = P x := by rw [Equiv.symm_apply_eq]; exact (innerPair_innerPair D x).symm
    rw [hs, show P (P x) = x from innerPair_innerPair D x]
    exact ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
  have hcard : Fintype.card R = 3 * k := by
    have := Finset.card_add_card_compl R
    rw [hcompl, Finset.card_map, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    rw [Fintype.card_coe]
    omega
  let list := (Fintype.equivFinOfCardEq hcard).symm
  let F : Fin (3 * k) × Fin 2 → Fin (2 * k) × Fin 3 := fun p =>
    if p.2 = 0 then (list p.1).1 else P (list p.1).1
  have hmem : ∀ j, key (list j).1 < key (P (list j).1) := fun j =>
    (Finset.mem_filter.1 (list j).2).2
  have hF : Function.Injective F := by
    rintro ⟨j, a⟩ ⟨j', a'⟩ h
    fin_cases a <;> fin_cases a' <;> simp only [F] at h
    · simp only [Fin.zero_eta, if_true] at h
      exact Prod.ext (list.injective (Subtype.ext h)) rfl
    · simp at h
      have h1 := hmem j
      rw [h, show P (P _) = _ from innerPair_innerPair D _] at h1
      exact absurd (hmem j') (not_lt.2 h1.le)
    · simp at h
      have h1 := hmem j'
      rw [← h, show P (P _) = _ from innerPair_innerPair D _] at h1
      exact absurd (hmem j) (not_lt.2 h1.le)
    · simp only [Fin.mk_one, one_ne_zero, if_false, EmbeddingLike.apply_eq_iff_eq] at h
      exact Prod.ext (list.injective (Subtype.ext h)) rfl
  exact ⟨{
    vertex := Equiv.refl _
    start := fun _ => 0
    edge := Equiv.ofBijective F
      ((Fintype.bijective_iff_injective_and_card F).2 ⟨hF, by simp; omega⟩)
    pair_edge := fun j => by rw [pair_inl]; simp [F, P] }⟩

/-- The orderings carried along an exchange of two half-edges. -/
def swapChoices {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D)
    (a b : Fin (2 * k) × Fin 3) :
    Choices (D.conj (Equiv.swap (Sum.inl a) (Sum.inl b))) where
  vertex := c.vertex
  start := c.start
  edge := c.edge.trans (Equiv.swap a b)
  pair_edge j := by
    rw [pair_inl, innerPair_conj_swap, Equiv.trans_apply, Equiv.swap_apply_self,
      edge_zero_pair c j]
    rfl

theorem swapChoices_vertexSlot {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D)
    (a b : Fin (2 * k) × Fin 3) : (swapChoices c a b).vertexSlot = c.vertexSlot := rfl

/-- The exchange may be moved from the list by edges to the list by vertices. -/
theorem orderedField_swapChoices {D : Jacobi.Diagram (Fin (2 * k)) Empty} (c : Choices D)
    (a b : Fin (2 * k) × Fin 3) :
    orderedField σ φ (swapChoices c a b).edge (swapChoices c a b).vertexSlot =
      orderedField σ φ c.edge (c.vertexSlot.trans (Equiv.swap a b)) := by
  rw [← orderedField_trans φ c.edge (c.vertexSlot.trans (Equiv.swap a b)) (Equiv.swap a b)]
  congr 1
  refine Equiv.ext fun x => ?_
  simp [swapChoices_vertexSlot]

/-- AS for a symmetric slot. -/
theorem orderedField_swap_slots (hφ : IsSymmetricSlot φ)
    {D : Jacobi.Diagram (Fin (2 * k)) Empty} (v : Fin (2 * k)) {a b : Fin 3} (hab : a ≠ b)
    (c : Choices D) (c' : Choices (D.conj (Equiv.swap (Sum.inl (v, a)) (Sum.inl (v, b))))) :
    orderedField σ φ c'.edge c'.vertexSlot = -orderedField σ φ c.edge c.vertexSlot := by
  rw [orderedField_eq_of_iso φ hφ (isIsomorphicTo_refl _) (swapChoices c (v, a) (v, b)) c',
    orderedField_swapChoices]
  let p : Fin (2 * k) → Perm (Fin 3) := fun i =>
    if c.vertex i = v then Equiv.swap (a - c.start v) (b - c.start v) else 1
  have he : c.vertexSlot.trans (Equiv.swap (v, a) (v, b)) =
      (vertexReorder 1 p).trans c.vertexSlot := by
    refine Equiv.ext fun x => ?_
    obtain ⟨i, t⟩ := x
    show Equiv.swap (v, a) (v, b) (c.vertex i, t + c.start (c.vertex i)) =
      (c.vertex i, p i t + c.start (c.vertex i))
    by_cases hi : c.vertex i = v
    · simp only [p, if_pos hi, hi, Equiv.swap_apply_def, Prod.mk.injEq, true_and,
        eq_sub_iff_add_eq]
      split_ifs <;> simp
    · simp only [p, if_neg hi, Perm.coe_one, id_eq]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hi (congrArg Prod.fst h))
        fun h => hi (congrArg Prod.fst h)
  have hsign : (∏ i, Perm.sign (p i)) = -1 := by
    rw [Finset.prod_eq_single (c.vertex.symm v)]
    · simp only [p, Equiv.apply_symm_apply, if_true]
      exact Perm.sign_swap fun h => hab (sub_left_injective h)
    · intro i _ hi
      simp only [p]
      rw [if_neg fun h => hi (by rw [← h, Equiv.symm_apply_apply])]
      exact Perm.sign_one
    · simp
  rw [he, orderedField_vertex φ _ _ hφ, hsign]
  simp

end Diagrams

end RozanskyWitten

end

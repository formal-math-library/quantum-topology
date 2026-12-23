/-
The algebra of the vertex and face terms of Kitaev's quantum double model, and its ground space.
-/
import Canon.Quantum.KitaevModel
import Canon.Quantum.GroundSpace
import Canon.Quantum.PauliString
import Canon.Quantum.SiteOperator
import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.LevinWen.GroundSpace
import Canon.Lemmas.Triangulation.SimplexBoundaryColouring

/-!
# The quantum double model: gauge transformations, holonomy and the ground space

For a triangulation `T` with oriented edges and a finite group `G`, the gauge transformations
`Quantum.QuantumDouble.act rev v h` at a vertex `v` form an action of `G` on the labellings of
the edges, and those at different vertices commute.  Reading every label from the smaller to the
larger vertex of its edge (`upLabel`) turns a gauge transformation at `v` into a left
multiplication on the edges whose smaller vertex is `v` and a right multiplication on those whose
larger vertex is `v`, whatever the orientation of the edges.  The holonomy around a triangle is,
up to inversion, the product `upHolonomy` of these labels, and a gauge transformation conjugates
it.

These facts give closed formulas for the operators `L_h(v)`, `A(v)` and `B(f)` as operators on
functions of the labellings, and show that the `A(v)` and `B(f)` are commuting orthogonal
projections with a common fixed vector, the sum of the basis vectors of the labellings with
trivial holonomy around every triangle.  So the ground space of the Hamiltonian is the space of
common fixed vectors of all the terms, with energy minus the number of terms.

For the group of order two, written as `Multiplicative (ZMod 2)`, a labelling is a bit string, and
the vertex and face terms have the matrix entries of `(1 + X) / 2` and `(1 + Z) / 2`, for the
product `X` of the Pauli operators `σˣ` on the edges at the vertex and the product `Z` of the
operators `σᶻ` on the three edges of the triangle: the terms of the toric code.
-/

namespace Quantum

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- For a Hermitian idempotent `P`, the operator `2 P - 1` preserves the norm. -/
theorem norm_two_smul_apply_sub_of_isSelfAdjoint (P : E →L[ℂ] E) (hs : IsSelfAdjoint P)
    (hP : P * P = P) (ψ : E) : ‖(2 : ℂ) • P ψ - ψ‖ = ‖ψ‖ := by
  have hR : ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = 1 := by
    have : ((2 : ℂ) • P - 1) * ((2 : ℂ) • P - 1) = (4 : ℂ) • (P * P) - (4 : ℂ) • P + 1 := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
      module
    rw [this, hP, sub_self, zero_add]
  have hsR : IsSelfAdjoint ((2 : ℂ) • P - 1) :=
    ((by simp [IsSelfAdjoint] : IsSelfAdjoint (2 : ℂ)).smul hs).sub (IsSelfAdjoint.one _)
  have h : ‖((2 : ℂ) • P - 1) ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right, hsR.adjoint_eq, ← mul_apply_eq_comp,
      hR, one_apply_eq_self]
  have h' := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h
  simpa using h'

end General

section LocalOpOn

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- An operator is `A ⊗ Id` for the set `S` of sites as soon as its matrix vanishes at the pairs
of configurations that differ outside `S` and, at the pairs that agree outside `S`, depends only
on the restrictions of the two configurations to `S`. -/
theorem exists_toEuclideanCLM_eq_localOpOn (S : Finset X) (d : ∀ x, L x)
    (M : Matrix (∀ x, L x) (∀ x, L x) ℂ)
    (h0 : ∀ x y, ¬(∀ i, i ∉ S → x i = y i) → M x y = 0)
    (h1 : ∀ x y x' y', (∀ i ∈ S, x i = x' i) → (∀ i ∈ S, y i = y' i) →
      (∀ i, i ∉ S → x i = y i) → (∀ i, i ∉ S → x' i = y' i) → M x y = M x' y') :
    ∃ A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ,
      Matrix.toEuclideanCLM (𝕜 := ℂ) M = localOpOn S A := by
  classical
  refine ⟨Matrix.of fun u w => M (fun x => if h : x ∈ S then u ⟨x, h⟩ else d x)
    (fun x => if h : x ∈ S then w ⟨x, h⟩ else d x), ?_⟩
  rw [localOpOn]
  congr 1
  ext x y
  simp only [Matrix.of_apply]
  by_cases h : ∀ i, i ∉ S → x i = y i
  · rw [if_pos h]
    refine h1 _ _ _ _ (fun i hi => ?_) (fun i hi => ?_) h (fun i hi => ?_)
    · simp [hi]
    · simp [hi]
    · simp [hi]
  · rw [if_neg h]
    exact h0 x y h

end LocalOpOn

namespace QuantumDouble

open TriangulationB

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type*} [Group G]

/-! ### Gauge transformations of labellings -/

/-- An edge does not start and end at the same vertex. -/
theorem tail_ne_head (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) : tail rev e ≠ head rev e := by
  unfold tail head
  intro h
  have := e.vertex.injective h
  cases h' : rev e <;> simp [h'] at this

/-- The smaller vertex of an edge is where it starts exactly when the edge is not reversed. -/
theorem vertex_zero_eq_tail_iff (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) :
    e.vertex 0 = tail rev e ↔ rev e = false := by
  unfold tail
  cases h' : rev e
  · simp
  · simp only [if_true, Bool.true_eq_false, iff_false]
    intro h
    have := e.vertex.injective h
    simp at this

/-- The larger vertex of an edge is where it starts exactly when the edge is reversed. -/
theorem vertex_one_eq_tail_iff (rev : T.Simplex 1 → Bool) (e : T.Simplex 1) :
    e.vertex 1 = tail rev e ↔ rev e = true := by
  unfold tail
  cases h' : rev e
  · simp only [Bool.false_eq_true, if_false, iff_false]
    intro h
    have := e.vertex.injective h
    simp at this
  · simp

/-- The gauge transformation by the identity does nothing. -/
theorem act_one (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (x : T.Simplex 1 → G) :
    act rev v 1 x = x := by
  funext e
  simp [act]

/-- The gauge transformations at one vertex compose as the group elements multiply. -/
theorem act_mul (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h k : G)
    (x : T.Simplex 1 → G) : act rev v h (act rev v k x) = act rev v (h * k) x := by
  funext e
  unfold act
  have hth := tail_ne_head rev e
  by_cases h1 : v = tail rev e
  · simp [h1, mul_assoc]
  · by_cases h2 : v = head rev e
    · simp [h2, hth.symm, mul_assoc]
    · simp [h1, h2]

/-- The gauge transformations at two different vertices commute. -/
theorem act_comm (rev : T.Simplex 1 → Bool) {v w : Fin T.numVertices} (hvw : v ≠ w) (h k : G)
    (x : T.Simplex 1 → G) :
    act rev v h (act rev w k x) = act rev w k (act rev v h x) := by
  funext e
  unfold act
  have hth := tail_ne_head rev e
  by_cases h1 : v = tail rev e
  · have h1' : w ≠ tail rev e := fun hw => hvw (h1.trans hw.symm)
    by_cases h2 : w = head rev e
    · simp [h1, h2, hth.symm, mul_assoc]
    · simp [h1, h1', h2]
  · by_cases h2 : v = head rev e
    · have h2' : w ≠ head rev e := fun hw => hvw (h2.trans hw.symm)
      by_cases h3 : w = tail rev e
      · simp [h2, h3, hth.symm, mul_assoc]
      · simp [h2, h2', h3]
    · simp [h1, h2]

/-! ### Labels read in the increasing direction, and the holonomy -/

/-- The element read on an edge by a traveller going from its smaller to its larger vertex: the
label of the edge when it is not reversed, and its inverse when it is. -/
def upLabel (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G) (e : T.Simplex 1) : G :=
  if rev e then (x e)⁻¹ else x e

/-- Entering an edge at its smaller vertex, the traveller reads the increasing label. -/
theorem transport_vertex_zero (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G)
    (e : T.Simplex 1) {a : Fin T.numVertices} (ha : e.vertex 0 = a) :
    transport rev x e a = upLabel rev x e := by
  subst ha
  unfold transport upLabel
  cases h' : rev e
  · rw [if_pos ((vertex_zero_eq_tail_iff rev e).mpr h')]
    simp
  · rw [if_neg (fun h => by simpa [h'] using (vertex_zero_eq_tail_iff rev e).mp h)]
    simp

/-- Entering an edge at its larger vertex, the traveller reads the inverse of the increasing
label. -/
theorem transport_vertex_one (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G)
    (e : T.Simplex 1) {a : Fin T.numVertices} (ha : e.vertex 1 = a) :
    transport rev x e a = (upLabel rev x e)⁻¹ := by
  subst ha
  unfold transport upLabel
  cases h' : rev e
  · rw [if_neg (fun h => by simpa [h'] using (vertex_one_eq_tail_iff rev e).mp h)]
    simp
  · rw [if_pos ((vertex_one_eq_tail_iff rev e).mpr h')]
    simp

/-- A gauge transformation at `v` multiplies the increasing label of an edge by `h` on the left
when `v` is its smaller vertex and by `h⁻¹` on the right when `v` is its larger vertex. -/
theorem upLabel_act (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G)
    (x : T.Simplex 1 → G) (e : T.Simplex 1) :
    upLabel rev (act rev v h x) e =
      (if v = e.vertex 0 then h else 1) * upLabel rev x e *
        (if v = e.vertex 1 then h else 1)⁻¹ := by
  have h01 : e.vertex 0 ≠ e.vertex 1 := fun h => by
    have := e.vertex.injective h
    simp at this
  unfold upLabel act tail head
  cases h' : rev e
  · simp only [Bool.false_eq_true, if_false]
    by_cases h0 : v = e.vertex 0
    · have h1 : v ≠ e.vertex 1 := fun h1 => h01 (h0.symm.trans h1)
      simp [h0, h01]
    · by_cases h1 : v = e.vertex 1
      · simp [h1, h01.symm]
      · simp [h0, h1]
  · simp only [if_true]
    by_cases h0 : v = e.vertex 0
    · have h1 : v ≠ e.vertex 1 := fun h1 => h01 (h0.symm.trans h1)
      simp [h0, h01]
    · by_cases h1 : v = e.vertex 1
      · simp [h1, h01.symm]
      · simp [h0, h1]

/-- The product of the increasing labels around a triangle with vertices `v₀ < v₁ < v₂`, read
along `v₀, v₁, v₂, v₀`. -/
def upHolonomy (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G) (f : T.Simplex 2) : G :=
  upLabel rev x (f.edge 0 1 (by decide)) * upLabel rev x (f.edge 1 2 (by decide)) *
    (upLabel rev x (f.edge 0 2 (by decide)))⁻¹

/-- The holonomy around a triangle is the product of the increasing labels when the triangle is
positive, and its inverse when it is negative. -/
theorem holonomy_eq (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (x : T.Simplex 1 → G)
    (f : T.Simplex 2) :
    holonomy o rev x f = if o.sign f = 1 then upHolonomy rev x f else (upHolonomy rev x f)⁻¹ := by
  have e01 := f.vertex_edge 0 1 (by decide)
  have e12 := f.vertex_edge 1 2 (by decide)
  have e02 := f.vertex_edge 0 2 (by decide)
  unfold holonomy upHolonomy
  rw [transport_vertex_zero rev x _ e01.1, transport_vertex_zero rev x _ e12.1,
    transport_vertex_one rev x _ e02.2, transport_vertex_zero rev x _ e02.1,
    transport_vertex_one rev x _ e12.2, transport_vertex_one rev x _ e01.2]
  split_ifs
  · rfl
  · simp [mul_assoc]

/-- The holonomy around a triangle is trivial exactly when the product of the increasing labels
is: this does not depend on the orientation. -/
theorem holonomy_eq_one_iff (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (x : T.Simplex 1 → G) (f : T.Simplex 2) :
    holonomy o rev x f = 1 ↔ upHolonomy rev x f = 1 := by
  rw [holonomy_eq]
  split_ifs
  · rfl
  · exact inv_eq_one

/-- A gauge transformation at `v` conjugates the product of the increasing labels around a
triangle by `h` when `v` is the smallest vertex of the triangle, and does not change it
otherwise. -/
theorem upHolonomy_act (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G)
    (x : T.Simplex 1 → G) (f : T.Simplex 2) :
    upHolonomy rev (act rev v h x) f =
      (if v = f.vertex 0 then h else 1) * upHolonomy rev x f *
        (if v = f.vertex 0 then h else 1)⁻¹ := by
  have e01 := f.vertex_edge 0 1 (by decide)
  have e12 := f.vertex_edge 1 2 (by decide)
  have e02 := f.vertex_edge 0 2 (by decide)
  unfold upHolonomy
  rw [upLabel_act, upLabel_act, upLabel_act, e01.1, e01.2, e12.1, e12.2, e02.1, e02.2]
  generalize (if v = f.vertex 0 then h else 1) = c₀
  generalize (if v = f.vertex 1 then h else 1) = c₁
  generalize (if v = f.vertex 2 then h else 1) = c₂
  group

/-- Gauge transformations preserve the triviality of the holonomy around a triangle. -/
theorem holonomy_act_eq_one_iff (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (v : Fin T.numVertices) (h : G) (x : T.Simplex 1 → G) (f : T.Simplex 2) :
    holonomy o rev (act rev v h x) f = 1 ↔ holonomy o rev x f = 1 := by
  rw [holonomy_eq_one_iff, holonomy_eq_one_iff, upHolonomy_act, conj_eq_one_iff]

/-- The labelling of all edges by the identity has trivial holonomy around every triangle. -/
theorem holonomy_one (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f : T.Simplex 2) :
    holonomy o rev (1 : T.Simplex 1 → G) f = 1 := by
  rw [holonomy_eq_one_iff]
  simp [upHolonomy, upLabel]

/-! ### The operators as maps of functions of the labellings -/

section Operators

variable [Fintype G] [DecidableEq G]

omit [DecidableEq G] in
/-- The order of the group is not zero as a complex number. -/
theorem card_ne_zero : (Fintype.card G : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- The value of `L_h(v) ψ` at a labelling `y` is the value of `ψ` at the gauge transform of `y`
by `h⁻¹`. -/
theorem gaugeOp_apply (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → G)) (y : T.Simplex 1 → G) :
    (gaugeOp rev v h ψ).ofLp y = ψ.ofLp (act rev v h⁻¹ y) := by
  simp only [gaugeOp, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_eq_single (act rev v h⁻¹ y)]
  · simp [act_mul, act_one]
  · intro x _ hx
    rw [if_neg, zero_mul]
    intro hy
    apply hx
    rw [hy, act_mul, inv_mul_cancel, act_one]
  · intro h'
    exact absurd (Finset.mem_univ _) h'

/-- `L_h(v)` sends the basis vector of a labelling to the basis vector of its gauge transform. -/
theorem gaugeOp_apply_single (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G)
    (x : T.Simplex 1 → G) (c : ℂ) :
    gaugeOp rev v h (EuclideanSpace.single x c) = EuclideanSpace.single (act rev v h x) c := by
  ext y
  rw [gaugeOp_apply]
  simp only [PiLp.single_apply]
  refine if_congr ⟨fun hy => ?_, fun hy => ?_⟩ rfl rfl
  · rw [← hy, act_mul, mul_inv_cancel, act_one]
  · rw [hy, act_mul, inv_mul_cancel, act_one]

/-- The operator of the identity of the group is the identity. -/
theorem gaugeOp_one (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) :
    gaugeOp rev v (1 : G) = 1 := by
  ext ψ y
  simp [gaugeOp_apply, act_one]

/-- The operators `L_h(v)` at one vertex multiply as the group elements do. -/
theorem gaugeOp_mul (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h k : G) :
    gaugeOp rev v h * gaugeOp rev v k = gaugeOp rev v (h * k) := by
  ext ψ y
  simp only [mul_apply_eq_comp, gaugeOp_apply]
  rw [act_mul, mul_inv_rev]

/-- The adjoint of `L_h(v)` is `L_{h⁻¹}(v)`. -/
theorem star_gaugeOp (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G) :
    star (gaugeOp rev v h) = gaugeOp rev v h⁻¹ := by
  unfold gaugeOp
  rw [← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.of_apply]
  have hiff : y = act rev v h x ↔ x = act rev v h⁻¹ y :=
    ⟨fun hy => by rw [hy, act_mul, inv_mul_cancel, act_one],
      fun hx => by rw [hx, act_mul, mul_inv_cancel, act_one]⟩
  rw [if_congr hiff rfl rfl]
  split_ifs <;> simp

/-- The value of `A(v) ψ` at a labelling `y` is the average of the values of `ψ` at the gauge
transforms of `y` at `v`. -/
theorem vertexTerm_apply (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → G)) (y : T.Simplex 1 → G) :
    (vertexTerm rev v ψ).ofLp y =
      (Fintype.card G : ℂ)⁻¹ * ∑ h : G, ψ.ofLp (act rev v h y) := by
  simp only [vertexTerm, smul_apply, sum_apply, PiLp.smul_apply, WithLp.ofLp_sum,
    Finset.sum_apply, smul_eq_mul, gaugeOp_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun h => rfl

/-- The value of `B(f) ψ` at a labelling `x` is the value of `ψ` at `x` when the holonomy of `x`
around `f` is trivial, and `0` otherwise. -/
theorem faceTerm_apply (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f : T.Simplex 2)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → G)) (x : T.Simplex 1 → G) :
    (faceTerm o rev f ψ).ofLp x = (if holonomy o rev x f = 1 then 1 else 0) * ψ.ofLp x := by
  simp only [faceTerm, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]

/-- `B(f)` fixes the basis vector of a labelling with trivial holonomy around `f` and kills the
basis vectors of the others. -/
theorem faceTerm_apply_single (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f : T.Simplex 2)
    (x : T.Simplex 1 → G) (c : ℂ) :
    faceTerm o rev f (EuclideanSpace.single x c) =
      if holonomy o rev x f = 1 then EuclideanSpace.single x c else 0 := by
  ext y
  rw [faceTerm_apply]
  by_cases hy : y = x
  · subst hy
    split_ifs <;> simp
  · split_ifs <;> simp [hy]

/-! ### The terms are commuting orthogonal projections -/

/-- `L_h(v) A(v) = A(v)`: the vertex term takes values in the gauge invariant states. -/
theorem gaugeOp_mul_vertexTerm (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) (h : G) :
    gaugeOp rev v h * vertexTerm rev v = vertexTerm rev v := by
  ext ψ y
  simp only [mul_apply_eq_comp, gaugeOp_apply, vertexTerm_apply, act_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulRight h⁻¹) _ _ fun k => rfl

/-- The vertex term is idempotent. -/
theorem vertexTerm_mul_self (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) :
    vertexTerm (G := G) rev v * vertexTerm rev v = vertexTerm rev v := by
  have hc := card_ne_zero (G := G)
  ext ψ y
  simp only [mul_apply_eq_comp, vertexTerm_apply, act_mul]
  have hsum : ∀ h : G, ∑ k : G, ψ.ofLp (act rev v (k * h) y) =
      ∑ m : G, ψ.ofLp (act rev v m y) :=
    fun h => Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => rfl
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The vertex term is Hermitian. -/
theorem isSelfAdjoint_vertexTerm (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices) :
    IsSelfAdjoint (vertexTerm (G := G) rev v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', vertexTerm, map_smulₛₗ, map_sum]
  simp only [← ContinuousLinearMap.star_eq_adjoint, star_gaugeOp]
  have h1 : (starRingEnd ℂ) (Fintype.card G : ℂ)⁻¹ = (Fintype.card G : ℂ)⁻¹ := by simp
  have h2 : ∑ h : G, gaugeOp rev v h⁻¹ = ∑ h : G, gaugeOp rev v h :=
    Fintype.sum_equiv (Equiv.inv G) _ _ fun h => rfl
  rw [h1, h2]

/-- The face term is idempotent. -/
theorem faceTerm_mul_self (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f : T.Simplex 2) :
    faceTerm (G := G) o rev f * faceTerm o rev f = faceTerm o rev f := by
  ext ψ x
  simp only [mul_apply_eq_comp, faceTerm_apply]
  split_ifs <;> simp

/-- The face term is Hermitian. -/
theorem isSelfAdjoint_faceTerm (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) : IsSelfAdjoint (faceTerm (G := G) o rev f) := by
  rw [IsSelfAdjoint, faceTerm, ← map_star]
  congr 1
  ext x y
  simp only [Matrix.star_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · subst h
    simp only [if_true]
    split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

/-- Two face terms commute. -/
theorem commute_faceTerm (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f f' : T.Simplex 2) :
    Commute (faceTerm (G := G) o rev f) (faceTerm o rev f') := by
  rw [Commute, SemiconjBy]
  ext ψ x
  simp only [mul_apply_eq_comp, faceTerm_apply]
  ring

/-- A vertex term commutes with a face term: gauge transformations preserve the triviality of the
holonomy. -/
theorem commute_vertexTerm_faceTerm (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (v : Fin T.numVertices) (f : T.Simplex 2) :
    Commute (vertexTerm (G := G) rev v) (faceTerm o rev f) := by
  rw [Commute, SemiconjBy]
  ext ψ x
  simp only [mul_apply_eq_comp, faceTerm_apply, vertexTerm_apply, holonomy_act_eq_one_iff,
    ← Finset.mul_sum]
  ring

/-- Two vertex terms commute. -/
theorem commute_vertexTerm (rev : T.Simplex 1 → Bool) (v w : Fin T.numVertices) :
    Commute (vertexTerm (G := G) rev v) (vertexTerm rev w) := by
  rcases eq_or_ne v w with rfl | hvw
  · exact Commute.refl _
  · rw [Commute, SemiconjBy]
    ext ψ x
    simp only [mul_apply_eq_comp, vertexTerm_apply]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => ?_
    rw [act_comm rev hvw]

/-! ### Fixed vectors -/

/-- `A(v)` fixes `ψ` exactly when `ψ` is invariant under the gauge transformations at `v`. -/
theorem vertexTerm_apply_eq_self_iff (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (ψ : EuclideanSpace ℂ (T.Simplex 1 → G)) :
    vertexTerm rev v ψ = ψ ↔ ∀ (h : G) (y : T.Simplex 1 → G),
      ψ.ofLp (act rev v h y) = ψ.ofLp y := by
  constructor
  · intro hψ h y
    have key : (vertexTerm rev v ψ).ofLp (act rev v h y) = (vertexTerm rev v ψ).ofLp y := by
      rw [vertexTerm_apply, vertexTerm_apply]
      congr 1
      simp only [act_mul]
      exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun k => rfl
    rwa [hψ] at key
  · intro hψ
    have hc := card_ne_zero (G := G)
    ext y
    rw [vertexTerm_apply]
    simp only [hψ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp

/-- `B(f)` fixes `ψ` exactly when `ψ` vanishes at the labellings whose holonomy around `f` is not
trivial. -/
theorem faceTerm_apply_eq_self_iff (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) (ψ : EuclideanSpace ℂ (T.Simplex 1 → G)) :
    faceTerm o rev f ψ = ψ ↔ ∀ x, holonomy o rev x f ≠ 1 → ψ.ofLp x = 0 := by
  constructor
  · intro h x hx
    have h1 := faceTerm_apply o rev f ψ x
    rw [h, if_neg hx, zero_mul] at h1
    exact h1
  · intro h
    ext x
    rw [faceTerm_apply]
    by_cases hx : holonomy o rev x f = 1
    · rw [if_pos hx, one_mul]
    · rw [if_neg hx, h x hx, mul_zero]

/-- The sum of the basis vectors of the labellings with trivial holonomy around every
triangle. -/
noncomputable def flatState (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (G : Type*)
    [Group G] [Fintype G] [DecidableEq G] : EuclideanSpace ℂ (T.Simplex 1 → G) :=
  WithLp.toLp 2 fun x => if ∀ f : T.Simplex 2, holonomy o rev x f = 1 then (1 : ℂ) else 0

/-- The sum of the flat labellings is not zero: the labelling by the identity is flat. -/
theorem flatState_ne_zero (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) :
    flatState o rev G ≠ 0 := by
  intro h
  have := congrArg (fun ψ : EuclideanSpace ℂ (T.Simplex 1 → G) => ψ.ofLp 1) h
  simp [flatState, holonomy_one] at this

/-- Every vertex term fixes the sum of the flat labellings. -/
theorem vertexTerm_flatState (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (v : Fin T.numVertices) : vertexTerm rev v (flatState o rev G) = flatState o rev G := by
  rw [vertexTerm_apply_eq_self_iff]
  intro h y
  simp only [flatState, holonomy_act_eq_one_iff]

/-- Every face term fixes the sum of the flat labellings. -/
theorem faceTerm_flatState (o : T.Orientation 2) (rev : T.Simplex 1 → Bool) (f : T.Simplex 2) :
    faceTerm o rev f (flatState o rev G) = flatState o rev G := by
  rw [faceTerm_apply_eq_self_iff]
  intro x hx
  simp only [flatState]
  rw [if_neg]
  exact fun hall => hx (hall f)

end Operators

/-! ### Matrix entries, and the group of order two -/

/-- The vertices of an edge are the vertex where it starts and the vertex where it ends. -/
theorem mem_iff_eq_tail_or_eq_head (rev : T.Simplex 1 → Bool) (e : T.Simplex 1)
    (v : Fin T.numVertices) : v ∈ e.1 ↔ v = tail rev e ∨ v = head rev e := by
  have h := Finset.image_orderEmbOfFin_univ e.1 e.2.2
  have hv : v ∈ e.1 ↔ v = e.vertex 0 ∨ v = e.vertex 1 := by
    rw [← h]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  rw [hv]
  unfold tail head
  cases rev e
  · simp
  · simp [or_comm]

section MatrixEntries

variable [Fintype G] [DecidableEq G]

/-- The matrix entries of the vertex term. -/
theorem toEuclideanCLM_symm_vertexTerm (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (y x : T.Simplex 1 → G) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (vertexTerm rev v) y x =
      (Fintype.card G : ℂ)⁻¹ * ∑ h : G, if y = act rev v h x then 1 else 0 := by
  simp only [vertexTerm, gaugeOp, map_smul, map_sum, StarAlgEquiv.symm_apply_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]

/-- The matrix entries of the face term. -/
theorem toEuclideanCLM_symm_faceTerm (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) (y x : T.Simplex 1 → G) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (faceTerm o rev f) y x =
      if y = x then (if holonomy o rev x f = 1 then 1 else 0) else 0 := by
  simp only [faceTerm, StarAlgEquiv.symm_apply_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

end MatrixEntries

section OrderTwo

open Multiplicative

/-- In the group of order two, the gauge transformation by the generator at `v` flips the labels
of the edges that contain `v`. -/
theorem act_ofAdd_one (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (y : T.Simplex 1 → ZMod 2) :
    act rev v (ofAdd (1 : ZMod 2)) (fun e => ofAdd (y e)) =
      fun e => ofAdd (y e + if v ∈ e.1 then 1 else 0) := by
  funext e
  have hm := mem_iff_eq_tail_or_eq_head rev e v
  have hinv : (ofAdd (1 : ZMod 2))⁻¹ = ofAdd 1 := by decide
  unfold act
  by_cases h1 : v = tail rev e
  · rw [if_pos h1, if_pos (hm.mpr (Or.inl h1)), add_comm, ofAdd_add]
  · by_cases h2 : v = head rev e
    · rw [if_neg h1, if_pos h2, if_pos (hm.mpr (Or.inr h2)), ofAdd_add, hinv]
    · rw [if_neg h1, if_neg h2, if_neg (fun h => (hm.mp h).elim h1 h2), add_zero]

/-- For the group of order two the vertex term is `(1 + X) / 2`, with `X` the product of the
Pauli operators `σˣ` on the edges at the vertex: the matrix entries agree when a labelling by the
group of order two is read as a bit string. -/
theorem toEuclideanCLM_symm_vertexTerm_ofAdd (rev : T.Simplex 1 → Bool) (v : Fin T.numVertices)
    (x y : T.Simplex 1 → ZMod 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (vertexTerm (G := Multiplicative (ZMod 2)) rev v)
        (fun e => ofAdd (x e)) (fun e => ofAdd (y e)) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        ((1 / 2 : ℂ) • (1 + pauliXString fun e : T.Simplex 1 => if v ∈ e.1 then 1 else 0)) x y := by
  rw [toEuclideanCLM_symm_vertexTerm]
  have hsum : ∀ F : Multiplicative (ZMod 2) → ℂ, ∑ h, F h = F (ofAdd 0) + F (ofAdd 1) := by
    intro F
    rw [← Equiv.sum_comp Multiplicative.ofAdd F]
    exact Fin.sum_univ_two _
  have hinj : ∀ a b : T.Simplex 1 → ZMod 2,
      ((fun e => ofAdd (a e)) = fun e => ofAdd (b e)) ↔ a = b := by
    intro a b
    constructor
    · intro h
      funext e
      exact Multiplicative.ofAdd.injective (congrFun h e)
    · rintro rfl
      rfl
  have hc : (Fintype.card (Multiplicative (ZMod 2)) : ℂ) = 2 := by
    rw [Fintype.card_multiplicative, ZMod.card]
    norm_num
  rw [hsum, ofAdd_zero, act_one, act_ofAdd_one, hc]
  simp only [hinj, pauliXString, map_smul, map_add, map_one, StarAlgEquiv.symm_apply_apply,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul]
  rw [one_div]
  rfl

/-- The three edges of a triangle are different. -/
theorem edge_ne (f : T.Simplex 2) :
    f.edge 0 1 (by decide) ≠ f.edge 1 2 (by decide) ∧
      f.edge 0 1 (by decide) ≠ f.edge 0 2 (by decide) ∧
      f.edge 1 2 (by decide) ≠ f.edge 0 2 (by decide) := by
  have e01 := f.vertex_edge 0 1 (by decide)
  have e12 := f.vertex_edge 1 2 (by decide)
  have e02 := f.vertex_edge 0 2 (by decide)
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := e01.1.symm.trans ((congrArg (fun e : T.Simplex 1 => e.vertex 0) h).trans e12.1)
    exact absurd (f.vertex.injective this) (by decide)
  · have := e01.2.symm.trans ((congrArg (fun e : T.Simplex 1 => e.vertex 1) h).trans e02.2)
    exact absurd (f.vertex.injective this) (by decide)
  · have := e12.1.symm.trans ((congrArg (fun e : T.Simplex 1 => e.vertex 0) h).trans e02.1)
    exact absurd (f.vertex.injective this) (by decide)

/-- The edges contained in a triangle are its three edges. -/
theorem subset_iff_eq_edge (f : T.Simplex 2) (e : T.Simplex 1) :
    e.1 ⊆ f.1 ↔ e = f.edge 0 1 (by decide) ∨ e = f.edge 1 2 (by decide) ∨
      e = f.edge 0 2 (by decide) := by
  constructor
  · intro h
    have hf := Finset.image_orderEmbOfFin_univ f.1 f.2.2
    have he := Finset.image_orderEmbOfFin_univ e.1 e.2.2
    have h0 : e.vertex 0 ∈ f.1 := h (Finset.orderEmbOfFin_mem e.1 e.2.2 0)
    have h1 : e.vertex 1 ∈ f.1 := h (Finset.orderEmbOfFin_mem e.1 e.2.2 1)
    rw [← hf, Finset.mem_image] at h0 h1
    obtain ⟨i, -, hi⟩ := h0
    obtain ⟨j, -, hj⟩ := h1
    have hij : i < j := by
      have : f.vertex i < f.vertex j := by
        change f.1.orderEmbOfFin f.2.2 i < f.1.orderEmbOfFin f.2.2 j
        rw [hi, hj]
        exact e.vertex.strictMono (by decide)
      exact f.vertex.lt_iff_lt.mp this
    have key : e = f.edge i j hij := by
      refine Subtype.ext ?_
      change e.1 = {f.vertex i, f.vertex j}
      rw [← he]
      ext a
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        fin_cases k
        · exact Or.inl hi.symm
        · exact Or.inr hj.symm
      · rintro (rfl | rfl)
        · exact ⟨0, hi.symm⟩
        · exact ⟨1, hj.symm⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact Or.inl key
      | exact Or.inr (Or.inl key)
      | exact Or.inr (Or.inr key)
  · rintro (rfl | rfl | rfl) <;>
    · intro a ha
      change a ∈ ({_, _} : Finset _) at ha
      rw [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> exact Finset.orderEmbOfFin_mem f.1 f.2.2 _

/-- In the group of order two every label is its own inverse: the label read upwards on an edge
is the label of the edge, whatever its orientation. -/
theorem upLabel_ofAdd (rev : T.Simplex 1 → Bool) (y : T.Simplex 1 → ZMod 2) (e : T.Simplex 1) :
    upLabel rev (fun e => ofAdd (y e)) e = ofAdd (y e) := by
  unfold upLabel
  cases rev e
  · rfl
  · simp [← ofAdd_neg, ZMod.neg_eq_self_mod_two]

/-- The number of labels `1` on the three edges of a triangle, modulo two, as a dot product. -/
theorem dotProduct_subset (f : T.Simplex 2) (y : T.Simplex 1 → ZMod 2) :
    (fun e : T.Simplex 1 => if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) ⬝ᵥ y =
      y (f.edge 0 1 (by decide)) + y (f.edge 1 2 (by decide)) + y (f.edge 0 2 (by decide)) := by
  obtain ⟨n1, n2, n3⟩ := edge_ne f
  have hS : Finset.univ.filter (fun e : T.Simplex 1 => e.1 ⊆ f.1) =
      {f.edge 0 1 (by decide), f.edge 1 2 (by decide), f.edge 0 2 (by decide)} := by
    ext e
    simp [subset_iff_eq_edge]
  simp only [dotProduct, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, hS, Finset.sum_insert (by simp [n1, n2]), Finset.sum_pair n3,
    add_assoc]

/-- For the group of order two, the holonomy around a triangle is trivial exactly when an even
number of its three edges have the label `1`. -/
theorem holonomy_ofAdd_eq_one_iff (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) (y : T.Simplex 1 → ZMod 2) :
    holonomy o rev (fun e => ofAdd (y e)) f = 1 ↔
      (fun e : T.Simplex 1 => if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) ⬝ᵥ y = 0 := by
  rw [holonomy_eq_one_iff, upHolonomy, upLabel_ofAdd, upLabel_ofAdd, upLabel_ofAdd, ← ofAdd_neg,
    ← ofAdd_add, ← ofAdd_add, ofAdd_eq_one, ZMod.neg_eq_self_mod_two, dotProduct_subset]

/-- For the group of order two the face term is `(1 + Z) / 2`, with `Z` the product of the Pauli
operators `σᶻ` on the three edges of the triangle: the matrix entries agree when a labelling by
the group of order two is read as a bit string. -/
theorem toEuclideanCLM_symm_faceTerm_ofAdd (o : T.Orientation 2) (rev : T.Simplex 1 → Bool)
    (f : T.Simplex 2) (x y : T.Simplex 1 → ZMod 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (faceTerm (G := Multiplicative (ZMod 2)) o rev f)
        (fun e => ofAdd (x e)) (fun e => ofAdd (y e)) =
      (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm
        ((1 / 2 : ℂ) • (1 + pauliZString fun e : T.Simplex 1 => if e.1 ⊆ f.1 then 1 else 0))
          x y := by
  have hinj : ((fun e => ofAdd (x e)) = fun e => ofAdd (y e)) ↔ x = y :=
    ⟨fun h => funext fun e => Multiplicative.ofAdd.injective (congrFun h e), fun h => h ▸ rfl⟩
  rw [toEuclideanCLM_symm_faceTerm]
  simp only [hinj, holonomy_ofAdd_eq_one_iff, pauliZString, map_smul, map_add, map_one,
    StarAlgEquiv.symm_apply_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    by_cases hd : (fun e : T.Simplex 1 => if e.1 ⊆ f.1 then (1 : ZMod 2) else 0) ⬝ᵥ x = 0
    · simp only [if_true, if_pos hd]
      norm_num
    · simp only [if_true, if_neg hd]
      norm_num
  · simp only [if_neg hxy]
    norm_num

end OrderTwo

end QuantumDouble

/-! ### The Hamiltonian and its ground space -/

section Hamiltonian

open QuantumDouble

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (o : T.Orientation 2)
  (rev : T.Simplex 1 → Bool) (G : Type*) [Group G] [Fintype G] [DecidableEq G]

/-- The Hamiltonian as minus one sum over the vertices and the triangles together. -/
theorem quantumDoubleHamiltonian_eq :
    quantumDoubleHamiltonian T o rev G =
      -∑ i : Fin T.numVertices ⊕ T.Simplex 2, Sum.elim (vertexTerm rev) (faceTerm o rev) i := by
  simp only [quantumDoubleHamiltonian, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, neg_add,
    sub_eq_add_neg]

/-- The Hamiltonian of the quantum double model is Hermitian. -/
theorem isSelfAdjoint_quantumDoubleHamiltonian :
    IsSelfAdjoint (quantumDoubleHamiltonian T o rev G) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', quantumDoubleHamiltonian, map_sub, map_neg, map_sum,
    map_sum]
  simp_rw [ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_vertexTerm rev _),
    ContinuousLinearMap.isSelfAdjoint_iff'.mp (isSelfAdjoint_faceTerm o rev _)]

/-- A common fixed vector of the vertex and face terms is an eigenvector of the Hamiltonian, with
eigenvalue minus the number of vertices and triangles. -/
theorem quantumDoubleHamiltonian_apply_of_fixed (ψ : EuclideanSpace ℂ (T.Simplex 1 → G))
    (hv : ∀ v, vertexTerm rev v ψ = ψ) (hf : ∀ f, faceTerm o rev f ψ = ψ) :
    quantumDoubleHamiltonian T o rev G ψ =
      ((-((T.numVertices : ℝ) + Fintype.card (T.Simplex 2)) : ℝ) : ℂ) • ψ := by
  unfold quantumDoubleHamiltonian
  rw [sub_apply, neg_apply, sum_apply, sum_apply]
  simp_rw [hv, hf]
  rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin]
  push_cast
  module

/-- The ground space of the quantum double model is the space of common fixed vectors of all the
vertex terms and all the face terms. -/
theorem coe_groundSpace_quantumDoubleHamiltonian :
    (groundSpace (quantumDoubleHamiltonian T o rev G) :
        Set (EuclideanSpace ℂ (T.Simplex 1 → G))) =
      {ψ | (∀ v, vertexTerm rev v ψ = ψ) ∧ ∀ f, faceTerm o rev f ψ = ψ} := by
  rw [quantumDoubleHamiltonian_eq, groundSpace_neg_sum_of_norm_two_smul_sub]
  · ext ψ
    simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  · rintro (v | f) ψ
    · exact norm_two_smul_apply_sub_of_isSelfAdjoint _ (isSelfAdjoint_vertexTerm rev v)
        (vertexTerm_mul_self rev v) ψ
    · exact norm_two_smul_apply_sub_of_isSelfAdjoint _ (isSelfAdjoint_faceTerm o rev f)
        (faceTerm_mul_self o rev f) ψ
  · rintro (v | f)
    · exact isSelfAdjoint_vertexTerm rev v
    · exact isSelfAdjoint_faceTerm o rev f
  · refine ⟨flatState o rev G, flatState_ne_zero o rev, ?_⟩
    rintro (v | f)
    · exact vertexTerm_flatState o rev v
    · exact faceTerm_flatState o rev f

/-- The ground energy of the quantum double model is minus the number of its terms, one for each
vertex and each triangle: the model is frustration free. -/
theorem groundEnergy_quantumDoubleHamiltonian :
    groundEnergy (quantumDoubleHamiltonian T o rev G) =
      -((T.numVertices : ℝ) + Fintype.card (T.Simplex 2)) := by
  have hmem : flatState o rev G ∈ (groundSpace (quantumDoubleHamiltonian T o rev G) :
      Set (EuclideanSpace ℂ (T.Simplex 1 → G))) := by
    rw [coe_groundSpace_quantumDoubleHamiltonian]
    exact ⟨vertexTerm_flatState o rev, faceTerm_flatState o rev⟩
  rw [SetLike.mem_coe, mem_groundSpace_iff (isSelfAdjoint_quantumDoubleHamiltonian T o rev G),
    quantumDoubleHamiltonian_apply_of_fixed T o rev G _ (vertexTerm_flatState o rev)
      (faceTerm_flatState o rev)] at hmem
  have h0 := sub_eq_zero.mpr hmem
  rw [← sub_smul, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm
  · exact absurd h0 (flatState_ne_zero o rev)

end Hamiltonian

end Quantum

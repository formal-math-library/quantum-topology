import Canon.Lemmas.Topology.ClassifyingSpaceBar
import Canon.Topology.TwoSidedBar

/-!
# The two-sided bar construction: simplices, vertices, faces and degeneracies

Basic facts on the space `MulAction.TwoSidedBar H G F`: the identifications of its simplices
along the simplicial operators, the operators of the faces and degeneracies in coordinates,
and the first vertex of a point, which is carried to itself by the identifications and shows
that `G` acts freely on `B(G, G, F)`.
-/

universe u

open MulOpposite

namespace MulAction.TwoSidedBar

variable {H G F : Type u} [Group G] [MulAction Gᵐᵒᵖ H] [MulAction G F]

/-- A point `(θ^* b, s)` has the same class as `(b, θ_* s)`. -/
theorem mk_pull {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (b : H × (Fin n → G) × F)
    (s : stdSimplex ℝ (Fin (m + 1))) :
    (mk (pull θ b) s : TwoSidedBar H G F) = mk b (stdSimplex.map θ s) :=
  Quot.sound ⟨θ, rfl, rfl⟩

/-- Every point of `B(H, G, F)` is the class of a point of some `H × G^n × F × Δ^n`. -/
theorem exists_mk (p : TwoSidedBar H G F) :
    ∃ (n : ℕ) (b : H × (Fin n → G) × F) (s : stdSimplex ℝ (Fin (n + 1))), p = mk b s :=
  Quot.inductionOn p fun p => ⟨p.1, p.2.1, p.2.2, rfl⟩

/-- The class of `(b, s)` is sent to the class of `((γ • b.1, b.2), s)` by an action on the first
factor that commutes with the right action of `G`. -/
theorem smul_mk {Γ : Type*} [SMul Γ H] [SMulCommClass Γ Gᵐᵒᵖ H] (γ : Γ) {n : ℕ}
    (b : H × (Fin n → G) × F) (s : stdSimplex ℝ (Fin (n + 1))) :
    γ • (mk b s : TwoSidedBar H G F) = mk (γ • b.1, b.2) s :=
  rfl

/-- The partial products of `θ^* b` are those of `b` along `θ`, divided by the first one. -/
theorem partialProd_pull {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (b : H × (Fin n → G) × F)
    (i : Fin (m + 1)) :
    Fin.partialProd (pull θ b).2.1 i =
      (Fin.partialProd b.2.1 (θ 0))⁻¹ * Fin.partialProd b.2.1 (θ i) := by
  have h := congrFun (Fin.partialProd_left_inv fun i => Fin.partialProd b.2.1 (θ i)) i
  exact eq_inv_mul_of_mul_eq h

/-- The vertices of a simplex `(h, g_1, …, g_n, x)` of the bar construction: the `j`-th one is
`h · g_1 ⋯ g_j`. -/
def vertex {n : ℕ} (b : H × (Fin n → G) × F) (j : Fin (n + 1)) : H :=
  op (Fin.partialProd b.2.1 j) • b.1

/-- The vertices of `θ^* b` are those of `b` along `θ`. -/
theorem vertex_pull {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (b : H × (Fin n → G) × F)
    (i : Fin (m + 1)) : vertex (pull θ b) i = vertex b (θ i) := by
  change op (Fin.partialProd (pull θ b).2.1 i) • op (Fin.partialProd b.2.1 (θ 0)) • b.1 = _
  rw [partialProd_pull, ← mul_smul, ← op_mul, mul_inv_cancel_left]
  rfl

omit [MulAction G F] in
/-- The vertices of a simplex whose first entry is moved by `γ` are the vertices of the simplex,
moved by `γ`. -/
theorem vertex_smul {Γ : Type*} [SMul Γ H] [SMulCommClass Γ Gᵐᵒᵖ H] (γ : Γ) {n : ℕ}
    (b : H × (Fin n → G) × F) (j : Fin (n + 1)) :
    vertex (γ • b.1, b.2) j = γ • vertex b j :=
  (smul_comm γ _ b.1).symm

/-- The first vertex of a point of `B(H, G, F)`: the first of the vertices of a simplex through
the point at which the point has a positive coordinate. -/
noncomputable def firstVertex : TwoSidedBar H G F → H :=
  Quot.lift (fun p => vertex p.2.1 (stdSimplex.firstPos p.2.2)) <| by
    rintro p q ⟨θ, h₁, h₂⟩
    rw [h₁, h₂, vertex_pull, stdSimplex.firstPos_map θ]

/-- The first vertex of the class of `(b, s)` is the vertex of `b` at the first index at which `s`
has a positive coordinate. -/
theorem firstVertex_mk {n : ℕ} (b : H × (Fin n → G) × F) (s : stdSimplex ℝ (Fin (n + 1))) :
    firstVertex (mk b s) = vertex b (stdSimplex.firstPos s) :=
  rfl

/-- The first vertex is equivariant for the actions through the first factor. -/
theorem firstVertex_smul {Γ : Type*} [SMul Γ H] [SMulCommClass Γ Gᵐᵒᵖ H] (γ : Γ)
    (p : TwoSidedBar H G F) : firstVertex (γ • p) = γ • firstVertex p :=
  Quot.inductionOn p fun p => vertex_smul γ p.2.1 _

/-- The group `G` acts freely on `B(G, G, F)`. -/
theorem eq_one_of_smul_eq {g : G} {p : TwoSidedBar G G F} (h : g • p = p) : g = 1 := by
  have := firstVertex_smul g p
  rw [h, smul_eq_mul] at this
  exact mul_eq_right.1 this.symm

/-! ### Faces and degeneracies -/

/-- The face `d_0 (h, g_1, …, g_{n + 1}, x) = (h g_1, g_2, …, g_{n + 1}, x)`. -/
theorem pull_succ {n : ℕ} (h : H) (gs : Fin (n + 1) → G) (x : F) :
    pull (Fin.succOrderEmb (n + 1)).toOrderHom (h, gs, x) = (op (gs 0) • h, Fin.tail gs, x) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · change op (Fin.partialProd gs (Fin.succ 0)) • h = _
    rw [Fin.partialProd_succ, Fin.castSucc_zero, Fin.partialProd_zero, one_mul]
  · change (Fin.partialProd gs i.castSucc.succ)⁻¹ * Fin.partialProd gs i.succ.succ = _
    rw [Fin.succ_castSucc, Fin.partialProd_right_inv]
    rfl
  · change ((Fin.partialProd gs (Fin.last n).succ)⁻¹ * Fin.partialProd gs (Fin.last (n + 1))) • x
      = x
    rw [Fin.succ_last, inv_mul_cancel, one_smul]

/-- The faces `d_{a + 1}`: the entries `g_{a + 1}` and `g_{a + 2}` are multiplied, or the last
entry is removed and acts on `x`. -/
theorem pull_succAbove_succ {n : ℕ} (a : Fin (n + 1)) (h : H) (gs : Fin (n + 1) → G) (x : F) :
    pull (Fin.succAboveOrderEmb a.succ).toOrderHom (h, gs, x) =
      (h, Fin.contractNth a (· * ·) gs,
        ((Fin.partialProd gs (a.succ.succAbove (Fin.last n)))⁻¹ *
          Fin.partialProd gs (Fin.last (n + 1))) • x) := by
  have hP : ∀ i, Fin.partialProd gs (a.succ.succAbove i) =
      Fin.partialProd (Fin.contractNth a (· * ·) gs) i :=
    fun i => (congrFun (Fin.partialProd_contractNth gs a) i).symm
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl)
  · change op (Fin.partialProd gs (a.succ.succAbove 0)) • h = h
    rw [hP, Fin.partialProd_zero, op_one, one_smul]
  · change (Fin.partialProd gs (a.succ.succAbove i.castSucc))⁻¹ *
      Fin.partialProd gs (a.succ.succAbove i.succ) = _
    rw [hP, hP, Fin.partialProd_right_inv]

/-- The inner faces `d_{a + 1} (h, g_1, …, g_{n + 1}, x) = (h, g_1, …, g_{a + 1} g_{a + 2}, …,
g_{n + 1}, x)`, for `a < n`. -/
theorem pull_succAbove_castSucc_succ {n : ℕ} (a : Fin n) (h : H) (gs : Fin (n + 1) → G)
    (x : F) :
    pull (Fin.succAboveOrderEmb a.castSucc.succ).toOrderHom (h, gs, x) =
      (h, Fin.contractNth a.castSucc (· * ·) gs, x) := by
  rw [pull_succAbove_succ, Fin.succAbove_ne_last_last, inv_mul_cancel, one_smul]
  rw [← Fin.succ_last, Ne, Fin.succ_inj]
  exact (Fin.castSucc_lt_last a).ne

/-- The last face `d_{n + 1} (h, g_1, …, g_{n + 1}, x) = (h, g_1, …, g_n, g_{n + 1} • x)`. -/
theorem pull_castSucc {n : ℕ} (h : H) (gs : Fin (n + 1) → G) (x : F) :
    pull (Fin.castSuccOrderEmb (n := n + 1)).toOrderHom (h, gs, x) =
      (h, Fin.init gs, gs (Fin.last n) • x) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · change op (Fin.partialProd gs (Fin.castSucc 0)) • h = h
    rw [Fin.castSucc_zero, Fin.partialProd_zero, op_one, one_smul]
  · change (Fin.partialProd gs i.castSucc.castSucc)⁻¹ * Fin.partialProd gs i.succ.castSucc = _
    rw [← Fin.partialProd_init, ← Fin.partialProd_init, Fin.partialProd_right_inv]
  · change ((Fin.partialProd gs (Fin.last n).castSucc)⁻¹ *
      Fin.partialProd gs (Fin.last (n + 1))) • x = _
    rw [← Fin.succ_last, Fin.partialProd_right_inv]

/-- The degeneracies `s_j (h, g_1, …, g_n, x) = (h, g_1, …, g_j, 1, g_{j + 1}, …, g_n, x)`:
they insert the identity of `G`. -/
theorem pull_predAbove {n : ℕ} (j : Fin (n + 1)) (h : H) (gs : Fin n → G) (x : F) :
    pull (Fin.predAboveOrderHom j) (h, gs, x) = (h, Fin.insertNth j 1 gs, x) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change op (Fin.partialProd gs (j.predAbove 0)) • h = h
    rw [Fin.predAbove_right_zero, Fin.partialProd_zero, op_one, one_smul]
  · change (fun i : Fin (n + 1) => (Fin.partialProd gs (j.predAbove i.castSucc))⁻¹ *
      Fin.partialProd gs (j.predAbove i.succ)) = _
    rw [Fin.eq_insertNth_iff]
    refine ⟨?_, funext fun k => ?_⟩
    · rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self, inv_mul_cancel]
    · change (Fin.partialProd gs (j.predAbove (j.succAbove k).castSucc))⁻¹ *
        Fin.partialProd gs (j.predAbove (j.succAbove k).succ) = gs k
      obtain hk | hk := lt_or_ge k.castSucc j
      · rw [Fin.succAbove_of_castSucc_lt _ _ hk, Fin.predAbove_castSucc_of_le _ _ hk.le,
          Fin.succ_castSucc,
          Fin.predAbove_castSucc_of_le _ _ (Fin.castSucc_lt_iff_succ_le.1 hk),
          Fin.partialProd_right_inv]
      · rw [Fin.succAbove_of_le_castSucc _ _ hk, ← Fin.succ_castSucc,
          Fin.predAbove_succ_of_le _ _ hk,
          Fin.predAbove_succ_of_le _ _ (hk.trans (Fin.castSucc_le_succ k)),
          Fin.partialProd_right_inv]
  · change ((Fin.partialProd gs (j.predAbove (Fin.last (n + 1))))⁻¹ *
      Fin.partialProd gs (Fin.last n)) • x = x
    rw [Fin.predAbove_right_last, inv_mul_cancel, one_smul]

/-- The vertices of a simplex, as simplices of dimension `0`. -/
theorem pull_const {n : ℕ} (b : H × (Fin n → G) × F) (i : Fin (n + 1)) :
    pull (OrderHom.const (Fin 1) i) b =
      (vertex b i, Fin.elim0,
        ((Fin.partialProd b.2.1 i)⁻¹ * Fin.partialProd b.2.1 (Fin.last n)) • b.2.2) :=
  Prod.ext rfl (Prod.ext (funext fun i => i.elim0) rfl)

/-- The simplex `(h, 1, …, 1, x)` is the pullback of a simplex of dimension `0`. -/
theorem pull_const_zero {n : ℕ} (h : H) (gs : Fin 0 → G) (x : F) :
    pull (OrderHom.const (Fin (n + 1)) (0 : Fin 1)) (h, gs, x) = (h, fun _ => 1, x) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) ?_)
  · change op (Fin.partialProd gs 0) • h = h
    rw [Fin.partialProd_zero, op_one, one_smul]
  · change (Fin.partialProd gs 0)⁻¹ * Fin.partialProd gs 0 = 1
    rw [inv_mul_cancel]
  · change ((Fin.partialProd gs 0)⁻¹ * Fin.partialProd gs (Fin.last 0)) • x = x
    rw [Fin.last_zero, inv_mul_cancel, one_smul]

/-- The simplex of dimension `0` has one point. -/
theorem eq_vertex_zero (s : stdSimplex ℝ (Fin (0 + 1))) : s = stdSimplex.vertex 0 :=
  Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _

/-- A point at a vertex of a simplex is the class of that vertex. -/
theorem mk_vertex {n : ℕ} (b : H × (Fin n → G) × F) (i : Fin (n + 1)) :
    (mk b (stdSimplex.vertex i) : TwoSidedBar H G F) =
      mk (vertex b i, Fin.elim0,
        ((Fin.partialProd b.2.1 i)⁻¹ * Fin.partialProd b.2.1 (Fin.last n)) • b.2.2)
        (stdSimplex.vertex 0) := by
  rw [← pull_const, mk_pull, stdSimplex.map_vertex]
  rfl

/-- A simplex all of whose entries in `G` are the identity is degenerate: its points are the
point of dimension `0` with the same `h` and `x`. -/
theorem mk_one {n : ℕ} (h : H) (x : F) (s : stdSimplex ℝ (Fin (n + 1))) :
    (mk (h, fun _ => 1, x) s : TwoSidedBar H G F) =
      mk (h, Fin.elim0, x) (stdSimplex.vertex 0) := by
  rw [← pull_const_zero h Fin.elim0 x, mk_pull]
  exact congrArg _ (eq_vertex_zero _)

/-- For the trivial group and a space `F` with at most one point, `B(G, G, F)` has at most one
point. -/
theorem subsingleton_of_subsingleton [Subsingleton G] [Subsingleton F] :
    Subsingleton (TwoSidedBar G G F) := by
  refine ⟨fun p q => ?_⟩
  have key : ∀ (p : TwoSidedBar G G F) {n : ℕ} (b : G × (Fin n → G) × F)
      (s : stdSimplex ℝ (Fin (n + 1))), p = mk b s →
      p = mk ((1 : G), Fin.elim0, b.2.2) (stdSimplex.vertex 0) := by
    rintro p n b s rfl
    rw [← mk_one (1 : G) b.2.2 s]
    exact congrArg (fun b => mk b s)
      (Prod.ext (Subsingleton.elim (α := G) _ _)
        (Prod.ext (Subsingleton.elim (α := Fin n → G) _ _) rfl))
  obtain ⟨n, b, s, hp⟩ := exists_mk p
  obtain ⟨m, c, t, hq⟩ := exists_mk q
  rw [key p b s hp, key q c t hq]
  exact congrArg (fun x => mk ((1 : G), Fin.elim0, x) (stdSimplex.vertex 0))
    (Subsingleton.elim (α := F) _ _)

/-- A point of the face opposite to the first vertex of `(h, g_1, …, g_{n + 1}, x)` is a point
of `(h g_1, g_2, …, g_{n + 1}, x)`. -/
theorem mk_map_succ {n : ℕ} (h : H) (gs : Fin (n + 1) → G) (x : F)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    (mk (h, gs, x) (stdSimplex.map Fin.succ s) : TwoSidedBar H G F) =
      mk (op (gs 0) • h, Fin.tail gs, x) s := by
  rw [← pull_succ, mk_pull]
  rfl

/-- A point of the face opposite to the vertex `a + 1` of `(h, g_1, …, g_{n + 1}, x)`, for
`a < n`, is a point of `(h, g_1, …, g_{a + 1} g_{a + 2}, …, g_{n + 1}, x)`. -/
theorem mk_map_succAbove_castSucc_succ {n : ℕ} (a : Fin n) (h : H) (gs : Fin (n + 1) → G)
    (x : F) (s : stdSimplex ℝ (Fin (n + 1))) :
    (mk (h, gs, x) (stdSimplex.map a.castSucc.succ.succAbove s) : TwoSidedBar H G F) =
      mk (h, Fin.contractNth a.castSucc (· * ·) gs, x) s := by
  rw [← pull_succAbove_castSucc_succ, mk_pull]
  rfl

/-- A point of the face opposite to the last vertex of `(h, g_1, …, g_{n + 1}, x)` is a point
of `(h, g_1, …, g_n, g_{n + 1} • x)`. -/
theorem mk_map_castSucc {n : ℕ} (h : H) (gs : Fin (n + 1) → G) (x : F)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    (mk (h, gs, x) (stdSimplex.map Fin.castSucc s) : TwoSidedBar H G F) =
      mk (h, Fin.init gs, gs (Fin.last n) • x) s := by
  rw [← pull_castSucc, mk_pull]
  rfl

/-- The simplex `(h, g_1, …, g_j, 1, g_{j + 1}, …, g_n, x)` is collapsed onto the simplex
`(h, g_1, …, g_n, x)` along the map of simplices which repeats the vertex `j`. -/
theorem mk_insertNth_one {n : ℕ} (j : Fin (n + 1)) (h : H) (gs : Fin n → G) (x : F)
    (s : stdSimplex ℝ (Fin (n + 2))) :
    (mk (h, Fin.insertNth j 1 gs, x) s : TwoSidedBar H G F) =
      mk (h, gs, x) (stdSimplex.map j.predAbove s) := by
  rw [← pull_predAbove, mk_pull]
  rfl

/-- The edge `(h, g, x)` starts at the vertex `(h, g • x)`. -/
theorem mk_edge_vertex_zero (h : H) (g : G) (x : F) :
    (mk (h, fun _ : Fin 1 => g, x) (stdSimplex.vertex 0) : TwoSidedBar H G F) =
      mk (h, Fin.elim0, g • x) (stdSimplex.vertex 0) := by
  have hP : Fin.partialProd (fun _ : Fin 1 => g) 1 = g := by
    rw [← Fin.succ_zero_eq_one, Fin.partialProd_succ]
    simp
  rw [mk_vertex]
  simp [vertex, hP]

/-- The edge `(h, g, x)` ends at the vertex `(h g, x)`. -/
theorem mk_edge_vertex_one (h : H) (g : G) (x : F) :
    (mk (h, fun _ : Fin 1 => g, x) (stdSimplex.vertex 1) : TwoSidedBar H G F) =
      mk (op g • h, Fin.elim0, x) (stdSimplex.vertex 0) := by
  have hP : Fin.partialProd (fun _ : Fin 1 => g) 1 = g := by
    rw [← Fin.succ_zero_eq_one, Fin.partialProd_succ]
    simp
  rw [mk_vertex]
  simp [vertex, hP]

/-- The first vertex of a point of dimension `0`. -/
theorem firstVertex_mk_zero (h : H) (gs : Fin 0 → G) (x : F) (s : stdSimplex ℝ (Fin (0 + 1))) :
    firstVertex (mk (h, gs, x) s : TwoSidedBar H G F) = h := by
  rw [firstVertex_mk]
  have : stdSimplex.firstPos s = 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [this]
  change op (Fin.partialProd gs 0) • h = h
  rw [Fin.partialProd_zero, op_one, one_smul]

end MulAction.TwoSidedBar

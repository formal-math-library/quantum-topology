import Canon.Lemmas.Topology.TwoSidedBarBasic
import Canon.Lemmas.Topology.UniversalSpaceContractible

/-!
# The bar construction `B(G, G, ∗)` and the universal space of `G`

The space `B(G, G, ∗)` realizes the simplicial space `n ↦ G × G^n`, and the universal space of
`G` realizes `n ↦ G^{n+1}`. The maps `(h, g_1, …, g_n) ↦ (h, h g_1, …, h g_1 ⋯ g_n)` identify
the two simplicial spaces, and so the two realizations by a homeomorphism which commutes with
the left actions of `G`. In particular `B(G, G, ∗)` is contractible, as the universal space is.
-/

universe u

namespace MulAction

namespace TwoSidedBar

open TopologicalSpace Topology

variable {G : Type u} [Group G]

/-- The simplex of `B_n(G, G, ∗)` with the given vertices: `(g_0, …, g_n)` is sent to
`(g_0, g_0⁻¹ g_1, …, g_{n-1}⁻¹ g_n)`. -/
def ofVertices {n : ℕ} (g : Fin (n + 1) → G) : G × (Fin n → G) × PUnit.{u + 1} :=
  (g 0, fun i => (g i.castSucc)⁻¹ * g i.succ, PUnit.unit)

/-- The vertices of the simplex `ofVertices g` are the entries of `g`. -/
theorem vertex_ofVertices {n : ℕ} (g : Fin (n + 1) → G) : vertex (ofVertices g) = g := by
  funext j
  change MulOpposite.op (Fin.partialProd (fun i : Fin n => (g i.castSucc)⁻¹ * g i.succ) j) • g 0
    = g j
  rw [op_smul_eq_mul]
  exact congrFun (Fin.partialProd_left_inv g) j

/-- A simplex of `B(G, G, ∗)` is the simplex with its own vertices: `ofVertices (vertex b) = b`. -/
theorem ofVertices_vertex {n : ℕ} (b : G × (Fin n → G) × PUnit.{u + 1}) :
    ofVertices (vertex b) = b := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl)
  · change MulOpposite.op (Fin.partialProd b.2.1 0) • b.1 = b.1
    rw [Fin.partialProd_zero, MulOpposite.op_one, one_smul]
  · change (MulOpposite.op (Fin.partialProd b.2.1 i.castSucc) • b.1)⁻¹ *
      MulOpposite.op (Fin.partialProd b.2.1 i.succ) • b.1 = b.2.1 i
    rw [op_smul_eq_mul, op_smul_eq_mul, mul_inv_rev, mul_assoc,
      inv_mul_cancel_left, Fin.partialProd_right_inv]

/-- The simplex with the vertices `g ∘ θ`, for a monotone map `θ`, is the pullback along `θ` of the
simplex with the vertices `g`. -/
theorem ofVertices_comp {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) (g : Fin (n + 1) → G) :
    ofVertices (g ∘ θ) = pull θ (ofVertices g) := by
  rw [← ofVertices_vertex (pull θ (ofVertices g))]
  congr 1
  funext i
  rw [vertex_pull, vertex_ofVertices]
  rfl

section Homeomorph

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The simplices of `B(G, G, ∗)`, sent to those of the universal space through their
vertices. -/
def toCells (p : Σ n : ℕ, (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1))) :
    UniversalSpace.Cells G :=
  ⟨p.1, vertex p.2.1, p.2.2⟩

/-- The simplices of the universal space, sent to those of `B(G, G, ∗)` with the same
vertices. -/
def ofCells (a : UniversalSpace.Cells G) :
    Σ n : ℕ, (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1)) :=
  ⟨a.1, ofVertices a.2.1, a.2.2⟩

/-- The map `toCells` from the simplices of `B(G, G, ∗)` to those of the universal space is
continuous. -/
theorem continuous_toCells : Continuous (toCells (G := G)) := by
  refine continuous_sigma fun n => ?_
  have h₁ : Continuous fun q : (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1)) =>
      q.1.1 := continuous_fst.comp continuous_fst
  have h₂ : Continuous fun q : (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1)) =>
      Fin.partialProd q.1.2.1 :=
    Fin.continuous_partialProd.comp (continuous_fst.comp (continuous_snd.comp continuous_fst))
  have h : Continuous fun q : (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1)) =>
      ((fun j => q.1.1 * Fin.partialProd q.1.2.1 j : Fin (n + 1) → G), q.2) :=
    (continuous_pi fun j => h₁.mul ((continuous_apply j).comp h₂)).prodMk continuous_snd
  exact (continuous_sigmaMk (σ := fun n : ℕ => (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1)))
    (i := n)).comp h

/-- The map `ofCells` from the simplices of the universal space to those of `B(G, G, ∗)` is
continuous. -/
theorem continuous_ofCells : Continuous (ofCells (G := G)) := by
  refine continuous_sigma fun n => ?_
  have h : Continuous fun q : (Fin (n + 1) → G) × stdSimplex ℝ (Fin (n + 1)) =>
      ((q.1 0, (fun i => (q.1 i.castSucc)⁻¹ * q.1 i.succ : Fin n → G), PUnit.unit.{u + 1}),
        q.2) :=
    (((continuous_apply 0).comp continuous_fst).prodMk ((continuous_pi fun i : Fin n =>
      (((continuous_apply i.castSucc).comp continuous_fst).inv).mul
        ((continuous_apply i.succ).comp continuous_fst)).prodMk continuous_const)).prodMk
      continuous_snd
  exact (continuous_sigmaMk
    (σ := fun n : ℕ => (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1)))
    (i := n)).comp h

/-- The homeomorphism from `B(G, G, ∗)` to the universal space of `G`: the point `s` of the
simplex `(h, g_1, …, g_n)` is sent to the point `s` of the simplex
`[h, h g_1, …, h g_1 ⋯ g_n]`. -/
noncomputable def homeomorphUniversalSpace : TwoSidedBar G G PUnit.{u + 1} ≃ₜ UniversalSpace G where
  toFun := Quot.lift (fun p => UniversalSpace.mk (toCells p)) <| by
    rintro p q ⟨θ, h₁, h₂⟩
    have h : vertex (pull θ q.2.1) = vertex q.2.1 ∘ θ := funext (vertex_pull θ q.2.1)
    change UniversalSpace.mk ⟨p.1, vertex p.2.1, p.2.2⟩ =
      UniversalSpace.mk ⟨q.1, vertex q.2.1, q.2.2⟩
    rw [h₁, h₂, h]
    exact UniversalSpace.mk_comp θ (vertex q.2.1) p.2.2
  invFun := Quot.lift (fun a => Quot.mk _ (ofCells a)) <| by
    rintro _ _ ⟨m, n, θ, g, x, rfl, rfl⟩
    change mk (ofVertices (g ∘ θ)) x = mk (ofVertices g) (stdSimplex.map θ x)
    rw [ofVertices_comp, mk_pull]
  left_inv := by
    rintro ⟨n, b, s⟩
    change mk (ofVertices (vertex b)) s = mk b s
    rw [ofVertices_vertex]
  right_inv := by
    rintro ⟨n, g, x⟩
    change UniversalSpace.mk ⟨n, vertex (ofVertices g), x⟩ = UniversalSpace.mk ⟨n, g, x⟩
    rw [vertex_ofVertices]
  continuous_toFun := by
    have hc := @Continuous.comp _ _ _
      (compactlyGenerated.{u}
        (Σ n : ℕ, (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1))))
      (compactlyGenerated.{u} (UniversalSpace.Cells G)) _ _ _ UniversalSpace.continuous_mk
      (continuous_compactlyGenerated_map.{u} continuous_toCells)
    exact continuous_coinduced_dom.2 hc
  continuous_invFun := by
    have hc := @Continuous.comp _ _ _ (compactlyGenerated.{u} (UniversalSpace.Cells G))
      (compactlyGenerated.{u}
        (Σ n : ℕ, (G × (Fin n → G) × PUnit.{u + 1}) × stdSimplex ℝ (Fin (n + 1))))
      (TwoSidedBar.instTopologicalSpace G G PUnit.{u + 1}) _ _ continuous_coinduced_rng
      (continuous_compactlyGenerated_map.{u} continuous_ofCells)
    exact continuous_coinduced_dom.2 hc

/-- The point `s` of the simplex `(h, g_1, …, g_n)` goes under `homeomorphUniversalSpace` to the
point `s` of the simplex of the universal space with the vertices `h g_1 ⋯ g_i`. -/
theorem homeomorphUniversalSpace_mk {n : ℕ} (h : G) (g : Fin n → G)
    (s : stdSimplex ℝ (Fin (n + 1))) :
    homeomorphUniversalSpace (mk (h, g, PUnit.unit) s) =
      UniversalSpace.simplex (fun i => h * Fin.partialProd g i) s :=
  rfl

/-- The homeomorphism from `B(G, G, ∗)` to the universal space commutes with the left actions
of `G`. -/
theorem homeomorphUniversalSpace_smul (g : G) (p : TwoSidedBar G G PUnit.{u + 1}) :
    homeomorphUniversalSpace (g • p) = g • homeomorphUniversalSpace p := by
  obtain ⟨n, b, s, rfl⟩ := exists_mk p
  change UniversalSpace.mk ⟨n, vertex (g • b.1, b.2), s⟩ =
    UniversalSpace.mk ⟨n, fun i => g * vertex b i, s⟩
  exact congrArg (fun v => UniversalSpace.mk ⟨n, v, s⟩) (funext fun j => vertex_smul g b j)

/-- The space `B(G, G, ∗)` of a topological group is contractible. -/
theorem contractibleSpace : ContractibleSpace (TwoSidedBar G G PUnit.{u + 1}) :=
  (homeomorphUniversalSpace (G := G)).toHomotopyEquiv.contractibleSpace

end Homeomorph

end TwoSidedBar

end MulAction

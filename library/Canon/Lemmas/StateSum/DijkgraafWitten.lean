/-
The state sum of graded vector spaces on a triangulation is the Dijkgraaf–Witten state sum.
-/
import Canon.FiniteGauge.StateSum
import Canon.Lemmas.GroupCohomology.ReverseInv
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.StateSum.VecG
import Canon.Lemmas.TensorCat.VecG.SemisimpleSpherical
import Canon.Lemmas.Triangulation.OrdSimplex
import Canon.Lemmas.Triangulation.PositiveOrderings
import Canon.Triangulation.FundamentalClass

/-!
# The state sum of `Vec_G^ω` is the Dijkgraaf–Witten state sum

Let `G` be a finite commutative group and `ω` a 3-cocycle of `G` with values in the circle.  The
function `(x, y, z) ↦ ω (z, y, x)⁻¹` is again a 3-cocycle, and for the category of `G`-graded
complex vector spaces twisted by it the state sum of Barrett and Westbury on an oriented
triangulation whose complex is a singular 3-manifold is the state sum of Dijkgraaf and Witten
for `ω`: a labelling of the edges by simple objects has non-zero weight exactly when it is a
flat colouring, and then a tetrahedron with vertices `0 < 1 < 2 < 3` has the weight
`ω (g₀₁, g₁₂, g₂₃) ^ ε`, with `ε` its sign.

* `TensorCat.VecG.labelModel_reverseInv_gp`, `TensorCat.VecG.labelModel_reverseInv_gn`: the
  weights of the two tetrahedra for the cocycle `groupCohomology.mulCocycles₃.reverseInv ω hω`.
* `TriangulationB.familyInvariant_single_eq_dijkgraafWitten`: the comparison of the state sums.

No declaration of this file is a notion of a source.
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex TensorCat

universe v

namespace TensorCat

namespace VecG

open groupCohomology

variable {G : Type v} [CommGroup G] [Finite G] (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω)

open Classical in
/-- The weight of the positive tetrahedron of the graded vector spaces twisted by the reversed
inverse of `ω`, with labels `a, b, c, d, e, f` on the edges `(01)`, `(02)`, `(12)`, `(23)`,
`(13)`, `(03)`: it is `ω (a, c, d)` when the labels multiply along the four triangles, and zero
otherwise. -/
theorem labelModel_reverseInv_gp (a b c d e f : G) (i0 i1 i2 i3 : Unit) :
    (labelModel ℂ (mulCocycles₃.reverseInv ω hω)).gp a b c d e f i0 i1 i2 i3 =
      if a * c = b ∧ a * e = f ∧ b * d = f ∧ c * d = e then ((ω a c d : Circle) : ℂ) else 0 := by
  rw [labelModel_gp, mulCocycles₃.coe_inv_reverseInv_apply]
  refine if_congr ?_ rfl rfl
  rw [mul_comm d b, mul_comm c a, mul_comm d c, mul_comm e a, eq_comm (a := f), eq_comm (a := b)]
  tauto

open Classical in
/-- The weight of the negative tetrahedron: `ω (a, c, d)⁻¹` when the labels multiply along the
four triangles, and zero otherwise. -/
theorem labelModel_reverseInv_gn (a b c d e f : G) (i0 i1 i2 i3 : Unit) :
    (labelModel ℂ (mulCocycles₃.reverseInv ω hω)).gn a b c d e f i0 i1 i2 i3 =
      if a * c = b ∧ a * e = f ∧ b * d = f ∧ c * d = e then (((ω a c d)⁻¹ : Circle) : ℂ)
      else 0 := by
  rw [labelModel_gn, mulCocycles₃.coe_reverseInv_apply]
  refine if_congr ?_ rfl rfl
  rw [mul_comm d b, mul_comm c a, mul_comm d c, mul_comm e a, eq_comm (a := f), eq_comm (a := e)]
  tauto

/-- The weight of a label is `1`. -/
theorem labelModel_d (k : Type*) [Field k] {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) (g : G) : (labelModel k ω).d g = 1 := by
  change StateSum.scalarTraceForm k (single k ω g) (𝟙 _) = 1
  rw [scalarTraceForm_single, mat_id]
  rfl

/-- Summing the squared dimensions of the objects `δ_g` gives the order of the group. -/
theorem categoryDim_single (k : Type*) [Field k] {G : Type v} [Group G] [Finite G]
    (ω : mulCocycles₃ G kˣ) :
    PivotalCategoryB.categoryDim k (fun g : G => single k ω g) = (Nat.card G : k) := by
  have := Fintype.ofFinite G
  unfold PivotalCategoryB.categoryDim
  rw [finsum_eq_sum_of_fintype]
  simp only [scalarDim_eq, Fintype.card_unique, Nat.cast_one, one_pow]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]

end VecG

end TensorCat

namespace TriangulationB

open groupCohomology

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {G : Type v}

/-- Two simplices have the same edge at vertices that agree. -/
theorem Simplex.edge_eq_edge {d d' : ℕ} (s : T.Simplex d) (t : T.Simplex d')
    {a b : Fin (d + 1)} {i j : Fin (d' + 1)} (hab : a < b) (hij : i < j)
    (ha : s.vertex a = t.vertex i) (hb : s.vertex b = t.vertex j) :
    s.edge a b hab = t.edge i j hij := by
  apply Subtype.ext
  change ({s.vertex a, s.vertex b} : Finset (Fin T.numVertices)) = {t.vertex i, t.vertex j}
  rw [ha, hb]

/-- The colours of the edges of a tetrahedron multiply along its four triangles. -/
def Simplex.IsFlat [Mul G] (t : T.Simplex 3) (g : T.Simplex 1 → G) : Prop :=
  g (t.edge 0 1 (by decide)) * g (t.edge 1 2 (by decide)) = g (t.edge 0 2 (by decide)) ∧
    g (t.edge 0 1 (by decide)) * g (t.edge 1 3 (by decide)) = g (t.edge 0 3 (by decide)) ∧
    g (t.edge 0 2 (by decide)) * g (t.edge 2 3 (by decide)) = g (t.edge 0 3 (by decide)) ∧
    g (t.edge 1 2 (by decide)) * g (t.edge 2 3 (by decide)) = g (t.edge 1 3 (by decide))

/-- The colours of the edges of a flat tetrahedron multiply along every triple of its vertices. -/
theorem Simplex.IsFlat.edge_mul_edge [Mul G] {t : T.Simplex 3} {g : T.Simplex 1 → G}
    (h : t.IsFlat g) (i j k : Fin 4) (hij : i < j) (hjk : j < k) :
    g (t.edge i j hij) * g (t.edge j k hjk) = g (t.edge i k (hij.trans hjk)) := by
  obtain ⟨h012, h013, h023, h123⟩ := h
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact h012
    | exact h013
    | exact h023
    | exact h123
    | exact absurd hij (by decide)
    | exact absurd hjk (by decide)

/-- On a triangulation whose complex is a singular 3-manifold, the colours of the edges multiply
along all triangles exactly when all tetrahedra are flat: every triangle lies in a
tetrahedron. -/
theorem forall_isFlat_iff [Mul G]
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (g : T.Simplex 1 → G) :
    (∀ t : T.Simplex 3, t.IsFlat g) ↔
      ∀ s : T.Simplex 2,
        g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) = g (s.edge 0 2 (by decide)) := by
  constructor
  · intro h s
    obtain ⟨a, b, -, hx⟩ := hK.exists_two_tetrahedra s.2.1 s.2.2
    obtain ⟨ha, hmem⟩ := (hx a).2 (Or.inl rfl)
    let t : T.Simplex 3 := ⟨insert a s.1, hmem, by rw [Finset.card_insert_of_notMem ha, s.2.2]⟩
    have hex : ∀ m : Fin 3, ∃ i : Fin 4, t.vertex i = s.vertex m := by
      intro m
      have hm : s.vertex m ∈ t.1 :=
        Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem s.1 s.2.2 m)
      have := (Finset.range_orderEmbOfFin t.1 t.2.2).symm ▸ (Finset.mem_coe.2 hm)
      exact this
    choose ι hι using hex
    have hmono : ∀ m m' : Fin 3, m < m' → ι m < ι m' := by
      intro m m' hmm
      have := s.vertex.strictMono hmm
      rw [← hι m, ← hι m'] at this
      exact t.vertex.lt_iff_lt.1 this
    have key := (h t).edge_mul_edge (ι 0) (ι 1) (ι 2) (hmono 0 1 (by decide))
      (hmono 1 2 (by decide))
    rw [← s.edge_eq_edge t (by decide) (hmono 0 1 (by decide)) (hι 0).symm (hι 1).symm,
      ← s.edge_eq_edge t (by decide) (hmono 1 2 (by decide)) (hι 1).symm (hι 2).symm,
      ← s.edge_eq_edge t (by decide) ((hmono 0 1 (by decide)).trans (hmono 1 2 (by decide)))
        (hι 0).symm (hι 2).symm] at key
    exact key
  · intro h t
    have key : ∀ (m : Fin 4) (i j k : Fin 4) (hij : i < j) (hjk : j < k),
        m.succAbove 0 = i → m.succAbove 1 = j → m.succAbove 2 = k →
        g (t.edge i j hij) * g (t.edge j k hjk) = g (t.edge i k (hij.trans hjk)) := by
      intro m i j k hij hjk h0 h1 h2
      have h' := h (t.face m)
      rw [(t.face m).edge_eq_edge t (by decide) hij ((t.face_vertex m 0).trans (by rw [h0]))
          ((t.face_vertex m 1).trans (by rw [h1])),
        (t.face m).edge_eq_edge t (by decide) hjk ((t.face_vertex m 1).trans (by rw [h1]))
          ((t.face_vertex m 2).trans (by rw [h2])),
        (t.face m).edge_eq_edge t (by decide) (hij.trans hjk)
          ((t.face_vertex m 0).trans (by rw [h0])) ((t.face_vertex m 2).trans (by rw [h2]))] at h'
      exact h'
    exact ⟨key 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide),
      key 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      key 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide),
      key 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

section StateSum

variable [CommGroup G] [Finite G] (ω : G → G → G → Circle) (hω : IsMulCocycle₃B ω)

open Classical in
/-- The weight of an ordered tetrahedron of the complex of an oriented triangulation, for the
graded vector spaces twisted by the reversed inverse of `ω` and a labelling of the edges by
elements of the group: `ω (g₀₁, g₁₂, g₂₃) ^ ε` if the tetrahedron is flat, with `ε` its sign,
and zero otherwise. -/
theorem tetScalar_labelModel_reverseInv (o : T.Orientation 3) (g : T.Simplex 1 → G)
    (s : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → Unit)
    (σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    StateSum.tetScalar (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).gp
        (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).gn o.positiveOrderings
        (fun e => g (T.ordEdgeEquiv e)) s σ =
      if (T.ordTetrahedronEquiv σ).IsFlat g then
        ((ω (g ((T.ordTetrahedronEquiv σ).edge 0 1 (by decide)))
            (g ((T.ordTetrahedronEquiv σ).edge 1 2 (by decide)))
            (g ((T.ordTetrahedronEquiv σ).edge 2 3 (by decide))) ^
          ((o.sign (T.ordTetrahedronEquiv σ) : ℤˣ) : ℤ) : Circle) : ℂ)
      else 0 := by
  have e01 := T.edge_ordTetrahedronEquiv σ 0 1 (by decide) σ.face3.edge2 rfl
  have e02 := T.edge_ordTetrahedronEquiv σ 0 2 (by decide) σ.face3.edge1 rfl
  have e12 := T.edge_ordTetrahedronEquiv σ 1 2 (by decide) σ.face3.edge0 rfl
  have e23 := T.edge_ordTetrahedronEquiv σ 2 3 (by decide) σ.face0.edge0 rfl
  have e13 := T.edge_ordTetrahedronEquiv σ 1 3 (by decide) σ.face0.edge1 rfl
  have e03 := T.edge_ordTetrahedronEquiv σ 0 3 (by decide) σ.face1.edge1 rfl
  have hpos : σ.toFun ∈ o.positiveOrderings ↔ o.sign (T.ordTetrahedronEquiv σ) = 1 := by
    have h := o.vertex_comp_mem_positiveOrderings_iff (T.ordTetrahedronEquiv σ) 1
    rw [Equiv.Perm.sign_one] at h
    rw [← T.coe_vertex_ordTetrahedronEquiv σ]
    exact h.trans eq_comm
  unfold StateSum.tetScalar Simplex.IsFlat
  simp only []
  rw [← e01, ← e02, ← e12, ← e23, ← e13, ← e03]
  by_cases hp : σ.toFun ∈ o.positiveOrderings
  · rw [if_pos hp, VecG.labelModel_reverseInv_gp, hpos.1 hp, Units.val_one, zpow_one]
  · have hneg : o.sign (T.ordTetrahedronEquiv σ) = -1 :=
      (Int.units_eq_one_or _).resolve_left fun h => hp (hpos.2 h)
    rw [if_neg hp, VecG.labelModel_reverseInv_gn, hneg, Units.val_neg, Units.val_one,
      zpow_neg_one]

open Classical in
/-- **The state sum of the weights of the twisted graded vector spaces is the sum over the flat
colourings** of the products of the values `ω (g₀₁, g₁₂, g₂₃) ^ ε` of the tetrahedra, on an
oriented triangulation whose complex is a singular 3-manifold. -/
theorem combSum_labelModel_reverseInv
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (o : T.Orientation 3) :
    (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).combSum
        T.complex.toPreAbstractSimplicialComplex o.positiveOrderings =
      ∑ᶠ g : T.FlatColouring G,
        ((∏ᶠ t : T.Simplex 3,
          ω (g (t.edge 0 1 (by decide))) (g (t.edge 1 2 (by decide)))
            (g (t.edge 2 3 (by decide))) ^ ((o.sign t : ℤˣ) : ℤ) : Circle) : ℂ) := by
  have hterm : ∀ g : T.Simplex 1 → G,
      (∑ᶠ s : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → Unit,
          ∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
            StateSum.tetScalar (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).gp
              (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).gn o.positiveOrderings
              (fun e => g (T.ordEdgeEquiv e)) s σ) *
        ∏ᶠ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
          (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).d (g (T.ordEdgeEquiv e)) =
      if ∀ s : T.Simplex 2, g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) =
          g (s.edge 0 2 (by decide)) then
        ((∏ᶠ t : T.Simplex 3,
          ω (g (t.edge 0 1 (by decide))) (g (t.edge 1 2 (by decide)))
            (g (t.edge 2 3 (by decide))) ^ ((o.sign t : ℤˣ) : ℤ) : Circle) : ℂ)
      else 0 := by
    intro g
    have hd : ∏ᶠ e : T.complex.toPreAbstractSimplicialComplex.OrdEdge,
        (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).d (g (T.ordEdgeEquiv e)) = 1 :=
      finprod_eq_one_of_forall_eq_one fun e => VecG.labelModel_d ℂ _ _
    rw [hd, mul_one, finsum_unique]
    have hprod : ∏ᶠ σ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
        StateSum.tetScalar (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).gp
          (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).gn o.positiveOrderings
          (fun e => g (T.ordEdgeEquiv e)) default σ =
        ∏ᶠ t : T.Simplex 3, if t.IsFlat g then
          ((ω (g (t.edge 0 1 (by decide))) (g (t.edge 1 2 (by decide)))
            (g (t.edge 2 3 (by decide))) ^ ((o.sign t : ℤˣ) : ℤ) : Circle) : ℂ) else 0 := by
      rw [← finprod_comp_equiv T.ordTetrahedronEquiv]
      exact finprod_congr fun σ => tetScalar_labelModel_reverseInv ω hω o g default σ
    have hflat : (∀ t ∈ (Finset.univ : Finset (T.Simplex 3)), t.IsFlat g) ↔
        ∀ s : T.Simplex 2, g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) =
          g (s.edge 0 2 (by decide)) := by
      rw [← forall_isFlat_iff hK g]
      exact ⟨fun h t => h t (Finset.mem_univ t), fun h t _ => h t⟩
    rw [hprod, finprod_eq_prod_of_fintype, Finset.prod_ite_zero]
    by_cases h : ∀ s : T.Simplex 2, g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) =
        g (s.edge 0 2 (by decide))
    · rw [if_pos h, if_pos (hflat.2 h), finprod_eq_prod_of_fintype]
      exact (map_prod Circle.coeHom (fun t : T.Simplex 3 =>
        ω (g (t.edge 0 1 (by decide))) (g (t.edge 1 2 (by decide)))
          (g (t.edge 2 3 (by decide))) ^ ((o.sign t : ℤˣ) : ℤ)) Finset.univ).symm
    · rw [if_neg h, if_neg (mt hflat.1 h)]
  unfold StateSum.LabelModel.combSum StateSum.combSum
  rw [← finsum_comp_equiv (T.ordEdgeEquiv.arrowCongr (Equiv.refl G)).symm]
  refine (finsum_congr fun g => hterm g).trans ?_
  exact ((finsum_subtype_eq_finsum_cond (f := fun g : T.Simplex 1 → G =>
    ((∏ᶠ t : T.Simplex 3,
          ω (g (t.edge 0 1 (by decide))) (g (t.edge 1 2 (by decide)))
            (g (t.edge 2 3 (by decide))) ^ ((o.sign t : ℤˣ) : ℤ) : Circle) : ℂ))
    (fun g : T.Simplex 1 → G => ∀ s : T.Simplex 2,
      g (s.edge 0 1 (by decide)) * g (s.edge 1 2 (by decide)) =
        g (s.edge 0 2 (by decide)))).trans (finsum_congr fun g => finsum_eq_if)).symm

/-- The complex of a triangulation has the vertices of the triangulation. -/
theorem ncard_vertices_complex (T : TriangulationB X) :
    T.complex.toPreAbstractSimplicialComplex.vertices.ncard = T.numVertices := by
  have h : T.complex.toPreAbstractSimplicialComplex.vertices = Set.univ :=
    Set.eq_univ_of_forall fun v => T.singleton_mem v
  rw [h, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The state sum of the twisted graded vector spaces is the Dijkgraaf–Witten state sum.**
Let `G` be a finite commutative group and `ω` a 3-cocycle of `G` with values in the circle.  On
an oriented triangulation whose complex is a singular 3-manifold, the state sum of Barrett and
Westbury for the `G`-graded complex vector spaces twisted by the cocycle
`(x, y, z) ↦ ω (z, y, x)⁻¹`, computed with the family of the simple objects `δ_g`, is the
Dijkgraaf–Witten state sum of `ω`. -/
theorem familyInvariant_single_eq_dijkgraafWitten
    (hK : T.complex.toPreAbstractSimplicialComplex.IsSingularManifold) (o : T.Orientation 3) :
    haveI : ∀ X Y : VecG ℂ (mulCocycles₃.reverseInv ω hω), Module.Finite ℂ (X ⟶ Y) :=
      VecG.finite_hom
    StateSum.familyInvariant ℂ (fun g : G => VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g)
        T.complex.toPreAbstractSimplicialComplex o.positiveOrderings =
      T.dijkgraafWitten o ω := by
  have : ∀ X Y : VecG ℂ (mulCocycles₃.reverseInv ω hω), Module.Finite ℂ (X ⟶ Y) :=
    VecG.finite_hom
  rw [StateSum.familyInvariant_eq_combSum ℂ
    (fun g : G => VecG.single ℂ (mulCocycles₃.reverseInv ω hω) g)
    (fun a b c _ => VecG.splitHom a b c) (fun a b c _ => VecG.fuseHom a b c)
    VecG.isDualPair_splitHom_fuseHom VecG.unit_end hK (o.isOrientation_positiveOrderings hK)]
  change _ * (VecG.labelModel ℂ (mulCocycles₃.reverseInv ω hω)).combSum _ _ = _
  rw [combSum_labelModel_reverseInv ω hω hK o, TriangulationB.dijkgraafWitten,
    ncard_vertices_complex, VecG.categoryDim_single]

end StateSum

end TriangulationB

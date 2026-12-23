/-
Models of the small vertices of an action on a tree.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallModels
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.SmallStandard
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Refuter.VertexModel

/-!
# Models of small vertices

Let all neighbours of a vertex be translates of one neighbour by the stabiliser, with the
stabiliser of that edge marked.  When the stabiliser is a Klein vertex, a mirrored cusp or a
Moebius vertex over it, the listed presentation of that kind gives a model of the vertex with one
glued end and no fibre, and the model is a standard small vertex.

## Main definitions

* `LowDimensionalTopology.Refuter.VertexModel.ofEnd`: the model with one glued end.

## Main results

* `LowDimensionalTopology.Refuter.exists_vertexModel_klein`, `LowDimensionalTopology.Refuter.exists_vertexModel_cusp`,
  `LowDimensionalTopology.Refuter.exists_vertexModel_moebius`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Fibred LowDimensionalTopology.Splitting MulAction DihedralGroup

noncomputable section

namespace LowDimensionalTopology.Refuter

variable {O : Type} [Group O] {X : Type} [MulAction O X] {T : SimpleGraph X}
  {χ : O →* Multiplicative (ZMod 2)} {s a : X}

/-- The end marks the stabiliser of the edge to a neighbour that the stabiliser of the vertex
carries to every other. -/
structure IsEdgeMark (T : SimpleGraph X) (m : MarkedEnd (stabilizer O s)) (a : X) : Prop where
  /-- The marking is injective. -/
  injective : m.Injective
  /-- The neighbour. -/
  adj : T.Adj s a
  /-- Its group fixes the neighbour. -/
  range_iff : ∀ g, g ∈ m.range ↔ (g : O) • a = a
  /-- Every neighbour is a translate. -/
  cover : ∀ y, T.Adj s y → ∃ g : stabilizer O s, (g : O) • a = y

/-- **The model with one glued end**, without fibre. -/
def VertexModel.ofEnd {P : Presentation} (φ : listedGroup P ≃* stabilizer O s)
    (mk : MarkedEnd (listedGroup P)) (refl : List (listedGroup P))
    (h : IsEdgeMark T (mk.map φ.toMonoidHom) a) : VertexModel T χ s where
  presentation := P
  equiv := φ
  vertex :=
    { parity := χ.comp ((stabilizer O s).subtype.comp φ.toMonoidHom)
      mark := fun _ => mk
      ends := [0]
      mirror := fun j => refl.getD j 1
      mirrors := List.range refl.length
      fibre := 1 }
  glued := [0]
  edge _ := a
  glued_subset _ he := he
  nodup := List.nodup_singleton 0
  parity_eq _ := rfl
  injective _ _ := by
    have hinj := h.injective
    rcases mk with m | m <;> exact fun x y hxy => hinj (congrArg φ hxy)
  adj _ _ := h.adj
  range_iff _ _ g := by
    rw [← h.range_iff (φ g), MarkedEnd.range_map]
    exact ⟨fun hg => ⟨g, hg, rfl⟩, fun ⟨z, hz, e⟩ => φ.injective e ▸ hz⟩
  orbit_inj e he e' he' _ _ := (List.mem_singleton.1 he).trans (List.mem_singleton.1 he').symm
  orbit_cover y hy := by
    obtain ⟨g, hg⟩ := h.cover y hy
    exact ⟨0, List.mem_singleton_self 0, φ.symm g, by rw [φ.apply_symm_apply]; exact hg⟩
  fibre_coord hf := absurd rfl hf

/-- **A Klein vertex of even elements has a model**, and outside elements negate the first
coordinate of its end. -/
theorem exists_vertexModel_klein {m : TorusEnd →* stabilizer O s} {x t : stabilizer O s}
    (h : IsEdgeMark T (.inl m) a) (hK : IsKleinVertex m.range x t) (hx : m firstVec = x)
    (ht : m secondVec = t * t) (hχ : ∀ g ∈ stabilizer O s, χ g = 1) :
    ∃ M : VertexModel T χ s, M.presentation = kleinPresentation ∧ M.vertex.ends = [0] ∧
      M.glued = [0] ∧ M.edge 0 = a ∧ M.vertex.fibre = 1 ∧ M.vertex.mirrors = [] ∧
      (M.vertex.mark 0).map M.equiv.toMonoidHom = .inl m ∧
      (∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small) ∧
      ∀ e ∈ M.vertex.ends, ∀ g, g ∉ (M.vertex.mark e).range → ∀ i j,
        g * coordVal (M.vertex.mark e) (i, j) * g⁻¹ = coordVal (M.vertex.mark e) (-i, j) := by
  obtain ⟨ι, hι0, hι1, hι⟩ := exists_isKleinVertex_listed
  obtain ⟨φ, -, hφ⟩ := hι.exists_equiv_torusMap hι0 hι1 hK hx ht 1 1
  obtain ⟨h0, h1⟩ := torusMap_diagonal 1 1
  have hcomp : φ.toMonoidHom.comp ι = m := torusEnd_hom_ext
    ((DFunLike.congr_fun hφ _).trans (congrArg m (h0.trans (zpow_one _))))
    ((DFunLike.congr_fun hφ _).trans (congrArg m (h1.trans (zpow_one _))))
  -- the first coordinate is the exponent of the inverted element
  have hval : ∀ k l : ℤ, ι (Multiplicative.ofAdd ![k, l]) =
      listedVal kleinPresentation [(0, true)] ^ k *
        (listedVal kleinPresentation [(1, true)] * listedVal kleinPresentation [(1, true)]) ^ l :=
    fun k l => by
      rw [← hι1, ← hι0, ← map_zpow ι, ← map_zpow ι, ← map_mul ι]
      refine congrArg ι ((Fibred.torusEnd_eq _).trans ?_)
      simp
  have hneg : ∀ g, g ∉ ι.range → ∀ i j : ℤ, g * ι (Multiplicative.ofAdd ![i, j]) * g⁻¹ =
      ι (Multiplicative.ofAdd ![-i, j]) := fun g hg i j => by
    obtain ⟨y, hy⟩ := mul_inv_mem_of_index_two hι.index_eq hι.not_mem hg
    obtain rfl : g = ι y * listedVal kleinPresentation [(1, true)] := by
      rw [hy, inv_mul_cancel_right]
    have e := hι.conj_apply i j
    rw [← hval, ← hval] at e
    calc ι y * listedVal kleinPresentation [(1, true)] * ι (Multiplicative.ofAdd ![i, j]) *
          (ι y * listedVal kleinPresentation [(1, true)])⁻¹
        = ι y * (listedVal kleinPresentation [(1, true)] * ι (Multiplicative.ofAdd ![i, j]) *
            (listedVal kleinPresentation [(1, true)])⁻¹) * (ι y)⁻¹ := by group
      _ = ι (Multiplicative.ofAdd ![-i, j]) := by
        rw [e, ← map_inv, ← map_mul, ← map_mul, mul_comm y, mul_inv_cancel_right]
  refine ⟨.ofEnd φ (.inl ι) [] (show IsEdgeMark T (.inl (φ.toMonoidHom.comp ι)) a by rwa [hcomp]),
    rfl, rfl, rfl, rfl, rfl, rfl, congrArg Sum.inl hcomp, fun small hs => ?_,
    fun _ _ g hg => hneg g hg⟩
  exact isStandardVertex_klein hι hι0 hι1 hs rfl rfl rfl fun g => hχ _ (φ g).2

/-- **A mirrored cusp whose edge group is its even part has a model.** -/
theorem exists_vertexModel_cusp {m : TorusEnd →* stabilizer O s} {r : stabilizer O s}
    (h : IsEdgeMark T (.inl m) a) (hC : IsMirroredCusp m.range r)
    (hχ : ∀ g : stabilizer O s, χ g = 1 ↔ g ∈ m.range) :
    ∃ M : VertexModel T χ s, M.presentation = cuspPresentation ∧ M.vertex.ends = [0] ∧
      M.glued = [0] ∧ M.edge 0 = a ∧ M.vertex.fibre = 1 ∧ M.vertex.mirrors = [0] ∧
      M.equiv (M.vertex.mirror 0) = r ∧ (M.vertex.mark 0).map M.equiv.toMonoidHom = .inl m ∧
      ∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small := by
  obtain ⟨ι, -, -, hinj, hι⟩ := exists_isMirroredCusp_listed
  obtain ⟨φ, hr, hφ⟩ := hι.exists_equiv_torusMap hinj hC h.injective
    (M := 1) (by simp)
  rw [torusMap_one, MonoidHom.comp_id] at hφ
  have hmem : ∀ g, φ g ∈ m.range ↔ g ∈ ι.range := fun g => by
    rw [← hφ, MonoidHom.range_comp]
    exact ⟨fun ⟨z, hz, e⟩ => φ.injective e ▸ hz, fun hg => ⟨g, hg, rfl⟩⟩
  refine ⟨.ofEnd φ (.inl ι) [listedVal cuspPresentation [(2, true)]]
      (show IsEdgeMark T (.inl (φ.toMonoidHom.comp ι)) a by rwa [hφ]),
    rfl, rfl, rfl, rfl, rfl, rfl, hr, congrArg Sum.inl hφ, fun small hs => ?_⟩
  exact isStandardVertex_cusp hι hinj hs rfl rfl rfl fun g => (hχ (φ g)).trans (hmem g)

/-- **A Moebius vertex with odd reflections has a model.** -/
theorem exists_vertexModel_moebius {m : AnnulusEnd →* stabilizer O s} {t : stabilizer O s}
    (h : IsEdgeMark T (.inr m) a) (hM : IsMoebiusVertex m t)
    (hχ : ∀ i, χ (m (1, sr i) : O) ≠ 1) :
    ∃ M : VertexModel T χ s, M.presentation = moebiusPresentation ∧ M.vertex.ends = [0] ∧
      M.glued = [0] ∧ M.edge 0 = a ∧ M.vertex.fibre = 1 ∧ M.vertex.mirrors = [0] ∧
      M.equiv (M.vertex.mirror 0) = m (1, sr 0) ∧
      (M.vertex.mark 0).map M.equiv.toMonoidHom = .inr m ∧
      ∀ small : Prop, small → IsStandardVertex { M.vertex with ends := M.glued } small := by
  obtain ⟨ι, -, -, -, hι⟩ := exists_isMoebiusVertex_listed
  obtain ⟨φ, -, hφ, -⟩ := hι.exists_equiv_annulusMap hM 1 1
  rw [annulusMap_one, MonoidHom.comp_id] at hφ
  refine ⟨.ofEnd φ (.inr ι) [ι (1, sr 0)]
      (show IsEdgeMark T (.inr (φ.toMonoidHom.comp ι)) a by rwa [hφ]),
    rfl, rfl, rfl, rfl, rfl, rfl, DFunLike.congr_fun hφ _, congrArg Sum.inr hφ,
    fun small hs => ?_⟩
  refine isStandardVertex_moebius hι hs rfl rfl rfl fun i => ?_
  have e : φ (ι (1, sr i)) = m (1, sr i) := DFunLike.congr_fun hφ _
  show χ (φ (ι (1, sr i)) : O) ≠ 1
  rw [e]
  exact hχ i

end LowDimensionalTopology.Refuter

end

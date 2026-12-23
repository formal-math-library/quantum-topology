/-
A vertex with straight legs as a coloured graph with a boundary value.
-/
import Canon.Lemmas.Links3.StringNet.PlaneAtlas
import Canon.Lemmas.Links3.StringNet.Spider
import Canon.Published3.StringNet.NetGraph

/-!
# A vertex with straight legs as a coloured graph

The vertex with legs of given colours is a coloured graph in the open unit square.
-/

open CategoryTheory MonoidalCategory Set BordismPresentation.StringNet

universe v u

noncomputable section

namespace Published3.Spider

variable {C : Type u} {n : ℕ}

/-- The orientation of the plane by its identity chart. -/
def planeAtlas : OrientedAtlas ℂ :=
  ⟨_, PlaneAtlas.isOriented⟩

theorem mem_interior (z : ℂ) : z ∈ planeAtlas.interior :=
  mem_iUnion₂.2 ⟨_, rfl, mem_univ z⟩

/-- An affine map that carries the square into `U` is a disc of `U`. -/
theorem isNetDisc_affine {c : ℂ} (hc : c ≠ 0) (d : ℂ) {U : Set ℂ}
    (hU : MapsTo (fun z => c * z + d) unitSquare U) :
    IsNetDisc planeAtlas U fun z => c * z + d where
  isEmbedding := (((Homeomorph.mulLeft₀ c hc).trans (Homeomorph.addRight d)).isEmbedding).comp
    Topology.IsEmbedding.subtypeVal
  mapsTo := hU
  positive z _ := PlaneAtlas.isOrientationPreservingAt hc d z

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The vertex with straight legs as a coloured graph. -/
def graph (X : Fin n → C) (c : 𝟙_ C ⟶ lineObj ((halfEdges n).map fun a => (X a.1, a.2))) :
    NetGraph planeAtlas openUnitSquare (value X) where
  toGraphData := data X c
  vertex_injective _ _ _ := Subsingleton.elim (α := Fin 1) _ _
  continuousOn_edge i := Continuous.continuousOn (by
    change Continuous (leg n (i : Fin n))
    unfold leg
    fun_prop)
  edge_zero i := by simp [data, leg]
  edge_one i := Or.inr ⟨mem_value.2 ⟨i, by simp [data, leg]⟩, rfl⟩
  edge_injOn i := (leg_injective n (i : Fin n)).injOn
  edge_mem i t ht := by
    have h := leg_mem (n := n) i ⟨ht.1.le, ht.2⟩
    refine ⟨⟨h, mem_interior _⟩, ?_⟩
    rintro (⟨v, hv⟩ | hb)
    · have : leg n (i : Fin n) 0 = leg n (i : Fin n) t := by simpa [leg, data] using hv
      exact ht.1.ne (leg_injective _ _ this)
    · exact notMem_openUnitSquare hb h
  edge_disjoint i j hij t ht s _ := leg_ne hij ht.1.ne'
  existsUnique_leg b hb := by
    obtain ⟨i, rfl⟩ := mem_value.1 hb
    exact ⟨i, by simp [data, leg], fun j hj => foot_injective (by simpa [data, leg] using hj)⟩
  colour_leg i b hb := by
    obtain ⟨b, h⟩ := b
    obtain rfl : foot n (i : Fin n) = b := by simpa [data, leg] using hb
    exact (colour_value X i h).symm
  nodup_halfEdges _ := (List.nodup_finRange n).map fun _ _ h => congrArg Prod.fst h
  mem_halfEdges v a := by
    obtain ⟨i, b⟩ := a
    cases b
    · exact iff_of_false (fun h => nomatch (mem_halfEdges (n := n)).1 h) (leg_one_ne (i : Fin n))
    · exact iff_of_true ((mem_halfEdges (n := n)).2 rfl) (Subsingleton.elim (α := Fin 1) _ _)
  star v := by
    obtain rfl : v = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨shrink, isNetDisc_affine (by norm_num) _ fun z hz =>
      ⟨shrink_mem hz, fun h => notMem_openUnitSquare h (shrink_mem hz)⟩, isStar_shrink X c⟩

end Published3.Spider

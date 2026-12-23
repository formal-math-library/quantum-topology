/-
Classes of coloured graphs with a boundary value.
-/
import Canon.Lemmas.Links3.StringNet.Recolour
import Canon.Published3.StringNet.BoundaryNetSpace

/-!
# Classes of coloured graphs with a boundary value

The class of a coloured graph in the string-net space is linear in the colour of each vertex, and
isotopic graphs have one class.
-/

open CategoryTheory MonoidalCategory Set BordismPresentation BordismPresentation.StringNet

universe w s v u

noncomputable section

namespace Published3.NetClass

section Star

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- Legs with the colours `L` that end at evenly spaced points of the bottom side. -/
def bottomLegs (L : List (C × Bool)) : List (Leg C) :=
  L.mapIdx fun i a => ⟨⟨(i + 1) / (L.length + 1), 0⟩, a⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
theorem map_colour_bottomLegs (L : List (C × Bool)) : (bottomLegs L).map Leg.colour = L :=
  List.ext_getElem (by simp [bottomLegs]) fun i h h' => by simp [bottomLegs]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] in
theorem map_point_bottomLegs (L : List (C × Bool)) : (bottomLegs L).map Leg.point =
    (List.range L.length).map fun i : ℕ => ⟨(i + 1) / (L.length + 1), 0⟩ :=
  List.ext_getElem (by simp [bottomLegs]) fun i h h' => by simp [bottomLegs]

/-- **The value of a single vertex** with straight legs to the bottom side is its colour. -/
theorem hasValue_of_isStar {G : GraphData C S} {h : ℂ → S} {v : Fin G.numVertices} {m : ℂ}
    (hs : G.IsStar h unitSquare v m ((List.range (G.halfEdges v).length).map fun i : ℕ =>
      ⟨(i + 1) / ((G.halfEdges v).length + 1), 0⟩)) :
    HasValue G h unitSquare (bottomLegs (G.ends v))
      (G.vertexColour v ≫ castLine (map_colour_bottomLegs _).symm) :=
  .vertex v m _ (by rw [map_point_bottomLegs]; simpa using hs)

end Star

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] {o : OrientedAtlas S} {U : Set S} {V : BoundaryValue S C}

/-- A null graph vanishes in the string-net space. -/
theorem mkQ_eq_zero {c : NetGraph o U V →₀ k} (h : IsNullNet k o U V c) :
    (netRelations k o U V).mkQ (Finsupp.lmapDomain k k (Quot.mk _) c) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem (Submodule.subset_span h))

/-- The combination of classes of a null graph is zero. -/
theorem sum_smul_mk {n : ℕ} {x : Fin n → k} {G : Fin n → NetGraph o U V}
    (h : IsNullNet k o U V (∑ i, Finsupp.single (G i) (x i))) :
    ∑ i, x i • BoundaryNetSpace.mk k (G i) = 0 := by
  have h1 := mkQ_eq_zero h
  rw [map_sum, map_sum] at h1
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h1
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, ← Finsupp.smul_single_one, map_smul]
  rfl

/-- **The class is linear in the colour of a vertex.** -/
theorem sum_smul_recolour (G : NetGraph o U V) (v : Fin G.numVertices) {n : ℕ} (x : Fin n → k)
    (a : Fin n → (𝟙_ C ⟶ lineObj (G.ends v))) (h0 : ∑ i, x i • a i = 0) :
    ∑ i, x i • BoundaryNetSpace.mk k (NetRecolour.recolour G v (a i)) = 0 := by
  obtain ⟨h, hd, hs⟩ := G.star v
  refine sum_smul_mk ⟨n, x, fun i => NetRecolour.recolour G v (a i), bottomLegs (G.ends v), h,
    fun i => a i ≫ castLine (map_colour_bottomLegs _).symm, hd, fun i => ?_,
    fun i j => NetRecolour.agreeOutside_recolour _ v _ _
      (.inl ⟨_, interior_subset hs.1, hs.2.2.2.1.symm⟩), ?_, rfl⟩
  · have := hasValue_of_isStar (G := StringNets.recolour G.toGraphData v (a i)) hs
    rwa [show (StringNets.recolour G.toGraphData v (a i)).vertexColour v = a i from
      Function.update_self _ _ _] at this
  · simp_rw [← Linear.smul_comp, ← Preadditive.sum_comp, h0, Limits.zero_comp]

/-- **Isotopic graphs have one class.** -/
theorem mk_eq_of_isIsotopic {G G' : NetGraph o U V} (h : G.IsIsotopic G') :
    BoundaryNetSpace.mk k G = BoundaryNetSpace.mk k G' :=
  congrArg (fun g => Submodule.Quotient.mk (Finsupp.single g 1)) (Quot.sound h)

/-- The inclusion of a surface on the class of a graph. -/
theorem inclusion_mk {U' : Set S} (hU : U ⊆ U') (G : NetGraph o U V) :
    BoundaryNetSpace.inclusion k o V hU (.mk k G) = .mk k (G.ofSubset hU) := by
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

end Published3.NetClass

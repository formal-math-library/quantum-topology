/-
String nets with a boundary value, coloured by scalars.
-/
import Canon.Lemmas.Links3.StringNet.ScalarLines
import Canon.Published3.StringNet.BoundaryNetSpace

/-!
# String nets coloured by scalars

In the category of scalars the product of the scalars at all vertices is a linear functional on the
string-net space of every surface with every boundary value.
-/

open CategoryTheory MonoidalCategory Set TensorCat BordismPresentation.StringNet

universe w s

noncomputable section

namespace Published3.NetScalars

variable {k : Type w} [Field k] {S : Type s} [TopologicalSpace S] {o : OrientedAtlas S} {U : Set S}
  {V : BoundaryValue S (PointedSkel k PUnit.{1})}

/-- Graphs that agree outside a set have the same product there. -/
theorem product_compl_eq {G G' : NetGraph o U V} {K : Set S}
    (h : G.AgreeOutside G'.toGraphData K) :
    ScalarLines.product G.toGraphData Kᶜ = ScalarLines.product G'.toGraphData Kᶜ := by
  choose f hf he hc using h.1.2
  choose g hg he' hc' using h.2.2
  rw [ScalarLines.product, ScalarLines.product, finprod_mem_eq_finite_toFinset_prod _ (toFinite _),
    finprod_mem_eq_finite_toFinset_prod _ (toFinite _)]
  refine Finset.prod_bij' (fun v hv => f v ((toFinite _).mem_toFinset.1 hv))
    (fun v hv => g v ((toFinite _).mem_toFinset.1 hv)) (fun v hv => ?_) (fun v hv => ?_)
    (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
  · simpa [hf] using hv
  · simpa [hg] using hv
  · exact G.vertex_injective ((hg _ _).trans (hf _ _))
  · exact G'.vertex_injective ((hf _ _).trans (hg _ _))
  · simpa using congrArg Subtype.val (hc v ((toFinite _).mem_toFinset.1 hv)).1

omit [TopologicalSpace S] in
/-- The product of all the scalars, in a set and outside it. -/
theorem prod_eq (G : GraphData (PointedSkel k PUnit.{1}) S) (K : Set S) :
    ∏ v, (G.vertexColour v).1 = ScalarLines.product G K * ScalarLines.product G Kᶜ := by
  rw [ScalarLines.product, ScalarLines.product,
    ← finprod_mem_union (disjoint_compl_right.preimage _) (toFinite _) (toFinite _),
    ← preimage_union, union_compl_self, preimage_univ, finprod_mem_univ, finprod_eq_prod_of_fintype]

/-- Graphs that coincide have the same product. -/
theorem prod_congr {G G' : NetGraph o U V} (h : G.AgreeOutside G'.toGraphData ∅) :
    ∏ v, (G.vertexColour v).1 = ∏ v, (G'.vertexColour v).1 := by
  simpa [ScalarLines.product, finprod_eq_prod_of_fintype] using product_compl_eq h

/-- Isotopic graphs have the same product. -/
theorem prod_eq_of_isIsotopic {G G' : NetGraph o U V} (h : G.IsIsotopic G') :
    ∏ v, (G.vertexColour v).1 = ∏ v, (G'.vertexColour v).1 := by
  obtain ⟨D, p, γ, H, -, -, hH, h0, h1⟩ := h
  rw [← prod_congr h0, ← prod_congr h1, hH 0 (left_mem_Icc.2 zero_le_one),
    hH 1 (right_mem_Icc.2 zero_le_one)]

variable (k o U V) in
/-- The functional on combinations of isotopy classes: the product of all the scalars. -/
def totalProduct : (NetGraph.IsotopyClass o U V →₀ k) →ₗ[k] k :=
  Finsupp.linearCombination k
    (Quot.lift (fun G => ∏ v, (G.vertexColour v).1) fun _ _ => prod_eq_of_isIsotopic)

variable [PivotalCategoryB (PointedSkel k PUnit.{1})]

/-- The product of all the scalars kills the relations. -/
theorem netRelations_le_ker : netRelations k o U V ≤ LinearMap.ker (totalProduct k o U V) := by
  rw [netRelations, Submodule.map_span_le]
  rintro _ ⟨n, x, G, L, h, y, hd, hy, ha, hv, rfl⟩
  rw [LinearMap.mem_ker, map_sum, map_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  let i₀ : Fin n := ⟨0, hn⟩
  have hsum : ∑ i, x i * (y i).1 = 0 := by
    let val : (𝟙_ (PointedSkel k PUnit.{1}) ⟶ legsObj L) →+ k :=
      { toFun := fun f => f.1, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have := congrArg val hv
    rw [map_sum, map_zero] at this
    exact this
  calc ∑ i, totalProduct k o U V (Finsupp.lmapDomain k k (Quot.mk _) (Finsupp.single (G i) (x i)))
      = ∑ i, x i * (y i).1 * ScalarLines.product (G i₀).toGraphData (h '' unitSquare)ᶜ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, totalProduct,
          Finsupp.linearCombination_single, smul_eq_mul]
        change x i * ∏ v, ((G i).vertexColour v).1 = _
        rw [prod_eq _ (h '' unitSquare), ← (ScalarLines.hasValue_val (injOn_iff_injective.2
          hd.isEmbedding.injective) (hy i) subset_rfl).1, product_compl_eq (ha i i₀), mul_assoc]
    _ = 0 := by rw [← Finset.sum_mul, hsum, zero_mul]

variable (k o U V) in
/-- The product of all the scalars as a functional on the string-net space. -/
def productMap : BoundaryNetSpace k o U V →ₗ[k] k :=
  (netRelations k o U V).liftQ (totalProduct k o U V) netRelations_le_ker

/-- The functional on the class of a graph. -/
theorem productMap_mk (G : NetGraph o U V) :
    productMap k o U V (.mk k G) = ∏ v, (G.vertexColour v).1 := by
  simp [productMap, totalProduct, BoundaryNetSpace.mk]

end Published3.NetScalars

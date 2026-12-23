import Canon.Lemmas.StringNet.DualGraphMap
import Canon.Lemmas.StringNet.LoopCompose
import Canon.Lemmas.StringNet.PointedSkelClass
import Canon.Lemmas.StringNet.Walk

/-!
# The weighted map from the state space to string nets

Properties of `StringNet.weightedDualGraphMap`, the map from the state space of a cell
decomposition to the string-net space of the surface without the vertices with any weights
`r i` of the classes of simple objects.

## Main results

* `StringNet.weightedDualGraphMap_labelIncl_labelTprod_of_iso`: graphs coloured by objects
  isomorphic to the representatives of the labels.
* `StringNet.exists_weightedDualGraphMap_eq_comp_of_sq_eq`: weights with the same squares give
  maps that differ by signs on the summands of the state space.
* `StringNet.pointedWeight_weightedDualGraphMap`: the weight of the image of a tensor product
  of vertex colours in the skeletal pointed category of a group.
* `StringNet.weightedDualGraphMap_bijective_pointedSkel`: in that category the map is
  bijective when no weight vanishes.
-/

namespace StringNet

universe w v u t

open CategoryTheory MonoidalCategory TensorCat CombinatorialMapB Autonomous
open scoped TensorProduct DirectSum

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- The choice of the representatives of the classes of simple objects is harmless: the class
of the dual graph with any objects `X e` isomorphic to the representatives of the labels `l e`
on its strands, times the product of the numbers `r (l e)`, is the image under the weighted map
of the tensor product of its vertex colours, carried to the representatives by the
isomorphisms. -/
theorem weightedDualGraphMap_labelIncl_labelTprod_of_iso (r : SimpleClass C → k)
    (l : E → SimpleClass C) (X : E → C) (g : ∀ e, X e ≅ (l e).out)
    (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f) :
    weightedDualGraphMap k M o base r (labelIncl k C M o base l (labelTprod k M o base l fun f =>
        ψ f ≫ listMap (fun d => signedHom (o.1 d) (g (M.edge d))) (walk M (base f)))) =
      (∏ᶠ e, r (l e)) • mk k M o base X ψ := by
  rw [weightedDualGraphMap_labelIncl_labelTprod, ← mk_comp_signedHom o base g ψ]

/-- The choice of the square roots is harmless: for two choices `r` and `r'` of non-zero
numbers with the same squares, the weighted maps differ by an automorphism of the state space that
multiplies the summand of every labelling by a sign. -/
theorem exists_weightedDualGraphMap_eq_comp_of_sq_eq (r r' : SimpleClass C → k) (hr : ∀ a, r a ≠ 0)
    (h : ∀ a, r' a ^ 2 = r a ^ 2) :
    ∃ T : labelSumSpace k C M o base ≃ₗ[k] labelSumSpace k C M o base,
      (∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
        T (labelIncl k C M o base l x) = labelIncl k C M o base l x ∨
          T (labelIncl k C M o base l x) = -labelIncl k C M o base l x) ∧
      weightedDualGraphMap k M o base r' = weightedDualGraphMap k M o base r ∘ₗ T := by
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have := Fintype.ofFinite E
  let s : (E → SimpleClass C) → k := fun l => ∏ e, r' (l e) / r (l e)
  have hs2 : ∀ l, s l ^ 2 = 1 := fun l => by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun e _ => by rw [div_pow, h, div_self (pow_ne_zero 2 (hr (l e)))]
  have hs0 : ∀ l, s l ≠ 0 := fun l h0 => by
    have := hs2 l
    rw [h0] at this
    simp at this
  have hmul : ∀ l, s l * ∏ᶠ e, r (l e) = ∏ᶠ e, r' (l e) := fun l => by
    rw [finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => div_mul_cancel₀ _ (hr (l e))
  let e : ∀ l : E → SimpleClass C,
      labelSpace k C M o base l ≃ₗ[k] labelSpace k C M o base (Equiv.refl _ l) := fun l =>
    LinearEquiv.smulOfNeZero k _ (s l) (hs0 l)
  have hT : ∀ (l : E → SimpleClass C) (x : labelSpace k C M o base l),
      stateSpaceMap (Equiv.refl _) (fun l => (e l).toLinearMap)
        (labelIncl k C M o base l x) = s l • labelIncl k C M o base l x := fun l x => by
    rw [stateSpaceMap_labelIncl, ← map_smul]
    rfl
  refine ⟨LinearEquiv.ofBijective _ (stateSpaceMap_bijective (Equiv.refl _) e), fun l x => ?_,
    ?_⟩
  · rw [LinearEquiv.ofBijective_apply, hT]
    rcases sq_eq_one_iff.1 (hs2 l) with h1 | h1 <;> simp [h1]
  · refine stateSpace_hom_ext fun l ψ => ?_
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.ofBijective_apply, hT, map_smul,
      weightedDualGraphMap_labelIncl_labelTprod, weightedDualGraphMap_labelIncl_labelTprod,
      smul_smul, hmul]

end General

section Pointed

open TensorCat.PointedSkel

variable {k : Type w} [Field k] {A : Type u} [Group A] [PivotalCategoryB (PointedSkel k A)]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

/-- In the skeletal pointed category of a group, where every morphism is a scalar, the image
under the weighted map of a tensor product of vertex colours has as its weight, the product of
the scalars at the vertices of a graph, the product of the numbers `r (l e)` over the edges and
of the scalars of the vertex colours. -/
theorem pointedWeight_weightedDualGraphMap (hbase : ∀ f, M.face (base f) = f)
    (r : SimpleClass (PointedSkel k A) → k) (l : E → SimpleClass (PointedSkel k A))
    (ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶ boundaryWord M o base (fun e => (l e).out) f) :
    pointedWeight hbase (weightedDualGraphMap k M o base r
        (labelIncl k (PointedSkel k A) M o base l (labelTprod k M o base l ψ))) =
      (∏ᶠ e, r (l e)) * ∏ᶠ f, (ψ f).1 := by
  rw [weightedDualGraphMap_labelIncl_labelTprod, map_smul, pointedWeight_mk, smul_eq_mul]

/-- Lemma 5.3 for the skeletal pointed category of a group: when every face is walked from one
of its own sides and the numbers `r a` do not vanish, the weighted map is injective. The weights
of the graphs with given labels on the strands tell the summands of the state space apart. -/
theorem weightedDualGraphMap_injective_pointedSkel (hbase : ∀ f, M.face (base f) = f)
    (r : SimpleClass (PointedSkel k A) → k) (hr : ∀ a, r a ≠ 0) :
    Function.Injective (weightedDualGraphMap k M o base r) := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have : Finite F := Finite.of_surjective _ M.face_surjective
  have := Fintype.ofFinite E
  have := Fintype.ofFinite F
  have hfinite : ∀ X Y : PointedSkel k A, Module.Finite k (X ⟶ Y) := fun X Y =>
    (inferInstance : Module.Finite k (homSubmodule X Y))
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine stateSpace_ext fun l => ?_
  rw [map_zero]
  let τ : labelSpace k (PointedSkel k A) M o base l →ₗ[k] k :=
    labelLift ((MultilinearMap.mkPiAlgebra k F k).compLinearMap fun f =>
      (homSubmodule (𝟙_ (PointedSkel k A))
        (boundaryWord M o base (fun e => (l e).out) f)).subtype)
  have hτ : ∀ ψ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶
      boundaryWord M o base (fun e => (l e).out) f,
      τ (labelTprod k M o base l ψ) = ∏ f, (ψ f).1 := fun ψ =>
    labelLift_labelTprod _ ψ
  have key : (pointedWeightAt hbase fun e => classDeg (l e)).comp
        (weightedDualGraphMap k M o base r) =
      (∏ᶠ e, r (l e)) • τ.comp (labelProj k (PointedSkel k A) M o base l) := by
    refine stateSpace_hom_ext fun l' ψ => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply]
    rw [weightedDualGraphMap_labelIncl_labelTprod, map_smul, pointedWeightAt_mk]
    by_cases h : l' = l
    · subst h
      rw [if_pos (show ∀ e, (l' e).out.as = classDeg (l' e) from fun e => rfl),
        labelProj_labelIncl_self, hτ, finprod_eq_prod_of_fintype (f := fun f => (ψ f).1)]
    · rw [if_neg fun h' => h (funext fun e => (classOf_classDeg (l' e)).symm.trans
        ((congrArg (classOf k) (h' e)).trans (classOf_classDeg (l e)))),
        labelProj_labelIncl_of_ne h, map_zero, smul_zero, smul_zero]
  have hx' : τ (labelProj k (PointedSkel k A) M o base l x) = 0 := by
    have h := congrArg (fun φ => φ x) key
    simp only [LinearMap.comp_apply, hx, map_zero, LinearMap.smul_apply, smul_eq_mul] at h
    rcases mul_eq_zero.1 h.symm with h0 | h0
    · rw [finprod_eq_prod_of_fintype] at h0
      exact absurd h0 (Finset.prod_ne_zero_iff.2 fun e _ => hr (l e))
    · exact h0
  by_cases hflat : ∀ f, (boundaryWord M o base (fun e => (l e).out) f).as = 1
  · have hfin : Module.finrank k (labelSpace k (PointedSkel k A) M o base l) = 1 := by
      rw [finrank_labelSpace]
      exact Finset.prod_eq_one fun f _ => finrank_hom_of_eq (hflat f).symm
    obtain ⟨v, hv⟩ := finrank_le_one_iff.1 hfin.le
    obtain ⟨a, ha⟩ := hv (labelProj k (PointedSkel k A) M o base l x)
    obtain ⟨b, hb⟩ := hv (labelTprod k M o base l fun f => ofScalar (hflat f).symm (1 : k))
    have h1 : b * τ v = 1 := by
      have h := congrArg τ hb
      rw [map_smul, hτ, smul_eq_mul] at h
      simpa using h
    have h2 : a * τ v = 0 := by
      have h := congrArg τ ha
      rw [map_smul, hx', smul_eq_mul] at h
      exact h
    have hv0 : τ v ≠ 0 := fun h0 => by rw [h0, mul_zero] at h1; exact zero_ne_one h1
    rw [← ha, (mul_eq_zero.1 h2).resolve_right hv0, zero_smul]
  · obtain ⟨f, hf⟩ := not_forall.1 hflat
    have hfin : Module.finrank k (labelSpace k (PointedSkel k A) M o base l) = 0 := by
      rw [finrank_labelSpace]
      exact Finset.prod_eq_zero (Finset.mem_univ f) (finrank_hom_of_ne fun h => hf h.symm)
    exact (Module.finrank_zero_iff.1 hfin).elim _ _

/-- Lemma 5.3 for the skeletal pointed category of a group: when the numbers `r a` do not
vanish, the weighted map is surjective. Every object is isomorphic to the representative of its
class, and a graph is moved to the graph coloured by the representatives by the relation that
absorbs morphisms on the strands in the vertices. -/
theorem weightedDualGraphMap_surjective_pointedSkel (r : SimpleClass (PointedSkel k A) → k)
    (hr : ∀ a, r a ≠ 0) : Function.Surjective (weightedDualGraphMap k M o base r) := by
  classical
  have : Finite E := Finite.of_surjective _ M.edge_surjective
  have := Fintype.ofFinite E
  rw [← LinearMap.range_eq_top, eq_top_iff, ← span_range_mk, Submodule.span_le]
  rintro _ ⟨⟨X, ψ⟩, rfl⟩
  let l : E → SimpleClass (PointedSkel k A) := fun e => classOf k (X e).as
  have hl : ∀ e, (l e).out.as = (X e).as := fun e => classDeg_classOf (X e).as
  let g : ∀ e, (l e).out ⟶ X e := fun e => ofScalar (hl e) 1
  have has : ∀ f, (boundaryWord M o base X f).as =
      (listObj (fun d => mixed (o.1 d) ((l (M.edge d)).out) (X (M.edge d)))
        (walk M (base f))).as := by
    intro f
    rw [boundaryWord, listObj_as, listObj_as]
    refine congrArg List.prod (List.map_congr_left fun d _ => ?_)
    change (signed (o.1 d) (X (M.edge d))).as =
      (mixed (o.1 d) ((l (M.edge d)).out) (X (M.edge d))).as
    cases o.1 d
    · rfl
    · exact (hl (M.edge d)).symm
  let φ : ∀ f : F, 𝟙_ (PointedSkel k A) ⟶
      listObj (fun d => mixed (o.1 d) ((l (M.edge d)).out) (X (M.edge d)))
        (walk M (base f)) := fun f => ψ f ≫ ofScalar (has f) 1
  have hone : ∀ (b : Bool) (L : List D),
      (L.map fun d => if o.1 d = b then (g (M.edge d)).1 else 1).prod = 1 := by
    intro b L
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hx
    split_ifs <;> rfl
  have h1 : (fun f => φ f ≫ listMap (fun d => toTarget (o.1 d) (g (M.edge d))) _) = ψ := by
    funext f
    refine PointedSkel.hom_ext ?_
    simp only [φ, comp_val, listMap_val, toTarget_val, ofScalar_val, mul_one, hone]
  have h2 := mk_slide (k := k) g φ
  rw [h1] at h2
  have hne : (∏ᶠ e, r (l e)) ≠ 0 := by
    rw [finprod_eq_prod_of_fintype]
    exact Finset.prod_ne_zero_iff.2 fun e _ => hr (l e)
  refine ⟨(∏ᶠ e, r (l e))⁻¹ • labelIncl k (PointedSkel k A) M o base l
    (labelTprod k M o base l fun f =>
      φ f ≫ listMap (fun d => toSource (o.1 d) (g (M.edge d))) _), ?_⟩
  rw [map_smul, weightedDualGraphMap_labelIncl_labelTprod, smul_smul, inv_mul_cancel₀ hne, one_smul]
  exact h2

/-- Lemma 5.3 for the skeletal pointed category of a group: for non-vanishing numbers `r a`, the
weighted map from the state space to the string-net space of the surface without the vertices
is an isomorphism, for every cell decomposition in which every face is walked from one of its
own sides. -/
theorem weightedDualGraphMap_bijective_pointedSkel (hbase : ∀ f, M.face (base f) = f)
    (r : SimpleClass (PointedSkel k A) → k) (hr : ∀ a, r a ≠ 0) :
    Function.Bijective (weightedDualGraphMap k M o base r) :=
  ⟨weightedDualGraphMap_injective_pointedSkel hbase r hr,
    weightedDualGraphMap_surjective_pointedSkel r hr⟩

end Pointed

end StringNet

import Canon.Lemmas.Topology.Bruschlinsky
import Mathlib.Topology.Homotopy.Contractible

/-!
# The Bruschlinsky group of a union of two compact sets

If two compact subsets `A` and `B` of a Hausdorff space meet in a contractible set, then a class
of maps from `A ∪ B` to the circle is the same thing as a pair of classes on `A` and on `B`: the
Mayer–Vietoris sequence of the closed cover, whose end terms vanish.

## Main results

* `Bruschlinsky.exists_continuousMap_union`: continuous maps on two closed sets that agree on
  the intersection paste to a continuous map on the union.
* `Bruschlinsky.injective_pullback_inclusion_union`: for closed `A`, `B` with `A ∩ B` connected
  a class on `A ∪ B` is determined by its restrictions to `A` and to `B`.
* `Bruschlinsky.bijective_pullback_inclusion_union`: for compact `A`, `B` with `A ∩ B`
  contractible the two restriction maps identify `H1 (A ∪ B)` with `H1 A × H1 B`.
* `Bruschlinsky.bijective_pullback_inclusion_union_left`: attaching a contractible compact set
  along a contractible set does not change the group.
-/

open Topology Module

noncomputable section

namespace Bruschlinsky

variable {Y : Type*} [TopologicalSpace Y]

/-- **Pasting on a closed cover.**  Continuous maps on two closed sets that agree on the
intersection are the restrictions of one continuous map on the union. -/
theorem exists_continuousMap_union {Z : Type*} [TopologicalSpace Z] {A B : Set Y}
    (hA : IsClosed A) (hB : IsClosed B) (f : C(↥A, Z)) (g : C(↥B, Z))
    (hfg : ∀ (x : Y) (ha : x ∈ A) (hb : x ∈ B), f ⟨x, ha⟩ = g ⟨x, hb⟩) :
    ∃ w : C(↥(A ∪ B), Z), (∀ a : ↥A, w (Set.inclusion Set.subset_union_left a) = f a) ∧
      ∀ b : ↥B, w (Set.inclusion Set.subset_union_right b) = g b := by
  classical
  let w : ↥(A ∪ B) → Z := fun x =>
    if h : (x : Y) ∈ A then f ⟨x, h⟩ else g ⟨x, x.2.resolve_left h⟩
  have hwA : ∀ a : ↥A, w (Set.inclusion Set.subset_union_left a) = f a := fun a => by
    simp [w, a.2]
  have hwB : ∀ b : ↥B, w (Set.inclusion Set.subset_union_right b) = g b := fun b => by
    by_cases h : (b : Y) ∈ A
    · simp only [w, h, dite_true]
      exact hfg b h b.2
    · simp [w, h]
  have hcA : ContinuousOn w (Subtype.val ⁻¹' A) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Subtype.val ⁻¹' A : Set ↥(A ∪ B)).domRestrict w
        = fun x : ↥(Subtype.val ⁻¹' A : Set ↥(A ∪ B)) => f ⟨(x : ↥(A ∪ B)), x.2⟩ := by
      funext x
      have hx : ((x : ↥(A ∪ B)) : Y) ∈ A := x.2
      simp [w, hx]
    rw [this]
    exact f.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hcB : ContinuousOn w (Subtype.val ⁻¹' B) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Subtype.val ⁻¹' B : Set ↥(A ∪ B)).domRestrict w
        = fun x : ↥(Subtype.val ⁻¹' B : Set ↥(A ∪ B)) => g ⟨(x : ↥(A ∪ B)), x.2⟩ := by
      funext x
      have hx : ((x : ↥(A ∪ B)) : Y) ∈ B := x.2
      exact hwB ⟨_, hx⟩
    rw [this]
    exact g.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
  have hcov : (Subtype.val ⁻¹' A : Set ↥(A ∪ B)) ∪ Subtype.val ⁻¹' B = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_univ, iff_true]
    exact x.2
  have hw : Continuous w := by
    rw [← continuousOn_univ, ← hcov]
    exact hcA.union_of_isClosed hcB (hA.preimage continuous_subtype_val)
      (hB.preimage continuous_subtype_val)
  exact ⟨⟨w, hw⟩, hwA, hwB⟩

/-- **Mayer–Vietoris, injectivity.**  A class on the union of two closed sets with connected
intersection is determined by its restrictions to the two sets: logarithms of a map on the two
sets differ on the intersection by a constant multiple of `2π`, so after a shift they paste. -/
theorem injective_pullback_inclusion_union {A B : Set Y} (hA : IsClosed A) (hB : IsClosed B)
    (hc : IsPreconnected (A ∩ B)) :
    Function.Injective fun α : H1 ↥(A ∪ B) =>
      (pullback (⟨Set.inclusion Set.subset_union_left,
          continuous_inclusion Set.subset_union_left⟩ : C(↥A, ↥(A ∪ B))) α,
        pullback (⟨Set.inclusion Set.subset_union_right,
          continuous_inclusion Set.subset_union_right⟩ : C(↥B, ↥(A ∪ B))) α) := by
  set iA : C(↥A, ↥(A ∪ B)) := ⟨Set.inclusion Set.subset_union_left,
    continuous_inclusion Set.subset_union_left⟩ with hiA
  set iB : C(↥B, ↥(A ∪ B)) := ⟨Set.inclusion Set.subset_union_right,
    continuous_inclusion Set.subset_union_right⟩ with hiB
  let jA : C(↥(A ∩ B), ↥A) := ⟨Set.inclusion Set.inter_subset_left,
    continuous_inclusion Set.inter_subset_left⟩
  let jB : C(↥(A ∩ B), ↥B) := ⟨Set.inclusion Set.inter_subset_right,
    continuous_inclusion Set.inter_subset_right⟩
  have hij : ∀ x : ↥(A ∩ B), iA (jA x) = iB (jB x) := fun x => rfl
  intro α β hαβ
  obtain ⟨u, rfl⟩ := cls_surjective α
  obtain ⟨v, rfl⟩ := cls_surjective β
  simp only [Prod.mk.injEq, pullback_cls] at hαβ
  obtain ⟨h1, h2⟩ := hαβ
  rw [cls_eq_cls_iff] at h1 h2 ⊢
  obtain ⟨FA, hFA⟩ := h1
  obtain ⟨FB, hFB⟩ := h2
  have hone : ∀ x : ↥(A ∩ B), Circle.exp ((FA.comp jA - FB.comp jB) x) = 1 := fun x => by
    have e1 := hFA (jA x)
    have e2 := hFB (jB x)
    simp only [ContinuousMap.div_apply, ContinuousMap.comp_apply] at e1 e2
    simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply, Circle.exp_sub, ← e1, ← e2,
      hij x]
    exact div_self' _
  obtain ⟨g, hg, hgG⟩ := exists_isLocallyConstant_of_exp_eq_one _ hone
  -- the difference of the logarithms is constant on the intersection
  obtain ⟨c, hconst⟩ : ∃ c : ℤ, ∀ x : ↥(A ∩ B), g x = c := by
    rcases isEmpty_or_nonempty ↥(A ∩ B) with he | ⟨⟨x₀⟩⟩
    · exact ⟨0, fun x => (he.false x).elim⟩
    · have : PreconnectedSpace ↥(A ∩ B) := Subtype.preconnectedSpace hc
      exact ⟨g x₀, fun x => hg.apply_eq_of_preconnectedSpace x x₀⟩
  obtain ⟨F, hF1, hF2⟩ := exists_continuousMap_union hA hB FA
    (FB + ContinuousMap.const _ (c * (2 * Real.pi))) (fun x ha hb => by
      have := hgG ⟨x, ha, hb⟩
      rw [hconst] at this
      simp only [ContinuousMap.sub_apply, ContinuousMap.comp_apply] at this
      simp only [ContinuousMap.add_apply, ContinuousMap.const_apply]
      have e : FA (jA ⟨x, ha, hb⟩) - FB (jB ⟨x, ha, hb⟩) = c * (2 * Real.pi) := this
      have e' : FA ⟨x, ha⟩ - FB ⟨x, hb⟩ = c * (2 * Real.pi) := e
      linarith)
  refine ⟨F, fun x => ?_⟩
  rcases x.2 with hx | hx
  · have e1 := hFA ⟨x, hx⟩
    have e2 := hF1 ⟨x, hx⟩
    have e3 : iA ⟨x, hx⟩ = x := rfl
    have e4 : Set.inclusion Set.subset_union_left (⟨x, hx⟩ : ↥A) = x := rfl
    simp only [ContinuousMap.div_apply, ContinuousMap.comp_apply] at e1
    rw [e3] at e1
    rw [e4] at e2
    rw [ContinuousMap.div_apply, e1, e2]
  · have e1 := hFB ⟨x, hx⟩
    have e2 := hF2 ⟨x, hx⟩
    have e3 : iB ⟨x, hx⟩ = x := rfl
    have e4 : Set.inclusion Set.subset_union_right (⟨x, hx⟩ : ↥B) = x := rfl
    simp only [ContinuousMap.div_apply, ContinuousMap.comp_apply] at e1
    rw [e3] at e1
    rw [e4] at e2
    rw [ContinuousMap.div_apply, e1, e2]
    simp only [ContinuousMap.add_apply, ContinuousMap.const_apply, Circle.exp_add,
      Circle.exp_int_mul_two_pi, mul_one]

variable [T2Space Y]

/-- **Mayer–Vietoris for a closed cover with contractible intersection.**  The Bruschlinsky
group of a union of two compact sets that meet in a contractible set is the product of the
Bruschlinsky groups of the two sets, by the two restriction maps. -/
theorem bijective_pullback_inclusion_union {A B : Set Y} (hA : IsCompact A) (hB : IsCompact B)
    (hc : ContractibleSpace ↥(A ∩ B)) :
    Function.Bijective fun α : H1 ↥(A ∪ B) =>
      (pullback (⟨Set.inclusion Set.subset_union_left,
          continuous_inclusion Set.subset_union_left⟩ : C(↥A, ↥(A ∪ B))) α,
        pullback (⟨Set.inclusion Set.subset_union_right,
          continuous_inclusion Set.subset_union_right⟩ : C(↥B, ↥(A ∪ B))) α) := by
  have hAc : IsClosed A := hA.isClosed
  have hBc : IsClosed B := hB.isClosed
  set iA : C(↥A, ↥(A ∪ B)) := ⟨Set.inclusion Set.subset_union_left,
    continuous_inclusion Set.subset_union_left⟩ with hiA
  set iB : C(↥B, ↥(A ∪ B)) := ⟨Set.inclusion Set.subset_union_right,
    continuous_inclusion Set.subset_union_right⟩ with hiB
  let jA : C(↥(A ∩ B), ↥A) := ⟨Set.inclusion Set.inter_subset_left,
    continuous_inclusion Set.inter_subset_left⟩
  let jB : C(↥(A ∩ B), ↥B) := ⟨Set.inclusion Set.inter_subset_right,
    continuous_inclusion Set.inter_subset_right⟩
  have : CompactSpace ↥B := isCompact_iff_compactSpace.1 hB
  have : CompactSpace ↥(A ∩ B) := isCompact_iff_compactSpace.1 (hA.inter_right hBc)
  constructor
  · -- injectivity: the intersection is connected
    have : PreconnectedSpace ↥(A ∩ B) := inferInstance
    exact injective_pullback_inclusion_union hAc hBc
      (isPreconnected_iff_preconnectedSpace.2 this)
  · -- surjectivity: correct the map on `B` by a logarithm of the quotient on the intersection
    rintro ⟨α, β⟩
    obtain ⟨u, rfl⟩ := cls_surjective α
    obtain ⟨v, rfl⟩ := cls_surjective β
    obtain ⟨G, hG⟩ := isNull_of_contractibleSpace ((u.comp jA) / (v.comp jB))
    have hemb : IsClosedEmbedding jB :=
      jB.continuous.isClosedEmbedding (Set.inclusion_injective Set.inter_subset_right)
    obtain ⟨G', hG'⟩ := G.exists_extension' hemb
    let v' : C(↥B, Circle) := v * Circle.exp.comp G'
    obtain ⟨w, hw1, hw2⟩ := exists_continuousMap_union hAc hBc u v' (fun x ha hb => by
      have e1 := hG ⟨x, ha, hb⟩
      have e2 := congrFun hG' ⟨x, ha, hb⟩
      simp only [ContinuousMap.div_apply, ContinuousMap.comp_apply] at e1
      simp only [Function.comp_apply] at e2
      have e3 : jB ⟨x, ha, hb⟩ = ⟨x, hb⟩ := rfl
      have e4 : jA ⟨x, ha, hb⟩ = ⟨x, ha⟩ := rfl
      rw [e3] at e1 e2
      rw [e4] at e1
      simp only [v', ContinuousMap.mul_apply, ContinuousMap.comp_apply, e2, ← e1]
      simp)
    refine ⟨cls w, ?_⟩
    simp only [Prod.mk.injEq, pullback_cls]
    constructor
    · congr 1
      ext a
      exact congrArg _ (hw1 a)
    · have : w.comp iB = v' := by
        ext b
        exact congrArg _ (hw2 b)
      rw [this, cls_mul]
      have hnull : IsNull (Circle.exp.comp G') := ⟨G', fun x => rfl⟩
      rw [cls_eq_zero_iff.2 hnull, add_zero]

/-- The rank of a product of two finitely generated abelian groups is the sum of the ranks. -/
theorem finrank_prod_eq_add (M N : Type*) [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
    [Module.Finite ℤ N] : finrank ℤ (M × N) = finrank ℤ M + finrank ℤ N := by
  have h := (Submodule.finite_prod_and_finrank_eq (⊤ : Submodule ℤ M) (⊤ : Submodule ℤ N)).2
  rwa [Submodule.prod_top, finrank_top, finrank_top, finrank_top] at h

/-- **Attaching a contractible piece.**  Attaching a contractible compact set along a
contractible set does not change the Bruschlinsky group: the restriction to the other set is a
bijection. -/
theorem bijective_pullback_inclusion_union_left {A B : Set Y} (hA : IsCompact A)
    (hB : IsCompact B) (hc : ContractibleSpace ↥(A ∩ B)) (hB' : ContractibleSpace ↥B) :
    Function.Bijective
      (pullback (⟨Set.inclusion Set.subset_union_left,
        continuous_inclusion Set.subset_union_left⟩ : C(↥A, ↥(A ∪ B)))) := by
  obtain ⟨hinj, hsurj⟩ := bijective_pullback_inclusion_union hA hB hc
  constructor
  · intro α β h
    exact hinj (Prod.ext h ((eq_zero_of_contractibleSpace _).trans
      (eq_zero_of_contractibleSpace _).symm))
  · intro a
    obtain ⟨α, hα⟩ := hsurj (a, 0)
    exact ⟨α, congrArg Prod.fst hα⟩

end Bruschlinsky

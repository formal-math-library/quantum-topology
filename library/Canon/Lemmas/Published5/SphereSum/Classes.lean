/-
Classes that agree outside a set.
-/
import Canon.FundamentalGroup.FreeLoop
import Canon.Lemmas.SingularCohomology.EvalLoop
import Canon.Lemmas.SingularCohomology.MayerVietoris
import Canon.Published5.SphereSum

/-!
# Classes that agree outside a set

Lemmas on the relation `Published5.IsSphereSum.AgreeOutside`: pull-backs, loops and disjoint
unions.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric Module
open scoped Manifold ContDiff

namespace Published5.IsSphereSum

open RibbonGraphB AlgebraicTopology

section Maps

variable {G : Type*} [AddCommGroup G] {M₁ M : Type u} [TopologicalSpace M₁] [TopologicalSpace M]

/-- Two classes agree outside a set as soon as the map between the manifolds is continuous there
and the two pull-backs, along any inclusions, are equal. -/
theorem agreeOutside_of_continuousOn {K P : Set M₁} {Q : Set M} {j : M₁ → M}
    (hj : ContinuousOn j (P ∪ K)ᶜ) (hQ : MapsTo j (P ∪ K)ᶜ Qᶜ)
    {w : singularCohomologyB ℤ ↥Pᶜ G 1} {w' : singularCohomologyB ℤ ↥Qᶜ G 1}
    (h : ∀ (ι : C(↥(P ∪ K)ᶜ, ↥Pᶜ)) (κ : C(↥(P ∪ K)ᶜ, ↥Qᶜ)), (∀ x, (ι x : M₁) = x) →
      (∀ x, (κ x : M) = j x) →
        singularCohomologyB.map ℤ G 1 ι w = singularCohomologyB.map ℤ G 1 κ w') :
    AgreeOutside K j w w' :=
  ⟨⟨fun x => ⟨x, fun hx => x.2 (Or.inl hx)⟩, by fun_prop⟩,
    ⟨hQ.restrict j _ _, hj.mapsToRestrict hQ⟩, fun _ => rfl, fun _ => rfl,
    h _ _ (fun _ => rfl) fun _ => rfl⟩

/-- Two classes that agree outside a set have the same pull-backs from any space that is mapped to
the complement of this set. -/
theorem map_eq_of_agreeOutside {K P : Set M₁} {Q : Set M} {j : M₁ → M}
    {w : singularCohomologyB ℤ ↥Pᶜ G 1} {w' : singularCohomologyB ℤ ↥Qᶜ G 1}
    (h : AgreeOutside K j w w') {Y : Type u} [TopologicalSpace Y] (f : C(Y, ↥Pᶜ)) (g : C(Y, ↥Qᶜ))
    (hf : ∀ y, (f y : M₁) ∉ K) (hg : ∀ y, (g y : M) = j (f y)) :
    singularCohomologyB.map ℤ G 1 f w = singularCohomologyB.map ℤ G 1 g w' := by
  obtain ⟨ι, κ, hι, hκ, h⟩ := h
  have hk : ∀ y, (f y : M₁) ∈ (P ∪ K)ᶜ := fun y hy => hy.elim (f y).2 (hf y)
  set k : C(Y, ↥(P ∪ K)ᶜ) := ⟨fun y => ⟨f y, hk y⟩, by fun_prop⟩
  have e1 : f = ι.comp k := ContinuousMap.ext fun y => Subtype.ext (hι (k y)).symm
  have e2 : g = κ.comp k := ContinuousMap.ext fun y => Subtype.ext ((hg y).trans (hκ (k y)).symm)
  rw [e1, e2, singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, h]

/-- Two classes of a disjoint union of two open sets are equal if they are equal on both. -/
theorem eq_of_map_subsetInclusion {X : Type u} [TopologicalSpace X] {U V : Set X} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) (hd : U ∩ V = ∅) {a b : singularCohomologyB ℤ X G 1}
    (h₁ : singularCohomologyB.map ℤ G 1 (subsetInclusion U) a =
      singularCohomologyB.map ℤ G 1 (subsetInclusion U) b)
    (h₂ : singularCohomologyB.map ℤ G 1 (subsetInclusion V) a =
      singularCohomologyB.map ℤ G 1 (subsetInclusion V) b) : a = b := by
  refine sub_eq_zero.1 (singularCohomologyB.eq_zero_of_openCover hU hV hUV (fun g => ⟨0, 0, ?_⟩) _
    (by rw [map_sub, h₁, sub_self]) (by rw [map_sub, h₂, sub_self]))
  have : IsEmpty ↥(U ∩ V) := isEmpty_coe_sort.2 hd
  obtain ⟨c, rfl⟩ := singularCohomologyB.exists_mk_eq g
  rw [map_zero, map_zero, add_zero]
  refine (singularCohomologyB.mk_eq_zero_iff.2 ?_).symm
  rw [show (c : singularCochain ↥(U ∩ V) G 0) = 0 from
    funext fun σ => (IsEmpty.false (SingularSimplex.toMap σ (Classical.arbitrary _))).elim]
  exact zero_mem _

/-- Let the class `w'` of a manifold `N` restrict to the class `w₁` of an open part `e` of `N`.  If
`w₁` agrees outside `K` with a class `w` of `M`, the pull-backs of `w'` and `w` are equal on this
part. -/
theorem map_subsetInclusion_eq {N : Type u} [TopologicalSpace N] {e : M₁ → N} {r : N → M₁}
    (hr : Continuous r) (hre : ∀ x, r (e x) = x) {R L : Set N} {K : Set M₁} {Q : Set M} {j : N → M}
    (hL : ∀ x, e x ∉ L → x ∉ K) {w₁ : singularCohomologyB ℤ ↥(e ⁻¹' R)ᶜ G 1}
    {w' : singularCohomologyB ℤ ↥Rᶜ G 1} {w : singularCohomologyB ℤ ↥Qᶜ G 1}
    (h₁ : AgreeOutside ∅ e w₁ w') (a₁ : AgreeOutside K (j ∘ e) w₁ w) (ι : C(↥(R ∪ L)ᶜ, ↥Rᶜ))
    (κ : C(↥(R ∪ L)ᶜ, ↥Qᶜ)) (hι : ∀ x, (ι x : N) = x) (hκ : ∀ x, (κ x : M) = j x) :
    singularCohomologyB.map ℤ G 1 (subsetInclusion {x : ↥(R ∪ L)ᶜ | x.1 ∈ range e})
        (singularCohomologyB.map ℤ G 1 ι w') =
      singularCohomologyB.map ℤ G 1 (subsetInclusion {x : ↥(R ∪ L)ᶜ | x.1 ∈ range e})
        (singularCohomologyB.map ℤ G 1 κ w) := by
  have her : ∀ x : {x : ↥(R ∪ L)ᶜ | x.1 ∈ range e}, e (r x.1.1) = x.1.1 := by
    intro x
    obtain ⟨y, hy⟩ := x.2
    rw [← hy, hre]
  let f : C({x : ↥(R ∪ L)ᶜ | x.1 ∈ range e}, ↥(e ⁻¹' R)ᶜ) :=
    ⟨fun x => ⟨r x.1.1, fun h => x.1.2 (Or.inl ((her x).symm ▸ h))⟩, by fun_prop⟩
  have e₁ := map_eq_of_agreeOutside h₁ f (ι.comp (subsetInclusion _)) (fun _ => notMem_empty _)
    fun x => (hι _).trans (her x).symm
  have e₂ := map_eq_of_agreeOutside a₁ f (κ.comp (subsetInclusion _))
    (fun x => hL _ fun h => x.1.2 (Or.inr ((her x).symm ▸ h)))
    fun x => (hκ _).trans (congrArg j (her x).symm)
  rw [singularCohomologyB.map_comp, LinearMap.comp_apply] at e₁ e₂
  exact e₁.symm.trans e₂

variable {M₂ : Type u} [TopologicalSpace M₂]

/-- Let the class `w'` of a disjoint union restrict to `w₁` and `w₂` on the two manifolds.  If a
class agrees with `w₁` outside `K₁` and with `w₂` outside `K₂`, it agrees with `w'` outside both. -/
theorem agreeOutside_sum {K₁ P₁ : Set M₁} {K₂ P₂ : Set M₂} {R : Set (M₁ ⊕ M₂)} {Q : Set M}
    {j : M₁ ⊕ M₂ → M} (hP₁ : Sum.inl ⁻¹' R = P₁) (hP₂ : Sum.inr ⁻¹' R = P₂) (x₁ : M₁) (x₂ : M₂)
    (hj : ContinuousOn j (R ∪ (Sum.inl '' K₁ ∪ Sum.inr '' K₂))ᶜ)
    {w₁ : singularCohomologyB ℤ ↥P₁ᶜ G 1} {w₂ : singularCohomologyB ℤ ↥P₂ᶜ G 1}
    {w' : singularCohomologyB ℤ ↥Rᶜ G 1} {w : singularCohomologyB ℤ ↥Qᶜ G 1}
    (h₁ : AgreeOutside ∅ Sum.inl w₁ w') (h₂ : AgreeOutside ∅ Sum.inr w₂ w')
    (a₁ : AgreeOutside K₁ (j ∘ Sum.inl) w₁ w) (a₂ : AgreeOutside K₂ (j ∘ Sum.inr) w₂ w) :
    AgreeOutside (Sum.inl '' K₁ ∪ Sum.inr '' K₂) j w' w := by
  subst hP₁ hP₂
  refine agreeOutside_of_continuousOn hj ?_ fun ι κ hι hκ => ?_
  · rintro (x | x) hx
    · obtain ⟨-, κ, -, hκ, -⟩ := a₁
      have := (κ ⟨x, fun h => h.elim (fun h => hx (Or.inl h))
        fun h => hx (Or.inr (Or.inl ⟨x, h, rfl⟩))⟩).2
      rwa [hκ] at this
    · obtain ⟨-, κ, -, hκ, -⟩ := a₂
      have := (κ ⟨x, fun h => h.elim (fun h => hx (Or.inl h))
        fun h => hx (Or.inr (Or.inr ⟨x, h, rfl⟩))⟩).2
      rwa [hκ] at this
  · refine eq_of_map_subsetInclusion (isOpen_range_inl.preimage continuous_subtype_val)
      (isOpen_range_inr.preimage continuous_subtype_val) ?_ ?_
      (map_subsetInclusion_eq (r := Sum.elim id fun _ => x₁) (by fun_prop) (fun _ => rfl)
        (fun x hx h => hx (Or.inl ⟨x, h, rfl⟩)) h₁ a₁ ι κ hι hκ)
      (map_subsetInclusion_eq (r := Sum.elim (fun _ => x₂) id) (by fun_prop) (fun _ => rfl)
        (fun x hx h => hx (Or.inr ⟨x, h, rfl⟩)) h₂ a₂ ι κ hι hκ)
    · exact eq_univ_of_forall fun x => by rcases x with ⟨x | x, hx⟩ <;> simp
    · refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨⟨y, hy⟩, ⟨z, hz⟩⟩ := hx
      exact Sum.inl_ne_inr (hy.trans hz.symm)

/-- The value of a class on a loop outside the set `K`, and on its image. -/
theorem evalLoop_eq_of_agreeOutside {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {j : X → Y} {P : Set X} {Q : Set Y}
    {w : singularCohomologyB ℤ ↥Pᶜ G 1} {w' : singularCohomologyB ℤ ↥Qᶜ G 1}
    (h : AgreeOutside K j w w') (γ : C(Circle, ↥Pᶜ)) (γ' : C(Circle, ↥Qᶜ))
    (hK : ∀ t, (γ t : X) ∉ K) (hγ : ∀ t, j (γ t) = γ' t) :
    singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop γ) w =
      singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop γ') w' := by
  obtain ⟨ι, κ, hι, hκ, hw⟩ := h
  let δ : C(Circle, ↥(P ∪ K)ᶜ) :=
    ⟨fun t => ⟨γ t, fun h => h.elim (γ t).2 (hK t)⟩, by fun_prop⟩
  have e : γ = ι.comp δ := ContinuousMap.ext fun t => Subtype.ext (hι (δ t)).symm
  have e' : γ' = κ.comp δ := ContinuousMap.ext fun t =>
    Subtype.ext ((hγ t).symm.trans (hκ (δ t)).symm)
  have h1 := congrArg (singularCohomologyB.evalLoop ℤ G (FundamentalGroup.circleLoop δ)) hw
  rw [singularCohomologyB.evalLoop_map, singularCohomologyB.evalLoop_map] at h1
  rw [e, e']
  exact h1

end Maps

end Published5.IsSphereSum

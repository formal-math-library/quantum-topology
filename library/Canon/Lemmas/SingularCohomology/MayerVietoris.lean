/-
The Mayer-Vietoris sequence of singular cohomology, element by element.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Duality.SmallCochains
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Mayer-Vietoris for singular cohomology, element by element

Let `X` be the union of two open sets `U` and `V`.

## Main results

* `AlgebraicTopology.singularCohomologyB.exists_map_eq_of_openCover`: two classes of `U` and `V`
  with the same restriction to `U ∩ V` are the restrictions of a class of `X`.
* `AlgebraicTopology.singularCohomologyB.eq_zero_of_openCover`: if every class of `U ∩ V` in
  degree `k` is a sum of restrictions from `U` and from `V`, a class of `X` of degree `k + 1` that
  restricts to zero on `U` and on `V` is zero.
* `AlgebraicTopology.singularCohomologyB.eq_zero_of_openCover_zero`: in degree zero this holds
  without hypothesis.
-/

universe u v w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A]

/-- The inclusion of a subset into a larger one, as a continuous map. -/
abbrev inclusionMap {S T : Set X} (h : S ⊆ T) : C(S, T) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- Restricting to a subset and then to a smaller one is restricting to the smaller one. -/
theorem singularCochainMap_inclusionMap_subsetInclusion {S T : Set X} (h : S ⊆ T) (k : ℕ)
    (φ : singularCochain X A k) :
    singularCochainMap R A k (inclusionMap h) (singularCochainMap R A k (subsetInclusion T) φ) =
      singularCochainMap R A k (subsetInclusion S) φ :=
  rfl

/-- Restricting the extension by zero of a cochain gives the cochain back. -/
theorem singularCochainMap_subsetInclusion_extendByZero {S : Set X} {k : ℕ}
    (χ : singularCochain S A k) :
    singularCochainMap R A k (subsetInclusion S) (extendByZero S χ) = χ :=
  funext fun τ => extendByZero_singularSimplexMap χ τ

/-- A cochain vanishes on a subset exactly when its restriction to it is zero. -/
theorem isVanishingOn_iff_restriction_eq_zero {S : Set X} {k : ℕ} (φ : singularCochain X A k) :
    IsVanishingOn φ S ↔ singularCochainMap R A k (subsetInclusion S) φ = 0 :=
  (isVanishingOn_iff_comp_singularSimplexMap φ).trans ⟨funext, congrFun⟩

variable {U V : Set X}

open Classical in
/-- The cochain of `X` that has the values of `a` on the simplices in `U`, those of `b` on the
other simplices in `V`, and zero elsewhere. -/
def glueCochain {k : ℕ} (a : singularCochain U A k) (b : singularCochain V A k) :
    singularCochain X A k := fun σ =>
  if h : ∀ t, SingularSimplex.toMap σ t ∈ U then a (restrictSimplex σ h)
  else extendByZero V b σ

/-- The glued cochain restricts on `U` to the first cochain. -/
theorem singularCochainMap_glueCochain_left {k : ℕ} (a : singularCochain U A k)
    (b : singularCochain V A k) :
    singularCochainMap R A k (subsetInclusion U) (glueCochain a b) = a := by
  funext τ
  have h : ∀ t, SingularSimplex.toMap (singularSimplexMap k (subsetInclusion U) τ) t ∈ U :=
    fun t => (SingularSimplex.toMap τ t).2
  show glueCochain a b (singularSimplexMap k (subsetInclusion U) τ) = a τ
  rw [glueCochain, dif_pos h, restrictSimplex_singularSimplexMap]

/-- The glued cochain restricts on `V` to the second cochain, if the two agree on `U ∩ V`. -/
theorem singularCochainMap_glueCochain_right {k : ℕ} (a : singularCochain U A k)
    (b : singularCochain V A k)
    (hab : singularCochainMap R A k (inclusionMap Set.inter_subset_left) a =
      (singularCochainMap R A k (inclusionMap Set.inter_subset_right) b :
        singularCochain ↥(U ∩ V) A k)) :
    singularCochainMap R A k (subsetInclusion V) (glueCochain a b) = b := by
  funext τ
  show glueCochain a b (singularSimplexMap k (subsetInclusion V) τ) = b τ
  by_cases h : ∀ t, SingularSimplex.toMap (singularSimplexMap k (subsetInclusion V) τ) t ∈ U
  · rw [glueCochain, dif_pos h]
    have h' : ∀ t, SingularSimplex.toMap (singularSimplexMap k (subsetInclusion V) τ) t ∈ U ∩ V :=
      fun t => ⟨h t, (SingularSimplex.toMap τ t).2⟩
    have e := congrFun hab (restrictSimplex _ h')
    refine Eq.trans ?_ (e.trans ?_)
    · exact congrArg a (SingularSimplex.ext_toMap fun t => Subtype.ext rfl)
    · exact congrArg b (SingularSimplex.ext_toMap fun t => Subtype.ext rfl)
  · rw [glueCochain, dif_neg h]
    exact extendByZero_singularSimplexMap b τ

/-- Two cochains of `U` and `V` whose difference on `U ∩ V` is a coboundary can be changed by a
coboundary of `U` to agree on `U ∩ V`. -/
theorem exists_agree_of_sub_eq_coboundary {k : ℕ} (a : singularCochain U A (k + 1))
    (b : singularCochain V A (k + 1)) (c : singularCochain ↥(U ∩ V) A k)
    (h : singularCochainMap R A (k + 1) (inclusionMap Set.inter_subset_left) a -
      singularCochainMap R A (k + 1) (inclusionMap Set.inter_subset_right) b =
        singularCoboundary R ↥(U ∩ V) A k c) :
    ∃ e : singularCochain U A k,
      singularCochainMap R A (k + 1) (inclusionMap Set.inter_subset_left)
          (a - singularCoboundary R U A k e) =
        (singularCochainMap R A (k + 1) (inclusionMap Set.inter_subset_right) b :
          singularCochain ↥(U ∩ V) A (k + 1)) := by
  refine ⟨singularCochainMap R A k (subsetInclusion U) (extendByZero (U ∩ V) c), ?_⟩
  rw [map_sub, singularCochainMap_singularCoboundary,
    singularCochainMap_inclusionMap_subsetInclusion,
    singularCochainMap_subsetInclusion_extendByZero, sub_eq_iff_eq_add]
  exact sub_eq_iff_eq_add'.mp h

/-- The glued cochain of two cocycles that agree on `U ∩ V` is changed to a cocycle of `X` with
the same restrictions to `U` and to `V`. -/
theorem exists_cocycle_of_agree (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {k : ℕ}
    (a : singularCocyclesB R U A k) (b : singularCocyclesB R V A k)
    (hab : singularCochainMap R A k (inclusionMap Set.inter_subset_left) a.1 =
      (singularCochainMap R A k (inclusionMap Set.inter_subset_right) b.1 :
        singularCochain ↥(U ∩ V) A k)) :
    ∃ φ : singularCocyclesB R X A k, singularCocycleMap R A k (subsetInclusion U) φ = a ∧
      singularCocycleMap R A k (subsetInclusion V) φ = b := by
  have hL : singularCochainMap R A k (subsetInclusion U) (glueCochain a.1 b.1) = a.1 :=
    singularCochainMap_glueCochain_left a.1 b.1
  have hR : singularCochainMap R A k (subsetInclusion V) (glueCochain a.1 b.1) = b.1 :=
    singularCochainMap_glueCochain_right a.1 b.1 hab
  obtain ⟨Ψ, hd, hΨU, hΨV⟩ := exists_isVanishingOn_coboundary_union (R := R) hU hV
    (glueCochain a.1 b.1)
    (by rw [isVanishingOn_iff_restriction_eq_zero (R := R),
          singularCochainMap_singularCoboundary, hL]
        exact mem_singularCocycles_iff.1 a.2)
    (by rw [isVanishingOn_iff_restriction_eq_zero (R := R),
          singularCochainMap_singularCoboundary, hR]
        exact mem_singularCocycles_iff.1 b.2)
  rw [hUV, isVanishingOn_univ_iff] at hd
  rw [isVanishingOn_iff_restriction_eq_zero (R := R), map_sub, sub_eq_zero] at hΨU hΨV
  exact ⟨⟨Ψ, mem_singularCocycles_iff.2 hd⟩, Subtype.ext (hΨU.trans hL),
    Subtype.ext (hΨV.trans hR)⟩

/-- **Mayer-Vietoris, exactness at the middle.**  Two classes of the open sets `U` and `V` with
the same restriction to `U ∩ V` are the restrictions of a class of `X = U ∪ V`. -/
theorem singularCohomologyB.exists_map_eq_of_openCover (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {k : ℕ} (α : singularCohomologyB R U A k)
    (β : singularCohomologyB R V A k)
    (h : singularCohomologyB.map R A k (inclusionMap Set.inter_subset_left) α =
      (singularCohomologyB.map R A k (inclusionMap Set.inter_subset_right) β :
        singularCohomologyB R ↥(U ∩ V) A k)) :
    ∃ γ : singularCohomologyB R X A k,
      singularCohomologyB.map R A k (subsetInclusion U) γ = α ∧
        singularCohomologyB.map R A k (subsetInclusion V) γ = β := by
  obtain ⟨a, rfl⟩ := singularCohomologyB.exists_mk_eq α
  obtain ⟨b, rfl⟩ := singularCohomologyB.exists_mk_eq β
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk,
    singularCohomologyB.mk_eq_mk_iff] at h
  obtain ⟨a', ha', hab⟩ : ∃ a' : singularCocyclesB R U A k,
      @Eq (singularCohomologyB R U A k) (Submodule.Quotient.mk a') (Submodule.Quotient.mk a) ∧
      singularCochainMap R A k (inclusionMap Set.inter_subset_left) a'.1 =
        (singularCochainMap R A k (inclusionMap Set.inter_subset_right) b.1 :
          singularCochain ↥(U ∩ V) A k) := by
    cases k with
    | zero => exact ⟨a, rfl, sub_eq_zero.1 (mem_singularCoboundaries_zero_iff.1 h)⟩
    | succ k =>
      obtain ⟨c, hc⟩ := mem_singularCoboundaries_succ_iff.1 h
      obtain ⟨e, he⟩ := exists_agree_of_sub_eq_coboundary (R := R) a.1 b.1 c hc.symm
      have hb : singularCoboundary R U A k e ∈ singularCoboundariesB R U A (k + 1) :=
        mem_singularCoboundaries_succ_iff.2 ⟨e, rfl⟩
      refine ⟨⟨_, sub_mem a.2
        (mem_singularCocycles_of_mem_singularCoboundaries R U A (k + 1) hb)⟩,
        singularCohomologyB.mk_eq_mk_iff.2 ?_, he⟩
      rw [sub_sub_cancel_left]
      exact neg_mem hb
  obtain ⟨φ, hφU, hφV⟩ := exists_cocycle_of_agree hU hV hUV a' b hab
  refine ⟨Submodule.Quotient.mk φ, ?_, ?_⟩
  · rw [singularCohomologyB.map_mk, hφU]
    exact ha'
  · rw [singularCohomologyB.map_mk, hφV]

/-- **Mayer-Vietoris, injectivity in degree zero.**  A class of degree zero that restricts to zero
on two open sets covering the space is zero. -/
theorem singularCohomologyB.eq_zero_of_openCover_zero (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) (γ : singularCohomologyB R X A 0)
    (hγU : singularCohomologyB.map R A 0 (subsetInclusion U) γ = 0)
    (hγV : singularCohomologyB.map R A 0 (subsetInclusion V) γ = 0) : γ = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq γ
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
    mem_singularCoboundaries_zero_iff, coe_singularCocycleMap,
    ← isVanishingOn_iff_restriction_eq_zero] at hγU hγV
  have := isVanishingOn_union_of_isVanishingOn_zero (R := R) hU hV φ.1 hγU hγV
    (by rw [mem_singularCocycles_iff.1 φ.2]; exact isVanishingOn_zero _ _)
  rw [hUV, isVanishingOn_univ_iff] at this
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_zero_iff.2 this)

/-- **Mayer-Vietoris, injectivity.**  If every class of `U ∩ V` in degree `k` is the sum of a
class restricted from `U` and a class restricted from `V`, a class of degree `k + 1` of
`X = U ∪ V` that restricts to zero on `U` and on `V` is zero. -/
theorem singularCohomologyB.eq_zero_of_openCover (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) {k : ℕ}
    (hsurj : ∀ g : singularCohomologyB R ↥(U ∩ V) A k,
      ∃ (α : singularCohomologyB R U A k) (β : singularCohomologyB R V A k),
      singularCohomologyB.map R A k (inclusionMap Set.inter_subset_left) α +
        singularCohomologyB.map R A k (inclusionMap Set.inter_subset_right) β = g)
    (γ : singularCohomologyB R X A (k + 1))
    (hγU : singularCohomologyB.map R A (k + 1) (subsetInclusion U) γ = 0)
    (hγV : singularCohomologyB.map R A (k + 1) (subsetInclusion V) γ = 0) : γ = 0 := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq γ
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
    mem_singularCoboundaries_succ_iff] at hγU hγV
  obtain ⟨a, ha⟩ := hγU
  obtain ⟨b, hb⟩ := hγV
  rw [coe_singularCocycleMap] at ha hb
  -- the difference of the two primitives is a cocycle on the intersection
  let g : singularCocyclesB R ↥(U ∩ V) A k :=
    ⟨singularCochainMap R A k (inclusionMap Set.inter_subset_left) a -
      singularCochainMap R A k (inclusionMap Set.inter_subset_right) b, by
      rw [mem_singularCocycles_iff, map_sub, ← singularCochainMap_singularCoboundary,
        ← singularCochainMap_singularCoboundary, ha, hb,
        singularCochainMap_inclusionMap_subsetInclusion,
        singularCochainMap_inclusionMap_subsetInclusion, sub_self]⟩
  obtain ⟨α, β, hαβ⟩ := hsurj (Submodule.Quotient.mk g)
  obtain ⟨p, rfl⟩ := singularCohomologyB.exists_mk_eq α
  obtain ⟨q, rfl⟩ := singularCohomologyB.exists_mk_eq β
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, ← singularCohomologyB.mk_add,
    singularCohomologyB.mk_eq_mk_iff] at hαβ
  -- so the primitives can be chosen to agree there
  obtain ⟨a', b', ha', hb', hab⟩ : ∃ (a' : singularCochain U A k) (b' : singularCochain V A k),
      singularCoboundary R U A k a' = singularCoboundary R U A k a ∧
      singularCoboundary R V A k b' = singularCoboundary R V A k b ∧
      singularCochainMap R A k (inclusionMap Set.inter_subset_left) a' =
        (singularCochainMap R A k (inclusionMap Set.inter_subset_right) b' :
          singularCochain ↥(U ∩ V) A k) := by
    have hp : singularCoboundary R U A k p.1 = 0 := mem_singularCocycles_iff.1 p.2
    have hq : singularCoboundary R V A k q.1 = 0 := mem_singularCocycles_iff.1 q.2
    cases k with
    | zero =>
      have e := mem_singularCoboundaries_zero_iff.1 hαβ
      refine ⟨a - p.1, b + q.1, by rw [map_sub, hp, sub_zero], by rw [map_add, hq, add_zero], ?_⟩
      simp only [g, Submodule.coe_add, coe_singularCocycleMap] at e
      rw [map_sub, map_add, ← sub_eq_zero]
      rw [← neg_eq_zero, ← e]
      abel
    | succ k =>
      obtain ⟨c, hc⟩ := mem_singularCoboundaries_succ_iff.1 hαβ
      have e' : singularCochainMap R A (k + 1) (inclusionMap Set.inter_subset_left) (a - p.1) -
          singularCochainMap R A (k + 1) (inclusionMap Set.inter_subset_right) (b + q.1) =
          singularCoboundary R ↥(U ∩ V) A k (-c) := by
        rw [map_neg, hc, map_sub, map_add]
        simp only [g, Submodule.coe_add, coe_singularCocycleMap]
        abel
      obtain ⟨e, he⟩ := exists_agree_of_sub_eq_coboundary _ _ _ e'
      exact ⟨a - p.1 - singularCoboundary R U A k e, b + q.1,
        by rw [map_sub, map_sub, hp, singularCoboundary_sq_apply, sub_zero, sub_zero],
        by rw [map_add, hq, add_zero], he⟩
  set ζ := glueCochain a' b' with hζ
  have hU' : IsVanishingOn (φ.1 - singularCoboundary R X A k ζ) U := by
    rw [isVanishingOn_iff_restriction_eq_zero (R := R), map_sub,
      singularCochainMap_singularCoboundary, hζ, singularCochainMap_glueCochain_left, ha', ha,
      sub_self]
  have hV' : IsVanishingOn (φ.1 - singularCoboundary R X A k ζ) V := by
    rw [isVanishingOn_iff_restriction_eq_zero (R := R), map_sub,
      singularCochainMap_singularCoboundary, hζ,
      singularCochainMap_glueCochain_right a' b' hab, hb', hb, sub_self]
  obtain ⟨ξ, -, -, hξ⟩ := exists_isVanishingOn_sub_coboundary_union (R := R) hU hV _ hU' hV'
    (by rw [map_sub, singularCoboundary_sq_apply, mem_singularCocycles_iff.1 φ.2, sub_zero]
        exact isVanishingOn_zero _ _)
  rw [hUV, isVanishingOn_univ_iff, sub_sub, sub_eq_zero] at hξ
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2
    ⟨ζ + ξ, by rw [map_add]; exact hξ.symm⟩)

end AlgebraicTopology

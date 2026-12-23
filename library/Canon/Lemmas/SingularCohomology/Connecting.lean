/-
The connecting homomorphism of Mayer-Vietoris, as a relation, and cup products.
-/
import Canon.Lemmas.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.SingularCohomology.MayerVietoris

/-!
# The connecting relation of Mayer-Vietoris and cup products

For two subsets `U` and `V` of a space `X`, a class `γ` of `X` of degree `k + 1` is connected to a
class `g` of `U ∩ V` of degree `k` when `γ` has a cocycle with primitives `a` on `U` and `b` on
`V` such that `a - b` represents `g` on `U ∩ V`.  For open sets covering `X` this is the
connecting homomorphism.  It is natural and it commutes, up to the sign of the degree, with the
cup product by a class of `X`.

## Main definitions

* `AlgebraicTopology.IsMayerVietorisLift U V γ g`: the relation.

## Main results

* `AlgebraicTopology.IsMayerVietorisLift.exists_right`: a class vanishing on both sets is connected to
  a class of the intersection.
* `AlgebraicTopology.IsMayerVietorisLift.exists_left`: every class of the intersection is connected to a
  class of the space that vanishes on both sets.
* `AlgebraicTopology.IsMayerVietorisLift.eq_zero`, `AlgebraicTopology.IsMayerVietorisLift.exists_of_eq_zero`:
  the kernel.
* `AlgebraicTopology.IsMayerVietorisLift.map`, `AlgebraicTopology.IsMayerVietorisLift.cup_left`: naturality and
  cup products.
-/

universe u v w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X] {A : Type v}
  [AddCommGroup A] [Module R A] {U V : Set X}

/-- The relation of the connecting homomorphism of Mayer-Vietoris between a class of `X` of
degree `k + 1` and a class of `U ∩ V` of degree `k`. -/
def IsMayerVietorisLift (U V : Set X) {k : ℕ} (γ : singularCohomologyB R X A (k + 1))
    (g : singularCohomologyB R ↥(U ∩ V) A k) : Prop :=
  ∃ (φ : singularCocyclesB R X A (k + 1)) (a : singularCochain U A k) (b : singularCochain V A k)
    (c : singularCocyclesB R ↥(U ∩ V) A k),
    Submodule.Quotient.mk φ = γ ∧ Submodule.Quotient.mk c = g ∧
      singularCoboundary R U A k a = singularCochainMap R A (k + 1) (subsetInclusion U) φ.1 ∧
      singularCoboundary R V A k b = singularCochainMap R A (k + 1) (subsetInclusion V) φ.1 ∧
      singularCochainMap R A k (inclusionMap Set.inter_subset_left) a -
        singularCochainMap R A k (inclusionMap Set.inter_subset_right) b = c.1

/-- The connecting relation respects sums. -/
theorem IsMayerVietorisLift.add {k : ℕ} {γ γ' : singularCohomologyB R X A (k + 1)}
    {g g' : singularCohomologyB R ↥(U ∩ V) A k} (h : IsMayerVietorisLift U V γ g)
    (h' : IsMayerVietorisLift U V γ' g') : IsMayerVietorisLift U V (γ + γ') (g + g') := by
  obtain ⟨φ, a, b, c, rfl, rfl, ha, hb, hc⟩ := h
  obtain ⟨φ', a', b', c', rfl, rfl, ha', hb', hc'⟩ := h'
  refine ⟨φ + φ', a + a', b + b', c + c', rfl, rfl, ?_, ?_, ?_⟩
  · rw [map_add, ha, ha', Submodule.coe_add, map_add]
  · rw [map_add, hb, hb', Submodule.coe_add, map_add]
  · rw [map_add, map_add, Submodule.coe_add, ← hc, ← hc']
    abel

/-- The connecting relation respects multiples. -/
theorem IsMayerVietorisLift.smul {k : ℕ} {γ : singularCohomologyB R X A (k + 1)}
    {g : singularCohomologyB R ↥(U ∩ V) A k} (h : IsMayerVietorisLift U V γ g) (r : R) :
    IsMayerVietorisLift U V (r • γ) (r • g) := by
  obtain ⟨φ, a, b, c, rfl, rfl, ha, hb, hc⟩ := h
  refine ⟨r • φ, r • a, r • b, r • c, rfl, rfl, ?_, ?_, ?_⟩
  · rw [map_smul, ha, Submodule.coe_smul, map_smul]
  · rw [map_smul, hb, Submodule.coe_smul, map_smul]
  · rw [map_smul, map_smul, Submodule.coe_smul, ← hc, smul_sub]

/-- A class connected to a class of the intersection restricts to zero on the first set. -/
theorem IsMayerVietorisLift.map_left {k : ℕ} {γ : singularCohomologyB R X A (k + 1)}
    {g : singularCohomologyB R ↥(U ∩ V) A k} (h : IsMayerVietorisLift U V γ g) :
    singularCohomologyB.map R A (k + 1) (subsetInclusion U) γ = 0 := by
  obtain ⟨φ, a, b, c, rfl, rfl, ha, -, -⟩ := h
  rw [singularCohomologyB.map_mk]
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨a, ha⟩)

/-- A class connected to a class of the intersection restricts to zero on the second set. -/
theorem IsMayerVietorisLift.map_right {k : ℕ} {γ : singularCohomologyB R X A (k + 1)}
    {g : singularCohomologyB R ↥(U ∩ V) A k} (h : IsMayerVietorisLift U V γ g) :
    singularCohomologyB.map R A (k + 1) (subsetInclusion V) γ = 0 := by
  obtain ⟨φ, a, b, c, rfl, rfl, -, hb, -⟩ := h
  rw [singularCohomologyB.map_mk]
  exact singularCohomologyB.mk_eq_zero_iff.2 (mem_singularCoboundaries_succ_iff.2 ⟨b, hb⟩)

/-- A class that restricts to zero on both sets is connected to some class of the intersection. -/
theorem IsMayerVietorisLift.exists_right {k : ℕ} (γ : singularCohomologyB R X A (k + 1))
    (hγU : singularCohomologyB.map R A (k + 1) (subsetInclusion U) γ = 0)
    (hγV : singularCohomologyB.map R A (k + 1) (subsetInclusion V) γ = 0) :
    ∃ g : singularCohomologyB R ↥(U ∩ V) A k, IsMayerVietorisLift U V γ g := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq γ
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
    mem_singularCoboundaries_succ_iff] at hγU hγV
  obtain ⟨a, ha⟩ := hγU
  obtain ⟨b, hb⟩ := hγV
  rw [coe_singularCocycleMap] at ha hb
  refine ⟨Submodule.Quotient.mk ⟨singularCochainMap R A k (inclusionMap Set.inter_subset_left) a -
      singularCochainMap R A k (inclusionMap Set.inter_subset_right) b, ?_⟩,
    φ, a, b, _, rfl, rfl, ha, hb, rfl⟩
  rw [mem_singularCocycles_iff, map_sub, ← singularCochainMap_singularCoboundary,
    ← singularCochainMap_singularCoboundary, ha, hb,
    singularCochainMap_inclusionMap_subsetInclusion,
    singularCochainMap_inclusionMap_subsetInclusion, sub_self]

/-- For an open cover every class of the intersection is connected to a class of the space. -/
theorem IsMayerVietorisLift.exists_left (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {k : ℕ}
    (g : singularCohomologyB R ↥(U ∩ V) A k) :
    ∃ γ : singularCohomologyB R X A (k + 1), IsMayerVietorisLift U V γ g := by
  obtain ⟨c, rfl⟩ := singularCohomologyB.exists_mk_eq g
  let a : singularCochain U A k :=
    singularCochainMap R A k (subsetInclusion U) (extendByZero (U ∩ V) c.1)
  have ha : singularCochainMap R A k (inclusionMap Set.inter_subset_left) a = c.1 := by
    rw [singularCochainMap_inclusionMap_subsetInclusion,
      singularCochainMap_subsetInclusion_extendByZero]
  obtain ⟨φ, hφU, hφV⟩ := exists_cocycle_of_agree hU hV hUV
    (⟨singularCoboundary R U A k a, mem_singularCocycles_iff.2
      (singularCoboundary_sq_apply R U A k a)⟩ : singularCocyclesB R U A (k + 1))
    (0 : singularCocyclesB R V A (k + 1))
    (by rw [singularCochainMap_singularCoboundary, ha, mem_singularCocycles_iff.1 c.2,
      Submodule.coe_zero, map_zero])
  refine ⟨Submodule.Quotient.mk φ, φ, a, 0, c, rfl, rfl, ?_, ?_, ?_⟩
  · exact (congrArg Subtype.val hφU).symm
  · rw [map_zero]
    exact (congrArg Subtype.val hφV).symm
  · rw [map_zero, sub_zero, ha]

/-- For an open cover a class connected to a sum of restrictions from the two sets is zero. -/
theorem IsMayerVietorisLift.eq_zero (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {k : ℕ}
    {γ : singularCohomologyB R X A (k + 1)} (α : singularCohomologyB R U A k)
    (β : singularCohomologyB R V A k)
    (h : IsMayerVietorisLift U V γ
      (singularCohomologyB.map R A k (inclusionMap Set.inter_subset_left) α +
        singularCohomologyB.map R A k (inclusionMap Set.inter_subset_right) β)) : γ = 0 := by
  obtain ⟨φ, a, b, c, rfl, hg, ha, hb, hc⟩ := h
  obtain ⟨p, rfl⟩ := singularCohomologyB.exists_mk_eq α
  obtain ⟨q, rfl⟩ := singularCohomologyB.exists_mk_eq β
  rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk, ← singularCohomologyB.mk_add] at hg
  replace hg : (c : singularCochain ↥(U ∩ V) A k) -
      (singularCocycleMap R A k (inclusionMap Set.inter_subset_left) p +
        singularCocycleMap R A k (inclusionMap Set.inter_subset_right) q :
          singularCocyclesB R ↥(U ∩ V) A k).1 ∈ singularCoboundariesB R ↥(U ∩ V) A k :=
    singularCohomologyB.mk_eq_mk_iff.1 hg
  rw [Submodule.coe_add, coe_singularCocycleMap, coe_singularCocycleMap, ← hc] at hg
  have hp : singularCoboundary R U A k p.1 = 0 := mem_singularCocycles_iff.1 p.2
  have hq : singularCoboundary R V A k q.1 = 0 := mem_singularCocycles_iff.1 q.2
  obtain ⟨a', b', ha', hb', hab⟩ : ∃ (a' : singularCochain U A k) (b' : singularCochain V A k),
      singularCoboundary R U A k a' = singularCoboundary R U A k a ∧
      singularCoboundary R V A k b' = singularCoboundary R V A k b ∧
      singularCochainMap R A k (inclusionMap Set.inter_subset_left) a' =
        (singularCochainMap R A k (inclusionMap Set.inter_subset_right) b' :
          singularCochain ↥(U ∩ V) A k) := by
    cases k with
    | zero =>
      have e := mem_singularCoboundaries_zero_iff.1 hg
      refine ⟨a - p.1, b + q.1, by rw [map_sub, hp, sub_zero], by rw [map_add, hq, add_zero], ?_⟩
      rw [map_sub, map_add, ← sub_eq_zero, ← e]
      abel
    | succ k =>
      obtain ⟨d, hd⟩ := mem_singularCoboundaries_succ_iff.1 hg
      have e' : singularCochainMap R A (k + 1) (inclusionMap Set.inter_subset_left) (a - p.1) -
          singularCochainMap R A (k + 1) (inclusionMap Set.inter_subset_right) (b + q.1) =
          singularCoboundary R ↥(U ∩ V) A k d := by
        rw [hd, map_sub, map_add]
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

/-- A class of the intersection connected to zero is a sum of restrictions from the two sets. -/
theorem IsMayerVietorisLift.exists_of_eq_zero {k : ℕ} {g : singularCohomologyB R ↥(U ∩ V) A k}
    (h : IsMayerVietorisLift U V (0 : singularCohomologyB R X A (k + 1)) g) :
    ∃ (α : singularCohomologyB R U A k) (β : singularCohomologyB R V A k),
      singularCohomologyB.map R A k (inclusionMap Set.inter_subset_left) α +
        singularCohomologyB.map R A k (inclusionMap Set.inter_subset_right) β = g := by
  obtain ⟨φ, a, b, c, hφ, rfl, ha, hb, hc⟩ := h
  obtain ⟨χ, hχ⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1 hφ)
  have hU' : a - singularCochainMap R A k (subsetInclusion U) χ ∈ singularCocyclesB R U A k := by
    rw [mem_singularCocycles_iff, map_sub, ha, ← singularCochainMap_singularCoboundary, hχ,
      sub_self]
  have hV' : singularCochainMap R A k (subsetInclusion V) χ - b ∈ singularCocyclesB R V A k := by
    rw [mem_singularCocycles_iff, map_sub, hb, ← singularCochainMap_singularCoboundary, hχ,
      sub_self]
  refine ⟨(Submodule.Quotient.mk ⟨_, hU'⟩ : singularCohomologyB R U A k),
    (Submodule.Quotient.mk ⟨_, hV'⟩ : singularCohomologyB R V A k),
    congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  show singularCochainMap R A k
      (inclusionMap Set.inter_subset_left : C(↥(U ∩ V), U))
      (a - singularCochainMap R A k (subsetInclusion U) χ) +
    singularCochainMap R A k (inclusionMap Set.inter_subset_right : C(↥(U ∩ V), V))
      (singularCochainMap R A k (subsetInclusion V) χ - b) = c.1
  rw [map_sub, map_sub, singularCochainMap_inclusionMap_subsetInclusion,
    singularCochainMap_inclusionMap_subsetInclusion, ← hc]
  abel

/-- The connecting relation is natural in maps of spaces that respect the two sets. -/
theorem IsMayerVietorisLift.map {Y : Type u} [TopologicalSpace Y] {U' V' : Set Y} (f : C(Y, X))
    (hfU : C(U', U)) (hfV : C(V', V)) (hfI : C(↥(U' ∩ V'), ↥(U ∩ V)))
    (eU : (subsetInclusion U).comp hfU = f.comp (subsetInclusion U'))
    (eV : (subsetInclusion V).comp hfV = f.comp (subsetInclusion V'))
    (eIU : hfU.comp (inclusionMap Set.inter_subset_left) =
      (inclusionMap Set.inter_subset_left : C(↥(U ∩ V), U)).comp hfI)
    (eIV : hfV.comp (inclusionMap Set.inter_subset_right) =
      (inclusionMap Set.inter_subset_right : C(↥(U ∩ V), V)).comp hfI)
    {k : ℕ} {γ : singularCohomologyB R X A (k + 1)} {g : singularCohomologyB R ↥(U ∩ V) A k}
    (h : IsMayerVietorisLift U V γ g) :
    IsMayerVietorisLift U' V' (singularCohomologyB.map R A (k + 1) f γ)
      (singularCohomologyB.map R A k hfI g) := by
  obtain ⟨φ, a, b, c, rfl, rfl, ha, hb, hc⟩ := h
  refine ⟨singularCocycleMap R A (k + 1) f φ, singularCochainMap R A k hfU a,
    singularCochainMap R A k hfV b, singularCocycleMap R A k hfI c, rfl, rfl, ?_, ?_, ?_⟩
  · rw [← singularCochainMap_singularCoboundary, ha, coe_singularCocycleMap,
      ← LinearMap.comp_apply, ← singularCochainMap_comp, eU, singularCochainMap_comp,
      LinearMap.comp_apply]
  · rw [← singularCochainMap_singularCoboundary, hb, coe_singularCocycleMap,
      ← LinearMap.comp_apply, ← singularCochainMap_comp, eV, singularCochainMap_comp,
      LinearMap.comp_apply]
  · rw [← LinearMap.comp_apply, ← singularCochainMap_comp, eIU, singularCochainMap_comp,
      LinearMap.comp_apply, ← LinearMap.comp_apply (singularCochainMap R A k (inclusionMap
        Set.inter_subset_right)), ← singularCochainMap_comp, eIV, singularCochainMap_comp,
      LinearMap.comp_apply, ← map_sub, hc, coe_singularCocycleMap]

/-- The coboundary of the cup product of a cocycle and a cochain. -/
theorem singularCoboundary_cochainCup_cocycle {m k : ℕ} {w : singularCochain X R m}
    (hw : w ∈ singularCocyclesB R X R m) (a : singularCochain X R k) :
    singularCoboundary R X R (m + k) (cochainCup (LinearMap.mul R R) m k w a) =
      (-1 : R) ^ m • (cochainCup (LinearMap.mul R R) m (k + 1) w (singularCoboundary R X R k a) :
        singularCochain X R (m + k + 1)) := by
  rw [cochainCup_eq_cochainCupAux, singularCoboundary_cochainCupAux,
    mem_singularCocycles_iff.1 hw, cochainCup_eq_cochainCupAux]
  funext σ
  simp [cochainCupAux_apply, zsmul_eq_mul]
  rfl

/-- The connecting relation commutes with the cup product by a class of the space on the left, up
to the sign of its degree. -/
theorem IsMayerVietorisLift.cup_left {k m : ℕ} {γ : singularCohomologyB R X R (k + 1)}
    {g : singularCohomologyB R ↥(U ∩ V) R k} (h : IsMayerVietorisLift U V γ g)
    (β : singularCohomologyB R X R m) :
    IsMayerVietorisLift U V
      ((-1 : R) ^ m • cupProductB (LinearMap.mul R R) β γ :
        singularCohomologyB R X R (m + k + 1))
      (cupProductB (LinearMap.mul R R)
        (singularCohomologyB.map R R m (subsetInclusion (U ∩ V)) β) g) := by
  obtain ⟨φ, a, b, c, rfl, rfl, ha, hb, hc⟩ := h
  obtain ⟨w, rfl⟩ := singularCohomologyB.exists_mk_eq β
  let ψ : singularCochain X R (m + (k + 1)) :=
    cochainCup (LinearMap.mul R R) m (k + 1) w.1 φ.1
  let χ : singularCocyclesB R X R (m + (k + 1)) :=
    ⟨ψ, cochainCup_mem_singularCocycles (LinearMap.mul R R) w.2 φ.2⟩
  let ψ' : singularCocyclesB R X R (m + k + 1) := (-1 : R) ^ m • χ
  refine ⟨ψ', cochainCup (LinearMap.mul R R) m k
      (singularCochainMap R R m (subsetInclusion U) w.1) a,
    cochainCup (LinearMap.mul R R) m k (singularCochainMap R R m (subsetInclusion V) w.1) b,
    ⟨cochainCup (LinearMap.mul R R) m k
      (singularCochainMap R R m (subsetInclusion (U ∩ V)) w.1) c.1,
      cochainCup_mem_singularCocycles (LinearMap.mul R R)
        (singularCocycleMap R R m (subsetInclusion (U ∩ V)) w).2 c.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact Submodule.Quotient.mk_smul _ _ _
  · rfl
  · refine (singularCoboundary_cochainCup_cocycle
      (singularCocycleMap R R m (subsetInclusion U) w).2 a).trans ?_
    rw [ha]
    rfl
  · refine (singularCoboundary_cochainCup_cocycle
      (singularCocycleMap R R m (subsetInclusion V) w).2 b).trans ?_
    rw [hb]
    rfl
  · show _ = cochainCup (LinearMap.mul R R) m k
      (singularCochainMap R R m (subsetInclusion (U ∩ V)) w.1) c.1
    rw [← hc, map_sub]
    rfl

end AlgebraicTopology

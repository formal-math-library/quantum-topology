/-
The classes of a group of products of classes of a space.
-/
import Canon.Lemmas.EilenbergMacLane.Comparison
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SimplicialClasses

/-!
# The classes of a group respect products

The class of a group of a class of a space, along a simplicial model of the group, takes the cup
product with a class of even degree to the product of the classes of the group, and the unit to the
unit: a product of a cocycle with a coboundary is a coboundary.

## Main results

* `StableMappingClass.Recon.groupClass_mul`, `StableMappingClass.Recon.groupClass_one`.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology DirectSum
open StableMappingClass.Classifying
open groupCohomology.TrivialCup (mulAt)

noncomputable section

namespace StableMappingClass.Recon

section Cup

variable {k : Type} [CommRing k] {S : SSet.{0}}

/-- A coboundary times a cocycle is a coboundary. -/
theorem cup_mem_coboundaries_left {p q N : ℕ} (hN : p + q = N) {a : S _⦋p⦌ → k}
    (ha : a ∈ coboundaries k S p) {b : S _⦋q⦌ → k} (hb : dCochain k S q b = 0) :
    cochainCupAux (LinearMap.mul k k) p q N a b ∈ coboundaries k S N := by
  cases p with
  | zero =>
    rw [(Submodule.mem_bot k).1 ha, map_zero, LinearMap.zero_apply]
    exact Submodule.zero_mem _
  | succ p =>
    obtain rfl : N = p + q + 1 := by omega
    obtain ⟨H, rfl⟩ := mem_coboundaries_succ.1 ha
    exact mem_coboundaries_succ.2 ⟨_, dCochain_cup_cocycle_right rfl H hb⟩

/-- A cocycle of even degree times a coboundary is a coboundary. -/
theorem cup_mem_coboundaries_right {p q N : ℕ} (hN : p + q = N) (hp : Even p) {a : S _⦋p⦌ → k}
    (ha : dCochain k S p a = 0) {b : S _⦋q⦌ → k} (hb : b ∈ coboundaries k S q) :
    cochainCupAux (LinearMap.mul k k) p q N a b ∈ coboundaries k S N := by
  cases q with
  | zero =>
    rw [(Submodule.mem_bot k).1 hb, map_zero]
    exact Submodule.zero_mem _
  | succ q =>
    obtain rfl : N = p + q + 1 := by omega
    obtain ⟨H, rfl⟩ := mem_coboundaries_succ.1 hb
    exact mem_coboundaries_succ.2 ⟨_, dCochain_cup_cocycle_left rfl hp ha H⟩

/-- Products of cohomologous cocycles are cohomologous, the first of even degree. -/
theorem cup_sub_mem_coboundaries {p q N : ℕ} (hN : p + q = N) (hp : Even p)
    {a a' : S _⦋p⦌ → k} {b b' : S _⦋q⦌ → k} (ha' : dCochain k S p a' = 0)
    (hb : dCochain k S q b = 0) (haa' : a - a' ∈ coboundaries k S p)
    (hbb' : b - b' ∈ coboundaries k S q) :
    cochainCupAux (LinearMap.mul k k) p q N a b - cochainCupAux (LinearMap.mul k k) p q N a' b' ∈
      coboundaries k S N := by
  have h := Submodule.add_mem _ (cup_mem_coboundaries_left hN haa' hb)
    (cup_mem_coboundaries_right hN hp ha' hbb')
  rwa [map_sub, map_sub, LinearMap.sub_apply, sub_add_sub_cancel] at h

end Cup

variable {G : Type} [Group G] {X : SSet.{0}} {f : X ⟶ barSSet G} {Y : Type} [TopologicalSpace Y]

/-- Cocycles representing a class of the space and its class of the group. -/
theorem groupClass_of_mk (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) {n : ℕ} (φ : singularCocyclesB ℂ Y ℂ n)
    (z : groupCohomology.cocycles (Rep.trivial ℂ G ℂ) n)
    (h : groupClass hf g n (ComplexCohomology.of n (Submodule.Quotient.mk φ)) =
      groupCohomology.π _ n z) :
    cochainMap ℂ g n φ.1 -
        cochainMap ℂ f n (barCochain ℂ n (groupCohomology.iCocycles (Rep.trivial ℂ G ℂ) n z)) ∈
      coboundaries ℂ X n := by
  rw [groupClass_eq_iff, simplicialClass_of_mk, barClass_π] at h
  exact (classOf_eq_iff (a := cocycleMap g n (simplicialCocycle n φ))
    (b := cocycleMap f n (barCocycle n z))).1 h

/-- **The class of the group of a product** with a class of even degree. -/
theorem groupClass_mul (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) {p q : ℕ} (hp : Even p)
    (a : singularCohomologyB ℂ Y ℂ p) (b : singularCohomologyB ℂ Y ℂ q) :
    groupClass hf g (p + q)
        (ComplexCohomology.of (p + q) (GradedMonoid.GMul.mul (A := fun n =>
          singularCohomologyB ℂ Y ℂ n) a b)) =
      groupCohomology.trivialCup p q (groupClass hf g p (ComplexCohomology.of p a))
        (groupClass hf g q (ComplexCohomology.of q b)) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  obtain ⟨z, hz⟩ := exists_π_eq (groupClass hf g p
    (ComplexCohomology.of p (Submodule.Quotient.mk φ)))
  obtain ⟨w, hw⟩ := exists_π_eq (groupClass hf g q
    (ComplexCohomology.of q (Submodule.Quotient.mk ψ)))
  rw [← hz, ← hw, EilenbergMacLane.trivialCup_π_cocycles, groupClass_eq_iff,
    show GradedMonoid.GMul.mul (A := fun n => singularCohomologyB ℂ Y ℂ n)
        (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk ⟨_, cochainCup_mem_singularCocycles (LinearMap.mul ℂ ℂ) φ.2 ψ.2⟩
      from cupProductB_mk_mk _ φ ψ,
    simplicialClass_of_mk, barClass_π]
  refine (classOf_eq_iff (a := cocycleMap g _ (simplicialCocycle _ _))
    (b := cocycleMap f _ (barCocycle _ (groupCohomology.cocycleMul z w)))).2 ?_
  have h := cup_sub_mem_coboundaries (N := p + q) rfl hp
    (mem_cocycles.1 (cocycleMap f p (barCocycle p z)).2)
    (mem_cocycles.1 (cocycleMap g q (simplicialCocycle q ψ)).2)
    (groupClass_of_mk hf g φ z hz.symm) (groupClass_of_mk hf g ψ w hw.symm)
  convert h using 2
  · exact (cochainMap_cochainCupAux g p q (p + q) φ.1 ψ.1)
  · show cochainMap ℂ f (p + q)
      (barCochain ℂ (p + q) (groupCohomology.iCocycles (Rep.trivial ℂ G ℂ) (p + q) _)) = _
    rw [groupCohomology.iCocycles_cocycleMul, barCochain_mulAt, cochainMap_cochainCupAux]
    rfl

/-- **The class of the group of the unit.** -/
theorem groupClass_one (hf : ∀ n, Function.Bijective (cohomologyMap ℂ f n))
    (g : X ⟶ TopCat.toSSet.obj (TopCat.of Y)) :
    groupClass hf g 0 (ComplexCohomology.of 0
        (GradedMonoid.GOne.one (A := fun n => singularCohomologyB ℂ Y ℂ n))) =
      groupCohomology.π _ 0 (groupCohomology.cocyclesMk (A := Rep.trivial ℂ G ℂ) (fun _ => (1 : ℂ))
        (groupCohomology.TrivialCup.d_const ℂ G 1)) := by
  rw [groupClass_eq_iff, show GradedMonoid.GOne.one (A := fun n => singularCohomologyB ℂ Y ℂ n) =
    Submodule.Quotient.mk (constantCocycle ℂ Y (1 : ℂ)) from rfl, simplicialClass_of_mk, barClass_π]
  refine congrArg classOf (Subtype.ext (funext fun s => ?_))
  show (1 : ℂ) = groupCohomology.iCocycles (Rep.trivial ℂ G ℂ) 0 _ _
  rw [groupCohomology.iCocycles_mk]

end StableMappingClass.Recon

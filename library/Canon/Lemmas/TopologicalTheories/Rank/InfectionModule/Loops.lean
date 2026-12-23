/-
Loops of the circle and of the torus, and loops carrying the first homology.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Interface
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Loops and first homology

The fundamental group of the circle consists of the powers of its loop, that of the torus of the
products of powers of its two loops. A loop which is bijective on first homology gives a degree
of the fundamental group, which determines every element up to commutators.

## Main results

* `FarTopology.Rank.InfectionModule.exists_eq_zpow_mul_zpow`: loops of the torus.
* `FarTopology.Rank.InfectionModule.exists_degree`: the degree.
-/

open CategoryTheory AlgebraicTopology Function Multiplicative

noncomputable section

namespace FarTopology.Rank.InfectionModule

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The class of the standard loop of the circle. -/
def circleClass : FundamentalGroup Circle 1 := loopClass (ContinuousMap.id Circle)

/-- The class of a loop is the image of that of the standard loop. -/
theorem map_circleClass (f : C(Circle, X)) :
    FundamentalGroup.map f 1 circleClass = loopClass f :=
  rfl

/-- The class of a loop is natural. -/
theorem map_loopClass (g : C(X, Y)) (α : C(Circle, X)) :
    FundamentalGroup.map g (α 1) (loopClass α) = loopClass (g.comp α) := by
  rw [← map_circleClass, ← map_circleClass, FundamentalGroup.map_comp_apply]

/-- The class of a constant loop. -/
theorem loopClass_const (x : X) : loopClass (ContinuousMap.const Circle x) = 1 :=
  congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))
    (Path.ext (funext fun _ => rfl) : _ = Path.refl x)

/-- The standard loop has degree one. -/
theorem fundamentalGroupEquiv_circleClass :
    Circle.fundamentalGroupEquiv 1 circleClass = ofAdd 1 :=
  Circle.fundamentalGroupEquiv_circleClass_id

/-- The classes of loops of the circle are powers of the standard one. -/
theorem exists_eq_zpow (g : FundamentalGroup Circle 1) :
    ∃ n : ℤ, g = circleClass ^ n :=
  ⟨(Circle.fundamentalGroupEquiv 1 g).toAdd, (Circle.fundamentalGroupEquiv 1).injective <| by
    rw [map_zpow, fundamentalGroupEquiv_circleClass, ← ofAdd_zsmul, zsmul_one, Int.cast_id,
      ofAdd_toAdd]⟩

/-- The first loop of the torus. -/
abbrev longitude : C(Circle, Circle × Circle) := FundamentalGroup.sliceLeft 1

/-- The second loop of the torus. -/
abbrev meridian : C(Circle, Circle × Circle) := FundamentalGroup.sliceRight 1

/-- The class of the first loop of the torus. -/
def longitudeClass : FundamentalGroup (Circle × Circle) (1, 1) :=
  FundamentalGroup.map longitude 1 circleClass

/-- The class of the second loop of the torus. -/
def meridianClass : FundamentalGroup (Circle × Circle) (1, 1) :=
  FundamentalGroup.map meridian 1 circleClass

/-- The image of the first loop of the torus. -/
theorem map_longitudeClass (t : C(Circle × Circle, X)) :
    FundamentalGroup.map t (1, 1) longitudeClass = loopClass (t.comp longitude) :=
  (congrArg (FundamentalGroup.map t (1, 1)) (map_circleClass longitude)).trans
    (map_loopClass t longitude)

/-- The image of the second loop of the torus. -/
theorem map_meridianClass (t : C(Circle × Circle, X)) :
    FundamentalGroup.map t (1, 1) meridianClass = loopClass (t.comp meridian) :=
  (congrArg (FundamentalGroup.map t (1, 1)) (map_circleClass meridian)).trans
    (map_loopClass t meridian)

/-- The classes of loops of the torus are products of powers of the two loops. -/
theorem exists_eq_zpow_mul_zpow (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    ∃ a b : ℤ, g = longitudeClass ^ a * meridianClass ^ b := by
  obtain ⟨a, ha⟩ := exists_eq_zpow (FundamentalGroup.prodMulEquiv 1 1 g).1
  obtain ⟨b, hb⟩ := exists_eq_zpow (FundamentalGroup.prodMulEquiv 1 1 g).2
  refine ⟨a, b, (FundamentalGroup.prodMulEquiv (1 : Circle) (1 : Circle)).injective ?_⟩
  have hl : FundamentalGroup.prodMulEquiv 1 1 longitudeClass = (circleClass, 1) :=
    FundamentalGroup.prodMulEquiv_map_inl (1 : Circle) (1 : Circle) _
  have hm : FundamentalGroup.prodMulEquiv 1 1 meridianClass = (1, circleClass) :=
    FundamentalGroup.prodMulEquiv_map_inr (1 : Circle) (1 : Circle) _
  rw [map_mul, map_zpow, map_zpow, hl, hm, Prod.pow_mk, Prod.pow_mk, Prod.mk_mul_mk, one_zpow,
    one_zpow, mul_one, one_mul, ← ha, ← hb]

/-- A homomorphism with commuting values kills the commutators. -/
theorem map_eq_one_of_mem_commutator {G H : Type*} [Group G] [Group H] {φ : G →* H}
    (hφ : ∀ g g', Commute (φ g) (φ g')) {g : G} (hg : g ∈ commutator G) : φ g = 1 := by
  suffices h : commutator G ≤ φ.ker from h hg
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨a, b, rfl⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker, map_commutatorElement,
    commutatorElement_eq_one_iff_commute]
  exact hφ a b

/-- The scalars of homology. -/
private abbrev coeff : ModuleCat.{0} ℤ := ModuleCat.of ℤ (ULift.{0} ℤ)

/-- Loops dying under a map injective on first homology are products of commutators. -/
theorem mem_commutator_of_map_eq_one [PathConnectedSpace X] (f : C(X, Y))
    (hf : Injective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)))
    {x : X} {g : FundamentalGroup X x} (hg : FundamentalGroup.map f x g = 1) :
    g ∈ commutator (FundamentalGroup X x) := by
  rw [← Hurewicz.loopClass_eq_zero_iff (B₀ := coeff) (ULift.moduleEquiv (R := ℤ) (M := ℤ)) x]
  refine hf ((Hurewicz.loopClass_map _ f x (Additive.ofMul g)).trans ?_)
  rw [toMul_ofMul, hg, ofMul_one, map_zero, map_zero]

/-- **The degree.** A loop which is bijective on first homology has a degree of value one on it,
which determines every element up to commutators. -/
theorem exists_degree [PathConnectedSpace X] (c : C(Circle, X))
    (hc : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom c))) :
    ∃ χ : FundamentalGroup X (c 1) →* Multiplicative ℤ, χ (loopClass c) = ofAdd 1 ∧
      ∀ g, g * (loopClass c ^ (χ g).toAdd)⁻¹ ∈ commutator (FundamentalGroup X (c 1)) := by
  let ψ := ULift.moduleEquiv (R := ℤ) (M := ℤ)
  let h₀ := Hurewicz.loopClass (A₀ := coeff) ψ (1 : Circle)
  let h₁ := Hurewicz.loopClass (A₀ := coeff) ψ (c 1)
  have hnat : ∀ n : ℤ, h₁ (Additive.ofMul (loopClass c ^ n)) =
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj coeff).map (TopCat.ofHom c)).hom
        (h₀ (Additive.ofMul (circleClass ^ n))) := fun n => by
    simp only [h₀, h₁]
    have h := Hurewicz.loopClass_map (A₀ := coeff) ψ c (1 : Circle)
      (Additive.ofMul (circleClass ^ n))
    rw [toMul_ofMul, MonoidHom.map_zpow, map_circleClass] at h
    exact h.symm
  let e : Multiplicative ℤ →* Abelianization (FundamentalGroup X (c 1)) :=
    zpowersHom _ (Abelianization.of (loopClass c))
  have he : ∀ n : ℤ, e (ofAdd n) = Abelianization.of (loopClass c ^ n) := fun n => by
    rw [map_zpow]
    rfl
  have hbij : Bijective e := by
    refine ⟨(injective_iff_map_eq_one e).2 fun n hn => ?_, fun q => ?_⟩
    · rw [← ofAdd_toAdd n, he, ← map_one Abelianization.of,
        ← Hurewicz.loopClass_eq_iff (B₀ := coeff) ψ, ofMul_one, map_zero] at hn
      have h0 := hc.1 (((hnat n.toAdd).symm.trans hn).trans (map_zero _).symm)
      rw [show h₀ = Hurewicz.loopClass ψ 1 from rfl,
        Hurewicz.loopClass_eq_zero_iff (B₀ := coeff) ψ] at h0
      have h := map_eq_one_of_mem_commutator
        (φ := (Circle.fundamentalGroupEquiv 1).toMonoidHom) (fun _ _ => mul_comm _ _) h0
      rwa [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_zpow,
        fundamentalGroupEquiv_circleClass, ← ofAdd_zsmul, zsmul_one, Int.cast_id,
        ofAdd_toAdd] at h
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨v, hv⟩ := hc.2 (h₁ (Additive.ofMul g))
      obtain ⟨a, rfl⟩ := Hurewicz.loopClass_surjective (B₀ := coeff) ψ (1 : Circle) v
      obtain ⟨n, hn⟩ := exists_eq_zpow a.toMul
      refine ⟨ofAdd n, (he n).trans ?_⟩
      refine (Hurewicz.loopClass_eq_iff (B₀ := coeff) ψ (c 1) _ _).1 ?_
      rw [← hv, ← ofMul_toMul a, hn]
      exact hnat n
  let E := MulEquiv.ofBijective e hbij
  refine ⟨E.symm.toMonoidHom.comp Abelianization.of, ?_, fun g => ?_⟩
  · refine E.injective ((E.apply_symm_apply _).trans ?_)
    exact ((he 1).trans (by rw [zpow_one])).symm
  · have h : Abelianization.of g = Abelianization.of
        (loopClass c ^ ((E.symm (Abelianization.of g)).toAdd)) := by
      rw [← he, ofAdd_toAdd]
      exact (E.apply_symm_apply _).symm
    refine (QuotientGroup.eq_one_iff _).1 ?_
    show Abelianization.of (g * _) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact h

end FarTopology.Rank.InfectionModule

end

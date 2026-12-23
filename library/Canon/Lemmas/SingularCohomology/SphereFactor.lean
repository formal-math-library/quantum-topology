/-
Classes of spheres: the cohomology of a product with a sphere.
-/
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.ClosedMayerVietoris
import Canon.Lemmas.SingularCohomology.Connecting
import Mathlib.Topology.Homotopy.Contractible

/-!
# Cohomology of products with a sphere

A class `x` of degree `d` of a pointed space `S` is a *sphere class* when for every space `Y`
every class of `Y × S` is `p* α + p* β ⌣ q* x` with `β` unique.  Two contractible open sets with
intersection carrying a sphere class of degree `d` give one of degree `d + 1`: every class that
vanishes at the base point is the connecting image of a class of `Y × (U ∩ V)`.  The two-point
space carries one of degree `0`, so each sphere carries one of its dimension.  No computation of
the cohomology of the sphere itself is needed.

## Main definitions

* `AlgebraicTopology.IsSphereClass R d x e`: the property.

## Main results

* `AlgebraicTopology.IsSphereClass.exists_bool`: the two-point space.
* `AlgebraicTopology.IsSphereClass.exists_suspension`: the inductive step.
* `AlgebraicTopology.IsSphereClass.exists_of_homotopyEquiv`: invariance.
* `AlgebraicTopology.IsSphereClass.subsingleton`: a sphere has cohomology only in two degrees.
-/

universe u w

open CategoryTheory Simplicial Opposite

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R]

/-- The first projection of a product. -/
abbrev prodProjFst (Y S : Type u) [TopologicalSpace Y] [TopologicalSpace S] : C(Y × S, Y) :=
  ContinuousMap.fst

/-- The second projection of a product. -/
abbrev prodProjSnd (Y S : Type u) [TopologicalSpace Y] [TopologicalSpace S] : C(Y × S, S) :=
  ContinuousMap.snd

/-- The section of the first projection at a point of the second factor. -/
abbrev prodSection (Y : Type u) [TopologicalSpace Y] {S : Type u} [TopologicalSpace S] (e : S) :
    C(Y, Y × S) :=
  (ContinuousMap.id Y).prodMk (ContinuousMap.const Y e)

/-- A class `x` of degree `d` of the space `S` with base point `e` is a sphere class: it vanishes
at `e`, below degree `d` a product with `S` has only the classes of the first factor, and in
degree `m + d` every class of `Y × S` is `p* α + p* β ⌣ q* x`, with `β` unique. -/
structure IsSphereClass (R : Type w) [CommRing R] (d : ℕ) {S : Type u} [TopologicalSpace S]
    (x : singularCohomologyB R S R d) (e : S) : Prop where
  /-- The class vanishes at the base point. -/
  map_point : ∀ (Y : Type u) [TopologicalSpace Y],
    singularCohomologyB.map R R d (ContinuousMap.const Y e) x = 0
  /-- Below the degree of the class only the first factor contributes. -/
  low : ∀ (Y : Type u) [TopologicalSpace Y] (j : ℕ), j < d →
    Function.Surjective (singularCohomologyB.map R R j (prodProjFst Y S))
  /-- Every class is a combination. -/
  exists_eq : ∀ (Y : Type u) [TopologicalSpace Y] (m : ℕ)
    (γ : singularCohomologyB R (Y × S) R (m + d)),
    ∃ (α : singularCohomologyB R Y R (m + d)) (β : singularCohomologyB R Y R m),
      singularCohomologyB.map R R (m + d) (prodProjFst Y S) α +
        cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R m (prodProjFst Y S) β)
          (singularCohomologyB.map R R d (prodProjSnd Y S) x) = γ
  /-- The coefficient of the class is unique. -/
  unique : ∀ (Y : Type u) [TopologicalSpace Y] (m : ℕ)
    (α : singularCohomologyB R Y R (m + d)) (β : singularCohomologyB R Y R m),
      singularCohomologyB.map R R (m + d) (prodProjFst Y S) α +
        cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R m (prodProjFst Y S) β)
          (singularCohomologyB.map R R d (prodProjSnd Y S) x) = 0 → β = 0

/-- Cup products are natural. -/
theorem singularCohomologyB.map_cupProductB {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {p q : ℕ} (f : C(X, Y)) (a : singularCohomologyB R Y R p)
    (b : singularCohomologyB R Y R q) :
    singularCohomologyB.map R R (p + q) f (cupProductB (LinearMap.mul R R) a b) =
      cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R p f a)
        (singularCohomologyB.map R R q f b) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
  rfl

/-- Pulling back twice is pulling back along the composite. -/
theorem singularCohomologyB.map_map {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (n : ℕ) (g : C(Y, Z)) (f : C(X, Y))
    (a : singularCohomologyB R Z R n) :
    singularCohomologyB.map R R n f (singularCohomologyB.map R R n g a) =
      singularCohomologyB.map R R n (g.comp f) a := by
  rw [singularCohomologyB.map_comp]
  rfl

/-- Homotopic maps pull a class back to the same class. -/
theorem singularCohomologyB.map_apply_eq_of_homotopic {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (n : ℕ) {f g : C(X, Y)} (h : f.Homotopic g)
    (a : singularCohomologyB R Y R n) :
    singularCohomologyB.map R R n f a = singularCohomologyB.map R R n g a := by
  rw [singularCohomologyB.map_eq_of_homotopic R R n h]

/-- A sphere class is carried by a homotopy equivalence. -/
theorem IsSphereClass.exists_of_homotopyEquiv {d : ℕ} {S T : Type u} [TopologicalSpace S]
    [TopologicalSpace T] {x : singularCohomologyB R S R d} {e : S} (hx : IsSphereClass R d x e)
    (h : ContinuousMap.HomotopyEquiv S T) :
    ∃ x' : singularCohomologyB R T R d, IsSphereClass R d x' (h.toFun e) := by
  refine ⟨singularCohomologyB.map R R d h.invFun x, ?_, ?_, ?_, ?_⟩
  · intro Y _
    rw [singularCohomologyB.map_map]
    obtain ⟨H⟩ := h.left_inv
    refine (singularCohomologyB.map_apply_eq_of_homotopic d ?_ x).trans (hx.map_point Y)
    exact ⟨{ toFun := fun q => H (q.1, e)
             continuous_toFun := by fun_prop
             map_zero_left := fun _ => H.map_zero_left e
             map_one_left := fun _ => H.map_one_left e }⟩
  · intro Y _ j hj γ
    let E := (ContinuousMap.HomotopyEquiv.refl Y).prodCongr h
    obtain ⟨α, hα⟩ := hx.low Y j hj (singularCohomologyB.map R R j E.toFun γ)
    refine ⟨α, (singularCohomologyB.equivOfHomotopyEquiv R R j E).injective ?_⟩
    rw [singularCohomologyB.equivOfHomotopyEquiv_apply,
      singularCohomologyB.equivOfHomotopyEquiv_apply, singularCohomologyB.map_map, ← hα]
    rfl
  · intro Y _ m γ
    let E := (ContinuousMap.HomotopyEquiv.refl Y).prodCongr h
    obtain ⟨α, β, hαβ⟩ := hx.exists_eq Y m (singularCohomologyB.map R R (m + d) E.toFun γ)
    refine ⟨α, β, (singularCohomologyB.equivOfHomotopyEquiv R R (m + d) E).injective ?_⟩
    rw [singularCohomologyB.equivOfHomotopyEquiv_apply,
      singularCohomologyB.equivOfHomotopyEquiv_apply, map_add,
      singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
      singularCohomologyB.map_map, singularCohomologyB.map_map, singularCohomologyB.map_map,
      ← hαβ]
    refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
    exact singularCohomologyB.map_apply_eq_of_homotopic d
      (h.left_inv.comp (ContinuousMap.Homotopic.refl (prodProjSnd Y S))) x
  · intro Y _ m α β hαβ
    let E := (ContinuousMap.HomotopyEquiv.refl Y).prodCongr h
    refine hx.unique Y m α β ?_
    have e' := congrArg (singularCohomologyB.map R R (m + d) E.toFun) hαβ
    rw [map_zero, map_add, singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
      singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map] at e'
    refine Eq.trans ?_ e'
    refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
    exact (singularCohomologyB.map_apply_eq_of_homotopic d
      (h.left_inv.comp (ContinuousMap.Homotopic.refl (prodProjSnd Y S))) x).symm

/-- A class of a product with a contractible space is pulled back from the first factor. -/
theorem singularCohomologyB.eq_map_fst_of_contractible {Y U : Type u} [TopologicalSpace Y]
    [TopologicalSpace U] [ContractibleSpace U] (e : U) (n : ℕ)
    (γ : singularCohomologyB R (Y × U) R n) :
    singularCohomologyB.map R R n (prodProjFst Y U)
      (singularCohomologyB.map R R n (prodSection Y e) γ) = γ := by
  rw [singularCohomologyB.map_map]
  obtain ⟨c, hc⟩ := id_nullhomotopic U
  have hce : (ContinuousMap.const U e).Homotopic (ContinuousMap.id U) := by
    refine (ContinuousMap.Homotopic.trans ?_ hc.symm)
    exact hc.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const U e))
  obtain ⟨H⟩ := hce
  refine (singularCohomologyB.map_apply_eq_of_homotopic n ?_ γ).trans
    (LinearMap.congr_fun (singularCohomologyB.map_id R R n) γ)
  exact ⟨{ toFun := fun q => (q.2.1, H (q.1, q.2.2))
           continuous_toFun := by fun_prop
           map_zero_left := fun p => Prod.ext rfl (H.map_zero_left p.2)
           map_one_left := fun p => Prod.ext rfl (H.map_one_left p.2) }⟩

section Bool

variable (R)

/-- The class of degree zero of the two-point space with the value `1` at `true` and `0` at
`false`. -/
def boolClass : singularCohomologyB R (ULift.{u} Bool) R 0 :=
  (singularCohomologyZeroEquivFun R (ULift.{u} Bool) R
    fun x y h => eq_of_joined_of_totallyDisconnectedSpace x y h).symm
      fun b => if b.down then 1 else 0

/-- The value of the class of the two-point space at a point. -/
theorem exists_cocycle_boolClass :
    ∃ c : singularCocyclesB R (ULift.{u} Bool) R 0, Submodule.Quotient.mk c = boolClass R ∧
      ∀ b, (c : singularCochain (ULift.{u} Bool) R 0) (SingularSimplex.vertexAt b) =
        if b.down then 1 else 0 := by
  obtain ⟨c, hc⟩ := singularCohomologyB.exists_mk_eq (boolClass.{u} R)
  refine ⟨c, hc, fun b => ?_⟩
  have h := congrArg (singularCohomologyZeroEquivFun R (ULift.{u} Bool) R
    fun x y h => eq_of_joined_of_totallyDisconnectedSpace x y h) hc
  rw [boolClass, LinearEquiv.apply_symm_apply] at h
  exact (singularCohomologyZeroEquivFun_mk _ c b).symm.trans (congrFun h b)

/-- The class of the two-point space pulls back along a constant map to a constant. -/
theorem map_const_boolClass (Y : Type u) [TopologicalSpace Y] (b : ULift.{u} Bool) :
    singularCohomologyB.map R R 0 (ContinuousMap.const Y b) (boolClass R) =
      (Submodule.Quotient.mk (constantCocycle R Y (if b.down then (1 : R) else 0)) :
        singularCohomologyB R Y R 0) := by
  obtain ⟨c, hc, hv⟩ := exists_cocycle_boolClass.{u} R
  rw [← hc, singularCohomologyB.map_mk]
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun σ => ?_))
  rw [coe_singularCocycleMap, singularCochainMap_apply, constantCocycle_apply, ← hv b]
  exact congrArg _ (SingularSimplex.ext_toMap fun t => rfl)

/-- The two halves of a product with the two-point space. -/
def boolHalf (Y : Type u) (b : ULift.{u} Bool) : Set (Y × ULift.{u} Bool) :=
  {p | p.2 = b}

/-- A half of a product with the two-point space is the first factor. -/
def boolHalfHomeomorph (Y : Type u) [TopologicalSpace Y] (b : ULift.{u} Bool) :
    boolHalf Y b ≃ₜ Y where
  toFun p := p.1.1
  invFun y := ⟨(y, b), rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl p.2.symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Restriction to a half is restriction along the section at that point. -/
theorem map_boolHalf_eq_zero {Y : Type u} [TopologicalSpace Y] (b : ULift.{u} Bool) {n : ℕ}
    {γ : singularCohomologyB R (Y × ULift.{u} Bool) R n}
    (h : singularCohomologyB.map R R n (prodSection Y b) γ = 0) :
    singularCohomologyB.map R R n (subsetInclusion (boolHalf Y b)) γ = 0 := by
  refine (singularCohomologyB.equivOfHomotopyEquiv R R n
    (boolHalfHomeomorph Y b).symm.toHomotopyEquiv).injective ?_
  rw [singularCohomologyB.equivOfHomotopyEquiv_apply, singularCohomologyB.map_map, map_zero]
  exact h

/-- A class of a product with the two-point space that vanishes on both points is zero. -/
theorem eq_zero_of_map_bool {Y : Type u} [TopologicalSpace Y] {n : ℕ}
    {γ : singularCohomologyB R (Y × ULift.{u} Bool) R n}
    (h : ∀ b, singularCohomologyB.map R R n (prodSection Y b) γ = 0) : γ = 0 := by
  have ho : ∀ b, IsOpen (boolHalf Y b) := fun b =>
    (isOpen_discrete {b}).preimage continuous_snd
  have hcov : boolHalf Y ⟨true⟩ ∪ boolHalf Y ⟨false⟩ = Set.univ :=
    Set.eq_univ_iff_forall.2 fun p => by
      rcases p with ⟨y, ⟨_ | _⟩⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
  cases n with
  | zero =>
    exact singularCohomologyB.eq_zero_of_openCover_zero (ho _) (ho _) hcov γ
      (map_boolHalf_eq_zero R _ (h _)) (map_boolHalf_eq_zero R _ (h _))
  | succ k =>
    refine singularCohomologyB.eq_zero_of_openCover (ho _) (ho _) hcov (fun g => ⟨0, 0, ?_⟩) γ
      (map_boolHalf_eq_zero R _ (h _)) (map_boolHalf_eq_zero R _ (h _))
    have : IsEmpty ↥(boolHalf Y ⟨true⟩ ∩ boolHalf Y ⟨false⟩) :=
      ⟨fun p => by simpa using congrArg ULift.down (p.2.1.symm.trans p.2.2)⟩
    obtain ⟨c, rfl⟩ := singularCohomologyB.exists_mk_eq g
    rw [map_zero, map_zero, add_zero]
    refine (singularCohomologyB.mk_eq_zero_iff.2 ?_).symm
    have hc : (c : singularCochain ↥(boolHalf Y ⟨true⟩ ∩ boolHalf Y ⟨false⟩) R k) = 0 :=
      funext fun σ => (IsEmpty.false (SingularSimplex.toMap σ (Classical.arbitrary _))).elim
    rw [hc]
    exact zero_mem _

/-- The two-point space has a sphere class of degree zero. -/
theorem IsSphereClass.exists_bool :
    ∃ x : singularCohomologyB R (ULift.{u} Bool) R 0, IsSphereClass R 0 x ⟨false⟩ := by
  have hcup : ∀ (Y : Type u) [TopologicalSpace Y] (m : ℕ)
      (α : singularCohomologyB R Y R (m + 0)) (β : singularCohomologyB R Y R m)
      (b : ULift.{u} Bool),
      singularCohomologyB.map R R (m + 0) (prodSection Y b)
        (singularCohomologyB.map R R (m + 0) (prodProjFst Y (ULift.{u} Bool)) α +
          cupProductB (LinearMap.mul R R)
            (singularCohomologyB.map R R m (prodProjFst Y (ULift.{u} Bool)) β)
            (singularCohomologyB.map R R 0 (prodProjSnd Y (ULift.{u} Bool)) (boolClass R))) =
        α + (if b.down then (1 : R) else 0) • β := by
    intro Y _ m α β b
    rw [map_add, singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
      singularCohomologyB.map_map, singularCohomologyB.map_map]
    have e1 : (prodProjFst Y (ULift.{u} Bool)).comp (prodSection Y b) = ContinuousMap.id Y := rfl
    have e2 : (prodProjSnd Y (ULift.{u} Bool)).comp (prodSection Y b) =
        ContinuousMap.const Y b := rfl
    rw [e1, e2, map_const_boolClass, singularCohomologyB.map_id, LinearMap.id_apply,
      singularCohomologyB.map_id, LinearMap.id_apply]
    refine congrArg (α + ·) ?_
    split_ifs
    · exact (cupProductB_constantCocycle_right _ _ (by simp) β).trans (one_smul _ _).symm
    · rw [zero_smul]
      have h0 : constantCocycle R Y (0 : R) = 0 := Subtype.ext (funext fun _ => rfl)
      rw [h0]
      exact map_zero _
  refine ⟨boolClass R, ?_, fun Y _ j hj => absurd hj (Nat.not_lt_zero j), ?_, ?_⟩
  · intro Y _
    rw [map_const_boolClass]
    refine singularCohomologyB.mk_eq_zero_iff.2 ?_
    exact mem_singularCoboundaries_zero_iff.2 (funext fun σ =>
      (constantCocycle_apply _ σ).trans (if_neg Bool.false_ne_true))
  · intro Y _ m γ
    refine ⟨singularCohomologyB.map R R (m + 0) (prodSection Y ⟨false⟩) γ,
      singularCohomologyB.map R R m (prodSection Y ⟨true⟩) γ -
        singularCohomologyB.map R R (m + 0) (prodSection Y ⟨false⟩) γ, ?_⟩
    refine sub_eq_zero.1 (eq_zero_of_map_bool R fun b => ?_)
    rw [map_sub, hcup]
    rcases b with ⟨_ | _⟩
    · simp
    · simp only [if_true, one_smul]
      exact sub_eq_zero.2 (add_sub_cancel _ _)
  · intro Y _ m α β h
    have h0 := hcup Y m α β ⟨false⟩
    have h1 := hcup Y m α β ⟨true⟩
    rw [h, map_zero] at h0 h1
    simp at h0 h1
    rw [← h0, zero_add] at h1
    exact h1.symm

end Bool

section Step

variable {S : Type u} [TopologicalSpace S]

/-- A class that vanishes at the base point vanishes on the product with a contractible subset. -/
theorem map_preimage_snd_eq_zero {Y : Type u} [TopologicalSpace Y] {W : Set S}
    [ContractibleSpace W] {e : S} (he : e ∈ W) {n : ℕ}
    {γ : singularCohomologyB R (Y × S) R n}
    (h : singularCohomologyB.map R R n (prodSection Y e) γ = 0) :
    singularCohomologyB.map R R n
      (subsetInclusion ((prodProjSnd Y S) ⁻¹' W : Set (Y × S))) γ = 0 := by
  let φ : C(Y × W, ((prodProjSnd Y S) ⁻¹' W : Set (Y × S))) :=
    ⟨fun p => ⟨(p.1, p.2.1), p.2.2⟩, by fun_prop⟩
  let ψ : C(((prodProjSnd Y S) ⁻¹' W : Set (Y × S)), Y × W) :=
    ⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩), by fun_prop⟩
  have hinj : ∀ a : singularCohomologyB R ((prodProjSnd Y S) ⁻¹' W : Set (Y × S)) R n,
      singularCohomologyB.map R R n φ a = 0 → a = 0 := by
    intro a ha
    have e' := congrArg (singularCohomologyB.map R R n ψ) ha
    rw [singularCohomologyB.map_map, map_zero] at e'
    exact (LinearMap.congr_fun (singularCohomologyB.map_id R R n) a).symm.trans e'
  refine hinj _ ?_
  have h0 : singularCohomologyB.map R R n (prodSection Y (⟨e, he⟩ : W))
      (singularCohomologyB.map R R n
        ((subsetInclusion ((prodProjSnd Y S) ⁻¹' W : Set (Y × S))).comp φ) γ) = 0 := by
    rw [singularCohomologyB.map_map]
    exact h
  rw [singularCohomologyB.map_map,
    ← singularCohomologyB.eq_map_fst_of_contractible (⟨e, he⟩ : W) n
      (singularCohomologyB.map R R n
        ((subsetInclusion ((prodProjSnd Y S) ⁻¹' W : Set (Y × S))).comp φ) γ), h0, map_zero]

/-- **The inductive step.**  If the intersection of two contractible open sets covering `S`
carries a sphere class of degree `d`, then `S` carries one of degree `d + 1`. -/
theorem IsSphereClass.exists_suspension {d : ℕ} {U V : Set S} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = Set.univ) [ContractibleSpace U] [ContractibleSpace V]
    {x' : singularCohomologyB R ↥(U ∩ V) R d} {e' : ↥(U ∩ V)} (hx : IsSphereClass R d x' e') :
    ∃ x : singularCohomologyB R S R (d + 1), IsSphereClass R (d + 1) x e'.1 := by
  obtain ⟨x, hxlift⟩ := IsMayerVietorisLift.exists_left hU hV hUV x'
  have hpoint : ∀ (Y : Type u) [TopologicalSpace Y],
      singularCohomologyB.map R R (d + 1) (ContinuousMap.const Y e'.1) x = 0 := by
    intro Y _
    have e : ContinuousMap.const Y e'.1 =
        (subsetInclusion U).comp (ContinuousMap.const Y (⟨e'.1, e'.2.1⟩ : U)) := rfl
    rw [e, singularCohomologyB.map_comp, LinearMap.comp_apply, hxlift.map_left, map_zero]
  refine ⟨x, hpoint, ?_, ?_, ?_⟩
  all_goals intro Y _
  all_goals
    set P : Set (Y × S) := (prodProjSnd Y S) ⁻¹' U with hP
    set Q : Set (Y × S) := (prodProjSnd Y S) ⁻¹' V with hQ
    have hPo : IsOpen P := hU.preimage (map_continuous _)
    have hQo : IsOpen Q := hV.preimage (map_continuous _)
    have hPQ : P ∪ Q = Set.univ := by
      rw [hP, hQ, ← Set.preimage_union, hUV, Set.preimage_univ]
    let ι : C(Y × ↥(U ∩ V), ↥(P ∩ Q)) :=
      ⟨fun p => ⟨(p.1, p.2.1), p.2.2⟩, by fun_prop⟩
    let ι' : C(↥(P ∩ Q), Y × ↥(U ∩ V)) := ⟨fun p => (p.1.1, ⟨p.1.2, p.2⟩), by fun_prop⟩
    have hι : ∀ (j : ℕ) (a b : singularCohomologyB R ↥(P ∩ Q) R j),
        singularCohomologyB.map R R j ι a = singularCohomologyB.map R R j ι b → a = b := by
      intro j a b h
      have h' := congrArg (singularCohomologyB.map R R j ι') h
      rw [singularCohomologyB.map_map, singularCohomologyB.map_map] at h'
      exact (LinearMap.congr_fun (singularCohomologyB.map_id R R j) a).symm.trans
        (h'.trans (LinearMap.congr_fun (singularCohomologyB.map_id R R j) b))
    let pI : C(↥(P ∩ Q), ↥(U ∩ V)) := ⟨fun p => ⟨p.1.2, p.2⟩, by fun_prop⟩
    have hlift : IsMayerVietorisLift P Q
        (singularCohomologyB.map R R (d + 1) (prodProjSnd Y S) x)
        (singularCohomologyB.map R R d pI x') :=
      hxlift.map (prodProjSnd Y S) ⟨fun p => ⟨p.1.2, p.2⟩, by fun_prop⟩
        ⟨fun p => ⟨p.1.2, p.2⟩, by fun_prop⟩ pI rfl rfl rfl rfl
    have hfirst : ∀ (j : ℕ) (a : singularCohomologyB R Y R j)
        (γ : singularCohomologyB R (Y × S) R (j + 1)),
        IsMayerVietorisLift P Q γ (singularCohomologyB.map R R j
          ((prodProjFst Y S).comp (subsetInclusion (P ∩ Q))) a) → γ = 0 := by
      intro j a γ h
      refine IsMayerVietorisLift.eq_zero hPo hQo hPQ
        (singularCohomologyB.map R R j ((prodProjFst Y S).comp (subsetInclusion P)) a) 0 ?_
      rw [map_zero, add_zero, singularCohomologyB.map_map]
      exact h
  -- low degrees
  · intro j hj γ
    refine ⟨singularCohomologyB.map R R j (prodSection Y e'.1) γ, (sub_eq_zero.1 ?_).symm⟩
    have h0 : singularCohomologyB.map R R j (prodSection Y e'.1) (γ - singularCohomologyB.map R R j
        (prodProjFst Y S) (singularCohomologyB.map R R j (prodSection Y e'.1) γ)) = 0 := by
      rw [map_sub, singularCohomologyB.map_map]
      exact sub_eq_zero.2 (LinearMap.congr_fun (singularCohomologyB.map_id R R j) _).symm
    have hγP := map_preimage_snd_eq_zero e'.2.1 h0
    have hγQ := map_preimage_snd_eq_zero e'.2.2 h0
    cases j with
    | zero => exact singularCohomologyB.eq_zero_of_openCover_zero hPo hQo hPQ _ hγP hγQ
    | succ j =>
      obtain ⟨g, hg⟩ := IsMayerVietorisLift.exists_right _ hγP hγQ
      obtain ⟨a, ha⟩ := hx.low Y j (by omega) (singularCohomologyB.map R R j ι g)
      refine hfirst j a _ ?_
      convert hg using 1
      refine hι j _ _ ?_
      rw [singularCohomologyB.map_map, ← ha]
      rfl
  -- existence
  · intro m γ
    set γ₀ := γ - singularCohomologyB.map R R (m + (d + 1)) (prodProjFst Y S)
      (singularCohomologyB.map R R (m + (d + 1)) (prodSection Y e'.1) γ) with hγ₀
    have h0 : singularCohomologyB.map R R (m + (d + 1)) (prodSection Y e'.1) γ₀ = 0 := by
      rw [hγ₀, map_sub, singularCohomologyB.map_map]
      exact sub_eq_zero.2 (LinearMap.congr_fun (singularCohomologyB.map_id R R _) _).symm
    obtain ⟨g, hg⟩ := IsMayerVietorisLift.exists_right (k := m + d) γ₀
      (map_preimage_snd_eq_zero e'.2.1 h0) (map_preimage_snd_eq_zero e'.2.2 h0)
    obtain ⟨α, β, hαβ⟩ := hx.exists_eq Y m (singularCohomologyB.map R R (m + d) ι g)
    refine ⟨singularCohomologyB.map R R (m + (d + 1)) (prodSection Y e'.1) γ,
      (-1 : R) ^ m • β, ?_⟩
    have hcup := hlift.cup_left (singularCohomologyB.map R R m (prodProjFst Y S) β)
    let Z : singularCohomologyB R (Y × S) R (m + (d + 1)) :=
      (-1 : R) ^ m • cupProductB (LinearMap.mul R R)
        (singularCohomologyB.map R R m (prodProjFst Y S) β)
        (singularCohomologyB.map R R (d + 1) (prodProjSnd Y S) x)
    have hdiff : γ₀ + (-1 : R) • Z = 0 := by
      refine hfirst (m + d) α _ ?_
      convert hg.add (hcup.smul (-1)) using 1
      refine hι (m + d) _ _ ?_
      rw [map_add, map_smul, singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
        singularCohomologyB.map_map, singularCohomologyB.map_map, ← hαβ]
      rw [neg_one_smul, singularCohomologyB.map_map]
      exact (add_neg_cancel_right
        (singularCohomologyB.map R R (m + d) (prodProjFst Y ↥(U ∩ V)) α) _).symm
    rw [map_smul, map_smul, LinearMap.smul_apply]
    rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero] at hdiff
    show _ + Z = γ
    rw [← hdiff, hγ₀]
    exact add_sub_cancel _ _
  -- uniqueness
  · intro m α β h
    have hα : α = 0 := by
      have e := congrArg (singularCohomologyB.map R R (m + (d + 1)) (prodSection Y e'.1)) h
      rw [map_zero, map_add, singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
        singularCohomologyB.map_map, singularCohomologyB.map_map] at e
      have e2 : (prodProjSnd Y S).comp (prodSection Y e'.1) = ContinuousMap.const Y e'.1 := rfl
      rw [e2, hpoint, map_zero, add_zero] at e
      exact (LinearMap.congr_fun (singularCohomologyB.map_id R R _) α).symm.trans e
    rw [hα, map_zero, zero_add] at h
    have hcup := hlift.cup_left (singularCohomologyB.map R R m (prodProjFst Y S) β)
    have hz : IsMayerVietorisLift P Q (0 : singularCohomologyB R (Y × S) R (m + d + 1))
        (cupProductB (LinearMap.mul R R) (singularCohomologyB.map R R m (subsetInclusion (P ∩ Q))
          (singularCohomologyB.map R R m (prodProjFst Y S) β))
          (singularCohomologyB.map R R d pI x')) := by
      have e : ((-1 : R) ^ m • cupProductB (LinearMap.mul R R)
          (singularCohomologyB.map R R m (prodProjFst Y S) β)
          (singularCohomologyB.map R R (d + 1) (prodProjSnd Y S) x) :
            singularCohomologyB R (Y × S) R (m + (d + 1))) = 0 := by
        rw [h, smul_zero]
      exact e ▸ hcup
    obtain ⟨a, b, hab⟩ := hz.exists_of_eq_zero
    have e := congrArg (singularCohomologyB.map R R (m + d) ι) hab
    rw [map_add, singularCohomologyB.map_cupProductB, singularCohomologyB.map_map,
      singularCohomologyB.map_map, singularCohomologyB.map_map, singularCohomologyB.map_map,
      singularCohomologyB.map_map] at e
    let φP : C(Y × U, P) := ⟨fun p => ⟨(p.1, p.2.1), p.2.2⟩, by fun_prop⟩
    let φQ : C(Y × V, Q) := ⟨fun p => ⟨(p.1, p.2.1), p.2.2⟩, by fun_prop⟩
    let jU : C(Y × ↥(U ∩ V), Y × U) :=
      (ContinuousMap.id Y).prodMap (inclusionMap Set.inter_subset_left)
    let jV : C(Y × ↥(U ∩ V), Y × V) :=
      (ContinuousMap.id Y).prodMap (inclusionMap Set.inter_subset_right)
    obtain ⟨a', ha'⟩ : ∃ a', singularCohomologyB.map R R (m + d)
        ((inclusionMap Set.inter_subset_left : C(↥(P ∩ Q), P)).comp ι) a =
        singularCohomologyB.map R R (m + d) (prodProjFst Y ↥(U ∩ V)) a' := by
      refine ⟨singularCohomologyB.map R R (m + d) (prodSection Y (⟨e'.1, e'.2.1⟩ : U))
        (singularCohomologyB.map R R (m + d) φP a), ?_⟩
      refine ((singularCohomologyB.map_map (m + d) φP jU a).trans ?_).symm.trans ?_
      · rfl
      conv_lhs => rw [← singularCohomologyB.eq_map_fst_of_contractible (⟨e'.1, e'.2.1⟩ : U)
        (m + d) (singularCohomologyB.map R R (m + d) φP a), singularCohomologyB.map_map]
      rfl
    obtain ⟨b', hb'⟩ : ∃ b', singularCohomologyB.map R R (m + d)
        ((inclusionMap Set.inter_subset_right : C(↥(P ∩ Q), Q)).comp ι) b =
        singularCohomologyB.map R R (m + d) (prodProjFst Y ↥(U ∩ V)) b' := by
      refine ⟨singularCohomologyB.map R R (m + d) (prodSection Y (⟨e'.1, e'.2.2⟩ : V))
        (singularCohomologyB.map R R (m + d) φQ b), ?_⟩
      refine ((singularCohomologyB.map_map (m + d) φQ jV b).trans ?_).symm.trans ?_
      · rfl
      conv_lhs => rw [← singularCohomologyB.eq_map_fst_of_contractible (⟨e'.1, e'.2.2⟩ : V)
        (m + d) (singularCohomologyB.map R R (m + d) φQ b), singularCohomologyB.map_map]
      rfl
    rw [ha', hb', ← map_add] at e
    refine neg_eq_zero.1 (hx.unique Y m (a' + b') (-β) ?_)
    rw [map_neg, map_neg, LinearMap.neg_apply, ← sub_eq_add_neg, sub_eq_zero]
    exact e

end Step

/-- A space with a sphere class of positive degree `d` has no cohomology outside the degrees `0`
and `d`. -/
theorem IsSphereClass.subsingleton {S : Type u} [TopologicalSpace S] {d : ℕ}
    {x : singularCohomologyB R S R d} {e : S} (hx : IsSphereClass R d x e) {j : ℕ} (h0 : j ≠ 0)
    (hd : j ≠ d) : Subsingleton (singularCohomologyB R S R j) := by
  let s : C(S, PUnit.{u + 1} × S) :=
    (ContinuousMap.const S PUnit.unit).prodMk (ContinuousMap.id S)
  have hkey : ∀ γ : singularCohomologyB R (PUnit.{u + 1} × S) R j, γ = 0 := by
    have hsub : ∀ {k : ℕ}, k ≠ 0 →
        Subsingleton (singularCohomologyB R PUnit.{u + 1} R k) := fun hk =>
      subsingleton_singularCohomology_of_subsingleton R _ R hk
    intro γ
    rcases lt_or_gt_of_ne hd with hlt | hgt
    · obtain ⟨α, rfl⟩ := hx.low PUnit.{u + 1} j hlt γ
      have := hsub h0
      rw [Subsingleton.elim α 0, map_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + d := ⟨j - d, by omega⟩
      obtain ⟨α, β, rfl⟩ := hx.exists_eq PUnit.{u + 1} m γ
      have := hsub h0
      have := hsub (k := m) (by omega)
      rw [Subsingleton.elim α 0, Subsingleton.elim β 0, map_zero, map_zero, map_zero,
        LinearMap.zero_apply, add_zero]
  refine ⟨fun a b => sub_eq_zero.1 ?_⟩
  have h := congrArg (singularCohomologyB.map R R j s)
    (hkey (singularCohomologyB.map R R j (prodProjSnd PUnit.{u + 1} S) (a - b)))
  rw [singularCohomologyB.map_map, map_zero] at h
  exact (LinearMap.congr_fun (singularCohomologyB.map_id R R j) _).symm.trans h

end AlgebraicTopology

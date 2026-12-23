/-
The Weyl group of a Cartan datum of finite type: simple reflections, finiteness, and the
identification of skew formal characters with Weyl alternants.
-/
import Canon.QuantumGroup.WeylCharacter
import Canon.Lemmas.RootSystem.FiniteType
import Canon.Lemmas.QuantumGroup.HighestWeight.Convolution
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Reflection
import Mathlib.LinearAlgebra.Transvection.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Weyl group facts from a lowering hypothesis

Let `C` be a Cartan datum on a finite index type `I`, with Weyl group `C.weylGroup` acting on the
weight lattice `I → ℤ`.

The first part needs no hypothesis: the simple reflections are linear automorphisms
(`simpleReflectionEquiv`) of determinant `-1` that generate the Weyl group
(`weylGroup_induction`), and a formal character that is skew under the simple reflections is
alternating under the whole group (`coeff_apply_of_skew`).

The second part works under the hypothesis `WeylLowers`: every element of the Weyl group sends a
dominant weight `x` to `x` minus a nonnegative combination of simple roots.  For the Cartan data
of finite type this is a theorem; in the proof of the Weyl character formula it is read off from
the weights of the simple modules.  Under it:

* `eq_one_of_apply_eq`: the stabiliser of a strictly dominant weight is trivial;
* `finite_weylGroup`: the Weyl group is finite;
* `eq_weylAlternant`: a formal character that is skew under the simple reflections, supported on
  the weights `x + ρ - ν` of defect zero and with coefficient `1` at `x + ρ`, is the Weyl
  alternant of `x + ρ`.

The last part is the abstract form of the last steps of Kac's proof of the character formula.
There `Pb` is a function on the weight lattice with `Pb 0 = 1`, supported on the negatives of the
nonnegative combinations of simple roots, such that every `z ↦ Pb z - Pb (z + α_i)` is
`s_i`-invariant; `χ` is an invariant formal character and `N` a formal character with
`conv N Pb = χ`:

* `mapDomain_simpleReflection_single_rho_mul`: `e^ρ N` is skew under the simple reflections;
* `weylLowers_of_invariant`: the hypothesis `WeylLowers` follows from the existence, for every
  dominant weight `x`, of an invariant function that does not vanish at `x` and is supported
  below `x`;
* `weylCharacter_eq_of_conv`: if `N` is supported on the weights `x - ν` of defect zero against
  `x + ρ` with coefficient `1` at `x`, and likewise `N₀` for the weight `0` and the character
  `1`, then `χ` is the Weyl character of `x`.
-/

namespace QuantumGroup

namespace CartanDatum

section Reflection

variable {I : Type*} (C : CartanDatum I)

/-- The `i`-th coordinate of the `i`-th simple root is `2`. -/
theorem proj_simpleRoot (i : I) :
    (LinearMap.proj i : (I → ℤ) →ₗ[ℤ] ℤ) (C.simpleRoot i) = 2 :=
  C.cartan_diag i

/-- The simple reflection `s_i` as a linear automorphism of the weight lattice. -/
noncomputable def simpleReflectionEquiv (i : I) : (I → ℤ) ≃ₗ[ℤ] (I → ℤ) :=
  Module.reflection (C.proj_simpleRoot i)

/-- The linear automorphism `s_i` acts by the simple reflection. -/
@[simp]
theorem simpleReflectionEquiv_apply (i : I) (x : I → ℤ) :
    C.simpleReflectionEquiv i x = C.simpleReflection i x := by
  rw [simpleReflectionEquiv, Module.reflection_apply]
  rfl

/-- The simple reflections belong to the Weyl group. -/
theorem simpleReflectionEquiv_mem (i : I) : C.simpleReflectionEquiv i ∈ C.weylGroup :=
  Subgroup.subset_closure ⟨i, C.simpleReflectionEquiv_apply i⟩

/-- A simple reflection is its own inverse. -/
theorem simpleReflectionEquiv_inv (i : I) :
    (C.simpleReflectionEquiv i)⁻¹ = C.simpleReflectionEquiv i :=
  Module.reflection_inv _

/-- A simple reflection is an involution of the weight lattice. -/
theorem simpleReflection_involutive (i : I) : Function.Involutive (C.simpleReflection i) := by
  intro x
  rw [← simpleReflectionEquiv_apply, ← simpleReflectionEquiv_apply]
  exact Module.involutive_reflection _ x

/-- A linear automorphism that acts as the simple reflection `s_i` is `s_i`. -/
theorem eq_simpleReflectionEquiv {i : I} {s : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)}
    (h : ∀ x, s x = C.simpleReflection i x) : s = C.simpleReflectionEquiv i :=
  LinearEquiv.ext fun x => by rw [h, simpleReflectionEquiv_apply]

/-- Induction over the Weyl group: a property of the identity that is kept under left
multiplication by simple reflections holds on the whole Weyl group. -/
theorem weylGroup_induction {p : ((I → ℤ) ≃ₗ[ℤ] (I → ℤ)) → Prop} (one : p 1)
    (mul : ∀ i w, w ∈ C.weylGroup → p w → p (C.simpleReflectionEquiv i * w))
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) : p w := by
  refine Subgroup.closure_induction_left (p := fun w _ => p w) one ?_ ?_ hw
  · rintro s ⟨i, hs⟩ y hy hpy
    rw [C.eq_simpleReflectionEquiv hs]
    exact mul i y hy hpy
  · rintro s ⟨i, hs⟩ y hy hpy
    rw [C.eq_simpleReflectionEquiv hs, simpleReflectionEquiv_inv]
    exact mul i y hy hpy

/-- A formal character that is skew under the simple reflection `s_i` has opposite coefficients
at a weight and at its reflection. -/
theorem coeff_simpleReflection {D : AddMonoidAlgebra ℤ (I → ℤ)} {i : I}
    (hskew : AddMonoidAlgebra.mapDomain (C.simpleReflection i) D = -D) (y : I → ℤ) :
    D.coeff (C.simpleReflection i y) = -D.coeff y := by
  have h := congrArg (fun E : AddMonoidAlgebra ℤ (I → ℤ) => E.coeff (C.simpleReflection i y))
    hskew
  have h2 : (AddMonoidAlgebra.mapDomain (C.simpleReflection i) D).coeff
      (C.simpleReflection i y) = D.coeff y :=
    Finsupp.mapDomain_apply (C.simpleReflection_involutive i).injective _ _
  simp only [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply] at h
  rw [h2] at h
  rw [h, neg_neg]

end Reflection

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- Weyl group elements lower dominant weights: every element of the Weyl group sends a dominant
weight `x` to `x` minus a nonnegative combination of simple roots. -/
def WeylLowers : Prop :=
  ∀ x : I → ℤ, (∀ i, 0 ≤ x i) → ∀ w ∈ C.weylGroup, ∃ ν : I → ℤ, 0 ≤ ν ∧ w x = x - C.toWeight ν

/-- A simple reflection has determinant `-1` on the weight lattice. -/
theorem det_simpleReflectionEquiv (i : I) : LinearEquiv.det (C.simpleReflectionEquiv i) = -1 := by
  apply Units.ext
  rw [LinearEquiv.coe_det]
  have h : ((C.simpleReflectionEquiv i : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) : (I → ℤ) →ₗ[ℤ] (I → ℤ)) =
      LinearMap.transvection (LinearMap.proj i) (-C.simpleRoot i) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearEquiv.coe_coe, simpleReflectionEquiv_apply, LinearMap.transvection.apply]
    simp [simpleReflection, sub_eq_add_neg]
  rw [h, LinearMap.transvection.det]
  simp [simpleRoot, C.cartan_diag i]

/-- The Weyl group permutes the weights `x - ν` below a weight `x`, `ν` in the root lattice, and
keeps the defect of `ν`. -/
theorem exists_apply_sub_toWeight {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    (x ν : I → ℤ) :
    ∃ ν' : I → ℤ, w (x - C.toWeight ν) = x - C.toWeight ν' ∧ C.defect x ν' = C.defect x ν := by
  classical
  refine C.weylGroup_induction (p := fun w => ∃ ν' : I → ℤ,
    w (x - C.toWeight ν) = x - C.toWeight ν' ∧ C.defect x ν' = C.defect x ν) ⟨ν, rfl, rfl⟩ ?_ hw
  rintro i w - ⟨ν₁, h₁, hd₁⟩
  refine ⟨ν₁ + (x i - C.toWeight ν₁ i) • Pi.single i 1, ?_, ?_⟩
  · rw [LinearEquiv.mul_apply, h₁, simpleReflectionEquiv_apply, simpleReflection_sub_toWeight]
  · rw [defect_reflect, hd₁]

variable {C}

/-- Under the lowering hypothesis, a Weyl group element that fixes a strictly dominant weight
fixes every dominant weight. -/
theorem apply_eq_of_dominant (hC : C.IsFiniteType) (H : C.WeylLowers)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {z : I → ℤ} (hz : ∀ i, 0 < z i)
    (h : w z = z) {x : I → ℤ} (hx : ∀ i, 0 ≤ x i) : w x = x := by
  obtain ⟨ν, hν, hwx⟩ := H x hx w hw
  have hxn : ∀ i, x i ≤ ((∑ j, (x j).toNat : ℕ) : ℤ) := fun i => by
    have h1 : (x i).toNat ≤ ∑ j, (x j).toNat :=
      Finset.single_le_sum (f := fun j => (x j).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 := Int.toNat_of_nonneg (hx i)
    omega
  have hdom : ∀ i, 0 ≤ (((∑ j, (x j).toNat : ℕ) : ℤ) • z - x) i := fun i => by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hz i, hxn i]
  obtain ⟨ν', hν', hw'⟩ := H _ hdom w hw
  rw [map_sub, map_smul, h, hwx] at hw'
  have e : C.toWeight (ν + ν') = C.toWeight 0 := by
    rw [toWeight_add, toWeight_zero]
    linear_combination hw'
  have hsum : ν + ν' = 0 := hC.toWeight_injective e
  have hν0 : ν = 0 := by
    funext i
    have h1 := hν i
    have h2 := hν' i
    have h3 := congrFun hsum i
    simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3
    simp only [Pi.zero_apply]
    omega
  rw [hwx, hν0, toWeight_zero, sub_zero]

/-- Under the lowering hypothesis, a Weyl group element that fixes a strictly dominant weight is
the identity. -/
theorem eq_one_of_apply_eq (hC : C.IsFiniteType) (H : C.WeylLowers)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) {z : I → ℤ} (hz : ∀ i, 0 < z i)
    (h : w z = z) : w = 1 := by
  refine LinearEquiv.ext fun y => ?_
  have hym : ∀ i, -y i ≤ ((∑ j, (-y j).toNat : ℕ) : ℤ) := fun i => by
    have h1 : (-y i).toNat ≤ ∑ j, (-y j).toNat :=
      Finset.single_le_sum (f := fun j => (-y j).toNat) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have h2 := Int.self_le_toNat (-y i)
    omega
  have h1 : w (y + ((∑ j, (-y j).toNat : ℕ) : ℤ) • C.rho) =
      y + ((∑ j, (-y j).toNat : ℕ) : ℤ) • C.rho :=
    apply_eq_of_dominant hC H hw hz h fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rho, mul_one]
      linarith [hym i]
  have h2 : w (((∑ j, (-y j).toNat : ℕ) : ℤ) • C.rho) = ((∑ j, (-y j).toNat : ℕ) : ℤ) • C.rho :=
    apply_eq_of_dominant hC H hw hz h fun i => by
      simp only [Pi.smul_apply, smul_eq_mul, rho, mul_one]
      positivity
  rw [map_add, h2] at h1
  exact add_right_cancel h1

/-- Under the lowering hypothesis, two Weyl group elements that agree on a strictly dominant
weight are equal. -/
theorem eq_of_apply_eq (hC : C.IsFiniteType) (H : C.WeylLowers)
    {w w' : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (hw' : w' ∈ C.weylGroup)
    {z : I → ℤ} (hz : ∀ i, 0 < z i) (h : w z = w' z) : w = w' := by
  have h1 : w'⁻¹ * w = 1 :=
    eq_one_of_apply_eq hC H (mul_mem (inv_mem hw') hw) hz (by
      rw [LinearEquiv.mul_apply, h, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply])
  exact (inv_mul_eq_one.mp h1).symm

/-- Under the lowering hypothesis, the Weyl group of a Cartan datum of finite type is finite. -/
theorem finite_weylGroup (hC : C.IsFiniteType) (H : C.WeylLowers) : Finite C.weylGroup := by
  have hS : ((fun ν => C.rho - C.toWeight ν) '' {β : I → ℤ | C.defect C.rho β = 0}).Finite :=
    (hC.finite_setOf_defect_eq C.rho 0).image _
  have := hS.to_subtype
  have hmem : ∀ w : C.weylGroup, (w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) C.rho ∈
      (fun ν => C.rho - C.toWeight ν) '' {β : I → ℤ | C.defect C.rho β = 0} := by
    intro w
    obtain ⟨ν', h1, h2⟩ := C.exists_apply_sub_toWeight w.2 C.rho 0
    rw [toWeight_zero, sub_zero] at h1
    exact ⟨ν', show C.defect C.rho ν' = 0 by rw [h2, defect_zero], h1.symm⟩
  refine Finite.of_injective (fun w : C.weylGroup => (⟨_, hmem w⟩ :
    ↥((fun ν => C.rho - C.toWeight ν) '' {β : I → ℤ | C.defect C.rho β = 0}))) ?_
  intro w w' hww'
  exact Subtype.ext (eq_of_apply_eq hC H w.2 w'.2 (z := C.rho) (fun _ => Int.one_pos)
    (congrArg Subtype.val hww'))

variable (C)

/-- A formal character that is skew under all simple reflections is alternating under the Weyl
group: its coefficient at `w z` is the coefficient at `z` times the determinant of `w`. -/
theorem coeff_apply_of_skew {D : AddMonoidAlgebra ℤ (I → ℤ)}
    (hskew : ∀ i, AddMonoidAlgebra.mapDomain (C.simpleReflection i) D = -D)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (z : I → ℤ) :
    D.coeff (w z) = ((LinearEquiv.det w : ℤˣ) : ℤ) * D.coeff z := by
  refine C.weylGroup_induction
    (p := fun w => D.coeff (w z) = ((LinearEquiv.det w : ℤˣ) : ℤ) * D.coeff z) ?_ ?_ hw
  · simp
  · intro i w _ ih
    rw [LinearEquiv.mul_apply, simpleReflectionEquiv_apply, C.coeff_simpleReflection (hskew i),
      ih, map_mul, det_simpleReflectionEquiv]
    simp

variable {C}

/-- A skew formal character supported on weights `x + ρ - ν` of defect zero is supported on the
Weyl group orbit of `x + ρ`. -/
theorem exists_apply_eq_of_mem_support (hC : C.IsFiniteType) {x : I → ℤ} (hx : ∀ i, 0 ≤ x i)
    {D : AddMonoidAlgebra ℤ (I → ℤ)}
    (hskew : ∀ i, AddMonoidAlgebra.mapDomain (C.simpleReflection i) D = -D)
    (hsupp : ∀ z ∈ D.coeff.support, ∃ ν : I → ℤ, 0 ≤ ν ∧ z = x + C.rho - C.toWeight ν ∧
      C.defect (x + C.rho) ν = 0)
    {z : I → ℤ} (hz : z ∈ D.coeff.support) : ∃ w ∈ C.weylGroup, z = w (x + C.rho) := by
  classical
  have key : ∀ n : ℕ, ∀ ν : I → ℤ, 0 ≤ ν → (∑ j, ν j).toNat = n →
      x + C.rho - C.toWeight ν ∈ D.coeff.support → C.defect (x + C.rho) ν = 0 →
      ∃ w ∈ C.weylGroup, x + C.rho - C.toWeight ν = w (x + C.rho) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro ν hν hn hmem hdef
      by_cases hdom : ∀ i, 0 < (x + C.rho - C.toWeight ν) i
      · have h0 : ν = 0 :=
          hC.eq_zero_of_defect_eq_zero (x := x + C.rho)
            (fun i => by
              simp only [Pi.add_apply, rho]
              linarith [hx i])
            hν (fun i => by simpa using hdom i) hdef
        exact ⟨1, one_mem _, by rw [h0, toWeight_zero, sub_zero]; rfl⟩
      · obtain ⟨i, hi⟩ := not_forall.mp hdom
        have hi' := not_lt.mp hi
        have hcoef := C.coeff_simpleReflection (hskew i) (x + C.rho - C.toWeight ν)
        have hzne : D.coeff (x + C.rho - C.toWeight ν) ≠ 0 := Finsupp.mem_support_iff.mp hmem
        have hzi : (x + C.rho - C.toWeight ν) i ≠ 0 := by
          intro h0
          have hfix : C.simpleReflection i (x + C.rho - C.toWeight ν) =
              x + C.rho - C.toWeight ν := by
            rw [simpleReflection, h0, zero_smul, sub_zero]
          rw [hfix] at hcoef
          exact hzne (by linarith)
        have hzi' : (x + C.rho - C.toWeight ν) i < 0 := lt_of_le_of_ne hi' hzi
        obtain ⟨μ, hμ⟩ : ∃ μ : I → ℤ,
            μ = ν + ((x + C.rho) i - C.toWeight ν i) • Pi.single i 1 := ⟨_, rfl⟩
        have hs : C.simpleReflection i (x + C.rho - C.toWeight ν) =
            x + C.rho - C.toWeight μ := by
          rw [hμ]
          exact simpleReflection_sub_toWeight C _ _ _
        have hsum : ∑ j, μ j = ∑ j, ν j + (x + C.rho - C.toWeight ν) i := by
          rw [hμ]
          simp [Finset.sum_add_distrib, Pi.single_apply]
        have hmem' : x + C.rho - C.toWeight μ ∈ D.coeff.support := by
          rw [← hs, Finsupp.mem_support_iff, hcoef]
          exact neg_ne_zero.mpr hzne
        obtain ⟨ν₂, hν₂, he, hd₂⟩ := hsupp _ hmem'
        obtain rfl : μ = ν₂ := hC.toWeight_injective (sub_right_injective he)
        have hlt : (∑ j, μ j).toNat < n := by
          have h0 : 0 ≤ ∑ j, μ j := Finset.sum_nonneg fun j _ => hν₂ j
          omega
        obtain ⟨w, hw, hwz⟩ := ih _ hlt μ hν₂ rfl hmem' hd₂
        refine ⟨C.simpleReflectionEquiv i * w, mul_mem (C.simpleReflectionEquiv_mem i) hw, ?_⟩
        rw [LinearEquiv.mul_apply, ← hwz, simpleReflectionEquiv_apply, ← hs,
          C.simpleReflection_involutive i]
  obtain ⟨ν, hν, rfl, hd⟩ := hsupp z hz
  exact key _ ν hν rfl hz hd

/-- Under the lowering hypothesis, a formal character that is skew under the simple reflections,
is supported on weights `x + ρ - ν` of defect zero and has coefficient `1` at `x + ρ` is the Weyl
alternant of `x + ρ`. -/
theorem eq_weylAlternant (hC : C.IsFiniteType) (H : C.WeylLowers) {x : I → ℤ}
    (hx : ∀ i, 0 ≤ x i) (D : AddMonoidAlgebra ℤ (I → ℤ))
    (hskew : ∀ i, AddMonoidAlgebra.mapDomain (C.simpleReflection i) D = -D)
    (hsupp : ∀ z ∈ D.coeff.support, ∃ ν : I → ℤ, 0 ≤ ν ∧ z = x + C.rho - C.toWeight ν ∧
      C.defect (x + C.rho) ν = 0)
    (hx1 : D.coeff (x + C.rho) = 1) : D = C.weylAlternant (x + C.rho) := by
  classical
  have := finite_weylGroup hC H
  have : Fintype C.weylGroup := Fintype.ofFinite _
  have hρ : ∀ i, 0 < (x + C.rho) i := fun i => by
    simp only [Pi.add_apply, rho]
    linarith [hx i]
  rw [weylAlternant, finsum_eq_sum_of_fintype]
  apply AddMonoidAlgebra.coeff_injective
  ext z
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hz : ∃ w₀ : C.weylGroup, (w₀ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (x + C.rho) = z
  · obtain ⟨w₀, rfl⟩ := hz
    rw [Finset.sum_eq_single w₀]
    · rw [if_pos rfl, C.coeff_apply_of_skew hskew w₀.2, hx1, mul_one]
    · intro w _ hne
      rw [if_neg fun h => hne (Subtype.ext (eq_of_apply_eq hC H w.2 w₀.2 hρ h))]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero]
    · by_contra hne
      obtain ⟨w, hw, hwz⟩ :=
        exists_apply_eq_of_mem_support hC hx hskew hsupp (Finsupp.mem_support_iff.mpr hne)
      exact hz ⟨⟨w, hw⟩, hwz.symm⟩
    · intro w _
      rw [if_neg fun h => hz ⟨w, h⟩]

end CartanDatum

namespace conv

variable {P : Type*} [AddCommGroup P]

/-- If the convolution of `n` with `G` is the coefficient function of the unit of the group
ring, then the convolution of a multiple `n * a` with `G` is the coefficient function of `a`. -/
theorem mul_of_eq_coeff_one {n : AddMonoidAlgebra ℤ P} {G : P → ℤ}
    (hn : conv n G = ⇑(1 : AddMonoidAlgebra ℤ P).coeff) (a : AddMonoidAlgebra ℤ P) :
    conv (n * a) G = ⇑a.coeff := by
  rw [mul_comm, mul_left, hn, coe_right, mul_one]

/-- An element `n` of the group ring whose convolution with some function is the coefficient
function of the unit can be cancelled on the left. -/
theorem eq_of_mul_eq_mul {n : AddMonoidAlgebra ℤ P} {G : P → ℤ}
    (hn : conv n G = ⇑(1 : AddMonoidAlgebra ℤ P).coeff) {a b : AddMonoidAlgebra ℤ P}
    (h : n * a = n * b) : a = b := by
  apply AddMonoidAlgebra.coeff_injective
  apply DFunLike.coe_injective
  rw [← mul_of_eq_coeff_one hn a, ← mul_of_eq_coeff_one hn b, h]

end conv

namespace CartanDatum

section ReflectionHom

variable {I : Type*} (C : CartanDatum I)

/-- The simple reflection `s_i` sends the simple root `α_i` to its negative. -/
theorem simpleReflection_simpleRoot (i : I) :
    C.simpleReflection i (C.simpleRoot i) = -C.simpleRoot i := by
  have h : C.simpleRoot i i = 2 := C.cartan_diag i
  rw [simpleReflection, h, two_smul]
  abel

/-- The simple reflection `s_i` sends the negative of the simple root `α_i` to `α_i`. -/
theorem simpleReflection_neg_simpleRoot (i : I) :
    C.simpleReflection i (-C.simpleRoot i) = C.simpleRoot i := by
  rw [← C.simpleReflection_simpleRoot i, C.simpleReflection_involutive i]

/-- The simple reflection `s_i` sends the Weyl vector `ρ` to `ρ - α_i`. -/
theorem simpleReflection_rho (i : I) : C.simpleReflection i C.rho = C.rho - C.simpleRoot i := by
  have h : C.rho i = 1 := rfl
  rw [simpleReflection, h, one_smul]

/-- The coefficients of the image of a formal character under a simple reflection. -/
theorem coeff_mapDomain_simpleReflection (i : I) (a : AddMonoidAlgebra ℤ (I → ℤ))
    (z : I → ℤ) :
    (AddMonoidAlgebra.mapDomain (C.simpleReflection i) a).coeff z =
      a.coeff (C.simpleReflection i z) := by
  have h : (AddMonoidAlgebra.mapDomain (C.simpleReflection i) a).coeff
      (C.simpleReflection i (C.simpleReflection i z)) = a.coeff (C.simpleReflection i z) :=
    Finsupp.mapDomain_apply (C.simpleReflection_involutive i).injective _ _
  rwa [C.simpleReflection_involutive i] at h

/-- The action of a simple reflection on the formal characters is a ring homomorphism. -/
theorem exists_ringHom_mapDomain_simpleReflection (i : I) :
    ∃ φ : AddMonoidAlgebra ℤ (I → ℤ) →+* AddMonoidAlgebra ℤ (I → ℤ),
      ∀ a, φ a = AddMonoidAlgebra.mapDomain (C.simpleReflection i) a := by
  refine ⟨AddMonoidAlgebra.mapDomainRingHom ℤ
    (C.simpleReflectionEquiv i).toLinearMap.toAddMonoidHom, fun a => ?_⟩
  have h : C.simpleReflection i = ⇑(C.simpleReflectionEquiv i).toLinearMap.toAddMonoidHom :=
    funext fun x => (C.simpleReflectionEquiv_apply i x).symm
  rw [h]
  rfl

end ReflectionHom

section Convolution

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- For a Cartan datum of finite type, a function `G` on the weight lattice with `G 0 = 1` that
vanishes outside the negatives of the nonnegative combinations of simple roots is not a zero
divisor for the convolution: `conv a G = 0` forces `a = 0`. -/
theorem IsFiniteType.eq_zero_of_conv_rootCone_eq_zero (hC : C.IsFiniteType) {G : (I → ℤ) → ℤ}
    (hG0 : G 0 = 1) (hG : ∀ z, G z ≠ 0 → ∃ ν : I → ℤ, 0 ≤ ν ∧ z = -C.toWeight ν)
    {a : AddMonoidAlgebra ℤ (I → ℤ)} (h : conv a G = 0) : a = 0 := by
  let Q : AddSubmonoid (I → ℤ) :=
    { carrier := {z | ∃ ν : I → ℤ, 0 ≤ ν ∧ z = C.toWeight ν}
      zero_mem' := ⟨0, le_rfl, C.toWeight_zero.symm⟩
      add_mem' := by
        rintro _ _ ⟨ν, hν, rfl⟩ ⟨ν', hν', rfl⟩
        exact ⟨ν + ν', add_nonneg hν hν', (C.toWeight_add ν ν').symm⟩ }
  refine conv.eq_zero_of_conv_eq_zero Q ?_ hG0 ?_ h
  · rintro _ ⟨ν, hν, rfl⟩ ⟨ν', hν', h'⟩
    have h0 : ν + ν' = 0 := by
      apply hC.toWeight_injective
      rw [C.toWeight_add, ← h', add_neg_cancel, C.toWeight_zero]
    have hν0 : ν = 0 := by
      funext j
      have h1 := congrFun h0 j
      have h2 := hν j
      have h3 := hν' j
      simp only [Pi.add_apply, Pi.zero_apply] at h1 h2 h3 ⊢
      omega
    rw [hν0, C.toWeight_zero]
  · intro z hz
    obtain ⟨ν, hν, rfl⟩ := hG z hz
    exact ⟨ν, hν, neg_neg _⟩

/-- (H2) The lowering property of the Weyl group, from invariant functions supported below
dominant weights. -/
theorem weylLowers_of_invariant
    (h : ∀ x : I → ℤ, (∀ i, 0 ≤ x i) → ∃ L : (I → ℤ) → ℤ, L x ≠ 0 ∧
      (∀ i z, L (C.simpleReflection i z) = L z) ∧
      ∀ z, L z ≠ 0 → ∃ ν : I → ℤ, 0 ≤ ν ∧ z = x - C.toWeight ν) : C.WeylLowers := by
  intro x hx w hw
  obtain ⟨L, hLx, hinv, hsupp⟩ := h x hx
  have key : ∀ z, L (w z) = L z := by
    refine C.weylGroup_induction (p := fun w => ∀ z, L (w z) = L z) (fun z => rfl) ?_ hw
    intro i w _ ih z
    rw [LinearEquiv.mul_apply, simpleReflectionEquiv_apply, hinv, ih]
  exact hsupp (w x) (by rw [key]; exact hLx)

variable [DecidableEq I]

/-- (H1) Skewness.  If `conv N Pb` is the coefficient function of an `s_i`-invariant element `χ`
and `z ↦ Pb z - Pb (z + α_i)` is `s_i`-invariant, then `e^ρ N` changes sign under `s_i`. -/
theorem mapDomain_simpleReflection_single_rho_mul (hC : C.IsFiniteType) (Pb : (I → ℤ) → ℤ)
    (hPb0 : Pb 0 = 1)
    (hPbsupp : ∀ z, Pb z ≠ 0 → ∃ ν : I → ℤ, 0 ≤ ν ∧ z = -C.toWeight ν) (i : I)
    (hPbi : ∀ z, Pb (C.simpleReflection i z) - Pb (C.simpleReflection i z + C.simpleRoot i) =
      Pb z - Pb (z + C.simpleRoot i))
    (χ N : AddMonoidAlgebra ℤ (I → ℤ))
    (hχ : AddMonoidAlgebra.mapDomain (C.simpleReflection i) χ = χ)
    (hN : conv N Pb = ⇑χ.coeff) :
    AddMonoidAlgebra.mapDomain (C.simpleReflection i) (AddMonoidAlgebra.single C.rho 1 * N) =
      -(AddMonoidAlgebra.single C.rho 1 * N) := by
  obtain ⟨φ, hφ⟩ := C.exists_ringHom_mapDomain_simpleReflection i
  obtain ⟨u, hu⟩ : ∃ u : AddMonoidAlgebra ℤ (I → ℤ),
      u = 1 - AddMonoidAlgebra.single (-C.simpleRoot i) 1 := ⟨_, rfl⟩
  have hPi : ∀ z, conv u Pb z = Pb z - Pb (z + C.simpleRoot i) := by
    intro z
    rw [hu, conv.sub_left, conv.one_left, Pi.sub_apply, conv.single_apply, one_mul,
      sub_neg_eq_add]
  have h1 : conv N (conv u Pb) = ⇑(u * χ).coeff := by
    rw [← conv.mul_left, mul_comm, conv.mul_left, hN, conv.coe_right]
  have hinv : conv u Pb ∘ C.simpleReflection i = conv u Pb := by
    funext z
    rw [Function.comp_apply, hPi, hPi]
    exact hPbi z
  have h2 : conv (φ N) (conv u Pb) = ⇑(φ (u * χ)).coeff := by
    have h := conv.comp_addEquiv (C.simpleReflectionEquiv i).toAddEquiv N (conv u Pb)
    have he : ⇑(C.simpleReflectionEquiv i).toAddEquiv = C.simpleReflection i :=
      funext (C.simpleReflectionEquiv_apply i)
    have hes : ⇑(C.simpleReflectionEquiv i).toAddEquiv.symm = C.simpleReflection i := by
      funext y
      apply (C.simpleReflectionEquiv i).injective
      rw [C.simpleReflectionEquiv_apply i (C.simpleReflection i y),
        C.simpleReflection_involutive i]
      exact (C.simpleReflectionEquiv i).apply_symm_apply y
    rw [he, hes, hinv, h1, ← hφ] at h
    rw [h]
    funext z
    rw [Function.comp_apply, hφ, C.coeff_mapDomain_simpleReflection]
  have h3 : φ (u * χ) = (1 - AddMonoidAlgebra.single (C.simpleRoot i) 1) * χ := by
    rw [map_mul, hφ χ, hχ, hu, map_sub, map_one, hφ, AddMonoidAlgebra.mapDomain_single,
      C.simpleReflection_neg_simpleRoot]
  have h4 : conv (AddMonoidAlgebra.single (C.simpleRoot i) 1 * N) (conv u Pb) =
      ⇑(AddMonoidAlgebra.single (C.simpleRoot i) (1 : ℤ) * (u * χ)).coeff := by
    rw [conv.mul_left, h1, conv.coe_right]
  have h5 : AddMonoidAlgebra.single (C.simpleRoot i) 1 * (u * χ) =
      -((1 - AddMonoidAlgebra.single (C.simpleRoot i) 1) * χ) := by
    rw [← mul_assoc, hu, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, add_neg_cancel,
      mul_one, ← AddMonoidAlgebra.one_def]
    ring
  have h6 : conv (φ N + AddMonoidAlgebra.single (C.simpleRoot i) 1 * N) (conv u Pb) = 0 := by
    rw [conv.add_left, h2, h4, h3, h5, AddMonoidAlgebra.coeff_neg, Finsupp.coe_neg,
      add_neg_cancel]
  have hα : Pb (C.simpleRoot i) = 0 := by
    by_contra hne
    obtain ⟨ν, hν, h⟩ := hPbsupp _ hne
    have h0 : Pi.single i 1 + ν = 0 := by
      apply hC.toWeight_injective
      rw [C.toWeight_add, C.toWeight_single, h, neg_add_cancel, C.toWeight_zero]
    have h1 := congrFun h0 i
    have h2 := hν i
    simp only [Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at h1 h2
    omega
  have hPi0 : conv u Pb 0 = 1 := by
    rw [hPi, hPb0, zero_add, hα, sub_zero]
  have hPisupp : ∀ z, conv u Pb z ≠ 0 → ∃ ν : I → ℤ, 0 ≤ ν ∧ z = -C.toWeight ν := by
    intro z hz
    rw [hPi] at hz
    by_cases hz1 : Pb z = 0
    · have hz2 : Pb (z + C.simpleRoot i) ≠ 0 := by
        intro h0
        rw [hz1, h0, sub_zero] at hz
        exact hz rfl
      obtain ⟨ν, hν, h⟩ := hPbsupp _ hz2
      refine ⟨ν + Pi.single i 1, add_nonneg hν (Pi.single_nonneg.2 zero_le_one), ?_⟩
      rw [C.toWeight_add, C.toWeight_single, neg_add, ← h]
      abel
    · exact hPbsupp z hz1
  have h7 := hC.eq_zero_of_conv_rootCone_eq_zero hPi0 hPisupp h6
  rw [← hφ, map_mul, eq_neg_of_add_eq_zero_left h7, hφ, AddMonoidAlgebra.mapDomain_single,
    C.simpleReflection_rho, mul_neg, ← mul_assoc, AddMonoidAlgebra.single_mul_single,
    sub_add_cancel, mul_one]

/-- Under the hypotheses of the skewness statement for every simple reflection, if moreover `N`
has coefficient `1` at a dominant weight `x` and is supported on the weights `x - ν` with `ν` of
defect zero against `x + ρ`, then `e^ρ N` is the Weyl alternant of `x + ρ`. -/
theorem single_rho_mul_eq_weylAlternant (hC : C.IsFiniteType) (H : C.WeylLowers)
    (Pb : (I → ℤ) → ℤ) (hPb0 : Pb 0 = 1)
    (hPbsupp : ∀ z, Pb z ≠ 0 → ∃ ν : I → ℤ, 0 ≤ ν ∧ z = -C.toWeight ν)
    (hPbi : ∀ i z, Pb (C.simpleReflection i z) - Pb (C.simpleReflection i z + C.simpleRoot i) =
      Pb z - Pb (z + C.simpleRoot i))
    {x : I → ℤ} (hx : ∀ i, 0 ≤ x i) (χ N : AddMonoidAlgebra ℤ (I → ℤ))
    (hχ : ∀ i, AddMonoidAlgebra.mapDomain (C.simpleReflection i) χ = χ)
    (hN : conv N Pb = ⇑χ.coeff) (hNx : N.coeff x = 1)
    (hNsupp : ∀ z ∈ N.coeff.support, ∃ ν : I → ℤ, 0 ≤ ν ∧ z = x - C.toWeight ν ∧
      C.defect (x + C.rho) ν = 0) :
    AddMonoidAlgebra.single C.rho 1 * N = C.weylAlternant (x + C.rho) := by
  refine eq_weylAlternant hC H hx _
    (fun i => mapDomain_simpleReflection_single_rho_mul hC Pb hPb0 hPbsupp i (hPbi i) χ N
      (hχ i) hN) ?_ ?_
  · intro z hz
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single_mul_apply, one_mul] at hz
    obtain ⟨ν, hν, he, hd⟩ := hNsupp _ (Finsupp.mem_support_iff.2 hz)
    refine ⟨ν, hν, ?_, hd⟩
    have hz' : z = C.rho + (-C.rho + z) := by abel
    rw [hz', he]
    abel
  · rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul, neg_add_cancel_comm_assoc, hNx]

/-- (H3) Weyl's character formula in abstract form. -/
theorem weylCharacter_eq_of_conv (hC : C.IsFiniteType) (H : C.WeylLowers) (Pb : (I → ℤ) → ℤ)
    (hPb0 : Pb 0 = 1)
    (hPbsupp : ∀ z, Pb z ≠ 0 → ∃ ν : I → ℤ, 0 ≤ ν ∧ z = -C.toWeight ν)
    (hPbi : ∀ i z, Pb (C.simpleReflection i z) - Pb (C.simpleReflection i z + C.simpleRoot i) =
      Pb z - Pb (z + C.simpleRoot i))
    {x : I → ℤ} (hx : ∀ i, 0 ≤ x i) (χ N N₀ : AddMonoidAlgebra ℤ (I → ℤ))
    (hχ : ∀ i, AddMonoidAlgebra.mapDomain (C.simpleReflection i) χ = χ)
    (hN : conv N Pb = ⇑χ.coeff)
    (hN₀ : conv N₀ Pb = ⇑(1 : AddMonoidAlgebra ℤ (I → ℤ)).coeff)
    (hNx : N.coeff x = 1) (hN₀0 : N₀.coeff 0 = 1)
    (hNsupp : ∀ z ∈ N.coeff.support, ∃ ν : I → ℤ, 0 ≤ ν ∧ z = x - C.toWeight ν ∧
      C.defect (x + C.rho) ν = 0)
    (hN₀supp : ∀ z ∈ N₀.coeff.support, ∃ ν : I → ℤ, 0 ≤ ν ∧ z = 0 - C.toWeight ν ∧
      C.defect (0 + C.rho) ν = 0) :
    C.weylCharacter x = χ := by
  have hD := single_rho_mul_eq_weylAlternant hC H Pb hPb0 hPbsupp hPbi hx χ N hχ hN hNx hNsupp
  have h1 : ∀ i, AddMonoidAlgebra.mapDomain (C.simpleReflection i)
      (1 : AddMonoidAlgebra ℤ (I → ℤ)) = 1 := by
    intro i
    obtain ⟨φ, hφ⟩ := C.exists_ringHom_mapDomain_simpleReflection i
    rw [← hφ, map_one]
  have hD₀ := single_rho_mul_eq_weylAlternant hC H Pb hPb0 hPbsupp hPbi (x := 0)
    (fun _ => le_rfl) 1 N₀ h1 hN₀ hN₀0 hN₀supp
  rw [zero_add] at hD₀
  have hmul : N₀ * χ = N := by
    apply AddMonoidAlgebra.coeff_injective
    apply DFunLike.coe_injective
    rw [← conv.coe_right, ← hN, ← conv.mul_left, conv.mul_of_eq_coeff_one hN₀]
  have hχ' : C.weylAlternant C.rho * χ = C.weylAlternant (x + C.rho) := by
    rw [← hD₀, ← hD, mul_assoc, hmul]
  have hρ : C.weylAlternant C.rho ≠ 0 := by
    intro h0
    rw [h0] at hD₀
    rcases mul_eq_zero.mp hD₀ with h | h
    · exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.mp h)
    · rw [h] at hN₀0
      exact zero_ne_one hN₀0
  have hex : C.weylAlternant C.rho ≠ 0 ∧
      ∃ c, C.weylAlternant C.rho * c = C.weylAlternant (x + C.rho) := ⟨hρ, χ, hχ'⟩
  have hchar : C.weylCharacter x = hex.2.choose := by
    rw [weylCharacter, dif_pos hex]
  have hspec := hex.2.choose_spec
  rw [hchar]
  generalize hex.2.choose = c at hspec
  rw [← hχ', ← hD₀, mul_assoc, mul_assoc] at hspec
  have hcancel := congrArg (fun y => AddMonoidAlgebra.single (-C.rho) 1 * y) hspec
  simp only [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one] at hcancel
  rw [← AddMonoidAlgebra.one_def, one_mul] at hcancel
  exact conv.eq_of_mul_eq_mul hN₀ hcancel

end Convolution

end CartanDatum

end QuantumGroup

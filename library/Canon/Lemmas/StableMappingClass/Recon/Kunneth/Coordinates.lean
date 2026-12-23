/-
The cohomology of a product in the bases of the cohomology of a factor.
-/
import Canon.Lemmas.StableMappingClass.Recon.Kunneth.Detection
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Stable.Cross
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Coordinates of a class of a product

Where the cohomology of a space `X` is finite dimensional, every class of degree `n` of `X × Y`
is a sum of cross products of the vectors of bases of the `H^p(X)`, `p ≤ n`, with classes of `Y`:
its value on the cross products with a cycle of `Y` is a class of `X`, the coordinates of which
depend on the cycle as classes of `Y` do, and cross products of cycles detect the difference.

## Main results

* `StableMappingClass.Recon.exists_class_of_functional`: classes from functionals on cycles.
* `StableMappingClass.Recon.exists_coordinates`: the coordinates.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open StableMappingClass.Moduli StableMappingClass.Moduli.VertexList

universe u v

noncomputable section

namespace StableMappingClass.Recon

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- The integral cycles of a space. -/
abbrev cycles (k : ℕ) : Submodule ℤ (singularChain X k) :=
  relativeCycles X (∅ : Set X) k

/-- A chain without boundary is a cycle. -/
theorem mem_cycles {k : ℕ} {z : singularChain X k} (hz : singularChainBoundary X k z = 0) :
    z ∈ cycles X k := by
  rw [mem_relativeCycles, hz]
  exact Submodule.zero_mem _

/-- An additive functional on the cycles which vanishes on the boundaries is a class. -/
theorem exists_class_of_functional {k : ℕ} (l : cycles X k →ₗ[ℤ] ℂ)
    (hl : ∀ (w : singularChain X (k + 1)) (z : cycles X k),
      (z : singularChain X k) = singularChainBoundary X (k + 1) w → l z = 0) :
    ∃ c : singularCohomologyB ℂ X ℂ k, ∀ (z : singularChain X k)
      (hz : singularChainBoundary X k z = 0), evalClass z hz c = l ⟨z, mem_cycles hz⟩ := by
  obtain ⟨φ, -, hφ, h⟩ := exists_isVanishingOn_cocycle_eq (R := ℂ) (baer_of_complex ℂ) l
    (fun z hz => (congrArg l (Subtype.ext
      (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun σ hσ =>
        (mem_singularChainsIn_iff _).1 hz σ hσ (Classical.arbitrary _))))).trans (map_zero l)) hl
  exact ⟨Submodule.Quotient.mk ⟨φ, LinearMap.mem_ker.2 hφ⟩, fun z hz => h ⟨z, mem_cycles hz⟩⟩

/-- A class is given by its values on cycles. -/
theorem ext_evalClass {k : ℕ} {c c' : singularCohomologyB ℂ X ℂ k}
    (h : ∀ z hz, evalClass z hz c = evalClass z hz c') : c = c' := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  obtain ⟨φ', rfl⟩ := singularCohomologyB.exists_mk_eq c'
  refine (Submodule.Quotient.eq _).2 (mem_singularCoboundariesB_of_forall fun z hz => ?_)
  exact (evalClass_mk z hz (φ - φ')).symm.trans
    ((map_sub (evalClass z hz) _ _).trans (sub_eq_zero.2 (h z hz)))

section Values

variable {r : ℕ} {φ : singularCochain (X × Y) ℂ r} (hφ : φ ∈ singularCocyclesB ℂ (X × Y) ℂ r)
include hφ

/-- A cocycle vanishes on the cross product of a cycle and a boundary. -/
theorem linearCombination_cross_boundary_right {p q : ℕ} (hr : p + q = r) {z : singularChain X p}
    (hz : singularChainBoundary X p z = 0) (u : singularChain Y (q + 1)) :
    Finsupp.linearCombination ℤ (Finsupp.linearCombination ℤ (crossValue φ p q) z)
      (singularChainBoundary Y (q + 1) u) = 0 := by
  have hleft : Finsupp.linearCombination ℤ (leftCoboundary (crossValue φ) p (q + 1)) z = 0 := by
    cases p with
    | zero =>
      change Finsupp.linearCombination ℤ
        (0 : singularCochain X (singularCochain Y ℂ (q + 1)) 0) z = 0
      simp
    | succ p =>
      exact (linearCombination_singularCoboundary_eq (R := ℂ) p
        (crossValue φ p (q + 1)) z).trans (by rw [hz, map_zero])
  have hrel := biCoboundary_crossValue hφ (p := p) (q := q + 1) (by omega)
  have hright : Finsupp.linearCombination ℤ (rightCoboundary (crossValue φ) p (q + 1)) z = 0 := by
    have e : rightCoboundary (crossValue φ) p (q + 1) =
        -((-1 : ℤ) ^ p • leftCoboundary (crossValue φ) p (q + 1)) := by
      rw [eq_neg_of_add_eq_zero_left hrel, smul_neg, neg_neg, smul_smul, ← pow_add,
        Even.neg_one_pow ⟨p, rfl⟩, one_smul]
    rw [e]
    simp only [Finsupp.linearCombination_apply, Pi.neg_apply, Pi.smul_apply, smul_neg,
      Finsupp.sum_neg, smul_comm _ ((-1 : ℤ) ^ p), ← Finsupp.smul_sum] at hleft ⊢
    rw [hleft, smul_zero, neg_zero]
  rw [← linearCombination_singularCoboundary_eq (R := ℂ)]
  have e : singularCoboundary ℂ Y ℂ q (Finsupp.linearCombination ℤ (crossValue φ p q) z) =
      Finsupp.linearCombination ℤ (rightCoboundary (crossValue φ) p (q + 1)) z := by
    simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_zsmul]
    rfl
  rw [e, hright]
  simp

/-- A cocycle vanishes on the cross product of a boundary and a cycle. -/
theorem linearCombination_cross_boundary_left {p q : ℕ} (hr : p + q = r)
    (v : singularChain X (p + 1)) {w : singularChain Y q}
    (hw : singularChainBoundary Y q w = 0) :
    Finsupp.linearCombination ℤ (Finsupp.linearCombination ℤ (crossValue φ p q)
      (singularChainBoundary X (p + 1) v)) w = 0 := by
  have hrel := biCoboundary_crossValue hφ (p := p + 1) (q := q) (by omega)
  have hright : Finsupp.linearCombination ℤ
      (Finsupp.linearCombination ℤ (rightCoboundary (crossValue φ) (p + 1) q) v) w = 0 := by
    cases q with
    | zero => simp [rightCoboundary]
    | succ q =>
      have e : Finsupp.linearCombination ℤ (rightCoboundary (crossValue φ) (p + 1) (q + 1)) v =
          singularCoboundary ℂ Y ℂ q (Finsupp.linearCombination ℤ (crossValue φ (p + 1) q) v) := by
        simp only [Finsupp.linearCombination_apply, map_finsuppSum, map_zsmul]
        rfl
      rw [e, linearCombination_singularCoboundary_eq, hw, map_zero]
  rw [← linearCombination_singularCoboundary_eq (R := ℂ)]
  change Finsupp.linearCombination ℤ
    (Finsupp.linearCombination ℤ (leftCoboundary (crossValue φ) (p + 1) q) v) w = 0
  rw [eq_neg_of_add_eq_zero_left hrel]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.neg_apply, Pi.smul_apply,
    Finset.sum_apply, smul_neg, Finset.sum_neg_distrib, smul_comm _ ((-1 : ℤ) ^ (p + 1)),
    ← Finset.smul_sum] at hright ⊢
  rw [hright, smul_zero, neg_zero]

/-- The coordinates of the values against the cycles of the second factor. -/
theorem exists_coordinates_value {p q : ℕ} (hr : p + q = r) {ι : Type v} [Fintype ι]
    (b : Module.Basis ι ℂ (singularCohomologyB ℂ X ℂ p)) :
    ∃ y : ι → singularCohomologyB ℂ Y ℂ q, ∀ (z : singularChain X p)
      (hz : singularChainBoundary X p z = 0) (w : singularChain Y q)
      (hw : singularChainBoundary Y q w = 0),
      ∑ i, evalClass z hz (b i) * evalClass w hw (y i) =
        Finsupp.linearCombination ℤ φ (crossChain r z w) := by
  -- the class of a cycle of the second factor
  let L : singularChain Y q → singularChain X p →ₗ[ℤ] ℂ := fun w =>
    ((evalChainCochain w).restrictScalars ℤ).comp
      (Finsupp.linearCombination ℤ (crossValue φ p q))
  have hL : ∀ z w, L w z =
      Finsupp.linearCombination ℤ (Finsupp.linearCombination ℤ (crossValue φ p q) z) w :=
    fun _ _ => rfl
  have hclass : ∀ w : cycles Y q, ∃ a : singularCohomologyB ℂ X ℂ p, ∀ z hz,
      evalClass z hz a = L w z := fun w => by
    obtain ⟨a, ha⟩ := exists_class_of_functional ((L w).comp (cycles X p).subtype)
      fun v z hzv => by
        rw [LinearMap.comp_apply, Submodule.subtype_apply, hzv, hL]
        exact linearCombination_cross_boundary_left hφ hr v
          (boundary_eq_zero_of_mem_relativeCycles w.2)
    exact ⟨a, ha⟩
  choose a ha using hclass
  have hadd : ∀ w w', a (w + w') = a w + a w' := fun w w' => ext_evalClass fun z hz => by
    rw [map_add, ha, ha, ha, hL, hL, hL, Submodule.coe_add, map_add]
  have hcoord : ∀ i, ∃ y : singularCohomologyB ℂ Y ℂ q, ∀ w (hw : singularChainBoundary Y q w = 0),
      evalClass w hw y = b.repr (a ⟨w, mem_cycles hw⟩) i := fun i => by
    refine exists_class_of_functional (AddMonoidHom.mk' (fun w => b.repr (a w) i)
      fun w w' => by rw [hadd, map_add, Finsupp.add_apply]).toIntLinearMap fun u w hwu => ?_
    have h0 : a w = 0 := ext_evalClass fun z hz => by
      rw [ha, map_zero, hwu, hL]
      exact linearCombination_cross_boundary_right hφ hr hz u
    simp [h0]
  choose y hy using hcoord
  refine ⟨y, fun z hz w hw => ?_⟩
  rw [linearCombination_crossChain, ← hL, ← ha ⟨w, mem_cycles hw⟩ z hz]
  conv_rhs => rw [← b.sum_repr (a ⟨w, mem_cycles hw⟩), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy, map_smul, smul_eq_mul, mul_comm]

end Values

/-- The pull-back to a product along the first projection. -/
abbrev pullFst : ComplexCohomology X →ₐ[ℂ] ComplexCohomology (X × Y) :=
  ComplexCohomology.pullback (⟨Prod.fst, continuous_fst⟩ : C(X × Y, X))

/-- The pull-back to a product along the second projection. -/
abbrev pullSnd : ComplexCohomology Y →ₐ[ℂ] ComplexCohomology (X × Y) :=
  ComplexCohomology.pullback (⟨Prod.snd, continuous_snd⟩ : C(X × Y, Y))

/-- A cross product of homogeneous classes is homogeneous. -/
theorem isPureDegree_cross {p q : ℕ} (a : singularCohomologyB ℂ X ℂ p)
    (b : singularCohomologyB ℂ Y ℂ q) :
    IsPureDegree (p + q) (pullFst (Y := Y) (ComplexCohomology.of p a) *
      pullSnd (X := X) (ComplexCohomology.of q b)) :=
  (IsPureDegree.pullback _ ⟨a, rfl⟩).mul (IsPureDegree.pullback _ ⟨b, rfl⟩)

/-- **Coordinates.**  If the cohomology of `X` is finite dimensional up to degree `n`, a class
of degree `n` of `X × Y` is a sum of cross products with the vectors of bases. -/
theorem exists_coordinates {n : ℕ} {ι : Fin (n + 1) → Type v} [∀ p, Fintype (ι p)]
    (b : ∀ p : Fin (n + 1), Module.Basis (ι p) ℂ (singularCohomologyB ℂ X ℂ p))
    (c : singularCohomologyB ℂ (X × Y) ℂ n) :
    ∃ y : ∀ p : Fin (n + 1), ι p → singularCohomologyB ℂ Y ℂ (n - p),
      ComplexCohomology.of n c = ∑ p : Fin (n + 1), ∑ i,
        pullFst (Y := Y) (ComplexCohomology.of (p : ℕ) (b p i)) *
          pullSnd (X := X) (ComplexCohomology.of (n - p) (y p i)) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq c
  choose y hy using fun p : Fin (n + 1) =>
    exists_coordinates_value φ.2 (q := n - p) (by omega) (b p)
  refine ⟨y, ?_⟩
  have hterm : ∀ (p : Fin (n + 1)) i, IsPureDegree n
      (pullFst (Y := Y) (ComplexCohomology.of (p : ℕ) (b p i)) *
        pullSnd (X := X) (ComplexCohomology.of (n - p) (y p i))) := fun p i => by
    have h := isPureDegree_cross (b p i) (y p i)
    rwa [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 p.isLt)] at h
  choose e he using hterm
  obtain ⟨d, hd⟩ : ∃ d, (∑ p : Fin (n + 1), ∑ i, pullFst (Y := Y)
      (ComplexCohomology.of (p : ℕ) (b p i)) *
        pullSnd (X := X) (ComplexCohomology.of (n - p) (y p i))) = ComplexCohomology.of n d :=
    ⟨∑ p, ∑ i, e p i, by simp only [he, map_sum]⟩
  rw [hd]
  refine congrArg (ComplexCohomology.of n) (sub_eq_zero.1
    (eq_zero_of_evalClass_crossChain _ fun p q hr z w hz hw => ?_))
  have h1 := congrArg (evalCycle (crossChain n z w) (singularChainBoundary_crossChain hr hz hw)) hd
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq d
  rw [evalCycle_of_mk, map_sum] at h1
  have hp : p < n + 1 := by omega
  refine (map_sub (evalClass (crossChain n z w) (singularChainBoundary_crossChain hr hz hw))
    _ _).trans (sub_eq_zero.2 (Eq.trans ?_ h1))
  simp only [map_sum, evalCycle_crossChain hr hz hw]
  rw [Finset.sum_eq_single (⟨p, hp⟩ : Fin (n + 1)) (fun p' _ hne => Finset.sum_eq_zero fun i _ => by
    rw [evalCycle_of_ne z hz (fun h => hne (Fin.ext h)), zero_mul]) (by simp)]
  obtain rfl : q = n - p := by omega
  refine ((hy ⟨p, hp⟩ z hz w hw).symm.trans (Finset.sum_congr rfl fun i _ => ?_))
  obtain ⟨α, hα⟩ := singularCohomologyB.exists_mk_eq (b ⟨p, hp⟩ i)
  obtain ⟨β, hβ⟩ := singularCohomologyB.exists_mk_eq (y ⟨p, hp⟩ i)
  rw [← hα, ← hβ]
  exact congrArg₂ (· * ·) (evalCycle_of_mk z hz α).symm (evalCycle_of_mk w hw β).symm

end StableMappingClass.Recon

/-
The value of the class of a central extension on the cycle of a surface group.
-/
import Canon.Lemmas.StableMappingClass.ExtensionClass.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality

/-!
# The class of an extension on the cycle of a surface

If elements `a i`, `b i` have commutators of product `1`, the sum over `i` of the squares
`(a i, b i)`, each corrected by the product of the commutators before it, is a cycle.  The class of
an extension by `t` pulled back along `P` is `m` on it when lifts of `P (a i)`, `P (b i)` have
commutators of product `t ^ m`, whatever cocycle represents the class.

## Main results

* `StableMappingClass.IsExtensionClass.exists_cycle_sum`: the value on the cycle.
* `StableMappingClass.cycle_sum_eq_of_π_eq`: the value is that of every representative.
-/

open groupCohomology CategoryTheory

namespace StableMappingClass

variable {k B C : Type} [CommRing k] [Group B] [Group C] {A : Type*} [Group A]
  {q : A →* B} {t : A}

/-- The cycle of a surface group sees no coboundary. -/
theorem cycle_sum_coboundary {n : ℕ} (a b : Fin n → C)
    (h : Fin.partialProd (fun i => a i * b i * (b i * a i)⁻¹) (Fin.last n) = 1) (c : C → k) :
    let f := fun u v : C => c u + c v - c (u * v)
    ∑ i, (f (a i) (b i) - f (b i) (a i) - f (a i * b i * (b i * a i)⁻¹) (b i * a i) +
      f (Fin.partialProd (fun j => a j * b j * (b j * a j)⁻¹) i.castSucc)
        (a i * b i * (b i * a i)⁻¹)) = 0 := by
  let p := fun j : Fin (n + 1) => c (Fin.partialProd (fun i => a i * b i * (b i * a i)⁻¹) j)
  have e : ∑ i : Fin n, (p i.castSucc - p i.succ) = 0 := by
    have h1 := Fin.sum_univ_castSucc p
    have h2 := Fin.sum_univ_succ p
    rw [show p (Fin.last n) = p 0 by simp only [p, h, Fin.partialProd_zero]] at h1
    rw [Finset.sum_sub_distrib]
    linear_combination h2 - h1
  refine (Finset.sum_congr rfl fun i _ => ?_).trans e
  simp only [p, Fin.partialProd_succ, inv_mul_cancel_right]
  ring

/-- Two cocycles of one class have the same value on the cycle of a surface group. -/
theorem cycle_sum_eq_of_π_eq {n : ℕ} (a b : Fin n → C)
    (h : Fin.partialProd (fun i => a i * b i * (b i * a i)⁻¹) (Fin.last n) = 1)
    {z z' : cocycles (Rep.trivial k C k) 2} (hz : π _ 2 z = π _ 2 z') :
    (∑ i, (iCocycles _ 2 z ![a i, b i] - iCocycles _ 2 z ![b i, a i] -
        iCocycles _ 2 z ![a i * b i * (b i * a i)⁻¹, b i * a i] +
        iCocycles _ 2 z ![Fin.partialProd (fun j => a j * b j * (b j * a j)⁻¹) i.castSucc,
          a i * b i * (b i * a i)⁻¹]) : k) =
      ∑ i, (iCocycles _ 2 z' ![a i, b i] - iCocycles _ 2 z' ![b i, a i] -
        iCocycles _ 2 z' ![a i * b i * (b i * a i)⁻¹, b i * a i] +
        iCocycles _ 2 z' ![Fin.partialProd (fun j => a j * b j * (b j * a j)⁻¹) i.castSucc,
          a i * b i * (b i * a i)⁻¹]) := by
  have h0 : π (Rep.trivial k C k) 2 (z - z') = 0 := by rw [map_sub, sub_eq_zero, hz]
  rw [TrivialCup.π_eq_zero_iff,
    show (ComplexShape.up ℕ).prev 2 = 1 from CochainComplex.prev_nat_succ 1] at h0
  obtain ⟨w, hw⟩ := h0
  let c : C → k := fun u => w ![u]
  have hc : ∀ u v : C, (iCocycles _ 2 z ![u, v] : k) =
      iCocycles _ 2 z' ![u, v] + (c u + c v - c (u * v)) := by
    intro u v
    rw [← sub_eq_iff_eq_add', show (iCocycles _ 2 z ![u, v] : k) - iCocycles _ 2 z' ![u, v] =
      iCocycles (Rep.trivial k C k) 2 (z - z') ![u, v] by rw [map_sub]; rfl, ← hw]
    refine (congrFun ((ConcreteCategory.congr_hom
      ((inhomogeneousCochains _).toCycles_i 1 2) w).trans (by rw [inhomogeneousCochains.d_def]))
      ![u, v]).trans ?_
    have hwc : w = fun y => c (y 0) := funext fun y => congrArg w (funext fun i => by
      fin_cases i; rfl)
    rw [hwc]
    refine (d_one_apply c ![u, v]).trans ?_
    simp [c]
    ring
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (cycle_sum_coboundary a b h c)
  rw [hc, hc, hc, hc]
  ring

/-- The value of the pulled back class on the cycle of a surface group is the exponent of `t` in
the product of the commutators of lifts. -/
theorem IsExtensionClass.exists_cycle_sum {e : groupCohomology (Rep.trivial k B k) 2}
    (he : IsExtensionClass q t e) (P : C →* B) {n : ℕ} (a b : Fin n → C) (y y' : Fin n → A)
    {m : ℤ} (hy : ∀ i, q (y i) = P (a i)) (hy' : ∀ i, q (y' i) = P (b i))
    (h1 : Fin.partialProd (fun i => a i * b i * (b i * a i)⁻¹) (Fin.last n) = 1)
    (hm : Fin.partialProd (fun i => y i * y' i * (y' i * y i)⁻¹) (Fin.last n) = t ^ m) :
    ∃ z : cocycles (Rep.trivial k C k) 2,
      π _ 2 z = groupCohomology.map (A := Rep.trivial k B k) P (𝟙 _) 2 e ∧
        (∑ i, (iCocycles _ 2 z ![a i, b i] - iCocycles _ 2 z ![b i, a i] -
          iCocycles _ 2 z ![a i * b i * (b i * a i)⁻¹, b i * a i] +
          iCocycles _ 2 z ![Fin.partialProd (fun j => a j * b j * (b j * a j)⁻¹) i.castSucc,
            a i * b i * (b i * a i)⁻¹]) : k) = (m : k) := by
  obtain ⟨-, hc, ho, hk, s, c, z, hs, hfs, hz, rfl⟩ := he
  refine ⟨cocyclesMap (A := Rep.trivial k B k) (B := Rep.trivial k C k) P (𝟙 _) 2 z,
    by erw [groupCohomology.π_map_apply]; rfl, ?_⟩
  let F : C → C → ℤ := fun u v => c (P u) (P v)
  let σ : C → A := fun u => s (P u)
  have hzu : ∀ u v, (iCocycles (Rep.trivial k C k) 2
      (cocyclesMap (A := Rep.trivial k B k) (B := Rep.trivial k C k) P (𝟙 _) 2 z) ![u, v] : k) =
        (F u v : k) := by
    intro u v
    have e : P ∘ ![u, v] = ![P u, P v] := funext fun i => by fin_cases i <;> rfl
    refine (congrFun (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
      (cochainsMap (A := Rep.trivial k B k) (B := Rep.trivial k C k) P (𝟙 _)) 2) z) ![u, v]).trans
        ?_
    refine (hz (P ∘ ![u, v])).trans ?_
    simp [F]
  have hmul : ∀ u v, σ u * σ v = t ^ F u v * σ (u * v) := fun u v => by
    simp only [σ, F, hfs, map_mul]
  have hcent : ∀ (i : ℤ) (g : A), t ^ i * g = g * t ^ i := fun i g =>
    (zpow_mul_comm_of_mem_center hc i g).symm
  have hlift : ∀ (w : A) u, q w = P u → ∃ i : ℤ, w = t ^ i * σ u := by
    intro w u hw
    have h' : w * (σ u)⁻¹ ∈ q.ker := by simp [σ, hs, hw]
    rw [hk, Subgroup.mem_zpowers_iff] at h'
    obtain ⟨i, hi⟩ := h'
    exact ⟨i, by rw [hi]; group⟩
  have sw : ∀ (i j : ℤ) u v, t ^ i * σ u * (t ^ j * σ v) = t ^ (i + j + F u v) * σ (u * v) := by
    intro i j u v
    rw [mul_assoc (t ^ i), ← mul_assoc (σ u), ← hcent j (σ u), mul_assoc, hmul, zpow_add, zpow_add]
    group
  have hcomm : ∀ i, y i * y' i * (y' i * y i)⁻¹ =
      t ^ (F (a i) (b i) - F (b i) (a i) - F (a i * b i * (b i * a i)⁻¹) (b i * a i)) *
        σ (a i * b i * (b i * a i)⁻¹) := by
    intro i
    obtain ⟨α, hα⟩ := hlift _ _ (hy i)
    obtain ⟨β, hβ⟩ := hlift _ _ (hy' i)
    rw [mul_inv_eq_iff_eq_mul, hα, hβ, sw, sw, sw, inv_mul_cancel_right]
    congr 2
    ring
  let h (i : Fin n) := a i * b i * (b i * a i)⁻¹
  let d (i : Fin n) : ℤ := F (a i) (b i) - F (b i) (a i) - F (h i) (b i * a i) +
    F (Fin.partialProd h i.castSucc) (h i)
  have key : ∀ j : Fin (n + 1), Fin.partialProd (fun i => y i * y' i * (y' i * y i)⁻¹) j =
      t ^ (Fin.partialProd (fun i => Multiplicative.ofAdd (d i)) j).toAdd *
        t ^ (-F 1 1) * σ (Fin.partialProd h j) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have := hmul 1 1
      rw [one_mul] at this
      rw [Fin.partialProd_zero, Fin.partialProd_zero, Fin.partialProd_zero,
        mul_right_cancel this]
      simp
    | succ i ih =>
      rw [Fin.partialProd_succ, Fin.partialProd_succ, Fin.partialProd_succ, ih, hcomm, toAdd_mul,
        toAdd_ofAdd, ← zpow_add, ← zpow_add, sw]
      congr 2
      simp only [d, h]
      ring
  have hk' := key (Fin.last n)
  have h11 := hmul 1 1
  rw [one_mul] at h11
  rw [hm, h1, mul_right_cancel h11, ← zpow_add, ← zpow_add,
    zpow_eq_zpow_iff_of_not_isOfFinOrder ho] at hk'
  have hsum : (Fin.partialProd (fun i => Multiplicative.ofAdd (d i)) (Fin.last n)).toAdd =
      ∑ i, d i := by
    rw [Fin.partialProd, Fin.val_last, List.take_of_length_le (by simp), List.prod_ofFn, toAdd_prod]
    rfl
  rw [hsum] at hk'
  have e : m = ∑ i, d i := by linarith
  rw [e, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hzu, d, h, Int.cast_sub, Int.cast_add]

end StableMappingClass

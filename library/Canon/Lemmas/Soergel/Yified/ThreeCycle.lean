import Canon.Lemmas.Soergel.HochschildOperators
import Canon.Lemmas.Soergel.SymmetricValues
import Canon.Lemmas.Soergel.YifiedOperators
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A twisted action along a cycle of three strands with a non-zero correction

On the exterior algebra in two generators `a`, `b`, all variables acting by zero, the cycle
`0 → 1 → 2 → 0` has the dot-sliding homotopies `-(a + b)`, `a`, `b`, whose sum vanishes, and the
second higher homotopy `a b`. The differential is zero, while the correction of `u 2` along the
cycle from the strand `0` is again `a b`.

* `Soergel.threeCycleClass_injective`: on Hochschild cohomology nothing is lost.

## Main definitions

* `Soergel.threeCycleComplex`, `Soergel.TwistedAction.threeCycle`.
-/

noncomputable section

namespace Soergel

/-- The degrees of `1`, `a`, `b`, `a b`. -/
def threeCycleDegree : Fin 4 → ℤ × ℤ :=
  ![(0, 0), (2, -1), (2, -1), (4, -2)]

/-- The part of a bidegree: the span of the basis vectors of that degree. -/
def threeCyclePiece (a b : ℤ) : Submodule ℚ (Fin 4 → ℚ) where
  carrier := {m | ∀ i, threeCycleDegree i ≠ (a, b) → m i = 0}
  add_mem' {m m'} hm hm' i hi := by simp [hm i hi, hm' i hi]
  zero_mem' _ _ := rfl
  smul_mem' c m hm i hi := by simp [hm i hi]

/-- The exterior algebra in two generators, with the variables and the differential zero. -/
def threeCycleComplex : BimoduleComplex ℚ 3 where
  carrier := Fin 4 → ℚ
  xl _ := 0
  xr _ := 0
  xl_comm _ _ := rfl
  xr_comm _ _ := rfl
  xl_xr_comm _ _ := rfl
  piece := threeCyclePiece
  isInternal := by
    classical
    refine Internal.isInternal_of_proj _ (eq_top_iff.mpr fun v _ => ?_)
      (fun p => LinearMap.pi fun i => if threeCycleDegree i = p then LinearMap.proj i else 0)
      (fun p v hv => funext fun i => ?_) (fun p q hpq v hv => funext fun i => ?_)
    · rw [← Finset.univ_sum_single v]
      refine sum_mem fun i _ => Submodule.mem_iSup_of_mem (threeCycleDegree i) fun j hj => ?_
      rcases eq_or_ne j i with rfl | hji
      · exact absurd rfl hj
      · exact Pi.single_eq_of_ne hji _
    · rw [LinearMap.pi_apply]
      split_ifs with h
      · rfl
      · exact (hv i h).symm
    · rw [LinearMap.pi_apply]
      split_ifs with h
      · exact hv i (h ▸ hpq)
      · rfl
  xl_mem _ _ _ _ _ := zero_mem _
  xr_mem _ _ _ _ _ := zero_mem _
  d := 0
  d_xl _ := rfl
  d_xr _ := rfl
  d_mem _ _ _ _ := zero_mem _
  d_comp_d := rfl

/-- Multiplication by `a`. -/
def threeCycleA : Module.End ℚ threeCycleComplex.carrier :=
  LinearMap.pi ![0, LinearMap.proj 0, 0, LinearMap.proj 2]

/-- Multiplication by `b`. -/
def threeCycleB : Module.End ℚ threeCycleComplex.carrier :=
  LinearMap.pi ![0, 0, LinearMap.proj 0, -LinearMap.proj 1]

/-- The homotopies of the three strands. -/
def threeCycleXi : Fin 3 → Module.End ℚ threeCycleComplex.carrier :=
  ![-(threeCycleA + threeCycleB), threeCycleA, threeCycleB]

theorem threeCycleA_apply (m : Fin 4 → ℚ) : threeCycleA m = ![0, m 0, 0, m 2] :=
  funext fun (i : Fin 4) => by fin_cases i <;> rfl

theorem threeCycleB_apply (m : Fin 4 → ℚ) : threeCycleB m = ![0, 0, m 0, -(m 1)] :=
  funext fun (i : Fin 4) => by fin_cases i <;> rfl

theorem threeCycle_products :
    threeCycleA * threeCycleA = 0 ∧ threeCycleB * threeCycleB = 0 ∧
      threeCycleB * threeCycleA = -(threeCycleA * threeCycleB) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine LinearMap.ext fun (m : Fin 4 → ℚ) => funext fun (i : Fin 4) => ?_
  all_goals fin_cases i
  all_goals simp [threeCycleA, threeCycleB]
  all_goals rfl

theorem threeCycleXi_sq (i : Fin 3) : threeCycleXi i * threeCycleXi i = 0 := by
  obtain ⟨hA, hB, hBA⟩ := threeCycle_products
  fin_cases i
  · simp [threeCycleXi, add_mul, mul_add, hA, hB, hBA]
  · simpa [threeCycleXi] using hA
  · simpa [threeCycleXi] using hB

theorem threeCycleXi_anticomm (i j : Fin 3) :
    threeCycleXi i * threeCycleXi j = -(threeCycleXi j * threeCycleXi i) := by
  obtain ⟨hA, hB, hBA⟩ := threeCycle_products
  fin_cases i <;> fin_cases j <;> simp [threeCycleXi, add_mul, mul_add, hA, hB, hBA]

theorem sum_threeCycleXi : ∑ i, threeCycleXi i = 0 := by
  simp [threeCycleXi, Fin.sum_univ_three]

theorem commute_threeCycleU (i : Fin 3) :
    Commute (threeCycleA * threeCycleB) (threeCycleXi i) := by
  obtain ⟨hA, hB, hBA⟩ := threeCycle_products
  have h1 : Commute (threeCycleA * threeCycleB) threeCycleA := by
    rw [commute_iff_eq, mul_assoc, hBA, mul_neg, ← mul_assoc, hA, zero_mul, neg_zero]
  have h2 : Commute (threeCycleA * threeCycleB) threeCycleB := by
    rw [commute_iff_eq, ← mul_assoc threeCycleB, hBA, neg_mul, mul_assoc, hB, mul_zero, neg_zero]
  fin_cases i
  · exact (h1.add_right h2).neg_right
  · exact h1
  · exact h2

theorem hasBidegree_threeCycleAB :
    threeCycleComplex.HasBidegree threeCycleA 2 (-1) ∧
      threeCycleComplex.HasBidegree threeCycleB 2 (-1) := by
  have key : ∀ (a b : ℤ) (m : Fin 4 → ℚ), m ∈ threeCyclePiece a b →
      threeCycleA m ∈ threeCyclePiece (a + 2) (b + -1) ∧
        threeCycleB m ∈ threeCyclePiece (a + 2) (b + -1) := by
    intro a b m hm
    rw [threeCycleA_apply, threeCycleB_apply]
    have h0 : ¬((0, 0) : ℤ × ℤ) = (a, b) → m 0 = 0 := hm 0
    have h1 : ¬((2, -1) : ℤ × ℤ) = (a, b) → m 1 = 0 := hm 1
    have h2 : ¬((2, -1) : ℤ × ℤ) = (a, b) → m 2 = 0 := hm 2
    rw [Prod.mk.injEq] at h0 h1 h2
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i
    · exact fun _ => rfl
    · change ¬((2, -1) : ℤ × ℤ) = (a + 2, b + -1) → m 0 = 0
      rw [Prod.mk.injEq]
      exact fun hi => h0 (by omega)
    · exact fun _ => rfl
    · change ¬((4, -2) : ℤ × ℤ) = (a + 2, b + -1) → m 2 = 0
      rw [Prod.mk.injEq]
      exact fun hi => h2 (by omega)
    · exact fun _ => rfl
    · exact fun _ => rfl
    · change ¬((2, -1) : ℤ × ℤ) = (a + 2, b + -1) → m 0 = 0
      rw [Prod.mk.injEq]
      exact fun hi => h0 (by omega)
    · change ¬((4, -2) : ℤ × ℤ) = (a + 2, b + -1) → -(m 1) = 0
      rw [Prod.mk.injEq]
      exact fun hi => by rw [h1 (by omega), neg_zero]
  exact ⟨fun a b m hm => (key a b m hm).1, fun a b m hm => (key a b m hm).2⟩

theorem koszulOn_threeCycle : threeCycleComplex.koszulOn Finset.univ = 0 := by
  rw [BimoduleComplex.koszulOn]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show threeCycleComplex.theta i = 0 from sub_self _, map_zero, zero_mul]

/-- The cochain with the value `v` on every set of exterior generators. -/
def threeCycleCochain (v : Fin 4 → ℚ) : threeCycleComplex.KoszulCochains Finset.univ :=
  fun _ => v

/-- Its class. -/
def threeCycleClass (v : Fin 4 → ℚ) : threeCycleComplex.HochschildTotal Finset.univ :=
  Submodule.Quotient.mk
    ⟨threeCycleCochain v, LinearMap.mem_ker.mpr (LinearMap.congr_fun koszulOn_threeCycle _)⟩

/-- The class is zero only for `v = 0`. -/
theorem threeCycleClass_injective {v w : Fin 4 → ℚ}
    (h : threeCycleClass v = threeCycleClass w) : v = w := by
  obtain ⟨c, hc⟩ := (Submodule.Quotient.eq _).mp h
  have h2 := congrFun (hc.symm.trans (LinearMap.congr_fun koszulOn_threeCycle c))
    ⟨∅, Finset.empty_subset _⟩
  exact sub_eq_zero.mp h2

/-- The twisted action along the cycle. -/
def TwistedAction.threeCycle : TwistedAction threeCycleComplex (finRotate 3) where
  ξ := threeCycleXi
  u l := if l = 2 then threeCycleA * threeCycleB else 0
  isTwistedAction :=
    { map_symmetric := map_symmetric_of_perm (finRotate 3) fun _ => rfl
      x_x := fun _ _ => Commute.refl _
      y_y := fun _ _ => Commute.refl _
      x_y := fun _ _ => Commute.refl _
      x_d := fun _ => Commute.refl _
      y_d := fun _ => Commute.refl _
      x_ξ := fun _ _ => Commute.zero_left _
      y_ξ := fun _ _ => Commute.zero_left _
      x_u := fun _ _ => Commute.zero_left _
      y_u := fun _ _ => Commute.zero_left _
      u_u := fun l m => by
        split <;> split
        exacts [Commute.refl _, Commute.zero_right _, Commute.zero_left _, Commute.zero_left _]
      u_ξ := fun l i => by
        split
        exacts [commute_threeCycleU i, Commute.zero_left _]
      d_d := rfl
      ξ_sq := threeCycleXi_sq
      ξ_ξ := threeCycleXi_anticomm
      d_ξ := fun _ => by
        change (0 : Module.End ℚ threeCycleComplex.carrier) * _ + _ * 0 = 0 - 0
        rw [zero_mul, mul_zero, add_zero, sub_zero]
      u_zero := rfl
      u_eq_zero := fun _ hl => absurd hl not_top_lt
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      d_u := fun l _ => by
        change (0 : Module.End ℚ threeCycleComplex.carrier) * _ - _ * 0 =
          ∑ i, hTwo l 0 0 * threeCycleXi i
        rw [← Finset.mul_sum, sum_threeCycleXi, mul_zero, zero_mul, mul_zero, sub_zero] }
  hasBidegree_ξ i := by
    obtain ⟨hA, hB⟩ := hasBidegree_threeCycleAB
    fin_cases i
    · exact fun a b m hm => neg_mem (add_mem (hA a b m hm) (hB a b m hm))
    · exact hA
    · exact hB
  hasBidegree_u l := by
    split
    · subst l
      exact (hasBidegree_threeCycleAB.1.mul hasBidegree_threeCycleAB.2).of_eq (by norm_num)
        (by norm_num)
    · exact BimoduleComplex.hasBidegree_zero

namespace TwistedAction

open BimoduleComplex

/-- All strands of the cycle of three are in one cycle. -/
theorem threeCycle_choice :
    ∀ c : Quotient (Equiv.Perm.SameCycle.setoid (finRotate 3)),
      Quotient.mk _ (0 : Fin 3) = c :=
  mk_eq_of_forall_sameCycle fun i => by
    refine ⟨(i.val : ℤ), ?_⟩
    rw [zpow_natCast]
    fin_cases i <;> decide

/-- As the homotopies sum to zero, the y-ified differential of the cycle vanishes. -/
theorem yifiedD_threeCycle : threeCycle.yifiedD = 0 := by
  have hd : threeCycleComplex.hochschildDifferential Finset.univ = 0 := by
    rw [hochschildDifferential]
    convert map_zero (threeCycleComplex.hochschildEnd Finset.univ)
    exact Subtype.ext rfl
  have hξ : ∑ i, threeCycle.hochschildXi Finset.univ i = 0 := by
    simp only [hochschildXi]
    rw [← map_sum]
    convert map_zero (threeCycleComplex.hochschildEnd Finset.univ)
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    exact sum_threeCycleXi
  rw [yifiedD, extensionDifferential, hd, map_zero, zero_add]
  simp only [← threeCycle_choice _]
  rw [← Finset.mul_sum, ← map_sum, hξ, map_zero, mul_zero]

end TwistedAction

end Soergel

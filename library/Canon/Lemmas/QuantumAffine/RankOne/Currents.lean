import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The rank-one currents on functions of subsets

For distinct nonzero points `x j` of a field and a parameter `q`, the functions on subsets `S` of
the index set carry the currents of the quantum loop algebra of `sl₂`: the modes of `x⁻` add an
index to the subset and those of `x⁺` remove one. These are the modules with q-character
`∏ (Y_a + Y_{a q²}⁻¹)`, `a = x / q`. Here the exchange relations and the commutator of the two
currents are proved.
-/

namespace QuantumAffine.RankOne

variable {ι K : Type*} [DecidableEq ι] [Field K] (x : ι → K) (q : K)

/-- The coefficient `∏ r ∈ U, (q⁻¹ x_j - q x_r) / (x_j - x_r)` of the lowering current. -/
def edgeCoeff (U : Finset ι) (j : ι) : K :=
  ∏ r ∈ U, (q⁻¹ * x j - q * x r) / (x j - x r)

/-- The mode `m` of the lowering current `x⁻`. -/
def lowering (m : ℤ) : Module.End K (Finset ι → K) :=
  LinearMap.pi fun T => ∑ j ∈ T, (x j ^ m * edgeCoeff x q (T.erase j) j) •
    LinearMap.proj (T.erase j)

variable [Fintype ι]

/-- The mode `m` of the raising current `x⁺`. -/
def raising (m : ℤ) : Module.End K (Finset ι → K) :=
  LinearMap.pi fun T => ∑ j ∈ Tᶜ, (x j ^ m * edgeCoeff x q⁻¹ (Tᶜ.erase j) j) •
    LinearMap.proj (insert j T)

omit [Fintype ι] in
/-- The values of `lowering`. -/
theorem lowering_apply (m : ℤ) (G : Finset ι → K) (T : Finset ι) :
    lowering x q m G T = ∑ j ∈ T, x j ^ m * edgeCoeff x q (T.erase j) j * G (T.erase j) := by
  simp [lowering, LinearMap.pi_apply, mul_assoc]

/-- The values of `raising`. -/
theorem raising_apply (m : ℤ) (G : Finset ι → K) (T : Finset ι) :
    raising x q m G T =
      ∑ j ∈ Tᶜ, x j ^ m * edgeCoeff x q⁻¹ (Tᶜ.erase j) j * G (insert j T) := by
  simp [raising, LinearMap.pi_apply, mul_assoc]

/-- The raising current is the lowering current for `q⁻¹`, conjugated by complementation. -/
theorem raising_eq (m : ℤ) (G : Finset ι → K) (T : Finset ι) :
    raising x q m G T = lowering x q⁻¹ m (fun S => G Sᶜ) Tᶜ := by
  rw [raising_apply, lowering_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.compl_erase, compl_compl]

variable {x q}

omit [Fintype ι] in
/-- Splitting one index off `edgeCoeff`. -/
theorem edgeCoeff_erase {U : Finset ι} {r : ι} (h : r ∈ U) (j : ι) :
    edgeCoeff x q U j = (q⁻¹ * x j - q * x r) / (x j - x r) * edgeCoeff x q (U.erase r) j :=
  (Finset.mul_prod_erase U _ h).symm

omit [Fintype ι] in
/-- The exchange relation of the lowering current. -/
theorem lowering_exchange (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0) (hq : q ≠ 0)
    (n m : ℤ) :
    lowering x q (n + 1) * lowering x q m - q⁻¹ ^ 2 • (lowering x q m * lowering x q (n + 1)) =
      q⁻¹ ^ 2 • (lowering x q n * lowering x q (m + 1)) -
        lowering x q (m + 1) * lowering x q n := by
  refine LinearMap.ext fun G => funext fun T => ?_
  rw [← sub_eq_zero]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Module.End.mul_apply, lowering_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨j, l⟩ hp
    obtain ⟨hj, hl⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hlj, hlT⟩ := Finset.mem_erase.1 hl
    have h₁ : x j - x l ≠ 0 := sub_ne_zero.2 (hx.ne (Ne.symm hlj))
    have h₂ : x l - x j ≠ 0 := sub_ne_zero.2 (hx.ne hlj)
    dsimp only
    rw [edgeCoeff_erase (Finset.mem_erase.2 ⟨hlj, hlT⟩) j,
      edgeCoeff_erase (Finset.mem_erase.2 ⟨Ne.symm hlj, hj⟩) l,
      Finset.erase_right_comm (a := l) (b := j)]
    simp only [zpow_add_one₀ (hx0 _)]
    field_simp
    ring
  · rintro ⟨j, l⟩ hp _ h
    obtain ⟨_, hl⟩ := Finset.mem_sigma.1 hp
    exact (Finset.mem_erase.1 hl).1 (congrArg Sigma.fst h)
  · rintro ⟨j, l⟩ hp
    obtain ⟨hj, hl⟩ := Finset.mem_sigma.1 hp
    obtain ⟨hlj, hlT⟩ := Finset.mem_erase.1 hl
    exact Finset.mem_sigma.2 ⟨hlT, Finset.mem_erase.2 ⟨Ne.symm hlj, hj⟩⟩

/-- The exchange relation of the raising current. -/
theorem raising_exchange (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0) (hq : q ≠ 0)
    (n m : ℤ) :
    raising x q (n + 1) * raising x q m - q ^ 2 • (raising x q m * raising x q (n + 1)) =
      q ^ 2 • (raising x q n * raising x q (m + 1)) - raising x q (m + 1) * raising x q n := by
  refine LinearMap.ext fun G => funext fun T => ?_
  have h := congrFun (LinearMap.congr_fun (lowering_exchange hx hx0 (inv_ne_zero hq) n m)
    fun S => G Sᶜ) Tᶜ
  have hc : ∀ a b, raising x q a (raising x q b G) T =
      lowering x q⁻¹ a (lowering x q⁻¹ b fun S => G Sᶜ) Tᶜ := fun a b => by
    rw [raising_eq]
    simp only [raising_eq x q b, compl_compl]
  simpa [hc, Module.End.mul_apply] using h

/-- The eigenvalue at the subset `T` of the commutator of modes of `x⁺` and `x⁻` of total degree
`N`. -/
def commutatorValue (x : ι → K) (q : K) (N : ℤ) (T : Finset ι) : K :=
  (∑ j ∈ Tᶜ, x j ^ N * edgeCoeff x q⁻¹ (Tᶜ.erase j) j * edgeCoeff x q T j) -
    ∑ j ∈ T, x j ^ N * edgeCoeff x q⁻¹ Tᶜ j * edgeCoeff x q (T.erase j) j

/-- The two currents commute up to a function of the total mode. -/
theorem raising_lowering_commutator (hx : Function.Injective x) (hx0 : ∀ j, x j ≠ 0) (hq : q ≠ 0)
    (a b : ℤ) (G : Finset ι → K) (T : Finset ι) :
    raising x q a (lowering x q b G) T - lowering x q b (raising x q a G) T =
      commutatorValue x q (a + b) T * G T := by
  simp only [lowering_apply, raising_apply]
  have h₁ : ∀ j ∈ Tᶜ, x j ^ a * edgeCoeff x q⁻¹ (Tᶜ.erase j) j *
      (∑ l ∈ insert j T, x l ^ b * edgeCoeff x q ((insert j T).erase l) l *
        G ((insert j T).erase l)) =
      x j ^ (a + b) * edgeCoeff x q⁻¹ (Tᶜ.erase j) j * edgeCoeff x q T j * G T +
        ∑ l ∈ T, x j ^ a * x l ^ b * edgeCoeff x q⁻¹ (Tᶜ.erase j) j *
          edgeCoeff x q ((insert j T).erase l) l * G ((insert j T).erase l) := fun j hj => by
    rw [Finset.sum_insert (Finset.mem_compl.1 hj),
      Finset.erase_insert (Finset.mem_compl.1 hj), mul_add, zpow_add₀ (hx0 j), Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun l _ => by ring
  have h₂ : ∀ l ∈ T, x l ^ b * edgeCoeff x q (T.erase l) l *
      (∑ j ∈ (T.erase l)ᶜ, x j ^ a * edgeCoeff x q⁻¹ ((T.erase l)ᶜ.erase j) j *
        G (insert j (T.erase l))) =
      x l ^ (a + b) * edgeCoeff x q⁻¹ Tᶜ l * edgeCoeff x q (T.erase l) l * G T +
        ∑ j ∈ Tᶜ, x j ^ a * x l ^ b * edgeCoeff x q⁻¹ ((T.erase l)ᶜ.erase j) j *
          edgeCoeff x q (T.erase l) l * G (insert j (T.erase l)) := fun l hl => by
    have hl' : l ∉ Tᶜ := fun h => Finset.mem_compl.1 h hl
    rw [Finset.compl_erase, Finset.sum_insert hl', Finset.erase_insert hl',
      Finset.insert_erase hl, mul_add, zpow_add₀ (hx0 l), Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl h₁, Finset.sum_congr rfl h₂, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_comm (s := T) (t := Tᶜ)]
  have h₃ : ∀ j ∈ Tᶜ, ∀ l ∈ T, x j ^ a * x l ^ b * edgeCoeff x q⁻¹ (Tᶜ.erase j) j *
      edgeCoeff x q ((insert j T).erase l) l * G ((insert j T).erase l) =
      x j ^ a * x l ^ b * edgeCoeff x q⁻¹ ((T.erase l)ᶜ.erase j) j *
        edgeCoeff x q (T.erase l) l * G (insert j (T.erase l)) := fun j hj l hl => by
    have hjT := Finset.mem_compl.1 hj
    have hjl : j ≠ l := fun h => hjT (h ▸ hl)
    have h₁ : x j - x l ≠ 0 := sub_ne_zero.2 (hx.ne hjl)
    have h₂ : x l - x j ≠ 0 := sub_ne_zero.2 (hx.ne (Ne.symm hjl))
    rw [Finset.erase_insert_of_ne hjl, Finset.compl_erase,
      edgeCoeff_erase (Finset.mem_insert_self j (T.erase l)) l,
      Finset.erase_insert (fun h => hjT (Finset.mem_of_mem_erase h)),
      edgeCoeff_erase (Finset.mem_erase.2 ⟨Ne.symm hjl, Finset.mem_insert_self l Tᶜ⟩) j,
      Finset.erase_right_comm (a := j) (b := l),
      Finset.erase_insert (fun h => Finset.mem_compl.1 h hl)]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl (h₃ j hj), commutatorValue, sub_mul,
    Finset.sum_mul, Finset.sum_mul]
  ring

end QuantumAffine.RankOne

import Canon.Other.Proofs.Lemmas.Analysis.Jet.Identity
import Canon.Other.Proofs.Lemmas.Analysis.SimplePole.Domain
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Complex
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.Hexagon
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.PhiPentagon
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.PhiProduct

/-!
# Identities of the associator at complex arguments

In a finite-dimensional algebra the associator at `(z • A, z • B)` is holomorphic at the
non-resonant
`z`, a connected open set containing zero, and its jets at zero are the associators of nilpotent
arguments. So the identities of the nilpotent associator hold at every such `z`.
-/

noncomputable section

open Set Filter Topology NormedSpace

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Canon.Jet.completeSpace_matrix

namespace Canon.Jet

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {n : ℕ}

omit [NormedAlgebra ℂ 𝔸] in
/-- First-order jets add. -/
theorem shift_add (x y : 𝔸) : shift n (x + y) = shift n x + shift n y := by
  ext i j
  simp only [shift_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- First-order jets commute with scalars. -/
theorem shift_smul (c : ℂ) (x : 𝔸) : shift n (c • x) = c • shift n x := by
  ext i j
  simp only [shift_apply, Matrix.smul_apply]
  split_ifs <;> simp

omit [NormedAlgebra ℂ 𝔸] in
/-- The product of two first-order jets lies two steps above the diagonal. -/
theorem shift_mul_shift (x y : 𝔸) (i j : Fin n) :
    (shift n x * shift n y) i j = if (j : ℕ) = i + 2 then x * y else 0 := by
  simpa using SimplePole.shift_prod_apply [x, y] i j

omit [NormedAlgebra ℂ 𝔸] in
/-- First-order jets of commuting elements commute. -/
theorem commute_shift {x y : 𝔸} (h : Commute x y) : Commute (shift n x) (shift n y) := by
  ext i j
  rw [shift_mul_shift, shift_mul_shift, h.eq]

/-- The jet of `z ↦ exp (z • x)`. -/
theorem jet_exp_id_smul [CompleteSpace 𝔸] (x : 𝔸) :
    jet n (fun z : ℂ => exp (z • x)) = exp (shift n x) := by
  simpa using jet_exp_smul (n := n) x 1

/-- First-order jets of an infinitesimal braid family form one. -/
theorem isInfinitesimalBraidFamily_shift {k : ℕ} {T : Fin k → Fin k → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) :
    IsInfinitesimalBraidFamily fun a b => shift n (T a b) where
  symm a b := congrArg (shift n) (hT.symm a b)
  diag a := by
    ext i j
    simp [shift_apply, hT.diag]
  disjoint h₁ h₂ h₃ h₄ h₅ h₆ := commute_shift (hT.disjoint h₁ h₂ h₃ h₄ h₅ h₆)
  fourTerm {a b c} h₁ h₂ h₃ := by
    simpa [shift_add] using commute_shift (n := n) (hT.fourTerm h₁ h₂ h₃)

end Canon.Jet

namespace Canon.SimplePole

open NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- The parameters at which the associator at the multiples of `A` and `B` is defined. -/
def phiDomain (A B : 𝔸) : Set ℂ := nonResonantSet A ∩ nonResonantSet B

/-- The domain of the associator is open. -/
theorem isOpen_phiDomain (A B : 𝔸) : IsOpen (phiDomain A B) :=
  (isOpen_nonResonantSet A).inter (isOpen_nonResonantSet B)

/-- Zero lies in the domain of the associator. -/
theorem zero_mem_phiDomain (A B : 𝔸) : (0 : ℂ) ∈ phiDomain A B :=
  ⟨zero_mem_nonResonantSet A, zero_mem_nonResonantSet B⟩

/-- The associator at the multiples of two elements is holomorphic. -/
theorem differentiableOn_complexPhi_smul (A B : 𝔸) :
    DifferentiableOn ℂ (fun z : ℂ => complexPhi (z • A) (z • B)) (phiDomain A B) :=
  differentiableOn_complexPhi (isOpen_phiDomain A B) (differentiableOn_id.smul_const A)
    (differentiableOn_id.smul_const B) (fun _ hz => hz.1) fun _ hz => hz.2

/-- The exponential of the multiples of an element is holomorphic. -/
theorem differentiable_exp_smul (x : 𝔸) : Differentiable ℂ fun z : ℂ => exp (z • x) :=
  fun z => (hasDerivAt_exp_smul_const' x z).differentiableAt

variable [FiniteDimensional ℂ 𝔸]

/-- Functions holomorphic where finitely many elements are non-resonant and with equal jets at zero
are equal there. -/
theorem eqOn_nonResonantSet {ι : Type*} [Finite ι] (A : ι → 𝔸) {f g : ℂ → 𝔸}
    (hf : DifferentiableOn ℂ f (⋂ i, nonResonantSet (A i)))
    (hg : DifferentiableOn ℂ g (⋂ i, nonResonantSet (A i)))
    (h : ∀ n, Jet.jet n f = Jet.jet n g) : EqOn f g (⋂ i, nonResonantSet (A i)) :=
  Jet.eqOn_of_jet_eq (isOpen_iInter_of_finite fun i => isOpen_nonResonantSet (A i))
    (isPreconnected_iInter_nonResonantSet A) (mem_iInter.2 fun i => zero_mem_nonResonantSet (A i))
    hf hg h

variable {A B : 𝔸} {z : ℂ}

omit [FiniteDimensional ℂ 𝔸] in
/-- The associator at two elements is analytic at the zero parameter. -/
theorem analyticAt_complexPhi_smul (A B : 𝔸) :
    AnalyticAt ℂ (fun w : ℂ => complexPhi (w • A) (w • B)) 0 :=
  (differentiableOn_complexPhi_smul A B).analyticAt
    ((isOpen_phiDomain A B).mem_nhds (zero_mem_phiDomain A B))

/-- Exchanging the arguments inverts the associator. -/
theorem complexPhi_swap_mul (hz : z ∈ phiDomain A B) :
    complexPhi (z • B) (z • A) * complexPhi (z • A) (z • B) = 1 := by
  have hU : (⋂ i, nonResonantSet (![A, B] i)) = phiDomain A B := by
    ext w; simp [phiDomain, Fin.forall_fin_two]
  refine eqOn_nonResonantSet ![A, B]
    (f := fun w : ℂ => complexPhi (w • B) (w • A) * complexPhi (w • A) (w • B))
    (g := fun _ => 1) ?_ (differentiableOn_const _) (fun n => ?_) (hU ▸ hz)
  · rw [hU]
    exact ((differentiableOn_complexPhi_smul B A).mono fun w hw => ⟨hw.2, hw.1⟩).mul
      (differentiableOn_complexPhi_smul A B)
  · rw [Jet.jet_mul (analyticAt_complexPhi_smul B A) (analyticAt_complexPhi_smul A B),
      jet_complexPhi, jet_complexPhi, Jet.jet_one]
    exact phi_swap_mul_phi Jet.isNilpotentSpace_strictUpper (Jet.shift_mem A) (Jet.shift_mem B)

/-- An element that intertwines both arguments intertwines the associators. -/
theorem complexPhi_intertwine {A' B' x : 𝔸} (hA : x * A = A' * x) (hB : x * B = B' * x)
    (hz : z ∈ phiDomain A B) (hz' : z ∈ phiDomain A' B') :
    x * complexPhi (z • A) (z • B) = complexPhi (z • A') (z • B') * x := by
  have hU : (⋂ i, nonResonantSet (![A, B, A', B'] i)) = phiDomain A B ∩ phiDomain A' B' := by
    ext w; simp [phiDomain, Fin.forall_fin_succ, and_assoc]
  have hd : DifferentiableOn ℂ (fun w : ℂ => complexPhi (w • A) (w • B))
      (phiDomain A B ∩ phiDomain A' B') :=
    (differentiableOn_complexPhi_smul A B).mono inter_subset_left
  have hd' : DifferentiableOn ℂ (fun w : ℂ => complexPhi (w • A') (w • B'))
      (phiDomain A B ∩ phiDomain A' B') :=
    (differentiableOn_complexPhi_smul A' B').mono inter_subset_right
  refine Jet.eqOn_of_taylor_eq
    (f := fun w : ℂ => x * complexPhi (w • A) (w • B))
    (g := fun w : ℂ => complexPhi (w • A') (w • B') * x)
    ((isOpen_phiDomain A B).inter (isOpen_phiDomain A' B'))
    (hU ▸ isPreconnected_iInter_nonResonantSet _)
    ⟨zero_mem_phiDomain A B, zero_mem_phiDomain A' B'⟩ (hd.const_mul x) (hd'.mul_const x)
    (fun k => ?_) ⟨hz, hz'⟩
  have h₁ := Jet.taylor_mul (f := fun _ : ℂ => x) analyticAt_const
    (analyticAt_complexPhi_smul A B) k
  have h₂ := Jet.taylor_mul (g := fun _ : ℂ => x) (analyticAt_complexPhi_smul A' B')
    analyticAt_const k
  rw [h₁, h₂, Finset.sum_eq_single_of_mem 0 (by simp), Finset.sum_eq_single_of_mem k (by simp)]
  rotate_left
  · intro i hi hik
    simp only [Finset.mem_range] at hi
    simp [Jet.taylor, iteratedDeriv_const, show k - i ≠ 0 by omega]
  · intro i _ hi
    simp [Jet.taylor, iteratedDeriv_const, hi]
  simp only [Jet.taylor, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Nat.sub_zero, Nat.sub_self]
  change x * Jet.taylor _ k = Jet.taylor _ k * x
  rw [taylor_complexPhi, taylor_complexPhi, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [mul_smul_comm, smul_mul_assoc]
  congr 1
  clear h₁ h₂
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← mul_assoc,
      mul_assoc (![A', B'] (f 0)), ← ih (fun i => f i.succ) (Finset.mem_univ _), ← mul_assoc]
    congr 1
    generalize f 0 = a
    fin_cases a
    · simpa using hA
    · simpa using hB

/-- Shifts by elements commuting with the arguments do not change the associator. -/
theorem complexPhi_add_central {S T : 𝔸} (hSA : Commute S A) (hSB : Commute S B)
    (hTA : Commute T A) (hTB : Commute T B) (hST : Commute S T) (hz : z ∈ phiDomain A B)
    (hz' : z ∈ phiDomain (A + S) (B + T)) :
    complexPhi (z • (A + S)) (z • (B + T)) = complexPhi (z • A) (z • B) := by
  have hU : (⋂ i, nonResonantSet (![A, B, A + S, B + T] i)) =
      phiDomain A B ∩ phiDomain (A + S) (B + T) := by
    ext w; simp [phiDomain, Fin.forall_fin_succ, and_assoc]
  refine eqOn_nonResonantSet ![A, B, A + S, B + T]
    (f := fun w : ℂ => complexPhi (w • (A + S)) (w • (B + T)))
    (g := fun w : ℂ => complexPhi (w • A) (w • B)) ?_ ?_ (fun n => ?_) (hU ▸ ⟨hz, hz'⟩)
  · exact hU ▸ (differentiableOn_complexPhi_smul _ _).mono inter_subset_right
  · exact hU ▸ (differentiableOn_complexPhi_smul _ _).mono inter_subset_left
  · rw [jet_complexPhi, jet_complexPhi, Jet.shift_add, Jet.shift_add]
    exact phi_add_central Jet.isNilpotentSpace_strictUpper (Jet.shift_mem A) (Jet.shift_mem B)
      (Jet.shift_mem S) (Jet.shift_mem T) (Jet.commute_shift hSA) (Jet.commute_shift hSB)
      (Jet.commute_shift hTA) (Jet.commute_shift hTB) (Jet.commute_shift hST)

/-- The hexagon relation at complex arguments. -/
theorem complexPhi_hexagon {a b c : 𝔸} (ha : Commute (a + b + c) a) (hb : Commute (a + b + c) b)
    (hz : z ∈ phiDomain a b) (hz' : z ∈ phiDomain b c) (hz'' : z ∈ phiDomain a c) :
    complexPhi (z • b) (z • c) * exp (z • ((Real.pi * Complex.I : ℂ) • (a + c))) *
        complexPhi (z • a) (z • b) =
      exp (z • ((Real.pi * Complex.I : ℂ) • c)) * complexPhi (z • a) (z • c) *
        exp (z • ((Real.pi * Complex.I : ℂ) • a)) := by
  have hU : (⋂ i, nonResonantSet (![a, b, c] i)) =
      phiDomain a b ∩ phiDomain b c ∩ phiDomain a c := by
    ext w; simp [phiDomain, Fin.forall_fin_succ]; tauto
  have hd : ∀ x y : 𝔸, (⋂ i, nonResonantSet (![a, b, c] i)) ⊆ phiDomain x y →
      DifferentiableOn ℂ (fun w : ℂ => complexPhi (w • x) (w • y))
        (⋂ i, nonResonantSet (![a, b, c] i)) :=
    fun x y h => (differentiableOn_complexPhi_smul x y).mono h
  have he : ∀ x : 𝔸, AnalyticAt ℂ (fun w : ℂ => exp (w • x)) 0 :=
    fun x => (differentiable_exp_smul x).differentiableOn.analyticAt (Filter.univ_mem (α := ℂ))
  refine eqOn_nonResonantSet ![a, b, c]
    (f := fun w : ℂ => complexPhi (w • b) (w • c) *
      exp (w • ((Real.pi * Complex.I : ℂ) • (a + c))) * complexPhi (w • a) (w • b))
    (g := fun w : ℂ => exp (w • ((Real.pi * Complex.I : ℂ) • c)) *
      complexPhi (w • a) (w • c) * exp (w • ((Real.pi * Complex.I : ℂ) • a)))
    ?_ ?_ (fun n => ?_) (hU ▸ ⟨⟨hz, hz'⟩, hz''⟩)
  · exact ((hd b c (hU ▸ fun w hw => hw.1.2)).mul
      (differentiable_exp_smul _).differentiableOn).mul (hd a b (hU ▸ fun w hw => hw.1.1))
  · exact ((differentiable_exp_smul _).differentiableOn.mul
      (hd a c (hU ▸ fun w hw => hw.2))).mul (differentiable_exp_smul _).differentiableOn
  · have hj := @jet_complexPhi 𝔸 _ _ _
    rw [Jet.jet_mul ((analyticAt_complexPhi_smul b c).fun_mul (he _))
        (analyticAt_complexPhi_smul a b), Jet.jet_mul (analyticAt_complexPhi_smul b c) (he _),
      Jet.jet_mul ((he _).fun_mul (analyticAt_complexPhi_smul a c)) (he _),
      Jet.jet_mul (he _) (analyticAt_complexPhi_smul a c), hj, hj, hj, Jet.jet_exp_id_smul,
      Jet.jet_exp_id_smul, Jet.jet_exp_id_smul, Jet.shift_smul, Jet.shift_smul, Jet.shift_smul,
      Jet.shift_add]
    refine phi_hexagon_of_commute Jet.isNilpotentSpace_strictUpper (Jet.shift_mem a)
      (Jet.shift_mem b) (Jet.shift_mem c) ?_ ?_
    · simpa [Jet.shift_add] using Jet.commute_shift (n := n) ha
    · simpa [Jet.shift_add] using Jet.commute_shift (n := n) hb

/-- The pentagon relation at complex arguments. -/
theorem complexPhi_pentagon {T : Fin 4 → Fin 4 → 𝔸} (hT : IsInfinitesimalBraidFamily T)
    (h₁ : z ∈ phiDomain (T 0 1) (T 1 2 + T 1 3)) (h₂ : z ∈ phiDomain (T 0 2 + T 1 2) (T 2 3))
    (h₃ : z ∈ phiDomain (T 1 2) (T 2 3)) (h₄ : z ∈ phiDomain (T 0 1 + T 0 2) (T 1 3 + T 2 3))
    (h₅ : z ∈ phiDomain (T 0 1) (T 1 2)) :
    complexPhi (z • T 0 1) (z • (T 1 2 + T 1 3)) * complexPhi (z • (T 0 2 + T 1 2)) (z • T 2 3) =
      complexPhi (z • T 1 2) (z • T 2 3) *
        complexPhi (z • (T 0 1 + T 0 2)) (z • (T 1 3 + T 2 3)) *
          complexPhi (z • T 0 1) (z • T 1 2) := by
  set A := ![T 0 1, T 1 2 + T 1 3, T 0 2 + T 1 2, T 2 3, T 1 2, T 0 1 + T 0 2, T 1 3 + T 2 3]
  have hU : ∀ {w : ℂ}, w ∈ ⋂ i, nonResonantSet (A i) ↔
      w ∈ phiDomain (T 0 1) (T 1 2 + T 1 3) ∧ w ∈ phiDomain (T 0 2 + T 1 2) (T 2 3) ∧
      w ∈ phiDomain (T 1 2) (T 2 3) ∧ w ∈ phiDomain (T 0 1 + T 0 2) (T 1 3 + T 2 3) ∧
      w ∈ phiDomain (T 0 1) (T 1 2) := fun {w} => by
    simp [A, phiDomain, Fin.forall_fin_succ]; tauto
  have hd : ∀ x y : 𝔸, (∀ {w : ℂ}, w ∈ ⋂ i, nonResonantSet (A i) → w ∈ phiDomain x y) →
      DifferentiableOn ℂ (fun w : ℂ => complexPhi (w • x) (w • y))
        (⋂ i, nonResonantSet (A i)) :=
    fun x y h => (differentiableOn_complexPhi_smul x y).mono fun w hw => h hw
  refine eqOn_nonResonantSet A
    (f := fun w : ℂ => complexPhi (w • T 0 1) (w • (T 1 2 + T 1 3)) *
      complexPhi (w • (T 0 2 + T 1 2)) (w • T 2 3))
    (g := fun w : ℂ => complexPhi (w • T 1 2) (w • T 2 3) *
      complexPhi (w • (T 0 1 + T 0 2)) (w • (T 1 3 + T 2 3)) *
        complexPhi (w • T 0 1) (w • T 1 2)) ?_ ?_ (fun n => ?_) (hU.2 ⟨h₁, h₂, h₃, h₄, h₅⟩)
  · exact (hd _ _ fun hw => (hU.1 hw).1).mul (hd _ _ fun hw => (hU.1 hw).2.1)
  · exact ((hd _ _ fun hw => (hU.1 hw).2.2.1).mul (hd _ _ fun hw => (hU.1 hw).2.2.2.1)).mul
      (hd _ _ fun hw => (hU.1 hw).2.2.2.2)
  · rw [Jet.jet_mul (analyticAt_complexPhi_smul _ _) (analyticAt_complexPhi_smul _ _),
      Jet.jet_mul ((analyticAt_complexPhi_smul _ _).fun_mul (analyticAt_complexPhi_smul _ _))
        (analyticAt_complexPhi_smul _ _),
      Jet.jet_mul (analyticAt_complexPhi_smul _ _) (analyticAt_complexPhi_smul _ _)]
    simp only [jet_complexPhi, Jet.shift_add]
    have := phi_pentagon (I := Jet.strictUpper 𝔸 n)
      (T := fun a b => Jet.shift n (T a b)) Jet.isNilpotentSpace_strictUpper
      (Jet.isInfinitesimalBraidFamily_shift hT) fun _ _ => Jet.shift_mem _
    exact this

end Canon.SimplePole

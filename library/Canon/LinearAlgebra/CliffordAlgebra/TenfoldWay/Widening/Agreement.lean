import Canon.LinearAlgebra.CliffordAlgebra.TenfoldWay

noncomputable section

universe u

namespace CliffordAlgebra

/-- The printed relations of `Cliff_{±|s|}` on elements `e₁, …, e_{|s|}` of a real algebra:
`e_a e_b + e_b e_a = ±2δ_{ab}`, the sign that of `s`. The source states these relations in
its footnote; here they are encoded as a predicate on a family `e : Fin |s| → A`.
See more: Freed–Hopkins, *Reflection positivity and invertible topological phases*, p. 79,
footnote 38. -/
def PrintedCliffordRelations (s : ℤ) {A : Type*} [Semiring A] [Algebra ℝ A]
    (e : Fin s.natAbs → A) : Prop :=
  ∀ a b, e a * e b + e b * e a = algebraMap ℝ A (2 * (s.sign : ℝ) * if a = b then 1 else 0)

/-- The printed presentation of `Cliff_{±|s|}`: a real algebra `A` with elements
`e₁, …, e_{|s|}` satisfying the printed relations, generating `A`, such that any elements of a
real algebra `B` satisfying the same relations are the images of the `e_a` under exactly one
algebra map `A → B`. This encodes the source's description of `Cliff_{±|s|}` as the real
algebra presented by these generators and relations.
See more: Freed–Hopkins, *Reflection positivity and invertible topological phases*, p. 79,
footnote 38. -/
def IsPrintedCliffordPresentation (s : ℤ) (A : Type*) [Semiring A] [Algebra ℝ A]
    (e : Fin s.natAbs → A) : Prop :=
  PrintedCliffordRelations s e ∧ Algebra.adjoin ℝ (Set.range e) = ⊤ ∧
    ∀ (B : Type u) [Semiring B] [Algebra ℝ B] (f : Fin s.natAbs → B),
      PrintedCliffordRelations s f → ∃! φ : A →ₐ[ℝ] B, ∀ a, φ (e a) = f a

/-- The polar form of `signedForm s` on two basis vectors is the printed relation matrix:
`polar (e_a, e_b) = 2·sign(s)·δ_{ab}`. -/
theorem polar_signedForm_single (s : ℤ) (a b : Fin s.natAbs) :
    QuadraticMap.polar (signedForm s) (Pi.single a 1) (Pi.single b 1) =
      2 * (s.sign : ℝ) * if a = b then 1 else 0 := by
  have key : ∀ x y : Fin s.natAbs → ℝ,
      QuadraticMap.polar (signedForm s) x y = ∑ i, (s.sign : ℝ) * (2 * x i * y i) := by
    intro x y
    simp only [QuadraticMap.polar, signedForm, QuadraticMap.weightedSumSquares_apply,
      Pi.add_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key, Finset.sum_eq_single a (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp),
    Pi.single_eq_same, Pi.single_apply]
  ring

/-- In the Clifford algebra of `signedForm s`, the basis vectors `e_a = ι (Pi.single a 1)`
satisfy `e_a e_b + e_b e_a = 2·sign(s)·δ_{ab}`. -/
theorem ι_mul_ι_add_swap_signedForm (s : ℤ) (a b : Fin s.natAbs) :
    ι (signedForm s) (Pi.single a 1) * ι (signedForm s) (Pi.single b 1) +
        ι (signedForm s) (Pi.single b 1) * ι (signedForm s) (Pi.single a 1) =
      algebraMap ℝ (CliffordAlgebra (signedForm s))
        (2 * (s.sign : ℝ) * if a = b then 1 else 0) := by
  rw [ι_mul_ι_add_swap, polar_signedForm_single]

/-- In `CliffordAlgebra (signedForm s)` the generators `e_a = ι (Pi.single a 1)` satisfy the
printed relations `e_a e_b + e_b e_a = 2·sign(s)·δ_{ab}`. -/
theorem signedCliff_printedRelations (s : ℤ) :
    PrintedCliffordRelations s
      (fun a => (ι (signedForm s) (Pi.single a 1) : CliffordAlgebra (signedForm s))) :=
  fun a b => ι_mul_ι_add_swap_signedForm s a b

/-- The generators `e_a = ι (Pi.single a 1)` generate `CliffordAlgebra (signedForm s)` as a real
algebra. -/
theorem adjoin_signedCliff_generators (s : ℤ) :
    Algebra.adjoin ℝ
      (Set.range fun a => (ι (signedForm s) (Pi.single a 1) : CliffordAlgebra (signedForm s))) =
        ⊤ := by
  have hL : ι (signedForm s) =
      Fintype.linearCombination ℝ (fun a => ι (signedForm s) (Pi.single a 1)) :=
    LinearMap.pi_ext' fun i => LinearMap.ext_ring (by simp)
  refine top_unique fun x hx => ?_
  clear hx
  induction x using CliffordAlgebra.induction with
  | algebraMap r => exact Subalgebra.algebraMap_mem _ r
  | ι v =>
    rw [LinearMap.congr_fun hL v, Fintype.linearCombination_apply]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _
  | mul a b ha hb => exact Subalgebra.mul_mem _ ha hb
  | add a b ha hb => exact Subalgebra.add_mem _ ha hb

/-- Elements `f a` of a real algebra satisfying the printed relations make the linear map
`v ↦ ∑ vₐ f a` square to the form: `(∑ vₐ f a)² = signedForm s v`. -/
theorem linearCombination_mul_self_of_printedRelations (s : ℤ) {A : Type*} [Semiring A]
    [Algebra ℝ A] {f : Fin s.natAbs → A} (hf : PrintedCliffordRelations s f)
    (v : Fin s.natAbs → ℝ) :
    Fintype.linearCombination ℝ f v * Fintype.linearCombination ℝ f v =
      algebraMap ℝ A (signedForm s v) := by
  set T : A := ∑ i, ∑ j, (v i * v j) • (f i * f j) with hTdef
  have hT : Fintype.linearCombination ℝ f v * Fintype.linearCombination ℝ f v = T := by
    simp only [hTdef, Fintype.linearCombination_apply, Finset.sum_mul_sum, smul_mul_smul_comm]
  have hswap : T = ∑ i, ∑ j, (v i * v j) • (f j * f i) := by
    rw [hTdef, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (v j) (v i)]
  have hsum : T + T = algebraMap ℝ A
      (∑ i, ∑ j, v i * v j * (2 * (s.sign : ℝ) * if i = j then 1 else 0)) := by
    conv_lhs => arg 2; rw [hswap]
    rw [hTdef, ← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_add, hf i j, Algebra.smul_def, ← map_mul]
  have hdiag : ∀ i, ∑ j, v i * v j * (2 * (s.sign : ℝ) * if i = j then 1 else 0) =
      2 * ((s.sign : ℝ) • (v i * v i)) := by
    intro i
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp only [if_true, smul_eq_mul]
    ring
  rw [hT, ← inv_smul_smul₀ (two_ne_zero : (2 : ℝ) ≠ 0) T, two_smul, hsum,
    Algebra.smul_def, ← map_mul]
  congr 1
  simp only [hdiag, ← Finset.mul_sum, signedForm, QuadraticMap.weightedSumSquares_apply]
  rw [← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul]

/-- The universal property of `CliffordAlgebra (signedForm s)`: assignments of the generators
`e_a` to elements of a real algebra satisfying the printed relations correspond to algebra maps
out of `CliffordAlgebra (signedForm s)`, through `φ ↦ (a ↦ φ e_a)`. -/
def signedCliffLift (s : ℤ) (A : Type*) [Semiring A] [Algebra ℝ A] :
    {f : Fin s.natAbs → A // PrintedCliffordRelations s f} ≃
      (CliffordAlgebra (signedForm s) →ₐ[ℝ] A) where
  toFun f := lift (signedForm s)
    ⟨Fintype.linearCombination ℝ f.1, linearCombination_mul_self_of_printedRelations s f.2⟩
  invFun φ := ⟨fun a => φ (ι (signedForm s) (Pi.single a 1)), fun a b => by
    show φ _ * φ _ + φ _ * φ _ = _
    rw [← map_mul φ, ← map_mul φ, ← map_add φ, ι_mul_ι_add_swap_signedForm, AlgHom.commutes]⟩
  left_inv f := by
    refine Subtype.ext (funext fun a => ?_)
    show lift (signedForm s) _ (ι (signedForm s) (Pi.single a 1)) = f.1 a
    rw [lift_ι_apply, Fintype.linearCombination_apply_single, one_smul]
  right_inv φ := by
    refine CliffordAlgebra.hom_ext (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
    simp

/-- The algebra map given by `signedCliffLift` sends each generator `e_a` to `f a`. -/
theorem signedCliffLift_apply_ι_single (s : ℤ) {A : Type*} [Semiring A] [Algebra ℝ A]
    (f : {f : Fin s.natAbs → A // PrintedCliffordRelations s f}) (a : Fin s.natAbs) :
    signedCliffLift s A f (ι (signedForm s) (Pi.single a 1)) = f.1 a := by
  show lift (signedForm s) _ (ι (signedForm s) (Pi.single a 1)) = f.1 a
  rw [lift_ι_apply, Fintype.linearCombination_apply_single, one_smul]

/-- Any elements `f a` of a real algebra satisfying the printed relations are the images of the
generators `e_a` under exactly one algebra map out of `CliffordAlgebra (signedForm s)`. -/
theorem existsUnique_signedCliff_algHom (s : ℤ) {A : Type*} [Semiring A] [Algebra ℝ A]
    (f : Fin s.natAbs → A) (hf : PrintedCliffordRelations s f) :
    ∃! φ : CliffordAlgebra (signedForm s) →ₐ[ℝ] A,
      ∀ a, φ (ι (signedForm s) (Pi.single a 1)) = f a := by
  refine ⟨signedCliffLift s A ⟨f, hf⟩, signedCliffLift_apply_ι_single s ⟨f, hf⟩,
    fun ψ hψ => ?_⟩
  rw [← (signedCliffLift s A).apply_symm_apply ψ]
  exact congrArg (signedCliffLift s A) (Subtype.ext (funext hψ))

/-- `CliffordAlgebra (signedForm s)` with `e_a = ι (Pi.single a 1)` is the printed presentation of
`Cliff_{±|s|}`: relations, generation, and the universal property. -/
theorem isPrintedPresentation_signedCliff (s : ℤ) :
    IsPrintedCliffordPresentation.{u} s (CliffordAlgebra (signedForm s))
      (fun a => ι (signedForm s) (Pi.single a 1)) :=
  ⟨signedCliff_printedRelations s, adjoin_signedCliff_generators s,
    fun _ _ _ f hf => existsUnique_signedCliff_algHom s f hf⟩

end CliffordAlgebra

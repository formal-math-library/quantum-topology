import Canon.Lemmas.Supergeometry.OddExtensionTensor
import Canon.Lemmas.Supergeometry.OddLine
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Several odd variables

Adjoining `q` odd variables to a superalgebra `A`, one after the other, gives Mathlib's graded
tensor product of `A` with the exterior algebra of `ℝ^q`.
-/

open scoped TensorProduct

noncomputable section

universe u

namespace Supplements.OddVariable

open SuperCommAlgebra Supermanifold

variable {A B : SuperCommAlgebra.{u}} {q : ℕ}

/-- The grading of the exterior algebra of `ℝ^q` by the parity of the degree. -/
abbrev formPart (q : ℕ) : ZMod 2 → Submodule ℝ (ExteriorAlgebra ℝ (Fin q → ℝ)) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm ℝ (Fin q → ℝ))

/-- An odd element squares to zero. -/
theorem mul_self_of_mem {a : A} (ha : a ∈ part A 1) : a * a = 0 := by
  have h := mul_comm_of_mem ha ha
  rw [mul_one, uzpow_one, Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at h
  have h₂ : (2 : ℝ) • (a * a) = 0 := by rw [two_smul, ← eq_neg_iff_add_eq_zero, ← h]
  exact (smul_eq_zero.1 h₂).resolve_left two_ne_zero

/-- The homomorphism from the exterior algebra of `ℝ^q` that sends the generators to given odd
elements. -/
def ofForms (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1) :
    ExteriorAlgebra ℝ (Fin q → ℝ) →ₐ[ℝ] B :=
  ExteriorAlgebra.lift ℝ ⟨Fintype.linearCombination ℝ t, fun v => mul_self_of_mem <| by
    rw [Fintype.linearCombination_apply]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ht i)⟩

theorem ofForms_ι (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1) (v : Fin q → ℝ) :
    ofForms t ht (ExteriorAlgebra.ι ℝ v) = ∑ i, v i • t i :=
  (ExteriorAlgebra.lift_ι_apply ℝ _ _ v).trans (Fintype.linearCombination_apply ℝ t v)

theorem parity_ofForms (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1)
    (b : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    B.parity (ofForms t ht b) = ofForms t ht (CliffordAlgebra.involute b) := by
  have h : (B.parity : B →ₐ[ℝ] B).comp (ofForms t ht) =
      (ofForms t ht).comp CliffordAlgebra.involute := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    change B.parity (ofForms t ht (ExteriorAlgebra.ι ℝ v)) =
      ofForms t ht (CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ v))
    rw [CliffordAlgebra.involute_ι, map_neg]
    refine (congrArg _ (ofForms_ι t ht v)).trans (Eq.trans ?_
      (congrArg Neg.neg (ofForms_ι t ht v).symm))
    rw [map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mem_part_one.1 (ht i), smul_neg]
  exact DFunLike.congr_fun h b

theorem ofForms_mem (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1) {j : ZMod 2}
    {b : ExteriorAlgebra ℝ (Fin q → ℝ)} (hb : b ∈ formPart q j) : ofForms t ht b ∈ part B j := by
  have h := parity_ofForms t ht b
  obtain rfl | rfl : j = 0 ∨ j = 1 := by clear hb; revert j; decide
  · exact mem_part_zero.2 (h.trans (congrArg _ (CliffordAlgebra.involute_eq_of_mem_even hb)))
  · exact mem_part_one.2 (h.trans ((congrArg _ (CliffordAlgebra.involute_eq_of_mem_odd hb)).trans
      (map_neg _ b)))

theorem hom_mem (c : Hom A B) {i : ZMod 2} {a : A} (ha : a ∈ part A i) : c a ∈ part B i := by
  change B.parity (c a) = _
  rw [← c.map_parity, show A.parity a = (-1 : ℤˣ) ^ i • a from ha, Units.smul_def, Units.smul_def,
    map_zsmul]

/-- The homomorphism `a ⊗ b ↦ a b` from the graded tensor product of `A` with an exterior algebra,
for a homomorphism from `A` and odd elements. -/
def join (c : Hom A B) (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1) :
    part A ᵍ⊗[ℝ] formPart q →ₐ[ℝ] B :=
  GradedTensorProduct.lift _ _ c.toAlgHom (ofForms t ht) fun _ _ a b =>
    mul_comm_of_mem (hom_mem c a.2) (ofForms_mem t ht b.2)

theorem join_tmul (c : Hom A B) (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1) (a : A)
    (b : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    join c t ht (a ᵍ⊗ₜ[ℝ] b) = c a * ofForms t ht b :=
  rfl

variable (B) in
/-- The inclusion of the coefficients as a homomorphism of superalgebras. -/
def inclusionHom : Hom B B.OddExtension where
  toAlgHom := inclusion B
  map_parity a := ThetaPair.ext rfl (show (0 : B) = -B.parity 0 by simp)

/-- The given odd elements and the new variable. -/
def extend (t : Fin q → B) : Fin (q + 1) → B.OddExtension :=
  Fin.snoc (α := fun _ => B.OddExtension) (fun i => inclusion B (t i)) (theta B)

theorem extend_mem (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1) (i : Fin (q + 1)) :
    extend t i ∈ part B.OddExtension 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [extend, Fin.snoc_last]
    exact theta_mem
  · rw [extend, Fin.snoc_castSucc]
    exact inclusion_mem (ht i)

theorem ofForms_exteriorIncl (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1)
    (b : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    ofForms (extend t) (extend_mem t ht) (exteriorIncl q b) = inclusion B (ofForms t ht b) := by
  have h : (ofForms (extend t) (extend_mem t ht)).comp (exteriorIncl q) =
      (inclusion B).comp (ofForms t ht) := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    change ofForms (extend t) (extend_mem t ht) (exteriorIncl q (ExteriorAlgebra.ι ℝ v)) =
      inclusion B (ofForms t ht (ExteriorAlgebra.ι ℝ v))
    rw [exteriorIncl_ι, ofForms_ι, ofForms_ι, map_sum, Fin.sum_univ_castSucc, Fin.snoc_last,
      zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.snoc_castSucc, extend, Fin.snoc_castSucc, map_smul]
  exact DFunLike.congr_fun h b

theorem ofForms_lastGenerator (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1) :
    ofForms (extend t) (extend_mem t ht) (lastGenerator q) = theta B := by
  rw [lastGenerator, ofForms_ι, Finset.sum_eq_single (Fin.last q)]
  · rw [Pi.single_eq_same, one_smul, extend, Fin.snoc_last]
  · intro i _ hi
    rw [Pi.single_eq_of_ne hi, zero_smul]
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem join_extend_tmul (c : Hom A B) (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1) (a : A)
    (b b' : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    join ((inclusionHom B).comp c) (extend t) (extend_mem t ht)
        (a ᵍ⊗ₜ[ℝ] exteriorJoin q (b, b')) =
      ThetaPair.mk (join c t ht (a ᵍ⊗ₜ[ℝ] b)) (join c t ht (A.parity a ᵍ⊗ₜ[ℝ] b')) := by
  rw [join_tmul, join_tmul, join_tmul, exteriorJoin_apply, map_add, map_mul,
    ofForms_exteriorIncl t ht, ofForms_exteriorIncl t ht, ofForms_lastGenerator t ht, c.map_parity]
  refine ThetaPair.ext ?_ ?_
  · change c a * (ofForms t ht b + 0 * ofForms t ht b') = c a * ofForms t ht b
    rw [zero_mul, add_zero]
  · change 0 * _ + B.parity (c a) * (0 + (1 * ofForms t ht b' + B.parity 0 * 0)) = _
    rw [zero_mul, zero_add, zero_add, one_mul, mul_zero, add_zero]
    rfl

theorem bijective_join_extend (c : Hom A B) (t : Fin q → B) (ht : ∀ i, t i ∈ part B 1)
    (h : Function.Bijective (join c t ht)) :
    Function.Bijective (join ((inclusionHom B).comp c) (extend t) (extend_mem t ht)) := by
  let J := TensorProduct.congr (.refl ℝ A)
    (LinearEquiv.ofBijective (exteriorJoin q) (bijective_exteriorJoin q))
  let D := TensorProduct.prodRight ℝ ℝ A (ExteriorAlgebra ℝ (Fin q → ℝ))
    (ExteriorAlgebra ℝ (Fin q → ℝ))
  let P := TensorProduct.congr A.parity.toLinearEquiv
    (.refl ℝ (ExteriorAlgebra ℝ (Fin q → ℝ)))
  let F (x : A ⊗[ℝ] ExteriorAlgebra ℝ (Fin q → ℝ)) : B :=
    join c t ht (GradedTensorProduct.of ℝ _ _ x)
  let G (x : A ⊗[ℝ] ExteriorAlgebra ℝ (Fin (q + 1) → ℝ)) : B.OddExtension :=
    join ((inclusionHom B).comp c) (extend t) (extend_mem t ht) (GradedTensorProduct.of ℝ _ _ x)
  have hG (x) : G (J x) = ThetaPair.mk (F (D x).1) (F (P (D x).2)) := by
    have h₀ : ThetaPair.mk (0 : B) 0 = (0 : B.OddExtension) := rfl
    induction x using TensorProduct.induction_on with
    | zero => simp only [F, G, map_zero, Prod.fst_zero, Prod.snd_zero, h₀]
    | add x y hx hy =>
      simp only [F, G, map_add, Prod.fst_add, Prod.snd_add] at hx hy ⊢
      rw [hx, hy]
      rfl
    | tmul a b => exact join_extend_tmul c t ht a b.1 b.2
  have hF : Function.Bijective fun x => ThetaPair.mk (F (D x).1) (F (P (D x).2)) :=
    (Function.Bijective.prodMap (h.comp (GradedTensorProduct.of ℝ _ _).bijective)
      ((h.comp (GradedTensorProduct.of ℝ _ _).bijective).comp P.bijective)).comp D.bijective
  have hGJ : Function.Bijective (G ∘ J) := by
    rwa [show G ∘ J = _ from funext hG]
  exact (Function.Bijective.of_comp_iff _ (GradedTensorProduct.of ℝ _ _).bijective).1
    ((Function.Bijective.of_comp_iff _ J.bijective).1 hGJ)

/-- The algebra `A[θ₁] ⋯ [θ_q]`. -/
def power (A : SuperCommAlgebra.{u}) : ℕ → SuperCommAlgebra.{u}
  | 0 => A
  | q + 1 => (power A q).OddExtension

/-- The inclusion of `A` into `A[θ₁] ⋯ [θ_q]`. -/
def constants (A : SuperCommAlgebra.{u}) : (q : ℕ) → Hom A (power A q)
  | 0 => .id A
  | q + 1 => (inclusionHom (power A q)).comp (constants A q)

/-- The variables `θ₁, …, θ_q` of `A[θ₁] ⋯ [θ_q]`. -/
def generator (A : SuperCommAlgebra.{u}) : (q : ℕ) → Fin q → power A q
  | 0 => Fin.elim0
  | q + 1 => extend (generator A q)

theorem generator_mem (A : SuperCommAlgebra.{u}) : ∀ q i, generator A q i ∈ part (power A q) 1
  | 0 => fun i => i.elim0
  | q + 1 => extend_mem _ (generator_mem A q)

theorem bijective_join_power (A : SuperCommAlgebra.{u}) :
    ∀ q, Function.Bijective (join (constants A q) (generator A q) (generator_mem A q))
  | 0 => by
    have hs : Function.Surjective (Algebra.linearMap ℝ (ExteriorAlgebra ℝ (Fin 0 → ℝ))) := by
      intro b
      induction b using ExteriorAlgebra.induction with
      | algebraMap r => exact ⟨r, rfl⟩
      | ι v => exact ⟨0, by rw [map_zero, Subsingleton.elim v 0, map_zero]⟩
      | mul b b' hb hb' =>
        obtain ⟨r, rfl⟩ := hb
        obtain ⟨r', rfl⟩ := hb'
        exact ⟨r * r', map_mul (algebraMap ℝ _) r r'⟩
      | add b b' hb hb' =>
        obtain ⟨r, rfl⟩ := hb
        obtain ⟨r', rfl⟩ := hb'
        exact ⟨r + r', map_add _ r r'⟩
    let J := (TensorProduct.rid ℝ A).symm.trans <| TensorProduct.congr (.refl ℝ A) <|
      LinearEquiv.ofBijective _ ⟨(ExteriorAlgebra.algebraMap_leftInverse (Fin 0 → ℝ)).injective, hs⟩
    refine (Function.Bijective.of_comp_iff _ J.bijective).1 ?_
    refine (congrArg Function.Bijective (funext fun a => ?_)).mpr Function.bijective_id
    refine (join_tmul (constants A 0) _ (generator_mem A 0) a (algebraMap ℝ _ 1)).trans ?_
    exact (congrArg (a * ·) ((AlgHom.commutes _ _).trans (map_one (algebraMap ℝ A)))).trans
      (mul_one a)
  | q + 1 => bijective_join_extend _ _ (generator_mem A q) (bijective_join_power A q)

/-- **`A[θ₁] ⋯ [θ_q]` is the graded tensor product of `A` with the exterior algebra of `ℝ^q`.**  The
isomorphism keeps the elements of `A`, sends the generators to the variables, and adds degrees. -/
theorem exists_algEquiv_gradedTensorProduct_power (A : SuperCommAlgebra.{u}) (q : ℕ) :
    ∃ e : part A ᵍ⊗[ℝ] formPart q ≃ₐ[ℝ] power A q,
      (∀ a, e (a ᵍ⊗ₜ[ℝ] 1) = constants A q a) ∧
      (∀ i, e (1 ᵍ⊗ₜ[ℝ] ExteriorAlgebra.ι ℝ (Pi.single i 1)) = generator A q i) ∧
      ∀ (i j : ZMod 2) (a : A) (b : ExteriorAlgebra ℝ (Fin q → ℝ)), a ∈ part A i →
        b ∈ formPart q j →
          (power A q).parity (e (a ᵍ⊗ₜ[ℝ] b)) = (-1 : ℤˣ) ^ (i + j) • e (a ᵍ⊗ₜ[ℝ] b) := by
  refine ⟨.ofBijective _ (bijective_join_power A q), fun a => ?_, fun i => ?_,
    fun i j a b ha hb => ?_⟩
  · exact (congrArg (constants A q a * ·) (map_one (ofForms _ (generator_mem A q)))).trans
      (mul_one _)
  · refine (congrArg₂ (· * ·) (map_one (constants A q).toAlgHom)
      (ofForms_ι _ (generator_mem A q) _)).trans ?_
    rw [one_mul, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_smul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, zero_smul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  · exact SetLike.mul_mem_graded (A := part (power A q)) (hom_mem _ ha)
      (ofForms_mem _ (generator_mem A q) hb)

end Supplements.OddVariable

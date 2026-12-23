/-
Two bounding pair maps whose commutator is a product of three separating twists.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.Lantern

/-!
# The commutator of two pushes of handles

In genus three the push of the first handle round a loop at the middle one and the push of the
last handle round a loop crossing it are bounding pair maps of genus one.  Their commutator is the
product of the twists about the first and the last handle and the inverse of the twist about the
two together.

## Main results

* `StableMappingClass.Handles.exists_push_commutator`
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Johnson

noncomputable section

namespace StableMappingClass.Handles

/-- The choice of the first and the last of three handles. -/
def outerPair : Fin 2 ↪o Fin 3 :=
  OrderEmbedding.ofStrictMono ![0, 2] (by decide)

/-- The images of the generators under the push of the first handle. -/
def pushFirst : Fin 3 ⊕ Fin 3 → FreeGroup (Fin 3 ⊕ Fin 3) :=
  let w := comm 0 * genA 1 * genB 1 * (genA 1)⁻¹
  Sum.elim ![w * genA 0 * w⁻¹, comm 0 * genA 1, genA 2] ![w * genB 0 * w⁻¹, genB 1, genB 2]

/-- The images of the generators under the inverse of the push of the first handle. -/
def pushFirstInv : Fin 3 ⊕ Fin 3 → FreeGroup (Fin 3 ⊕ Fin 3) :=
  let w := comm 0 * genA 1 * genB 1 * (genA 1)⁻¹
  Sum.elim ![w⁻¹ * genA 0 * w, w⁻¹ * (comm 0)⁻¹ * w * genA 1, genA 2]
    ![w⁻¹ * genB 0 * w, genB 1, genB 2]

/-- The images of the generators under the push of the last handle. -/
def pushLast : Fin 3 ⊕ Fin 3 → FreeGroup (Fin 3 ⊕ Fin 3) :=
  let w := genB 1 * (genA 1)⁻¹ * (genB 1)⁻¹
  Sum.elim ![genA 0, genA 1, w * genA 2 * w⁻¹]
    ![genB 0, w * comm 2 * genB 1 * genA 1, w * genB 2 * w⁻¹]

/-- The images of the generators under the inverse of the push of the last handle. -/
def pushLastInv : Fin 3 ⊕ Fin 3 → FreeGroup (Fin 3 ⊕ Fin 3) :=
  let c := (comm (2 : Fin 3))⁻¹ * genB 1
  Sum.elim ![genA 0, genA 1, c * genA 1 * c⁻¹ * genA 2 * c * (genA 1)⁻¹ * c⁻¹]
    ![genB 0, c, c * genA 1 * c⁻¹ * genB 2 * c * (genA 1)⁻¹ * c⁻¹]

/-- The push of the first handle, an automorphism. -/
def pushFirstAut : MulAut (FreeGroup (Fin 3 ⊕ Fin 3)) :=
  autOfImages pushFirst pushFirstInv (by decide +kernel) (by decide +kernel)

/-- The push of the last handle, an automorphism. -/
def pushLastAut : MulAut (FreeGroup (Fin 3 ⊕ Fin 3)) :=
  autOfImages pushLast pushLastInv (by decide +kernel) (by decide +kernel)

/-- An automorphism given by images lies in the word Torelli group if the images do what is
asked on the word and the exponents. -/
theorem autOfImages_mem_wordTorelli {g : ℕ} {f f' : Fin g ⊕ Fin g → FreeGroup (Fin g ⊕ Fin g)}
    {h : ∀ x, FreeGroup.lift f' (f x) = FreeGroup.of x}
    {h' : ∀ x, FreeGroup.lift f (f' x) = FreeGroup.of x}
    (hw : FreeGroup.lift f (surfaceRelator g) = surfaceRelator g)
    (hexp : ∀ x, expo (f x) = Finsupp.single x 1) : autOfImages f f' h h' ∈ wordTorelli g := by
  refine mem_wordTorelli_iff.2 ⟨hw, fun a => ?_⟩
  induction a using FreeGroup.induction_on with
  | C1 => simp
  | of x => simp [hexp]
  | inv_of x ih => simp only [map_inv, expo_inv, ih]
  | mul a b ha hb => simp only [map_mul, expo_mul, ha, hb]

/-- The push of the first handle lies in the word Torelli group. -/
theorem pushFirstAut_mem : pushFirstAut ∈ wordTorelli 3 :=
  autOfImages_mem_wordTorelli (by decide +kernel)
    (by simp [pushFirst, Fin.forall_fin_succ, commutatorElement_def])

/-- The push of the last handle lies in the word Torelli group. -/
theorem pushLastAut_mem : pushLastAut ∈ wordTorelli 3 :=
  autOfImages_mem_wordTorelli (by decide +kernel)
    (by simp [pushLast, Fin.forall_fin_succ, commutatorElement_def])

/-- The images of the generators under the twist about the outer pair of handles. -/
def outerImages : Fin 3 ⊕ Fin 3 → FreeGroup (Fin 3 ⊕ Fin 3) :=
  let c := comm (0 : Fin 3) * comm 1 * comm 2 * (comm 1)⁻¹
  let d := (comm (1 : Fin 3))⁻¹ * comm 0 * comm 1 * comm 2
  Sum.elim ![c * genA 0 * c⁻¹, genA 1, d * genA 2 * d⁻¹]
    ![c * genB 0 * c⁻¹, genB 1, d * genB 2 * d⁻¹]

/-- The images of the generators under the twists about the two outer handles. -/
def singleImages : Fin 3 ⊕ Fin 3 → FreeGroup (Fin 3 ⊕ Fin 3) :=
  Sum.elim ![comm 0 * genA 0 * (comm 0)⁻¹, genA 1, comm 2 * genA 2 * (comm 2)⁻¹]
    ![comm 0 * genB 0 * (comm 0)⁻¹, genB 1, comm 2 * genB 2 * (comm 2)⁻¹]

/-- The surface word in genus three. -/
theorem surfaceRelator_three :
    surfaceRelator 3 = comm (0 : Fin 3) * comm 1 * comm 2 := by
  simp [surfaceRelator, commutatorElement_def, List.ofFn_succ, mul_assoc]

/-- The twist about the outer pair on the generators. -/
theorem twist_outerPair_of (x : Fin 3 ⊕ Fin 3) :
    twist outerPair (FreeGroup.of x) = outerImages x := by
  have hm : ∀ i : Fin 3, i ∈ Set.range outerPair ↔ i ≠ 1 := by
    intro i
    fin_cases i <;> simp [outerPair]
  have h₀ : skip outerPair 0 = 1 := rfl
  have h₁ : skip outerPair 1 = 1 :=
    (skip_succ_of_mem _ (m := (0 : Fin 3)) ((hm _).2 (by decide))).trans h₀
  have h₂ : skip outerPair 2 = comm 1 :=
    (skip_succ_of_notMem _ (m := (1 : Fin 3)) (fun h => (hm _).1 h rfl)).trans
      (by rw [show ((1 : Fin 3) : ℕ) = 1 from rfl, h₁, one_mul])
  have h₃ : skip outerPair 3 = comm 1 :=
    (skip_succ_of_mem _ (m := (2 : Fin 3)) ((hm _).2 (by decide))).trans h₂
  rcases (by omega : (handleOf x : ℕ) = 0 ∨ (handleOf x : ℕ) = 1 ∨ (handleOf x : ℕ) = 2) with
    h | h | h
  · have hi : handleOf x = 0 := Fin.ext h
    rw [twist_apply_eq _ ((hm _).2 (by rw [hi]; decide)) ((congrArg (skip _) h).trans h₀) h₃,
      surfaceRelator_three, MulAut.conj_apply]
    rcases x with i | i <;> simp only [handleOf, Sum.elim_inl, Sum.elim_inr, id_eq] at hi <;>
      subst hi <;> simp [outerImages, mul_assoc]
  · have hi : handleOf x = 1 := Fin.ext h
    rw [twist_of_notMem _ (fun hx => (hm _).1 hx hi)]
    rcases x with i | i <;> simp only [handleOf, Sum.elim_inl, Sum.elim_inr, id_eq] at hi <;>
      subst hi <;> simp [outerImages]
  · have hi : handleOf x = 2 := Fin.ext h
    rw [twist_apply_eq _ ((hm _).2 (by rw [hi]; decide)) ((congrArg (skip _) h).trans h₂) h₃,
      surfaceRelator_three, MulAut.conj_apply]
    rcases x with i | i <;> simp only [handleOf, Sum.elim_inl, Sum.elim_inr, id_eq] at hi <;>
      subst hi <;> simp [outerImages, commutatorElement_def, mul_assoc]

/-- The twists about the two outer handles on the generators. -/
theorem twist_single_mul_of (x : Fin 3 ⊕ Fin 3) :
    (twist (single (0 : Fin 3)) * twist (single (2 : Fin 3))) (FreeGroup.of x) =
      singleImages x := by
  have h₀ : skip (single (0 : Fin 3)) 0 = 1 := rfl
  have h₁ : skip (single (0 : Fin 3)) 3 = comm 1 * comm 2 :=
    (skip_succ_of_notMem _ (m := (2 : Fin 3)) (mt mem_range_single.1 (by decide))).trans (by
      rw [show ((2 : Fin 3) : ℕ) = ((1 : Fin 3) : ℕ) + 1 from rfl,
        skip_succ_of_notMem _ (m := (1 : Fin 3)) (mt mem_range_single.1 (by decide)),
        show ((1 : Fin 3) : ℕ) = ((0 : Fin 3) : ℕ) + 1 from rfl,
        skip_succ_of_mem _ (mem_range_single.2 rfl), show ((0 : Fin 3) : ℕ) = 0 from rfl, h₀,
        one_mul])
  have h₂ : skip (single (2 : Fin 3)) 2 = comm 0 * comm 1 :=
    (skip_succ_of_notMem _ (m := (1 : Fin 3)) (mt mem_range_single.1 (by decide))).trans (by
      rw [show ((1 : Fin 3) : ℕ) = ((0 : Fin 3) : ℕ) + 1 from rfl,
        skip_succ_of_notMem _ (m := (0 : Fin 3)) (mt mem_range_single.1 (by decide)),
        show skip (single (2 : Fin 3)) ((0 : Fin 3) : ℕ) = 1 from rfl, one_mul])
  have h₃ : skip (single (2 : Fin 3)) 3 = comm 0 * comm 1 :=
    (skip_succ_of_mem _ (m := (2 : Fin 3)) (mem_range_single.2 rfl)).trans h₂
  have e₀ : ∀ x : Fin 3 ⊕ Fin 3, handleOf x = 0 →
      twist (single (0 : Fin 3)) (FreeGroup.of x) = MulAut.conj (comm 0) (FreeGroup.of x) := by
    intro x hx
    rw [twist_apply_eq _ (mem_range_single.2 hx)
      ((congrArg (fun i : Fin 3 => skip _ i) hx).trans h₀)
      h₁, surfaceRelator_three]
    exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
  have e₂ : ∀ x : Fin 3 ⊕ Fin 3, handleOf x = 2 →
      twist (single (2 : Fin 3)) (FreeGroup.of x) = MulAut.conj (comm 2) (FreeGroup.of x) := by
    intro x hx
    rw [twist_apply_eq _ (mem_range_single.2 hx)
      ((congrArg (fun i : Fin 3 => skip _ i) hx).trans h₂)
      h₃, surfaceRelator_three]
    exact congrArg (fun c => MulAut.conj c (FreeGroup.of x)) (by group)
  have f₀ : ∀ x : Fin 3 ⊕ Fin 3, handleOf x ≠ 0 →
      twist (single (0 : Fin 3)) (FreeGroup.of x) = FreeGroup.of x :=
    fun x hx => twist_of_notMem _ (mt mem_range_single.1 hx)
  have f₂ : ∀ x : Fin 3 ⊕ Fin 3, handleOf x ≠ 2 →
      twist (single (2 : Fin 3)) (FreeGroup.of x) = FreeGroup.of x :=
    fun x hx => twist_of_notMem _ (mt mem_range_single.1 hx)
  have a₀ := e₀ (.inl 0) rfl
  have b₀ := e₀ (.inr 0) rfl
  have a₂ := e₂ (.inl 2) rfl
  have b₂ := e₂ (.inr 2) rfl
  have a₁ := f₀ (.inl 1) (by decide)
  have b₁ := f₀ (.inr 1) (by decide)
  have a₃ := f₀ (.inl 2) (by decide)
  have b₃ := f₀ (.inr 2) (by decide)
  have a₄ := f₂ (.inl 0) (by decide)
  have b₄ := f₂ (.inr 0) (by decide)
  have a₅ := f₂ (.inl 1) (by decide)
  have b₅ := f₂ (.inr 1) (by decide)
  revert x
  simp [Sum.forall, Fin.forall_fin_succ, singleImages, genA, genB, a₀, b₀, a₂, b₂, a₁, b₁, a₃, b₃,
    a₄, b₄, a₅, b₅, commutatorElement_def, mul_assoc]

set_option maxRecDepth 100000 in
/-- **The commutator of the two pushes.** -/
theorem pushCommutator :
    pushLastAut * pushFirstAut⁻¹ * pushLastAut⁻¹ * pushFirstAut * twist outerPair =
      twist (single (0 : Fin 3)) * twist (single (2 : Fin 3)) := by
  have h : ∀ x, FreeGroup.lift pushLast (FreeGroup.lift pushFirstInv (FreeGroup.lift pushLastInv
      (FreeGroup.lift pushFirst (outerImages x)))) = singleImages x := by decide +kernel
  refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom, twist_single_mul_of, ← h x,
    ← twist_outerPair_of]
  rfl

/-- Two elements of the word Torelli group of genus three whose commutator is the product of the
twists about the two outer handles and the inverse of the twist about their pair. -/
theorem exists_push_commutator : ∃ p q : MulAut (FreeGroup (Fin 3 ⊕ Fin 3)),
    p ∈ wordTorelli 3 ∧ q ∈ wordTorelli 3 ∧
      ⁅p, q⁆ * twist outerPair = twist (single (0 : Fin 3)) * twist (single (2 : Fin 3)) :=
  ⟨pushLastAut, pushFirstAut⁻¹, pushLastAut_mem, inv_mem pushFirstAut_mem, by
    rw [commutatorElement_def, inv_inv, pushCommutator]⟩

end StableMappingClass.Handles

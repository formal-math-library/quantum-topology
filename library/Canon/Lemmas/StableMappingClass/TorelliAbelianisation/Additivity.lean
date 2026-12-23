/-
The class of a separating twist in the abelianised Torelli group is additive in its handles.
-/
import Canon.Lemmas.StableMappingClass.TorelliAbelianisation.PushCommutator
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# Additivity of the classes of separating twists

In genus at least three the class, in the abelianised Torelli group, of the twist about a curve
that cuts off some handles is the sum of the classes of the twists about the single handles.  For
two handles this is the commutator of two bounding pair maps; more handles follow by the lantern
relation.

## Main definitions and results

* `StableMappingClass.Torelli.twistClass`: the class of a twist about chosen handles.
* `StableMappingClass.Torelli.twistClass_eq_prod`: additivity.
-/

open scoped commutatorElement
open Surface Surface.Johnson
open StableMappingClass.Johnson StableMappingClass.Handles

noncomputable section

namespace StableMappingClass.Torelli

variable {k l g : ℕ}

/-- The word Torelli group inside the stabiliser of the word. -/
abbrev kernel (g : ℕ) : Subgroup (wordStabilizer g) :=
  (wordAction g).ker

/-- The word Torelli group is the kernel of the action. -/
theorem mem_kernel_iff {α : wordStabilizer g} :
    α ∈ kernel g ↔ (α : MulAut (FreeGroup (Fin g ⊕ Fin g))) ∈ wordTorelli g :=
  ⟨fun h => ⟨α.2, MonoidHom.mem_ker.2 h⟩, fun h => MonoidHom.mem_ker.1 h.2⟩

/-- The abelianised word Torelli group. -/
abbrev Ab (g : ℕ) : Type :=
  Abelianization (kernel g)

/-- An element of the word Torelli group as an element of the kernel of the action. -/
def toKernel {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} (h : α ∈ wordTorelli g) : kernel g :=
  ⟨⟨α, wordTorelli_le_wordStabilizer h⟩, mem_kernel_iff.2 h⟩

/-- The class of an element of the word Torelli group. -/
def cls {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} (h : α ∈ wordTorelli g) : Ab g :=
  Abelianization.of (toKernel h)

/-- Equal elements have equal classes. -/
theorem cls_congr {α β : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hα : α ∈ wordTorelli g)
    (hβ : β ∈ wordTorelli g) (e : α = β) : cls hα = cls hβ := by
  subst e
  rfl

/-- The class of a product. -/
theorem cls_mul {α β : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hα : α ∈ wordTorelli g)
    (hβ : β ∈ wordTorelli g) : cls (mul_mem hα hβ) = cls hα * cls hβ :=
  map_mul Abelianization.of (toKernel hα) (toKernel hβ)

/-- The class of a commutator is trivial. -/
theorem cls_commutator {α β : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hα : α ∈ wordTorelli g)
    (hβ : β ∈ wordTorelli g) (h : ⁅α, β⁆ ∈ wordTorelli g) : cls h = 1 := by
  rw [show cls h = Abelianization.of ⁅toKernel hα, toKernel hβ⁆ from rfl, map_commutatorElement]
  exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)

/-- The conjugation of the kernel by a stabiliser of the word, on the abelianisation. -/
def conj (g : ℕ) : wordStabilizer g →* MulAut (Ab g) where
  toFun φ := (MulAut.conjNormal (H := kernel g) φ).abelianizationCongr
  map_one' := by
    refine MulEquiv.ext fun a => ?_
    induction a using QuotientGroup.induction_on with
    | H x => exact congrArg Abelianization.of (by simp)
  map_mul' φ ψ := by
    refine MulEquiv.ext fun a => ?_
    induction a using QuotientGroup.induction_on with
    | H x => exact congrArg Abelianization.of (by simp)

/-- The conjugate of a class is the class of the conjugate. -/
theorem conj_cls {σ α : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hσ : σ ∈ wordStabilizer g)
    (hα : α ∈ wordTorelli g) :
    conj g ⟨σ, hσ⟩ (cls hα) = cls (conj_mem_wordTorelli hσ hα) :=
  congrArg Abelianization.of (Subtype.ext (Subtype.ext rfl))

/-- The word Torelli group acts trivially on its abelianisation. -/
theorem conj_eq_one {φ : wordStabilizer g} (h : φ ∈ kernel g) : conj g φ = 1 := by
  refine MulEquiv.ext fun a => ?_
  induction a using QuotientGroup.induction_on with
  | H x =>
    change Abelianization.of (MulAut.conjNormal φ x) = Abelianization.of x
    have e : MulAut.conjNormal φ x = (⟨φ, h⟩ : kernel g) * x * ⟨φ, h⟩⁻¹ := Subtype.ext rfl
    rw [e, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, mul_comm]

/-- Extension along a choice of handles, on the kernels of the actions. -/
def kernelExt (T : Fin k ↪o Fin g) : kernel k →* kernel g where
  toFun α := toKernel (ext_mem_wordTorelli T (mem_kernel_iff.1 α.2))
  map_one' := Subtype.ext (Subtype.ext (map_one (ext T)))
  map_mul' _ _ := Subtype.ext (Subtype.ext (map_mul (ext T) _ _))

/-- Extension along a choice of handles, on the abelianisations. -/
def abExt (T : Fin k ↪o Fin g) : Ab k →* Ab g :=
  Abelianization.map (kernelExt T)

/-- The extension of a class. -/
theorem abExt_cls (T : Fin k ↪o Fin g) {α : MulAut (FreeGroup (Fin k ⊕ Fin k))}
    (hα : α ∈ wordTorelli k) : abExt T (cls hα) = cls (ext_mem_wordTorelli T hα) :=
  rfl

/-- The class of the twist about chosen handles. -/
def twistClass (T : Fin k ↪o Fin g) : Ab g :=
  cls (twist_mem_wordTorelli T)

/-- The extension of the class of a twist. -/
theorem abExt_twistClass (T : Fin k ↪o Fin g) (U : Fin l ↪o Fin k) :
    abExt T (twistClass U) = twistClass (U.trans T) :=
  (abExt_cls T _).trans (cls_congr _ _ (ext_twist T U))

/-- A single handle of a choice is a single handle. -/
theorem single_trans (T : Fin k ↪o Fin g) (i : Fin k) : (single i).trans T = single (T i) :=
  RelEmbedding.ext fun j => by rw [Subsingleton.elim j 0]; rfl

/-- The twist about no handle is trivial. -/
theorem twistClass_zero (T : Fin 0 ↪o Fin g) : twistClass T = 1 := by
  have h : twist T = 1 := by
    rw [twist, show surfaceRelator 0 = 1 by simp [surfaceRelator], map_one, map_one]
  rw [twistClass, cls_congr _ (one_mem _) h]
  exact map_one Abelianization.of

/-- Additivity for two handles. -/
theorem twistClass_two (hg : 3 ≤ g) (T : Fin 2 ↪o Fin g) :
    twistClass T = twistClass (single (T 0)) * twistClass (single (T 1)) := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_push_commutator
  have h₃ : twistClass outerPair =
      twistClass (single (0 : Fin 3)) * twistClass (single (2 : Fin 3)) := by
    have hc : ⁅p, q⁆ ∈ wordTorelli 3 :=
      mul_mem (mul_mem (mul_mem hp hq) (inv_mem hp)) (inv_mem hq)
    have := cls_congr (mul_mem hc (twist_mem_wordTorelli outerPair))
      (mul_mem (twist_mem_wordTorelli (single (0 : Fin 3)))
        (twist_mem_wordTorelli (single (2 : Fin 3)))) h
    rwa [cls_mul hc (twist_mem_wordTorelli _),
      cls_mul (twist_mem_wordTorelli _) (twist_mem_wordTorelli _), cls_commutator hp hq,
      one_mul] at this
  have h₁ : twistClass (outerPair.trans (firstHandles hg)) =
      twistClass (single (firstHandles hg 0)) * twistClass (single (firstHandles hg 2)) := by
    have := congrArg (abExt (firstHandles hg)) h₃
    rwa [map_mul, abExt_twistClass, abExt_twistClass, abExt_twistClass, single_trans,
      single_trans] at this
  obtain ⟨σ, hσ, eσ⟩ := exists_conj_ext_eq (show 2 ≤ g by omega) T
  obtain ⟨σ', hσ', eσ'⟩ :=
    exists_conj_ext_eq (show 2 ≤ g by omega) (outerPair.trans (firstHandles hg))
  have hτ : σ * σ'⁻¹ ∈ wordStabilizer g := mul_mem hσ (inv_mem hσ')
  have key : ∀ {m : ℕ} (U : Fin m ↪o Fin 2),
      conj g ⟨_, hτ⟩ (twistClass (U.trans (outerPair.trans (firstHandles hg)))) =
        twistClass (U.trans T) := fun {m} U => by
    rw [twistClass, conj_cls hτ]
    refine cls_congr _ _ ?_
    rw [← ext_twist, ← ext_twist, eσ', eσ]
    group
  have h' := congrArg (conj g ⟨_, hτ⟩) h₁
  have e₀ := key (RelEmbedding.refl (· ≤ ·))
  have e₁ := key (single (0 : Fin 2))
  have e₂ := key (single (1 : Fin 2))
  rw [map_mul] at h'
  rw [show (RelEmbedding.refl (α := Fin 2) (· ≤ ·)).trans (outerPair.trans (firstHandles hg)) =
      outerPair.trans (firstHandles hg) from rfl] at e₀
  rw [single_trans, single_trans] at e₁ e₂
  rw [RelEmbedding.trans_apply, show outerPair 0 = 0 from rfl] at e₁
  rw [RelEmbedding.trans_apply, show outerPair 1 = 2 from rfl] at e₂
  rw [e₀, e₁, e₂] at h'
  exact h'

/-- The cancellation in the lantern relation. -/
theorem eq_of_lantern {G : Type*} [CommGroup G] {p a b c : G}
    (h : p * a * (p * b) * (a * b) = p * a * b * c) : c = p * a * b := by
  refine mul_left_cancel (a := p * a * b) ?_
  rw [← h]
  ac_rfl

/-- **Additivity.** In genus at least three the class of a twist about chosen handles is the
product of the classes of the twists about the single ones. -/
theorem twistClass_eq_prod (hg : 3 ≤ g) (T : Fin k ↪o Fin g) :
    twistClass T = ∏ i, twistClass (single (T i)) := by
  induction k using Nat.strong_induction_on generalizing g with
  | h k ih =>
  obtain rfl | rfl | rfl | ⟨n, rfl⟩ : k = 0 ∨ k = 1 ∨ k = 2 ∨ ∃ n, k = n + 3 := by
    rcases k with - | - | - | n
    · simp
    · simp
    · simp
    · exact Or.inr (Or.inr (Or.inr ⟨n, rfl⟩))
  · simp [twistClass_zero]
  · rw [Fin.prod_univ_one]
    exact congrArg (fun U => twistClass U)
      (RelEmbedding.ext fun i => by rw [Subsingleton.elim i 0]; rfl)
  · rw [Fin.prod_univ_two]
    exact twistClass_two hg T
  · have hk : 3 ≤ n + 3 := by omega
    suffices h : cls (conj_surfaceRelator_mem (n + 3)) =
        ∏ i, twistClass (single (g := n + 3) i) by
      have h' := congrArg (abExt T) h
      rw [map_prod, abExt_cls] at h'
      refine h'.trans (Finset.prod_congr rfl fun i _ => ?_)
      rw [abExt_twistClass, single_trans]
    have h : twistClass (Fin.castSuccOrderEmb (n := n + 2)) *
          twistClass (Fin.succAboveOrderEmb (beforeLast (n + 1))) *
          twistClass (lastPair (n + 1)) =
        twistClass ((Fin.castSuccOrderEmb (n := n + 1)).trans Fin.castSuccOrderEmb) *
          twistClass (single (beforeLast (n + 1))) * twistClass (single (Fin.last (n + 2))) *
          cls (conj_surfaceRelator_mem (n + 3)) := by
      simp only [twistClass, ← cls_mul]
      exact cls_congr _ _ (lantern (n + 1))
    rw [ih (n + 2) (by omega) hk (Fin.castSuccOrderEmb (n := n + 2)),
      ih (n + 2) (by omega) hk (Fin.succAboveOrderEmb (beforeLast (n + 1))),
      ih 2 (by omega) hk (lastPair (n + 1)),
      ih (n + 1) (by omega) hk ((Fin.castSuccOrderEmb (n := n + 1)).trans Fin.castSuccOrderEmb),
      Fin.prod_univ_two, Fin.prod_univ_castSucc (n := n + 1), Fin.prod_univ_castSucc (n := n + 1)]
      at h
    rw [Fin.prod_univ_castSucc (n := n + 2), Fin.prod_univ_castSucc (n := n + 1)]
    have e₀ : ∀ {m : ℕ} (i : Fin m), Fin.castSuccOrderEmb i = i.castSucc := fun _ => rfl
    have e₁ : ∀ i : Fin (n + 1), (beforeLast (n + 1)).succAboveOrderEmb i.castSucc =
        i.castSucc.castSucc := fun i => Fin.succAbove_of_castSucc_lt _ _ (by
      rw [Fin.lt_def]; exact i.isLt)
    have e₂ : (beforeLast (n + 1)).succAboveOrderEmb (Fin.last (n + 1)) = Fin.last (n + 2) := by
      refine Fin.ext ?_
      change (Fin.succAbove _ _ : ℕ) = n + 2
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp)]
      simp
    simp only [e₀, e₁, e₂, RelEmbedding.trans_apply] at h
    change _ * (_ * twistClass (single (Fin.last (n + 2)))) *
      (twistClass (single (beforeLast (n + 1))) * twistClass (single (Fin.last (n + 2)))) = _ at h
    exact eq_of_lantern h

end StableMappingClass.Torelli

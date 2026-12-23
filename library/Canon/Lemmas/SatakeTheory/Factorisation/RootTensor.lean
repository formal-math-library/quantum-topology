import Canon.Lemmas.SatakeTheory.Factorisation.RootMaps
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# Tensor products of lines over sets of inputs

The tensor product of modules over a set of inputs is that of the products over two disjoint
parts, associatively and without signs.  For lines on the Hecke inputs of an operation in which
none precedes another this is a system of lines on runs with associative and symmetric products.

## Main results

* `SatakeTheory.Factorisation.mulTensor_tprod`
* `SatakeTheory.Factorisation.isRootProduct_mulTensor`, `invertible_tensorOver`
-/

noncomputable section

universe u w

open InfinityCat LanglandsStatement LanglandsStatement.FactorisationOperation
open scoped TensorProduct

namespace SatakeTheory.Factorisation

variable {R : Type u} [CommRing R] {ι : Type} (M : ι → Type u) [∀ i, AddCommGroup (M i)]
  [∀ i, Module R (M i)]

/-- The tensor product of modules over a set of indices. -/
abbrev tensorOver (R : Type u) [CommRing R] (M : ι → Type u) [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (s : Set ι) : Type u :=
  ⨂[R] b : s, M b.1

variable {s t r : Set ι} (hu : s ∪ t = r) (hd : Disjoint s t)

/-- The indices of a disjoint union are those of its two parts. -/
def sumEquiv : s ⊕ t ≃ r :=
  Equiv.ofBijective (Sum.elim (Set.inclusion (hu ▸ Set.subset_union_left))
      (Set.inclusion (hu ▸ Set.subset_union_right))) <| by
    constructor
    · rintro (a | a) (b | b) h <;> have h' := congrArg Subtype.val h
      · exact congrArg Sum.inl (Subtype.ext h')
      · exact absurd b.2 (Set.disjoint_left.1 hd ((show a.1 = b.1 from h') ▸ a.2))
      · exact absurd a.2 (Set.disjoint_left.1 hd ((show a.1 = b.1 from h').symm ▸ b.2))
      · exact congrArg Sum.inr (Subtype.ext h')
    · rintro ⟨b, hb⟩
      rcases hu.ge hb with hb | hb
      exacts [⟨.inl ⟨b, hb⟩, rfl⟩, ⟨.inr ⟨b, hb⟩, rfl⟩]

variable {A B C : Type} {V : A ⊕ B → ι} {W : C → ι} (e : A ⊕ B ≃ C) (he : ∀ i, V i = W (e i))

/-- The tensor product over a disjoint union of index types, moved along a bijection. -/
def mulTensorAlong :
    (⨂[R] i : A, M (V (.inl i))) ⊗[R] (⨂[R] i : B, M (V (.inr i))) ≃ₗ[R] ⨂[R] c : C, M (W c) :=
  (PiTensorProduct.tmulEquivDep R fun i : A ⊕ B => M (V i)).trans
    ((PiTensorProduct.reindex R _ e).trans
      (PiTensorProduct.congr fun c => LinearEquiv.cast (M := M)
        ((he (e.symm c)).trans (congrArg W (e.apply_symm_apply c)))))

/-- That product on the restrictions of an element. -/
theorem mulTensorAlong_tprod (F : ∀ c, M (W c)) :
    mulTensorAlong (R := R) M e he
      (PiTensorProduct.tprod R (fun i => LinearEquiv.cast (R := R) (M := M) (he (.inl i)).symm
          (F (e (.inl i)))) ⊗ₜ[R]
        PiTensorProduct.tprod R (fun i => LinearEquiv.cast (R := R) (M := M) (he (.inr i)).symm
          (F (e (.inr i))))) =
      PiTensorProduct.tprod R F := by
  rw [mulTensorAlong, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    PiTensorProduct.tmulEquivDep_apply, PiTensorProduct.reindex_tprod, PiTensorProduct.congr_tprod]
  refine congrArg (PiTensorProduct.tprod R) (funext fun c => ?_)
  obtain ⟨i, rfl⟩ := e.surjective c
  have back : ∀ {a b : ι} (h : a = b) (h' : b = a) (x : M a),
      LinearEquiv.cast (R := R) (M := M) h' (LinearEquiv.cast (R := R) (M := M) h x) = x := by
    rintro _ _ rfl _ x
    rfl
  have key : ∀ j (h : V j = W (e i)), j = i →
      LinearEquiv.cast (R := R) (M := M) h
        (Sum.rec (motive := fun j => M (V j))
          (fun a => LinearEquiv.cast (R := R) (M := M) (he (.inl a)).symm (F (e (.inl a))))
          (fun b => LinearEquiv.cast (R := R) (M := M) (he (.inr b)).symm (F (e (.inr b)))) j) =
        F (e i) := by
    rintro (a | b) h rfl <;> exact back _ h _
  exact key _ _ (e.symm_apply_apply i)

/-- The product of the tensor products over two disjoint sets. -/
def mulTensor : tensorOver R M s ⊗[R] tensorOver R M t ≃ₗ[R] tensorOver R M r :=
  mulTensorAlong M (V := Sum.elim Subtype.val Subtype.val) (W := Subtype.val) (sumEquiv hu hd)
    (by rintro (i | i) <;> rfl)

/-- The product of the restrictions of an element is the element. -/
theorem mulTensor_tprod {F : ∀ b : r, M b.1} {f : ∀ b : s, M b.1} {g : ∀ b : t, M b.1}
    (hf : ∀ b : s, F ⟨b.1, hu.le (Or.inl b.2)⟩ = f b)
    (hg : ∀ b : t, F ⟨b.1, hu.le (Or.inr b.2)⟩ = g b) :
    mulTensor M hu hd (PiTensorProduct.tprod R f ⊗ₜ[R] PiTensorProduct.tprod R g) =
      PiTensorProduct.tprod R F := by
  obtain rfl := funext hf
  obtain rfl := funext hg
  exact mulTensorAlong_tprod M (V := Sum.elim Subtype.val Subtype.val) (W := Subtype.val)
    (sumEquiv hu hd) (by rintro (i | i) <;> rfl) F

omit [∀ i, AddCommGroup (M i)] in
include hu hd in
/-- Elements on two disjoint sets have a common extension. -/
theorem exists_extend (f : ∀ b : s, M b.1) (g : ∀ b : t, M b.1) :
    ∃ F : ∀ b : r, M b.1, (∀ b : s, F ⟨b.1, hu.le (Or.inl b.2)⟩ = f b) ∧
      ∀ b : t, F ⟨b.1, hu.le (Or.inr b.2)⟩ = g b := by
  classical
  refine ⟨fun b => if hb : b.1 ∈ s then f ⟨b.1, hb⟩ else
      g ⟨b.1, (hu.ge b.2).resolve_left hb⟩, fun b => dif_pos b.2, fun b => ?_⟩
  exact dif_neg (Set.disjoint_right.1 hd b.2)

variable {ρ : FactorisationOperation.{w}} (L : Fin ρ.src.index.card → Type u)
  [∀ b, AddCommGroup (L b)] [∀ b, Module R (L b)]

/-- **Tensor products of lines are associative and symmetric products on runs.** -/
theorem isRootProduct_mulTensor :
    IsRootProduct (R := R) (M := fun D : RootSet ρ => tensorOver R L D.carrier)
      fun h => (mulTensor L h.union_eq h.disjoint).toLinearMap where
  assoc {D₁ D₂ D₃ D₁₂ D₂₃ D} h₁₂ h h₂₃ h' x y z := by
    simp only [LinearEquiv.coe_coe]
    induction x using PiTensorProduct.induction_on with
    | add x x' hx hx' => simp only [map_add, TensorProduct.add_tmul, hx, hx']
    | smul_tprod a f =>
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hy, hy']
    | smul_tprod b g =>
    induction z using PiTensorProduct.induction_on with
    | add z z' hz hz' =>
      simp only [map_add, TensorProduct.tmul_add, hz, hz']
    | smul_tprod c e =>
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul]
    congr 3
    obtain ⟨F₁₂, hf, hg⟩ := exists_extend L h₁₂.union_eq h₁₂.disjoint f g
    obtain ⟨F, hF, he⟩ := exists_extend L h.union_eq h.disjoint F₁₂ e
    let F₂₃ : ∀ b : D₂₃.carrier, L b.1 := fun b => F ⟨b.1, h'.subset_right b.2⟩
    rw [mulTensor_tprod L h₁₂.union_eq h₁₂.disjoint hf hg,
      mulTensor_tprod L h.union_eq h.disjoint hF he,
      mulTensor_tprod L h₂₃.union_eq h₂₃.disjoint (F := F₂₃)
        (fun b => (hF ⟨b.1, h₁₂.subset_right b.2⟩).trans (hg b)) he,
      mulTensor_tprod L h'.union_eq h'.disjoint
        (fun b => (hF ⟨b.1, h₁₂.subset_left b.2⟩).trans (hf b)) fun _ => rfl]
  swap {D₁ D₂ D₃} h h' x y := by
    simp only [LinearEquiv.coe_coe]
    induction x using PiTensorProduct.induction_on with
    | add x x' hx hx' =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hx, hx']
    | smul_tprod a f =>
    induction y using PiTensorProduct.induction_on with
    | add y y' hy hy' =>
      simp only [map_add, TensorProduct.add_tmul, TensorProduct.tmul_add, hy, hy']
    | smul_tprod b g =>
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, smul_comm a b]
    congr 2
    obtain ⟨F, hf, hg⟩ := exists_extend L h.union_eq h.disjoint f g
    rw [mulTensor_tprod L h.union_eq h.disjoint hf hg,
      mulTensor_tprod L h'.union_eq h'.disjoint hg hf]

variable (hρ : ∀ a b, ¬ Precedes ρ a b) (hL : ∀ b ∈ heckeInputs ρ, Module.Invertible R (L b))

include hρ hL in
/-- The tensor product of lines over a run is a line. -/
theorem invertible_tensorOver (D : RootSet ρ) :
    Module.Invertible R (tensorOver R L D.carrier) := by
  induction D using rootSet_induction hρ with
  | h₁ D hD =>
    obtain ⟨b, hb⟩ := D.nonempty
    have := hL b (D.subset_heckeInputs hb)
    have : Subsingleton D.carrier := hD.coe_sort
    exact Module.Invertible.congr (PiTensorProduct.subsingletonEquiv (R := R)
      (s := fun c : D.carrier => L c.1) ⟨b, hb⟩).symm
  | @h₂ D₁ D₂ D₃ h e₁ e₂ => exact Module.Invertible.congr (mulTensor L h.union_eq h.disjoint)

end SatakeTheory.Factorisation

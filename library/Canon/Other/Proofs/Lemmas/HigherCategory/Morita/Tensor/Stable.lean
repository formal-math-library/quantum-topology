import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Tensor.TensoringMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ConstantCylinder
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalColimit
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Colimits stable under tensoring

A colimit is tensor stable when tensoring with objects on both sides preserves it. Over an index
with a weakly contractible nerve and a homotopy final diagonal, a tensor product of tensor stable
colimits is one.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace Canon

namespace EnMonoidalQuasicategory

open MultiSimplex SSet

variable {n : ℕ} {C : EnMonoidalQuasicategory.{u} n} {K A P : SSet.{u}}

namespace IsTwoSidedTensoring

variable {i : Fin n} {x y x' y' : C.underlying _⦋0⦌} {f g : C.underlying ⟶ C.underlying}

/-- Tensorings compose to tensorings. -/
theorem comp (h : C.IsTwoSidedTensoring i x y f) (h' : C.IsTwoSidedTensoring i x' y' g) :
    ∃ a b, C.IsTwoSidedTensoring i a b (f ≫ g) := by
  obtain ⟨m, hm, hg⟩ := h'
  obtain ⟨w, hw⟩ := h.cons_left (g := f ≫ m)
    (by simpa only [SSet.comp_const, Category.comp_id] using hm.precomp f)
  obtain ⟨b, hb⟩ := hw.cons_right (g := f ≫ g)
    (by simpa only [SSet.comp_const] using hg.precomp f)
  exact ⟨w, b, hb⟩

/-- A tensoring in one direction is one in any other. -/
theorem change_direction (h : C.IsTwoSidedTensoring i x y f) (j : Fin n) :
    C.IsTwoSidedTensoring j x y f :=
  let ⟨m, hm, hf⟩ := h
  ⟨m, IsBinaryTensor.change_direction hm j, IsBinaryTensor.change_direction hf j⟩

end IsTwoSidedTensoring

/-- A colimit cocone which tensoring with objects on both sides preserves. -/
def IsTensorStable (C : EnMonoidalQuasicategory.{u} n) (k : K ⊗ Δ[1] ⟶ C.underlying)
    (z : C.underlying _⦋0⦌) : Prop :=
  IsColimitCylinder k z ∧ ∀ (i : Fin n) (x y : C.underlying _⦋0⦌)
    (g : C.underlying ⟶ C.underlying), C.IsTwoSidedTensoring i x y g →
      IsColimitCylinder (k ≫ g) (g.app _ z)

section Pairing

/-- Equivalent maps send a cocone to tensor stable colimits at the same time. -/
theorem IsTensorStable.comp_iff {k : K ⊗ Δ[1] ⟶ P} {z : P _⦋0⦌}
    (hk : ∃ (F : K ⟶ P) (H : Homotopy F (SSet.const z)), H.h = k) {f g : P ⟶ C.underlying}
    (h : AreEquivalentMaps f g) :
    C.IsTensorStable (k ≫ f) (f.app _ z) ↔ C.IsTensorStable (k ≫ g) (g.app _ z) := by
  have key : ∀ {t t' : P ⟶ C.underlying}, AreEquivalentMaps t t' →
      (IsColimitCylinder (k ≫ t) (t.app _ z) ↔ IsColimitCylinder (k ≫ t') (t'.app _ z)) :=
    fun e ↦ have : Quasicategory C.underlying := C.isQuasicategory _
      IsColimitCylinder.comp_iff_of_areEquivalentMaps
        (fun H hH _ η ↦ isColimitCocone_map_iff_of_homotopy H hH η) hk e
  refine and_congr (key h) (forall_congr' fun i ↦ forall_congr' fun x ↦ forall_congr' fun y ↦
    forall_congr' fun G ↦ forall_congr' fun _ ↦ ?_)
  have e := key (h.postcomp G)
  simp only [← Category.assoc] at e ⊢
  exact e

variable {J : Type} [SmallCategory J]
  (hJ : IsWeakEquivalence (terminal.from (nerve J)))
  (hΔ : ∀ l, IsWeakEquivalence (terminal.from (nerve (StructuredArrow l (Functor.diag J)))))

include hΔ

/-- The tensor product of two tensor stable colimits is tensor stable. -/
theorem IsTensorStable.binary {k : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ P}
    {z : P _⦋0⦌}
    (hk : ∃ (F : _ ⟶ P) (H : Homotopy F (SSet.const z)), H.h = k) {i : Fin n}
    {g₀ g₁ g : P ⟶ C.underlying} (h₀ : C.IsTensorStable (k ≫ g₀) (g₀.app _ z))
    (h₁ : C.IsTensorStable (k ≫ g₁) (g₁.app _ z)) (hg : C.IsBinaryTensor i g₀ g₁ g) :
    C.IsTensorStable (k ≫ g) (g.app _ z) := by
  obtain ⟨μ, hμ⟩ := IsBinaryTensor.exists_tensor (C := C) i
    (fst C.underlying C.underlying) (snd _ _)
  have hμg : C.IsBinaryTensor i g₀ g₁ (lift g₀ g₁ ≫ μ) := by
    simpa only [lift_fst, lift_snd] using hμ.precomp (lift g₀ g₁)
  rw [IsTensorStable.comp_iff hk (hg.unique hμg)]
  have : NeZero n := ⟨fun e ↦ (e ▸ i).elim0⟩
  obtain ⟨u, v, huv⟩ := IsTwoSidedTensoring.exists_id C i
  have hr : ∀ y, ∃ a b, C.IsTwoSidedTensoring i a b (lift (𝟙 _) (SSet.const y) ≫ μ) := fun y ↦ by
    obtain ⟨b, hb⟩ := huv.cons_right (g := lift (𝟙 _) (SSet.const y) ≫ μ)
      (by simpa only [lift_fst, lift_snd] using hμ.precomp (lift (𝟙 _) (SSet.const y)))
    exact ⟨_, b, hb⟩
  have hl : ∀ x, ∃ a b, C.IsTwoSidedTensoring i a b (lift (SSet.const x) (𝟙 _) ≫ μ) := fun x ↦ by
    obtain ⟨a, ha⟩ := huv.cons_left (g := lift (SSet.const x) (𝟙 _) ≫ μ)
      (by simpa only [lift_fst, lift_snd] using hμ.precomp (lift (SSet.const x) (𝟙 _)))
    exact ⟨a, _, ha⟩
  have main : ∀ f : C.underlying ⟶ C.underlying,
      (f = 𝟙 _ ∨ ∃ j a b, C.IsTwoSidedTensoring j a b f) →
      IsColimitCylinder (k ≫ (lift g₀ g₁ ≫ μ) ≫ f)
        (((lift g₀ g₁ ≫ μ) ≫ f).app _ z) := by
    intro f hf
    have hf' : ∀ {a b} {t : C.underlying ⟶ C.underlying}, C.IsTwoSidedTensoring i a b t →
        ∃ a' b', C.IsTwoSidedTensoring i a' b' (t ≫ f) := fun ht ↦ by
      obtain rfl | ⟨j, a, b, hf⟩ := hf
      · exact ⟨_, _, by rwa [Category.comp_id]⟩
      · exact ht.comp (hf.change_direction i)
    obtain ⟨F, H, rfl⟩ := hk
    have : Quasicategory C.underlying := C.isQuasicategory _
    have key := isColimitCylinder_lift_of_final_diag hΔ (μ ≫ f) (k₀ := H.h ≫ g₀) (k₁ := H.h ≫ g₁)
      (H.toConstPostcomp g₀).h₁ (H.toConstPostcomp g₁).h₁
      (fun y ↦ by
        obtain ⟨a, b, hab⟩ := hr y
        obtain ⟨a', b', hab'⟩ := hf' hab
        have e := h₀.2 i a' b' _ hab'
        simp only [Category.assoc] at e ⊢
        exact (congrArg (fun w ↦ IsColimitCylinder (H.h ≫ g₀ ≫ lift (𝟙 _) (SSet.const y) ≫ μ ≫ f)
          ((μ ≫ f).app _ (g₀.app _ z, w))) (SSet.const_app_vertex_o y (g₀.app _ z))).mp e)
      (fun x ↦ by
        obtain ⟨a, b, hab⟩ := hl x
        obtain ⟨a', b', hab'⟩ := hf' hab
        have e := h₁.2 i a' b' _ hab'
        simp only [Category.assoc] at e ⊢
        exact (congrArg (fun w ↦ IsColimitCylinder (H.h ≫ g₁ ≫ lift (SSet.const x) (𝟙 _) ≫ μ ≫ f)
          ((μ ≫ f).app _ (w, g₁.app _ z))) (SSet.const_app_vertex_o x (g₁.app _ z))).mp e)
    rw [← comp_lift] at key
    simp only [Category.assoc] at key ⊢
    exact key
  refine ⟨?_, fun j x y f hf ↦ ?_⟩
  · simpa using main (𝟙 _) (.inl rfl)
  · have e := main f (.inr ⟨j, x, y, hf⟩)
    simp only [Category.assoc] at e ⊢
    exact e

include hJ

/-- A tensor product over a box of tensor stable colimits is tensor stable. -/
theorem IsTensorStable.tensor {k : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ P}
    {z : P _⦋0⦌}
    (hk : ∃ (F : _ ⟶ P) (H : Homotopy F (SSet.const z)), H.h = k) {a : Fin n → ℕ}
    {f : (Fin n → ℕ) → (P ⟶ C.underlying)} {g : P ⟶ C.underlying} (hg : C.IsTensor a f g)
    (h : ∀ c, (∀ l, c l < a l) → C.IsTensorStable (k ≫ f c) ((f c).app _ z)) :
    C.IsTensorStable (k ≫ g) (g.app _ z) := by
  induction hN : ∑ l, a l using Nat.strong_induction_on generalizing a f g with
  | _ N ih =>
    by_cases ha : ∀ l, a l = 1
    · obtain rfl : a = fun _ ↦ 1 := funext ha
      exact (IsTensorStable.comp_iff hk hg.one).2 (h _ fun _ ↦ Nat.one_pos)
    obtain ⟨j, hj⟩ : ∃ j, a j ≠ 1 := not_forall.1 ha
    by_cases h0 : ∃ l, a l = 0
    · obtain ⟨l, hl⟩ := h0
      obtain ⟨x, hx⟩ := hg.exists_const fun c hc ↦ absurd (hc l) (by omega)
      refine (IsTensorStable.comp_iff hk hx).2 ?_
      rw [SSet.comp_const, SSet.const_app_vertex_o]
      have : Quasicategory C.underlying := C.isQuasicategory _
      refine ⟨isColimitCylinder_const hJ x, fun i a b G _ ↦ ?_⟩
      rw [SSet.const_comp]
      exact isColimitCylinder_const hJ _
    push Not at h0
    have hj₂ : 2 ≤ a j := by have := h0 j; omega
    obtain ⟨g₀, h₀⟩ := IsTensor.exists_tensor (C := C) (Function.update a j 1) f
    obtain ⟨g₁, h₁⟩ := IsTensor.exists_tensor (C := C) (Function.update a j (a j - 1))
      fun c ↦ f (Function.update c j (1 + c j))
    have lt : ∀ q, q < a j → ∑ l, Function.update a j q l < N := fun q hq ↦ hN ▸
      Finset.sum_lt_sum (fun l _ ↦ by by_cases e : l = j <;> simp [e, hq.le])
        ⟨j, Finset.mem_univ _, by simpa using hq⟩
    refine IsTensorStable.binary hΔ hk
      (ih _ (lt 1 (by omega)) h₀ (fun c hc ↦ h c fun l ↦ ?_) rfl)
      (ih _ (lt (a j - 1) (by omega)) h₁ (fun c hc ↦ h _ fun l ↦ ?_) rfl)
      (hg.cut j (p := 1) (q := a j - 1) (by omega) h₀ h₁)
    all_goals have := hc l
    all_goals by_cases e : l = j
    · subst e; simp at this; omega
    · simpa [e] using this
    · subst e; simp at this ⊢; omega
    · simpa [e] using this

/-- A cocone in the value at a multi-simplex with tensor stable components is sent to a tensor
stable colimit by the map onto the end points. -/
theorem IsTensorStable.endsMap {l : MultiSimplex n}
    {k : SSet.uliftFunctor.{u, 0}.obj (nerve J) ⊗ Δ[1] ⟶ C.diagram.obj (op l)}
    {z : (C.diagram.obj (op l)) _⦋0⦌}
    (hk : ∃ (F : _ ⟶ C.diagram.obj (op l)) (H : Homotopy F (SSet.const z)), H.h = k)
    (h : ∀ c : Cell l, C.IsTensorStable (k ≫ C.diagram.map (cellMap c).op)
      ((C.diagram.map (cellMap c).op).app _ z)) :
    C.IsTensorStable (k ≫ C.diagram.map (MultiSimplex.endsMap l).op)
      ((C.diagram.map (MultiSimplex.endsMap l).op).app _ z) := by
  let a : Fin n → ℕ := fun i ↦ (l i).len
  let f : (Fin n → ℕ) → (C.diagram.obj (op l) ⟶ C.underlying) := fun c ↦
    if hc : ∀ i, c i < a i then C.diagram.map (cellMap (k := l) fun i ↦ ⟨c i, hc i⟩).op
    else C.diagram.map (MultiSimplex.endsMap l).op
  refine IsTensorStable.tensor hJ hΔ hk (f := f) (a := a)
    ⟨𝟙 _, fun c ↦ .of_eq ?_, .of_eq (Category.id_comp _)⟩ fun c hc ↦ ?_
  · simp only [f, dif_pos (show ∀ i, (c i : ℕ) < a i from fun i ↦ (c i).2)]
    exact Category.id_comp _
  · simpa only [f, dif_pos hc] using h fun i ↦ ⟨c i, hc i⟩

end Pairing

end EnMonoidalQuasicategory

end Canon

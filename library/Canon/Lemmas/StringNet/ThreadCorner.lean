import Canon.Lemmas.StringNet.Thread
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Threading strands between the legs of a vertex: closing strands and corners

Further calculus of `StringNet.thread` and `StringNet.dressWord`. Morphisms on the strands
between the legs of a dressed vertex are absorbed in the corner morphisms also when the strand
that closes the thread up around the vertex changes its colour, and a dressed vertex is
additive in the corner morphism after each leg.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}
  {A P P₂ S S₂ : ι → C} (s : ι → ι)

/-- Threading through at least one leg, followed by morphisms on the strands of the legs,
factors through a morphism in which the strand that enters on the left has its new colour and
the strand that leaves on the right still has its old one. -/
theorem exists_thread_factor (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (p : ∀ i, P i ⟶ P₂ i)
    (q : ∀ i, S i ⟶ S₂ i) (n : ℕ) (i : ι) :
    ∃ T : P₂ i ⊗ listObj A (List.iterate s i (n + 1)) ⟶
        listObj (fun j => (P₂ j ⊗ A j) ⊗ S₂ j) (List.iterate s i (n + 1)) ⊗ P (s^[n + 1] i),
      thread (A := A) s κ (n + 1) i ≫
          listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s i (n + 1)) ▷ P (s^[n + 1] i) =
        p i ▷ listObj A (List.iterate s i (n + 1)) ≫ T ∧
      T ≫ listObj (fun j => (P₂ j ⊗ A j) ⊗ S₂ j) (List.iterate s i (n + 1)) ◁ p (s^[n + 1] i) =
        thread s (fun j => κ j ≫ (q j ⊗ₘ p (s j))) (n + 1) i := by
  induction n generalizing i with
  | zero =>
    refine ⟨threadStep (P := P₂ i) (A := A i) (κ i ≫ q i ▷ P (s i))
      ((ρ_ (P (s i))).hom ≫ (λ_ (P (s i))).inv), ?_, ?_⟩
    · have h := threadStep_natural_strand (A := A i) (κ i) (p i) (q i) (𝟙 (P (s i)))
        (𝟙 (𝟙_ C)) (𝟙 (P (s i))) ((ρ_ (P (s i))).hom ≫ (λ_ (P (s i))).inv)
        ((ρ_ (P (s i))).hom ≫ (λ_ (P (s i))).inv) (by simp)
      rw [tensorHom_id, tensorHom_id (q i)] at h
      exact h
    · have h := threadStep_natural_strand (A := A i) (κ i ≫ q i ▷ P (s i)) (𝟙 (P₂ i))
        (𝟙 (S₂ i)) (p (s i)) (𝟙 (𝟙_ C)) (p (s i)) ((ρ_ (P (s i))).hom ≫ (λ_ (P (s i))).inv)
        ((ρ_ (P₂ (s i))).hom ≫ (λ_ (P₂ (s i))).inv) (by
          rw [id_tensorHom, Category.assoc, ← leftUnitor_inv_naturality,
            rightUnitor_naturality_assoc])
      rw [id_whiskerRight, id_whiskerRight, Category.id_comp, id_tensorHom_id, id_tensorHom_id,
        id_tensorHom, id_tensorHom, Category.assoc, ← tensorHom_def] at h
      exact h
  | succ n ih =>
    obtain ⟨T, hT₁, hT₂⟩ := ih (s i)
    refine ⟨threadStep (P := P₂ i) (A := A i) (κ i ≫ (q i ⊗ₘ p (s i))) T, ?_, ?_⟩
    · have h := threadStep_natural_strand (A := A i) (κ i) (p i) (q i) (p (s i))
        (listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s (s i) (n + 1)))
        (𝟙 (P (s^[n + 1] (s i)))) (thread (A := A) s κ (n + 1) (s i)) T (by
          rw [tensorHom_id]; exact hT₁)
      rw [tensorHom_id] at h
      exact h
    · have h := threadStep_natural_strand (A := A i) (κ i ≫ (q i ⊗ₘ p (s i))) (𝟙 (P₂ i))
        (𝟙 (S₂ i)) (𝟙 (P₂ (s i)))
        (𝟙 (listObj (fun j => (P₂ j ⊗ A j) ⊗ S₂ j) (List.iterate s (s i) (n + 1))))
        (p (s^[n + 1] (s i))) T
        (thread s (fun j => κ j ≫ (q j ⊗ₘ p (s j))) (n + 1) (s i)) (by
          rw [id_tensorHom, id_whiskerRight, Category.id_comp]; exact hT₂)
      rw [id_whiskerRight, id_whiskerRight, Category.id_comp, id_tensorHom_id, id_tensorHom_id,
        id_tensorHom, id_tensorHom_id, Category.comp_id] at h
      exact h

/-- A dressed vertex is natural in the strands between the legs, also when the strand that
closes the thread up changes its colour against the direction of the morphisms: the morphisms
on the strands are absorbed in the corner morphisms, and the two morphisms that close the
thread up are replaced by any two that are related to them by a morphism `r` between the
colours of the closing strand. -/
theorem dressWord_natural_strand_closing (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (p : ∀ i, P i ⟶ P₂ i)
    (q : ∀ i, S i ⟶ S₂ i) {n : ℕ} (hn : n ≠ 0) (i : ι) {Q Q₂ : C} (r : Q₂ ⟶ Q)
    (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) (cl' : 𝟙_ C ⟶ P₂ i ⊗ Q₂)
    (ev' : P₂ (s^[n] i) ⊗ Q₂ ⟶ 𝟙_ C) (hcl : cl ≫ p i ▷ Q = cl' ≫ P₂ i ◁ r)
    (hev : P (s^[n] i) ◁ r ≫ ev = p (s^[n] i) ▷ Q₂ ≫ ev')
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord s κ n i cl ev ψ ≫
        listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s i n) =
      dressWord s (fun j => κ j ≫ (q j ⊗ₘ p (s j))) n i cl' ev' ψ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  obtain ⟨T, hT₁, hT₂⟩ := exists_thread_factor (A := A) s κ p q m i
  have key₁ : ((ρ_ (P i)).inv ≫ P i ◁ ψ ≫ thread s κ (m + 1) i) ≫
      listMap (fun j => (p j ▷ A j) ⊗ₘ q j) (List.iterate s i (m + 1)) ▷ P (s^[m + 1] i) =
      p i ≫ (ρ_ (P₂ i)).inv ≫ P₂ i ◁ ψ ≫ T := by
    rw [Category.assoc, Category.assoc, hT₁, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc]
  have key₂ : ((ρ_ (P₂ i)).inv ≫ P₂ i ◁ ψ ≫ T) ≫
      listObj (fun j => (P₂ j ⊗ A j) ⊗ S₂ j) (List.iterate s i (m + 1)) ◁ p (s^[m + 1] i) =
      (ρ_ (P₂ i)).inv ≫ P₂ i ◁ ψ ≫ thread s (fun j => κ j ≫ (q j ⊗ₘ p (s j))) (m + 1) i := by
    rw [Category.assoc, Category.assoc, hT₂]
  dsimp only [dressWord]
  simp only [Category.assoc]
  rw [← rightUnitor_naturality, whisker_exchange_assoc, ← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc, key₁, comp_whiskerRight_assoc, reassoc_of% hcl,
    whisker_exchange_assoc, associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, hev,
    whiskerLeft_comp_assoc, ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    key₂]

/-- Threading depends only on the corner morphisms after the legs that are threaded. -/
theorem thread_congr {κ κ' : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)} (n : ℕ) (i : ι)
    (h : ∀ j ∈ List.iterate s i n, κ j = κ' j) :
    thread (A := A) s κ n i = thread s κ' n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change threadStep (κ i) (thread s κ n (s i)) = threadStep (κ' i) (thread s κ' n (s i))
    rw [h i (List.mem_cons_self ..), ih (s i) fun j hj => h j (List.mem_cons_of_mem _ hj)]

/-- A dressed vertex depends only on the corner morphisms after the legs of the vertex. -/
theorem dressWord_congr {κ κ' : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)} (n : ℕ) (i : ι)
    (h : ∀ j ∈ List.iterate s i n, κ j = κ' j) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q)
    (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord s κ n i cl ev ψ = dressWord s κ' n i cl ev ψ := by
  dsimp only [dressWord]
  rw [thread_congr s n i h]

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

/-- One step of threading is additive in the corner morphism. -/
theorem threadStep_sum_corner {T : Type*} (𝒯 : Finset T) {P A S P' W W' P'' : C}
    (κ : T → (𝟙_ C ⟶ S ⊗ P')) (t : P' ⊗ W ⟶ W' ⊗ P'') :
    threadStep (P := P) (A := A) (∑ x ∈ 𝒯, κ x) t = ∑ x ∈ 𝒯, threadStep (κ x) t := by
  dsimp only [threadStep, insertCorner]
  simp only [sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- One step of threading is additive in the threading of the remaining legs. -/
theorem threadStep_sum {T : Type*} (𝒯 : Finset T) {P A S P' W W' P'' : C}
    (κ : 𝟙_ C ⟶ S ⊗ P') (t : T → (P' ⊗ W ⟶ W' ⊗ P'')) :
    threadStep (P := P) (A := A) κ (∑ x ∈ 𝒯, t x) = ∑ x ∈ 𝒯, threadStep κ (t x) := by
  dsimp only [threadStep]
  simp only [whiskerLeft_sum, Preadditive.sum_comp, Preadditive.comp_sum]

/-- Threading is additive in the corner morphism after one leg, when the legs are distinct:
if the corner morphism after the leg `j₀` is a sum and the other corner morphisms are kept,
the thread is the sum of the threads. -/
theorem thread_sum_corner {T : Type*} (𝒯 : Finset T) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
    (κ' : T → ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (j₀ : ι) (h₀ : κ j₀ = ∑ x ∈ 𝒯, κ' x j₀)
    (h : ∀ x ∈ 𝒯, ∀ j, j ≠ j₀ → κ' x j = κ j) (n : ℕ) (i : ι)
    (hnd : (List.iterate s i n).Nodup) (hmem : j₀ ∈ List.iterate s i n) :
    thread (A := A) s κ n i = ∑ x ∈ 𝒯, thread s (κ' x) n i := by
  induction n generalizing i with
  | zero => exact absurd hmem List.not_mem_nil
  | succ n ih =>
    have hnd' : i ∉ List.iterate s (s i) n ∧ (List.iterate s (s i) n).Nodup :=
      List.nodup_cons.1 hnd
    change threadStep (κ i) (thread s κ n (s i)) =
      ∑ x ∈ 𝒯, threadStep (κ' x i) (thread s (κ' x) n (s i))
    by_cases hj : j₀ = i
    · subst hj
      rw [h₀, threadStep_sum_corner]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [thread_congr (A := A) s n (s j₀) fun j hj' =>
        h x hx j fun hjj => hnd'.1 (hjj ▸ hj')]
    · have hmem' : j₀ ∈ List.iterate s (s i) n := by
        rcases List.mem_cons.1 hmem with h' | h'
        · exact absurd h' hj
        · exact h'
      rw [ih (s i) hnd'.2 hmem', threadStep_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [h x hx i fun hij => hj hij.symm]

/-- A dressed vertex is additive in the corner morphism after one leg, when the legs are
distinct. -/
theorem dressWord_sum_corner {T : Type*} (𝒯 : Finset T) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
    (κ' : T → ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (j₀ : ι) (h₀ : κ j₀ = ∑ x ∈ 𝒯, κ' x j₀)
    (h : ∀ x ∈ 𝒯, ∀ j, j ≠ j₀ → κ' x j = κ j) (n : ℕ) (i : ι)
    (hnd : (List.iterate s i n).Nodup) (hmem : j₀ ∈ List.iterate s i n) {Q : C}
    (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    dressWord s κ n i cl ev ψ = ∑ x ∈ 𝒯, dressWord s (κ' x) n i cl ev ψ := by
  dsimp only [dressWord]
  rw [thread_sum_corner s 𝒯 κ κ' j₀ h₀ h n i hnd hmem]
  simp only [sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]

end Preadditive

end StringNet

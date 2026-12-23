import Canon.Lemmas.InfinityCat.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Special outer horns in the nerve of a preorder

In the nerve of a preorder an edge is an equivalence only if it goes both ways, and every outer horn
whose extreme edge is an equivalence has a filler.

## Main results

* `Published3.PreorderNerve.le_of_isIso_homMk`
* `Published3.PreorderNerve.exists_left_horn_extension`
* `Published3.PreorderNerve.exists_right_horn_extension`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace Published3.PreorderNerve

universe u

variable {P : Type u} [Preorder P]

/-- An edge of the nerve of a preorder whose class is invertible goes both ways. -/
theorem le_of_isIso_homMk {x y : (nerve P) _⦋0⦌} (e : Edge x y)
    (h : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated)) :
    nerveEquiv y ≤ nerveEquiv x := by
  let F : ((truncation 2).obj (nerve P)).HomotopyCategory ⥤ P :=
    Truncated.HomotopyCategory.lift (fun v ↦ nerveEquiv (C := P) v)
      (fun {_ _} e ↦ nerve.homEquiv (Edge.ofTruncated e))
      (fun _ ↦ Subsingleton.elim _ _) (fun _ ↦ Subsingleton.elim _ _)
  exact leOfHom (F.map (inv (Truncated.HomotopyCategory.homMk e.toTruncated)))

/-- The vertices of a horn in the nerve of a preorder are monotone along its edges. -/
lemma le_of_card_le (n : ℕ) (i : Fin (n + 3)) (σ : (Λ[n + 2, i] : SSet.{u}) ⟶ nerve P)
    (a b : Fin (n + 3)) (hab : a ≤ b) (H : Finset.card {i, a, b} ≤ n + 2) :
    nerveEquiv (σ.app _ (hornVertex n i a)) ≤ nerveEquiv (σ.app _ (hornVertex n i b)) := by
  obtain ⟨e, he₁, he₀⟩ := exists_horn_edge n i a b hab H
  rw [← he₁, ← he₀]
  exact nerve_le_of_edge σ e

/-- The face at the end points of an edge of a horn. -/
lemma δ_horn_edge (n : ℕ) (i a b : Fin (n + 3)) (hab : a ≤ b)
    (H : Finset.card {i, a, b} ≤ n + 2) :
    (Λ[n + 2, i] : SSet.{u}).δ 1 (horn.edge (n + 2) i a b hab H) = hornVertex n i a ∧
      (Λ[n + 2, i] : SSet.{u}).δ 0 (horn.edge (n + 2) i a b hab H) = hornVertex n i b := by
  constructor <;> refine Subtype.ext (stdSimplex.ext _ _ fun j ↦ ?_) <;> fin_cases j <;> rfl

/-- The nerve of a preorder fills special left horns. -/
theorem exists_left_horn_extension (n : ℕ) (f : (Λ[n + 2, 0] : SSet.{u}) ⟶ nerve P)
    (hf : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (f.app _
      (horn.edge (n + 2) 0 0 1 (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (Nat.le_add_left 2 n))))).toTruncated)) :
    ∃ g : Δ[n + 2] ⟶ nerve P, Λ[n + 2, 0].ι ≫ g = f := by
  have h10 : nerveEquiv (f.app _ (hornVertex n 0 1)) ≤
      nerveEquiv (f.app _ (hornVertex n 0 0)) := by
    have := le_of_isIso_homMk _ hf
    have hn : ∀ (k : Fin 2) e, (nerve P).δ k (f.app (op ⦋1⦌) e) =
        f.app (op ⦋0⦌) ((Λ[n + 2, (0 : Fin (n + 3))] : SSet.{u}).δ k e) :=
      fun k e ↦ (NatTrans.naturality_apply f _ e).symm
    rw [hn, hn] at this
    exact (congrArg (fun v ↦ nerveEquiv (f.app (op ⦋0⦌) v))
        (δ_horn_edge n 0 0 1 (Fin.zero_le _) _).2).symm.le.trans
      (this.trans (congrArg (fun v ↦ nerveEquiv (f.app (op ⦋0⦌) v))
        (δ_horn_edge n 0 0 1 (Fin.zero_le _) _).1).le)
  obtain ⟨g, hg⟩ := exists_horn_extension_nerve n 0 f fun a b hab ↦ by
    have h0 : ∀ c, nerveEquiv (f.app _ (hornVertex n 0 0)) ≤
        nerveEquiv (f.app _ (hornVertex n 0 c)) := fun c ↦
      le_of_card_le n 0 f 0 c (Fin.zero_le _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
        exact Finset.card_le_two.trans (by omega))
    obtain _ | n := n
    · have cases : ∀ a b : Fin (0 + 3), a ≤ b →
          a = b ∨ a = 0 ∨ (a = 1 ∧ b = 2) := by decide
      obtain rfl | rfl | ⟨rfl, rfl⟩ := cases a b hab
      · exact le_rfl
      · exact h0 b
      · exact h10.trans (h0 2)
    · exact le_of_card_le _ 0 f a b hab (Finset.card_le_three.trans (by omega))
  exact ⟨g, hg⟩

/-- The nerve of a preorder fills special right horns. -/
theorem exists_right_horn_extension (n : ℕ)
    (f : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) ⟶ nerve P)
    (hf : IsIso (Truncated.HomotopyCategory.homMk (Edge.mk' (f.app _
      (horn.edge (n + 2) (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
        (Fin.le_last _) (by
          rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
          exact Finset.card_le_two.trans (Nat.le_add_left 2 n))))).toTruncated)) :
    ∃ g : Δ[n + 2] ⟶ nerve P, Λ[n + 2, Fin.last (n + 2)].ι ≫ g = f := by
  have hl : nerveEquiv (f.app _ (hornVertex n (Fin.last (n + 2)) (Fin.last (n + 2)))) ≤
      nerveEquiv (f.app _ (hornVertex n (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc)) := by
    have := le_of_isIso_homMk _ hf
    have hn : ∀ (k : Fin 2) e, (nerve P).δ k (f.app (op ⦋1⦌) e) =
        f.app (op ⦋0⦌) ((Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).δ k e) :=
      fun k e ↦ (NatTrans.naturality_apply f _ e).symm
    rw [hn, hn] at this
    exact (congrArg (fun v ↦ nerveEquiv (f.app (op ⦋0⦌) v))
        (δ_horn_edge n (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
          (Fin.le_last _) _).2).symm.le.trans
      (this.trans (congrArg (fun v ↦ nerveEquiv (f.app (op ⦋0⦌) v))
        (δ_horn_edge n (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc (Fin.last (n + 2))
          (Fin.le_last _) _).1).le)
  obtain ⟨g, hg⟩ := exists_horn_extension_nerve n (Fin.last (n + 2)) f fun a b hab ↦ by
    have h0 : ∀ c, nerveEquiv (f.app _ (hornVertex n (Fin.last (n + 2)) c)) ≤
        nerveEquiv (f.app _ (hornVertex n (Fin.last (n + 2)) (Fin.last (n + 2)))) := fun c ↦
      le_of_card_le n (Fin.last (n + 2)) f c (Fin.last (n + 2)) (Fin.le_last _) (by
        rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
        exact Finset.card_le_two.trans (by omega))
    obtain _ | n := n
    · have cases : ∀ a b : Fin (0 + 3), a ≤ b →
          a = b ∨ b = Fin.last (0 + 2) ∨ (a = 0 ∧ b = (Fin.last (0 + 1)).castSucc) := by decide
      obtain rfl | rfl | ⟨rfl, rfl⟩ := cases a b hab
      · exact le_rfl
      · exact h0 a
      · exact (h0 0).trans hl
    · exact le_of_card_le _ (Fin.last _) f a b hab (Finset.card_le_three.trans (by omega))
  exact ⟨g, hg⟩

end Published3.PreorderNerve

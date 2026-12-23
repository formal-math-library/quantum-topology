import Canon.Other.Proofs.Category.IndFusion
import Canon.Other.Proofs.Lemmas.Category.Rigidity.DualOfZigzag
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Compact
import Canon.Other.Proofs.Lemmas.Category.Split.Rigid

/-!
# Duals of compact objects from duals of summands

In a monoidal category that is the ind-completion of a finite semisimple category, all compact
objects have duals as soon as each simple object is a direct summand of an object with both duals.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 5.
-/

open CategoryTheory Limits MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [IsIndFiniteSemisimple k C]

include k in
/-- If each simple object is a direct summand of an object with both duals, then every compact
object has both duals. -/
theorem IsIndFiniteSemisimple.hasDuals_of_retracts
    (h : ∀ S : C, Simple S → ∃ A : C, Nonempty (Retract S A) ∧ Nonempty (HasLeftDual A) ∧
      Nonempty (HasRightDual A))
    (X : C) (hX : IsFinitelyPresentable.{v} X) :
    Nonempty (HasLeftDual X) ∧ Nonempty (HasRightDual X) := by
  classical
  have := hasCoproducts (k := k) (M := C)
  have := Abelian.hasFiniteBiproducts (C := C)
  obtain ⟨ι, _, f, c, hf, ⟨hc⟩, ⟨a⟩⟩ := (isFinitelyPresentable_iff_exists_cofan k X).1 hX
  have := Fintype.ofFinite ι
  let σ := Fintype.equivFin ι
  let g : Fin (Fintype.card ι) → C := fun n ↦ f (σ.symm n)
  have hr : ∀ n, ∃ Z : C, Nonempty (ExactPairing (g n) Z) := fun n ↦ by
    obtain ⟨A, ⟨r⟩, -, ⟨d⟩⟩ := h _ (hf (σ.symm n))
    exact exists_exactPairing_of_retract (B := Aᘁ) r
  have hl : ∀ n, ∃ Z : C, Nonempty (ExactPairing Z (g n)) := fun n ↦ by
    obtain ⟨A, ⟨r⟩, ⟨d⟩, -⟩ := h _ (hf (σ.symm n))
    exact exists_exactPairing_of_retract' (B := (ᘁA)) r
  choose R hR using hr
  choose L hL using hl
  let p : ∀ n, X ⟶ g n := fun n ↦ a.inv ≫ cofanProj hc (σ.symm n)
  let q : ∀ n, g n ⟶ X := fun n ↦ c.inj (σ.symm n) ≫ a.hom
  have hne : ∀ i j, i ≠ j → q i ≫ p j = 0 := fun i j hij ↦ by
    simp [p, q, inj_cofanProj_ne hc fun e ↦ hij (σ.symm.injective e)]
  have hself : ∀ i, q i ≫ p i = 𝟙 (g i) := fun i ↦ by simp [p, q, g]
  have htot : ∑ n, p n ≫ q n = 𝟙 X := by
    rw [← cancel_epi a.hom, Category.comp_id, Preadditive.comp_sum]
    refine Cofan.IsColimit.hom_ext hc _ _ fun j ↦ ?_
    obtain ⟨m, rfl⟩ := σ.symm.surjective j
    rw [Preadditive.comp_sum, Finset.sum_eq_single m]
    · simp [p, q]
    · intro n _ hn
      simp [p, inj_cofanProj_ne_assoc hc fun e ↦ hn (σ.symm.injective e).symm]
    · simp
  constructor
  · let _ := fun i ↦ (hL i).some
    obtain ⟨d⟩ := nonempty_exactPairing_of_decomposition (X := ⨁ L) (Y := X) (S := L) (T := g)
      (biproduct.π _) (biproduct.ι _) p q biproduct.total htot
      (fun i j hij ↦ ⟨biproduct.ι_π_ne _ hij, hne i j hij⟩)
      fun i ↦ ⟨biproduct.ι_π_self _ i, hself i⟩
    exact ⟨{ leftDual := ⨁ L, exact := d }⟩
  · let _ := fun i ↦ (hR i).some
    obtain ⟨d⟩ := nonempty_exactPairing_of_decomposition (X := X) (Y := ⨁ R) (S := g) (T := R)
      p q (biproduct.π _) (biproduct.ι _) htot biproduct.total
      (fun i j hij ↦ ⟨hne i j hij, biproduct.ι_π_ne _ hij⟩)
      fun i ↦ ⟨hself i, biproduct.ι_π_self _ i⟩
    exact ⟨{ rightDual := ⨁ R, exact := d }⟩

end Canon

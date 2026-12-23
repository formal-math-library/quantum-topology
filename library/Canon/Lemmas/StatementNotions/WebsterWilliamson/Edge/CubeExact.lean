import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.CubeCone
import Mathlib.Algebra.Homology.Refinements
import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Exactness of the complex of a cube

If the edges of a cube that add the first element are surjective, then the complex of the cube has
the cohomology of the complex of their kernels.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.exactAt_cubeComplex_of_shortExact`
-/

universe v u

open CategoryTheory Limits

noncomputable section

namespace StatementNotions.WebsterWilliamson.Edge

variable {A : Type u} [Category.{v} A] [Abelian A] [HasFiniteBiproducts A] {m : ℕ}

theorem exactAt_cubeComplex_iff (G : Finset (Fin m) ⥤ A) (c : ℤ) :
    (cubeComplex.obj G).ExactAt (c + 1) ↔
      ∀ ⦃E : A⦄ (x : E ⟶ ⨁ fun T : Layer m (c + 1) ↦ G.obj T.1), x ≫ cubeD G _ (c + 1 + 1) = 0 →
        ∃ (E' : A) (π : E' ⟶ E) (_ : Epi π) (y : E' ⟶ ⨁ fun T : Layer m c ↦ G.obj T.1),
          π ≫ x = y ≫ cubeD G c (c + 1) :=
  HomologicalComplex.exactAt_iff_exact_up_to_refinements _ _ _ _ (by simp) (by simp)

/-- If the edges of a cube that add the first element are surjective and the complex of their
kernels is exact in some degree, then so is the complex of the cube. -/
theorem exactAt_cubeComplex_of_shortExact {G : Finset (Fin (m + 1)) ⥤ A} {N : Finset (Fin m) ⥤ A}
    (i : N ⟶ lower ⋙ G) (w : i ≫ Functor.whiskerRight lowerToUpper G = 0)
    (h : ∀ T, (ShortComplex.mk (i.app T) _ congr(($w).app T)).ShortExact)
    {c : ℤ} (hN : (cubeComplex.obj N).ExactAt c) : (cubeComplex.obj G).ExactAt c := by
  obtain ⟨c, rfl⟩ : ∃ c', c' + 1 = c := ⟨c - 1, sub_add_cancel c 1⟩
  rw [exactAt_cubeComplex_iff] at hN ⊢
  intro E x hx
  let r := Functor.whiskerRight lowerToUpper G
  let q (c : ℤ) := biproduct.map fun T : Layer m c ↦ r.app T.1
  let j (c : ℤ) := biproduct.map fun T : Layer m c ↦ i.app T.1
  have hr (T : Finset (Fin m)) : Epi (r.app T) := (h T).epi_g
  have hi (T : Finset (Fin m)) : Mono (i.app T) := (h T).mono_f
  have hjd (c : ℤ) : cubeD N c (c + 1) ≫ j (c + 1) = j c ≫ cubeD (lower ⋙ G) c (c + 1) :=
    ((cubeComplex.map i).comm' c (c + 1) rfl).symm
  have hd (c : ℤ) : fromLower G c ≫ cubeD G c (c + 1) =
    cubeD (lower ⋙ G) c (c + 1) ≫ fromLower G (c + 1) + q c ≫ fromUpper G c := fromLower_cubeD G c
  have hj : j c ≫ q c = 0 := biproduct.hom_ext' _ _ fun T ↦ by
    simp only [j, q, biproduct.ι_map_assoc, biproduct.ι_map, comp_zero]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) congr(($w).app T.1)).trans zero_comp)
  obtain ⟨E₁, π₁, hπ₁, y, hy⟩ := surjective_up_to_refinements_of_epi (q c) (x ≫ toUpper G c)
  let z' := π₁ ≫ x - y ≫ fromLower G c ≫ cubeD G c (c + 1)
  let z := z' ≫ toLower G (c + 1)
  have hz : z ≫ fromLower G (c + 1) = z' := by
    have h₁ : z' ≫ toUpper G c = 0 := by
      simp [z', hd, hy, fromLower_toUpper, fromUpper_toUpper]
    have h₂ := congrArg (z' ≫ ·) (toLower_fromLower_add G c)
    rw [Preadditive.comp_add, ← Category.assoc, ← Category.assoc, h₁, zero_comp, add_zero,
      Category.comp_id] at h₂
    exact h₂
  have hz' : z ≫ cubeD (lower ⋙ G) (c + 1) (c + 1 + 1) ≫ fromLower G (c + 1 + 1) +
      z ≫ q (c + 1) ≫ fromUpper G (c + 1) = 0 := by
    rw [← Preadditive.comp_add, ← hd, ← Category.assoc, hz, Preadditive.sub_comp]
    simp [hx, cubeD_comp_cubeD]
  have hzq (T : Layer m (c + 1)) : (z ≫ biproduct.π _ T) ≫ r.app T.1 = 0 := by
    have : z ≫ q (c + 1) = 0 := by
      simpa [fromLower_toUpper, fromUpper_toUpper] using congrArg (· ≫ toUpper G (c + 1)) hz'
    rw [Category.assoc, ← biproduct.map_π (fun T : Layer m (c + 1) ↦ r.app T.1), ← Category.assoc,
      this, zero_comp]
  have hzd : z ≫ cubeD (lower ⋙ G) (c + 1) (c + 1 + 1) = 0 := by
    simpa [fromLower_toLower, fromUpper_toLower] using congrArg (· ≫ toLower G (c + 1 + 1)) hz'
  let n : E₁ ⟶ ⨁ fun T : Layer m (c + 1) ↦ N.obj T.1 :=
    biproduct.lift fun T ↦ (h T.1).exact.lift _ (hzq T)
  have hn : n ≫ j (c + 1) = z := biproduct.hom_ext _ _ fun T ↦ by
    rw [Category.assoc, biproduct.map_π, biproduct.lift_π_assoc]
    exact (h T.1).exact.lift_f _ (hzq T)
  obtain ⟨E₂, π₂, hπ₂, n', hn'⟩ := hN n ((cancel_mono (j (c + 1 + 1))).1 (by
    rw [Category.assoc, hjd, ← Category.assoc, hn, hzd, zero_comp]))
  refine ⟨E₂, π₂ ≫ π₁, inferInstance, (π₂ ≫ y + n' ≫ j c) ≫ fromLower G c, ?_⟩
  have h₂ : n' ≫ j c ≫ fromLower G c ≫ cubeD G c (c + 1) = π₂ ≫ z' := by
    rw [hd, Preadditive.comp_add, ← Category.assoc, ← Category.assoc, ← hjd, hj, ← hz, ← hn]
    simp [reassoc_of% hn']
  simp [h₂, z']

end StatementNotions.WebsterWilliamson.Edge

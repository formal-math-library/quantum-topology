import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidAtlas

/-!
# Irreducible charts of the quotient stack of a closed braid

## Main results

* `WebsterWilliamson.braidStack.exists_isDomain_chart`: an irreducible chart that meets the open
  cells of all crossings and their complements.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson.braidStack

open QuotientStack

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k F : Type) [Field k] [Field F] [Algebra k F]

/-- The entries of the identity matrices. -/
def identityEntries (i : Place w) : F := (1 : Matrix (Fin n) (Fin n) F) i.1.2.1 i.1.2.2

theorem isUnit_eval_determinant :
    IsUnit (MvPolynomial.eval (identityEntries w F) (determinant w F)) := by
  refine (isUnit_map_determinant _).2 fun a ↦ ?_
  have h : blockMatrix (identityEntries w F) a = 1 := blockMatrix_entries (fun _ ↦ 1) a
  simp [h]

theorem determinant_ne_zero : determinant w F ≠ 0 := fun h ↦ by
  have := isUnit_eval_determinant w F
  simp [h] at this

instance : IsDomain (CoordinateRing w F) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (determinant_ne_zero w F))

variable [Algebra.IsAlgebraic k F] [PerfectField k]

/-- The universal point over an algebraic extension is smooth. -/
theorem isSmooth_universalPoint : IsSmooth (S := braidStack w k) (universalPoint w F) := by
  intro B _ _ I hI y f g h
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  obtain ⟨e, he⟩ := Algebra.FormallySmooth.comp_surjective k F I hI
    (f.comp (IsScalarTower.toAlgHom k F (CoordinateRing w F)))
  let : Algebra F B := e.toRingHom.toAlgebra
  let f₁ : CoordinateRing w F →ₐ[F] B ⧸ I := ⟨f.toRingHom, fun c ↦ congr($he c).symm⟩
  obtain ⟨f', g', h₁, h₂, h₃⟩ := (isAtlas_universalPoint w F).1 B I hI y f₁ g h
  refine ⟨⟨f'.toRingHom, fun c ↦ ?_⟩, g', AlgHom.ext fun x ↦ congr($h₁ x), h₂, h₃⟩
  rw [IsScalarTower.algebraMap_apply k F (CoordinateRing w F)]
  exact (f'.commutes _).trans (e.commutes c)

/-- An irreducible chart of the quotient stack of a closed braid that meets the open cells of all
crossings and their complements. -/
theorem exists_isDomain_chart (m : ℕ) : ∃ p : Chart (braidStack w k) F, IsDomain p.ring ∧
    p.level = m ∧ ∀ a, entry a p.point ≠ 0 ∧ ¬ IsUnit (entry a p.point) := by
  refine ⟨.mk (CoordinateRing w F) (universalPoint w F) (isSmooth_universalPoint w k F) m,
    inferInstanceAs (IsDomain (CoordinateRing w F)), rfl, fun a ↦ ?_⟩
  have h : levelBlocks w a.castSucc (Soergel.hi n (w.get a).1) =
      levelBlocks w a.castSucc (Soergel.lo n (w.get a).1) := by
    simp [levelBlocks, letterBlocks]
  let i : Place w := ⟨(a.castSucc, Soergel.hi n (w.get a).1, Soergel.lo n (w.get a).1), h⟩
  have hi : entry a (universalPoint w F) = coordinate F i := dif_pos h
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h₁ : (MvPolynomial.X i : MvPolynomial (Place w) F) = 0 := by
      refine IsLocalization.injective (CoordinateRing w F) (M := Submonoid.powers (determinant w F))
        (powers_le_nonZeroDivisors_of_noZeroDivisors (determinant_ne_zero w F)) ?_
      exact (hi.symm.trans h).trans (map_zero _).symm
    exact MvPolynomial.X_ne_zero i h₁
  · obtain ⟨f, hf⟩ := (existsUnique_mapPoint (k := F) (w := w) (B := F) (fun _ ↦ 1)).exists
    have h₁ := (mapPoint_universalPoint f _).1 hf i
    have h₂ : f (coordinate F i) = 0 := h₁.trans (one_apply_ne (by
      simp [i, Soergel.hi, Soergel.lo]))
    exact (h.map f).ne_zero ((congrArg f hi).trans h₂)

end WebsterWilliamson.braidStack

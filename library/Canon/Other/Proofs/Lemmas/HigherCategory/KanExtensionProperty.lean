import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# Extension of maps into Kan complexes

Every map into a Kan complex extends along a monomorphism of simplicial sets which is a weak
equivalence, in the sense of bijections on homotopy classes of maps into Kan complexes.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial HomotopicalAlgebra
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {E B : SSet.{u}}

/-- A fibration lifts an edge of the base with a given lift of one of its ends. -/
theorem exists_lift_edge (p : E ⟶ B) [Fibration p] (x : E _⦋0⦌) (i : Fin 2)
    (b : B _⦋1⦌) (hb : B.δ i b = p.app _ x) : ∃ y : E _⦋1⦌, E.δ i y = x ∧ p.app _ y = b := by
  obtain ⟨j, hij, huniq⟩ : ∃ j : Fin 2, j ≠ i ∧ ∀ k : Fin 2, k ≠ j → k = i := by
    fin_cases i <;> [exact ⟨1, by decide, by decide⟩; exact ⟨0, by decide, by decide⟩]
  let f : ∀ (k : Fin 2) (_ : k ≠ j), (Δ[0] : SSet.{u}) ⟶ E := fun _ _ ↦ SSet.yonedaEquiv.symm x
  have hf : SSet.horn.IsCompatible f := by trivial
  have : HasLiftingProperty (Λ[1, j] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι p :=
    SSet.anodyneExtensions.horn_ι j p ((HomotopicalAlgebra.fibration_iff p).1 inferInstance)
  have sq : CommSq hf.desc (Λ[1, j] : SSet.Subcomplex (Δ[1] : SSet.{u})).ι p
      (SSet.yonedaEquiv.symm b) := ⟨SSet.horn.hom_ext' fun k hk ↦ SSet.yonedaEquiv.injective (by
    obtain rfl := huniq k hk
    rw [SSet.horn.IsCompatible.ι_desc_assoc, SSet.horn.ι_ι_assoc,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply, hb])⟩
  refine ⟨SSet.yonedaEquiv sq.lift, ?_, by rw [← SSet.yonedaEquiv_comp, sq.fac_right,
    Equiv.apply_symm_apply]⟩
  rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← SSet.horn.ι_ι j i hij.symm, Category.assoc,
    sq.fac_left, SSet.horn.IsCompatible.ι_desc, Equiv.apply_symm_apply]

/-- A map to a Kan complex extends along a monomorphism which is a weak equivalence: it is
homotopic to a restriction, and restriction is a fibration. -/
theorem exists_extension_of_isWeakEquivalence {A B Z : SSet.{u}} (i : A ⟶ B) [Mono i]
    (hi : IsWeakEquivalence i) [SSet.KanComplex Z] (u : A ⟶ Z) : ∃ v : B ⟶ Z, i ≫ v = u := by
  let p := (MonoidalClosed.pre i).app Z
  have key : ∀ y y' : ((ihom A).obj Z) _⦋0⦌, SSet.π₀.mk y = SSet.π₀.mk y' →
      ((∃ x, p.app _ x = y) ↔ ∃ x, p.app _ x = y') := fun y y' h ↦ by
    rw [SSet.π₀.mk_eq_mk_iff] at h
    induction h with
    | rel a b e =>
      obtain ⟨e⟩ := e
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨z, -, hz⟩ := exists_lift_edge p x 1 e.edge (e.src_eq.trans hx.symm)
        exact ⟨_, (SSet.δ_naturality_apply p 0 z).trans (hz ▸ e.tgt_eq)⟩
      · rintro ⟨x, hx⟩
        obtain ⟨z, -, hz⟩ := exists_lift_edge p x 0 e.edge (e.tgt_eq.trans hx.symm)
        exact ⟨_, (SSet.δ_naturality_apply p 1 z).trans (hz ▸ e.src_eq)⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  obtain ⟨c, hc⟩ := (hi Z inferInstance).2 (.mk (ihomVertex u))
  obtain ⟨x, rfl⟩ := c.mk_surjective
  rw [SSet.mapπ₀_mk] at hc
  obtain ⟨x', hx'⟩ := (key _ _ hc).1 ⟨x, rfl⟩
  obtain ⟨v, rfl⟩ := ihomVertex_surjective x'
  refine ⟨v, ?_⟩
  rw [pre_app_ihomVertex] at hx'
  have := congrArg (fun t ↦ uncurry (SSet.yonedaEquiv.symm t)) hx'
  simp only [ihomVertex, Equiv.symm_apply_apply, uncurry_curry] at this
  have e := congrArg
    (CartesianMonoidalCategory.lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A) ≫ ·) this
  simpa using e
end Canon

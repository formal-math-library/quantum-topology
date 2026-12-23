import Canon.Lemmas.SSet.KanLifting
import Canon.Lemmas.StableMappingClass.RationalLoop.FreeChains

/-!
# The homotopy extension property

Maps into a Kan complex that are homotopic on a subobject can be corrected by a homotopy to agree
there.

## Main results

* `StableMappingClass.RationalLoop.exists_extension_homotopic`: the homotopy extension property.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra SSet.KanHomotopy

noncomputable section

namespace StableMappingClass.RationalLoop

/-- Homotopic maps into a Kan complex are related by a single homotopy. -/
theorem Homotopic.nonempty {X W : SSet.{0}} [SSet.KanComplex W] {f g : X ⟶ W}
    (h : Homotopic f g) : Nonempty (SSet.Homotopy f g) := by
  induction h with
  | rel a b hab => exact hab
  | refl a => exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
  | symm _ _ _ ih => exact homotopy_symm ih
  | trans _ _ _ _ _ ih ih' => exact homotopy_trans ih ih'

open SSet.modelCategoryQuillen in
/-- A Kan fibration lifts an edge with a given source. -/
theorem exists_edge_over {E B : SSet.{0}} (ρ : E ⟶ B) [Fibration ρ] (x : E _⦋0⦌) {y : B _⦋0⦌}
    (e : SSet.Edge (ρ.app _ x) y) :
    ∃ x' : E _⦋0⦌, Nonempty (SSet.Edge x x') ∧ ρ.app _ x' = y := by
  have hl : HasLiftingProperty (Λ[1, 0] : (Δ[1] : SSet).Subcomplex).ι ρ :=
    SSet.anodyneExtensions.horn_ι (n := 1) 0 ρ (by
      rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have face : ∀ (j : Fin 2) (hj : j ≠ 0), SSet.horn.ι (0 : Fin 2) j hj ≫
      (Λ[1, 0] : (Δ[1] : SSet).Subcomplex).ι = SSet.stdSimplex.δ 1 := fun j hj => by
    rw [SSet.horn.ι_ι, show j = 1 from Fin.eq_one_of_ne_zero j hj]
  have sq : CommSq ((Λ[1, 0] : (Δ[1] : SSet).Subcomplex).ι ≫ SSet.const x)
      (Λ[1, 0] : (Δ[1] : SSet).Subcomplex).ι ρ (SSet.yonedaEquiv.symm e.edge) := ⟨by
    apply SSet.horn.hom_ext
    intro j hj
    rw [← SSet.horn.yonedaEquiv_ι, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp,
      Category.assoc, reassoc_of% (face j hj), reassoc_of% (face j hj),
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.src_eq, SSet.const_comp,
      SSet.comp_const, SSet.yonedaEquiv_const]⟩
  refine ⟨SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ sq.lift),
    ⟨SSet.Edge.mk (SSet.yonedaEquiv sq.lift) ?_ ?_⟩, ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp]
    have h := congrArg (fun φ => SSet.horn.ι (0 : Fin 2) 1 (by decide) ≫ φ) sq.fac_left
    simp only [reassoc_of% (face 1 (by decide)), SSet.comp_const] at h
    exact (congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const x)
  · exact (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm
  · rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.fac_right,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply, e.tgt_eq]

/-- The homotopy extension property: maps into a Kan complex homotopic on a subobject can be made
equal there. -/
theorem exists_extension_homotopic {A B W : SSet.{0}} [SSet.KanComplex W] (i : A ⟶ B) [Mono i]
    (h : B ⟶ W) {a : A ⟶ W} (H : Homotopic (i ≫ h) a) :
    ∃ h' : B ⟶ W, i ≫ h' = a ∧ Homotopic h h' := by
  obtain ⟨H⟩ := H.nonempty
  obtain ⟨w, ⟨e⟩, hw⟩ := exists_edge_over ((MonoidalClosed.pre i).app W) (funVertex h)
    (y := funVertex a) (by rw [pre_app_funVertex]; exact homotopyEdge H)
  obtain ⟨l, rfl⟩ := funVertex_surjective w
  exact ⟨l, funVertex_injective (by rw [← pre_app_funVertex]; exact hw),
    Relation.EqvGen.rel _ _ ⟨homotopyOfFunEdge e⟩⟩

end StableMappingClass.RationalLoop

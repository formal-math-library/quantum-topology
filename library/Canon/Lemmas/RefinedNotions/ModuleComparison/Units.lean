import Canon.Lemmas.InfinityCat.SpanDiagram.LevelPoints
import Canon.Lemmas.InfinityCat.TrivialAlgebraMap

/-!
# The units of a family of symmetric monoidal infinity-categories

The units of the members of a coCartesian family of symmetric monoidal infinity-categories form one
section, which sends all edges of the base to coCartesian edges.

## Main results

* `RefinedNotions.exists_units`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace RefinedNotions

variable {X S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}}

/-- Edges into empty tuples are coCartesian. -/
theorem isCoCartesianEdge_of_snd_eq_zero (hp : IsCoCartesianFamily p) (e : X _⦋1⦌)
    (he : (p.app _ (X.δ 0 e)).2 = NFin.pt 0) : IsCoCartesianEdge p e :=
  have := quasicategory_tensor_NFin S
  hp.1.isCoCartesianEdge_of_final_target e fun x hx =>
    hp.isFinalOver_zero (p.app _ (X.δ 0 e)).1 x (hx.trans (Prod.ext rfl he))

/-- **The units of the members form a coCartesian section.** -/
theorem exists_units (hp : IsCoCartesianFamily p) :
    ∃ U : S ⊗ NFin.{u} ⟶ X, U ≫ p = 𝟙 _ ∧ ∀ e, IsCoCartesianEdge p (U.app (op ⦋1⦌) e) := by
  have := quasicategory_tensor_NFin S
  have := hp.1.1
  choose z hz using fun s : S _⦋0⦌ => hp.exists_vertex_zero s
  obtain ⟨Z, -, hZ⟩ := IsFinalOver.exists_extension_vertices (π := p) z
    (lift (𝟙 S) (SSet.const (NFin.pt 0))) (fun s => (hz s).trans (Prod.ext rfl rfl))
    fun n s _ => hp.isFinalOver_zero _ _ (hz _)
  let v : (S ⊗ NFin.{u}) ⊗ Δ[1] ⟶ S ⊗ NFin.{u} :=
    lift (fst _ _ ≫ fst _ _) (snd _ _ ▷ Δ[1] ≫ initialContraction isInitialZero)
  have hv₀ : (fst _ _ ≫ Z) ≫ p = ι₀ ≫ v := by
    rw [Category.assoc, hZ]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [v]
    · simp only [v, Category.assoc, lift_snd]
      exact ((comp_const _ _).trans (comp_const _ _).symm).trans
        ((congrArg (snd S NFin.{u} ≫ ·) (ι₀_initialContraction isInitialZero)).symm.trans
          (ι₀_comp_assoc (snd S NFin.{u}) (initialContraction isInitialZero)).symm)
  obtain ⟨G, -, hG₀, hG, hGc⟩ := exists_coCartesian_homotopy_extension (p := p)
    (⊥ : (S ⊗ NFin.{u}).Subcomplex) (fst _ _ ≫ Subcomplex.isInitialBot.to X) (fst _ _ ≫ Z) v
    (by ext _ y; exact y.2.elim)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun y => y.1.2.elim) hv₀
    (fun k => k.2.elim) fun b _ =>
      hp.1.2 _ _ ((δ_one_component v b).trans
        (congrArg (fun φ : S ⊗ NFin.{u} ⟶ S ⊗ NFin.{u} => φ.app _ b) hv₀.symm))
  refine ⟨ι₁ ≫ G, ?_, fun e => isCoCartesianEdge_app_end hp.1.1 G e ?_ hGc⟩
  · rw [Category.assoc, hG]
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp [v]
    · simp only [v, Category.assoc, lift_snd]
      exact (ι₁_comp_assoc (snd S NFin.{u}) (initialContraction isInitialZero)).trans
        (congrArg (snd S NFin.{u} ≫ ·) (ι₁_initialContraction isInitialZero))
  · rw [hG₀]
    refine isCoCartesianEdge_of_snd_eq_zero hp _ ?_
    rw [← δ_naturality_apply]
    exact congrArg (fun φ => (φ.app (op ⦋0⦌) (S.δ 0 e.1)).2) hZ

end RefinedNotions

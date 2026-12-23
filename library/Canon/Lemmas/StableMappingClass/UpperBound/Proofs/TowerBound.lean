import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.TowerEdges
import Canon.Lemmas.StableMappingClass.UpperBound.GroupSide
import Canon.Lemmas.StableMappingClass.UpperBound.Proofs.Assembly

/-!
# The bound for a group seen in a stage of a tower

If the vertices of a bisimplicial set are reached by a tower, its diagonal is connected.  A space
with the homology of the classifying space of a group that lies in a stage over a vertex, injective
in homology into all later stages, bounds the cohomology of the group.

## Main results

* `StableMappingClass.UpperBound.subsingleton_π₀_diag`
* `StableMappingClass.UpperBound.rank_groupCohomology_le_of_stage`
-/

open CategoryTheory Simplicial Opposite
open SSet (baseChange.complex)
open HigherCat CobordismProgram CobordismProgram.Descent CobordismProgram.Bisimplicial
  StableMappingClass.GroupCompletion StableMappingClass.RationalLoop

noncomputable section

namespace StableMappingClass.UpperBound

variable {Z : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (T : Tower Z) (hZ : HasExtensions Z)

/-- **A bisimplicial set whose vertices reach a tower has connected diagonal.** -/
theorem subsingleton_π₀_diag
    (h : Function.Surjective (((T.forget hZ).app (op ⦋0⦌)).app (op ⦋0⦌))) :
    Subsingleton (SSet.π₀ (diag.obj Z)) := by
  have hpt : Subsingleton (SSet.π₀ (Δ[0] : SSet.{0})) := subsingleton_π₀_stdSimplex_zero
  have hW : Subsingleton (SSet.π₀ (diag.obj (T.total hZ))) :=
    (T.isWeakEquivalence_diag_total hZ).bijective_mapπ₀.1.subsingleton
  refine ⟨fun a b => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨v', rfl⟩ := h v
  obtain ⟨w', rfl⟩ := h w
  exact congrArg (SSet.mapπ₀ (diag.map (T.forget hZ)))
    (hW.elim (SSet.π₀.mk v') (SSet.π₀.mk w'))

/-- **The bound for a group seen in a stage.** -/
theorem rank_groupCohomology_le_of_stage {E : SequentialSpectrum.{0}}
    (hbase : ∀ (n : ℕ) (σ : Δ[n] ⟶ Z.obj (op ⦋0⦌)) (v : Fin (n + 1)), IsHomologyIso ℚ
      (reindex (a := σ) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : Δ[0] ⟶ Δ[n]) rfl
        ((T.forget hZ).app (op ⦋0⦌))))
    (hedge : ∀ f : Δ[0] ⟶ Z.obj (op ⦋1⦌), IsHomologyIso ℚ
      (pairMap (q := (T.forget hZ).app _) (q' := (T.forget hZ).app _)
        ((T.total hZ).map (SimplexCategory.δ 1).op) (Z.map (SimplexCategory.δ 1).op)
        ((T.forget hZ).naturality _) f))
    (hsurj : Function.Surjective (((T.forget hZ).app (op ⦋0⦌)).app (op ⦋0⦌)))
    (hloop : AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (diag.obj Z))
      ((Functor.const (Discrete PUnit.{1})).obj (infiniteLoop.obj (spectrumShift E 1))))
    {d : ℕ} (hbound : Module.rank ℚ
        (homol (freeS.obj (vertexComponent (infiniteLoop.obj E) (baseVertex E) : SSet.{0})) d) ≤
      (monomialCount d : Cardinal))
    (e : Δ[0] ⟶ (T.total hZ).obj (op ⦋0⦌)) {i : ℕ} {Q : SSet.{0}}
    (ι : Q ⟶ (T.fibreSequence hZ (op ⦋0⦌) (e ≫ (T.forget hZ).app (op ⦋0⦌))).obj i)
    (hι : ∀ j (hij : i ≤ j), IsHomologyInjectiveIn ℚ d
      (ι ≫ (T.fibreSequence hZ (op ⦋0⦌) (e ≫ (T.forget hZ).app (op ⦋0⦌))).map (homOfLE hij)))
    {G : Type} [Group G] {f : Q ⟶ Classifying.barSSet G} (hf : IsHomologyIso ℚ f) :
    Module.rank ℚ (groupCohomology (Rep.trivial ℚ G ℚ) d) ≤ (monomialCount d : Cardinal) := by
  obtain ⟨φ, hφ⟩ := exists_isHomologyIso_infiniteLoop T hZ hbase hedge e hloop
    (subsingleton_π₀_diag T hZ hsurj)
  refine (rank_groupCohomology_le hf d).trans
    (rank_cohomology_le (subsingleton_π₀_of_isHomologyInjectiveIn hf.isHomologyInjectiveIn
      (subsingleton_barSSet_zero G))
      ((ι ≫ (T.fibreCocone hZ (op ⦋0⦌) _).ι.app i) ≫ φ) d ?_ hbound)
  exact (isHomologyInjectiveIn_colimit (T.isExhausting_fibreCocone hZ (op ⦋0⦌) _) ι hι).comp
    hφ.isHomologyInjectiveIn

end StableMappingClass.UpperBound

import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.LoopTransport
import Canon.Lemmas.StableMappingClass.GroupCompletion.Proofs.TowerCriterion
import Canon.Lemmas.StableMappingClass.RationalLoop.CohomologyRank
import Canon.Lemmas.StableMappingClass.SpectrumSpheres.Proofs.Translation
import Canon.Lemmas.StableMappingClass.UpperBound.Injective

/-!
# The upper bound from group completion

The fibre of a tower over a bisimplicial set whose diagonal is connected and weakly equivalent to
the shifted infinite loop space of a spectrum has the homology of the infinite loop space.  A
connected space that is injective in rational homology into it has rational cohomology no larger
than the homology of the component of the constant loop.

## Main results

* `StableMappingClass.UpperBound.exists_isHomologyIso_infiniteLoop`
* `StableMappingClass.UpperBound.rank_cohomology_le`
-/

open CategoryTheory Simplicial Opposite
open SSet (baseChange.complex)
open HigherCat CobordismProgram CobordismProgram.Descent CobordismProgram.Bisimplicial
  StableMappingClass.GroupCompletion StableMappingClass.RationalLoop

noncomputable section

namespace StableMappingClass.UpperBound

variable {E : SequentialSpectrum.{0}}

/-- **The fibre of a tower has the homology of the infinite loop space.** -/
theorem exists_isHomologyIso_infiniteLoop {Z : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (T : Tower Z)
    (hZ : HasExtensions Z)
    (hbase : ∀ (n : ℕ) (σ : Δ[n] ⟶ Z.obj (op ⦋0⦌)) (v : Fin (n + 1)), IsHomologyIso ℚ
      (reindex (a := σ) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm v) : Δ[0] ⟶ Δ[n]) rfl
        ((T.forget hZ).app (op ⦋0⦌))))
    (hedge : ∀ f : Δ[0] ⟶ Z.obj (op ⦋1⦌), IsHomologyIso ℚ
      (pairMap (q := (T.forget hZ).app _) (q' := (T.forget hZ).app _)
        ((T.total hZ).map (SimplexCategory.δ 1).op) (Z.map (SimplexCategory.δ 1).op)
        ((T.forget hZ).naturality _) f))
    (e : Δ[0] ⟶ (T.total hZ).obj (op ⦋0⦌))
    (hloop : AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (diag.obj Z))
      ((Functor.const (Discrete PUnit.{1})).obj (infiniteLoop.obj (spectrumShift E 1))))
    (hconn : Subsingleton (SSet.π₀ (diag.obj Z))) :
    ∃ f : (baseChange.complex (e ≫ (T.forget hZ).app (op ⦋0⦌))
        ((T.forget hZ).app (op ⦋0⦌)) : SSet.{0}) ⟶ infiniteLoop.obj E, IsHomologyIso ℚ f := by
  obtain ⟨j, hj⟩ := exists_isWeakEquivalence_of_areWeaklyEquivalent hloop
  have : Subsingleton (SSet.π₀ (infiniteLoop.obj (spectrumShift E 1))) :=
    hj.bijective_mapπ₀.2.subsingleton
  obtain ⟨ζ, hζ⟩ := T.exists_isHomologyIso_loops hZ hbase hedge e hj
  obtain ⟨φ, hφ⟩ := exists_isWeakEquivalence_loops_shift E
    ((e ≫ (T.forget hZ).app (op ⦋0⦌)) ≫ vertexToDiag Z ≫ j)
  exact ⟨ζ ≫ φ, hζ.comp (isHomologyIso_of_isWeakEquivalence hφ)⟩

/-- **A connected space that injects in homology into the infinite loop space has cohomology no
larger than the bound for the component of the constant loop.** -/
theorem rank_cohomology_le {Q : SSet.{0}} (hQ : Subsingleton (SSet.π₀ Q))
    (f : Q ⟶ infiniteLoop.obj E) (d : ℕ) (hf : IsHomologyInjectiveIn ℚ d f)
    (hbound : Module.rank ℚ
        (homol (freeS.obj (vertexComponent (infiniteLoop.obj E) (baseVertex E) : SSet.{0})) d) ≤
      (monomialCount d : Cardinal)) :
    Module.rank ℚ (Classifying.cohomology ℚ Q d) ≤ (monomialCount d : Cardinal) := by
  rcases isEmpty_or_nonempty (Q _⦋0⦌) with hE | ⟨⟨q₀⟩⟩
  · have : IsEmpty (Q _⦋d⦌) :=
      ⟨fun x => hE.false (Q.map (SimplexCategory.const ⦋0⦌ ⦋d⦌ 0).op x)⟩
    exact le_trans (le_of_eq (rank_subsingleton' ℚ _)) zero_le
  obtain ⟨φ, hφ, hv⟩ := exists_isWeakEquivalence_toBase E (f.app _ q₀)
  let C := vertexComponent (infiniteLoop.obj E) (baseVertex E)
  have hmem : SSet.Subcomplex.range (f ≫ φ) ≤ C := by
    rintro ⟨⟨l⟩⟩ _ ⟨x, rfl⟩ i
    refine Set.mem_singleton_iff.2 ?_
    rw [← hv, show vertex ((f ≫ φ).app _ x) i =
      (f ≫ φ).app (op ⦋0⦌) (Q.map (SimplexCategory.const ⦋0⦌ ⦋l⦌ i).op x) from
        (NatTrans.naturality_apply (f ≫ φ) _ x).symm]
    exact congrArg (SSet.mapπ₀ (f ≫ φ)) (hQ.elim (SSet.π₀.mk _) (SSet.π₀.mk q₀))
  let g : Q ⟶ (C : SSet.{0}) := SSet.Subcomplex.lift (f ≫ φ) hmem
  have hg : IsHomologyInjectiveIn ℚ d g := by
    refine IsHomologyInjectiveIn.of_comp (g := C.ι) ?_
    rw [SSet.Subcomplex.lift_ι]
    exact hf.comp (isHomologyIso_of_isWeakEquivalence hφ).isHomologyInjectiveIn
  refine (LinearMap.rank_le_of_surjective _ (surjective_cohomologyMap_of_boundaries g hg)).trans ?_
  exact RationalLoop.rank_cohomology_le
    (nonempty_edge_component (baseVertex E) (mem_componentsSubcomplex_zero.2 rfl)) d hbound

end StableMappingClass.UpperBound

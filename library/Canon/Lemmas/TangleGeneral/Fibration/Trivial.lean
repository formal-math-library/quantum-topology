import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.TangleGeneral.Fibration.Anodyne

/-!
# Trivial fibrations and weakly contractible simplicial sets

A Kan fibration that is a weak homotopy equivalence lifts against every monomorphism, over any
base: it is a retract of the projection from the product of its base with a cofree simplicial
set, by a lift along a monomorphism that is a weak homotopy equivalence. The inclusion of a
vertex into a weakly contractible simplicial set is anodyne.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  Opposite Limits

open scoped SSet.modelCategoryQuillen

namespace TangleGeneral

/-- **A Kan fibration that is a weak homotopy equivalence is a trivial fibration.** -/
theorem rlp_monomorphisms_of_isWeakEquivalence {Y B : SSet.{u}} {p : Y ⟶ B} [Fibration p]
    (hp : HigherCat.IsWeakEquivalence p) : (MorphismProperty.monomorphisms SSet.{u}).rlp p := by
  let κ : Type u := Option (Σ m : SimplexCategory, Y.obj (op m))
  let e : Y ⟶ cofree κ := cofreeLift fun m y => some ⟨m, y⟩
  have : Mono e := by
    have h : ∀ n, Mono (e.app n) := fun ⟨m⟩ => (mono_iff_injective _).2 fun y y' hy => by
      have := congrFun (congrFun hy m) (𝟙 m)
      rw [cofreeLift_app_id, cofreeLift_app_id] at this
      exact eq_of_heq (Sigma.mk.inj (Option.some.inj this)).2
    exact NatTrans.mono_of_mono_app _
  let i : Y ⟶ B ⊗ cofree κ := lift p e
  have : Mono i := mono_of_mono_fac (lift_snd p e)
  have hfst : (MorphismProperty.monomorphisms SSet.{u}).rlp (fst B (cofree κ)) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_is_product' (tensorProductIsBinaryProduct B (cofree κ))
        terminalIsTerminal).flip rlp_monomorphisms_from_cofree
  have hi : HigherCat.IsWeakEquivalence i := by
    have h := CobordismLow.isWeakEquivalence_of_rlp fun j _ => hfst j ‹_›
    exact h.of_comp_right (by rw [lift_fst]; exact hp)
  have := anodyneExtensions_of_isWeakEquivalence hi p
    ((SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance)
  have sq : CommSq (𝟙 Y) i p (fst B (cofree κ)) := ⟨by simp [i]⟩
  refine MorphismProperty.of_retract (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (f := p) (g := fst B (cofree κ)) ⟨Arrow.homMk i (𝟙 B) (by simp [i]),
      Arrow.homMk sq.lift (𝟙 B) (by simp), ?_⟩ hfst
  ext1
  · exact sq.fac_left
  · exact Category.id_comp _

/-- The inclusion of a vertex of a weakly contractible simplicial set is a weak homotopy
equivalence. -/
theorem isWeakEquivalence_ofSimplex_ι {P : SSet.{u}}
    (hP : HigherCat.IsWeakEquivalence (toUnit P)) (x : P _⦋0⦌) :
    HigherCat.IsWeakEquivalence (SSet.Subcomplex.ofSimplex x).ι := by
  refine hP.of_comp_right ?_
  rw [toUnit_unique ((SSet.Subcomplex.ofSimplex x).ι ≫ toUnit P) (toUnit _)]
  have : ∀ n, IsIso ((toUnit (SSet.Subcomplex.ofSimplex x).toSSet).app n) := fun n => by
    rw [isIso_iff_bijective]
    refine ⟨fun a b _ => Subtype.ext ?_, fun _ => ⟨⟨P.map (SimplexCategory.const n.unop ⦋0⦌ 0).op x,
      (SSet.Subcomplex.ofSimplex x).map _ (SSet.Subcomplex.mem_ofSimplex_obj x)⟩, ?_⟩⟩
    · obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 a.2
      obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 b.2
      rw [← hf, ← hg, Subsingleton.elim f g]
    · rfl
  have : IsIso (toUnit (SSet.Subcomplex.ofSimplex x).toSSet) := NatIso.isIso_of_isIso_app _
  exact HigherCat.isWeakEquivalence_of_isIso _

/-- **The inclusion of a vertex into a weakly contractible simplicial set is anodyne.** -/
theorem anodyneExtensions_ofSimplex_ι {P : SSet.{u}}
    (hP : HigherCat.IsWeakEquivalence (toUnit P)) (x : P _⦋0⦌) :
    SSet.anodyneExtensions (SSet.Subcomplex.ofSimplex x).ι :=
  anodyneExtensions_of_isWeakEquivalence (isWeakEquivalence_ofSimplex_ι hP x)

end TangleGeneral

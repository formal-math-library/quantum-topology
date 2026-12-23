import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.StratifiedFactorization.MarkedFilling
import Canon.Lemmas.FieldTheoryResults.DefectTriple.CentreComma

/-!
# Equivalent objects have equivalent families

A map over `C` acts on the families of objects over `C`, and so does a homotopy over `C`.  For right
fibrations over the singular manifolds an equivalence of the objects gives one of their families.

## Main definitions and results

* `BManifold.mapMembers`, `BManifold.mapMembersHomotopy`: the action of maps and homotopies.
* `BManifold.isEquivalenceOver_mapMembers`: equivalences of families.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
open InfinityCat

noncomputable section

open scoped SSet.modelCategoryQuillen

namespace BManifold

variable {O M C E E' : SSet.{1}} {π : M ⟶ O} {mem : M ⟶ C} {f : E ⟶ C} {f' : E' ⟶ C}

/-- A map over `C` acts on the lifts of the members. -/
def mapMembers (g : E ⟶ E') (hg : g ≫ f' = f) : alongMembers π mem f ⟶ alongMembers π mem f' where
  app _ := ↾fun x => ⟨x.base, fun k θ m e => g.app k (x.lift θ m e),
    fun _ l θ η m e e' => (congrArg (g.app l) (x.natural θ η m e e')).trans
      (NatTrans.naturality_apply g η _),
    fun k θ m e => (ConcreteCategory.congr_hom (congr_app hg k) _).trans (x.over θ m e)⟩
  naturality _ _ _ := rfl

/-- A homotopy over `C` acts on the lifts of the members. -/
def mapMembersHomotopy (h : E ⊗ Δ[1] ⟶ E') (hh : h ≫ f' = fst _ _ ≫ f) :
    alongMembers π mem f ⊗ Δ[1] ⟶ alongMembers π mem f' where
  app _ := ↾fun x => ⟨x.1.base, fun k θ m e => h.app k (x.1.lift θ m e, Δ[1].map θ x.2),
    fun _ l θ η m e e' => (congrArg (h.app l) (Prod.ext (x.1.natural θ η m e e')
      (Functor.map_comp_apply Δ[1] θ η x.2))).trans (NatTrans.naturality_apply h η _),
    fun k θ m e => (ConcreteCategory.congr_hom (congr_app hh k) _).trans (x.1.over θ m e)⟩
  naturality _ _ η := ConcreteCategory.hom_ext _ _ fun x => Members.ext' rfl fun k θ _ _ _ =>
    congrArg (h.app k) (Prod.ext rfl (Functor.map_comp_apply Δ[1] η θ x.2).symm)

section RightFibration

variable {E E' : SSet.{1}} {f : E ⟶ snglrNerve} {f' : E' ⟶ snglrNerve}

/-- All members live on along a constant family. -/
theorem indexMap_const (o : snglrTensorNerve _⦋0⦌) {n : ℕ} {a b : ULift.{0} (Fin (n + 1))}
    (h : a ≤ b) (j : Fin (o.obj ⟨⟨0⟩⟩).card) :
    SnglrFam.indexMap (snglrTensorNerve.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op o) h j =
      some j := by
  let w := CoherentNerve.Chains.edge a b h (op ⦋0⦌)
  refine (congrFun (SnglrFam.index_eq_indexMap
    (σ := snglrTensorNerve.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op o) h _ w) j).symm.trans ?_
  exact (congrFun (SnglrFam.index_eq_indexMap (σ := o) (a := ⟨0⟩) (b := ⟨0⟩) le_rfl _
    (CoherentNerve.Chains.push (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).toOrderHom.uliftMap w)) j).trans
      (SnglrFam.indexMap_self (σ := o) ⟨0⟩ j)

/-- The families of objects with one family of singular manifolds form a Kan complex, if the objects
lie over singular manifolds by a right fibration. -/
theorem kanComplex_fibre_toBase (hf : InfinityCat.IsRightFibration f) (o : snglrTensorNerve _⦋0⦌) :
    KanComplex (fibre (alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f) o :
      SSet.{1}) := by
  have : KanComplex (Δ[0] : SSet.{1}) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  refine FieldTheoryResults.DefectTriple.kanComplex_of_isRightFibration
    (q := stdSimplex.isTerminalObj₀.from _) fun n i h0 σ₀ τ hσ => ?_
  obtain ⟨b, hb⟩ : ∃ b : Fin (n + 2), b ≠ i := exists_ne i
  have ht : SSet.yonedaEquiv.symm (snglrTensorNerve.map
      (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op o) = SSet.const o :=
    SSet.yonedaEquiv.symm_apply_eq.2 rfl
  obtain ⟨σ, hσ, hσ'⟩ := exists_hornFiller h0 (fun s τ hs => hf n i h0 s τ hs)
    (snglrTensorNerve.map (SimplexCategory.const ⦋n + 1⦌ ⦋0⦌ 0).op o) hb
    (fun j _ => ne_of_eq_of_ne (indexMap_const o _ j) (Option.some_ne_none j))
    (σ₀ ≫ (fibre _ _).ι) (by rw [Category.assoc, fibre_ι_comp, ht]; rfl)
  refine ⟨Subcomplex.lift σ (range_le_fibre _ _ _ (hσ.trans ht)), ?_,
    stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  rw [← cancel_mono (fibre _ _).ι, Category.assoc, Subcomplex.lift_ι, hσ']

/-- Equivalent maps of objects act equivalently on their families. -/
theorem areNaturallyEquivalentOver_mapMembers (hf' : InfinityCat.IsRightFibration f')
    {g g' : E ⟶ E'} (hg : g ≫ f' = f) (hg' : g' ≫ f' = f)
    (h : AreNaturallyEquivalentOver f' g g') :
    AreNaturallyEquivalentOver
      (alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f')
      (mapMembers g hg) (mapMembers g' hg') := by
  obtain ⟨_, h, h₀, h₁, hq, -⟩ := h
  let H := mapMembersHomotopy (π := snglrMarkedNerve.forget) (mem := snglrMarkedNerve.member) h
    (hq.trans (congrArg _ hg))
  refine ⟨innerFibration_toBase f', H, ?_, ?_, rfl, fun k => ?_⟩
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
      Members.ext' (x := (ι₀ ≫ H).app n x) (y := (mapMembers g hg).app n x) rfl fun k θ m e _ => ?_
    exact ConcreteCategory.congr_hom (congr_app h₀ k) (x.lift θ m e)
  · refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x =>
      Members.ext' (x := (ι₁ ≫ H).app n x) (y := (mapMembers g' hg').app n x) rfl
        fun k θ m e _ => ?_
    exact ConcreteCategory.congr_hom (congr_app h₁ k) (x.lift θ m e)
  · have := kanComplex_fibre_toBase hf' ((mapMembers g hg ≫ alongMembers.toBase
      snglrMarkedNerve.forget snglrMarkedNerve.member f').app _ k)
    exact ⟨yonedaEquiv (Subcomplex.lift (lift (const k) (𝟙 Δ[1]) ≫ H) (range_le_fibre _ _ _ rfl)),
      rfl, InfinityCat.isInvertibleEdge_of_kanComplex _⟩

/-- **Equivalent objects have equivalent families**, if the objects lie over singular manifolds by
right fibrations. -/
theorem isEquivalenceOver_mapMembers (hf : InfinityCat.IsRightFibration f)
    (hf' : InfinityCat.IsRightFibration f') {e : E ⟶ E'} (he : IsEquivalenceOver f f' e) :
    IsEquivalenceOver (alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f)
      (alongMembers.toBase snglrMarkedNerve.forget snglrMarkedNerve.member f')
      (mapMembers e he.1) := by
  obtain ⟨he, g, hg, h, h'⟩ := he
  exact ⟨rfl, mapMembers g hg, rfl, areNaturallyEquivalentOver_mapMembers hf (Category.id_comp f)
    ((Category.assoc e g f).trans ((congrArg _ hg).trans he)) h,
    areNaturallyEquivalentOver_mapMembers hf' ((Category.assoc g e f').trans
      ((congrArg _ he).trans hg)) (Category.id_comp f') h'⟩

end RightFibration

end BManifold

end

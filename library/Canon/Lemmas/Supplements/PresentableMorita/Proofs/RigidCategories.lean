import Canon.Lemmas.InfinityCat.SegalRow.Proofs.Equivalence
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.MemberChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SplitIdempotents
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.StrictCategories

/-!
# Rigid braided categories as infinity-categories

A rigid braided category is given by its double delooping, a 3-uple simplicial space.  The cells of
the shapes `(1, 1, k)` are the chains of an infinity-category.

## Main results

* `Supplements.mk_map_mem_range_of_members`: the faces of a chain of cells.
* `Supplements.RigidBraided.exists_category`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite HigherCat
  InfinityCat HigherFusion
open CobordismProgram (AreWeaklyEquivalent)

noncomputable section

namespace Supplements

/-- A monotone map of two elements is the identity or constant. -/
theorem eq_id_or_exists_comp (f : ⦋1⦌ ⟶ ⦋1⦌) :
    f = 𝟙 _ ∨ ∃ (g : ⦋1⦌ ⟶ ⦋0⦌) (h : ⦋0⦌ ⟶ ⦋1⦌), g ≫ h = f := by
  by_cases hf : f.toOrderHom 0 = f.toOrderHom 1
  · refine .inr ⟨SimplexCategory.const _ _ 0, SimplexCategory.const _ _ (f.toOrderHom 0), ?_⟩
    ext i : 3
    fin_cases i
    · rfl
    · exact hf
  · have : Mono f := SimplexCategory.mono_iff_injective.2 fun i j h => by
      fin_cases i <;> fin_cases j
      exacts [rfl, (hf h).elim, (hf h.symm).elim, rfl]
    exact .inl (SimplexCategory.eq_id_of_mono f)

section Full

variable {M L : NUpleSimplicialSpace.{u} 3} (b : M ⟶ L)
  (triv : ∀ K : Fin 3 → SimplexCategory, K 0 = ⦋0⦌ ∨ K 1 = ⦋0⦌ →
    ∀ a a' : (L.obj (op K)) _⦋0⦌, π₀.mk a = π₀.mk a')

include triv

/-- A degenerate cell is a value when there is a value of its shape. -/
theorem mk_map_comp_mem_range {K K₀ K₁ : Fin 3 → SimplexCategory} (hK : K₀ 0 = ⦋0⦌ ∨ K₀ 1 = ⦋0⦌)
    (m : (M.obj (op K₀)) _⦋0⦌) (g : K₁ ⟶ K₀) (h : K₀ ⟶ K) (z : (L.obj (op K)) _⦋0⦌) :
    π₀.mk ((L.map (g ≫ h).op).app _ z) ∈ Set.range (mapπ₀ (b.app (op K₁))) := by
  refine ⟨π₀.mk ((M.map g.op).app _ m), ?_⟩
  have e₁ := congrArg π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (b.naturality g.op) (op ⦋0⦌)) m)
  have e₂ := congrArg (mapπ₀ (L.map g.op)) (triv K₀ hK ((b.app _).app _ m) ((L.map h.op).app _ z))
  have e₃ := congrArg π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
    (L.map_comp h.op g.op) (op ⦋0⦌)) z)
  exact e₁.trans (e₂.trans e₃.symm)

/-- Let the cells of a 3-uple simplicial space be trivial where one of the first two directions is.
The faces of a chain of cells are values when its members are. -/
theorem mk_map_mem_range_of_members {k : SimplexCategory} (z : (L.obj (op ![⦋1⦌, ⦋1⦌, k])) _⦋0⦌)
    (hz : ∀ θ : ⦋0⦌ ⟶ k, π₀.mk ((L.map (entriesMap (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) θ).op).app _ z) ∈
      Set.range (mapπ₀ (b.app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))))
    (f : (![⦋1⦌, ⦋1⦌, ⦋0⦌] : Fin 3 → SimplexCategory) ⟶ ![⦋1⦌, ⦋1⦌, k]) :
    π₀.mk ((L.map f.op).app _ z) ∈ Set.range (mapπ₀ (b.app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))) := by
  obtain ⟨f₀, f₁, f₂, rfl⟩ : ∃ (f₀ f₁ : ⦋1⦌ ⟶ ⦋1⦌) (f₂ : ⦋0⦌ ⟶ k), entriesMap f₀ f₁ f₂ = f :=
    ⟨f 0, f 1, f 2, funext fun i => match i with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl⟩
  obtain ⟨m, -⟩ := hz f₂
  obtain ⟨m, rfl⟩ := π₀.mk_surjective m
  have key {I J : SimplexCategory} (h : I = ⦋0⦌ ∨ J = ⦋0⦌) (a : ⦋1⦌ ⟶ I) (a' : I ⟶ ⦋1⦌)
      (c : ⦋1⦌ ⟶ J) (c' : J ⟶ ⦋1⦌) :
      π₀.mk ((L.map (entriesMap (a ≫ a') (c ≫ c') f₂).op).app _ z) ∈
        Set.range (mapπ₀ (b.app (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]))) := by
    have e : entriesMap a c (𝟙 ⦋0⦌) ≫ entriesMap a' c' f₂ = entriesMap (a ≫ a') (c ≫ c') f₂ :=
      funext fun i => match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => Category.id_comp f₂
    rw [← e]
    exact mk_map_comp_mem_range b triv (K₀ := ![I, J, ⦋0⦌]) h
      ((M.map (entriesMap a' c' (𝟙 ⦋0⦌)).op).app _ m) _ _ z
  rcases eq_id_or_exists_comp f₀ with rfl | ⟨a, a', rfl⟩
  · rcases eq_id_or_exists_comp f₁ with rfl | ⟨c, c', rfl⟩
    · exact hz f₂
    · have h := key (.inr rfl) (𝟙 ⦋1⦌) (𝟙 ⦋1⦌) c c'
      rwa [Category.comp_id] at h
  · have h := key (.inl rfl) a a' (𝟙 ⦋1⦌) f₁
    rwa [Category.id_comp] at h

end Full

/-- **A rigid braided category is an infinity-category**, of which it is the classifying diagram. -/
theorem RigidBraided.exists_category (C : RigidBraided) : ∃ E : CatObj.{0},
    AreWeaklyEquivalent ((lastShapes ⦋1⦌ ⦋1⦌).op ⋙ liftedDiagram.obj C)
      (classifyingDiagram (SSet.uliftFunctor.{1}.obj E.carrier)) ∧
    (splitIdempotents C → IsCondensationComplete (classifying.obj E).obj) := by
  let Y : SimplicialObject SSet.{0} := (lastShapes ⦋1⦌ ⦋1⦌).op ⋙ C.diagram
  have hY : IsCompleteSegalSpace Y := by
    have e : HigherCat.sliceFunctor 2 (zeroAfter 2 ![⦋1⦌, ⦋1⦌, ⦋0⦌]) = lastShapes ⦋1⦌ ⦋1⦌ :=
      Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
    have key := C.property.1.1.2.2.1 2 le_rfl ![⦋1⦌, ⦋1⦌, ⦋0⦌]
    rw [NUpleSimplicialSpace.slice, e] at key
    exact key
  let Z : InftyNCat.{0} 1 := ⟨NUpleSimplicialSpace.ofSimplicial.obj Y,
    (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff Y).2 hY⟩
  let E : CatObj.{0} := segalRow.obj Z
  let f := toSegalHull.app Z
  let g := fromSegalRow.app Z
  have hf := levelwiseWeakEquivalences_toSegalHull Z
  have hg := levelwiseWeakEquivalences_fromSegalRow Z
  refine ⟨E, ?_, fun h => ?_⟩
  · have h : AreWeaklyEquivalent Z.obj (classifying.obj E).obj :=
      .trans _ _ _ (.rel _ _ ⟨f.hom, fun K => hf K.unop⟩)
        (.symm _ _ (.rel _ _ ⟨g.hom, fun K => hg K.unop⟩))
    exact .trans _ _ _ (areWeaklyEquivalent_comp_uliftFunctor.{1}
      (Functor.pi' fun _ : Fin 1 => 𝟭 SimplexCategory).op h) (.rel _ _
        ⟨(liftChainsIso.{1} E.carrier).hom, fun k =>
          HigherCat.isWeakEquivalence_of_isIso ((liftChainsIso.{1} E.carrier).app k).hom⟩)
  · have e : Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙ lastShapes ⦋1⦌ ⦋1⦌ =
        shiftIndexFunctor 2 1 := Functor.pi_ext _ _ fun j => by fin_cases j <;> rfl
    have hZ : IsCondensationComplete Z.obj :=
      (congrArg (fun s : (Fin 1 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) =>
        IsCondensationComplete (n := 1) (s.op ⋙ C.diagram)) e).mpr h
    have kan (X : InftyNCat.{0} 1) (K) : SSet.KanComplex (X.obj.obj K) := X.property.2.1 K.unop
    exact (isCondensationComplete_one_iff g.hom (fun K => hg K.unop) (kan _) (kan _)).2
      ((isCondensationComplete_one_iff f.hom (fun K => hf K.unop) (kan _) (kan _)).1 hZ)

end Supplements

end

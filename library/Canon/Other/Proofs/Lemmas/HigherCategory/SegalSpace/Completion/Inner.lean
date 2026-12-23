import Canon.Other.Proofs.HigherCategory.SegalSpace.KTuplyMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.HomotopyPullback.Contractible
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerParts

/-!
# Completing the inner parts of monoidal higher categories

Completing the inner parts of a `(k + n)`-uple simplicial space functorially gives an inner
completion. As completions preserve binary products and contractibility, it preserves the Segal
condition and the contractibility of zeroth levels in the first `k` directions, so completing a
`k`-fold Segal monoid in `n`-fold Segal spaces gives an `E_k`-monoidal `(∞, n)`-category.

## Main results

* `Canon.MultiSimplicialSpace.isSegalSpace_completion`
* `Canon.MultiSimplicialSpace.exists_isInnerCompletion`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open SSet.modelCategoryQuillen

universe u

namespace Canon.MultiSimplicialSpace

variable {k n : ℕ}

/-- Conjugating a completion by isomorphisms gives a completion. -/
theorem IsCompletion.of_iso {X X' Y Y' : MultiSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hf : IsCompletion f) (e : X' ≅ X) (e' : Y ≅ Y') : IsCompletion (e.hom ≫ f ≫ e'.hom) where
  isNFold := hf.isNFold.of_levelwise (F := e.inv) (fun j ↦ IsWeakEquivalence.of_isIso _) fun j ↦
    have := hf.isNFold.isKan j
    isFibrant_of_fibration (e.app j).hom
  isComplete := hf.isComplete.of_levelwise (F := e'.hom) (fun j ↦ IsWeakEquivalence.of_isIso _)
    fun j ↦
      have := hf.isComplete.isKan j
      isFibrant_of_fibration (e'.app j).inv
  universal Z hZ hZ' := by
    rw [mapSpace.precomp_comp, mapSpace.precomp_comp]
    exact ((mapSpace.isWeakEquivalence_precomp_of_levelwise
      (fun j ↦ IsWeakEquivalence.of_isIso _) hZ').comp (hf.universal Z hZ hZ')).comp
      (mapSpace.isWeakEquivalence_precomp_of_levelwise
        (fun j ↦ IsWeakEquivalence.of_isIso _) hZ')

/-- A completion stays one along levelwise weak equivalences of both ends. -/
theorem IsCompletion.of_square
    {X X' Y Y' : MultiSimplicialSpace.{u} n} {f : X ⟶ Y} {f' : X' ⟶ Y'} {p : X ⟶ X'}
    {q : Y ⟶ Y'} (hf : IsCompletion f) (hp : IsLevelwiseWeakEquivalence p)
    (hq : IsLevelwiseWeakEquivalence q) (w : p ≫ f' = f ≫ q)
    (hX' : ∀ v, SSet.KanComplex (X'.obj v)) (hY' : ∀ v, SSet.KanComplex (Y'.obj v)) :
    IsCompletion f' where
  isNFold := hf.isNFold.of_levelwise hp hX'
  isComplete := hf.isComplete.of_levelwise hq hY'
  universal W hW hW' := by
    refine (IsWeakEquivalence.comp_iff_left
      (mapSpace.isWeakEquivalence_precomp_of_levelwise hp hW')).1 ?_
    rw [← mapSpace.precomp_comp, w, mapSpace.precomp_comp]
    exact (mapSpace.isWeakEquivalence_precomp_of_levelwise hq hW').comp (hf.universal W hW hW')

/-- A map from a complete `n`-fold Segal space to two complete ones along whose pair the mapping
spaces into complete ones are invariant pairs to a levelwise weak equivalence. -/
theorem isLevelwiseWeakEquivalence_lift_of_local {B P P' : MultiSimplicialSpace.{u} n}
    (hB : B.IsCompleteNFoldSegalSpace) (hP : P.IsCompleteNFoldSegalSpace)
    (hP' : P'.IsCompleteNFoldSegalSpace) (p : B ⟶ P) (q : B ⟶ P')
    (h : ∀ Z : MultiSimplicialSpace.{u} n, Z.IsCompleteNFoldSegalSpace → IsInjectivelyFibrant Z →
      IsWeakEquivalence (mapSpace.precomp (lift p q) Z)) :
    IsLevelwiseWeakEquivalence (lift p q) := by
  let F : Bool → MultiSimplicialSpace.{u} n := fun β ↦ cond β P P'
  let e : P ⊗ P' ≅ ∏ᶜ F :=
    { hom := Pi.lift fun β ↦ match β with
        | true => fst P P'
        | false => snd P P'
      inv := lift (Pi.π F true) (Pi.π F false)
      hom_inv_id := CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      inv_hom_id := Pi.hom_ext _ _ fun β ↦ by
        rw [Category.assoc, Pi.lift_π, Category.id_comp]
        cases β
        · exact CartesianMonoidalCategory.lift_snd _ _
        · exact CartesianMonoidalCategory.lift_fst _ _ }
  have he : IsLevelwiseWeakEquivalence e.hom := fun j ↦ IsWeakEquivalence.of_isIso (e.app j).hom
  have hw : IsLevelwiseWeakEquivalence (lift p q ≫ e.hom) :=
    isLevelwiseWeakEquivalence_pi_of_local hB (by rintro (_ | _) <;> assumption) _ fun Z hZ hZ' ↦ by
      rw [mapSpace.precomp_comp]
      exact (mapSpace.isWeakEquivalence_precomp_of_levelwise he hZ').comp (h Z hZ hZ')
  exact fun j ↦ (IsWeakEquivalence.comp_iff_left (he j)).1 (hw j)

/-- A completion of a levelwise contractible space is levelwise contractible. -/
theorem IsCompletion.isWeakEquivalence_from {X Y : MultiSimplicialSpace.{u} n} {η : X ⟶ Y}
    (hη : IsCompletion η) (h : ∀ j, IsWeakEquivalence (terminal.from (X.obj j)))
    (j : (MultiSimplex n)ᵒᵖ) : IsWeakEquivalence (terminal.from (Y.obj j)) := by
  let P : Empty → MultiSimplicialSpace.{u} n := Empty.elim
  have hi : ∀ j, IsIso (terminal.from ((∏ᶜ P).obj j)) := fun j ↦
    ⟨Pi.lift (fun β ↦ β.elim) ≫ (piObjIso P j).inv,
      by rw [← cancel_mono (piObjIso P j).hom]; exact Pi.hom_ext _ _ fun β ↦ β.elim,
      terminal.hom_ext _ _⟩
  have hw : ∀ {T : SSet.{u}} (j) (t : T ⟶ (∏ᶜ P).obj j),
      IsWeakEquivalence (terminal.from T) ↔ IsWeakEquivalence t := fun j t ↦ by
    have := hi j
    rw [terminal.hom_ext (terminal.from _) (t ≫ terminal.from _)]
    exact IsWeakEquivalence.comp_iff_left (IsWeakEquivalence.of_isIso _)
  let t : Y ⟶ ∏ᶜ P := Pi.lift fun β ↦ β.elim
  refine (hw j (t.app j)).2 (isLevelwiseWeakEquivalence_pi_of_local hη.isComplete
    (fun β ↦ β.elim) t (fun Z hZ hZ' ↦ ?_) j)
  refine (IsWeakEquivalence.comp_iff_left (hη.universal Z hZ hZ')).1 ?_
  rw [← mapSpace.precomp_comp]
  exact mapSpace.isWeakEquivalence_precomp_of_levelwise (fun j ↦ (hw j _).1 (h j)) hZ'

/-- Completing a simplicial `n`-fold Segal space which satisfies the Segal condition at each index
and has levelwise contractible zeroth level gives one satisfying the Segal condition. -/
theorem isSegalSpace_completion {Y Z : SimplexCategoryᵒᵖ ⥤ MultiSimplicialSpace.{u} n} {η : Y ⟶ Z}
    (hη : ∀ p, IsCompletion (η.app p))
    (hY : ∀ b, SimplicialSpace.IsSegalSpace (Y ⋙ (evaluation _ SSet.{u}).obj b))
    (h₀ : ∀ b, IsWeakEquivalence (terminal.from ((Y.obj (op ⦋0⦌)).obj b)))
    (b : (MultiSimplex n)ᵒᵖ) :
    SimplicialSpace.IsSegalSpace (Z ⋙ (evaluation _ SSet.{u}).obj b) := by
  refine ⟨fun p ↦ (hη p).isComplete.isKan b, fun m l ↦ ?_⟩
  have := (hη (op ⦋0⦌)).isComplete.isKan b
  let f : op ⦋m + l⦌ ⟶ op ⦋m⦌ := (SimplicialSpace.frontIncl m l).op
  let g : op ⦋m + l⦌ ⟶ op ⦋l⦌ := (SimplicialSpace.backIncl m l).op
  have hsY : IsLevelwiseWeakEquivalence (lift (Y.map f) (Y.map g)) := fun j ↦ by
    have : SSet.KanComplex ((Y.obj (op ⦋0⦌)).obj j) := (hY j).isKan (op ⦋0⦌)
    exact (isHomotopyPullback_iff_of_contractible (h₀ j) _).1 ((hY j).segal m l)
  refine (isHomotopyPullback_iff_of_contractible ((hη _).isWeakEquivalence_from h₀ b) _).2 ?_
  refine isLevelwiseWeakEquivalence_lift_of_local (hη _).isComplete (hη _).isComplete
    (hη _).isComplete (Z.map f) (Z.map g) (fun W hW hW' ↦ ?_) b
  refine (IsWeakEquivalence.comp_iff_left ((hη _).universal W hW hW')).1 ?_
  have sq : η.app _ ≫ lift (Z.map f) (Z.map g) =
      lift (Y.map f) (Y.map g) ≫ η.app (op ⦋m⦌) ▷ _ ≫ _ ◁ η.app (op ⦋l⦌) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  rw [← mapSpace.precomp_comp, sq, mapSpace.precomp_comp]
  exact ((((hη _).isStablyLocal.whiskerRight _).comp
    ((hη _).isStablyLocal.whiskerLeft _)).isWeakEquivalence_precomp hW hW').comp
      (mapSpace.isWeakEquivalence_precomp_of_levelwise hsY hW')

/-- A `k`-fold Segal monoid in `n`-fold Segal spaces has an inner completion which is an
`E_k`-monoidal `(∞, n)`-category. -/
theorem exists_isInnerCompletion (U : MultiSimplicialSpace.{u} (k + n))
    (h : ∀ a, (U.innerPart a).IsNFoldSegalSpace)
    (hs : ∀ (i : Fin k) (l : MultiSimplex (k + n)), (U.direction (Fin.castAdd n i) l).IsSegalSpace)
    (hc : ∀ (i : Fin k) (l : MultiSimplex (k + n)), l (Fin.castAdd n i) = ⦋0⦌ →
      IsWeakEquivalence (terminal.from (U.obj (op l)))) :
    ∃ (A : MultiSimplicialSpace.{u} (k + n)) (η : U ⟶ A),
      IsInnerCompletion η ∧ IsKTuplyMonoidal A := by
  obtain ⟨L, ηL, hL⟩ := exists_completion_functor n
  let P := U.innerParts
  let Q : (MultiSimplex k)ᵒᵖ ⥤ MultiSimplicialSpace.{u} n := P ⋙ L
  let τ : P ⟶ Q := { app := fun a ↦ ηL.app (P.obj a), naturality := fun _ _ u ↦ ηL.naturality _ }
  have hτ : ∀ a, IsCompletion (τ.app a) := fun a ↦
    isCompletion_of_completionCells (h a.unop) (hL _).1 (hL _).2
  let θ : U ⟶ ofInnerParts Q :=
    U.ofInnerPartsIso.inv ≫ Functor.whiskerLeft _ (Functor.uncurry.map τ)
  have hθ : IsInnerCompletion θ := ⟨fun a ↦ by
    have e : Functor.whiskerLeft (MultiSimplex.innerIncl a).op θ =
        ((Functor.isoWhiskerLeft (MultiSimplex.innerIncl a).op U.ofInnerPartsIso).symm ≪≫
          innerPartIso P a).hom ≫ τ.app (op a) ≫ (innerPartIso Q a).inv := by
      refine NatTrans.ext (funext fun b ↦ (cancel_mono ((innerPartIso Q a).app b).hom).1 ?_)
      let x := ((MultiSimplex.innerInclOuterIso a).app b.unop).op.symm.hom
      let y := ((MultiSimplex.innerInclInnerIso a).app b.unop).op.symm.hom
      have hn := (Functor.uncurry.map τ).naturality (Prod.mkHom x y)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          ((innerPartIso Q a).app b).inv_hom_id).trans (Category.comp_id _))))).symm)
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine congrArg (U.ofInnerPartsIso.inv.app _ ≫ ·) ?_
      refine Eq.trans ?_ ((congrArg (· ≫ _) (Category.comp_id _)).trans hn).symm
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    rw [e]
    exact (hτ (op a)).of_iso _ (innerPartIso Q a).symm⟩
  refine ⟨_, θ, hθ, ⟨fun i l ↦ ?_, fun i l hl ↦ ?_, fun a ↦ (hθ.level a).isComplete⟩⟩
  · have hY : ∀ (a : MultiSimplex k) (b : (MultiSimplex n)ᵒᵖ), SimplicialSpace.IsSegalSpace
        (((directionFunctor i a).op ⋙ P) ⋙ (evaluation _ SSet.{u}).obj b) := fun a b ↦ by
      obtain ⟨l', rfl, hb⟩ : ∃ l' : MultiSimplex (k + n), (fun j ↦ l' (Fin.castAdd n j)) = a ∧
          (fun j ↦ l' (Fin.natAdd k j)) = b.unop :=
        ⟨fun j ↦ Fin.addCases a b.unop j, by simp, by simp⟩
      rw [← b.op_unop, ← hb]
      let e := Functor.isoWhiskerLeft (directionFunctor (Fin.castAdd n i) l').op
        U.ofInnerPartsIso.symm ≪≫ directionIsoEval P i l'
      exact (hs i l').of_levelwise (F := e.hom) (fun p ↦ IsWeakEquivalence.of_isIso _)
        fun p ↦ (h _).isKan _
    let D := directionFunctor i fun j ↦ l (Fin.castAdd n j)
    refine ((isSegalSpace_completion (η := Functor.whiskerLeft D.op τ) (fun p ↦ hτ _) (hY _)
      (fun b ↦ ?_) _).of_levelwise (F := (directionIsoEval Q i l).inv)
        (fun p ↦ IsWeakEquivalence.of_isIso _) fun p ↦ (hτ _).isComplete.isKan _)
    exact hc i ((MultiSimplex.innerIncl _).obj b.unop)
      ((MultiSimplex.innerIncl_obj_castAdd _ _ i).trans
        (directionFunctor_obj_self (i := i) (k := fun j ↦ l (Fin.castAdd n j)) ⦋0⦌))
  · exact (hτ _).isWeakEquivalence_from (fun b ↦ hc i _
      ((MultiSimplex.innerIncl_obj_castAdd _ _ i).trans hl)) _

end Canon.MultiSimplicialSpace

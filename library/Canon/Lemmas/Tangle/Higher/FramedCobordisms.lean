import Canon.Tangle.Higher.FramedCobordisms

/-!
# The universal property of the framed cobordism category

A family of deloopings `B k`, each the loops of the next, to which the framed tangles map
compatibly with stabilisation, receives a unique map from `HigherTangle.framedCobordisms n`.

## Main results

* `HigherTangle.framedCobordisms.desc`: the map, and `HigherTangle.framedCobordisms.hom_ext`: it
  is the only one.
-/

open CategoryTheory Simplicial Opposite Limits

namespace HigherTangle

open HigherBord HigherCat

variable {n : ℕ} {B : ∀ k, NUpleSimplicialSpace.{0} (k + n)}

/-- The identifications of a family of deloopings with loops, put together over `m` steps. -/
noncomputable def iterateLoopIso (e : ∀ k, B k ≅ (insertIndex k n).op ⋙ B (k + 1)) (k : ℕ) :
    ∀ m, B k ≅ (insertOnes n k m).op ⋙ B (k + m)
  | 0 => Iso.refl _
  | m + 1 => iterateLoopIso e k m ≪≫ Functor.isoWhiskerLeft (insertOnes n k m).op (e (k + m))

/-- The first of `m + 1` steps may be taken apart instead of the last. -/
theorem iterateLoopIso_succ (e : ∀ k, B k ≅ (insertIndex k n).op ⋙ B (k + 1)) (k m : ℕ) :
    (e k).hom ≫ Functor.whiskerLeft (insertIndex k n).op (iterateLoopIso e (k + 1) m).hom ≫
        eqToHom (insertIndex_comp_insertOnes k B m) = (iterateLoopIso e k (m + 1)).hom := by
  induction m with
  | zero =>
    ext K : 2
    simp [iterateLoopIso, insertOnes]
  | succ m ih =>
    have h := whiskerLeft_insertIndex_insertOnes k (fun a => (e a).hom) m
    have h₁ : Functor.whiskerLeft (insertIndex k n).op (iterateLoopIso e (k + 1) (m + 1)).hom =
        Functor.whiskerLeft (insertIndex k n).op (iterateLoopIso e (k + 1) m).hom ≫
          Functor.whiskerLeft (insertIndex k n).op
            (Functor.whiskerLeft (insertOnes n (k + 1) m).op (e (k + 1 + m)).hom) := rfl
    have h₂ : (iterateLoopIso e k (m + 2)).hom = (iterateLoopIso e k (m + 1)).hom ≫
      Functor.whiskerLeft (insertOnes n k (m + 1)).op (e (k + (m + 1))).hom := rfl
    rw [h₂, ← ih, h₁]
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h))

/-- The inverse form of `HigherTangle.iterateLoopIso_succ`. -/
theorem iterateLoopIso_succ_inv (e : ∀ k, B k ≅ (insertIndex k n).op ⋙ B (k + 1)) (k m : ℕ) :
    eqToHom (insertIndex_comp_insertOnes k B m) ≫ (iterateLoopIso e k (m + 1)).inv ≫ (e k).hom =
      Functor.whiskerLeft (insertIndex k n).op (iterateLoopIso e (k + 1) m).inv := by
  have h : e k ≪≫ Functor.isoWhiskerLeft (insertIndex k n).op (iterateLoopIso e (k + 1) m) ≪≫
      eqToIso (insertIndex_comp_insertOnes k B m) = iterateLoopIso e k (m + 1) :=
    Iso.ext (iterateLoopIso_succ e k m)
  rw [← h]
  simp

/-- The identification of the colimit with loops shifts the stages by one. -/
theorem ι_colimitLoopIso_inv (n k m : ℕ) :
    Functor.whiskerLeft (insertIndex k n).op (colimit.ι (loopedSequence n (k + 1)) m) ≫
        (colimitLoopIso n k).inv =
      eqToHom (insertIndex_comp_insertOnes k (Tang 0 · n) m) ≫
        colimit.ι (loopedSequence n k) (m + 1) := by
  have := succ_functor_final
  let W := (Functor.whiskeringLeft _ _ SSet.{0}).obj (insertIndex k n).op
  change W.map (colimit.ι (loopedSequence n (k + 1)) m) ≫ _ = _
  refine (ι_preservesColimitIso_hom_assoc W (loopedSequence n (k + 1)) m _).trans ?_
  refine (HasColimit.isoOfNatIso_ι_hom_assoc _ _ _).trans ?_
  exact congrArg (_ ≫ ·) (Functor.Final.ι_colimitIso_hom
    (monotone_id.add_const 1 : Monotone fun j : ℕ => j + 1).functor (loopedSequence n k) m)

/-- The maps of the stages to a family of deloopings to which the tangles map. -/
noncomputable def loopedCocone (e : ∀ k, B k ≅ (insertIndex k n).op ⋙ B (k + 1))
    (f : ∀ k, Tang 0 k n ⟶ B k)
    (hf : ∀ k, f k ≫ (e k).hom =
      Tang.stabilisationDelooped k n ≫ Functor.whiskerLeft (insertIndex k n).op (f (k + 1)))
    (k : ℕ) : Cocone (loopedSequence n k) where
  pt := B k
  ι := NatTrans.ofSequence (F := loopedSequence n k) (G := (Functor.const ℕ).obj (B k))
    (fun m => Functor.whiskerLeft (insertOnes n k m).op (f (k + m)) ≫ (iterateLoopIso e k m).inv)
    fun m => by
      simp only [loopedSequence, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      have h := congrArg (Functor.whiskerLeft (insertOnes n k m).op) (hf (k + m))
      rw [Functor.whiskerLeft_comp, Functor.whiskerLeft_comp] at h
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (iterateLoopIso e k (m + 1)).inv) h.symm).trans
          (Eq.trans ?_ (Category.comp_id _).symm))
      refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
      exact (Functor.isoWhiskerLeft (insertOnes n k m).op (e (k + m))).hom_inv_id_assoc _

namespace framedCobordisms

/-- The map of the framed cobordism category to a family of deloopings to which the tangles
map. -/
noncomputable def desc (e : ∀ k, B k ≅ (insertIndex k n).op ⋙ B (k + 1))
    (f : ∀ k, Tang 0 k n ⟶ B k)
    (hf : ∀ k, f k ≫ (e k).hom =
      Tang.stabilisationDelooped k n ≫ Functor.whiskerLeft (insertIndex k n).op (f (k + 1)))
    (k : ℕ) : (framedCobordisms n).1 k ⟶ B k :=
  colimit.desc _ (loopedCocone e f hf k)

section desc

variable {e : ∀ k, B k ≅ (insertIndex k n).op ⋙ B (k + 1)} {f : ∀ k, Tang 0 k n ⟶ B k}
  (hf : ∀ k, f k ≫ (e k).hom =
    Tang.stabilisationDelooped k n ≫ Functor.whiskerLeft (insertIndex k n).op (f (k + 1)))

/-- On the tangles it is the given map. -/
theorem ι_desc (k : ℕ) : colimit.ι (loopedSequence n k) 0 ≫ desc e f hf k = f k :=
  (colimit.ι_desc _ _).trans (Category.comp_id _)

/-- It respects the identifications with loops. -/
theorem hom_desc (k : ℕ) :
    ((framedCobordisms n).2 k).hom ≫
      Functor.whiskerLeft (insertIndex k n).op (desc e f hf (k + 1)) =
        desc e f hf k ≫ (e k).hom := by
  refine (Iso.eq_inv_comp ((framedCobordisms n).2 k)).mp ?_
  let W := (Functor.whiskeringLeft _ _ SSet.{0}).obj (insertIndex k n).op
  refine (isColimitOfPreserves W (colimit.isColimit (loopedSequence n (k + 1)))).hom_ext
    fun j => ?_
  have h₁ := congrArg W.map (colimit.ι_desc (loopedCocone e f hf (k + 1)) j)
  rw [W.map_comp] at h₁
  refine h₁.trans ?_
  have h₂ := congrArg (· ≫ colimit.desc _ (loopedCocone e f hf k) ≫ (e k).hom)
    (ι_colimitLoopIso_inv n k j)
  refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans h₂).symm
  have h₃ := congrArg (· ≫ (e k).hom) (colimit.ι_desc (loopedCocone e f hf k) (j + 1))
  have h₄ := congrArg (· ≫ (iterateLoopIso e k (j + 1)).inv ≫ (e k).hom)
    (whiskerLeft_insertIndex_insertOnes k f j)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (h₃.trans (Category.assoc _ _ _))))).symm
  refine Eq.trans ?_ (h₄.trans (Category.assoc _ _ _))
  exact (congrArg (Functor.whiskerLeft (insertIndex k n).op
    (Functor.whiskerLeft (insertOnes n (k + 1) j).op (f (k + 1 + j))) ≫ ·)
      (iterateLoopIso_succ_inv e k j).symm).trans (Category.assoc _ _ _).symm

end desc

/-- Maps of families out of the framed cobordism category agree if they do on the tangles. -/
theorem hom_ext (e : ∀ k, B k ≅ (insertIndex k n).op ⋙ B (k + 1))
    {g g' : ∀ k, (framedCobordisms n).1 k ⟶ B k}
    (hg : ∀ k, ((framedCobordisms n).2 k).hom ≫
      Functor.whiskerLeft (insertIndex k n).op (g (k + 1)) = g k ≫ (e k).hom)
    (hg' : ∀ k, ((framedCobordisms n).2 k).hom ≫
      Functor.whiskerLeft (insertIndex k n).op (g' (k + 1)) = g' k ≫ (e k).hom)
    (h : ∀ k, colimit.ι (loopedSequence n k) 0 ≫ g k = colimit.ι (loopedSequence n k) 0 ≫ g' k) :
    g = g' := by
  have step : ∀ {g : ∀ k, (framedCobordisms n).1 k ⟶ B k}
      (_ : ∀ k, ((framedCobordisms n).2 k).hom ≫
        Functor.whiskerLeft (insertIndex k n).op (g (k + 1)) = g k ≫ (e k).hom) (k m : ℕ),
      colimit.ι (loopedSequence n k) (m + 1) ≫ g k =
        eqToHom (insertIndex_comp_insertOnes k (Tang 0 · n) m).symm ≫
          Functor.whiskerLeft (insertIndex k n).op
            (colimit.ι (loopedSequence n (k + 1)) m ≫ g (k + 1)) ≫ (e k).inv := by
    intro g hg k m
    have h₁ : Functor.whiskerLeft (insertIndex k n).op (g (k + 1)) ≫ (e k).inv =
        ((framedCobordisms n).2 k).inv ≫ g k := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact hg k
    have h₂ := congrArg (· ≫ g k) (ι_colimitLoopIso_inv n k m)
    refine Eq.symm ((congrArg (_ ≫ ·) ((congrArg (· ≫ (e k).inv)
      (Functor.whiskerLeft_comp _ _ _)).trans ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
          (h₂.trans (Category.assoc _ _ _))))))).trans ?_)
    exact (eqToHom_trans_assoc _ _ _).trans (Category.id_comp _)
  have key : ∀ m k, colimit.ι (loopedSequence n k) m ≫ g k =
      colimit.ι (loopedSequence n k) m ≫ g' k := by
    intro m
    induction m with
    | zero => exact h
    | succ m ih =>
      exact fun k => (step hg k m).trans
        ((congrArg (fun x => _ ≫ Functor.whiskerLeft _ x ≫ _) (ih (k + 1))).trans
          (step hg' k m).symm)
  exact funext fun k => colimit.hom_ext fun m => key m k

end framedCobordisms

end HigherTangle

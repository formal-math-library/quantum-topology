import Canon.CobordismLurie.AnyUniverse
import Canon.HigherCat.InvertibleTheory
import Canon.Lemmas.Bordism.Higher.LabelTheory

/-!
# The theories of labels on lifted bordisms

The theory that records where the labels in an open and closed set occur, as a theory on the lifted
bordisms.  Its target is a symmetric monoidal 2-category.

## Main definitions

* `StandardForms.AnySize.labelTheory F E n hU`: this theory.

## Main results

* `HigherBord.isInvertible_labelTrans_iff`: the 1-morphisms with an invertible value, before
  lifting.
* `StandardForms.AnySize.isInvertible_labelTheory_iff`: where its values are invertible.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat HigherBord CobordismLurie

noncomputable section

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {U : Set X}

namespace HigherBord

/-- The value at a 1-morphism without points over its ends is invertible exactly when the
1-morphism has no label in `U`. -/
theorem isInvertible_labelTrans_iff (hU : IsClopen U)
    (p : (((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌)
    (hp : ∀ y ∈ GraphInf.support F E (p.1.2 0),
      (p.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0) :
    IsInvertible ((zeroSquareGamma.obj (1 : ℕ)).cellLine 1)
        ((((labelTrans F E n hU).app (1 : ℕ)).app _).app (op ⦋0⦌) p) ↔
      ∀ z ∈ p.1.2 0, z.2.proj ∉ U := by
  have key := ((isCompleteSegalSpace_comp_discrete_iff_forall_isInvertible (zeroSquareCol 1 0)).1
    (isCompleteSegalSpace_zeroSquareCol_zero 1)).2
      (MonoidChain.ofTuple (StableStrTuple.labelSquare p hU))
  refine key.trans ⟨?_, ?_⟩
  · rintro ⟨v, hv⟩ z hz hzU
    have h01 := congrArg (fun c : MonoidChain (ZeroLineSquare 1 0) 1 => (c.1 0 1).val 0 1 0 0) hv
    have h00 := congrArg (fun c : MonoidChain (ZeroLineSquare 1 0) 1 => (c.1 0 1).val 0 0 0 0) hv
    have hstep := MonoidChain.ofTuple_step (StableStrTuple.labelSquare p hU) (0 : Fin 1)
    have h := (congrArg (fun s : ZeroLineSquare 1 0 => s.val 0 1 0 0) hstep).symm.trans
      (h01.symm.trans (h00.trans (congrArg (fun s : ZeroLineSquare 1 0 => s.val 0 0 0 0) hstep)))
    refine (StableStrTuple.labelSquare_val_eq_true_iff p hU 0 (Fin.zero_le _) le_rfl).1
      (h.trans ((StableStrTuple.labelSquare_val_eq_true_iff p hU 0 le_rfl le_rfl).2 ?_)) ?_
    · rintro ⟨y, hy, -, hbox⟩
      have h0 := (hbox 0).2
      rw [Subsingleton.elim y.1.1.2.2 (ExtSimplex.vertex 0)] at h0
      exact absurd h0 (hp y.1.1 ⟨y, hy, rfl⟩).not_gt
    · obtain ⟨⟨r, hr⟩, -⟩ := p.2
      obtain ⟨σ, hI, hG⟩ := hr 0
      rw [← hG] at hz
      obtain ⟨q, rfl⟩ := hz
      have hbox := σ.subset_box _ q.2.1
      rw [hI] at hbox
      refine ⟨_, hG ▸ ⟨q, rfl⟩, hzU, Fin.forall_fin_two.2 ⟨hbox 0, hbox 1⟩⟩
  · intro h
    have h1 : StableStrTuple.labelSquare p hU = 1 := funext fun β => by
      obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      refine ZeroLineSquare.ext (funext fun a => funext fun b => funext fun u => funext fun v => ?_)
      classical
      exact decide_eq_true fun ⟨z, hz, hzU, _⟩ => h z hz hzU
    rw [h1]
    refine ⟨MonoidChain.ofTuple 1, MonoidChain.ext_steps fun β => ?_⟩
    refine Eq.trans ?_ (MonoidChain.ofTuple_step _ β).symm
    exact (congrArg (ZeroLineSquare.reindex _ _) (MonoidChain.ofTuple_step _ β)).trans (map_one _)

end HigherBord

namespace StandardForms.AnySize

variable (F E n) in
/-- The theory on lifted bordisms that records where the labels in `U` occur. -/
def labelTheory (hU : IsClopen U) :
    (symmMonoidalFun (liftGamma.{0} (PBordStrGamma F E n (1 + 1))) zeroSquareGamma).Obj :=
  symmMonoidalFun.ofNatTrans
    ({ app := fun _ => { app := fun _ => { app := fun _ => ↾ULift.down } } } ≫
      labelTrans F E n hU)

/-- The value at a 1-morphism without points over its ends is invertible exactly when the
1-morphism has no label in `U`. -/
theorem isInvertible_labelTheory_iff (hU : IsClopen U)
    (p : (((PBordStrGamma F E n (1 + 1)).obj (1 : ℕ)).obj
      (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌)))) _⦋0⦌)
    (hp : ∀ y ∈ GraphInf.support F E (p.1.2 0),
      (p.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0) :
    IsInvertible ((zeroSquareGamma.obj (1 : ℕ)).cellLine 1)
        ((symmMonoidalFun.evalAt (A := liftGamma.{0} (PBordStrGamma F E n (1 + 1))) zeroSquareGamma
          (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))) (ULift.up p)).app (op ⦋0⦌)
            (labelTheory F E n hU)) ↔ ∀ z ∈ p.1.2 0, z.2.proj ∉ U := by
  have e : (symmMonoidalFun.evalAt (A := liftGamma.{0} (PBordStrGamma F E n (1 + 1)))
      zeroSquareGamma (op ((cellIndexFunctor 1 (1 + 1)).obj (⦋1⦌, ⦋0⦌))) (ULift.up p)).app (op ⦋0⦌)
        (labelTheory F E n hU) = (((labelTrans F E n hU).app (1 : ℕ)).app _).app (op ⦋0⦌) p :=
    coherentNat.evalAt_ofNatTrans _ _ _
  exact (iff_of_eq (congrArg (IsInvertible ((zeroSquareGamma.obj (1 : ℕ)).cellLine 1)) e)).trans
    (isInvertible_labelTrans_iff hU p hp)

end StandardForms.AnySize

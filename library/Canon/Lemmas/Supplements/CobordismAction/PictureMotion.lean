import Canon.CobordismSingularities.NaturalHomotopy
import Canon.Lemmas.Bordism.Higher.ShiftPath
import Canon.Lemmas.Supplements.CobordismAction.PictureBord

/-!
# Motions of framed bordisms with pictures

A simplex of the interval is a monotone map of vertices to `{0, 1}`.  It gives a time for every
parameter: the value of its affine extension, smoothed so that it stays in `[0, 1]` on the extended
simplex.  An operation on the bordisms with pictures that depends on such a
time and commutes with all structure maps is a natural homotopy between its values at the times `0`
and `1`.

## Main definitions

* `Supplements.motionTime θ`: the time of a simplex of the interval.
* `Supplements.PictureMotion J`: the operations on `Supplements.PictureTuple J`.

## Main results

* `Supplements.PictureMotion.areNaturallyHomotopic`: a motion joins its ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherFusion HigherCat
open scoped ContDiff

noncomputable section

namespace Supplements

variable {l l' m m' : ℕ} {k k' : Fin 3 → ℕ} {J : Cell}

/-- The time of a simplex of the interval: the smooth step of the affine function that it is on the
parameters. -/
def motionTime (θ : Fin (l + 1) →o Fin 2) (s : ExtSimplex l) : ℝ :=
  ExtSimplex.stepTime (fun i => ((θ i : ℕ) : ℝ)) s

/-- The time of a simplex of the interval, as a function on the space around the parameters. -/
def ambientTime (θ : Fin (l + 1) →o Fin 2) (v : Fin (l + 1) → ℝ) : ℝ :=
  Real.smoothTransition (∑ i, v i * ((θ i : ℕ) : ℝ))

/-- The time is smooth. -/
theorem contDiff_ambientTime (θ : Fin (l + 1) →o Fin 2) : ContDiff ℝ ∞ (ambientTime θ) :=
  Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).mul contDiff_const)

/-- The time is continuous in the parameter. -/
theorem continuous_motionTime (θ : Fin (l + 1) →o Fin 2) : Continuous (motionTime θ) :=
  (contDiff_ambientTime θ).continuous.comp continuous_subtype_val

/-- The extended time lies in the unit interval. -/
theorem ambientTime_mem_Icc (θ : Fin (l + 1) →o Fin 2) (v : Fin (l + 1) → ℝ) :
    ambientTime θ v ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The time at a parameter lies in the unit interval. -/
theorem motionTime_mem_Icc (θ : Fin (l + 1) →o Fin 2) (s : ExtSimplex l) :
    motionTime θ s ∈ Set.Icc (0 : ℝ) 1 :=
  ambientTime_mem_Icc θ s.1

/-- The time of a restricted simplex of the interval. -/
theorem motionTime_comp (θ : Fin (l + 1) →o Fin 2) (f : Fin (l' + 1) →o Fin (l + 1))
    (s : ExtSimplex l') : motionTime (θ.comp f) s = motionTime θ (ExtSimplex.map f s) :=
  (ExtSimplex.stepTime_map f (fun i => ((θ i : ℕ) : ℝ)) s).symm

/-- The time of the first vertex is zero. -/
theorem motionTime_zero (s : ExtSimplex l) :
    motionTime (OrderHom.const (Fin (l + 1)) (0 : Fin 2)) s = 0 := by
  refine (congrArg (ExtSimplex.stepTime · s) (funext fun i => ?_)).trans
    (ExtSimplex.stepTime_zero s)
  exact Nat.cast_zero

/-- The time of the second vertex is one. -/
theorem motionTime_one (s : ExtSimplex l) :
    motionTime (OrderHom.const (Fin (l + 1)) (1 : Fin 2)) s = 1 := by
  refine (congrArg (ExtSimplex.stepTime · s) (funext fun i => ?_)).trans
    (ExtSimplex.stepTime_one s)
  exact Nat.cast_one

/-- The parameter of a path, from zero at its beginning to one at its end. -/
def ramp : (Fin 2 → ℝ) → ℝ :=
  ambientTime OrderHom.id

/-- The parameter of a path is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp :=
  contDiff_ambientTime _

/-- The parameter of a path lies in the unit interval. -/
theorem ramp_mem_Icc (s : Fin 2 → ℝ) : ramp s ∈ Set.Icc (0 : ℝ) 1 :=
  ambientTime_mem_Icc _ s

/-- The parameter at the ends of a path. -/
theorem ramp_vertex (f : Fin (0 + 1) →o Fin (1 + 1)) (s : ExtSimplex 0) :
    ramp (ExtSimplex.pushforward f s.1) = ((f 0 : ℕ) : ℝ) := by
  refine (motionTime_comp OrderHom.id f s).symm.trans ?_
  obtain ⟨j, hj⟩ : ∃ j, f 0 = j := ⟨_, rfl⟩
  have hf : OrderHom.id.comp f = OrderHom.const (Fin 1) j :=
    OrderHom.ext _ _ (funext fun i => (congrArg f (Subsingleton.elim (α := Fin 1) i 0)).trans hj)
  rw [hf, hj]
  match j with
  | 0 => exact (motionTime_zero s).trans Nat.cast_zero.symm
  | 1 => exact (motionTime_one s).trans Nat.cast_one.symm

variable (J) in
/-- The operations on the bordisms with pictures to the cell `J` that depend on a simplex of the
interval and commute with the structure maps. -/
structure PictureMotion where
  /-- The moved simplex. -/
  move {m : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (θ : Fin (l + 1) →o Fin 2) (q : PictureTuple J m k l) :
    PictureTuple J m k l
  /-- The operation commutes with the restriction of parameters. -/
  spatial {m : ℕ} {k : Fin 3 → ℕ} {l l' : ℕ} (f : Fin (l' + 1) →o Fin (l + 1))
    (θ : Fin (l + 1) →o Fin 2) (q : PictureTuple J m k l) :
    (move θ q).spatial f = move (θ.comp f) (q.spatial f)
  /-- The operation commutes with the selection of intervals. -/
  reindex {m : ℕ} {k k' : Fin 3 → ℕ} {l : ℕ} (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1))
    (θ : Fin (l + 1) →o Fin 2) (q : PictureTuple J m k l) :
    (move θ q).reindex g = move θ (q.reindex g)
  /-- The operation commutes with unions. -/
  gamma {m m' : ℕ} {k : Fin 3 → ℕ} {l : ℕ} (f : Fin (m + 1) → Fin (m' + 1))
    (θ : Fin (l + 1) →o Fin 2) (q : PictureTuple J m k l) :
    (move θ q).gamma f = move θ (q.gamma f)

namespace PictureMotion

variable (M : PictureMotion J)

/-- The moved bordisms at the time of a vertex of the interval. -/
def atVertex (i : Fin 2) : pictureGamma J ⟶ pictureGamma J where
  app N :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom (M.move (OrderHom.const _ i))
          naturality := fun L L' e => by
            ext q : 3
            exact (M.spatial e.unop.toOrderHom (OrderHom.const _ i) q).symm }
      naturality := fun K K' g => by
        ext L q : 4
        exact (M.reindex (fun i => (g.unop i).toOrderHom) _ q).symm }
  naturality N N' f := by
    ext K L q : 6
    exact (M.gamma f.hom.toFun _ q).symm

/-- The homotopy on one pointed set and one level. -/
def homotopy (N : SegalGamma) (K : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.Homotopy (((M.atVertex 0).app N).app K) (((M.atVertex 1).app N).app K) where
  h :=
    { app := fun L => TypeCat.ofHom fun p =>
        M.move (SSet.stdSimplex.objEquiv p.2).toOrderHom p.1
      naturality := fun L L' e => by
        ext p : 3
        exact (M.spatial e.unop.toOrderHom (SSet.stdSimplex.objEquiv p.2).toOrderHom p.1).symm }
  h₀ := by
    ext L x
    rfl
  h₁ := by
    ext L x
    rfl
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **A motion joins its ends.** The values of an operation at the two ends of the interval are
homotopic, naturally in the pointed sets and the levels. -/
theorem areNaturallyHomotopic :
    CobordismSingularities.AreNaturallyHomotopic (Functor.uncurry.map (M.atVertex 0))
      (Functor.uncurry.map (M.atVertex 1)) := by
  refine .rel _ _ ⟨fun d => M.homotopy d.1 d.2, fun d d' e => ?_⟩
  refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact (M.reindex (fun i => (e.2.unop i).toOrderHom) _ _).symm.trans
    (congrArg (PictureTuple.reindex fun i => (e.2.unop i).toOrderHom)
      (M.gamma e.1.hom.toFun _ p.1).symm)

end PictureMotion

end Supplements

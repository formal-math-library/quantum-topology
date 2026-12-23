import Canon.Lemmas.StableHomotopy.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Algebra.Algebra

/-!
# The path spectrum and homotopies of maps of spectra

For a spectrum `Y` the path spectrum `Y^I` has the spaces `C(I, Y_n)` of free paths, based at the
constant paths, with the structure maps of `Y` applied pointwise.  Evaluation at a time `t` is a
map of spectra `Y^I → Y`, and the constant paths give a map `Y → Y^I`, which is a weak
equivalence.  A homotopy between two maps of spectra `f g : A → Y` is a map `A → Y^I` that is `f`
at time `0` and `g` at time `1`; homotopic maps have the same image in the homotopy category
`ho S`, and under every functor that inverts the weak equivalences.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

namespace SequentialSpectrum

variable (Y : SequentialSpectrum.{u})

/-- The path spectrum `Y^I`: its `n`-th space is the space `C(I, Y_n)` of free paths in `Y_n`
with the compact-open topology, based at the constant path; its structure maps apply those of `Y`
at each time of a path. -/
abbrev pathSpectrum : SequentialSpectrum.{u} where
  space n := C(I, Y.space n)
  base n := ContinuousMap.const I (Y.base n)
  structMap n := ContinuousMap.curry
    ((Y.structMap n).comp ⟨fun q : (I × C(I, Y.space n)) × I => (q.1.1, q.1.2 q.2),
      (continuous_fst.comp continuous_fst).prodMk
        (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩)
  structMap_zero n p := ContinuousMap.ext fun r => Y.structMap_zero n (p r)
  structMap_one n p := ContinuousMap.ext fun r => Y.structMap_one n (p r)
  structMap_base n t := ContinuousMap.ext fun _ => Y.structMap_base n t

@[simp]
theorem pathSpectrum_structMap_apply (n : ℕ) (s : I) (p : C(I, Y.space n)) (r : I) :
    (Y.pathSpectrum.structMap n (s, p) : C(I, Y.space (n + 1))) r = Y.structMap n (s, p r) := rfl

@[simp]
theorem pathSpectrum_base_apply (n : ℕ) (r : I) :
    (Y.pathSpectrum.base n : C(I, Y.space n)) r = Y.base n := rfl

/-- Evaluation of paths at the time `t`, a map of spectra `Y^I → Y`. -/
def pathEval (t : I) : Y.pathSpectrum ⟶ Y where
  app _ := ⟨fun p => p t, continuous_eval_const t⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

@[simp]
theorem pathEval_app_apply (t : I) (n : ℕ) (p : C(I, Y.space n)) :
    Hom.app (Y.pathEval t) n p = p t := rfl

/-- The constant paths, a map of spectra `Y → Y^I`. -/
def pathConst : Y ⟶ Y.pathSpectrum where
  app _ := ⟨fun y => ContinuousMap.const I y, ContinuousMap.continuous_const'⟩
  app_base _ := rfl
  app_structMap _ _ _ := ContinuousMap.ext fun _ => rfl

@[simp]
theorem pathConst_app_apply (n : ℕ) (y : Y.space n) (r : I) :
    (Hom.app Y.pathConst n y : C(I, Y.space n)) r = y := rfl

/-- Evaluating a constant path gives back the point. -/
@[simp, reassoc]
theorem pathConst_pathEval (t : I) : Y.pathConst ≫ Y.pathEval t = 𝟙 Y := rfl

/-- A loop in the space of paths of `Y_n` is homotopic to the loop of constant paths at its
initial points: the paths are contracted to their initial points. -/
theorem pathConst_mapLoop_pathEval_homotopic (k : ℕ) {m : ℕ}
    (γ : GenLoop (Fin m) (Y.pathSpectrum.space k) (Y.pathSpectrum.base k)) :
    GenLoop.Homotopic (Y.pathConst.mapLoop k ((Y.pathEval 0).mapLoop k γ)) γ := by
  have hγ : ∀ y ∈ Cube.boundary (Fin m), ∀ r : I, (γ y : C(I, Y.space k)) r = Y.base k :=
    fun y hy r => congrArg (fun p : C(I, Y.space k) => p r) (γ.2 y hy)
  let F : C((I × (Fin m → I)) × I, Y.space k) :=
    ⟨fun q => (γ q.1.2 : C(I, Y.space k)) (q.1.1 * q.2),
      continuous_eval.comp ((γ.1.continuous.comp (continuous_snd.comp continuous_fst)).prodMk
        ((continuous_fst.comp continuous_fst).mul continuous_snd))⟩
  refine ⟨{
    toFun := F.curry
    continuous_toFun := F.curry.continuous
    map_zero_left := fun y => ContinuousMap.ext fun r => ?_
    map_one_left := fun y => ContinuousMap.ext fun r => ?_
    prop' := fun t y hy => ContinuousMap.ext fun r => ?_ }⟩
  · show (γ y : C(I, Y.space k)) (0 * r) = (γ y : C(I, Y.space k)) 0
    rw [zero_mul]
  · show (γ y : C(I, Y.space k)) (1 * r) = (γ y : C(I, Y.space k)) r
    rw [one_mul]
  · show (γ y : C(I, Y.space k)) (t * r) = (γ y : C(I, Y.space k)) 0
    rw [hγ y hy, hγ y hy]

/-- The map of constant paths induces bijections on the homotopy groups of all levels: its
inverse is induced by the evaluation at time `0`. -/
theorem pathConst_mapHomotopyGroup_bijective (k m : ℕ) [Nonempty (Fin m)] :
    Function.Bijective (Y.pathConst.mapHomotopyGroup k m) := by
  refine Function.bijective_iff_has_inverse.2 ⟨(Y.pathEval 0).mapHomotopyGroup k m, fun x => ?_,
    fun x => ?_⟩
  · rw [← Hom.mapHomotopyGroup_comp, pathConst_pathEval, Hom.mapHomotopyGroup_id]
  · induction x using Quotient.inductionOn with
    | _ γ => exact Quotient.sound (Y.pathConst_mapLoop_pathEval_homotopic k γ)

/-- The map `Y → Y^I` of constant paths is a weak equivalence. -/
theorem weakEquivalences_pathConst : weakEquivalences Y.pathConst :=
  weakEquivalences_of_bijective _ fun k m _ => Y.pathConst_mapHomotopyGroup_bijective k m

/-- Every functor that inverts the weak equivalences identifies the evaluations of the path
spectrum at any two times: both are inverse to the image of the map of constant paths. -/
theorem map_pathEval_eq {D : Type*} [Category D] (F : SequentialSpectrum.{u} ⥤ D)
    (hF : weakEquivalences.{u}.IsInvertedBy F) (s t : I) :
    F.map (Y.pathEval s) = F.map (Y.pathEval t) := by
  have : IsIso (F.map Y.pathConst) := hF _ Y.weakEquivalences_pathConst
  rw [← cancel_epi (F.map Y.pathConst), ← F.map_comp, ← F.map_comp, pathConst_pathEval,
    pathConst_pathEval]

variable {Y} {A : SequentialSpectrum.{u}}

/-- A homotopy between two maps of spectra `f g : A → Y`: a map of spectra `A → Y^I` into the
path spectrum whose evaluation at time `0` is `f` and whose evaluation at time `1` is `g`. -/
structure Homotopy (f g : A ⟶ Y) where
  /-- The map into the path spectrum. -/
  hom : A ⟶ Y.pathSpectrum
  /-- The homotopy starts at `f`. -/
  eval_zero : hom ≫ Y.pathEval 0 = f
  /-- The homotopy ends at `g`. -/
  eval_one : hom ≫ Y.pathEval 1 = g

namespace Homotopy

variable {f g : A ⟶ Y}

/-- A homotopy of maps of spectra from maps `H_n : A_n × I → Y_n` that preserve the base points,
commute with the structure maps at each time, and restrict to `f` and `g` at the times `0` and
`1`. -/
def ofLevelwise (H : ∀ n, C(A.space n × I, Y.space n))
    (hbase : ∀ n r, H n (A.base n, r) = Y.base n)
    (hstruct : ∀ n s x r, H (n + 1) (A.structMap n (s, x), r) = Y.structMap n (s, H n (x, r)))
    (h0 : ∀ n x, H n (x, 0) = Hom.app f n x) (h1 : ∀ n x, H n (x, 1) = Hom.app g n x) :
    Homotopy f g where
  hom :=
    { app := fun n => (H n).curry
      app_base := fun n => ContinuousMap.ext fun r => hbase n r
      app_structMap := fun n s x => ContinuousMap.ext fun r => hstruct n s x r }
  eval_zero := hom_ext fun n x => h0 n x
  eval_one := hom_ext fun n x => h1 n x

/-- Homotopic maps of spectra have the same image under every functor that inverts the weak
equivalences. -/
theorem map_eq (h : Homotopy f g) {D : Type*} [Category D] (F : SequentialSpectrum.{u} ⥤ D)
    (hF : weakEquivalences.{u}.IsInvertedBy F) : F.map f = F.map g := by
  have h0 := congrArg F.map h.eval_zero
  have h1 := congrArg F.map h.eval_one
  rw [F.map_comp] at h0 h1
  rw [← h0, ← h1, Y.map_pathEval_eq F hF 0 1]

/-- Homotopic maps of spectra are equal in the homotopy category `ho S`. -/
theorem eq_in_ho (h : Homotopy f g) : toHomotopyCategory.map f = toHomotopyCategory.map g :=
  h.map_eq _ weakEquivalences.Q_inverts

end Homotopy

end SequentialSpectrum

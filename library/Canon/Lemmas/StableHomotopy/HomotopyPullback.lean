import Canon.Lemmas.StableHomotopy.FiberSequence
import Canon.Lemmas.StableHomotopy.HomotopyRetract

/-!
# The homotopy pullback of two maps of spectra

For maps of spectra `f : X → Z` and `g : Y → Z` the homotopy pullback has as `n`-th space the
space of triples of a point `x` of `X_n`, a point `y` of `Y_n` and a path in `Z_n` from `f_n x`
to `g_n y`.  It projects to `X` and to `Y`, the two composites to `Z` are homotopic, and a pair
of maps `A → X` and `A → Y` with a homotopy between the composites to `Z` gives a map from `A`
to the homotopy pullback.

The main result is that the base change of a weak equivalence is a weak equivalence: if `f` is a
weak equivalence, so is the projection of the homotopy pullback to `Y`.  The homotopy fibre of
that projection is deformed into the homotopy fibre of `f`, by running the path that contracts
the point of `Y` into the path of `Z`; the homotopy groups of the homotopy fibre of `f` are
trivial.

## Main results

* `SequentialSpectrum.homotopyPullback f g`, with `homotopyPullbackFst`, `homotopyPullbackSnd`,
  `homotopyPullbackPath` and `homotopyPullbackLift`.
* `SequentialSpectrum.weakEquivalences_homotopyPullbackSnd`: the base change of a weak
  equivalence is a weak equivalence.
-/

universe u

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace ContinuousMap

variable (Z : Type*) [TopologicalSpace Z]

/-- The space of pairs of paths of which the first ends where the second starts. -/
abbrev ComposablePaths : Type _ :=
  {q : C(I, Z) × C(I, Z) // q.1 1 = q.2 0}

/-- The path `α` followed by the initial segment of length `s` of the path `β`, at the speed
`1 + s`: it is `α` for `s = 0` and the concatenation of `α` and `β` for `s = 1`. -/
def concatSpeed : C(ComposablePaths Z × I, C(I, Z)) :=
  ContinuousMap.curry
    ⟨fun q : (ComposablePaths Z × I) × I =>
      if (q.2 : ℝ) * (1 + q.1.2) ≤ 1 then
        q.1.1.1.1 (Set.projIcc 0 1 zero_le_one ((q.2 : ℝ) * (1 + q.1.2)))
      else q.1.1.1.2 (Set.projIcc 0 1 zero_le_one ((q.2 : ℝ) * (1 + q.1.2) - 1)), by
      have hr : Continuous fun q : (ComposablePaths Z × I) × I => (q.2 : ℝ) * (1 + q.1.2) :=
        (continuous_subtype_val.comp continuous_snd).mul (continuous_const.add
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))
      refine Continuous.if_le ?_ ?_ hr continuous_const ?_
      · exact continuous_eval.comp ((continuous_fst.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))).prodMk
            ((continuous_projIcc (h := zero_le_one)).comp hr))
      · exact continuous_eval.comp ((continuous_snd.comp (continuous_subtype_val.comp
          (continuous_fst.comp continuous_fst))).prodMk
            ((continuous_projIcc (h := zero_le_one)).comp (hr.sub continuous_const)))
      · intro q hq
        simp only [hq, sub_self]
        rw [Set.projIcc_right, Set.projIcc_left]
        exact q.1.1.2⟩

variable {Z}

/-- The formula for the values of the concatenation at speed `1 + s`. -/
theorem concatSpeed_apply (q : ComposablePaths Z) (s t : I) :
    concatSpeed Z (q, s) t =
      if (t : ℝ) * (1 + s) ≤ 1 then q.1.1 (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (1 + s)))
      else q.1.2 (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (1 + s) - 1)) := rfl

/-- At `s = 0` the concatenation is the first path. -/
theorem concatSpeed_zero (q : ComposablePaths Z) : concatSpeed Z (q, 0) = q.1.1 := by
  ext t
  rw [concatSpeed_apply, if_pos (by simpa using t.2.2)]
  congr 1
  simp

/-- The concatenation starts where the first path starts. -/
theorem concatSpeed_apply_zero (q : ComposablePaths Z) (s : I) :
    concatSpeed Z (q, s) 0 = q.1.1 0 := by
  rw [concatSpeed_apply, if_pos (by simp)]
  congr 1
  simp

/-- The concatenation ends at the point of the second path at the time `s`. -/
theorem concatSpeed_apply_one (q : ComposablePaths Z) (s : I) :
    concatSpeed Z (q, s) 1 = q.1.2 s := by
  rw [concatSpeed_apply]
  split_ifs with h
  · have hs : s = 0 := Subtype.ext (le_antisymm (by simpa using h) s.2.1)
    subst hs
    simp [q.2]
  · congr 1
    simp

/-- The final segment of a path `δ` from the time `s` on, run at the speed `1 - s`: it is `δ` for
`s = 0` and the constant path at `δ 1` for `s = 1`. -/
def tailPath : C(C(I, Z) × I, C(I, Z)) :=
  ContinuousMap.curry
    ⟨fun q : (C(I, Z) × I) × I => q.1.1 (unitInterval.symm (unitInterval.symm q.1.2 *
        unitInterval.symm q.2)),
      continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
        (unitInterval.continuous_symm.comp
          ((unitInterval.continuous_symm.comp (continuous_snd.comp continuous_fst)).mul
            (unitInterval.continuous_symm.comp continuous_snd))))⟩

/-- The final segment from the time `0` on is the path. -/
theorem tailPath_zero (δ : C(I, Z)) : tailPath (δ, 0) = δ := by
  ext t
  simp [tailPath]

/-- The final segment from the time `1` on is constant at the end point. -/
theorem tailPath_one_apply (δ : C(I, Z)) (t : I) : tailPath (δ, 1) t = δ 1 := by
  simp [tailPath]

/-- The final segment from the time `s` on starts at the point of the path at the time `s`. -/
theorem tailPath_apply_zero (δ : C(I, Z)) (s : I) : tailPath (δ, s) 0 = δ s := by
  simp [tailPath]

/-- The final segment of a path ends where the path ends. -/
theorem tailPath_apply_one (δ : C(I, Z)) (s : I) : tailPath (δ, s) 1 = δ 1 := by
  simp [tailPath]

end ContinuousMap

namespace SequentialSpectrum

variable {X Y Z : SequentialSpectrum.{u}} (f : X ⟶ Z) (g : Y ⟶ Z)

/-- The homotopy pullback of two maps of spectra `f : X → Z` and `g : Y → Z`: its `n`-th space
is the space of triples of a point `x` of `X_n`, a point `y` of `Y_n` and a path in `Z_n` from
`f_n x` to `g_n y`; its structure maps apply those of `X` and `Y` to the points and those of `Z`
at each time of the path. -/
abbrev homotopyPullback : SequentialSpectrum.{u} where
  space n := {q : (X.space n × Y.space n) × C(I, Z.space n) //
    q.2 0 = Hom.app f n q.1.1 ∧ q.2 1 = Hom.app g n q.1.2}
  base n := ⟨((X.base n, Y.base n), ContinuousMap.const I (Z.base n)),
    (f.app_base n).symm, (g.app_base n).symm⟩
  structMap n :=
    ⟨fun q => ⟨((X.structMap n (q.1, q.2.1.1.1), Y.structMap n (q.1, q.2.1.1.2)),
        Z.pathSpectrum.structMap n (q.1, q.2.1.2)),
        (congrArg (fun z => Z.structMap n (q.1, z)) q.2.2.1).trans
          (f.app_structMap n q.1 q.2.1.1.1).symm,
        (congrArg (fun z => Z.structMap n (q.1, z)) q.2.2.2).trans
          (g.app_structMap n q.1 q.2.1.1.2).symm⟩,
      Continuous.subtype_mk ((((X.structMap n).continuous.comp (continuous_fst.prodMk
        (continuous_fst.comp (continuous_fst.comp
          (continuous_subtype_val.comp continuous_snd))))).prodMk
        ((Y.structMap n).continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_fst.comp
            (continuous_subtype_val.comp continuous_snd)))))).prodMk
        ((Z.pathSpectrum.structMap n).continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))) _⟩
  structMap_zero n q := Subtype.ext (Prod.ext (Prod.ext (X.structMap_zero n _)
    (Y.structMap_zero n _)) (ContinuousMap.ext fun r => Z.structMap_zero n (q.1.2 r)))
  structMap_one n q := Subtype.ext (Prod.ext (Prod.ext (X.structMap_one n _)
    (Y.structMap_one n _)) (ContinuousMap.ext fun r => Z.structMap_one n (q.1.2 r)))
  structMap_base n t := Subtype.ext (Prod.ext (Prod.ext (X.structMap_base n t)
    (Y.structMap_base n t)) (ContinuousMap.ext fun _ => Z.structMap_base n t))

/-- The projection of the homotopy pullback of `f : X → Z` and `g : Y → Z` to `X`. -/
def homotopyPullbackFst : homotopyPullback f g ⟶ X where
  app _ := ⟨fun q => q.1.1.1, continuous_fst.comp (continuous_fst.comp continuous_subtype_val)⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The projection of the homotopy pullback of `f : X → Z` and `g : Y → Z` to `Y`. -/
def homotopyPullbackSnd : homotopyPullback f g ⟶ Y where
  app _ := ⟨fun q => q.1.1.2, continuous_snd.comp (continuous_fst.comp continuous_subtype_val)⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The paths of the points of the homotopy pullback of `f : X → Z` and `g : Y → Z`, a map to
the path spectrum of `Z`. -/
def homotopyPullbackPath : homotopyPullback f g ⟶ Z.pathSpectrum where
  app _ := ⟨fun q => q.1.2, continuous_snd.comp continuous_subtype_val⟩
  app_base _ := rfl
  app_structMap _ _ _ := rfl

/-- The paths of the homotopy pullback start at the images of the first projections. -/
theorem homotopyPullbackPath_pathEval_zero :
    homotopyPullbackPath f g ≫ Z.pathEval 0 = homotopyPullbackFst f g ≫ f :=
  hom_ext fun _ q => q.2.1

/-- The paths of the homotopy pullback end at the images of the second projections. -/
theorem homotopyPullbackPath_pathEval_one :
    homotopyPullbackPath f g ≫ Z.pathEval 1 = homotopyPullbackSnd f g ≫ g :=
  hom_ext fun _ q => q.2.2

variable {f g} {A : SequentialSpectrum.{u}}

/-- The map into the homotopy pullback of `f : X → Z` and `g : Y → Z` given by maps `a : A → X`
and `b : A → Y` and a homotopy from `a ≫ f` to `b ≫ g`. -/
def homotopyPullbackLift (a : A ⟶ X) (b : A ⟶ Y) (h : A ⟶ Z.pathSpectrum)
    (h₀ : h ≫ Z.pathEval 0 = a ≫ f) (h₁ : h ≫ Z.pathEval 1 = b ≫ g) :
    A ⟶ homotopyPullback f g where
  app n := ⟨fun x => ⟨((Hom.app a n x, Hom.app b n x), Hom.app h n x),
      congrArg (fun φ : A ⟶ Z => Hom.app φ n x) h₀,
      congrArg (fun φ : A ⟶ Z => Hom.app φ n x) h₁⟩,
    Continuous.subtype_mk (((Hom.app a n).continuous.prodMk (Hom.app b n).continuous).prodMk
      (Hom.app h n).continuous) _⟩
  app_base n := Subtype.ext (Prod.ext (Prod.ext (a.app_base n) (b.app_base n)) (h.app_base n))
  app_structMap n t x := Subtype.ext (Prod.ext (Prod.ext (a.app_structMap n t x)
    (b.app_structMap n t x)) (h.app_structMap n t x))

section Fiber

variable (f g)

/-- For a point of the homotopy fibre of the second projection of the homotopy pullback of
`f : X → Z` and `g : Y → Z`, that is, a point `x`, a path `γ` from `f x` to `g y` and a path `δ`
from `y` to the base point, and a time `s`: the path `γ` followed by the image under `g` of the
part of `δ` up to the time `s`. -/
def sndFiberPath (n : ℕ) :
    C((fiber (homotopyPullbackSnd f g)).space n × I, C(I, Z.space n)) :=
  (ContinuousMap.concatSpeed (Z.space n)).comp
    ⟨fun q => (⟨(q.1.1.1.1.2, (Hom.app g n).comp q.1.1.2),
        q.1.1.1.2.2.trans (congrArg (Hom.app g n) q.1.2.1.symm)⟩, q.2),
      (Continuous.subtype_mk ((continuous_snd.comp (continuous_subtype_val.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)))).prodMk
          ((ContinuousMap.continuous_postcomp (Hom.app g n)).comp (continuous_snd.comp
            (continuous_subtype_val.comp continuous_fst)))) _).prodMk continuous_snd⟩

/-- The formula for the path of `sndFiberPath`. -/
theorem sndFiberPath_apply (n : ℕ) (q : (fiber (homotopyPullbackSnd f g)).space n) (s t : I) :
    sndFiberPath f g n (q, s) t =
      if (t : ℝ) * (1 + s) ≤ 1 then
        q.1.1.1.2 (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (1 + s)))
      else Hom.app g n (q.1.2 (Set.projIcc 0 1 zero_le_one ((t : ℝ) * (1 + s) - 1))) := rfl

/-- The map from the homotopy fibre of the second projection of the homotopy pullback of
`f : X → Z` and `g : Y → Z` to the homotopy fibre of `f`: a point `x`, a path `γ` from `f x` to
`g y` and a path `δ` from `y` to the base point go to `x` with the path `γ` followed by the image
of `δ` under `g`. -/
def sndFiberToFiber : fiber (homotopyPullbackSnd f g) ⟶ fiber f where
  app n := ⟨fun q => ⟨(q.1.1.1.1.1, sndFiberPath f g n (q, 1)),
      (ContinuousMap.concatSpeed_apply_zero _ _).trans q.1.1.2.1,
      (ContinuousMap.concatSpeed_apply_one _ _).trans
        ((congrArg (Hom.app g n) q.2.2).trans (g.app_base n))⟩,
    Continuous.subtype_mk ((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val)))).prodMk
        ((sndFiberPath f g n).continuous.comp (continuous_id.prodMk continuous_const))) _⟩
  app_base n := ContinuousMap.MappingFiber.ext rfl fun t => by
    show sndFiberPath f g n (_, 1) t = Z.base n
    rw [sndFiberPath_apply]
    split_ifs
    · rfl
    · exact g.app_base n
  app_structMap n u q := ContinuousMap.MappingFiber.ext rfl fun t => by
    show sndFiberPath f g (n + 1) (_, 1) t = Z.structMap n (u, sndFiberPath f g n (q, 1) t)
    rw [sndFiberPath_apply, sndFiberPath_apply]
    split_ifs
    · rfl
    · exact g.app_structMap n u _

/-- The map from the homotopy fibre of `f` to the homotopy fibre of the second projection of the
homotopy pullback of `f : X → Z` and `g : Y → Z`: a point `x` with a path from `f x` to the base
point is a point of the homotopy pullback over the base point of `Y`. -/
def fiberToSndFiber : fiber f ⟶ fiber (homotopyPullbackSnd f g) where
  app n := ⟨fun q => ⟨(⟨((q.1.1, Y.base n), q.1.2), q.2.1, q.2.2.trans (g.app_base n).symm⟩,
      ContinuousMap.const I (Y.base n)), rfl, rfl⟩,
    Continuous.subtype_mk ((Continuous.subtype_mk (((continuous_fst.comp
      continuous_subtype_val).prodMk continuous_const).prodMk
        (continuous_snd.comp continuous_subtype_val)) _).prodMk continuous_const) _⟩
  app_base _ := rfl
  app_structMap n u _ := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Prod.ext rfl
    (Y.structMap_base n u).symm) rfl)) (ContinuousMap.ext fun _ => (Y.structMap_base n u).symm))

/-- The homotopy fibre of the second projection of the homotopy pullback of `f : X → Z` and
`g : Y → Z` is deformed into the homotopy fibre of `f`: at the time `s`, the path `δ` from `y` to
the base point is cut at `s`, its first part is added to the path of `Z`, and the point `y` moves
along `δ`. -/
def sndFiberHomotopy :
    Homotopy (𝟙 (fiber (homotopyPullbackSnd f g))) (sndFiberToFiber f g ≫ fiberToSndFiber f g) :=
  Homotopy.ofLevelwise
    (fun n => ⟨fun q => ⟨(⟨((q.1.1.1.1.1.1, q.1.1.2 q.2), sndFiberPath f g n q),
        (ContinuousMap.concatSpeed_apply_zero _ _).trans q.1.1.1.2.1,
        ContinuousMap.concatSpeed_apply_one _ _⟩, ContinuousMap.tailPath (q.1.1.2, q.2)),
        ContinuousMap.tailPath_apply_zero _ _,
        (ContinuousMap.tailPath_apply_one _ _).trans q.1.2.2⟩,
      Continuous.subtype_mk ((Continuous.subtype_mk (((continuous_fst.comp (continuous_fst.comp
        (continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          continuous_fst))))).prodMk (continuous_eval.comp ((continuous_snd.comp
            (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))).prodMk
              (sndFiberPath f g n).continuous) _).prodMk
                (ContinuousMap.tailPath.continuous.comp ((continuous_snd.comp
                  (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd))) _⟩)
    (fun n r => by
      refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_)))
        rfl)
      show sndFiberPath f g n (_, r) t = Z.base n
      rw [sndFiberPath_apply]
      split_ifs
      · rfl
      · exact g.app_base n)
    (fun n u q r => by
      refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => ?_)))
        rfl)
      show sndFiberPath f g (n + 1) (_, r) t = Z.structMap n (u, sndFiberPath f g n (q, r) t)
      rw [sndFiberPath_apply, sndFiberPath_apply]
      split_ifs
      · rfl
      · exact g.app_structMap n u _)
    (fun n q => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Prod.ext rfl q.2.1)
      (ContinuousMap.concatSpeed_zero _))) (ContinuousMap.tailPath_zero _)))
    (fun n q => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (Prod.ext rfl q.2.2) rfl))
      (ContinuousMap.ext fun t => (ContinuousMap.tailPath_one_apply _ t).trans q.2.2)))

end Fiber

variable (g) in
/-- The base change of a weak equivalence along any map is a weak equivalence: for a weak
equivalence `f : X → Z` and a map `g : Y → Z` of spectra, the second projection of the homotopy
pullback of `f` and `g` is a weak equivalence. -/
theorem weakEquivalences_homotopyPullbackSnd (hf : weakEquivalences f) :
    weakEquivalences (homotopyPullbackSnd f g) := by
  refine (weakEquivalences_iff_fiber _).2 fun n z => ?_
  have h := congrArg (fun φ => φ z) ((sndFiberHomotopy f g).map_eq (homotopyGroupFunctor n)
    (homotopyGroupFunctor_isInvertedBy n))
  have h' : z = (fiberToSndFiber f g).homotopyGroupMap n
      ((sndFiberToFiber f g).homotopyGroupMap n z) :=
    (Hom.homotopyGroupMap_id n z).symm.trans (h.trans (Hom.homotopyGroupMap_comp _ _ n z))
  rw [h', (weakEquivalences_iff_fiber f).1 hf n ((sndFiberToFiber f g).homotopyGroupMap n z),
    map_one]

end SequentialSpectrum

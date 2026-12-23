import Canon.Lemmas.Topology.FrameSpaces
import Canon.Topology.Stratified.VariFraming.DwyerKan

/-!
# Exit paths with and without frames

The exit paths of `VectInj.FrameSpace.Exit` carry frames of the tangent spaces. If the frames can be
transported along the exit paths of their points, continuously, this does not change the homotopy
type: forgetting the frames is a Dwyer–Kan equivalence from the exit path category of frames that
span the tangent spaces to the exit path category of the points.

## Main definitions

* `VectInj.FrameSpace.IsFull`: a frame that spans its tangent space
* `VectInj.FrameSpace.Transport`: a transport of the frames along the exit paths
* `VectInj.FrameSpace.forget`: the functor that forgets the frames

## Main results

* `VectInj.FrameSpace.Transport.isDwyerKanEquivalence`: it is a Dwyer–Kan equivalence
-/

open CategoryTheory MonoidalCategory TopologicalSpace Topology
open scoped NNReal unitInterval

noncomputable section

/-- The rest of a Moore path after the time `s`. -/
def TopologicalSpace.MoorePath.drop {X : Type*} [TopologicalSpace X] (γ : MoorePath X) (s : ℝ≥0) :
    MoorePath X :=
  ⟨(γ.1.1 - s, γ.1.2.comp ⟨(s + ·), continuous_const.add continuous_id⟩), fun t ht => by
    change γ.1.2 (s + t) = γ.1.2 (s + (γ.1.1 - s))
    rw [γ.2 _ (tsub_le_iff_left.1 ht), γ.2 _ (le_add_tsub)]⟩

theorem TopologicalSpace.MoorePath.continuous_drop {X : Type*} [TopologicalSpace X] :
    Continuous fun p : MoorePath X × ℝ≥0 => p.1.drop p.2 := by
  have h1 : Continuous fun p : MoorePath X × ℝ≥0 => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  refine Continuous.subtype_mk (((continuous_fst.comp h1).sub continuous_snd).prodMk ?_) _
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact ((continuous_snd.comp h1).comp continuous_fst).eval
    ((continuous_snd.comp continuous_fst).add continuous_snd)

namespace VectInj.FrameSpace

open Framed

variable (E : FrameSpace) {l m n : ℕ}

/-- The point under a frame, as a frame of rank `0`. -/
def base : C(E.Frame m, E.Frame 0) := E.restrictMap ⟨0, Function.injective_of_subsingleton _⟩

theorem base_restrict (f : Inj l m) (x : E.Frame m) : E.base (E.restrict f x) = E.base x := by
  refine (E.restrict_comp _ _ _).symm.trans (congrArg (E.restrict · x) (Subtype.ext ?_))
  exact ContinuousLinearMap.ext fun v => by simp

theorem stratum_base (x : E.Frame m) : E.stratum (E.base x) = E.stratum x := E.stratum_restrict _ _

theorem restrict_zero (f : Inj 0 0) (x : E.Frame 0) : E.restrict f x = x :=
  (congrArg (E.restrict · x) (Subtype.ext (Subsingleton.elim _ _))).trans (E.restrict_id x)

variable {E}

/-- The frame `y` spans its tangent space: the frames over its point are the restrictions of `y`
along the injections, as spaces. -/
def IsFull (y : E.Frame m) : Prop :=
  ∀ l, IsHomeomorph fun f : Inj l m =>
    (⟨E.restrict f y, E.base_restrict f y⟩ : {z : E.Frame l // E.base z = E.base y})

variable (E) in
/-- The frames of rank `m` with an exit path of points that starts at their point. -/
abbrev Start (m : ℕ) : Type :=
  {p : E.Frame m × MoorePath (E.Frame 0) // p.2.1.2 0 = E.base p.1 ∧
    Monotone fun t => E.stratum (p.2.1.2 t)}

variable (E) in
/-- A transport of the frames along the exit paths of their points: it depends continuously on the
frame, the path and the time. -/
structure Transport where
  /-- The frame that is reached at a time. -/
  map : ∀ m, C(E.Start m × ℝ≥0, E.Frame m)
  zero : ∀ {m} (p : E.Start m), map m (p, 0) = p.1.1
  base : ∀ {m} (p : E.Start m) (t : ℝ≥0), E.base (map m (p, t)) = p.1.2.1.2 t

variable {x : E.Frame l} {y : E.Frame m}

/-- The exit path of the points of an exit path of frames. -/
def Path.toBase (p : Path x y) : Path (E.base x) (E.base y) :=
  ⟨(⟨.id ℝ _, Function.injective_id⟩, p.1.2.map E.base), congrArg E.base p.frame_zero,
    (congrArg E.base (p.frame_of_le le_rfl)).trans ((E.base_restrict _ _).trans
      (E.restrict_id _).symm), fun s t h => by
    change E.stratum (E.base (p.frame s)) ≤ E.stratum (E.base (p.frame t))
    rw [stratum_base, stratum_base]
    exact p.stratum_mono h⟩

theorem Path.continuous_toBase : Continuous (Path.toBase (x := x) (y := y)) :=
  (continuous_const.prodMk (Framed.continuous_map (F := fun _ => E.base)
    (continuous_snd.comp continuous_subtype_val)
      (E.base.continuous.comp continuous_snd))).subtype_mk _

theorem Path.toBase_trans {z : E.Frame n} (p : Path x y) (q : Path y z) :
    (p.trans q).toBase = p.toBase.trans q.toBase := by
  refine Path.ext (Subsingleton.elim _ _) rfl fun t => ?_
  change E.base ((p.trans q).frame t) = _
  rcases le_or_gt t p.length with h | h
  · rw [Path.frame_trans_of_le _ _ h]
    exact (Path.frame_trans_of_le p.toBase q.toBase h).symm
  · rw [Path.frame_trans_of_lt _ _ h, E.base_restrict]
    exact ((Path.frame_trans_of_lt p.toBase q.toBase h).trans (E.restrict_zero _ _)).symm

/-- The functor to the exit path category of the points that forgets the frames. -/
def forget {X : Type} (frame : X → Σ m, E.Frame m) : EnrichedFunctor TopCat.{0} (E.Exit frame)
    (E.Exit fun z : E.Frame 0 => ⟨0, z⟩) where
  obj x := E.base (frame x).2
  map _ _ := TopCat.ofHom ⟨Path.toBase, Path.continuous_toBase⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ =>
    Path.ext (Subsingleton.elim _ _) rfl fun _ => rfl
  map_comp _ _ _ := ConcreteCategory.hom_ext _ _ fun p => Path.toBase_trans p.1 p.2

namespace IsFull

/-- The injection along which a full frame restricts to a given frame over its point. -/
def inj (hy : IsFull y) (z : {z : E.Frame l // E.base z = E.base y}) : Inj l m :=
  (hy l).homeomorph.symm z

theorem restrict_inj (hy : IsFull y) (z : {z : E.Frame l // E.base z = E.base y}) :
    E.restrict (hy.inj z) y = z :=
  congrArg Subtype.val ((hy l).homeomorph.apply_symm_apply z)

theorem inj_restrict (hy : IsFull y) (f : Inj l m) :
    hy.inj ⟨E.restrict f y, E.base_restrict f y⟩ = f :=
  (hy l).homeomorph.symm_apply_apply f

theorem continuous_inj (hy : IsFull y) : Continuous (hy.inj (l := l)) :=
  (hy l).homeomorph.symm.continuous

/-- An exit path to a full frame is determined by its frames. -/
theorem path_ext (hy : IsFull y) {p q : Path x y} (h : p.length = q.length)
    (h' : ∀ t, p.frame t = q.frame t) : p = q := by
  refine Path.ext (congrArg Subtype.val (?_ : p.inj = q.inj)) h h'
  rw [← hy.inj_restrict p.inj, ← hy.inj_restrict q.inj]
  exact congrArg hy.inj (Subtype.ext ((p.frame_of_le le_rfl).symm.trans
    ((h' _).trans (q.frame_of_le h.ge))))

/-- A path of frames that ends over the point of a full frame is an exit path to this frame. -/
def path (hy : IsFull y) (γ : MoorePath (E.Frame l)) (h0 : γ.1.2 0 = x)
    (h1 : E.base (γ.1.2 γ.1.1) = E.base y) (hm : Monotone fun t => E.stratum (γ.1.2 t)) :
    Path x y :=
  ⟨(hy.inj ⟨γ.1.2 γ.1.1, h1⟩, γ), h0, (hy.restrict_inj ⟨γ.1.2 γ.1.1, h1⟩).symm, hm⟩

/-- Exit paths to a full frame depend continuously on a parameter if their frames do. -/
theorem continuous_path (hy : IsFull y) {Z : Type*} [TopologicalSpace Z] {f : Z → Path x y}
    (hf : Continuous fun z => (f z).1.2) : Continuous f := by
  have h : Continuous fun z => (f z).1.2.1 := continuous_subtype_val.comp hf
  have h1 (z : Z) : E.base ((f z).1.2.1.2 (f z).1.2.1.1) = E.base y :=
    (congrArg E.base (f z).2.2.1).trans (E.base_restrict _ _)
  have h' : Continuous fun z =>
      (⟨(f z).1.2.1.2 (f z).1.2.1.1, h1 z⟩ : {z : E.Frame l // E.base z = E.base y}) :=
    ((continuous_snd.comp h).eval (continuous_fst.comp h)).subtype_mk _
  refine continuous_induced_rng.2 (((hy.continuous_inj.comp h').congr fun z => ?_).prodMk hf)
  exact (congrArg hy.inj (Subtype.ext (f z).2.2.1)).trans (hy.inj_restrict _)

end IsFull

namespace Transport

variable (T : E.Transport)

/-- The frame of a path of frames at the time `r`, with the rest of the path of the points. -/
def start (γ : MoorePath (E.Frame l)) (hγ : Monotone fun t => E.stratum (γ.1.2 t)) (r : ℝ≥0) :
    E.Start l :=
  ⟨(γ.1.2 r, (γ.map E.base).drop r), congrArg (fun t => E.base (γ.1.2 t)) (add_zero r),
    fun t t' h => by
      change E.stratum (E.base (γ.1.2 (r + t))) ≤ E.stratum (E.base (γ.1.2 (r + t')))
      rw [stratum_base, stratum_base]
      exact hγ (by gcongr)⟩

/-- The frame at the time `t` of the path that follows `γ` up to the time `s` and is transported
from there on. -/
def slideFrame (γ : MoorePath (E.Frame l)) (hγ : Monotone fun t => E.stratum (γ.1.2 t))
    (s t : ℝ≥0) : E.Frame l :=
  T.map l (start γ hγ (min t s), min t γ.1.1 - min t s)

section

variable {γ : MoorePath (E.Frame l)} (hγ : Monotone fun t => E.stratum (γ.1.2 t)) {s t : ℝ≥0}

theorem base_slideFrame (hs : s ≤ γ.1.1) (t : ℝ≥0) :
    E.base (T.slideFrame γ hγ s t) = E.base (γ.1.2 t) := by
  refine (T.base _ _).trans ?_
  change E.base (γ.1.2 (min t s + (min t γ.1.1 - min t s))) = _
  rw [add_tsub_cancel_of_le (min_le_min le_rfl hs)]
  rcases le_total t γ.1.1 with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, γ.2 t ht]

theorem slideFrame_of_le (hs : s ≤ γ.1.1) (ht : t ≤ s) : T.slideFrame γ hγ s t = γ.1.2 t := by
  rw [slideFrame, min_eq_left ht, min_eq_left (ht.trans hs), tsub_self]
  exact T.zero _

theorem slideFrame_of_ge (hs : s ≤ γ.1.1) (ht : γ.1.1 ≤ t) :
    T.slideFrame γ hγ s t = T.slideFrame γ hγ s γ.1.1 := by
  rw [slideFrame, slideFrame, min_eq_right ht, min_self, min_eq_right (hs.trans ht),
    min_eq_right hs]

end

theorem continuous_slideFrame {Z : Type*} [TopologicalSpace Z] {γ : Z → MoorePath (E.Frame l)}
    {s t : Z → ℝ≥0} (hγ : Continuous γ) (hs : Continuous s) (ht : Continuous t)
    (hm : ∀ z, Monotone fun t => E.stratum ((γ z).1.2 t)) :
    Continuous fun z => T.slideFrame (γ z) (hm z) (s z) (t z) := by
  have h : Continuous fun z => (γ z).1 := continuous_subtype_val.comp hγ
  have hr := ht.min hs
  have hb : Continuous fun z => (γ z).map E.base :=
    Framed.continuous_map (F := fun _ => E.base) hγ (E.base.continuous.comp continuous_snd)
  have hstart : Continuous fun z => start (γ z) (hm z) (min (t z) (s z)) :=
    (((continuous_snd.comp h).eval hr).prodMk
      (MoorePath.continuous_drop.comp (hb.prodMk hr))).subtype_mk _
  exact (T.map l).continuous.comp (hstart.prodMk ((ht.min (continuous_fst.comp h)).sub hr))

/-- The path of frames that follows `γ` up to the time `s` and is transported from there on. -/
def slide (γ : MoorePath (E.Frame l)) (hγ : Monotone fun t => E.stratum (γ.1.2 t)) (s : ℝ≥0)
    (hs : s ≤ γ.1.1) : MoorePath (E.Frame l) :=
  ⟨(γ.1.1, ⟨T.slideFrame γ hγ s, T.continuous_slideFrame continuous_const continuous_const
    continuous_id fun _ => hγ⟩), fun _ => T.slideFrame_of_ge hγ hs⟩

theorem continuous_slide {Z : Type*} [TopologicalSpace Z] {γ : Z → MoorePath (E.Frame l)}
    {s : Z → ℝ≥0} (hγ : Continuous γ) (hs : Continuous s)
    (hm : ∀ z, Monotone fun t => E.stratum ((γ z).1.2 t)) (hsγ : ∀ z, s z ≤ (γ z).1.1) :
    Continuous fun z => T.slide (γ z) (hm z) (s z) (hsγ z) := by
  refine continuous_induced_rng.2 ((continuous_fst.comp (continuous_subtype_val.comp hγ)).prodMk
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_))
  exact T.continuous_slideFrame (hγ.comp continuous_fst) (hs.comp continuous_fst) continuous_snd
    fun z => hm z.1

theorem monotone_slide (γ : MoorePath (E.Frame l)) (hγ : Monotone fun t => E.stratum (γ.1.2 t))
    (r : ℝ≥0) (hr : r ≤ γ.1.1) : Monotone fun t => E.stratum ((T.slide γ hγ r hr).1.2 t) := by
  intro s t h
  change E.stratum (T.slideFrame γ hγ r s) ≤ E.stratum (T.slideFrame γ hγ r t)
  rw [← stratum_base, ← stratum_base E (T.slideFrame γ hγ r t), T.base_slideFrame hγ hr,
    T.base_slideFrame hγ hr, stratum_base, stratum_base]
  exact hγ h

/-- The frames that a frame reaches along an exit path of points. -/
def lift (p : E.Start l) : MoorePath (E.Frame l) :=
  ⟨(p.1.2.1.1, ⟨fun t => T.map l (p, min t p.1.2.1.1), (T.map l).continuous.comp
    (continuous_const.prodMk (continuous_id.min continuous_const))⟩), fun t ht => by
    change T.map l (p, min t p.1.2.1.1) = T.map l (p, min p.1.2.1.1 p.1.2.1.1)
    rw [min_eq_right ht, min_self]⟩

theorem base_lift (p : E.Start l) (t : ℝ≥0) : E.base ((T.lift p).1.2 t) = p.1.2.1.2 t := by
  refine (T.base p _).trans ?_
  rcases le_total t p.1.2.1.1 with ht | ht
  · rw [min_eq_left ht]
  · rw [min_eq_right ht, p.1.2.2 t ht]

theorem continuous_lift : Continuous (T.lift (l := l)) := by
  have h : Continuous fun p : E.Start l => p.1.2.1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  refine continuous_induced_rng.2 (h.prodMk (ContinuousMap.continuous_of_continuous_uncurry _ ?_))
  exact (T.map l).continuous.comp
    (continuous_fst.prodMk (continuous_snd.min (h.comp continuous_fst)))

theorem monotone_lift (p : E.Start l) : Monotone fun t => E.stratum ((T.lift p).1.2 t) := by
  intro s t h
  change E.stratum ((T.lift p).1.2 s) ≤ E.stratum ((T.lift p).1.2 t)
  rw [← stratum_base, ← stratum_base E ((T.lift p).1.2 t), T.base_lift, T.base_lift]
  exact p.2.2 h

/-- The exit path of frames over an exit path of points, to a full frame. -/
def liftPath (hy : IsFull y) (p : Path (E.base x) (E.base y)) : Path x y :=
  hy.path (T.lift ⟨(x, p.1.2), p.frame_zero, p.2.2.2⟩)
    ((congrArg (fun t => T.map l (⟨(x, p.1.2), p.frame_zero, p.2.2.2⟩, t))
      (min_eq_left zero_le)).trans (T.zero _))
    ((T.base_lift _ _).trans (p.2.2.1.trans (E.restrict_zero _ _)))
    (T.monotone_lift _)

theorem toBase_liftPath (hy : IsFull y) (p : Path (E.base x) (E.base y)) :
    (T.liftPath hy p).toBase = p :=
  Path.ext (Subsingleton.elim _ _) rfl (T.base_lift ⟨(x, p.1.2), p.frame_zero, p.2.2.2⟩)

theorem continuous_liftPath (hy : IsFull y) : Continuous (T.liftPath (x := x) hy) :=
  hy.continuous_path (T.continuous_lift.comp ((continuous_const.prodMk
    (continuous_snd.comp continuous_subtype_val)).subtype_mk fun p => ⟨p.2.1, p.2.2.2⟩))

/-- An exit path of frames up to a part `s` of its length, and transported from there on. -/
def slidePath (hy : IsFull y) (s : I) (p : Path x y) : Path x y :=
  have hs : unitInterval.toNNReal s * p.1.2.1.1 ≤ p.1.2.1.1 := mul_le_of_le_one_left' s.2.2
  hy.path (T.slide p.1.2 p.2.2.2 (unitInterval.toNNReal s * p.1.2.1.1) hs)
    ((T.slideFrame_of_le p.2.2.2 hs zero_le).trans p.frame_zero)
    ((T.base_slideFrame p.2.2.2 hs _).trans
      ((congrArg E.base p.2.2.1).trans (E.base_restrict _ _)))
    (T.monotone_slide _ _ _ _)

theorem slidePath_zero (hy : IsFull y) (p : Path x y) :
    T.slidePath hy 0 p = T.liftPath hy p.toBase := by
  refine hy.path_ext rfl fun t => ?_
  have h0 : unitInterval.toNNReal 0 * p.1.2.1.1 = 0 := by simp
  change T.slideFrame p.1.2 p.2.2.2 (unitInterval.toNNReal 0 * p.1.2.1.1) t =
    T.map l (⟨(x, p.1.2.map E.base), _⟩, min t p.1.2.1.1)
  rw [h0, slideFrame, min_eq_right zero_le, tsub_zero]
  refine congrArg (fun q => T.map l (q, _)) (Subtype.ext (Prod.ext p.frame_zero (Subtype.ext
    (Prod.ext (tsub_zero _) (ContinuousMap.ext fun t =>
      congrArg (fun t => E.base (p.frame t)) (zero_add t))))))

theorem slidePath_one (hy : IsFull y) (p : Path x y) : T.slidePath hy 1 p = p := by
  refine hy.path_ext rfl fun t => ?_
  have h1 : unitInterval.toNNReal 1 * p.1.2.1.1 = p.1.2.1.1 := by simp
  change T.slideFrame p.1.2 p.2.2.2 (unitInterval.toNNReal 1 * p.1.2.1.1) t = p.1.2.1.2 t
  rw [h1]
  rcases le_total t p.1.2.1.1 with ht | ht
  · exact T.slideFrame_of_le p.2.2.2 le_rfl ht
  · rw [T.slideFrame_of_ge p.2.2.2 le_rfl ht, T.slideFrame_of_le p.2.2.2 le_rfl le_rfl,
      p.1.2.2 t ht]

theorem continuous_slidePath (hy : IsFull y) :
    Continuous fun q : I × Path x y => T.slidePath hy q.1 q.2 := by
  have h : Continuous fun q : I × Path x y => q.2.1.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
  refine hy.continuous_path (T.continuous_slide h ?_ (fun q => q.2.2.2.2)
    fun q => mul_le_of_le_one_left' q.1.2.2)
  exact (unitInterval.toNNReal_continuous.comp continuous_fst).mul
    (continuous_fst.comp (continuous_subtype_val.comp h))

/-- The exit paths to a full frame are homotopy equivalent to the exit paths of the points. -/
def homotopyEquiv (hy : IsFull y) :
    ContinuousMap.HomotopyEquiv (Path x y) (Path (E.base x) (E.base y)) where
  toFun := ⟨Path.toBase, Path.continuous_toBase⟩
  invFun := ⟨T.liftPath hy, T.continuous_liftPath hy⟩
  left_inv := ⟨{
    toFun := fun q => T.slidePath hy q.1 q.2
    continuous_toFun := T.continuous_slidePath hy
    map_zero_left := T.slidePath_zero hy
    map_one_left := T.slidePath_one hy }⟩
  right_inv := by
    have h : (⟨Path.toBase, Path.continuous_toBase⟩ : C(Path x y, Path (E.base x) (E.base y))).comp
        ⟨T.liftPath hy, T.continuous_liftPath hy⟩ = .id _ :=
      ContinuousMap.ext fun p => T.toBase_liftPath hy p
    rw [h]

include T in
/-- **The frames do not change the homotopy type of the exit paths**: if there is a transport and
every point has a full frame, forgetting the frames is a Dwyer–Kan equivalence. -/
theorem isDwyerKanEquivalence {X : Type} {frame : X → Σ m, E.Frame m}
    (h : ∀ x, IsFull (frame x).2) (h' : ∀ z : E.Frame 0, ∃ x, E.base (frame x).2 = z) :
    (EnrichedFunctor.transport TopCat.toSSet.{0} (forget frame)).IsDwyerKanEquivalence where
  essSurj := ⟨fun z => by
    obtain ⟨x, hx⟩ := h' z
    exact ⟨x, ⟨eqToIso hx⟩⟩⟩
  isWeakEquivalence x y := TopCat.isWeakEquivalence_toSSet_map
    (X := TopCat.of (Path (frame x).2 (frame y).2))
    (Y := TopCat.of (Path (E.base (frame x).2) (E.base (frame y).2))) (T.homotopyEquiv (h y))

end Transport

end VectInj.FrameSpace

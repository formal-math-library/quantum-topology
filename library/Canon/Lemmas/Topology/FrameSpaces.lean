import Canon.AlgebraicTopology.Theta.FramedTangle
import Canon.Topology.Stratified.VariFraming

/-!
# Spaces of frames, tangent functors and solid framings

The tangent spaces of the strata of a stratified space form a functor from its exit paths to the
vector spaces and their linear injections: along an exit path the tangent space of the first
stratum moves into the one of the last stratum. We write this functor down strictly, for exit paths
that carry frames.

A `VectInj.FrameSpace` consists of spaces of frames, one for each rank; a frame of rank `m` lies
over a stratum and restricts along every injection `ℝˡ → ℝᵐ`. An exit path from the frame `x` of
rank `l` to the frame `y` of rank `m` is an injection `f : ℝˡ → ℝᵐ` together with a Moore path of
frames of rank `l` from `x` to the restriction of `y` along `f`, along which the stratum only grows.
Such paths compose, and the tangent functor sends them to their injections.

A framing by `ℝᵏ` injects the spaces spanned by the frames into `ℝᵏ`, continuously and compatibly
with the restrictions. It is a lift of the tangent functor to the vector spaces with an injection
to `ℝᵏ`; such a lift is called a solid `k`-framing in D. Ayala and J. Francis, *The cobordism
hypothesis*, Definition 2.33.

## Main definitions

* `VectInj.FrameSpace`: spaces of frames over a stratified space
* `VectInj.FrameSpace.Exit`: the category of exit paths between chosen frames
* `VectInj.FrameSpace.tangent`: the tangent functor
* `TangentialStructure.solid`: the vector spaces with an injection to `ℝᵏ`
* `VectInj.FrameSpace.Framing.lift`: a framing by `ℝᵏ` is a lift of the tangent functor
-/

open CategoryTheory MonoidalCategory TopologicalSpace
open scoped NNReal

noncomputable section

namespace CategoryTheory

variable {V D : Type*} [Category* V] [MonoidalCategory V] [EnrichedCategory V D] {U : V} {X Y : D}

/-- Composing with the identity of the source changes nothing. -/
theorem eId_tensorHom_eComp (f : U ⟶ (X ⟶[V] Y)) :
    (eId V X ⊗ₘ f) ≫ eComp V X X Y = (λ_ U).hom ≫ f := by
  rw [MonoidalCategory.tensorHom_def', Category.assoc,
    ((Iso.inv_comp_eq _).1 (e_id_comp (V := V) X Y)).trans (Category.comp_id _)]
  exact leftUnitor_naturality _

/-- Composing with the identity of the target changes nothing. -/
theorem tensorHom_eId_eComp (f : U ⟶ (X ⟶[V] Y)) :
    (f ⊗ₘ eId V Y) ≫ eComp V X Y Y = (ρ_ U).hom ≫ f := by
  rw [MonoidalCategory.tensorHom_def, Category.assoc,
    ((Iso.inv_comp_eq _).1 (e_comp_id (V := V) X Y)).trans (Category.comp_id _)]
  exact rightUnitor_naturality _

end CategoryTheory

namespace VectInj

open Framed

/-- Spaces of frames over a stratified space. A frame of rank `m` stands for a point of the space
with an injection of `ℝᵐ` into the tangent space of its stratum. -/
structure FrameSpace where
  /-- The frames of rank `m`. -/
  Frame : ℕ → Type
  /-- The frames of rank `m` form a space. -/
  [topologicalSpace : ∀ m, TopologicalSpace (Frame m)]
  /-- The strata. -/
  Stratum : Type
  /-- The order of the strata: exit paths move up. -/
  [preorder : Preorder Stratum]
  /-- The stratum over which a frame lies. -/
  stratum : ∀ {m}, Frame m → Stratum
  /-- The restriction of a frame along an injection. -/
  restrict : ∀ {l m}, Inj l m → Frame m → Frame l
  continuous_restrict : ∀ l m, Continuous fun x : Inj l m × Frame m => restrict x.1 x.2
  restrict_id : ∀ {m} (x : Frame m), restrict ⟨.id ℝ _, Function.injective_id⟩ x = x
  restrict_comp : ∀ {l m n} (f : Inj l m) (g : Inj m n) (x : Frame n),
    restrict ⟨g.1.comp f.1, g.2.comp f.2⟩ x = restrict f (restrict g x)
  stratum_restrict : ∀ {l m} (f : Inj l m) (x : Frame m), stratum (restrict f x) = stratum x

namespace FrameSpace

instance (E : FrameSpace) (m : ℕ) : TopologicalSpace (E.Frame m) := E.topologicalSpace m

instance (E : FrameSpace) : Preorder E.Stratum := E.preorder

variable (E : FrameSpace)

/-- The restriction along an injection, as a continuous map. -/
def restrictMap {l m : ℕ} (f : Inj l m) : C(E.Frame m, E.Frame l) :=
  ⟨E.restrict f, (E.continuous_restrict l m).comp (Continuous.prodMk_right f)⟩

variable {E} {l m n k : ℕ} {x : E.Frame l} {y : E.Frame m} {z : E.Frame n} {u : E.Frame k}

variable (x y) in
/-- The exit paths from the frame `x` to the frame `y`: an injection and a Moore path from `x` to
the restriction of `y` along the injection, whose stratum only grows. -/
def Path : Type :=
  {p : Inj l m × MoorePath (E.Frame l) // p.2.1.2 0 = x ∧ p.2.1.2 p.2.1.1 = E.restrict p.1 y ∧
    Monotone fun t => E.stratum (p.2.1.2 t)}

namespace Path

instance : TopologicalSpace (Path x y) := instTopologicalSpaceSubtype

/-- The injection of an exit path. -/
def inj (p : Path x y) : Inj l m := p.1.1

/-- The length of an exit path. -/
def length (p : Path x y) : ℝ≥0 := p.1.2.1.1

/-- The frame that an exit path reaches at the time `t`. -/
def frame (p : Path x y) (t : ℝ≥0) : E.Frame l := p.1.2.1.2 t

theorem frame_zero (p : Path x y) : p.frame 0 = x := p.2.1

theorem frame_of_le (p : Path x y) {t : ℝ≥0} (ht : p.length ≤ t) :
    p.frame t = E.restrict p.inj y :=
  (p.1.2.2 t ht).trans p.2.2.1

theorem stratum_mono (p : Path x y) {s t : ℝ≥0} (h : s ≤ t) :
    E.stratum (p.frame s) ≤ E.stratum (p.frame t) :=
  p.2.2.2 h

/-- An exit path is determined by its injection, its length and its frames. -/
theorem ext {p q : Path x y} (h : p.inj.1 = q.inj.1) (h' : p.length = q.length)
    (h'' : ∀ t, p.frame t = q.frame t) : p = q :=
  Subtype.ext (Prod.ext (Subtype.ext h) (Subtype.ext (Prod.ext h' (ContinuousMap.ext h''))))

/-- The constant exit path. -/
def refl (x : E.Frame l) : Path x x :=
  ⟨(⟨.id ℝ _, Function.injective_id⟩, .const x), rfl, (E.restrict_id x).symm, fun _ _ _ => le_rfl⟩

/-- The first of two exit paths ends where the restriction of the second one begins. -/
theorem end_eq (p : Path x y) (q : Path y z) :
    p.1.2.1.2 p.1.2.1.1 = (q.1.2.map (E.restrictMap p.inj)).1.2 0 :=
  p.2.2.1.trans (congrArg (E.restrict p.inj) q.2.1.symm)

/-- The composite of two exit paths: the second one is restricted along the injection of the
first one. -/
def trans (p : Path x y) (q : Path y z) : Path x z := by
  refine ⟨(⟨q.inj.1.comp p.inj.1, q.inj.2.comp p.inj.2⟩,
    p.1.2.trans (q.1.2.map (E.restrictMap p.inj)) (end_eq p q)),
      (trans_start _ _ (end_eq p q)).trans p.2.1,
      (trans_end _ _ (end_eq p q)).trans ((congrArg (E.restrict p.inj) q.2.2.1).trans
        (E.restrict_comp _ _ _).symm), fun s t h => ?_⟩
  change E.stratum (if s ≤ p.length then p.frame s else E.restrict p.inj (q.frame (s - p.length))) ≤
    E.stratum (if t ≤ p.length then p.frame t else E.restrict p.inj (q.frame (t - p.length)))
  split_ifs with hs ht ht
  · exact p.stratum_mono h
  · refine (p.stratum_mono hs).trans ?_
    rw [p.frame_of_le le_rfl, E.stratum_restrict, E.stratum_restrict]
    exact (congrArg E.stratum q.frame_zero).ge.trans (q.stratum_mono zero_le)
  · exact absurd (h.trans ht) hs
  · rw [E.stratum_restrict, E.stratum_restrict]
    exact q.stratum_mono (tsub_le_tsub_right h _)

theorem frame_trans_of_le (p : Path x y) (q : Path y z) {t : ℝ≥0} (h : t ≤ p.length) :
    (p.trans q).frame t = p.frame t :=
  if_pos h

theorem frame_trans_of_lt (p : Path x y) (q : Path y z) {t : ℝ≥0} (h : p.length < t) :
    (p.trans q).frame t = E.restrict p.inj (q.frame (t - p.length)) :=
  if_neg h.not_ge

theorem refl_trans (p : Path x y) : (refl x).trans p = p := by
  refine ext rfl (zero_add _) fun t => ?_
  rcases le_or_gt t 0 with ht | ht
  · rw [nonpos_iff_eq_zero.1 ht]
    exact (frame_zero _).trans p.frame_zero.symm
  · exact (frame_trans_of_lt _ _ ht).trans ((E.restrict_id _).trans (congrArg _ (tsub_zero t)))

theorem trans_refl (p : Path x y) : p.trans (refl y) = p := by
  refine ext rfl (add_zero _) fun t => ?_
  rcases le_or_gt t p.length with ht | ht
  · exact frame_trans_of_le _ _ ht
  · exact (frame_trans_of_lt _ _ ht).trans (p.frame_of_le ht.le).symm

theorem trans_assoc (p : Path x y) (q : Path y z) (r : Path z u) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  refine ext rfl (add_assoc _ _ _) fun t => ?_
  rcases le_or_gt t (p.trans q).length with h | h
  · rw [frame_trans_of_le _ _ h]
    rcases le_or_gt t p.length with h' | h'
    · rw [frame_trans_of_le _ _ h', frame_trans_of_le _ _ h']
    · have hq : t - p.length ≤ q.length := tsub_le_iff_left.2 h
      rw [frame_trans_of_lt _ _ h', frame_trans_of_lt _ _ h', frame_trans_of_le _ _ hq]
  · have h' : p.length < t := lt_of_le_of_lt le_self_add h
    have hq : q.length < t - p.length := lt_tsub_iff_left.2 h
    rw [frame_trans_of_lt _ _ h, frame_trans_of_lt _ _ h', frame_trans_of_lt _ _ hq, tsub_tsub]
    exact E.restrict_comp _ _ _

theorem continuous_trans : Continuous fun p : Path x y × Path y z => p.1.trans p.2 := by
  have h1 : Continuous fun p : Path x y × Path y z => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  have h2 : Continuous fun p : Path x y × Path y z => p.2.1 :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) ?_) _
  · exact isBoundedBilinearMap_comp.continuous.comp
      ((continuous_subtype_val.comp (continuous_fst.comp h2)).prodMk
        (continuous_subtype_val.comp (continuous_fst.comp h1)))
  · refine Framed.continuous_trans (continuous_snd.comp h1)
      (continuous_map (continuous_snd.comp h2) ?_) fun p => end_eq p.1 p.2
    exact (E.continuous_restrict l m).comp
      ((continuous_fst.comp (h1.comp continuous_fst)).prodMk continuous_snd)

end Path

/-- The exit path category of a family of frames: its objects are the members of the family, its
morphisms the exit paths between their frames. If the frames span the tangent spaces and can be
transported along exit paths, this is the exit path category of the points up to a Dwyer–Kan
equivalence (`VectInj.FrameSpace.Transport.isDwyerKanEquivalence`). -/
@[nolint unusedArguments]
def Exit (E : FrameSpace) {X : Type} (_frame : X → Σ m, E.Frame m) : Type := X

instance {X : Type} (frame : X → Σ m, E.Frame m) :
    EnrichedCategory TopCat.{0} (E.Exit frame) where
  Hom x y := TopCat.of (Path (frame x).2 (frame y).2)
  id x := TopCat.ofHom ⟨fun _ => .refl (frame x).2, continuous_const⟩
  comp _ _ _ := TopCat.ofHom ⟨fun p => p.1.trans p.2, Path.continuous_trans⟩
  id_comp _ _ := ConcreteCategory.hom_ext _ _ fun p => Path.refl_trans p
  comp_id _ _ := ConcreteCategory.hom_ext _ _ fun p => Path.trans_refl p
  assoc _ _ _ _ := ConcreteCategory.hom_ext _ _ fun p => Path.trans_assoc p.1 p.2.1 p.2.2

/-- The tangent functor: a frame of rank `m` goes to `ℝᵐ`, an exit path to its injection. -/
def tangent {X : Type} (frame : X → Σ m, E.Frame m) :
    EnrichedFunctor TopCat.{0} (E.Exit frame) VectInj where
  obj x := ⟨(frame x).1⟩
  map _ _ := TopCat.ofHom ⟨Path.inj, continuous_fst.comp continuous_subtype_val⟩
  map_id _ := by ext; rfl
  map_comp _ _ _ := by ext; rfl

/-- The injections into `ℝᵏ` as frames, over a single stratum. -/
def euclidean (k : ℕ) : FrameSpace where
  Frame m := Inj m k
  Stratum := Unit
  stratum _ := ()
  restrict f x := ⟨x.1.comp f.1, x.2.comp f.2⟩
  continuous_restrict _ _ := (isBoundedBilinearMap_comp.continuous.comp
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst))).subtype_mk _
  restrict_id _ := rfl
  restrict_comp _ _ _ := rfl
  stratum_restrict _ _ := rfl

/-- A framing by `ℝᵏ`: the space spanned by a frame of rank `m` is injected into `ℝᵏ`, which is an
injection `ℝᵐ → ℝᵏ` that depends continuously on the frame and restricts with it. -/
structure Framing (E : FrameSpace) (k : ℕ) where
  /-- The injection of the space spanned by a frame, in the coordinates of the frame. -/
  map : ∀ m, C(E.Frame m, (euclidean k).Frame m)
  map_restrict : ∀ {l m : ℕ} (f : Inj l m) (x : E.Frame m),
    map l (E.restrict f x) = (euclidean k).restrict f (map m x)

namespace Framing

variable (φ : E.Framing k)

/-- The exit path of injections into `ℝᵏ` that an exit path of frames gives. -/
def mapPath (p : Path x y) : Path (φ.map l x) (φ.map m y) :=
  ⟨(p.inj, p.1.2.map (φ.map l)), congrArg (φ.map l) p.frame_zero,
    (congrArg (φ.map l) (p.frame_of_le le_rfl)).trans (φ.map_restrict _ _), fun _ _ _ => le_rfl⟩

theorem continuous_mapPath : Continuous (φ.mapPath (x := x) (y := y)) :=
  ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_map (F := fun _ => φ.map l)
    (continuous_snd.comp continuous_subtype_val)
      ((φ.map l).continuous.comp continuous_snd))).subtype_mk _

theorem mapPath_trans (p : Path x y) (q : Path y z) :
    φ.mapPath (p.trans q) = (φ.mapPath p).trans (φ.mapPath q) := by
  refine Path.ext rfl rfl fun t => ?_
  change φ.map l ((p.trans q).frame t) = _
  rcases le_or_gt t p.length with h | h
  · rw [Path.frame_trans_of_le _ _ h]
    exact (Path.frame_trans_of_le (φ.mapPath p) (φ.mapPath q) h).symm
  · rw [Path.frame_trans_of_lt _ _ h]
    exact (φ.map_restrict _ _).trans (Path.frame_trans_of_lt (φ.mapPath p) (φ.mapPath q) h).symm

/-- A framing by `ℝᵏ` as a functor to the vector spaces with an injection to `ℝᵏ`. -/
def functor {X : Type} (frame : X → Σ m, E.Frame m) : EnrichedFunctor TopCat.{0} (E.Exit frame)
    ((euclidean k).Exit fun V : OverEuclidean k => ⟨V.src.dim, V.incl⟩) where
  obj x := ⟨⟨(frame x).1⟩, φ.map _ (frame x).2⟩
  map _ _ := TopCat.ofHom ⟨φ.mapPath, φ.continuous_mapPath⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun _ => Path.ext rfl rfl fun _ => rfl
  map_comp _ _ _ := ConcreteCategory.hom_ext _ _ fun p => φ.mapPath_trans p.1 p.2

end Framing

end FrameSpace

end VectInj

namespace TangentialStructure

open VectInj

/-- The tangential structure of the solid `k`-framings: the vector spaces with an injection to
`ℝᵏ`. A morphism is an injection together with a path from the given injection of its source to
the one that the injection of its target restricts to. -/
def solid (k : ℕ) : TangentialStructure where
  carrier := TransportEnrichment TopCat.toSSet.{0}
    ((FrameSpace.euclidean k).Exit fun V : OverEuclidean k => ⟨V.src.dim, V.incl⟩)
  toVectInj := .transport TopCat.toSSet (FrameSpace.tangent _)

variable {E : Type} [EnrichedCategory SSet.{0} E]

/-- The identity of an enriched functor, as a graded natural transformation. -/
def identity {D : Type} [EnrichedCategory SSet.{0} D] (G : EnrichedFunctor SSet.{0} E D) :
    GradedNatTrans (𝟙_ (Center SSet.{0})) G G where
  app X := eId SSet.{0} (G.obj X)
  naturality X Y := by
    refine Eq.trans ?_ (eId_tensorHom_eComp _).symm
    change ((λ_ (X ⟶[SSet.{0}] Y)).hom ≫ (ρ_ (X ⟶[SSet.{0}] Y)).inv) ≫
      (G.map X Y ⊗ₘ eId SSet.{0} (G.obj Y)) ≫ eComp SSet.{0} _ _ _ = _
    rw [Category.assoc, tensorHom_eId_eComp, Iso.inv_hom_id_assoc]

/-- A functor whose composite with the tangential structure is the tangent functor is a lift. -/
def Lift.ofComp {τ : TangentialStructure} {T : EnrichedFunctor SSet.{0} E VectInj.Simplicial}
    (F : EnrichedFunctor SSet.{0} E τ.carrier)
    (h : EnrichedFunctor.comp SSet.{0} F τ.toVectInj = T) : Lift τ T := by
  subst h
  refine .ofStrict F (identity _) (identity _) ?_ ?_ <;>
  · intro X
    exact (congrArg ((λ_ _).inv ≫ ·) (eId_tensorHom_eComp _)).trans (Iso.inv_hom_id_assoc _ _)

end TangentialStructure

/-- A framing by `ℝᵏ` is a lift of the tangent functor to the vector spaces with an injection to
`ℝᵏ`. -/
def VectInj.FrameSpace.Framing.lift {E : FrameSpace} {k : ℕ} (φ : E.Framing k) {X : Type}
    (frame : X → Σ m, E.Frame m) : (TangentialStructure.solid k).Lift
      (EnrichedFunctor.transport TopCat.toSSet.{0} (tangent frame)) :=
  let F := EnrichedFunctor.transport TopCat.toSSet.{0} (φ.functor frame)
  .ofComp (τ := TangentialStructure.solid k) F <| by
    unfold EnrichedFunctor.comp
    congr 1

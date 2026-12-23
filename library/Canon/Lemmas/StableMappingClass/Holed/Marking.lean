/-
Markings of surfaces with several boundary circles and the action of their mapping classes.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.FundamentalGroup.OuterAut
import Canon.Lemmas.FundamentalGroup.PathClassCancel
import Canon.Lemmas.StableMappingClass.Bridge.BoundaryAction
import Canon.Lemmas.StableMappingClass.Closing.NormalForm

/-!
# Mapping classes of a surface with several circles as framed automorphisms

A marking of a surface with `p + 1` boundary circles consists of parametrisations of the circles,
arcs from the point of the first circle to those of the others, and an identification of the
fundamental group there with `holedGroup h p` under which the circles, carried along the arcs,
are the loops of the holes.  A diffeomorphism fixing the boundary acts on this group and moves
each arc by a loop; this gives a framed automorphism, normalised at the first hole, and depends
only on the mapping class.

## Main definitions

* `StableMappingClass.mapClass`: the image of a path class with fixed ends.
* `StableMappingClass.HoledMarking`: markings.
* `StableMappingClass.HoledMarking.action`: the homomorphism
  `Mod o ∅ →* Closing.discGroup h p`.
-/

open scoped Manifold ContDiff
open FundamentalGroup

noncomputable section

namespace StableMappingClass

open Closing

section MapClass

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The image of a path class by a map with given values at the ends. -/
def mapClass (f : C(X, Y)) {x y : X} {x' y' : Y} (hx : f x = x') (hy : f y = y')
    (P : Path.Homotopic.Quotient x y) : Path.Homotopic.Quotient x' y' :=
  (P.map f).cast hx.symm hy.symm

/-- The image of a composite. -/
theorem mapClass_trans (f : C(X, Y)) {x y z : X} {x' y' z' : Y} (hx : f x = x') (hy : f y = y')
    (hz : f z = z') (P : Path.Homotopic.Quotient x y) (Q : Path.Homotopic.Quotient y z) :
    mapClass f hx hz (P.trans Q) = (mapClass f hx hy P).trans (mapClass f hy hz Q) := by
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  induction Q using Path.Homotopic.Quotient.ind with | mk q => ?_
  subst hx hy hz
  simp only [mapClass, ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.map_trans]

/-- The image of a reverse. -/
theorem mapClass_symm (f : C(X, Y)) {x y : X} {x' y' : Y} (hx : f x = x') (hy : f y = y')
    (P : Path.Homotopic.Quotient x y) :
    mapClass f hy hx P.symm = (mapClass f hx hy P).symm := by
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  subst hx hy
  simp only [mapClass, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_map,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.map_symm]

/-- A path that the map fixes pointwise keeps its class. -/
theorem mapClass_eq_self (f : C(X, X)) {x y : X} (p : Path x y) (hp : ∀ t, f (p t) = p t)
    (hx : f x = x) (hy : f y = y) :
    mapClass f hx hy (Path.Homotopic.Quotient.mk p) = Path.Homotopic.Quotient.mk p :=
  congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hp) :
    (p.map f.continuous).cast hx.symm hy.symm = p)

/-- The image of an image. -/
theorem mapClass_mapClass {Z : Type*} [TopologicalSpace Z] (f : C(X, Y)) (k : C(Y, Z))
    {x y : X} {x' y' : Y} {x'' y'' : Z} (hx : f x = x') (hy : f y = y') (hx' : k x' = x'')
    (hy' : k y' = y'') (hxc : (k.comp f) x = x'') (hyc : (k.comp f) y = y'')
    (P : Path.Homotopic.Quotient x y) :
    mapClass k hx' hy' (mapClass f hx hy P) = mapClass (k.comp f) hxc hyc P := by
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  subst hx hy hx' hy'
  rfl

/-- The image under a map that is pointwise the identity. -/
theorem mapClass_of_forall_eq (f : C(X, X)) (h : ∀ x, f x = x) {x y : X}
    (P : Path.Homotopic.Quotient x y) : mapClass f (h x) (h y) P = P := by
  induction P using Path.Homotopic.Quotient.ind with | mk p => ?_
  exact mapClass_eq_self f p (fun t => h _) _ _

/-- The induced endomorphism is the image of classes of loops. -/
theorem mapOfEq_eq_mapClass (f : C(X, Y)) {x : X} {y : Y} (h : f x = y)
    (a : FundamentalGroup X x) : mapOfEq f h a = fromPath (mapClass f h h (toPath a)) :=
  mapOfEq_apply f h a

/-- Maps homotopic relative to the ends of a path give one image of its class. -/
theorem mapClass_eq_of_homotopicRel {f k : C(X, Y)} {x y : X} {x' y' : Y}
    (H : f.HomotopicRel k {x, y}) (hx : f x = x') (hy : f y = y') (hx' : k x = x')
    (hy' : k y = y') (P : Path.Homotopic.Quotient x y) :
    mapClass f hx hy P = mapClass k hx' hy' P := by
  obtain ⟨H⟩ := H
  induction P using Path.Homotopic.Quotient.ind with | mk q => ?_
  refine Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun s => H (s.1, q s.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun t => H.apply_zero _
    map_one_left := fun t => H.apply_one _
    prop' := ?_ }⟩
  rintro s t (rfl | rfl)
  · exact (H.eq_fst s (by simp)).trans rfl
  · exact (H.eq_fst s (by simp)).trans rfl

end MapClass

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (S : Type*) [TopologicalSpace S] [ChartedSpace H S]

/-- **A marking of a surface of genus `h` with `p + 1` boundary circles.** -/
structure HoledMarking (h p : ℕ) where
  /-- The parametrised boundary circles. -/
  circle : Fin (p + 1) → C(Circle, S)
  /-- The circles are embedded. -/
  injective_circle : ∀ j, Function.Injective (circle j)
  /-- The circles are disjoint. -/
  pairwise_disjoint : Pairwise fun i j => Disjoint (Set.range (circle i)) (Set.range (circle j))
  /-- The circles fill the boundary. -/
  iUnion_range : (⋃ j, Set.range (circle j)) = I.boundary S
  /-- The arcs from the first circle to the others. -/
  arc : ∀ j, Path.Homotopic.Quotient (circle 0 1) (circle j 1)
  /-- The arc to the first circle is constant. -/
  arc_zero : arc 0 = Path.Homotopic.Quotient.refl (circle 0 1)
  /-- The identification of the fundamental group. -/
  marking : FundamentalGroup S (circle 0 1) ≃* holedGroup h p
  /-- Each circle, carried along its arc, is the loop of its hole. -/
  marking_circle : ∀ j, marking (fromPath ((arc j).trans
    ((toPath (circleClass (circle j))).trans (arc j).symm))) = Closing.circle h p j

namespace HoledMarking

variable {I S} [IsManifold I ∞ S] {o : Manifold.Orientation I S} {h p : ℕ}
  (M : HoledMarking I S h p)

omit [IsManifold I ∞ S] in
/-- The circles lie in the boundary. -/
theorem circle_mem (j : Fin (p + 1)) (z : Circle) : M.circle j z ∈ I.boundary S :=
  M.iUnion_range ▸ Set.mem_iUnion_of_mem j (Set.mem_range_self z)

/-- A diffeomorphism fixing the boundary fixes the circles. -/
theorem apply_circle (f : Surface.diffeoGroup o (∅ : Set S)) (j : Fin (p + 1)) (z : Circle) :
    (f : S ≃ₜ S) (M.circle j z) = M.circle j z :=
  f.2.1.2 _ (M.circle_mem j z)

/-- The image of the `j`th arc by a diffeomorphism fixing the boundary. -/
def movedArc (f : Surface.diffeoGroup o (∅ : Set S)) (j : Fin (p + 1)) :
    Path.Homotopic.Quotient (M.circle 0 1) (M.circle j 1) :=
  mapClass ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f 0 1) (M.apply_circle f j 1) (M.arc j)

/-- The loop by which a diffeomorphism moves the `j`th arc. -/
def frameLoop (f : Surface.diffeoGroup o (∅ : Set S)) (j : Fin (p + 1)) :
    FundamentalGroup S (M.circle 0 1) :=
  fromPath ((M.movedArc f j).trans (M.arc j).symm)

/-- The frame loops form a crossed homomorphism. -/
theorem frameLoop_mul (f f' : Surface.diffeoGroup o (∅ : Set S)) (j : Fin (p + 1)) :
    M.frameLoop (f * f') j = M.frameLoop f j *
      diffeoBoundaryAction (M.circle_mem 0 1) f (M.frameLoop f' j) := by
  rw [diffeoBoundaryAction_apply, mapOfEq_eq_mapClass, mul_def]
  change ((M.movedArc (f * f') j).trans (M.arc j).symm : Path.Homotopic.Quotient _ _) =
    (mapClass ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f 0 1) (M.apply_circle f 0 1)
      ((M.movedArc f' j).trans (M.arc j).symm)).trans ((M.movedArc f j).trans (M.arc j).symm)
  rw [mapClass_trans _ _ (M.apply_circle f j 1) _, mapClass_symm, movedArc, movedArc, movedArc,
    mapClass_mapClass, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans_trans]
  rfl

/-- The frame loop conjugates the loop of the circle to its image. -/
theorem diffeoBoundaryAction_loop (f : Surface.diffeoGroup o (∅ : Set S)) (j : Fin (p + 1)) :
    diffeoBoundaryAction (M.circle_mem 0 1) f
        (fromPath ((M.arc j).trans ((toPath (circleClass (M.circle j))).trans (M.arc j).symm))) =
      (M.frameLoop f j)⁻¹ *
        fromPath ((M.arc j).trans ((toPath (circleClass (M.circle j))).trans (M.arc j).symm)) *
          M.frameLoop f j := by
  have hc : mapClass ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f j 1) (M.apply_circle f j 1)
      (toPath (circleClass (M.circle j))) = toPath (circleClass (M.circle j)) :=
    mapClass_eq_self _ (circleLoop (M.circle j)) (fun t => M.apply_circle f j _) _ _
  rw [diffeoBoundaryAction_apply, mapOfEq_eq_mapClass, mul_def, mul_def, inv_def]
  change mapClass ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f 0 1) (M.apply_circle f 0 1)
      ((M.arc j).trans ((toPath (circleClass (M.circle j))).trans (M.arc j).symm)) =
    ((M.movedArc f j).trans (M.arc j).symm).trans
      (((M.arc j).trans ((toPath (circleClass (M.circle j))).trans (M.arc j).symm)).trans
        ((M.movedArc f j).trans (M.arc j).symm).symm)
  rw [mapClass_trans _ _ (M.apply_circle f j 1) _, mapClass_trans _ _ (M.apply_circle f j 1) _,
    hc, mapClass_symm, ← movedArc]
  generalize M.movedArc f j = A
  generalize toPath (circleClass (M.circle j)) = C
  generalize M.arc j = B
  induction A using Path.Homotopic.Quotient.ind with | mk a => ?_
  induction B using Path.Homotopic.Quotient.ind with | mk b => ?_
  simp [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans,
    Path.Homotopic.Quotient.symm_trans_eq,
    Path.Homotopic.Quotient.symm_symm_eq]

/-- The pair of a diffeomorphism fixing the boundary. -/
def pair (f : Surface.diffeoGroup o (∅ : Set S)) : FramedPair h p :=
  ⟨fun j => M.marking (M.frameLoop f j),
    MulAut.congr M.marking (diffeoBoundaryAction (M.circle_mem 0 1) f)⟩

/-- The pair is framed. -/
theorem pair_mem (f : Surface.diffeoGroup o (∅ : Set S)) : M.pair f ∈ framedAut h p := by
  intro j
  change M.marking (diffeoBoundaryAction (M.circle_mem 0 1) f
    (M.marking.symm (Closing.circle h p j))) = _
  rw [← M.marking_circle j, M.marking.symm_apply_apply, M.diffeoBoundaryAction_loop, map_mul,
    map_mul, map_inv]
  rfl

/-- The pairs multiply. -/
theorem pair_mul (f f' : Surface.diffeoGroup o (∅ : Set S)) :
    M.pair (f * f') = M.pair f * M.pair f' := by
  refine SemidirectProduct.ext (funext fun j => ?_) ?_
  · simp only [SemidirectProduct.mul_left, Pi.mul_apply, pair, tupleAut_apply]
    rw [M.frameLoop_mul, map_mul]
    refine congrArg (M.marking (M.frameLoop f j) * ·) ?_
    change _ = M.marking (diffeoBoundaryAction _ f (M.marking.symm (M.marking _)))
    rw [M.marking.symm_apply_apply]
  · simp only [SemidirectProduct.mul_right, pair, map_mul]

/-- The framed automorphisms of diffeomorphisms fixing the boundary. -/
def diffeoAction : Surface.diffeoGroup o (∅ : Set S) →* framedAut h p :=
  MonoidHom.mk' (fun f => ⟨M.pair f, M.pair_mem f⟩) fun f f' => Subtype.ext (M.pair_mul f f')

/-- The framed automorphism is normalised at the first hole. -/
theorem diffeoAction_mem_normalised (f : Surface.diffeoGroup o (∅ : Set S)) :
    M.diffeoAction f ∈ normalisedAut h p 0 := by
  rw [mem_normalisedAut]
  change M.marking (M.frameLoop f 0) = 1
  rw [← map_one M.marking, frameLoop, movedArc, M.arc_zero]
  refine congrArg M.marking ?_
  have hrefl : mapClass ((f : S ≃ₜ S) : C(S, S)) (M.apply_circle f 0 1) (M.apply_circle f 0 1)
      (Path.Homotopic.Quotient.refl (M.circle 0 1)) =
      Path.Homotopic.Quotient.refl (M.circle 0 1) :=
    mapClass_eq_self _ (Path.refl _) (fun t => M.apply_circle f 0 1) _ _
  rw [hrefl]
  exact Path.Homotopic.Quotient.trans_symm _

/-- Isotopic diffeomorphisms give one framed automorphism. -/
theorem smoothIsotopicToOne_le_ker :
    Surface.smoothIsotopicToOne o (∅ : Set S) ≤ M.diffeoAction.ker := by
  intro f hf
  have hb := StableMappingClass.smoothIsotopicToOne_le_ker (o := o) (M.circle_mem 0 1) hf
  obtain ⟨F, hF, hs, h0, h1⟩ := hf
  refine Subtype.ext (SemidirectProduct.ext (funext fun j => ?_) ?_)
  · change M.marking (M.frameLoop f j) = 1
    have hrel : ((f : S ≃ₜ S) : C(S, S)).HomotopicRel (ContinuousMap.id S)
        {M.circle 0 1, M.circle j 1} :=
      ⟨⟨⟨⟨fun q => F (q.1 : ℝ) q.2,
        hs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)⟩,
        fun x => by simp [h0], fun x => by simp [h1]⟩, fun t x hx => ?_⟩⟩
    · rw [← map_one M.marking, frameLoop, movedArc,
        mapClass_eq_of_homotopicRel hrel (M.apply_circle f 0 1) (M.apply_circle f j 1) rfl rfl,
        mapClass_of_forall_eq (ContinuousMap.id S) (fun _ => rfl)]
      exact congrArg M.marking (Path.Homotopic.Quotient.trans_symm _)
    · rcases hx with rfl | rfl <;>
        exact ((hF t).1.2 _ (M.circle_mem _ 1)).trans (f.2.1.2 _ (M.circle_mem _ 1)).symm
  · change MulAut.congr M.marking (diffeoBoundaryAction (M.circle_mem 0 1) f) = 1
    rw [MonoidHom.mem_ker.1 hb, map_one]

/-- **The action of mapping classes on a marking**, in normalised framed automorphisms. -/
def normalisedAction : Surface.Mod o (∅ : Set S) →* normalisedAut h p 0 :=
  (QuotientGroup.lift _ M.diffeoAction M.smoothIsotopicToOne_le_ker).codRestrict _ fun x => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
    exact M.diffeoAction_mem_normalised f

/-- The action in the disc group. -/
def action : Surface.Mod o (∅ : Set S) →* discGroup h p :=
  (normalisedEquiv h p 0).toMonoidHom.comp M.normalisedAction

/-- The automorphism of the action is the action at the base point read in the marking. -/
theorem diffeoAction_right (f : Surface.diffeoGroup o (∅ : Set S))
    (a : FundamentalGroup S (M.circle 0 1)) :
    (M.diffeoAction f).1.right (M.marking a) =
      M.marking (diffeoBoundaryAction (M.circle_mem 0 1) f a) :=
  congrArg (fun b => M.marking (diffeoBoundaryAction (M.circle_mem 0 1) f b))
    (M.marking.symm_apply_apply a)

/-- The frames of the action are the frame loops read in the marking. -/
theorem diffeoAction_left (f : Surface.diffeoGroup o (∅ : Set S)) (j : Fin (p + 1)) :
    (M.diffeoAction f).1.left j = M.marking (M.frameLoop f j) := rfl

end HoledMarking

end StableMappingClass

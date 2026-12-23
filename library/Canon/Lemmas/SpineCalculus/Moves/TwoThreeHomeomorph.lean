/-
The homeomorphism of the glued spaces before and after a 2–3 move.
-/
import Canon.Lemmas.ThreeDIndex.BipyramidHomeo
import Canon.Lemmas.ThreeDIndex.Moves.TwoThree.Labels

/-!
# The spaces before and after a 2–3 move

In a 2–3 move the truncated bipyramid of two tetrahedra is slid along rays to that of three, the
slide fixing the outer sides, and the other tetrahedra are left as they are.  This gives a
homeomorphism of the two glued spaces when all vertices are ideal.

## Main results

* `SpineCalculus.TwoThree.spaceHomeomorph`: the homeomorphism of a 2–3 move.
-/

noncomputable section

open Set Function
open TuraevViro TuraevViro.GluedTetrahedra
open TuraevViro.GluedTetrahedra.IndexExamples.Bipyramid
  (IsOldPoint IsNewPoint bend unbend isNewPoint_bend isOldPoint_unbend unbend_bend bend_unbend
    bend_eq_self unbend_eq_self continuous_bend continuous_unbend)

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M]

/-- A tetrahedron truncated at all four vertices. -/
abbrev IdealPiece : Set (Fin 4 → ℝ) := truncatedTetrahedron fun _ => True

/-- The point of the glued space with given barycentric coordinates in a tetrahedron. -/
def gluedPoint (T : GluedTetrahedra M) (t : T.Tet) (x : IdealPiece) :
    GluedSpace T.side T.perm T.ideal :=
  Quot.mk _ ⟨t, x.1, x.2.1, fun a _ => x.2.2 a trivial⟩

/-- A point of the truncated tetrahedron with its vertices renamed. -/
def permPoint (g : Equiv.Perm (Fin 4)) (x : IdealPiece) : IdealPiece :=
  ⟨fun a => x.1 (g.symm a), ⟨fun _ => x.2.1.1 _, (Equiv.sum_comp g.symm x.1).trans x.2.1.2⟩,
    fun _ _ => x.2.2 _ trivial⟩

/-- The coordinates of a renamed point. -/
@[simp]
theorem permPoint_apply (g : Equiv.Perm (Fin 4)) (x : IdealPiece) (a : Fin 4) :
    (permPoint g x).1 a = x.1 (g.symm a) :=
  rfl

/-- A point with vertices renamed, at the new name of a vertex. -/
theorem permPoint_apply_apply (g : Equiv.Perm (Fin 4)) (x : IdealPiece) (a : Fin 4) :
    (permPoint g x).1 (g a) = x.1 a := by
  simp

/-- Renaming twice is renaming by the product. -/
theorem permPoint_permPoint (g h : Equiv.Perm (Fin 4)) (x : IdealPiece) :
    permPoint g (permPoint h x) = permPoint (g * h) x :=
  Subtype.ext <| funext fun _ => rfl

/-- Renaming by the identity changes nothing. -/
theorem permPoint_one (x : IdealPiece) : permPoint 1 x = x :=
  rfl

/-- The point of the glued space depends continuously on the coordinates. -/
theorem continuous_gluedPoint (T : GluedTetrahedra M) (t : T.Tet) :
    Continuous (gluedPoint T t) :=
  continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))

/-- A point of a side is the point glued to it. -/
theorem gluedPoint_neighbourSide (T : GluedTetrahedra M) (t : T.Tet) (a : Fin 4) (x : IdealPiece)
    (hx : x.1 a = 0) :
    gluedPoint T t x =
      gluedPoint T (T.neighbourSide t a).1 (permPoint (T.gluingPerm t a) x) := by
  obtain ⟨f, b, h⟩ := T.exists_side_eq (t, a)
  obtain ⟨rfl, rfl⟩ : (T.side (f, b)).1 = t ∧ (T.side (f, b)).2 = a := by simp [h]
  cases b
  · rw [neighbourSide_side_false, gluingPerm_side_false]
    exact Quot.sound ⟨f, rfl, hx, rfl, rfl⟩
  · rw [neighbourSide_side_true, gluingPerm_side_true]
    refine (Quot.sound ⟨f, rfl, ?_, rfl, funext fun c => ?_⟩).symm
    · show x.1 ((T.perm f).symm.symm (T.side (f, false)).2) = 0
      rw [Equiv.symm_symm, T.perm_apex]
      exact hx
    · show x.1 c = x.1 ((T.perm f).symm.symm ((T.perm f).symm c))
      rw [Equiv.symm_symm, Equiv.apply_symm_apply]

namespace TwoThree

variable {M' : Type*} [TopologicalSpace M'] {T : GluedTetrahedra M} {T' : GluedTetrahedra M'}
  (m : TwoThreeMove T T')

/-- The weights in the bipyramid of a point of `T₄` or `T₀`. -/
def oldWeight (j : Fin 2) (x : IdealPiece) : Fin 5 → ℝ :=
  (missedOld j).insertNth 0 fun i => x.1 ((m.oldOrder j).symm i)

/-- The weights in the bipyramid of a point of one of the three new tetrahedra. -/
def newWeight (k : Fin 3) (x : IdealPiece) : Fin 5 → ℝ :=
  (missedNew k).insertNth 0 fun i => x.1 ((m.newOrder k).symm i)

/-- A point of an old tetrahedron has weight zero at the missed name. -/
@[simp]
theorem oldWeight_missed (j : Fin 2) (x : IdealPiece) : oldWeight m j x (missedOld j) = 0 := by
  simp [oldWeight]

/-- A point of a new tetrahedron has weight zero at the missed name. -/
@[simp]
theorem newWeight_missed (k : Fin 3) (x : IdealPiece) : newWeight m k x (missedNew k) = 0 := by
  simp [newWeight]

/-- The weights of a point of an old tetrahedron are its coordinates. -/
@[simp]
theorem oldWeight_oldLabel (j : Fin 2) (x : IdealPiece) (a : Fin 4) :
    oldWeight m j x (m.oldLabel j a) = x.1 a := by
  simp [oldWeight, TwoThreeMove.oldLabel]

/-- The weights of a point of a new tetrahedron are its coordinates. -/
@[simp]
theorem newWeight_newLabel (k : Fin 3) (x : IdealPiece) (a : Fin 4) :
    newWeight m k x (m.newLabel k a) = x.1 a := by
  simp [newWeight, TwoThreeMove.newLabel]

/-- Every name is the missed one or that of a vertex of the old tetrahedron. -/
theorem eq_missedOld_or_exists_oldLabel (j : Fin 2) (i : Fin 5) :
    i = missedOld j ∨ ∃ a, i = m.oldLabel j a :=
  (eq_or_ne i (missedOld j)).imp_right fun h => ⟨_, (m.oldLabel_oldVertex h).symm⟩

/-- Every name is the missed one or that of a vertex of the new tetrahedron. -/
theorem eq_missedNew_or_exists_newLabel (k : Fin 3) (i : Fin 5) :
    i = missedNew k ∨ ∃ a, i = m.newLabel k a :=
  (eq_or_ne i (missedNew k)).imp_right fun h => ⟨_, (m.newLabel_newVertex h).symm⟩

/-- Weights vanishing at the missed name sum up over an old tetrahedron. -/
theorem sum_oldLabel {v : Fin 5 → ℝ} (j : Fin 2) (h : v (missedOld j) = 0) :
    ∑ a, v (m.oldLabel j a) = ∑ i, v i := by
  rw [Fin.sum_univ_succAbove v (missedOld j), h, zero_add]
  exact Equiv.sum_comp (m.oldOrder j) fun i => v ((missedOld j).succAbove i)

/-- Weights vanishing at the missed name sum up over a new tetrahedron. -/
theorem sum_newLabel {v : Fin 5 → ℝ} (k : Fin 3) (h : v (missedNew k) = 0) :
    ∑ a, v (m.newLabel k a) = ∑ i, v i := by
  rw [Fin.sum_univ_succAbove v (missedNew k), h, zero_add]
  exact Equiv.sum_comp (m.newOrder k) fun i => v ((missedNew k).succAbove i)

/-- The weights of a point of an old tetrahedron are those of an old point. -/
theorem isOldPoint_oldWeight (j : Fin 2) (x : IdealPiece) : IsOldPoint (oldWeight m j x) := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [← sum_oldLabel m j (oldWeight_missed m j x)]
    simpa using x.2.1.2
  · obtain rfl | ⟨a, rfl⟩ := eq_missedOld_or_exists_oldLabel m j i
    · simp only [oldWeight_missed]; norm_num
    · simpa using ⟨x.2.1.1 a, x.2.2 a trivial⟩
  · have := oldWeight_missed m j x
    fin_cases j
    exacts [.inr this, .inl this]

/-- The weights of a point of a new tetrahedron are those of a new point. -/
theorem isNewPoint_newWeight (k : Fin 3) (x : IdealPiece) : IsNewPoint (newWeight m k x) := by
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [← sum_newLabel m k (newWeight_missed m k x)]
    simpa using x.2.1.2
  · obtain rfl | ⟨a, rfl⟩ := eq_missedNew_or_exists_newLabel m k i
    · simp only [newWeight_missed]; norm_num
    · simpa using ⟨x.2.1.1 a, x.2.2 a trivial⟩
  · have := newWeight_missed m k x
    fin_cases k
    exacts [.inl this, .inr (.inl this), .inr (.inr this)]

/-- The point of `T₄` or `T₀` with given weights in the bipyramid. -/
def oldPiece (j : Fin 2) (v : {v // IsOldPoint v}) (h : v.1 (missedOld j) = 0) : IdealPiece :=
  ⟨fun a => v.1 (m.oldLabel j a),
    ⟨fun _ => (v.2.2.1 _).1, (sum_oldLabel m j h).trans v.2.1⟩, fun _ _ => (v.2.2.1 _).2⟩

/-- The point of a new tetrahedron with given weights in the bipyramid. -/
def newPiece (k : Fin 3) (v : {v // IsNewPoint v}) (h : v.1 (missedNew k) = 0) : IdealPiece :=
  ⟨fun a => v.1 (m.newLabel k a),
    ⟨fun _ => (v.2.2.1 _).1, (sum_newLabel m k h).trans v.2.1⟩, fun _ _ => (v.2.2.1 _).2⟩

/-- An old point lies in one of the two old tetrahedra. -/
theorem exists_missedOld (v : {v // IsOldPoint v}) : ∃ j, v.1 (missedOld j) = 0 := by
  obtain h | h := v.2.2.2
  exacts [⟨1, h⟩, ⟨0, h⟩]

/-- A new point lies in one of the three new tetrahedra. -/
theorem exists_missedNew (v : {v // IsNewPoint v}) : ∃ k, v.1 (missedNew k) = 0 := by
  obtain h | h | h := v.2.2.2
  exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

/-- The point of the space before the move with given weights in the bipyramid. -/
def landOld (v : {v // IsOldPoint v}) : GluedSpace T.side T.perm T.ideal :=
  gluedPoint T (m.oldTet (exists_missedOld v).choose)
    (oldPiece m _ v (exists_missedOld v).choose_spec)

/-- The point of the space after the move with given weights in the bipyramid. -/
def landNew (v : {v // IsNewPoint v}) : GluedSpace T'.side T'.perm T'.ideal :=
  gluedPoint T' (m.newTet (exists_missedNew v).choose)
    (newPiece m _ v (exists_missedNew v).choose_spec)

/-- Across the triangle `123` the vertices keep their names and the poles are exchanged. -/
theorem oldLabel_gluingPerm {a : Fin 4} (ha : m.oldLabel 0 a = 0) (c : Fin 4) :
    m.oldLabel 1 (T.gluingPerm (m.oldTet 0) a c) =
      if c = a then 4 else m.oldLabel 0 c := by
  obtain ⟨hn, hl⟩ := m.neighbourSide_inner ha
  split_ifs with hc
  · rw [hc, gluingPerm_apply_self, hn, m.oldLabel_oldVertex (by decide)]
  · exact hl c hc

/-- Across a triangle at the new edge the vertices keep their names and the two missed names are
exchanged. -/
theorem newLabel_gluingPerm {k l : Fin 3} (hkl : k ≠ l) {a : Fin 4}
    (ha : m.newLabel k a = missedNew l) (c : Fin 4) :
    m.newLabel l (T'.gluingPerm (m.newTet k) a c) =
      if c = a then missedNew k else m.newLabel k c := by
  obtain ⟨-, hl⟩ := m.neighbourSide_newTet hkl ha
  split_ifs with hc
  · rw [hc]
    obtain h | ⟨c', hc'⟩ := eq_missedNew_or_exists_newLabel m l (missedNew k)
    · exact absurd (missedNew_injective h) hkl
    · obtain ⟨c'', rfl⟩ := (T'.gluingPerm (m.newTet k) a).surjective c'
      rcases eq_or_ne c'' a with rfl | hne
      · exact hc'.symm
      · exact absurd (hc'.trans (hl c'' hne)).symm (m.newLabel_ne k c'')
  · exact hl c hc

/-- Any old tetrahedron that contains the weights gives the same point. -/
theorem landOld_eq (v : {v // IsOldPoint v}) (j : Fin 2) (h : v.1 (missedOld j) = 0) :
    landOld m v = gluedPoint T (m.oldTet j) (oldPiece m j v h) := by
  have key : ∀ (h0 : v.1 (missedOld 0) = 0) (h1 : v.1 (missedOld 1) = 0),
      gluedPoint T (m.oldTet 0) (oldPiece m 0 v h0) =
        gluedPoint T (m.oldTet 1) (oldPiece m 1 v h1) := by
    intro h0 h1
    have ha := m.oldLabel_oldVertex (show (0 : Fin 5) ≠ missedOld 0 by decide)
    rw [gluedPoint_neighbourSide T _ (m.oldVertex 0 0) (oldPiece m 0 v h0)
      (show v.1 _ = 0 by rw [ha]; exact h1), (m.neighbourSide_inner ha).1]
    congr 1
    refine Subtype.ext (funext fun c => ?_)
    obtain ⟨d, rfl⟩ := (T.gluingPerm (m.oldTet 0) (m.oldVertex 0 0)).surjective c
    rw [permPoint_apply_apply]
    show v.1 _ = v.1 _
    rw [oldLabel_gluingPerm m ha]
    split_ifs with hd
    · rw [hd, ha]
      exact h1.trans h0.symm
    · rfl
  have all : ∀ (i : Fin 2) (hi : v.1 (missedOld i) = 0),
      gluedPoint T (m.oldTet i) (oldPiece m i v hi) =
        gluedPoint T (m.oldTet j) (oldPiece m j v h) := by
    intro i hi
    fin_cases i <;> fin_cases j
    exacts [rfl, key _ _, (key _ _).symm, rfl]
  exact all _ (exists_missedOld v).choose_spec

/-- Any new tetrahedron that contains the weights gives the same point. -/
theorem landNew_eq (v : {v // IsNewPoint v}) (l : Fin 3) (h : v.1 (missedNew l) = 0) :
    landNew m v = gluedPoint T' (m.newTet l) (newPiece m l v h) := by
  have all : ∀ (k : Fin 3) (h₀ : v.1 (missedNew k) = 0),
      gluedPoint T' (m.newTet k) (newPiece m k v h₀) =
        gluedPoint T' (m.newTet l) (newPiece m l v h) := ?_
  · exact all _ (exists_missedNew v).choose_spec
  intro k h₀
  rcases eq_or_ne k l with rfl | hkl
  · rfl
  have ha := m.newLabel_newVertex (fun e => hkl (missedNew_injective e).symm :
    missedNew l ≠ missedNew k)
  rw [gluedPoint_neighbourSide T' _ (m.newVertex k (missedNew l)) (newPiece m k v h₀)
    (show v.1 _ = 0 by rw [ha]; exact h), (m.neighbourSide_newTet hkl ha).1]
  congr 1
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨d, rfl⟩ := (T'.gluingPerm (m.newTet k) (m.newVertex k (missedNew l))).surjective c
  rw [permPoint_apply_apply]
  show v.1 _ = v.1 _
  rw [newLabel_gluingPerm m hkl ha]
  split_ifs with hd
  · rw [hd, ha]
    exact h.trans h₀.symm
  · rfl

/-- The point before the move depends continuously on the weights. -/
theorem continuous_landOld : Continuous (landOld m) := by
  have hu : (Set.univ : Set {v // IsOldPoint v}) = ⋃ j, {v | v.1 (missedOld j) = 0} :=
    (eq_univ_of_forall fun v => mem_iUnion.2 (exists_missedOld v)).symm
  rw [← continuousOn_univ, hu]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun j => isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const)
    fun j => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr ?_ fun v => (landOld_eq m v.1 j v.2).symm
  refine (continuous_gluedPoint T _).comp (Continuous.subtype_mk ?_ _)
  exact continuous_pi fun a => (continuous_apply (m.oldLabel j a)).comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- The point after the move depends continuously on the weights. -/
theorem continuous_landNew : Continuous (landNew m) := by
  have hu : (Set.univ : Set {v // IsNewPoint v}) = ⋃ k, {v | v.1 (missedNew k) = 0} :=
    (eq_univ_of_forall fun v => mem_iUnion.2 (exists_missedNew v)).symm
  rw [← continuousOn_univ, hu]
  refine (locallyFinite_of_finite _).continuousOn_iUnion
    (fun j => isClosed_eq ((continuous_apply _).comp continuous_subtype_val) continuous_const)
    fun k => ?_
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.congr ?_ fun v => (landNew_eq m v.1 k v.2).symm
  refine (continuous_gluedPoint T' _).comp (Continuous.subtype_mk ?_ _)
  exact continuous_pi fun a => (continuous_apply (m.newLabel k a)).comp
    (continuous_subtype_val.comp continuous_subtype_val)

/-- The old weights depend continuously on the point. -/
theorem continuous_oldWeight (j : Fin 2) : Continuous (oldWeight m j) :=
  continuous_const.finInsertNth _
    (continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val)

/-- The new weights depend continuously on the point. -/
theorem continuous_newWeight (k : Fin 3) : Continuous (newWeight m k) :=
  continuous_const.finInsertNth _
    (continuous_pi fun _ => (continuous_apply _).comp continuous_subtype_val)

open Classical in
/-- Where a point before the move goes. -/
def forth (t : T.Tet) (x : IdealPiece) : GluedSpace T'.side T'.perm T'.ideal :=
  if h : t ∈ Set.range m.oldTet then
    landNew m ⟨bend (oldWeight m h.choose x), isNewPoint_bend (isOldPoint_oldWeight m _ x)⟩
  else gluedPoint T' (m.keep ⟨t, h⟩).1 x

open Classical in
/-- Where a point after the move goes. -/
def back (t : T'.Tet) (x : IdealPiece) : GluedSpace T.side T.perm T.ideal :=
  if h : t ∈ Set.range m.newTet then
    landOld m ⟨unbend (newWeight m h.choose x), isOldPoint_unbend (isNewPoint_newWeight m _ x)⟩
  else gluedPoint T (m.keep.symm ⟨t, h⟩).1 x

/-- On an old tetrahedron of the bipyramid the map is the slide. -/
theorem forth_oldTet (j : Fin 2) (x : IdealPiece) :
    forth m (m.oldTet j) x =
      landNew m ⟨bend (oldWeight m j x), isNewPoint_bend (isOldPoint_oldWeight m j x)⟩ := by
  have h : m.oldTet j ∈ Set.range m.oldTet := ⟨j, rfl⟩
  rw [forth, dif_pos h]
  congr 2
  rw [m.oldTet_injective h.choose_spec]

/-- On a new tetrahedron the inverse map is the slide back. -/
theorem back_newTet (k : Fin 3) (x : IdealPiece) :
    back m (m.newTet k) x =
      landOld m ⟨unbend (newWeight m k x), isOldPoint_unbend (isNewPoint_newWeight m k x)⟩ := by
  have h : m.newTet k ∈ Set.range m.newTet := ⟨k, rfl⟩
  rw [back, dif_pos h]
  congr 2
  rw [m.newTet_injective h.choose_spec]

/-- On a kept tetrahedron the map is the identity. -/
theorem forth_keep {t : T.Tet} (h : t ∉ Set.range m.oldTet) (x : IdealPiece) :
    forth m t x = gluedPoint T' (m.keep ⟨t, h⟩).1 x :=
  dif_neg h

/-- On a kept tetrahedron the inverse map is the identity. -/
theorem back_keep (t : {t : T.Tet // t ∉ Set.range m.oldTet}) (x : IdealPiece) :
    back m (m.keep t).1 x = gluedPoint T t.1 x := by
  rw [back, dif_neg (m.keep t).2]
  simp

/-- On a side with a corresponding side the map renames the vertices. -/
theorem forth_sideCorr {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Equiv.Perm (Fin 4)}
    (h : m.SideCorr x x' φ) (p : IdealPiece) (hp : p.1 x.2 = 0) :
    forth m x.1 p = gluedPoint T' x'.1 (permPoint φ p) := by
  obtain ⟨t, a⟩ := x
  obtain ⟨ht, rfl, rfl⟩ | ⟨j, k, rfl, hl, rfl, rfl⟩ := h.cases
  · rw [forth_keep m ht, permPoint_one]
  have hu : oldWeight m j p (missedNew k) = 0 := by simp only [← hl, oldWeight_oldLabel, hp]
  have hbend : bend (oldWeight m j p) = oldWeight m j p := by
    refine bend_eq_self (isOldPoint_oldWeight m j p) ?_
    fin_cases k
    exacts [.inl hu, .inr (.inl hu), .inr (.inr hu)]
  rw [forth_oldTet, landNew_eq m _ k ((congrFun hbend _).trans hu)]
  congr 1
  refine Subtype.ext (funext fun c => ?_)
  obtain ⟨d, rfl⟩ := (m.outerMap j k).surjective c
  rw [permPoint_apply_apply]
  show bend (oldWeight m j p) _ = _
  rw [hbend, m.newLabel_outerMap]
  rcases eq_or_ne d a with rfl | hd
  · rw [hl, Equiv.swap_apply_right, oldWeight_missed, hp]
  · rw [Equiv.swap_apply_of_ne_of_ne (m.oldLabel_ne j d)
      fun e => hd (m.oldLabel_injective j (e.trans hl.symm)), oldWeight_oldLabel]

/-- On a corresponding side the inverse map renames the vertices back. -/
theorem back_sideCorr {x : T.Tet × Fin 4} {x' : T'.Tet × Fin 4} {φ : Equiv.Perm (Fin 4)}
    (h : m.SideCorr x x' φ) (p : IdealPiece) (hp : p.1 x.2 = 0) :
    back m x'.1 (permPoint φ p) = gluedPoint T x.1 p := by
  obtain ⟨t, a⟩ := x
  obtain ⟨ht, rfl, rfl⟩ | ⟨j, k, rfl, hl, rfl, rfl⟩ := h.cases
  · rw [permPoint_one]
    exact back_keep m ⟨t, ht⟩ p
  set q := permPoint (m.outerMap j k) p
  have hw : newWeight m k q (missedOld j) = 0 := by
    have : m.newLabel k (m.outerMap j k a) = missedOld j := by
      rw [m.newLabel_outerMap, hl, Equiv.swap_apply_right]
    rw [← this, newWeight_newLabel, permPoint_apply_apply, hp]
  have hun : unbend (newWeight m k q) = newWeight m k q := by
    refine unbend_eq_self (isNewPoint_newWeight m k q) ?_
    fin_cases j
    exacts [.inr hw, .inl hw]
  rw [back_newTet, landOld_eq m _ j ((congrFun hun _).trans hw)]
  congr 1
  refine Subtype.ext (funext fun d => ?_)
  show unbend (newWeight m k q) _ = _
  rw [hun]
  rcases eq_or_ne d a with rfl | hd
  · rw [hl, newWeight_missed, hp]
  · rw [← m.newLabel_outerMap_of_ne hl hd, newWeight_newLabel, permPoint_apply_apply]

/-- The map respects every gluing before the move. -/
theorem forth_neighbourSide (t : T.Tet) (a : Fin 4) (p : IdealPiece) (hp : p.1 a = 0) :
    forth m t p = forth m (T.neighbourSide t a).1 (permPoint (T.gluingPerm t a) p) := by
  have inner : ∀ b, m.oldLabel 0 b = 0 → ∀ q : IdealPiece, q.1 b = 0 →
      forth m (m.oldTet 0) q =
        forth m (m.oldTet 1) (permPoint (T.gluingPerm (m.oldTet 0) b) q) := by
    intro b hb q hq
    rw [forth_oldTet, forth_oldTet]
    congr 2
    refine congrArg bend (funext fun i => ?_)
    obtain rfl | ⟨c, rfl⟩ := eq_missedOld_or_exists_oldLabel m 1 i
    · rw [oldWeight_missed, show missedOld 1 = m.oldLabel 0 b from hb.symm, oldWeight_oldLabel, hq]
    · obtain ⟨d, rfl⟩ := (T.gluingPerm (m.oldTet 0) b).surjective c
      rw [oldWeight_oldLabel, permPoint_apply_apply, oldLabel_gluingPerm m hb]
      split_ifs with hd
      · subst hd
        exact (oldWeight_missed m 0 q).trans hq.symm
      · rw [oldWeight_oldLabel]
  by_cases hc : ∀ j, t = m.oldTet j → ¬IsPole (m.oldLabel j a)
  · obtain ⟨x', φ, hx⟩ := m.exists_sideCorr (x := (t, a)) hc
    obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hx
    obtain ⟨hn, hg⟩ := m.glue_outer _ _ _ hx _ _ hy
    rw [forth_sideCorr m hx p hp, forth_sideCorr m hy]
    · rw [gluedPoint_neighbourSide T' x'.1 x'.2 _
        (by rw [← hx.apply, permPoint_apply_apply]; exact hp), hn, hg, permPoint_permPoint,
        permPoint_permPoint, inv_mul_cancel_right]
    · show (permPoint _ p).1 (T.neighbourSide t a).2 = 0
      rw [← gluingPerm_apply_self, permPoint_apply_apply, hp]
  · push Not at hc
    obtain ⟨j, rfl, hl⟩ := hc
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hl ⊢
    · have hb : m.oldLabel 0 a = 0 := hl.resolve_right (m.oldLabel_ne 0 a)
      show forth m (m.oldTet 0) p = _
      rw [inner a hb p hp, show (T.neighbourSide (m.oldTet 0) a).1 = m.oldTet 1 by
        rw [(m.neighbourSide_inner hb).1]]
    · have hb : m.oldLabel 1 a = 4 := hl.resolve_left (m.oldLabel_ne 1 a)
      have h0 := m.oldLabel_oldVertex (show (0 : Fin 5) ≠ missedOld 0 by decide)
      have ha : T.neighbourSide (m.oldTet 0) (m.oldVertex 0 0) = (m.oldTet 1, a) := by
        rw [(m.neighbourSide_inner h0).1, ← m.oldVertex_oldLabel 1 a, hb]
      have hn := T.neighbourSide_neighbourSide (m.oldTet 0) (m.oldVertex 0 0)
      have hg := T.gluingPerm_neighbourSide (m.oldTet 0) (m.oldVertex 0 0)
      rw [ha] at hn hg
      show forth m (m.oldTet 1) p = forth m (T.neighbourSide (m.oldTet 1) a).1
        (permPoint (T.gluingPerm (m.oldTet 1) a) p)
      rw [hn, hg, inner _ h0]
      · rw [permPoint_permPoint, ← Equiv.Perm.inv_def, mul_inv_cancel, permPoint_one]
      · rw [permPoint_apply, Equiv.symm_symm, gluingPerm_apply_self, ha]
        exact hp

/-- The inverse map respects every gluing after the move. -/
theorem back_neighbourSide (t : T'.Tet) (a : Fin 4) (p : IdealPiece) (hp : p.1 a = 0) :
    back m t p = back m (T'.neighbourSide t a).1 (permPoint (T'.gluingPerm t a) p) := by
  obtain ⟨k, l, hkl, ht, hl⟩ | ⟨x, φ, hx⟩ := m.inner_or_sideCorr (t, a)
  · obtain rfl : t = m.newTet k := ht
    rw [(m.neighbourSide_newTet hkl hl).1, back_newTet, back_newTet]
    congr 2
    refine congrArg unbend (funext fun i => ?_)
    obtain rfl | ⟨c, rfl⟩ := eq_missedNew_or_exists_newLabel m l i
    · rw [newWeight_missed, ← hl, newWeight_newLabel, hp]
    · obtain ⟨d, rfl⟩ := (T'.gluingPerm (m.newTet k) a).surjective c
      rw [newWeight_newLabel, permPoint_apply_apply, newLabel_gluingPerm m hkl hl]
      split_ifs with hd
      · rw [newWeight_missed, hd, hp]
      · rw [newWeight_newLabel]
  · obtain ⟨y', ψ, hy⟩ := m.exists_sideCorr_neighbourSide hx
    obtain ⟨hn, hg⟩ := m.glue_outer _ _ _ hx _ _ hy
    have hx2 : φ x.2 = a := hx.apply
    set q := permPoint φ⁻¹ p
    have hq : q.1 x.2 = 0 := by
      show p.1 (φ x.2) = 0
      rw [hx2, hp]
    have hpq : p = permPoint φ q := by
      rw [permPoint_permPoint, mul_inv_cancel, permPoint_one]
    dsimp only at hn hg
    rw [hn, hg, hpq, back_sideCorr m hx q hq, permPoint_permPoint, inv_mul_cancel_right,
      ← permPoint_permPoint, back_sideCorr m hy]
    · exact gluedPoint_neighbourSide T x.1 x.2 q hq
    · rw [← gluingPerm_apply_self, permPoint_apply_apply, hq]

/-- The map is continuous on each tetrahedron. -/
theorem continuous_forth (t : T.Tet) : Continuous (forth m t) := by
  by_cases h : t ∈ Set.range m.oldTet
  · obtain ⟨j, rfl⟩ := h
    refine Continuous.congr ?_ fun x => (forth_oldTet m j x).symm
    exact (continuous_landNew m).comp ((continuous_bend.comp
      ((continuous_oldWeight m j).subtype_mk fun x => isOldPoint_oldWeight m j x)).subtype_mk _)
  · exact Continuous.congr (continuous_gluedPoint T' _) fun x => (forth_keep m h x).symm

/-- The inverse map is continuous on each tetrahedron. -/
theorem continuous_back (t : T'.Tet) : Continuous (back m t) := by
  by_cases h : t ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := h
    refine Continuous.congr ?_ fun x => (back_newTet m k x).symm
    exact (continuous_landOld m).comp ((continuous_unbend.comp
      ((continuous_newWeight m k).subtype_mk fun x => isNewPoint_newWeight m k x)).subtype_mk _)
  · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, h⟩
    obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
    exact Continuous.congr (continuous_gluedPoint T _) fun x => (back_keep m s x).symm

variable (hT : ∀ t a, T.ideal t a)

include m hT in
/-- All vertices after the move are ideal. -/
theorem ideal_target : ∀ t a, T'.ideal t a := fun t a => by
  by_cases h : t ∈ Set.range m.newTet
  · obtain ⟨k, rfl⟩ := h
    obtain ⟨j, hj⟩ : ∃ j, m.newLabel k a ≠ missedOld j := by
      rcases eq_or_ne (m.newLabel k a) (missedOld 0) with e | e
      · exact ⟨1, e ▸ by decide⟩
      · exact ⟨0, e⟩
    exact (m.ideal_bipyramid j _ k a (m.oldLabel_oldVertex hj).symm).2 (hT _ _)
  · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, h⟩
    obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
    exact (m.ideal_keep s a).2 (hT _ _)

include hT in
/-- The map descends to the glued space. -/
theorem forth_glueStep (p q : Σ t : T.Tet, truncatedTetrahedron (T.ideal t))
    (h : GlueStep T.side T.perm T.ideal p q) :
    forth m p.1 ⟨p.2.1, p.2.2.1, fun a _ => p.2.2.2 a (hT _ a)⟩ =
      forth m q.1 ⟨q.2.1, q.2.2.1, fun a _ => q.2.2.2 a (hT _ a)⟩ := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨f, rfl, h0, rfl, hxy⟩ := h
  rw [forth_neighbourSide m _ (T.side (f, false)).2 _ h0, neighbourSide_side_false,
    gluingPerm_side_false]
  exact congrArg _ (Subtype.ext hxy.symm)

include hT in
/-- The inverse map descends to the glued space. -/
theorem back_glueStep (p q : Σ t : T'.Tet, truncatedTetrahedron (T'.ideal t))
    (h : GlueStep T'.side T'.perm T'.ideal p q) :
    back m p.1 ⟨p.2.1, p.2.2.1, fun a _ => p.2.2.2 a (ideal_target m hT _ a)⟩ =
      back m q.1 ⟨q.2.1, q.2.2.1, fun a _ => q.2.2.2 a (ideal_target m hT _ a)⟩ := by
  obtain ⟨t, x⟩ := p
  obtain ⟨t', y⟩ := q
  obtain ⟨f, rfl, h0, rfl, hxy⟩ := h
  rw [back_neighbourSide m _ (T'.side (f, false)).2 _ h0, neighbourSide_side_false,
    gluingPerm_side_false]
  exact congrArg _ (Subtype.ext hxy.symm)

/-- The map of the glued spaces of a 2–3 move. -/
def forthMap : GluedSpace T.side T.perm T.ideal → GluedSpace T'.side T'.perm T'.ideal :=
  Quot.lift (fun p => forth m p.1 ⟨p.2.1, p.2.2.1, fun a _ => p.2.2.2 a (hT _ a)⟩)
    (forth_glueStep m hT)

/-- The map of the glued spaces of a 3–2 move. -/
def backMap : GluedSpace T'.side T'.perm T'.ideal → GluedSpace T.side T.perm T.ideal :=
  Quot.lift (fun p => back m p.1 ⟨p.2.1, p.2.2.1, fun a _ => p.2.2.2 a (ideal_target m hT _ a)⟩)
    (back_glueStep m hT)

/-- The map of glued spaces at a point of a tetrahedron. -/
theorem forthMap_gluedPoint (t : T.Tet) (x : IdealPiece) :
    forthMap m hT (gluedPoint T t x) = forth m t x :=
  rfl

/-- The inverse map of glued spaces at a point of a tetrahedron. -/
theorem backMap_gluedPoint (t : T'.Tet) (x : IdealPiece) :
    backMap m hT (gluedPoint T' t x) = back m t x :=
  rfl

/-- The inverse map takes given new weights to the weights slid back. -/
theorem backMap_landNew (v : {v // IsNewPoint v}) :
    backMap m hT (landNew m v) = landOld m ⟨unbend v.1, isOldPoint_unbend v.2⟩ := by
  obtain ⟨k, hk⟩ := exists_missedNew v
  rw [landNew_eq m v k hk, backMap_gluedPoint, back_newTet]
  congr 2
  refine congrArg unbend (funext fun i => ?_)
  obtain rfl | ⟨a, rfl⟩ := eq_missedNew_or_exists_newLabel m k i
  · rw [newWeight_missed, hk]
  · exact newWeight_newLabel m k _ a

/-- The map takes given old weights to the weights slid forth. -/
theorem forthMap_landOld (v : {v // IsOldPoint v}) :
    forthMap m hT (landOld m v) = landNew m ⟨bend v.1, isNewPoint_bend v.2⟩ := by
  obtain ⟨j, hj⟩ := exists_missedOld v
  rw [landOld_eq m v j hj, forthMap_gluedPoint, forth_oldTet]
  congr 2
  refine congrArg bend (funext fun i => ?_)
  obtain rfl | ⟨a, rfl⟩ := eq_missedOld_or_exists_oldLabel m j i
  · rw [oldWeight_missed, hj]
  · exact oldWeight_oldLabel m j _ a

/-- **A 2–3 move does not change the space**: the glued spaces before and after it are
homeomorphic. -/
def spaceHomeomorph :
    GluedSpace T.side T.perm T.ideal ≃ₜ GluedSpace T'.side T'.perm T'.ideal where
  toFun := forthMap m hT
  invFun := backMap m hT
  left_inv := by
    rintro ⟨t, x⟩
    show backMap m hT (forth m t _) = _
    by_cases h : t ∈ Set.range m.oldTet
    · obtain ⟨j, rfl⟩ := h
      rw [forth_oldTet, backMap_landNew, landOld_eq m _ j]
      · refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
        exact (congrFun (unbend_bend (isOldPoint_oldWeight m j _)) _).trans
          (oldWeight_oldLabel m j _ a)
      · exact (congrFun (unbend_bend (isOldPoint_oldWeight m j _)) _).trans
          (oldWeight_missed m j _)
    · rw [forth_keep m h, backMap_gluedPoint, back_keep]
      rfl
  right_inv := by
    rintro ⟨t, x⟩
    show forthMap m hT (back m t _) = _
    by_cases h : t ∈ Set.range m.newTet
    · obtain ⟨k, rfl⟩ := h
      rw [back_newTet, forthMap_landOld, landNew_eq m _ k]
      · refine congrArg (Quot.mk _) (Sigma.subtype_ext rfl (funext fun a => ?_))
        exact (congrFun (bend_unbend (isNewPoint_newWeight m k _)) _).trans
          (newWeight_newLabel m k _ a)
      · exact (congrFun (bend_unbend (isNewPoint_newWeight m k _)) _).trans
          (newWeight_missed m k _)
    · obtain ⟨s, hs⟩ := m.keep.surjective ⟨t, h⟩
      obtain rfl : (m.keep s).1 = t := congrArg Subtype.val hs
      rw [back_keep, forthMap_gluedPoint, forth_keep m s.2]
      rfl
  continuous_toFun := continuous_quot_lift _ <| continuous_sigma fun t =>
    (continuous_forth m t).comp (continuous_subtype_val.subtype_mk _)
  continuous_invFun := continuous_quot_lift _ <| continuous_sigma fun t =>
    (continuous_back m t).comp (continuous_subtype_val.subtype_mk _)

end TwoThree

end SpineCalculus

end

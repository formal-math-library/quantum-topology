import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.GrothendieckGroup
import Canon.Other.Proofs.Lemmas.Category.Split.Sum
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Laws
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.ShiftBy

/-!
# Maps of presented 2-categories changing objects, letters, gradings and scalars

A map of letters together with a homomorphism of object groups in the other direction pulls the
objects of the target back to those of the source. Images of the generators, one for each object of
the target, then give images of all diagrams, and, if relations go to relations, a functor between
the completed categories of 1-arrows for every two objects of the target: a path goes to its image
if that leads between the two objects and to the empty sum otherwise.

## Main definitions

* `Canon.TwoPresentation.LetterMap`: images of letters and generators.
* `Canon.TwoPresentation.LetterMap.onCompletion`: the functor of completed 1-arrows.
* `Canon.TwoPresentation.LetterMap.k0Map`: the map of split Grothendieck groups.
-/

noncomputable section

open CategoryTheory CategoryTheory.Idempotents

namespace Canon

universe w w'

namespace TwoPresentation

open GradedTwoQuiver

variable {k k' L L' X X' Γ Γ' : Type*} [CommRing k] [CommRing k'] [Algebra k k'] [AddCommGroup X]
  [AddCommGroup X'] [AddCommGroup Γ] [AddCommGroup Γ']

/-- Images in `T` of the letters and the generators of `S`: an object of `T` lies over one of `S`,
and a generator has an image for each object of `T` to its right, with the image boundaries and
degree. -/
structure LetterMap (S : TwoPresentation.{w} k L X Γ) (T : TwoPresentation.{w'} k' L' X' Γ') where
  /-- The object of `S` below an object of `T`. -/
  obj : X' →+ X
  /-- The image of a letter. -/
  letter : L → L'
  /-- The change of degrees. -/
  degree : Γ →+ Γ'
  /-- An image path lies over the displacement of the path. -/
  obj_pathWeight : ∀ x : List L, obj (T.quiver.pathWeight (x.map letter)) = S.quiver.pathWeight x
  /-- The image of a generator with the given object of `T` to its right. -/
  map : X' → S.quiver.Gen → T.quiver.DiagramAlgebra k'
  map_mem : ∀ x g, map x g ∈ T.quiver.homogeneousDiagrams k' x ((S.quiver.source g).map letter)
    ((S.quiver.target g).map letter) (degree (S.quiver.degree (obj x) g))

namespace LetterMap

variable {S : TwoPresentation.{w} k L X Γ} {T : TwoPresentation.{w'} k' L' X' Γ'}
  (F : LetterMap S T) {lam mu nu : X'} {x y : List L} {n : Γ}

omit [Algebra k k'] in
/-- The object over the end of a path is the end below it. -/
lemma obj_add (lam : X') (v : List L) :
    F.obj (lam + T.quiver.pathWeight (v.map F.letter)) = F.obj lam + S.quiver.pathWeight v := by
  rw [map_add, F.obj_pathWeight]

/-- The map of combinations of diagrams, slice by slice. -/
def onDiagrams (lam : X') : S.quiver.DiagramAlgebra k →ₐ[k] T.quiver.DiagramAlgebra k' :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun s : S.quiver.Slice =>
    T.quiver.whisker k' (s.left.map F.letter) (s.right.map F.letter)
      (F.map (lam + T.quiver.pathWeight (s.right.map F.letter)) s.gen))

/-- The image of a slice. -/
lemma onDiagrams_slice (lam : X') (l : List L) (g : S.quiver.Gen) (r : List L) :
    F.onDiagrams lam (S.quiver.slice k l g r) = T.quiver.whisker k' (l.map F.letter)
      (r.map F.letter) (F.map (lam + T.quiver.pathWeight (r.map F.letter)) g) := by
  simp [onDiagrams, GradedTwoQuiver.slice, MonoidAlgebra.lift_single]

/-- Adding strands commutes with the map, the object moving past the strands on the right. -/
lemma onDiagrams_whisker (lam : X') (u v : List L) (a : S.quiver.DiagramAlgebra k) :
    F.onDiagrams lam (S.quiver.whisker k u v a) =
      T.quiver.whisker k' (u.map F.letter) (v.map F.letter)
        (F.onDiagrams (lam + T.quiver.pathWeight (v.map F.letter)) a) := by
  refine congrFun (congrArg DFunLike.coe (?_ : (F.onDiagrams lam).comp (S.quiver.whisker k u v) =
    ((T.quiver.whisker k' (u.map F.letter) (v.map F.letter)).restrictScalars k).comp
      (F.onDiagrams (lam + T.quiver.pathWeight (v.map F.letter))))) a
  refine MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun s => ?_) (by ext)
  show F.onDiagrams lam (S.quiver.whisker k u v (S.quiver.slice k s.left s.gen s.right)) =
    T.quiver.whisker k' (u.map F.letter) (v.map F.letter)
      (F.onDiagrams _ (S.quiver.slice k s.left s.gen s.right))
  simp [whisker_slice, onDiagrams_slice, whisker_whisker, add_assoc,
    add_comm (T.quiver.pathWeight (s.right.map F.letter))]

/-- An image of a homogeneous combination is homogeneous of the image degree. -/
lemma onDiagrams_mem_homogeneous {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k (F.obj lam) x y n) :
    F.onDiagrams lam a ∈ T.quiver.homogeneousDiagrams k' lam (x.map F.letter) (y.map F.letter)
      (F.degree n) := by
  rw [homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, ⟨hp, hn⟩, rfl⟩ := he
    revert hn hp
    suffices ∀ (q : List S.quiver.Slice) (x : List L), IsDiagram x q y →
        F.onDiagrams lam (MonoidAlgebra.single (FreeMonoid.ofList q) 1) ∈
          T.quiver.homogeneousDiagrams k' lam (x.map F.letter) (y.map F.letter)
            (F.degree (diagramDegree (F.obj lam) q)) by
      intro hp hn
      simpa [hn] using this (FreeMonoid.toList p) x hp
    intro q
    induction q with
    | nil =>
      intro x hx
      cases hx
      rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, map_one]
      simpa [diagramDegree] using
        one_mem_homogeneousDiagrams (k := k') (Q := T.quiver) lam (y.map F.letter)
    | cons s q ih =>
      intro x hx
      obtain ⟨rfl, hq⟩ := hx
      rw [single_cons, map_mul, onDiagrams_slice]
      refine mul_mem_homogeneousDiagrams (y := s.target.map F.letter)
        (m := F.degree (s.degree (F.obj lam))) ?_ (ih _ hq) ?_
      · have h := whisker_mem_homogeneousDiagrams (k := k') (s.left.map F.letter)
          (s.right.map F.letter) (lam := lam) rfl
          (F.map_mem (lam + T.quiver.pathWeight (s.right.map F.letter)) s.gen)
        simpa [Slice.source, Slice.target, Slice.degree, obj_add] using h
      · rw [← map_add]
        simp [diagramDegree]
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h

/-- An image of a combination of diagrams is one between the image boundaries. -/
lemma onDiagrams_mem {a : S.quiver.DiagramAlgebra k} (ha : a ∈ S.quiver.diagrams k x y) :
    F.onDiagrams lam a ∈ T.quiver.diagrams k' (x.map F.letter) (y.map F.letter) := by
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    refine homogeneousDiagrams_le lam _ _ _ (F.onDiagrams_mem_homogeneous
      (n := diagramDegree (F.obj lam) (FreeMonoid.toList p)) ?_)
    rw [homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨p, ⟨hp, rfl⟩, rfl⟩
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h

/-- Between image paths with different ends there is no combination of diagrams but zero. -/
lemma onDiagrams_eq_zero {a : S.quiver.DiagramAlgebra k} (ha : a ∈ S.quiver.diagrams k x y)
    (h : T.quiver.pathWeight (x.map F.letter) ≠ T.quiver.pathWeight (y.map F.letter)) :
    F.onDiagrams lam a = 0 := by
  have hm := F.onDiagrams_mem (lam := lam) ha
  have he : {p : FreeMonoid T.quiver.Slice |
      IsDiagram (x.map F.letter) (FreeMonoid.toList p) (y.map F.letter)} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun p hp => h hp.pathWeight_eq
  rw [diagrams, he, MonoidAlgebra.supported_eq_span_single, Set.image_empty,
    Submodule.span_empty] at hm
  exact (Submodule.mem_bot k').1 hm

/-- The defining relations of `S` go to relations of `T`. -/
def Respects : Prop :=
  ∀ (x : X') s t r, S.relation (F.obj x) s t r →
    F.onDiagrams x r ∈ T.relations x (s.map F.letter) (t.map F.letter)

variable {F}

/-- The interchange and the defining relations go to relations. -/
lemma Respects.localRelation (hF : F.Respects) {x : X'} {s t : List L}
    {r : S.quiver.DiagramAlgebra k} (hr : S.LocalRelation (F.obj x) s t r) :
    F.onDiagrams x r ∈ T.relations x (s.map F.letter) (t.map F.letter) := by
  cases hr with
  | given h => exact hF _ _ _ _ h
  | interchange g h m =>
    by_cases hh : T.quiver.pathWeight ((S.quiver.target h).map F.letter) =
        T.quiver.pathWeight ((S.quiver.source h).map F.letter)
    · have hs := slide (S := T) (lam := x) (u := []) (m := m.map F.letter) (v := [])
        (homogeneousDiagrams_le _ _ _ _
          (F.map_mem (x + T.quiver.pathWeight ((m ++ S.quiver.source h).map F.letter)) g))
        (homogeneousDiagrams_le _ _ _ _ (F.map_mem x h))
      simpa [Congr, onDiagrams_slice, hh] using hs
    · have h0 : ∀ u v : List L, ∀ z : X',
          F.onDiagrams z (S.quiver.slice k u h v) = 0 := fun u v z =>
        F.onDiagrams_eq_zero (slice_mem_diagrams u h v) (by simpa using fun e => hh e.symm)
      simp [h0]

/-- Relations go to relations. -/
lemma Respects.relations (hF : F.Respects) {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.relations (F.obj lam) x y) :
    F.onDiagrams lam a ∈ T.relations lam (x.map F.letter) (y.map F.letter) := by
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨u, v, s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    rw [← F.obj_add] at hr
    have h := whisker_mem_relations (S := T) (lam := lam) (u.map F.letter) (v.map F.letter) rfl
      (hF.localRelation hr)
    rw [map_mul, map_mul, F.onDiagrams_whisker]
    refine mul_mem_relations_right (y := (u ++ t ++ v).map F.letter)
      (mul_mem_relations_left (y := (u ++ s ++ v).map F.letter) (F.onDiagrams_mem hp) ?_)
      (F.onDiagrams_mem hq)
    simpa using h
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_of_tower_mem _ c h

/-- Congruent combinations go to congruent ones. -/
lemma Respects.congr (hF : F.Respects) {a b : S.quiver.DiagramAlgebra k}
    (h : S.Congr (F.obj lam) x y a b) :
    T.Congr lam (x.map F.letter) (y.map F.letter) (F.onDiagrams lam a) (F.onDiagrams lam b) := by
  simpa [Congr, map_sub] using hF.relations h

/-! ### Paths and 2-arrows -/

variable (F)

/-- The image of the path leads from the first object to the second. -/
def Lands (lam mu : X') (x : List L) : Prop :=
  lam + T.quiver.pathWeight (x.map F.letter) = mu

/-- The image of a shifted path that leads between the given objects. -/
def mapPath (M : S.ShiftedPath (F.obj lam) (F.obj mu)) (h : F.Lands lam mu M.path) :
    T.ShiftedPath lam mu :=
  ⟨M.path.map F.letter, h, F.degree M.shift⟩

/-- The degree of the image of a 2-arrow of shifted paths. -/
lemma onDiagrams_mem_shifted {M N : S.ShiftedPath (F.obj lam) (F.obj mu)}
    {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k (F.obj lam) M.path N.path (M.shift - N.shift)) :
    F.onDiagrams lam a ∈ T.quiver.homogeneousDiagrams k' lam (M.path.map F.letter)
      (N.path.map F.letter) (F.degree M.shift - F.degree N.shift) :=
  map_sub F.degree M.shift N.shift ▸ F.onDiagrams_mem_homogeneous ha

/-- The image of a representative, as a 2-arrow. -/
def onRep {M N : S.ShiftedPath (F.obj lam) (F.obj mu)} (hM : F.Lands lam mu M.path)
    (hN : F.Lands lam mu N.path) :
    S.quiver.homogeneousDiagrams k (F.obj lam) M.path N.path (M.shift - N.shift) →+
      T.TwoHom lam (M.path.map F.letter) (N.path.map F.letter)
        ((F.mapPath M hM).shift - (F.mapPath N hN).shift) :=
  AddMonoidHom.mk' (fun a => Submodule.Quotient.mk
      ⟨F.onDiagrams lam a.1, F.onDiagrams_mem_shifted a.2⟩) fun a b =>
    (congrArg Submodule.Quotient.mk (Subtype.ext (map_add (F.onDiagrams lam) a.1 b.1))).trans
      (Submodule.Quotient.mk_add _)

variable {F}

/-- The map of 2-arrows between shifted paths. -/
def onShifted (hF : F.Respects) {M N : S.ShiftedPath (F.obj lam) (F.obj mu)}
    (hM : F.Lands lam mu M.path) (hN : F.Lands lam mu N.path) :
    (M ⟶ N) →+ (F.mapPath M hM ⟶ F.mapPath N hN) :=
  QuotientAddGroup.lift
    (S.homogeneousRelations (F.obj lam) M.path N.path (M.shift - N.shift)).toAddSubgroup
    (F.onRep hM hN) fun a ha => (Submodule.Quotient.mk_eq_zero _).2
      (show F.onDiagrams lam a.1 ∈ T.relations lam (M.path.map F.letter) (N.path.map F.letter) from
        hF.relations ha)

/-- The image of the 2-arrow of a combination of diagrams. -/
lemma onShifted_homMk (hF : F.Respects) {M N : S.ShiftedPath (F.obj lam) (F.obj mu)}
    (hM : F.Lands lam mu M.path) (hN : F.Lands lam mu N.path) (a : S.quiver.DiagramAlgebra k)
    (ha : a ∈ S.quiver.homogeneousDiagrams k (F.obj lam) M.path N.path (M.shift - N.shift)) :
    onShifted hF hM hN (ShiftedPath.homMk a ha) =
      ShiftedPath.homMk (M := F.mapPath M hM) (N := F.mapPath N hN) (F.onDiagrams lam a)
        (F.onDiagrams_mem_shifted ha) :=
  rfl

/-- Identities go to identities. -/
lemma onShifted_id (hF : F.Respects) {M : S.ShiftedPath (F.obj lam) (F.obj mu)}
    (hM : F.Lands lam mu M.path) : onShifted hF hM hM (𝟙 M) = 𝟙 (F.mapPath M hM) := by
  rw [ShiftedPath.id_eq_homMk, onShifted_homMk, ShiftedPath.id_eq_homMk]
  exact ShiftedPath.homMk_eq _ _ (by simp [mapPath])

/-- Composites go to composites. -/
lemma onShifted_comp (hF : F.Respects) {M N N' : S.ShiftedPath (F.obj lam) (F.obj mu)}
    (hM : F.Lands lam mu M.path) (hN : F.Lands lam mu N.path) (hN' : F.Lands lam mu N'.path)
    (f : M ⟶ N) (g : N ⟶ N') :
    onShifted hF hM hN' (f ≫ g) = onShifted hF hM hN f ≫ onShifted hF hN hN' g := by
  obtain ⟨a, ha, rfl⟩ := ShiftedPath.exists_homMk f
  obtain ⟨b, hb, rfl⟩ := ShiftedPath.exists_homMk g
  rw [ShiftedPath.homMk_comp, onShifted_homMk, onShifted_homMk, onShifted_homMk]
  exact (ShiftedPath.homMk_eq (M := F.mapPath M hM) (N := F.mapPath N' hN') _
    (mul_mem_homogeneousDiagrams (F.onDiagrams_mem_shifted ha) (F.onDiagrams_mem_shifted hb)
      (sub_add_sub_cancel _ _ _)) (by simp [mapPath])).trans
    (ShiftedPath.homMk_comp (M := F.mapPath M hM) (N := F.mapPath N hN) (M' := F.mapPath N' hN')
      _ _ _ _).symm

/-- A composite through a path whose image leads elsewhere goes to zero. -/
lemma onShifted_comp_eq_zero (hF : F.Respects) {M N N' : S.ShiftedPath (F.obj lam) (F.obj mu)}
    (hM : F.Lands lam mu M.path) (hN : ¬F.Lands lam mu N.path) (hN' : F.Lands lam mu N'.path)
    (f : M ⟶ N) (g : N ⟶ N') : onShifted hF hM hN' (f ≫ g) = 0 := by
  obtain ⟨a, ha, rfl⟩ := ShiftedPath.exists_homMk f
  obtain ⟨b, hb, rfl⟩ := ShiftedPath.exists_homMk g
  rw [ShiftedPath.homMk_comp, onShifted_homMk]
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  show F.onDiagrams lam (a * b) ∈ T.relations lam _ _
  rw [map_mul, F.onDiagrams_eq_zero (lam := lam) (homogeneousDiagrams_le _ _ _ _ ha)
    fun e => hN ((congrArg (lam + ·) e.symm).trans hM), zero_mul]
  exact zero_mem _

variable (F)

open scoped Classical in
/-- The image of a formal sum: the images of the summands that lead between the given objects. -/
def matObj (lam mu : X') (M : Mat_ (S.ShiftedPath (F.obj lam) (F.obj mu))) :
    Mat_ (T.ShiftedPath lam mu) :=
  { ι := {i : M.ι // F.Lands lam mu (M.X i).path}, X := fun i => F.mapPath (M.X i.1) i.2 }

variable {F}

/-- The map of matrices of 2-arrows, entry by entry. -/
def matMap (hF : F.Respects) {M N : Mat_ (S.ShiftedPath (F.obj lam) (F.obj mu))} (f : M ⟶ N) :
    F.matObj lam mu M ⟶ F.matObj lam mu N :=
  fun i j => onShifted hF i.2 j.2 (f i.1 j.1)

/-- The functor of formal sums of 1-arrows. -/
def onMat (hF : F.Respects) (lam mu : X') :
    Mat_ (S.ShiftedPath (F.obj lam) (F.obj mu)) ⥤ Mat_ (T.ShiftedPath lam mu) where
  obj := F.matObj lam mu
  map f := matMap hF f
  map_id M := by
    ext ⟨i, hi⟩ ⟨j, hj⟩
    by_cases h : i = j
    · subst h
      refine ((congrArg (onShifted hF hi hj) (Mat_.id_apply_self M i)).trans
        (onShifted_id hF hi)).trans ?_
      exact (Mat_.id_apply_self (F.matObj lam mu M) ⟨i, hi⟩).symm
    · refine ((congrArg (onShifted hF hi hj) (Mat_.id_apply_of_ne M i j h)).trans
        (map_zero _)).trans ?_
      exact (Mat_.id_apply_of_ne (F.matObj lam mu M) ⟨i, hi⟩ ⟨j, hj⟩
        fun e => h (congrArg Subtype.val e)).symm
  map_comp {M N N'} f g := by
    classical
    ext ⟨i, hi⟩ ⟨l, hl⟩
    refine ((congrArg (onShifted hF hi hl) (Mat_.comp_apply f g i l)).trans
      (map_sum _ _ _)).trans ?_
    refine ((Fintype.sum_subtype_add_sum_subtype (fun j => F.Lands lam mu (N.X j).path)
      _).symm.trans ?_).trans (Mat_.comp_apply (matMap hF f) (matMap hF g) ⟨i, hi⟩ ⟨l, hl⟩).symm
    rw [Finset.sum_eq_zero (s := (Finset.univ :
        Finset {j : N.ι // ¬F.Lands lam mu (N.X j).path}))
      fun j _ => onShifted_comp_eq_zero hF hi j.2 hl _ _, add_zero]
    exact Finset.sum_congr rfl fun j _ => onShifted_comp hF hi j.2 hl _ _

instance (hF : F.Respects) (lam mu : X') : (onMat hF lam mu).Additive where
  map_add {_ _ f g} := by
    ext i j
    exact map_add (onShifted hF i.2 j.2) (f i.1 j.1) (g i.1 j.1)

/-- The functor of the completed categories of 1-arrows. -/
def onCompletion (hF : F.Respects) (lam mu : X') :
    Completion S (F.obj lam) (F.obj mu) ⥤ Completion T lam mu :=
  (functorExtension₂ _ _).obj (onMat hF lam mu)

instance (hF : F.Respects) (lam mu : X') : (onCompletion hF lam mu).Additive where
  map_add {_ _ f g} := Karoubi.hom_ext _ _ ((onMat hF lam mu).map_add (f := f.f) (g := g.f))

/-- The map of split Grothendieck groups. -/
def k0Map (hF : F.Respects) (lam mu : X') : K0 S (F.obj lam) (F.obj mu) →+ K0 T lam mu :=
  SplitK0.map (onCompletion hF lam mu)

/-- The class of a 1-arrow goes to the class of its image. -/
lemma k0Map_of (hF : F.Respects) (A : Completion S (F.obj lam) (F.obj mu)) :
    k0Map hF lam mu (K0.of A) = K0.of ((onCompletion hF lam mu).obj A) :=
  SplitK0.map_of _ A

open scoped Classical in
/-- A 1-arrow none of whose summands leads between the given objects goes to zero. -/
lemma k0Map_of_eq_zero (hF : F.Respects) (A : Completion S (F.obj lam) (F.obj mu))
    (h : ∀ i, ¬F.Lands lam mu (A.X.X i).path) : k0Map hF lam mu (K0.of A) = 0 := by
  refine (k0Map_of hF A).trans ((SplitK0.of_eq_sum (Y := fun _ : Empty =>
    (onCompletion hF lam mu).obj A) ∅ (fun r => r.elim) (fun r => r.elim) ?_ (by simp)
    (by simp)).trans Finset.sum_empty)
  rw [Finset.sum_empty]
  refine Karoubi.hom_ext _ _ ?_
  ext i
  exact absurd i.2 (h i.1)

/-! ### Horizontal composition -/

omit [Algebra k k'] in
/-- A juxtaposition whose right factor leads to the middle object leads to the last object exactly
when the left factor does. -/
lemma lands_append_iff {u v : List L} (hv : F.Lands lam mu v) :
    F.Lands lam nu (u ++ v) ↔ F.Lands mu nu u := by
  simp only [Lands, List.map_append, GradedTwoQuiver.pathWeight_append] at hv ⊢
  rw [← hv]
  abel_nf

omit [Algebra k k'] in
/-- The image of a juxtaposition of paths is the juxtaposition of the images. -/
lemma mapPath_hcomp {M : S.ShiftedPath (F.obj mu) (F.obj nu)}
    {N : S.ShiftedPath (F.obj lam) (F.obj mu)} (hM : F.Lands mu nu M.path)
    (hN : F.Lands lam mu N.path) (h : F.Lands lam nu (M.hcomp N).path) :
    F.mapPath (M.hcomp N) h = (F.mapPath M hM).hcomp (F.mapPath N hN) :=
  ShiftedPath.ext' List.map_append (map_add F.degree _ _)

/-- The map of 2-arrows respects juxtaposition. -/
lemma onShifted_hcompHom (hF : F.Respects) {M M' : S.ShiftedPath (F.obj mu) (F.obj nu)}
    {N N' : S.ShiftedPath (F.obj lam) (F.obj mu)} (hM : F.Lands mu nu M.path)
    (hM' : F.Lands mu nu M'.path) (hN : F.Lands lam mu N.path) (hN' : F.Lands lam mu N'.path)
    (h : F.Lands lam nu (M.hcomp N).path) (h' : F.Lands lam nu (M'.hcomp N').path)
    (f : M ⟶ M') (g : N ⟶ N') :
    onShifted hF h h' (ShiftedPath.hcompHom f g) ≍
      ShiftedPath.hcompHom (onShifted hF hM hM' f) (onShifted hF hN hN' g) := by
  obtain ⟨a, ha, rfl⟩ := ShiftedPath.exists_homMk f
  obtain ⟨b, hb, rfl⟩ := ShiftedPath.exists_homMk g
  rw [ShiftedPath.hcompHom_homMk ha hb, onShifted_homMk hF hM hM' a ha,
    onShifted_homMk hF hN hN' b hb]
  refine (heq_of_eq (onShifted_homMk hF h h' _ _)).trans (HEq.trans ?_ (heq_of_eq
    (ShiftedPath.hcompHom_homMk (F := F.mapPath M hM) (F' := F.mapPath M' hM')
      (G := F.mapPath N hN) (G' := F.mapPath N' hN') (F.onDiagrams_mem_shifted ha)
      (F.onDiagrams_mem_shifted hb)).symm))
  refine ShiftedPath.heq_of_comp_eqToHom (ShiftedPath.mk_comp_eqToHom (mapPath_hcomp hM hN h)
    (mapPath_hcomp hM' hN' h') _ _ ?_)
  rw [map_mul, onDiagrams_whisker, onDiagrams_whisker]
  simp only [Lands] at hN
  simp [mapPath, hN]

open scoped Classical in
/-- The functor respects composition of 1-arrows when a juxtaposition leads to the last object
exactly if both factors lead to theirs. -/
def onCompletionHcompIso (hF : F.Respects) (A : Completion S (F.obj mu) (F.obj nu))
    (B : Completion S (F.obj lam) (F.obj mu))
    (h : ∀ i j, F.Lands lam nu ((A.X.X i).path ++ (B.X.X j).path) →
      F.Lands lam mu (B.X.X j).path) :
    (onCompletion hF lam nu).obj (Completion.hcomp A B) ≅
      Completion.hcomp ((onCompletion hF mu nu).obj A) ((onCompletion hF lam mu).obj B) :=
  Mat_.karoubiReindexEqIso
    { toFun := fun p => (⟨p.1.1, (lands_append_iff (h _ _ p.2)).1 p.2⟩,
        ⟨p.1.2, h p.1.1 p.1.2 p.2⟩)
      invFun := fun q => ⟨(q.1.1, q.2.1), (lands_append_iff q.2.2).2 q.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    (fun p => mapPath_hcomp ((lands_append_iff (h _ _ p.2)).1 p.2) (h p.1.1 p.1.2 p.2) p.2)
    fun p q => onShifted_hcompHom hF _ _ _ _ p.2 q.2 (A.p p.1.1 q.1.1) (B.p p.1.2 q.1.2)

/-- The map respects products of classes when the right factor leads to the middle object. -/
lemma k0Map_mul_of (hF : F.Respects) (A : Completion S (F.obj mu) (F.obj nu))
    (B : Completion S (F.obj lam) (F.obj mu)) (hB : ∀ j, F.Lands lam mu (B.X.X j).path) :
    k0Map hF lam nu (K0.mul S _ _ _ (K0.of A) (K0.of B)) =
      K0.mul T lam mu nu (k0Map hF mu nu (K0.of A)) (k0Map hF lam mu (K0.of B)) := by
  rw [K0.mul_of_of, k0Map_of, k0Map_of, k0Map_of, K0.mul_of_of]
  exact SplitK0.of_eq_of_iso (onCompletionHcompIso hF A B fun _ j _ => hB j)

/-- The map respects products with a left factor all of whose summands lead from the middle object
to the last. -/
lemma k0Map_mul_of_left (hF : F.Respects) (A : Completion S (F.obj mu) (F.obj nu))
    (hA : ∀ i, F.Lands mu nu (A.X.X i).path) (b : K0 S (F.obj lam) (F.obj mu)) :
    k0Map hF lam nu (K0.mul S _ _ _ (K0.of A) b) =
      K0.mul T lam mu nu (k0Map hF mu nu (K0.of A)) (k0Map hF lam mu b) := by
  refine DFunLike.congr_fun (f := (k0Map hF lam nu).comp (K0.mul S _ _ _ (K0.of A)))
    (g := (K0.mul T lam mu nu (k0Map hF mu nu (K0.of A))).comp (k0Map hF lam mu))
    (SplitK0.hom_ext fun B => ?_) b
  show k0Map hF lam nu (K0.mul S _ _ _ (K0.of A) (K0.of B)) =
    K0.mul T lam mu nu (k0Map hF mu nu (K0.of A)) (k0Map hF lam mu (K0.of B))
  rw [K0.mul_of_of, k0Map_of, k0Map_of, k0Map_of, K0.mul_of_of]
  refine SplitK0.of_eq_of_iso (onCompletionHcompIso hF A B fun i j h => ?_)
  have h' := hA i
  simp only [Lands, List.map_append, GradedTwoQuiver.pathWeight_append] at h h' ⊢
  rw [← add_left_inj (T.quiver.pathWeight ((A.X.X i).path.map F.letter)), h']
  refine Eq.trans ?_ h
  abel

/-- The map respects all products when every path between the objects below the first two objects
has an image between them. -/
lemma k0Map_mul (hF : F.Respects)
    (h : ∀ v, F.obj lam + S.quiver.pathWeight v = F.obj mu → F.Lands lam mu v)
    (a : K0 S (F.obj mu) (F.obj nu)) (b : K0 S (F.obj lam) (F.obj mu)) :
    k0Map hF lam nu (K0.mul S _ _ _ a b) =
      K0.mul T lam mu nu (k0Map hF mu nu a) (k0Map hF lam mu b) := by
  refine DFunLike.congr_fun (f := (k0Map hF lam nu).comp (K0.mul S _ _ _ a))
    (g := (K0.mul T lam mu nu (k0Map hF mu nu a)).comp (k0Map hF lam mu))
    (SplitK0.hom_ext fun B => ?_) b
  refine DFunLike.congr_fun
    (f := (k0Map hF lam nu).comp ((K0.mul S _ _ _).flip (K0.of B)))
    (g := ((K0.mul T lam mu nu).flip (k0Map hF lam mu (K0.of B))).comp (k0Map hF mu nu))
    (SplitK0.hom_ext fun A => ?_) a
  exact k0Map_mul_of hF A B fun j => h _ (B.X.X j).weight_eq

open scoped Classical in
/-- The image of one path is the image path. -/
def onCompletionOfIso (hF : F.Respects) (M : S.ShiftedPath (F.obj lam) (F.obj mu))
    (hM : F.Lands lam mu M.path) {N : T.ShiftedPath lam mu} (hN : F.mapPath M hM = N) :
    (onCompletion hF lam mu).obj (Completion.of M) ≅ Completion.of N :=
  Mat_.karoubiReindexEqIso (Equiv.subtypeUnivEquiv fun _ => hM) (fun _ => hN) fun _ _ => by
    subst hN
    exact heq_of_eq ((congrArg (onShifted hF hM hM)
      (Mat_.id_apply_self ((Mat_.embedding _).obj M) PUnit.unit)).trans ((onShifted_id hF hM).trans
        (Mat_.id_apply_self ((Mat_.embedding _).obj (F.mapPath M hM)) PUnit.unit).symm))

/-- The class of an identity goes to the class of an identity. -/
lemma k0Map_one (hF : F.Respects) (lam : X') :
    k0Map hF lam lam (K0.one S (F.obj lam)) = K0.one T lam :=
  (k0Map_of hF _).trans (SplitK0.of_eq_of_iso (onCompletionOfIso hF
    (ShiftedPath.identity S (F.obj lam)) (by simp [Lands, ShiftedPath.identity])
    (ShiftedPath.ext' rfl (map_zero F.degree))))

/-- The class of a path goes to the class of the image path. -/
lemma k0Map_ofPath (hF : F.Respects) (v : List L)
    (h : F.obj lam + S.quiver.pathWeight v = F.obj mu) (h' : F.Lands lam mu v) :
    k0Map hF lam mu (K0.ofPath v h) = K0.ofPath (v.map F.letter) h' :=
  (k0Map_of hF _).trans (SplitK0.of_eq_of_iso (onCompletionOfIso hF ⟨v, h, 0⟩ h'
    (ShiftedPath.ext' rfl (map_zero F.degree))))

open scoped Classical in
/-- The image of a summand of one path is the summand of the image path cut out by the image of the
idempotent. -/
def onCompletionSummandIso (hF : F.Respects) {M : S.ShiftedPath (F.obj lam) (F.obj mu)}
    (hM : F.Lands lam mu M.path) (e : M ⟶ M) (he : e ≫ e = e) {N : T.ShiftedPath lam mu}
    (f : N ⟶ N) (hf : f ≫ f = f) (hN : F.mapPath M hM = N) (hef : onShifted hF hM hM e ≍ f) :
    (onCompletion hF lam mu).obj ⟨(Mat_.embedding _).obj M, (Mat_.embedding _).map e,
        by rw [← Functor.map_comp, he]⟩ ≅
      ⟨(Mat_.embedding _).obj N, (Mat_.embedding _).map f, by rw [← Functor.map_comp, hf]⟩ :=
  Mat_.karoubiReindexEqIso (Equiv.subtypeUnivEquiv fun _ => hM) (fun _ => hN) fun _ _ => hef

/-! ### Shifts -/

omit [Algebra k k'] in
/-- The image of a shifted path is the shifted image. -/
lemma mapPath_shiftBy (n : Γ) {M : S.ShiftedPath (F.obj lam) (F.obj mu)}
    (hM : F.Lands lam mu M.path) :
    F.mapPath (M.shiftBy n) hM = (F.mapPath M hM).shiftBy (F.degree n) :=
  ShiftedPath.ext' rfl (map_add F.degree _ _)

open scoped Classical in
/-- The functor takes the shift by `n` to the shift by the image of `n`. -/
def onCompletionShiftIso (hF : F.Respects) (n : Γ) (A : Completion S (F.obj lam) (F.obj mu)) :
    (onCompletion hF lam mu).obj (A.shiftBy n) ≅
      ((onCompletion hF lam mu).obj A).shiftBy (F.degree n) :=
  Mat_.karoubiReindexEqIso (Equiv.refl _)
    (fun i => mapPath_shiftBy n (M := A.X.X i.1) i.2) fun i j => by
    show onShifted hF (M := (A.X.X i.1).shiftBy n) (N := (A.X.X j.1).shiftBy n) i.2 j.2
        ((ShiftedPath.shiftFunctor n).map (A.p i.1 j.1)) ≍
      (ShiftedPath.shiftFunctor (F.degree n)).map
        (onShifted hF (M := A.X.X i.1) (N := A.X.X j.1) i.2 j.2 (A.p i.1 j.1))
    obtain ⟨a, ha, e⟩ := ShiftedPath.exists_homMk (A.p i.1 j.1)
    rw [← e]
    exact ShiftedPath.heq_of_comp_eqToHom (ShiftedPath.mk_comp_eqToHom
      (mapPath_shiftBy n (M := A.X.X i.1) i.2) (mapPath_shiftBy n (M := A.X.X j.1) j.2) _ _ rfl)

/-- The class of a shifted 1-arrow goes to the shifted class. -/
lemma k0Map_of_shiftBy (hF : F.Respects) (n : Γ) (A : Completion S (F.obj lam) (F.obj mu)) :
    k0Map hF lam mu (K0.of (A.shiftBy n)) =
      K0.of (((onCompletion hF lam mu).obj A).shiftBy (F.degree n)) :=
  (k0Map_of hF _).trans (SplitK0.of_eq_of_iso (onCompletionShiftIso hF n A))

section Graded

variable {S₀ : TwoPresentation.{w} k L X ℤ}

/-- Between presentations graded by the integers the map takes a power of the variable to the
power by the image degree. -/
lemma k0Map_T_smul {T₀ : TwoPresentation.{w'} k' L' X' ℤ} {F : LetterMap S₀ T₀} (hF : F.Respects)
    (n : ℤ) (a : K0 S₀ (F.obj lam) (F.obj mu)) :
    k0Map hF lam mu ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • a) =
      (LaurentPolynomial.T (F.degree n) : LaurentPolynomial ℤ) • k0Map hF lam mu a := by
  refine DFunLike.congr_fun (f := (k0Map hF lam mu).comp
    (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T n : LaurentPolynomial ℤ)))
    (g := (DistribSMul.toAddMonoidHom _
      (LaurentPolynomial.T (F.degree n) : LaurentPolynomial ℤ)).comp (k0Map hF lam mu))
    (SplitK0.hom_ext fun A => ?_) a
  show k0Map hF lam mu ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of A) =
    (LaurentPolynomial.T (F.degree n) : LaurentPolynomial ℤ) • k0Map hF lam mu (K0.of A)
  rw [K0.T_smul_of, k0Map_of_shiftBy, k0Map_of, K0.T_smul_of]

/-- When the image degrees vanish, a power of the variable acts trivially on images. -/
lemma k0Map_T_smul_of_degree_eq_zero {F : LetterMap S₀ T} (hF : F.Respects) {n : ℤ}
    (hn : F.degree n = 0) (a : K0 S₀ (F.obj lam) (F.obj mu)) :
    k0Map hF lam mu ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • a) = k0Map hF lam mu a := by
  refine DFunLike.congr_fun (f := (k0Map hF lam mu).comp
    (DistribSMul.toAddMonoidHom _ (LaurentPolynomial.T n : LaurentPolynomial ℤ)))
    (g := k0Map hF lam mu) (SplitK0.hom_ext fun A => ?_) a
  show k0Map hF lam mu ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • K0.of A) =
    k0Map hF lam mu (K0.of A)
  rw [K0.T_smul_of, k0Map_of_shiftBy, k0Map_of, hn]
  exact SplitK0.of_eq_of_iso (Completion.shiftByZeroIso _)

end Graded

end LetterMap

end TwoPresentation

end Canon

end

import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Iso
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PresentedTwoCategory.Diagrams

/-!
# Maps of presented 2-categories given on generators

A combination of diagrams for every generator and every object to its right extends to all
diagrams, slice by slice. If it sends the defining relations to relations, it descends to the
spaces of 2-arrows and respects both compositions. Two such maps which are inverse to each other on
generators give an isomorphism.

## Main definitions

* `Canon.TwoPresentation.GeneratorMap`: images of the generators.
* `Canon.TwoPresentation.GeneratorMap.onHom`: the map of 2-arrows.
* `Canon.TwoPresentation.GeneratorMap.toIso`: the isomorphism given by two inverse maps.
-/

noncomputable section

namespace Canon

universe w w'

variable {k L X Γ : Type*} [CommRing k] [AddCommGroup X] [AddCommGroup Γ]

namespace TwoPresentation

open GradedTwoQuiver

/-- Images for the generators of `S` among the diagrams of `T`, one for each object to the right,
with the same boundaries and the same degree. -/
structure GeneratorMap (S : TwoPresentation.{w} k L X Γ) (T : TwoPresentation.{w'} k L X Γ) where
  /-- The letters have the same displacement in both. -/
  pathWeight_eq : ∀ x, S.quiver.pathWeight x = T.quiver.pathWeight x
  /-- The image of a generator with the given object to its right. -/
  map : X → S.quiver.Gen → T.quiver.DiagramAlgebra k
  map_mem : ∀ x g, map x g ∈ T.quiver.homogeneousDiagrams k x (S.quiver.source g)
    (S.quiver.target g) (S.quiver.degree x g)

namespace GeneratorMap

variable {S : TwoPresentation.{w} k L X Γ} {T : TwoPresentation.{w'} k L X Γ}
  (F : GeneratorMap S T) {lam : X} {x y : List L} {n : Γ}

/-- The map of combinations of diagrams, slice by slice. -/
def onDiagrams (lam : X) : S.quiver.DiagramAlgebra k →ₐ[k] T.quiver.DiagramAlgebra k :=
  MonoidAlgebra.lift k _ _ (FreeMonoid.lift fun s : S.quiver.Slice =>
    T.quiver.whisker k s.left s.right (F.map (lam + S.quiver.pathWeight s.right) s.gen))

lemma onDiagrams_slice (lam : X) (l : List L) (g : S.quiver.Gen) (r : List L) :
    F.onDiagrams lam (S.quiver.slice k l g r) =
      T.quiver.whisker k l r (F.map (lam + S.quiver.pathWeight r) g) := by
  simp [onDiagrams, GradedTwoQuiver.slice, MonoidAlgebra.lift_single]

/-- Adding strands commutes with the map, the object moving past the strands on the right. -/
lemma onDiagrams_whisker (lam : X) (u v : List L) (a : S.quiver.DiagramAlgebra k) :
    F.onDiagrams lam (S.quiver.whisker k u v a) =
      T.quiver.whisker k u v (F.onDiagrams (lam + S.quiver.pathWeight v) a) := by
  refine congrFun (congrArg DFunLike.coe (?_ : (F.onDiagrams lam).comp (S.quiver.whisker k u v) =
    (T.quiver.whisker k u v).comp (F.onDiagrams (lam + S.quiver.pathWeight v)))) a
  refine MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun s => ?_) (by ext)
  show F.onDiagrams lam (S.quiver.whisker k u v (S.quiver.slice k s.left s.gen s.right)) =
    T.quiver.whisker k u v (F.onDiagrams _ (S.quiver.slice k s.left s.gen s.right))
  simp [whisker_slice, onDiagrams_slice, whisker_whisker, add_assoc,
    add_comm (S.quiver.pathWeight s.right)]

lemma onDiagrams_mem_homogeneous {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.quiver.homogeneousDiagrams k lam x y n) :
    F.onDiagrams lam a ∈ T.quiver.homogeneousDiagrams k lam x y n := by
  rw [homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, ⟨hp, hn⟩, rfl⟩ := he
    revert hn hp
    suffices ∀ (q : List S.quiver.Slice) (x : List L), IsDiagram x q y →
        F.onDiagrams lam (MonoidAlgebra.single (FreeMonoid.ofList q) 1) ∈
          T.quiver.homogeneousDiagrams k lam x y (diagramDegree lam q) by
      intro hp hn
      simpa [hn] using this (FreeMonoid.toList p) x hp
    intro q
    induction q with
    | nil =>
      intro x hx
      cases hx
      rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, map_one]
      simpa [diagramDegree] using one_mem_homogeneousDiagrams (k := k) (Q := T.quiver) lam y
    | cons s q ih =>
      intro x hx
      obtain ⟨rfl, hq⟩ := hx
      rw [single_cons, map_mul, onDiagrams_slice]
      refine mul_mem_homogeneousDiagrams (y := s.target) ?_ (ih _ hq) (m := s.degree lam) ?_
      · exact whisker_mem_homogeneousDiagrams s.left s.right (by rw [F.pathWeight_eq])
          (F.map_mem _ _)
      · simp [diagramDegree]
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

lemma onDiagrams_mem {a : S.quiver.DiagramAlgebra k} (ha : a ∈ S.quiver.diagrams k x y) :
    F.onDiagrams lam a ∈ T.quiver.diagrams k x y := by
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    refine homogeneousDiagrams_le lam x y _ (F.onDiagrams_mem_homogeneous
      (n := diagramDegree lam (FreeMonoid.toList p)) ?_)
    rw [homogeneousDiagrams, MonoidAlgebra.supported_eq_span_single]
    exact Submodule.subset_span ⟨p, ⟨hp, rfl⟩, rfl⟩
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- The defining relations of `S` go to relations of `T`. -/
def Respects : Prop :=
  ∀ x s t r, S.relation x s t r → F.onDiagrams x r ∈ T.relations x s t

variable {F}

lemma Respects.localRelation (hF : F.Respects) {x : X} {s t : List L}
    {r : S.quiver.DiagramAlgebra k} (hr : S.LocalRelation x s t r) :
    F.onDiagrams x r ∈ T.relations x s t := by
  cases hr with
  | given h => exact hF _ _ _ _ h
  | interchange g h m =>
    have hh : S.quiver.pathWeight (S.quiver.target h) = S.quiver.pathWeight (S.quiver.source h) :=
      S.quiver.weight_target h
    have hs := slide (S := T) (lam := x) (u := []) (m := m) (v := [])
      (homogeneousDiagrams_le _ _ _ _
        (F.map_mem (x + S.quiver.pathWeight (m ++ S.quiver.source h)) g))
      (homogeneousDiagrams_le _ _ _ _ (F.map_mem x h))
    simpa [Congr, onDiagrams_slice, hh] using hs

/-- Relations go to relations. -/
lemma Respects.relations (hF : F.Respects) {a : S.quiver.DiagramAlgebra k}
    (ha : a ∈ S.relations lam x y) : F.onDiagrams lam a ∈ T.relations lam x y := by
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨u, v, s, t, r, p, q, hr, hp, hq, rfl⟩ := he
    rw [map_mul, map_mul, F.onDiagrams_whisker]
    exact mul_mem_relations_right (y := u ++ t ++ v)
      (mul_mem_relations_left (y := u ++ s ++ v) (F.onDiagrams_mem hp)
        (whisker_mem_relations u v (by rw [F.pathWeight_eq]) (hF.localRelation hr)))
      (F.onDiagrams_mem hq)
  | zero => simp
  | add e e' _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul c e _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

/-- Congruent combinations go to congruent ones. -/
lemma Respects.congr (hF : F.Respects) {a b : S.quiver.DiagramAlgebra k}
    (h : S.Congr lam x y a b) : T.Congr lam x y (F.onDiagrams lam a) (F.onDiagrams lam b) := by
  simpa [Congr, map_sub] using hF.relations h

/-- The map of 2-arrows. -/
def onHom (hF : F.Respects) (lam : X) (x y : List L) (n : Γ) :
    S.TwoHom lam x y n →ₗ[k] T.TwoHom lam x y n :=
  Submodule.mapQ _ _
    ((F.onDiagrams lam).toLinearMap.restrict fun _ ha => F.onDiagrams_mem_homogeneous ha)
    fun _ ha => hF.relations ha

lemma onHom_mk (hF : F.Respects) (a : S.quiver.homogeneousDiagrams k lam x y n) :
    onHom hF lam x y n (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk ⟨F.onDiagrams lam a.1, F.onDiagrams_mem_homogeneous a.2⟩ :=
  rfl

lemma onHom_generatorHom (hF : F.Respects) (lam : X) (g : S.quiver.Gen) :
    onHom hF lam _ _ _ (S.generatorHom lam g) =
      Submodule.Quotient.mk ⟨F.map lam g, F.map_mem lam g⟩ := by
  rw [generatorHom, onHom_mk]
  congr 1
  exact Subtype.ext (by simp [onDiagrams_slice])

lemma onHom_idHom (hF : F.Respects) (lam : X) (x : List L) :
    onHom hF lam x x 0 (S.idHom lam x) = T.idHom lam x := by
  rw [idHom, onHom_mk, idHom]
  congr 1
  exact Subtype.ext (map_one _)

lemma onHom_vertical (hF : F.Respects) (lam : X) (x y z : List L) (m n p : Γ) (h : m + n = p)
    (f : S.TwoHom lam x y m) (g : S.TwoHom lam y z n) :
    onHom hF lam x z p (vertical h f g) =
      vertical h (onHom hF lam x y m f) (onHom hF lam y z n g) := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    induction g using Submodule.Quotient.induction_on with
    | H b => simp [onHom_mk]

lemma onHom_horizontal (hF : F.Respects) (lam mu : X) (x x' y y' : List L) (m n p : Γ)
    (hy : lam + S.quiver.pathWeight y = mu) (h : m + n = p)
    (f : S.TwoHom mu x x' m) (g : S.TwoHom lam y y' n) :
    onHom hF lam (x ++ y) (x' ++ y') p (horizontal hy h f g) =
      horizontal (S := T) ((congrArg (lam + ·) (F.pathWeight_eq y)).symm.trans hy) h
        (onHom hF mu x x' m f) (onHom hF lam y y' n g) := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    induction g using Submodule.Quotient.induction_on with
    | H b => simp [onHom_mk, onDiagrams_whisker, hy]

section Comp

universe w''

variable {U : TwoPresentation.{w''} k L X Γ}

/-- The composite of two maps given on generators. -/
def comp (F : GeneratorMap S T) (G : GeneratorMap T U) : GeneratorMap S U where
  pathWeight_eq x := (F.pathWeight_eq x).trans (G.pathWeight_eq x)
  map x g := G.onDiagrams x (F.map x g)
  map_mem x g := G.onDiagrams_mem_homogeneous (F.map_mem x g)

lemma onDiagrams_comp (F : GeneratorMap S T) (G : GeneratorMap T U) (lam : X)
    (a : S.quiver.DiagramAlgebra k) :
    (F.comp G).onDiagrams lam a = G.onDiagrams lam (F.onDiagrams lam a) := by
  refine congrFun (congrArg DFunLike.coe (?_ : (F.comp G).onDiagrams lam =
    (G.onDiagrams lam).comp (F.onDiagrams lam))) a
  refine MonoidAlgebra.algHom_ext' (FreeMonoid.hom_eq fun s => ?_) (by ext)
  show (F.comp G).onDiagrams lam (S.quiver.slice k s.left s.gen s.right) =
    G.onDiagrams lam (F.onDiagrams lam (S.quiver.slice k s.left s.gen s.right))
  rw [onDiagrams_slice, onDiagrams_slice, onDiagrams_whisker, F.pathWeight_eq]
  rfl

/-- A composite of maps that respect the relations respects them. -/
lemma Respects.comp (hF : F.Respects) {G : GeneratorMap T U} (hG : G.Respects) :
    (F.comp G).Respects := fun x s t r h => by
  rw [onDiagrams_comp]
  exact hG.relations (hF x s t r h)

end Comp

variable {G : GeneratorMap T S}

/-- If `G` undoes `F` on generators, it undoes it on all diagrams. -/
lemma congr_onDiagrams_onDiagrams
    (hGF : ∀ x g, S.Congr x (S.quiver.source g) (S.quiver.target g)
      (G.onDiagrams x (F.map x g)) (S.quiver.slice k [] g []))
    {a : S.quiver.DiagramAlgebra k} (ha : a ∈ S.quiver.diagrams k x y) :
    S.Congr lam x y (G.onDiagrams lam (F.onDiagrams lam a)) a := by
  rw [diagrams, MonoidAlgebra.supported_eq_span_single] at ha
  induction ha using Submodule.span_induction with
  | mem e he =>
    obtain ⟨p, hp, rfl⟩ := he
    revert hp
    suffices ∀ (q : List S.quiver.Slice) (x : List L), IsDiagram x q y →
        S.Congr lam x y
          (G.onDiagrams lam (F.onDiagrams lam (MonoidAlgebra.single (FreeMonoid.ofList q) 1)))
          (MonoidAlgebra.single (FreeMonoid.ofList q) 1) by
      intro hp
      simpa using this (FreeMonoid.toList p) x hp
    intro q
    induction q with
    | nil =>
      intro x hx
      rw [FreeMonoid.ofList_nil, ← MonoidAlgebra.one_def, map_one, map_one]
      exact .refl _
    | cons s q ih =>
      intro x hx
      obtain ⟨rfl, hq⟩ := hx
      rw [single_cons, map_mul, map_mul]
      refine (Congr.mul_right (y := s.target) ?_ ?_).trans
        (Congr.mul_left (slice_mem_diagrams _ _ _) (ih _ hq))
      · rw [F.onDiagrams_slice, G.onDiagrams_whisker, ← F.pathWeight_eq]
        simpa [whisker_slice, Slice.source, Slice.target] using
          (hGF (lam + S.quiver.pathWeight s.right) s.gen).whisker s.left s.right
      · exact G.onDiagrams_mem (F.onDiagrams_mem (single_mem_diagrams hq))
  | zero => rw [map_zero, map_zero]; exact .refl _
  | add e e' _ _ h h' => rw [map_add, map_add]; exact h.add h'
  | smul c e _ h =>
    rw [map_smul, map_smul]
    simpa [Congr, smul_sub] using Submodule.smul_mem _ c h

/-- If `G` undoes `F` on generators, it undoes it on 2-arrows. -/
lemma onHom_onHom (hF : F.Respects) (hG : G.Respects)
    (hGF : ∀ x g, S.Congr x (S.quiver.source g) (S.quiver.target g)
      (G.onDiagrams x (F.map x g)) (S.quiver.slice k [] g []))
    (f : S.TwoHom lam x y n) : onHom hG lam x y n (onHom hF lam x y n f) = f := by
  induction f using Submodule.Quotient.induction_on with
  | H a =>
    rw [onHom_mk, onHom_mk]
    exact (Submodule.Quotient.eq _).2
      (congr_onDiagrams_onDiagrams hGF (homogeneousDiagrams_le _ _ _ _ a.2))

/-- Two maps that respect the relations and undo each other on generators give an isomorphism. -/
def toIso (hF : F.Respects) (hG : G.Respects)
    (hGF : ∀ x g, S.Congr x (S.quiver.source g) (S.quiver.target g)
      (G.onDiagrams x (F.map x g)) (S.quiver.slice k [] g []))
    (hFG : ∀ x g, T.Congr x (T.quiver.source g) (T.quiver.target g)
      (F.onDiagrams x (G.map x g)) (T.quiver.slice k [] g [])) : Iso S T where
  pathWeight_eq := F.pathWeight_eq
  hom lam x y n := LinearEquiv.ofLinearMap (onHom hF lam x y n) (onHom hG lam x y n)
    (LinearMap.ext fun f => onHom_onHom hG hF hFG f)
    (LinearMap.ext fun f => onHom_onHom hF hG hGF f)
  map_id lam x := onHom_idHom hF lam x
  map_vertical := onHom_vertical hF
  map_horizontal := onHom_horizontal hF

end GeneratorMap

end TwoPresentation

end Canon

end

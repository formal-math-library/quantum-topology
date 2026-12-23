import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Letters
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Pentagon
import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Preimages

/-!
# Even cells of words

Let `t` be a vertex at which a linear Gray category over super vector spaces has no other
endomorphisms of the unit.  Then even cells at `t` are the images of unique even cells of words.
These do not depend on names, and they do not change along morphisms.

## Main definitions

* `StatementNotions.VertexNames.frame`: names as a morphism from words.
* `StatementNotions.EvenCells.words`: the even cells of words at a vertex.

## Main results

* `StatementNotions.EvenCells.words_map`: morphisms do not change them.
* `StatementNotions.EvenCells.words_restrict`: they restrict to subsets of the vertices.
* `StatementNotions.EvenCells.words_eq_atVertex`: the even cells of words at two vertices.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat

namespace StatementNotions

open FurtherProofs Cells GrayWords
open UniversalMonoid (word word_comp word_eqToHom word_injective)
open ComplementaryLemmas.SuperFusion (smallSuper)
open ShortProofs.HigherFusion.WittVertices (single)
open FurtherProofs.MultifusionClassification (pathCat pathCatFst isEquivalence_fstFun)
open CoherentSections (isEquivalence_eqToHom isEquivalence_of_map)

variable {k : Type u} [Field k] {ι κ : Type} {X Y : CentralCat.{u, u} k ι (SuperVec k).1} {s t : ι}
  {ℓ : ZMod 2 → (SuperVec k).1}

/-- A strict functor is an equivalence on the endomorphisms of a unit if it is one on the morphisms
from the unit to itself. -/
theorem isEquivalence_endMap_iff {D D' : LinearGrayCat.{u, u} k ι} (Φ : D ⟶ D') (i : ι) :
    (Φ.endMap i).IsEquivalence ↔ ((Φ.fn i i).map (D.unit i) (D.unit i)).IsEquivalence := by
  have hc {B : LinearTwoCat.{u, u} k} {a b : B} (h : a = b) :
      (LinearTwoCat.castEnd h).IsEquivalence := by
    subst h
    exact inferInstanceAs (𝟭 _).IsEquivalence
  have := hc (Φ.obj_unit i)
  exact ⟨fun (_ : (_ ⋙ LinearTwoCat.castEnd (Φ.obj_unit i)).IsEquivalence) =>
    Functor.isEquivalence_of_comp_right _ (LinearTwoCat.castEnd (Φ.obj_unit i)),
      fun _ => inferInstanceAs (_ ⋙ LinearTwoCat.castEnd (Φ.obj_unit i)).IsEquivalence⟩

/-- Morphisms that are equivalences on the endomorphisms of a unit preserve the vertices with super
vector spaces. -/
theorem isEquivalence_central_iff (Φ : X ⟶ Y) (h : (Φ.functor.endMap t).IsEquivalence) :
    (X.central.fn t).IsEquivalence ↔ (Y.central.fn t).IsEquivalence :=
  ⟨fun _ => Functor.isEquivalence_of_iso (Φ.compat.iso t), fun _ =>
    have := Functor.isEquivalence_of_iso (Φ.compat.iso t).symm
    Functor.isEquivalence_of_comp_right _ (Φ.functor.endMap t)⟩

/-- 1-morphisms with the word of an equivalence are equivalences. -/
theorem isEquivalence_of_word {B : LinearTwoCat.{u, u} k} {a b a' b' : B} (ha : a = a')
    (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'} (h : word f = word g)
    (hg : Bicategory.IsEquivalence g) : Bicategory.IsEquivalence f := by
  subst ha hb
  exact word_injective h ▸ hg

variable (k) in
/-- The endomorphisms of the unit of the words are super vector spaces. -/
theorem isEquivalence_superWords : ((superWords k).central.fn 0).IsEquivalence :=
  inferInstanceAs (((smallSuper k).embedding ⋙ single _) ⋙ 𝟭 _).IsEquivalence

/-- The words of one letter as names at each vertex. -/
noncomputable def lettersAt (t : ι) :
    VertexNames ((superWords k).reindex fun _ : ι => 0) t (smallObj k) :=
  (letters k).reindex (fun _ => 0) t

namespace VertexNames

/-- The names of lines. -/
noncomputable def lines (N : VertexNames X t (smallObj k)) (ℓ : ZMod 2 → (SuperVec k).1) :
    VertexNames X t ℓ :=
  N.along (ε := smallObj k) (fun b => (smallSuper k).embedding.obj (ℓ b)) fun b =>
    (smallSuper k).embedding.asEquivalence.unitIso.app (ℓ b)

variable (N : VertexNames X t (smallObj k))

/-- The morphism from words given by names. -/
noncomputable def frame : superWords k ⟶ X.reindex (fun _ : Fin 1 => t) :=
  StatementNotions.frame (A := smallSuper k) (N.reindex (fun _ => t) 0)

theorem letters_map_frame : (letters k).map N.frame = N.reindex (fun _ => t) 0 :=
  map_letterNames_frame (A := smallSuper k) (N.reindex (fun _ => t) 0)

variable {N} in
theorem eq_frame {φ : superWords k ⟶ X.reindex (fun _ : Fin 1 => t)}
    (h : (letters k).map φ = N.reindex (fun _ => t) 0) : φ = N.frame :=
  (existsUnique_frame X t N).unique h N.letters_map_frame

/-- The morphisms from words are natural. -/
theorem frame_comp (Φ : X ⟶ Y) :
    N.frame ≫ CentralCat.reindexHom (fun _ => t) Φ = (N.map Φ).frame :=
  eq_frame (by
    rw [map_comp, letters_map_frame]
    rfl)

/-- The lines of words go to the names of lines. -/
theorem lines_map_frame :
    ((letters k).lines ℓ).map N.frame = (N.lines ℓ).reindex (fun _ => t) 0 :=
  ((letters k).map_along _ _ N.frame).trans (congrArg (VertexNames.lines · ℓ) N.letters_map_frame)

/-- The morphisms from words are equivalences on 2-morphisms. -/
theorem isEquivalence_frame (hX : (X.central.fn t).IsEquivalence) (i j : Fin 1) (x y) :
    ((N.frame.functor.fn i j).map x y).IsEquivalence := by
  obtain rfl : i = 0 := Subsingleton.elim _ _
  obtain rfl : j = 0 := Subsingleton.elim _ _
  have h : ((superWords k).central.fn 0 ⋙ N.frame.functor.endMap 0).IsEquivalence :=
    have : ((X.reindex fun _ : Fin 1 => t).central.fn 0).IsEquivalence := hX
    Functor.isEquivalence_of_iso (N.frame.compat.iso 0).symm
  have := isEquivalence_superWords k
  exact (isEquivalence_endMap_iff N.frame.functor 0).1
    (Functor.isEquivalence_of_comp_left ((superWords k).central.fn 0) _)

end VertexNames

namespace EvenCells

variable (c : EvenCells X ℓ) (N : VertexNames X t (smallObj k))
  (hX : (X.central.fn t).IsEquivalence)

include hX in
/-- **Even cells at a vertex are even cells of words.** -/
theorem existsUnique_words : ∃! s : EvenCells ((superWords k).reindex fun _ : ι => 0) ℓ,
    s.map (CentralCat.reindexHom (fun _ => 0) N.frame) = c.atVertex (N.lines ℓ) ∧
      ∀ a b d, word (s.mul a b d) = word (((letters k).lines ℓ).name (c.parity a b d t)) := by
  let W := (superWords k).reindex fun _ : ι => 0
  let Φ : W ⟶ X.reindex fun _ => t := CentralCat.reindexHom (fun _ : ι => 0) N.frame
  have hΦ (i j : ι) (x y) : ((Φ.functor.fn i j).map x y).IsEquivalence :=
    N.isEquivalence_frame hX 0 0 x y
  let o (a b : ι) : W.toGrayCat.hom a b := (superWords k).toGrayCat.unit 0
  let m (a b d : ι) : W.toGrayCat.tensor (o a b) (o b d) ⟶ o a d :=
    eqToHom ((superWords k).toGrayCat.unit_tensor _) ≫
      ((letters k).lines ℓ).name (c.parity a b d t)
  have hm (a b d : ι) : word (m a b d) = word (((letters k).lines ℓ).name (c.parity a b d t)) :=
    (word_comp _ _).trans ((congrArg (· * _) (word_eqToHom _)).trans (one_mul _))
  have hw (a b d : ι) : word (((Φ.functor.fn a d).map _ _).obj (m a b d)) =
      word ((c.atVertex (N.lines ℓ)).mul a b d) :=
    (word_fn_unit N.frame.functor _).trans ((congrArg (fun M : VertexNames _ _ ℓ =>
      word (M.name (c.parity a b d t))) N.lines_map_frame).trans
        (c.word_mul_atVertex (N.lines ℓ) a b d).symm)
  have hu (a b : ι) : Φ.functor.obj a b (o a b) = X.toGrayCat.unit t := N.frame.functor.obj_unit 0
  have he (a b d : ι) : Bicategory.IsEquivalence (m a b d) :=
    isEquivalence_of_map (Φ.functor.fn a d) (hΦ a d) (isEquivalence_of_word
      ((Φ.functor.obj_tensor _ _).trans (congrArg₂ X.toGrayCat.tensor (hu a b) (hu b d)))
        (hu a d) (hw a b d) ((c.atVertex (N.lines ℓ)).isEquivalence_mul a b d))
  obtain ⟨s, hs, hm'⟩ := exists_map_eq Φ hΦ (c.atVertex (N.lines ℓ)) (o := o) hu
    (fun a _ => ⟨W.toGrayCat.unit a, eqToHom (W.toGrayCat.unit_tensor _),
      eqToHom (W.toGrayCat.unit_tensor _).symm, isEquivalence_eqToHom _, isEquivalence_eqToHom _⟩)
    he hw
  exact ⟨s, ⟨hs, fun a b d => (hm' a b d).trans (hm a b d)⟩, fun s' h => eq_of_map_eq Φ hΦ
    (fun _ _ => rfl) (fun a b d => (h.2 a b d).trans ((hm' a b d).trans (hm a b d)).symm)
    (h.1.trans hs.symm)⟩

/-- The even cells of words at a vertex. -/
noncomputable def words : EvenCells ((superWords k).reindex fun _ : ι => 0) ℓ :=
  (c.existsUnique_words N hX).choose

theorem words_map_frame : (c.words N hX).map (CentralCat.reindexHom (fun _ => 0) N.frame) =
    c.atVertex (N.lines ℓ) := (c.existsUnique_words N hX).choose_spec.1.1

theorem word_mul_words (a b d : ι) : word ((c.words N hX).mul a b d) =
    word (((letters k).lines ℓ).name (c.parity a b d t)) :=
  (c.existsUnique_words N hX).choose_spec.1.2 a b d

theorem eq_words {s : EvenCells ((superWords k).reindex fun _ : ι => 0) ℓ}
    (h : s.map (CentralCat.reindexHom (fun _ => 0) N.frame) = c.atVertex (N.lines ℓ))
    (h' : ∀ a b d, word (s.mul a b d) = word (((letters k).lines ℓ).name (c.parity a b d t))) :
    s = c.words N hX := (c.existsUnique_words N hX).unique ⟨h, h'⟩
      (c.existsUnique_words N hX).choose_spec.1

theorem parity_words : (c.words N hX).parity = c.parity :=
  congrArg EvenCells.parity (c.words_map_frame N hX)

/-- Morphisms do not change the even cells of words. -/
theorem words_map (Φ : X ⟶ Y) (hY : (Y.central.fn t).IsEquivalence) :
    (c.map Φ).words (N.map Φ) hY = c.words N hX := by
  refine (eq_words _ _ hY ?_ (c.word_mul_words N hX)).symm
  rw [← N.frame_comp Φ]
  refine (map_comp (CentralCat.reindexHom (fun _ => 0) N.frame)
    (CentralCat.reindexHom (fun _ => t) Φ) (c.words N hX)).trans ?_
  refine (congrArg (EvenCells.map (CentralCat.reindexHom (fun _ : ι => t) Φ))
    (c.words_map_frame N hX)).trans ((c.atVertex_map (N.lines ℓ) Φ).trans ?_)
  exact congrArg (c.map Φ).atVertex (N.map_along _ _ Φ)

/-- The even cells of words of a restriction. -/
theorem words_restrict (f : κ → ι) {t : κ} (N : VertexNames X (f t) (smallObj k))
    (hX : (X.central.fn (f t)).IsEquivalence) :
    (c.words N hX).restrict f = (c.restrict f).words (N.reindex f t) hX := by
  refine eq_words _ _ _ ?_ fun a b d => c.word_mul_words N hX (f a) (f b) (f d)
  have h : (N.reindex f t).frame = N.frame := N.eq_frame (N.reindex f t).letters_map_frame
  rw [h]
  exact (congrArg (EvenCells.restrict f) (c.words_map_frame N hX)).trans
    (c.atVertex_restrict f (N.lines ℓ))

/-- The even cells of words of even cells of words. -/
theorem words_words (σ : EvenCells ((superWords k).reindex fun _ : ι => 0) ℓ) :
    σ.words (lettersAt s) (isEquivalence_superWords k) = σ.atVertex ((lettersAt s).lines ℓ) := by
  have h : (lettersAt s).frame = 𝟙 (superWords k) :=
    ((lettersAt s).eq_frame (letters k).map_id).symm
  have h' := σ.words_map_frame (lettersAt s) (isEquivalence_superWords k)
  rw [h] at h'
  exact (map_id _).symm.trans h'

/-- The even cells of words of the even cells at a vertex. -/
theorem words_atVertex : (c.atVertex (N.lines ℓ)).words (N.reindex (fun _ => t) s) hX =
    (c.words N hX).atVertex ((lettersAt s).lines ℓ) := by
  have h : (lettersAt s).map (CentralCat.reindexHom (fun _ : ι => 0) N.frame) =
      N.reindex (fun _ => t) s := congrArg (VertexNames.reindex (fun _ => 0) s) N.letters_map_frame
  have h' := (c.words N hX).words_map (lettersAt s) (isEquivalence_superWords k)
    (CentralCat.reindexHom (fun _ : ι => 0) N.frame) hX
  rw [words_map_frame, h] at h'
  exact h'.trans (words_words _)

/-- **The even cells of words at two vertices.** -/
theorem words_eq_atVertex (M : VertexNames X s (smallObj k))
    (hM : (X.central.fn s).IsEquivalence) :
    c.words M hM = (c.words N hX).atVertex ((lettersAt s).lines ℓ) := by
  have hP : ((pathCat X fun a => c.obj a t).central.fn s).IsEquivalence :=
    (isEquivalence_central_iff (pathCatFst X _) ((isEquivalence_endMap_iff _ s).2
      (isEquivalence_fstFun (c.isEquivalence_left s t t).1 _ _))).2 hM
  have h₁ := (c.lift (N.lines ℓ)).words_map (M.square N _) hP (pathCatFst X _) hM
  have h₂ := (c.lift (N.lines ℓ)).words_map (M.square N _) hP (c.toVertex t) hX
  rw [lift_map_fst, VertexNames.square_fst] at h₁
  rw [toVertex, VertexNames.square_snd] at h₂
  exact h₁.trans (h₂.symm.trans (c.words_atVertex N hX))

/-- The even cells of words do not depend on the names. -/
theorem words_eq (M : VertexNames X t (smallObj k)) : c.words N hX = c.words M hX :=
  (c.words_eq_atVertex N hX N hX).trans (c.words_eq_atVertex N hX M hX).symm

end EvenCells

end StatementNotions

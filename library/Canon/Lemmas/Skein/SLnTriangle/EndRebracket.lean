/-
Changes of the bracketing of words of ends.
-/
import Canon.Lemmas.SLnSkein.CornerTransport
import Canon.Lemmas.SLnSkein.FlipUnitor
import Canon.Lemmas.Skein.SLnTriangle.EndWord

/-!
# Changes of bracketing

Two words of ends with the same leaves differ by associators and unitors, which relabel the
states, are flippable and move across every corner.  So the morphism of a web on one word of its
ends gives that on every other.

## Main definitions

* `SLnSkein.Word.ofList`: the word nested to the right.
* `Skein.SLnTriangle.IsRelabel v φ L L' f`: `f` is a change of bracketing from `L` to `L'`, their
  end points matched by `φ`.

## Main results

* `Skein.SLnTriangle.exists_isRelabel_of_leaves_eq`: words with the same leaves differ by one.
* `Skein.SLnTriangle.exists_isRelabel_map`: moving the end points is one.
* `Skein.SLnTriangle.IsRelabel.isValue`: a change of bracketing carries values to values.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory SLnSkein SLnSkein.VectorCat

noncomputable section

universe w

namespace SLnSkein.Word

variable {α β : Type*}

/-- The word of a list, nested to the right. -/
def ofList : List α → Word α
  | [] => .unit
  | a :: l => .tensor (.gen a) (ofList l)

/-- The leaves of the word of a list. -/
theorem leaves_ofList : ∀ l : List α, (ofList l).leaves = l
  | [] => rfl
  | a :: l => congrArg (a :: ·) (leaves_ofList l)

end SLnSkein.Word

namespace Skein.SLnTriangle

variable {S : Type*} {n : ℕ} {R : Type*} [CommRing R] {v : Rˣ}
  {L L' L'' A B A' B' : Word ((S × ℝ) × Bool)}

/-- A change of bracketing over a map `φ` of the end points: it is flippable, it moves across every
corner and it relabels the states, the state of an end passing to its image. -/
structure IsRelabel (v : Rˣ) (φ : S × ℝ → S × ℝ) (L L' : Word ((S × ℝ) × Bool))
    (f : (⟨L.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨L'.map Prod.snd⟩) : Prop where
  /-- It is flippable. -/
  isFlippable : IsFlippable f
  /-- It moves across every corner. -/
  isEquivariant : ∀ (B : Type w) [Ring B] [Algebra R B] (T : Bool → Fin n → Fin n → B),
    IsEquivariant v T (mat f)
  /-- It relabels the states. -/
  exists_perm : ∃ e : ((vectorBraiding (R := R) n v).val (L.map Prod.snd)).ι ≃
      ((vectorBraiding (R := R) n v).val (L'.map Prod.snd)).ι,
    mat f = RMat.perm e ∧ ∀ j k, endStates L' (e j) k = φ '' endStates L j k

namespace IsRelabel

/-- The trivial change. -/
theorem id (L : Word ((S × ℝ) × Bool)) :
    IsRelabel.{w} v _root_.id L L (𝟙 (⟨L.map Prod.snd⟩ : VectorCat R n v)) :=
  ⟨.id _, fun _ _ _ _ => .id _, Equiv.refl _,
    (RMat.perm_id ((vectorBraiding (R := R) n v).val (L.map Prod.snd))).symm,
    fun _ _ => (Set.image_id _).symm⟩

/-- Composites. -/
theorem comp {f : (⟨L.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨L'.map Prod.snd⟩}
    {g : (⟨L'.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨L''.map Prod.snd⟩}
    {φ ψ : S × ℝ → S × ℝ} (hf : IsRelabel.{w} v φ L L' f) (hg : IsRelabel.{w} v ψ L' L'' g) :
    IsRelabel.{w} v (ψ ∘ φ) L L'' (f ≫ g) := by
  obtain ⟨hf₁, hf₂, e, hfe, he⟩ := hf
  obtain ⟨hg₁, hg₂, e', hge, he'⟩ := hg
  refine ⟨hf₁.comp hg₁, fun B _ _ T => (hf₂ B T).comp (hg₂ B T), e.trans e', ?_,
    fun j k => by rw [Set.image_comp, ← he, ← he']; rfl⟩
  show mat f ≫ mat g = _
  rw [hfe, hge, RMat.perm_comp]
  rfl

/-- Inverses. -/
theorem inv {i : (⟨L.map Prod.snd⟩ : VectorCat R n v) ≅ ⟨L'.map Prod.snd⟩}
    {φ ψ : S × ℝ → S × ℝ} (h : IsRelabel.{w} v φ L L' i.hom) (hψ : ∀ x, ψ (φ x) = x) :
    IsRelabel.{w} v ψ L' L i.inv := by
  obtain ⟨h₁, h₂, e, hie, he⟩ := h
  let j : (vectorBraiding (R := R) n v).val (L.map Prod.snd) ≅
      (vectorBraiding n v).val (L'.map Prod.snd) :=
    ⟨mat i.hom, mat i.inv, congrArg mat i.hom_inv_id, congrArg mat i.inv_hom_id⟩
  refine ⟨h₁.inv, fun B _ _ T => IsEquivariant.inv (e := j) (h₂ B T), e.symm, ?_, fun k i => ?_⟩
  · have : mat i.inv = (RMat.perm e.symm ≫ RMat.perm e) ≫ mat i.inv := by
      rw [RMat.perm_comp, e.self_comp_symm]
      exact ((congrArg (· ≫ mat i.inv) (RMat.perm_id _)).trans (Category.id_comp _)).symm
    rw [this, Category.assoc, ← hie]
    exact (congrArg (RMat.perm e.symm ≫ ·) j.hom_inv_id).trans (Category.comp_id _)
  · conv_rhs => rw [← e.apply_symm_apply k, he, Set.image_image]
    simp only [hψ, Set.image_id']

/-- Tensor products. -/
theorem tensor {f : (⟨A.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨A'.map Prod.snd⟩}
    {g : (⟨B.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨B'.map Prod.snd⟩}
    {φ : S × ℝ → S × ℝ} (hf : IsRelabel.{w} v φ A A' f) (hg : IsRelabel.{w} v φ B B' g) :
    IsRelabel.{w} v φ (.tensor A B) (.tensor A' B') (f ⊗ₘ g) := by
  obtain ⟨hf₁, hf₂, e, hfe, he⟩ := hf
  obtain ⟨hg₁, hg₂, e', hge, he'⟩ := hg
  refine ⟨hf₁.tensor hg₁, fun C _ _ T => ?_, e.prodCongr e', ?_, fun j k => ?_⟩
  · have h := (IsEquivariant.whiskerRight (hf₂ C T) (B.map Prod.snd)).comp
      (IsEquivariant.whiskerLeft (A'.map Prod.snd) (hg₂ C T))
    rw [← MonoidalCategory.tensorHom_def] at h
    exact (congrArg (IsEquivariant (u := .tensor (A.map Prod.snd) (B.map Prod.snd))
      (w := .tensor (A'.map Prod.snd) (B'.map Prod.snd)) v T)
        (GenBraiding.NatObj.tensorHom_val f.1 g.1)).mpr h
  · refine (GenBraiding.NatObj.tensorHom_val f.1 g.1).trans ?_
    rw [show f.1.1 = RMat.perm e from hfe, show g.1.1 = RMat.perm e' from hge]
    exact RMat.kron_perm _ _
  · exact (congrArg₂ (· ∪ ·) (he j.1 k) (he' j.2 k)).trans (Set.image_union _ _ _).symm

/-- Associators. -/
theorem associator (A B C : Word ((S × ℝ) × Bool)) :
    IsRelabel.{w} v _root_.id (.tensor (.tensor A B) C) (.tensor A (.tensor B C))
      (α_ (⟨A.map Prod.snd⟩ : VectorCat R n v) ⟨B.map Prod.snd⟩ ⟨C.map Prod.snd⟩).hom := by
  refine ⟨.associator _ _ _, fun _ _ _ T => IsEquivariant.associator _ _ _,
    { toFun := RMat.assocFun _ _ _, invFun := RMat.assocInvFun _ _ _,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }, rfl, fun j k => ?_⟩
  rw [Set.image_id]
  exact (Set.union_assoc _ _ _).symm

/-- Left unitors. -/
theorem leftUnitor (A : Word ((S × ℝ) × Bool)) :
    IsRelabel.{w} v _root_.id (.tensor .unit A) A (λ_ (⟨A.map Prod.snd⟩ : VectorCat R n v)).hom := by
  refine ⟨.leftUnitor _, fun _ _ _ T => IsEquivariant.leftUnitor _,
    { toFun := fun p => p.2, invFun := fun q => (PUnit.unit, q),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }, rfl, fun j k => ?_⟩
  rw [Set.image_id]
  exact (Set.empty_union _).symm

/-- Right unitors. -/
theorem rightUnitor (A : Word ((S × ℝ) × Bool)) :
    IsRelabel.{w} v _root_.id (.tensor A .unit) A (ρ_ (⟨A.map Prod.snd⟩ : VectorCat R n v)).hom := by
  refine ⟨.rightUnitor _, fun _ _ _ T => IsEquivariant.rightUnitor _,
    { toFun := fun p => p.1, invFun := fun q => (q, PUnit.unit),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }, rfl, fun j k => ?_⟩
  rw [Set.image_id]
  exact (Set.union_empty _).symm

end IsRelabel

/-- Appending, for the words nested to the right. -/
theorem exists_isRelabel_append : ∀ l m : List ((S × ℝ) × Bool),
    ∃ i : (⟨(Word.tensor (Word.ofList l) (Word.ofList m)).map Prod.snd⟩ : VectorCat R n v) ≅
        ⟨(Word.ofList (l ++ m)).map Prod.snd⟩,
      IsRelabel.{w} v id (.tensor (Word.ofList l) (Word.ofList m)) (Word.ofList (l ++ m)) i.hom
  | [], m => ⟨λ_ (⟨(Word.ofList m).map Prod.snd⟩ : VectorCat R n v), .leftUnitor _⟩
  | a :: l, m => by
    obtain ⟨i, hi⟩ := exists_isRelabel_append l m
    exact ⟨α_ (⟨.gen a.2⟩ : VectorCat R n v) ⟨(Word.ofList l).map Prod.snd⟩
        ⟨(Word.ofList m).map Prod.snd⟩ ≪≫ tensorIso (Iso.refl _) i,
      (IsRelabel.associator (.gen a) (Word.ofList l) (Word.ofList m)).comp
        ((IsRelabel.id (.gen a)).tensor hi)⟩

/-- A word and the nested word of its leaves. -/
theorem exists_isRelabel_ofList : ∀ L : Word ((S × ℝ) × Bool),
    ∃ i : (⟨L.map Prod.snd⟩ : VectorCat R n v) ≅ ⟨(Word.ofList L.leaves).map Prod.snd⟩,
      IsRelabel.{w} v id L (Word.ofList L.leaves) i.hom
  | .unit => ⟨Iso.refl _, .id _⟩
  | .gen a => ⟨(ρ_ (⟨.gen a.2⟩ : VectorCat R n v)).symm,
      IsRelabel.inv (IsRelabel.rightUnitor (.gen a)) fun _ => rfl⟩
  | .tensor l r => by
    obtain ⟨i, hi⟩ := exists_isRelabel_ofList l
    obtain ⟨i', hi'⟩ := exists_isRelabel_ofList r
    obtain ⟨k, hk⟩ := exists_isRelabel_append (R := R) (n := n) (v := v) l.leaves r.leaves
    exact ⟨tensorIso i i' ≪≫ k, (hi.tensor hi').comp hk⟩

/-- **Words with the same leaves differ by a change of bracketing.** -/
theorem exists_isRelabel_of_leaves_eq (h : L.leaves = L'.leaves) :
    ∃ f, IsRelabel.{w} (R := R) (n := n) v id L L' f := by
  obtain ⟨i, hi⟩ := exists_isRelabel_ofList (R := R) (n := n) (v := v) L
  have h' := exists_isRelabel_ofList (R := R) (n := n) (v := v) L'
  rw [← h] at h'
  obtain ⟨i', hi'⟩ := h'
  exact ⟨_, hi.comp (hi'.inv (ψ := id) fun _ => rfl)⟩

/-- **Moving the end points is a change of bracketing.** -/
theorem exists_isRelabel_map (φ : S × ℝ → S × ℝ) : ∀ L : Word ((S × ℝ) × Bool),
    ∃ f, IsRelabel.{w} (R := R) (n := n) v φ L (L.map (Prod.map φ id)) f
  | .unit => ⟨_, .id _, fun _ _ _ _ => .id _, Equiv.refl _, (RMat.perm_id _).symm,
      fun _ _ => (Set.image_empty φ).symm⟩
  | .gen a => ⟨_, .id _, fun _ _ _ _ => .id _, Equiv.refl _, (RMat.perm_id _).symm,
      fun j k => by
        ext q
        constructor
        · rintro ⟨rfl, h⟩
          exact ⟨a.1, ⟨rfl, h⟩, rfl⟩
        · rintro ⟨_, ⟨rfl, h⟩, rfl⟩
          exact ⟨rfl, h⟩⟩
  | .tensor l r => by
    obtain ⟨f, hf⟩ := exists_isRelabel_map φ l
    obtain ⟨g, hg⟩ := exists_isRelabel_map φ r
    exact ⟨_, hf.tensor hg⟩

/-- **A change of bracketing carries values to values.** -/
theorem IsRelabel.isValue {L L' : Word ((EuclideanHalfSpace 2 × ℝ) × Bool)}
    {f : (⟨L.map Prod.snd⟩ : VectorCat R n v) ⟶ ⟨L'.map Prod.snd⟩}
    (hf : IsRelabel.{w} v _root_.id L L' f)
    {ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R}
    {W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n}
    {G : (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨L.map Prod.snd⟩} (hG : IsValue ε W L G) :
    IsValue ε W L' (G ≫ f) := by
  obtain ⟨e, hfe, he⟩ := hf.exists_perm
  intro W' j h₁ h₂ h₃
  rw [hG W' (e.symm j) h₁ h₂ (by
    rw [h₃]
    funext k
    rw [← e.apply_symm_apply j, he, Set.image_id, e.symm_apply_apply])]
  show mat G PUnit.unit (e.symm j) = (mat G ≫ mat f) PUnit.unit j
  rw [hfe]
  exact (RMat.comp_perm_apply (mat G) e e.symm e.symm_apply_apply e.apply_symm_apply _ j).symm

end Skein.SLnTriangle

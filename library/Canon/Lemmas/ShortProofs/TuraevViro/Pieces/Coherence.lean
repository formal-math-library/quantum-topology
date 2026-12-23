/-
A comparison of two systems of spaces of pieces commutes with all coherence paragraphs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.System
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Comparisons of systems of pieces

An isomorphism between the spaces of the words of two systems of pieces, carrying the vectors of
the structure symbols to one another, extends along gluing and union to all sentences.  When both
systems are coherent and the spaces of the structure symbols in the first are spanned by their
vectors, the extension commutes with the action of every paragraph of structure cells, with no
induction on sentences beyond the one which defines it.

## Main definitions

* `ShortProofs.TuraevViroExtended.Pieces.WordIso`, `WordIso.equiv`: the comparison of the words
  and its extension to sentences.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.WordIso.equiv_act_of_isCoherence`: it commutes with
  coherence paragraphs.
-/

universe v v' u

open CategoryTheory Bicategory TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {I : Type u} {k : Type*} [CommRing k]
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}

namespace PieceSystem

variable (S : PieceSystem.{v} I k G₂) {a b c a' b' : FreeMonoidalCategory G₀}

/-- Linear maps out of the space of a composite agree when they agree on glued vectors. -/
theorem ext_glue {t : BinarySentence G₁ b c} {s : BinarySentence G₁ a b} {X : WordColour I a}
    {Y : WordColour I c} {M : Type*} [AddCommGroup M] [Module k M]
    {L L' : S.space (t.comp s) X Y →ₗ[k] M}
    (h : ∀ z v w, L (S.glue t s X z Y v w) = L' (S.glue t s X z Y v w)) : L = L' := by
  classical
  refine (LinearMap.cancel_right (S.bijective_glue t s X Y).2).1 ?_
  refine DirectSum.linearMap_ext k fun z => TensorProduct.ext' fun v w => ?_
  simp only [LinearMap.comp_apply]
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  exact h z v w

/-- Linear maps out of the space of a tensor product agree when they agree on unions. -/
theorem ext_union {s : BinarySentence G₁ a b} {t : BinarySentence G₁ a' b'} {X : WordColour I a}
    {Y : WordColour I b} {X' : WordColour I a'} {Y' : WordColour I b'} {M : Type*}
    [AddCommGroup M] [Module k M] {L L' : S.space (s.tensor t) (X, X') (Y, Y') →ₗ[k] M}
    (h : ∀ v w, L (S.union s t X Y X' Y' v w) = L' (S.union s t X Y X' Y' v w)) : L = L' := by
  refine (LinearMap.cancel_right (S.bijective_union s t X Y X' Y').2).1 ?_
  refine TensorProduct.ext' fun v w => ?_
  simp only [LinearMap.comp_apply, TensorProduct.lift.tmul]
  exact h v w

/-- The spaces of the structure symbols are spanned by their vectors. -/
structure IsSpanned : Prop where
  sym_eq_zero : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (X : WordColour I a) (Y : WordColour I b) (v : S.space (.word (.sym x)) X Y),
    symbolPerm x X ≠ Y → v = 0
  sym_eq_smul : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (X : WordColour I a) (v : S.space (.word (.sym x)) X (symbolPerm x X)),
    ∃ c : k, v = c • S.symVec x X
  symInv_eq_zero : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (Y : WordColour I b) (X : WordColour I a) (v : S.space (.word (.symInv x)) Y X),
    (symbolPerm x).symm Y ≠ X → v = 0
  symInv_eq_smul : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (Y : WordColour I b) (v : S.space (.word (.symInv x)) Y ((symbolPerm x).symm Y)),
    ∃ c : k, v = c • S.symInvVec x Y

variable {S}

/-- A family of subspaces of the spaces of a sentence of structure symbols which contains its
vector is everything. -/
theorem IsSpanned.mem_of_canon_mem (hS : S.IsSpanned) : ∀ {a b : FreeMonoidalCategory G₀}
    (s : BinarySentence G₁ a b) (h : IsStructural s) (X : WordColour I a)
    (P : ∀ Y, Submodule k (S.space s X Y)), S.canon s h X ∈ P _ → ∀ Y v, v ∈ P Y
  | _, _, .word (.gen _), h, _, _, _ => False.elim h
  | _, _, .word (.sym x), _, X, P, e => fun Y v => by
    by_cases hY : symbolPerm x X = Y
    · subst hY
      obtain ⟨c, rfl⟩ := hS.sym_eq_smul x X v
      exact (P _).smul_mem c e
    · rw [hS.sym_eq_zero x X Y v hY]
      exact zero_mem _
  | _, _, .word (.symInv x), _, X, P, e => fun Y v => by
    by_cases hY : (symbolPerm x).symm X = Y
    · subst hY
      obtain ⟨c, rfl⟩ := hS.symInv_eq_smul x X v
      exact (P _).smul_mem c e
    · rw [hS.symInv_eq_zero x X Y v hY]
      exact zero_mem _
  | _, _, .comp f g, h, X, P, e => fun Y v => by
    refine (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun
      (S.ext_glue (L := (P Y).mkQ) (L' := 0) fun z u w => ?_) v)
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact (Submodule.mem_iInf _).1 (hS.mem_of_canon_mem g h.2 X
      (fun z => ⨅ w, (P Y).comap ((S.glue f g X z Y).flip w))
      ((Submodule.mem_iInf _).2 fun w => hS.mem_of_canon_mem f h.1 _
        (fun Y => (P Y).comap (S.glue f g X _ Y (S.canon g h.2 X))) e Y w) z u) w
  | _, _, .tensor f g, h, X, P, e => fun Y v => by
    obtain ⟨X₁, X₂⟩ := X
    obtain ⟨Y₁, Y₂⟩ := Y
    refine (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun
      (S.ext_union (L := (P (Y₁, Y₂)).mkQ) (L' := 0) fun u w => ?_) v)
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    exact (Submodule.mem_iInf _).1 (hS.mem_of_canon_mem f h.1 X₁
      (fun Y₁ => ⨅ w, (P (Y₁, Y₂)).comap ((S.union f g X₁ Y₁ X₂ Y₂).flip w))
      ((Submodule.mem_iInf _).2 fun w => hS.mem_of_canon_mem g h.2 X₂
        (fun Y₂ => (P (_, Y₂)).comap (S.union f g X₁ _ X₂ Y₂ (S.canon f h.1 X₁))) e Y₂ w)
      Y₁ u) w

/-- Families of linear maps out of the spaces of a sentence of structure symbols agree when they
agree on its vector. -/
theorem IsSpanned.ext_canon (hS : S.IsSpanned) {a b : FreeMonoidalCategory G₀}
    {s : BinarySentence G₁ a b} (h : IsStructural s) {X : WordColour I a}
    {M : WordColour I b → Type*} [∀ Y, AddCommGroup (M Y)] [∀ Y, Module k (M Y)]
    (L L' : ∀ Y, S.space s X Y →ₗ[k] M Y)
    (e : L _ (S.canon s h X) = L' _ (S.canon s h X)) (Y : WordColour I b) (v : S.space s X Y) :
    L Y v = L' Y v :=
  hS.mem_of_canon_mem s h X (fun Y => LinearMap.eqLocus (L Y) (L' Y)) e Y v

/-- Linear maps out of a composite whose first part is a structure symbol agree when they agree
on the vectors glued to its vector. -/
theorem IsSpanned.ext_glue_sym (hS : S.IsSpanned) {a b c : FreeMonoidalCategory G₀}
    (x : BinaryWord₁.Symbol G₀ a b) {t : BinarySentence G₁ b c} {X : WordColour I a}
    {Y : WordColour I c} {M : Type*} [AddCommGroup M] [Module k M]
    {L L' : S.space (t.comp (.word (.sym x))) X Y →ₗ[k] M}
    (h : ∀ w, L (S.glue t (.word (.sym x)) X (symbolPerm x X) Y (S.symVec x X) w) =
      L' (S.glue t (.word (.sym x)) X (symbolPerm x X) Y (S.symVec x X) w)) : L = L' := by
  refine S.ext_glue fun z v w => ?_
  exact congrFun (hS.ext_canon (s := .word (.sym x)) trivial (X := X)
    (fun z => LinearMap.pi fun w => L ∘ₗ (S.glue t (.word (.sym x)) X z Y).flip w)
    (fun z => LinearMap.pi fun w => L' ∘ₗ (S.glue t (.word (.sym x)) X z Y).flip w)
    (funext h) z v) w

end PieceSystem

variable (S : PieceSystem.{v} I k G₂) (T : PieceSystem.{v'} I k G₂)

/-- An isomorphism between the spaces of the words of two systems, carrying the vectors of the
structure symbols to one another. -/
structure WordIso where
  /-- The isomorphism at a word. -/
  iso : ∀ {a b : FreeMonoidalCategory G₀} (w : BinaryWord₁ G₁ a b) (X : WordColour I a)
    (Y : WordColour I b), S.space (.word w) X Y ≃ₗ[k] T.space (.word w) X Y
  iso_symVec : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (X : WordColour I a), iso (.sym x) X _ (S.symVec x X) = T.symVec x X
  iso_symInvVec : ∀ {a b : FreeMonoidalCategory G₀} (x : BinaryWord₁.Symbol G₀ a b)
    (Y : WordColour I b), iso (.symInv x) Y _ (S.symInvVec x Y) = T.symInvVec x Y

variable {S T} (φ : WordIso S T)

namespace WordIso

/-- The extension of a comparison of words to sentences. -/
def equiv : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b) (X : WordColour I a)
    (Y : WordColour I b), S.space s X Y ≃ₗ[k] T.space s X Y
  | _, _, .word w, X, Y => φ.iso w X Y
  | _, _, .comp (b := b) f g, X, Y =>
    haveI := Classical.decEq (WordColour I b)
    (LinearEquiv.ofBijective _ (S.bijective_glue f g X Y)).symm ≪≫ₗ
      DFinsupp.mapRange.linearEquiv
        (fun z => TensorProduct.congr (equiv g X z) (equiv f z Y)) ≪≫ₗ
      LinearEquiv.ofBijective _ (T.bijective_glue f g X Y)
  | _, _, .tensor f g, X, Y =>
    (LinearEquiv.ofBijective _ (S.bijective_union f g X.1 Y.1 X.2 Y.2)).symm ≪≫ₗ
      TensorProduct.congr (equiv f X.1 Y.1) (equiv g X.2 Y.2) ≪≫ₗ
      LinearEquiv.ofBijective _ (T.bijective_union f g X.1 Y.1 X.2 Y.2)

variable {a b c a' b' : FreeMonoidalCategory G₀}

/-- The extension carries glued vectors to glued vectors. -/
theorem equiv_glue (f : BinarySentence G₁ b c) (g : BinarySentence G₁ a b) (X : WordColour I a)
    (z : WordColour I b) (Y : WordColour I c) (v : S.space g X z) (w : S.space f z Y) :
    φ.equiv (f.comp g) X Y (S.glue f g X z Y v w) =
      T.glue f g X z Y (φ.equiv g X z v) (φ.equiv f z Y w) := by
  classical
  let e := LinearEquiv.ofBijective _ (S.bijective_glue f g X Y)
  have he : e.symm (S.glue f g X z Y v w) = DirectSum.lof k _ _ z (v ⊗ₜ[k] w) := by
    rw [LinearEquiv.symm_apply_eq]
    simp [e]
  simp only [equiv, LinearEquiv.trans_apply]
  rw [he]
  rw [DFinsupp.mapRange.linearEquiv_apply]
  erw [DFinsupp.mapRange_single]
  exact (DirectSum.toModule_lof k z _).trans (TensorProduct.lift.tmul _ _)

/-- The extension carries unions to unions. -/
theorem equiv_union (f : BinarySentence G₁ a b) (g : BinarySentence G₁ a' b') (X : WordColour I a)
    (Y : WordColour I b) (X' : WordColour I a') (Y' : WordColour I b') (v : S.space f X Y)
    (w : S.space g X' Y') :
    φ.equiv (f.tensor g) (X, X') (Y, Y') (S.union f g X Y X' Y' v w) =
      T.union f g X Y X' Y' (φ.equiv f X Y v) (φ.equiv g X' Y' w) := by
  let e := LinearEquiv.ofBijective _ (S.bijective_union f g X Y X' Y')
  have he : e.symm (S.union f g X Y X' Y' v w) = v ⊗ₜ[k] w := by
    rw [LinearEquiv.symm_apply_eq]
    simp [e]
  simp only [equiv, LinearEquiv.trans_apply]
  rw [he]
  simp

/-- The extension carries the vector of a sentence of structure symbols to its vector. -/
theorem equiv_canon : ∀ {a b : FreeMonoidalCategory G₀} (s : BinarySentence G₁ a b)
    (h : IsStructural s) (X : WordColour I a),
    φ.equiv s X _ (S.canon s h X) = T.canon s h X
  | _, _, .word (.gen _), h, _ => False.elim h
  | _, _, .word (.sym x), _, X => φ.iso_symVec x X
  | _, _, .word (.symInv x), _, Y => φ.iso_symInvVec x Y
  | _, _, .comp f g, h, X => by
    refine (φ.equiv_glue f g X _ _ _ _).trans ?_
    exact congrArg₂ (fun v w => T.glue f g X _ _ v w) (equiv_canon g h.2 X) (equiv_canon f h.1 _)
  | _, _, .tensor f g, h, X => by
    refine (φ.equiv_union f g _ _ _ _ _ _).trans ?_
    exact congrArg₂ (fun v w => T.union f g _ _ _ _ v w) (equiv_canon f h.1 _) (equiv_canon g h.2 _)

/-- The extension commutes with the action of a paragraph. -/
def Commutes {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (p : Paragraph G₂ f g) : Prop :=
  ∀ (X : WordColour I a) (Y : WordColour I b) (v : S.space f X Y),
    φ.equiv g X Y (S.act p X Y v) = T.act p X Y (φ.equiv f X Y v)

variable (hS : S.IsCoherent) (hT : T.IsCoherent) (hspan : S.IsSpanned)

include hS hT hspan

/-- The extension commutes with the symbols of units, counits and modifications. -/
theorem commutes_wordSymbol {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g) (hx : IsWordSymbol x) :
    φ.Commutes (.ofSym x : Paragraph G₂ f g) := by
  obtain ⟨hf, hg⟩ := hx.isStructural
  intro X
  refine hspan.ext_canon hf (M := fun Y => T.space g X Y)
    (fun Y => (φ.equiv g X Y).toLinearMap ∘ₗ S.act (.ofSym x) X Y)
    (fun Y => T.act (.ofSym x) X Y ∘ₗ (φ.equiv f X Y).toLinearMap) ?_
  have h₁ := congrArg (fun p : Σ Y, S.space g X Y =>
    (⟨p.1, φ.equiv g X p.1 p.2⟩ : Σ Y, T.space g X Y)) (hS.act_canon x hx hf hg X)
  have h₂ := hT.act_canon x hx hf hg X
  simp only [φ.equiv_canon] at h₁
  have h₃ := (Sigma.mk.inj_iff.1 (h₁.trans h₂.symm)).2
  simpa [φ.equiv_canon] using eq_of_heq h₃

omit hspan in
/-- The extension commutes with the associator of composition. -/
theorem commutes_assocComp {d : FreeMonoidalCategory G₀} (f : BinarySentence G₁ c d)
    (f' : BinarySentence G₁ b c) (f'' : BinarySentence G₁ a b) :
    φ.Commutes (.ofSym (.assocComp f f' f'') :
      Paragraph G₂ ((f.comp f').comp f'') (f.comp (f'.comp f''))) := by
  intro X Y v
  refine LinearMap.congr_fun (S.ext_glue (t := f.comp f') (s := f'')
    (L := (φ.equiv _ X Y).toLinearMap ∘ₗ S.act (.ofSym (.assocComp f f' f'')) X Y)
    (L' := T.act _ X Y ∘ₗ (φ.equiv _ X Y).toLinearMap) fun y r q => ?_) v
  refine LinearMap.congr_fun (S.ext_glue (t := f) (s := f')
    (L := (φ.equiv _ X Y).toLinearMap ∘ₗ S.act (.ofSym (.assocComp f f' f'')) X Y ∘ₗ
      S.glue (f.comp f') f'' X y Y r)
    (L' := T.act _ X Y ∘ₗ (φ.equiv _ X Y).toLinearMap ∘ₗ S.glue (f.comp f') f'' X y Y r)
    fun z v w => ?_) q
  simp [hS.assocComp, hT.assocComp, equiv_glue]

/-- The extension commutes with the right unit of composition. -/
theorem commutes_rightUnitComp (f : BinarySentence G₁ a b) :
    φ.Commutes (.ofSym (.rightUnitComp f) :
      Paragraph G₂ (f.comp (BinarySentence.id a)) f) := by
  intro X Y v
  refine LinearMap.congr_fun (hspan.ext_glue_sym (.id a)
    (L := (φ.equiv f X Y).toLinearMap ∘ₗ S.act (.ofSym (.rightUnitComp f)) X Y)
    (L' := T.act _ X Y ∘ₗ (φ.equiv _ X Y).toLinearMap) fun w => ?_) v
  exact (congrArg (φ.equiv f X Y) (hS.rightUnitComp f X Y w)).trans
    ((congrArg (T.act (.ofSym (.rightUnitComp f)) X Y)
      ((φ.equiv_glue f (BinarySentence.id a) X X Y _ w).trans
        (congrArg (T.glue f (BinarySentence.id a) X X Y · (φ.equiv f X Y w))
          (φ.iso_symVec (.id a) X)))).trans (hT.rightUnitComp f X Y _)).symm

/-- The extension commutes with the left unit of composition. -/
theorem commutes_leftUnitComp (f : BinarySentence G₁ a b) :
    φ.Commutes (.ofSym (.leftUnitComp f) :
      Paragraph G₂ ((BinarySentence.id b).comp f) f) := by
  intro X Y v
  refine LinearMap.congr_fun (S.ext_glue
    (L := (φ.equiv f X Y).toLinearMap ∘ₗ S.act (.ofSym (.leftUnitComp f)) X Y)
    (L' := T.act _ X Y ∘ₗ (φ.equiv _ X Y).toLinearMap) fun z w u => ?_) v
  refine hspan.ext_canon (s := BinarySentence.id b) trivial (X := z)
    (fun Y => (φ.equiv f X Y).toLinearMap ∘ₗ
      S.act (.ofSym (.leftUnitComp f)) X Y ∘ₗ S.glue (BinarySentence.id b) f X z Y w)
    (fun Y => T.act _ X Y ∘ₗ (φ.equiv _ X Y).toLinearMap ∘ₗ
      S.glue (BinarySentence.id b) f X z Y w) ?_ Y u
  exact (congrArg (φ.equiv f X z) (hS.leftUnitComp f X z w)).trans
    ((congrArg (T.act (.ofSym (.leftUnitComp f)) X z)
      ((φ.equiv_glue (BinarySentence.id b) f X z z w _).trans
        (congrArg (T.glue (BinarySentence.id b) f X z z (φ.equiv f X z w))
          (φ.iso_symVec (.id b) z)))).trans (hT.leftUnitComp f X z _)).symm

omit hspan in
/-- The extension commutes with the tensorator. -/
theorem commutes_tensorator {c' : FreeMonoidalCategory G₀} (f : BinarySentence G₁ b c)
    (g : BinarySentence G₁ b' c') (f' : BinarySentence G₁ a b) (g' : BinarySentence G₁ a' b') :
    φ.Commutes (.ofSym (.tensorator f g f' g') :
      Paragraph G₂ ((f.tensor g).comp (f'.tensor g')) ((f.comp f').tensor (g.comp g'))) := by
  intro X Y v
  let L := (φ.equiv ((f.comp f').tensor (g.comp g')) X Y).toLinearMap ∘ₗ
    S.act (.ofSym (.tensorator f g f' g')) X Y
  let L' := T.act (.ofSym (.tensorator f g f' g')) X Y ∘ₗ
    (φ.equiv ((f.tensor g).comp (f'.tensor g')) X Y).toLinearMap
  refine LinearMap.congr_fun (S.ext_glue (L := L) (L' := L') fun z u w => ?_) v
  refine LinearMap.congr_fun (S.ext_union (X := X.1) (X' := X.2) (Y := z.1) (Y' := z.2)
    (L := L ∘ₗ (S.glue (f.tensor g) (f'.tensor g') X z Y).flip w)
    (L' := L' ∘ₗ (S.glue (f.tensor g) (f'.tensor g') X z Y).flip w) fun u₁ u₂ => ?_) u
  refine LinearMap.congr_fun (S.ext_union (X := z.1) (X' := z.2) (Y := Y.1) (Y' := Y.2)
    (L := L ∘ₗ S.glue (f.tensor g) (f'.tensor g') X z Y (S.union f' g' X.1 z.1 X.2 z.2 u₁ u₂))
    (L' := L' ∘ₗ S.glue (f.tensor g) (f'.tensor g') X z Y (S.union f' g' X.1 z.1 X.2 z.2 u₁ u₂))
    fun w₁ w₂ => ?_) w
  refine (congrArg (φ.equiv _ X Y)
    (hS.tensorator f g f' g' X.1 z.1 Y.1 X.2 z.2 Y.2 u₁ u₂ w₁ w₂)).trans ?_
  refine ((φ.equiv_union _ _ _ _ _ _ _ _).trans (congrArg₂ (fun p q => T.union _ _ _ _ _ _ p q)
    (φ.equiv_glue _ _ _ _ _ _ _) (φ.equiv_glue _ _ _ _ _ _ _))).trans ?_
  refine (hT.tensorator f g f' g' X.1 z.1 Y.1 X.2 z.2 Y.2 _ _ _ _).symm.trans ?_
  exact congrArg (T.act _ _ _) ((φ.equiv_glue _ _ _ _ _ _ _).trans
    (congrArg₂ (fun p q => T.glue _ _ _ _ _ p q) (φ.equiv_union _ _ _ _ _ _ _ _)
      (φ.equiv_union _ _ _ _ _ _ _ _))).symm

/-- The extension commutes with the naturality of the associator. -/
theorem commutes_assocNat {c' : FreeMonoidalCategory G₀} (f : BinarySentence G₁ a a')
    (g : BinarySentence G₁ b b') (h : BinarySentence G₁ c c') :
    φ.Commutes (.ofSym (.assocNat f g h) : Paragraph G₂
      ((f.tensor (g.tensor h)).comp (.word (.sym (.assoc a b c))))
      ((BinarySentence.word (.sym (.assoc a' b' c'))).comp ((f.tensor g).tensor h))) := by
  intro X Y v
  let L := (φ.equiv ((BinarySentence.word (.sym (.assoc a' b' c'))).comp ((f.tensor g).tensor h))
    X Y).toLinearMap ∘ₗ S.act (.ofSym (.assocNat f g h)) X Y
  let L' := T.act (.ofSym (.assocNat f g h)) X Y ∘ₗ
    (φ.equiv ((f.tensor (g.tensor h)).comp (.word (.sym (.assoc a b c)))) X Y).toLinearMap
  refine LinearMap.congr_fun (hspan.ext_glue_sym (.assoc a b c) (L := L) (L' := L') fun w => ?_) v
  let G := S.glue (f.tensor (g.tensor h)) (.word (.sym (.assoc a b c))) X
    (symbolPerm (.assoc a b c) X) Y (S.symVec (.assoc a b c) X)
  refine LinearMap.congr_fun (S.ext_union (s := f) (t := g.tensor h) (X := X.1.1) (X' := (X.1.2, X.2)) (Y := Y.1) (Y' := Y.2)
    (L := L ∘ₗ G) (L' := L' ∘ₗ G) fun r q => ?_) w
  refine LinearMap.congr_fun (S.ext_union (X := X.1.2) (X' := X.2) (Y := Y.2.1) (Y' := Y.2.2)
    (L := L ∘ₗ G ∘ₗ S.union f (g.tensor h) X.1.1 Y.1 (X.1.2, X.2) Y.2 r)
    (L' := L' ∘ₗ G ∘ₗ S.union f (g.tensor h) X.1.1 Y.1 (X.1.2, X.2) Y.2 r) fun v w => ?_) q
  refine (congrArg (φ.equiv _ X Y)
    (hS.assocNat f g h X.1.1 Y.1 X.1.2 Y.2.1 X.2 Y.2.2 r v w)).trans ?_
  refine ((φ.equiv_glue _ _ _ _ _ _ _).trans (congrArg₂ (fun p e => T.glue _ _ _ _ _ p e)
    ((φ.equiv_union _ _ _ _ _ _ _ _).trans
      (congrArg (T.union _ _ _ _ _ _ · _) (φ.equiv_union _ _ _ _ _ _ _ _)))
    (φ.iso_symVec _ _))).trans ?_
  refine (hT.assocNat f g h X.1.1 Y.1 X.1.2 Y.2.1 X.2 Y.2.2 _ _ _).symm.trans ?_
  exact congrArg (T.act _ _ _) ((φ.equiv_glue _ _ _ _ _ _ _).trans
    (congrArg₂ (fun p e => T.glue _ _ _ _ _ p e) (φ.iso_symVec _ _)
      ((φ.equiv_union _ _ _ _ _ _ _ _).trans
        (congrArg (T.union _ _ _ _ _ _ _) (φ.equiv_union _ _ _ _ _ _ _ _))))).symm

/-- The extension commutes with the naturality of the left unitor. -/
theorem commutes_leftUnitNat (f : BinarySentence G₁ a b) :
    φ.Commutes (.ofSym (.leftUnitNat f) : Paragraph G₂
      (f.comp (.word (.sym (.leftUnitor a))))
      ((BinarySentence.word (.sym (.leftUnitor b))).comp
        ((BinarySentence.id .unit).tensor f))) := by
  intro X Y v
  refine LinearMap.congr_fun (hspan.ext_glue_sym (.leftUnitor a)
    (L := (φ.equiv _ X Y).toLinearMap ∘ₗ S.act (.ofSym (.leftUnitNat f)) X Y)
    (L' := T.act _ X Y ∘ₗ (φ.equiv _ X Y).toLinearMap) fun w => ?_) v
  refine (congrArg (φ.equiv _ X Y) (hS.leftUnitNat f X.2 Y w)).trans ?_
  refine ((φ.equiv_glue _ _ _ _ _ _ _).trans (congrArg₂ (fun p e => T.glue _ _ _ _ _ p e)
    ((φ.equiv_union _ _ _ _ _ _ _ _).trans
      (congrArg (T.union _ _ _ _ _ _ · _) (φ.iso_symVec _ _)))
    (φ.iso_symVec _ _))).trans ?_
  refine (hT.leftUnitNat f X.2 Y _).symm.trans ?_
  exact congrArg (T.act _ _ _) ((φ.equiv_glue _ _ _ _ _ _ _).trans
    (congrArg (T.glue _ _ _ _ _ · _) (φ.iso_symVec _ _))).symm

/-- The extension commutes with the naturality of the right unitor. -/
theorem commutes_rightUnitNat (f : BinarySentence G₁ a b) :
    φ.Commutes (.ofSym (.rightUnitNat f) : Paragraph G₂
      ((f.tensor (BinarySentence.id .unit)).comp (.word (.sym (.rightUnitor a))))
      ((BinarySentence.word (.sym (.rightUnitor b))).comp f)) := by
  intro X Y v
  let L := (φ.equiv ((BinarySentence.word (.sym (.rightUnitor b))).comp f) X Y).toLinearMap ∘ₗ
    S.act (.ofSym (.rightUnitNat f)) X Y
  let L' := T.act (.ofSym (.rightUnitNat f)) X Y ∘ₗ
    (φ.equiv ((f.tensor (BinarySentence.id .unit)).comp (.word (.sym (.rightUnitor a))))
      X Y).toLinearMap
  refine LinearMap.congr_fun (hspan.ext_glue_sym (.rightUnitor a) (L := L) (L' := L')
    fun w => ?_) v
  let G := S.glue (f.tensor (BinarySentence.id .unit)) (.word (.sym (.rightUnitor a))) X
    (symbolPerm (.rightUnitor a) X) Y (S.symVec (.rightUnitor a) X)
  refine LinearMap.congr_fun (S.ext_union (s := f) (t := BinarySentence.id .unit) (X := X) (X' := PUnit.unit) (Y := Y.1) (Y' := Y.2)
    (L := L ∘ₗ G) (L' := L' ∘ₗ G) fun u q => ?_) w
  refine hspan.ext_canon (s := BinarySentence.id .unit) trivial (X := PUnit.unit)
    (fun Y₂ => L ∘ₗ G ∘ₗ S.union f (BinarySentence.id .unit) X Y.1 PUnit.unit Y₂ u)
    (fun Y₂ => L' ∘ₗ G ∘ₗ S.union f (BinarySentence.id .unit) X Y.1 PUnit.unit Y₂ u)
    ?_ Y.2 q
  refine (congrArg (φ.equiv _ X Y) (hS.rightUnitNat f X Y.1 u)).trans ?_
  refine ((φ.equiv_glue _ _ _ _ _ _ _).trans
    (congrArg (T.glue _ _ _ _ _ _) (φ.iso_symVec _ _))).trans ?_
  refine (hT.rightUnitNat f X Y.1 _).symm.trans ?_
  exact congrArg (T.act _ _ _) ((φ.equiv_glue _ _ _ _ _ _ _).trans
    (congrArg₂ (fun p e => T.glue _ _ _ _ _ p e) (φ.iso_symVec _ _)
      ((φ.equiv_union _ _ _ _ _ _ _ _).trans
        (congrArg (T.union _ _ _ _ _ _ _) (φ.iso_symVec _ _))))).symm

/-- The extension commutes with the naturality of the braiding. -/
theorem commutes_braidNat (f : BinarySentence G₁ a a') (g : BinarySentence G₁ b b') :
    φ.Commutes (.ofSym (.braidNat f g) : Paragraph G₂
      ((g.tensor f).comp (.word (.sym (.braid a b))))
      ((BinarySentence.word (.sym (.braid a' b'))).comp (f.tensor g))) := by
  intro X Y v
  let L := (φ.equiv ((BinarySentence.word (.sym (.braid a' b'))).comp (f.tensor g)) X Y).toLinearMap
    ∘ₗ S.act (.ofSym (.braidNat f g)) X Y
  let L' := T.act (.ofSym (.braidNat f g)) X Y ∘ₗ
    (φ.equiv ((g.tensor f).comp (.word (.sym (.braid a b)))) X Y).toLinearMap
  refine LinearMap.congr_fun (hspan.ext_glue_sym (.braid a b) (L := L) (L' := L') fun w => ?_) v
  let G := S.glue (g.tensor f) (.word (.sym (.braid a b))) X (symbolPerm (.braid a b) X) Y
    (S.symVec (.braid a b) X)
  refine LinearMap.congr_fun (S.ext_union (X := X.2) (X' := X.1) (Y := Y.1) (Y' := Y.2)
    (L := L ∘ₗ G) (L' := L' ∘ₗ G) fun w v => ?_) w
  refine (congrArg (φ.equiv _ X Y) (hS.braidNat f g X.1 Y.2 X.2 Y.1 v w)).trans ?_
  refine ((φ.equiv_glue _ _ _ _ _ _ _).trans (congrArg₂ (fun p e => T.glue _ _ _ _ _ p e)
    (φ.equiv_union _ _ _ _ _ _ _ _) (φ.iso_symVec _ _))).trans ?_
  refine (hT.braidNat f g X.1 Y.2 X.2 Y.1 _ _).symm.trans ?_
  exact congrArg (T.act _ _ _) ((φ.equiv_glue _ _ _ _ _ _ _).trans
    (congrArg₂ (fun p e => T.glue _ _ _ _ _ p e) (φ.iso_symVec _ _)
      (φ.equiv_union _ _ _ _ _ _ _ _))).symm

/-- The extension commutes with the structure symbols of 2-cells. -/
theorem commutes_ofSym : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : BinaryWord₂.Symbol G₁ f g), φ.Commutes (.ofSym x : Paragraph G₂ f g) := by
  intro a b f g x
  cases x with
  | id => intro X Y v; rw [hS.act_id, hT.act_id]
  | assocComp F F' F'' => exact φ.commutes_assocComp hS hT F F' F''
  | rightUnitComp => exact φ.commutes_rightUnitComp hS hT hspan _
  | leftUnitComp => exact φ.commutes_leftUnitComp hS hT hspan _
  | tensorator F G F' G' => exact φ.commutes_tensorator hS hT F G F' G'
  | assocNat F G H => exact φ.commutes_assocNat hS hT hspan F G H
  | leftUnitNat F => exact φ.commutes_leftUnitNat hS hT hspan F
  | rightUnitNat F => exact φ.commutes_rightUnitNat hS hT hspan F
  | braidNat F G => exact φ.commutes_braidNat hS hT hspan F G
  | unit x => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | counit x => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | tensorUnit a a' => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | pentagonator a b c d => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | middleUnitor a b => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | leftUnitor₂ a b => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | rightUnitor₂ a b => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | hexR a b c => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | hexS a b c => exact φ.commutes_wordSymbol hS hT hspan _ trivial
  | syllepsis a b => exact φ.commutes_wordSymbol hS hT hspan _ trivial

set_option linter.unusedSectionVars false in
-- the two theorems use the hypotheses through each other
mutual

/-- The extension commutes with every coherence paragraph. -/
theorem equiv_act_of_isCoherence : ∀ {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g), p.IsCoherence → φ.Commutes p
  | _, _, _, _, .single x, hp => commutes_atom x hp
  | _, _, _, _, .cons x p, hp => fun X Y v => by
    rw [hS.act_cons, hT.act_cons, commutes_atom x hp.1 X Y,
      equiv_act_of_isCoherence p hp.2 X Y]

/-- The extension commutes with every coherence atom. -/
theorem commutes_atom : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}
    (x : Paragraph.Atom G₂ f g), (Paragraph.single x).IsCoherence →
      φ.Commutes (Paragraph.single x)
  | _, _, _, _, .word (.gen e), hx => False.elim hx
  | _, _, _, _, .word (.sym x), _ => φ.commutes_ofSym hS hT hspan x
  | _, _, _, _, .word (.symInv x), _ => fun X Y v => by
    have h := φ.commutes_ofSym hS hT hspan x X Y (S.act (.ofSymInv x) X Y v)
    rw [hS.act_ofSym_ofSymInv] at h
    exact ((congrArg (T.act (.ofSymInv x) X Y) h).trans
      (hT.act_ofSymInv_ofSym x X Y _)).symm
  | _, _, _, _, .hcomp p p', hx => fun X Y v => by
    refine LinearMap.congr_fun (S.ext_glue
      (L := (φ.equiv _ X Y).toLinearMap ∘ₗ S.act (p.hcomp p') X Y)
      (L' := T.act (p.hcomp p') X Y ∘ₗ (φ.equiv _ X Y).toLinearMap) fun z v w => ?_) v
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [hS.act_hcomp, φ.equiv_glue, equiv_act_of_isCoherence p' hx.2 X z,
      equiv_act_of_isCoherence p hx.1 z Y, φ.equiv_glue, hT.act_hcomp]
  | _, _, _, _, .tensor p p', hx => fun X Y v => by
    refine LinearMap.congr_fun (S.ext_union (X := X.1) (X' := X.2) (Y := Y.1) (Y' := Y.2)
      (L := (φ.equiv _ X Y).toLinearMap ∘ₗ S.act (p.tensor p') X Y)
      (L' := T.act (p.tensor p') X Y ∘ₗ (φ.equiv _ X Y).toLinearMap) fun v w => ?_) v
    refine (congrArg (φ.equiv _ X Y) (hS.act_tensor p p' _ _ _ _ v w)).trans ?_
    refine ((φ.equiv_union _ _ _ _ _ _ _ _).trans (congrArg₂ (fun a b => T.union _ _ _ _ _ _ a b)
      (equiv_act_of_isCoherence p hx.1 _ _ v) (equiv_act_of_isCoherence p' hx.2 _ _ w))).trans ?_
    exact (hT.act_tensor p p' _ _ _ _ _ _).symm.trans
      (congrArg (T.act _ _ _) (φ.equiv_union _ _ _ _ _ _ _ _).symm)

end

end WordIso

end ShortProofs.TuraevViroExtended.Pieces

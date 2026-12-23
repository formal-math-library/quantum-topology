/-
The pairings of words with the words of opposite directions and the morphisms they transpose.
-/
import Canon.Lemmas.SLnSkein.BraidedPairing
import Canon.Lemmas.SLnSkein.VectorCategory

/-!
# The pairings of a word with its opposite

The opposite of a word of strands has the same places and the opposite directions.  The turns and
the braiding of the middle factors pair it with the word, from either side.  A morphism of words
is flippable when both pairings carry it to a morphism of the opposite words with the transposed
matrix; this is what lets a relation at a wall pass through the bending of a web.

## Main definitions

* `SLnSkein.Word.flip`: the opposite word; `SLnSkein.flipState`: its states.
* `SLnSkein.flipMat`: the transposed matrix between the opposite words.
* `SLnSkein.VectorCat.pairLeft`, `SLnSkein.VectorCat.pairRight`: the two pairings.
* `SLnSkein.VectorCat.IsFlippable`: the morphisms carried to their transposes.

## Main results

* `SLnSkein.VectorCat.IsFlippable.tensor`, `SLnSkein.VectorCat.IsFlippable.associator`: closure.
* `SLnSkein.VectorCat.isFlippable_braiding`, `SLnSkein.VectorCat.isFlippable_cup`,
  `SLnSkein.VectorCat.isFlippable_cap`: crossings of parallel strands and turns.
-/

open CategoryTheory MonoidalCategory

noncomputable section

universe u

namespace SLnSkein

/-- The word with all directions reversed, in the same order. -/
def Word.flip : Word Bool → Word Bool
  | .unit => .unit
  | .gen a => .gen !a
  | .tensor l r => .tensor l.flip r.flip

/-- Reversing the directions twice gives the word back. -/
theorem Word.flip_flip : ∀ u : Word Bool, u.flip.flip = u
  | .unit => rfl
  | .gen a => congrArg Word.gen (Bool.not_not a)
  | .tensor l r => congrArg₂ Word.tensor (Word.flip_flip l) (Word.flip_flip r)

variable {R : Type u} [CommRing R] {n : ℕ} {v : Rˣ}

variable (v) in
/-- The states of the opposite word are those of the word. -/
def flipState : ∀ u : Word Bool,
    ((vectorBraiding (R := R) n v).val u.flip).ι ≃ ((vectorBraiding (R := R) n v).val u).ι
  | .unit => Equiv.refl _
  | .gen _ => Equiv.refl _
  | .tensor l r => Equiv.prodCongr (flipState l) (flipState r)

/-- The transposed matrix between the opposite words. -/
def flipMat {u w : Word Bool} (f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w) :
    (vectorBraiding (R := R) n v).val w.flip ⟶ (vectorBraiding n v).val u.flip :=
  fun p q => f (flipState v u q) (flipState v w p)

/-- The entries of a transposed matrix. -/
theorem flipMat_apply {u w : Word Bool}
    (f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w) (p q) :
    flipMat f p q = f (flipState v u q) (flipState v w p) := rfl

/-- Transposing an identity. -/
theorem flipMat_id (u : Word Bool) :
    flipMat (u := u) (w := u) (𝟙 ((vectorBraiding (R := R) n v).val u)) = 𝟙 _ :=
  RMat.hom_ext fun p q => by
    rw [flipMat_apply, RMat.id_apply, RMat.id_apply]
    exact if_congr ((flipState v u).apply_eq_iff_eq.trans eq_comm) rfl rfl

/-- Transposing reverses composites. -/
theorem flipMat_comp {u w z : Word Bool}
    (f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w)
    (g : (vectorBraiding (R := R) n v).val w ⟶ (vectorBraiding n v).val z) :
    flipMat (f ≫ g) = flipMat g ≫ flipMat f :=
  RMat.hom_ext fun p q => by
    rw [flipMat_apply, RMat.comp_apply, RMat.comp_apply, ← (flipState v w).sum_comp]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Transposing a tensor product. -/
theorem flipMat_tensor {u w u' w' : Word Bool}
    (f : (vectorBraiding (R := R) n v).val u ⟶ (vectorBraiding n v).val w)
    (g : (vectorBraiding (R := R) n v).val u' ⟶ (vectorBraiding n v).val w') :
    flipMat (u := .tensor u u') (w := .tensor w w') (f ⊗ₘ g) = flipMat f ⊗ₘ flipMat g := rfl

/-- Transposing an associator. -/
theorem flipMat_associator (x y z : Word Bool) :
    flipMat (u := .tensor (.tensor x y) z) (w := .tensor x (.tensor y z))
        (α_ ((vectorBraiding (R := R) n v).val x) ((vectorBraiding n v).val y)
          ((vectorBraiding n v).val z)).hom =
      (α_ ((vectorBraiding (R := R) n v).val x.flip) ((vectorBraiding n v).val y.flip)
        ((vectorBraiding n v).val z.flip)).inv := by
  refine RMat.hom_ext fun p q => ?_
  rw [flipMat_apply, RMat.associator_inv, RMat.associator_hom]
  let F := flipState (R := R) (n := n) v
  simp only [RMat.perm]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd ((F (.tensor (.tensor x y) z)).injective
      (congrArg (RMat.assocInvFun _ _ _) h₁ : F (.tensor (.tensor x y) z) q =
        F (.tensor (.tensor x y) z) (RMat.assocInvFun _ _ _ p))).symm h₂
  · subst h₂
    exact absurd rfl h₁
  · rfl

namespace VectorCat

/-- The matrix of a morphism of words. -/
abbrev mat {X Y : VectorCat R n v} (f : X ⟶ Y) :
    (vectorBraiding (R := R) n v).val X.word ⟶ (vectorBraiding n v).val Y.word :=
  f.1.1

variable (v) in
/-- The pairing of the opposite word, on the left, with the word. -/
def pairLeft : ∀ w : Word Bool,
    ((⟨w.flip⟩ : VectorCat R n v) ⊗ ⟨w⟩ ⟶ 𝟙_ (VectorCat R n v))
  | .unit => (λ_ (𝟙_ (VectorCat R n v))).hom
  | .gen x => cap v x
  | .tensor l r => pairTensor (pairLeft l) (pairLeft r)

variable (v) in
/-- The pairing of a word, on the left, with the opposite word. -/
def pairRight : ∀ w : Word Bool,
    ((⟨w⟩ : VectorCat R n v) ⊗ ⟨w.flip⟩ ⟶ 𝟙_ (VectorCat R n v))
  | .unit => (λ_ (𝟙_ (VectorCat R n v))).hom
  | .gen false => cap v true
  | .gen true => cap v false
  | .tensor l r => pairTensor (pairRight l) (pairRight r)

/-- The entries of the pairing of one strand from the right. -/
theorem mat_pairRight_gen (x : Bool) : mat (pairRight (R := R) (n := n) v (.gen x)) = capMat v := by
  cases x <;> rfl

/-- A morphism is flippable when both pairings carry it to the transposed matrix. -/
def IsFlippable {u w : Word Bool} (f : (⟨u⟩ : VectorCat R n v) ⟶ ⟨w⟩) : Prop :=
  ∃ f' : (⟨w.flip⟩ : VectorCat R n v) ⟶ ⟨u.flip⟩, IsTranspose (pairLeft v u) (pairLeft v w) f f' ∧
    IsTranspose (pairRight v w) (pairRight v u) f' f ∧ mat f' = flipMat (mat f)

namespace IsFlippable

/-- Identities are flippable. -/
theorem id (u : Word Bool) : IsFlippable (𝟙 (⟨u⟩ : VectorCat R n v)) :=
  ⟨𝟙 _, IsTranspose.id, IsTranspose.id, (flipMat_id u).symm⟩

/-- Composites of flippable morphisms are flippable. -/
theorem comp {u w z : Word Bool} {f : (⟨u⟩ : VectorCat R n v) ⟶ ⟨w⟩}
    {g : (⟨w⟩ : VectorCat R n v) ⟶ ⟨z⟩} (hf : IsFlippable f) (hg : IsFlippable g) :
    IsFlippable (f ≫ g) := by
  obtain ⟨f', hf₁, hf₂, hf₃⟩ := hf
  obtain ⟨g', hg₁, hg₂, hg₃⟩ := hg
  exact ⟨g' ≫ f', hf₁.comp hg₁, hg₂.comp hf₂,
    (congrArg₂ (· ≫ ·) hg₃ hf₃).trans (flipMat_comp (mat f) (mat g)).symm⟩

/-- Tensor products of flippable morphisms are flippable. -/
theorem tensor {u w u' w' : Word Bool} {f : (⟨u⟩ : VectorCat R n v) ⟶ ⟨w⟩}
    {g : (⟨u'⟩ : VectorCat R n v) ⟶ ⟨w'⟩} (hf : IsFlippable f) (hg : IsFlippable g) :
    IsFlippable (u := .tensor u u') (w := .tensor w w') (f ⊗ₘ g) := by
  obtain ⟨f', hf₁, hf₂, hf₃⟩ := hf
  obtain ⟨g', hg₁, hg₂, hg₃⟩ := hg
  refine ⟨f' ⊗ₘ g', hf₁.tensor hg₁, hf₂.tensor hg₂, ?_⟩
  refine (GenBraiding.NatObj.tensorHom_val f'.1 g'.1).trans ?_
  rw [show f'.1.1 = flipMat (mat f) from hf₃, show g'.1.1 = flipMat (mat g) from hg₃]
  exact (flipMat_tensor (mat f) (mat g)).symm.trans
    (congrArg flipMat (GenBraiding.NatObj.tensorHom_val f.1 g.1).symm)

/-- Associators are flippable. -/
theorem associator (x y z : Word Bool) :
    IsFlippable (u := .tensor (.tensor x y) z) (w := .tensor x (.tensor y z))
      (α_ (⟨x⟩ : VectorCat R n v) ⟨y⟩ ⟨z⟩).hom := by
  refine ⟨(α_ (⟨x.flip⟩ : VectorCat R n v) ⟨y.flip⟩ ⟨z.flip⟩).inv,
    IsTranspose.associator _ _ _, ?_, (flipMat_associator x y z).symm⟩
  exact IsTranspose.inv (f := α_ (⟨x.flip⟩ : VectorCat R n v) ⟨y.flip⟩ ⟨z.flip⟩)
    (f' := (α_ (⟨x⟩ : VectorCat R n v) ⟨y⟩ ⟨z⟩).symm)
    (IsTranspose.associator (pairRight v x) (pairRight v y) (pairRight v z))

/-- The inverse of a flippable isomorphism whose transpose is inverted by the transposed
inverse is flippable. -/
theorem inv {u w : Word Bool} {e : (⟨u⟩ : VectorCat R n v) ≅ ⟨w⟩} (h : IsFlippable e.hom) :
    IsFlippable e.inv := by
  obtain ⟨f', h₁, h₂, h₃⟩ := h
  have hm : flipMat (mat e.hom) ≫ flipMat (mat e.inv) = 𝟙 _ ∧
      flipMat (mat e.inv) ≫ flipMat (mat e.hom) = 𝟙 _ := by
    constructor <;> rw [← flipMat_comp]
    · rw [show mat e.inv ≫ mat e.hom = mat (e.inv ≫ e.hom) from rfl, e.inv_hom_id]
      exact flipMat_id w
    · rw [show mat e.hom ≫ mat e.inv = mat (e.hom ≫ e.inv) from rfl, e.hom_inv_id]
      exact flipMat_id u
  have hnat : (vectorBraiding (R := R) n v).IsNatural (flipMat (mat e.inv)) := by
    let i : (vectorBraiding (R := R) n v).val w.flip ≅ (vectorBraiding n v).val u.flip :=
      ⟨mat f', flipMat (mat e.inv), by rw [h₃]; exact hm.1, by rw [h₃]; exact hm.2⟩
    exact GenBraiding.IsNatural.inv (e := i) f'.1.2
  let g' : (⟨u.flip⟩ : GenBraiding.NatObj (vectorBraiding (R := R) n v)) ⟶ ⟨w.flip⟩ :=
    ⟨flipMat (mat e.inv), hnat⟩
  let i : (⟨w.flip⟩ : GenBraiding.NatObj (vectorBraiding (R := R) n v)) ≅ ⟨u.flip⟩ :=
    ⟨f'.1, g', GenBraiding.NatObj.hom_ext (by
        show mat f' ≫ _ = 𝟙 _
        rw [h₃]; exact hm.1),
      GenBraiding.NatObj.hom_ext (by
        show _ ≫ mat f' = 𝟙 _
        rw [h₃]; exact hm.2)⟩
  let E : (⟨w.flip⟩ : VectorCat R n v) ≅ ⟨u.flip⟩ := GenBraiding.ribIso i f'.2
  exact ⟨E.inv, IsTranspose.inv (f := e) (f' := E) h₁, IsTranspose.inv (f := E) (f' := e) h₂, rfl⟩

end IsFlippable

/-- A crossing of parallel strands is flippable. -/
theorem isFlippable_braiding (x : Bool) :
    IsFlippable (u := .tensor (.gen x) (.gen x)) (w := .tensor (.gen x) (.gen x))
      (β_ (⟨.gen x⟩ : VectorCat R n v) ⟨.gen x⟩).hom := by
  refine ⟨(β_ (⟨.gen !x⟩ : VectorCat R n v) ⟨.gen !x⟩).hom,
    IsTranspose.braiding (pairLeft v (.gen x)) (pairLeft v (.gen x)),
    IsTranspose.braiding (pairRight v (.gen x)) (pairRight v (.gen x)), ?_⟩
  refine RMat.hom_ext fun p q => ?_
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  have h : ∀ a b c d : Fin n,
      crossWeight v (!x) (!x) a b c d = (crossWeight v x x c d a b : R) := fun a b c d => by
    rw [crossWeight_comm]; simp [crossWeight]
  exact h a b c d

/-- The weight of a curl written with the conjugate letters. -/
theorem sum_rPos_rev_mul_loopWeight (v : Rˣ) (a b : Fin n) :
    ∑ c, rPos v c.rev a c.rev b * (loopWeight v c : R) =
      if a = b then (curlConst n v : R) else 0 := by
  have e : ∀ c : Fin n, rPos v c.rev a c.rev b = rPos v a.rev c b.rev c := fun c => by
    simpa using (rPos_rev v c.rev a c.rev b).symm
  simp only [e, sum_rPos_mul_loopWeight, Fin.rev_inj]

/-- The product of the wall constants of two conjugate letters is the constant of a curl. -/
theorem wallConst_mul_rev_eq_curlConst (v : Rˣ) (i : Fin n) :
    wallConst v i * wallConst v i.rev = curlConst n v := by
  have hi := i.isLt
  rw [wallConst, wallConst, mul_mul_mul_comm, ← pow_add, ← pow_add, Fin.val_rev,
    show n - 1 - (i : ℕ) + (n - 1 - (n - ((i : ℕ) + 1))) = n - 1 by omega, ← neg_one_mul,
    mul_pow, curlConst, ← mul_left_comm, qParam, ← pow_mul, ← pow_add]
  congr 1
  rw [← zpow_natCast]
  congr 1
  have : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  push_cast
  rw [this]
  ring

variable (v) in
/-- The turn with its ends on the right, in the opposite directions: a multiple of a turn with
its ends on the left. -/
def capFlip (x : Bool) :
    (⟨.tensor (.gen !x) (.gen !!x)⟩ : VectorCat R n v) ⟶ ⟨.unit⟩ :=
  match x with
  | false => (curlConst n v : R) • cap v false
  | true => (curlConst n v : R) • cap v true

/-- The matrix of the opposite turn. -/
theorem mat_capFlip (x : Bool) :
    mat (capFlip (R := R) (n := n) v x) = (curlConst n v : R) • capMat v := by
  cases x <;> rfl

/-- A multiple of `capMat` is the transpose of `cupMat`. -/
theorem flipMat_cupMat (x : Bool) :
    flipMat (v := v) (u := .unit) (w := .tensor (.gen x) (.gen !x))
        (cupMat (R := R) (n := n) v) =
      (curlConst n v : R) • capMat v := by
  refine RMat.hom_ext fun p q => ?_
  obtain ⟨a, b⟩ := p
  have key : ∀ a b : Fin n, (if b = a.rev then (wallConst v a : R) else 0) =
      (curlConst n v : R) * if a = b.rev then (↑(wallConst v b)⁻¹ : R) else 0 := by
    intro a b
    by_cases h : b = a.rev
    · subst h
      rw [if_pos rfl, if_pos (Fin.rev_rev a).symm, ← wallConst_mul_rev_eq_curlConst v a,
        Units.val_mul, mul_assoc, Units.mul_inv, mul_one]
    · rw [if_neg h, if_neg (fun e : a = b.rev => h (by rw [e, Fin.rev_rev])), mul_zero]
  exact key a b

/-- The entries of the pairing of two strands. -/
theorem mat_pairTensor_gen {a a' b b' : Bool}
    (e : (⟨.gen a'⟩ : VectorCat R n v) ⊗ ⟨.gen a⟩ ⟶ 𝟙_ _)
    (e' : (⟨.gen b'⟩ : VectorCat R n v) ⊗ ⟨.gen b⟩ ⟶ 𝟙_ _) (p₁ p₂ q₁ q₂ : Fin n) :
    mat (pairTensor e e') ((p₁, p₂), (q₁, q₂)) PUnit.unit =
      ∑ c, ∑ d, crossWeight v b' a p₂ q₁ c d *
        (mat e (p₁, c) PUnit.unit * mat e' (d, q₂) PUnit.unit) := by
  show (((α_ (strandObj R n) (strandObj R n) (strandObj R n ⊗ strandObj R n)).hom ≫
    strandObj R n ◁ (α_ (strandObj R n) (strandObj R n) (strandObj R n)).inv ≫
    strandObj R n ◁ (pairMat (crossWeight v b' a) ▷ strandObj R n) ≫
    strandObj R n ◁ (α_ (strandObj R n) (strandObj R n) (strandObj R n)).hom ≫
    (α_ (strandObj R n) (strandObj R n) (strandObj R n ⊗ strandObj R n)).inv) ≫
      (mat e ▷ (strandObj R n ⊗ strandObj R n) ≫ 𝟙_ (RMat R) ◁ mat e') ≫
        (λ_ (𝟙_ (RMat R))).hom) ((p₁, p₂), (q₁, q₂)) PUnit.unit = _
  simp only [Category.assoc, ← whiskerLeft_comp_assoc]
  refine (RMat.associator_comp_apply _ _ _).trans ?_
  refine (RMat.whiskerLeft_comp_apply _ _ _ _ _).trans ?_
  have hin : ∀ x : (strandObj R n ⊗ (strandObj R n ⊗ strandObj R n)).ι,
      ((α_ (strandObj R n) (strandObj R n) (strandObj R n)).inv ≫
        pairMat (crossWeight v b' a) ▷ strandObj R n ≫ (α_ _ _ _).hom) (p₂, q₁, q₂) x =
        if q₂ = x.2.2 then crossWeight v b' a p₂ q₁ x.1 x.2.1 else 0 := fun x =>
    ((RMat.associator_inv_comp_apply _ _ _).trans (RMat.comp_associator_apply _ _ _)).trans
      (RMat.whiskerRight_apply _ _ _ _)
  have hout : ∀ x : (strandObj R n ⊗ (strandObj R n ⊗ strandObj R n)).ι,
      ((α_ (strandObj R n) (strandObj R n) (strandObj R n ⊗ strandObj R n)).inv ≫
        mat e ▷ (strandObj R n ⊗ strandObj R n) ≫ 𝟙_ (RMat R) ◁ mat e' ≫
          (λ_ (𝟙_ (RMat R))).hom) (p₁, x) PUnit.unit =
        mat e (p₁, x.1) PUnit.unit * mat e' x.2 PUnit.unit := fun x => by
    refine ((RMat.associator_inv_comp_apply _ _ _).trans
      (RMat.whiskerRight_comp_apply _ _ _ _ _)).trans ((RMat.sum_unitObj _).trans ?_)
    refine congrArg (mat e (p₁, x.1) PUnit.unit * ·) ?_
    refine (RMat.whiskerLeft_comp_apply _ _ _ _ _).trans ((RMat.sum_unitObj _).trans ?_)
    rw [RMat.leftUnitor_hom, RMat.perm, if_pos rfl, mul_one]
  refine (Finset.sum_congr rfl fun x _ => congrArg₂ (· * ·) (hin x) (hout x)).trans ?_
  refine (RMat.sum_tensorObj _).trans (Finset.sum_congr rfl fun c _ => ?_)
  refine (RMat.sum_tensorObj _).trans (Finset.sum_congr rfl fun d _ => ?_)
  rw [Finset.sum_eq_single q₂ (fun y _ hy => by simp [Ne.symm hy]) (by simp), if_pos rfl]

/-- A turn against the pairing of two strands is a multiple of a turn. -/
theorem sum_cupMat_pairing (v : Rˣ) (a b : Fin n) :
    ∑ c, ∑ d, (cupMat v PUnit.unit (c, d) : R) *
        ∑ e, ∑ g, rPos v b c e g * (capMat v (a, e) PUnit.unit * capMat v (g, d) PUnit.unit) =
      (curlConst n v : R) * capMat v (a, b) PUnit.unit := by
  have h : ∀ c, ∑ d, (cupMat v PUnit.unit (c, d) : R) *
        ∑ e, ∑ g, rPos v b c e g * (capMat v (a, e) PUnit.unit * capMat v (g, d) PUnit.unit) =
      rPos v b c a.rev c * (loopWeight v c : R) * ↑(wallConst v a.rev)⁻¹ := by
    intro c
    rw [Finset.sum_eq_single c.rev (fun d _ hd => by simp [cupMat, hd]) (by simp),
      Finset.sum_eq_single a.rev (fun e _ he => Finset.sum_eq_zero fun g _ => by
        simp [capMat, show a ≠ e.rev from fun q => he (by rw [q, Fin.rev_rev])]) (by simp),
      Finset.sum_eq_single c (fun g _ hg => by simp [capMat, hg]) (by simp)]
    simp only [cupMat, capMat, Fin.rev_rev, if_true, ← wallConst_div_rev, Units.val_mul]
    ring
  refine (Finset.sum_congr rfl fun c _ => h c).trans ?_
  rw [← Finset.sum_mul, sum_rPos_mul_loopWeight]
  simp only [capMat]
  by_cases hb : b = a.rev
  · subst hb
    simp
  · rw [if_neg hb, if_neg (fun q : a = b.rev => hb (by rw [q, Fin.rev_rev]))]
    simp

/-- A turn against the pairing of two strands from the right is a multiple of a turn. -/
theorem sum_cupMat_pairing_right (v : Rˣ) (a b : Fin n) :
    ∑ c, ∑ d, (cupMat v PUnit.unit (c, d) : R) *
        ∑ e, ∑ g, rPos v d a e g * (capMat v (c, e) PUnit.unit * capMat v (g, b) PUnit.unit) =
      (curlConst n v : R) * capMat v (a, b) PUnit.unit := by
  have h : ∀ c, ∑ d, (cupMat v PUnit.unit (c, d) : R) *
        ∑ e, ∑ g, rPos v d a e g * (capMat v (c, e) PUnit.unit * capMat v (g, b) PUnit.unit) =
      rPos v c.rev a c.rev b.rev * (loopWeight v c : R) * ↑(wallConst v b)⁻¹ := by
    intro c
    rw [Finset.sum_eq_single c.rev (fun d _ hd => by simp [cupMat, hd]) (by simp),
      Finset.sum_eq_single c.rev (fun e _ he => Finset.sum_eq_zero fun g _ => by
        simp [capMat, show c ≠ e.rev from fun q => he (by rw [q, Fin.rev_rev])]) (by simp),
      Finset.sum_eq_single b.rev (fun g _ hg => by simp [capMat, hg]) (by simp)]
    simp only [cupMat, capMat, Fin.rev_rev, if_true, ← wallConst_div_rev, Units.val_mul]
    ring
  refine (Finset.sum_congr rfl fun c _ => h c).trans ?_
  rw [← Finset.sum_mul, sum_rPos_rev_mul_loopWeight]
  simp only [capMat]
  by_cases hb : a = b.rev
  · subst hb
    simp
  · rw [if_neg hb, if_neg hb]
    simp

/-- A turn with its ends on the right is flippable. -/
theorem isFlippable_cup (x : Bool) :
    IsFlippable (u := .unit) (w := .tensor (.gen x) (.gen !x)) (cup (R := R) (n := n) v x) := by
  refine ⟨capFlip v x, GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_),
    GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_), ?_⟩
  · show (vectorBraiding (R := R) n v).val (Word.tensor (.gen x) (.gen !x)).flip ◁ cupMat v ≫
        mat (pairLeft v (.tensor (.gen x) (.gen !x))) =
      mat (capFlip v x) ▷ _ ≫ (λ_ (𝟙_ (RMat R))).hom
    ext ⟨⟨a, b⟩, ⟨⟩⟩ ⟨⟩
    refine (RMat.whiskerLeft_comp_apply _ _ _ _ _).trans (Eq.trans ?_
      (RMat.whiskerRight_comp_apply _ _ _ _ _).symm)
    refine (RMat.sum_tensorObj _).trans (Eq.trans ?_ (RMat.sum_unitObj _).symm)
    have hE : ∀ c d : Fin n,
        mat (pairLeft v (.tensor (.gen x) (.gen !x))) ((a, b), (c, d)) PUnit.unit =
          ∑ e : Fin n, ∑ g : Fin n, rPos v b c e g *
            (capMat v (a, e) PUnit.unit * capMat v (g, d) PUnit.unit : R) := fun c d => by
      refine (mat_pairTensor_gen (cap v x) (cap v (!x)) a b c d).trans ?_
      simp [crossWeight]
      rfl
    rw [mat_capFlip, RMat.leftUnitor_hom, RMat.perm, if_pos rfl, mul_one, RMat.smul_apply]
    exact (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      congrArg (cupMat v PUnit.unit (c, d) * ·) (hE c d)).trans (sum_cupMat_pairing v a b)
  · show (vectorBraiding (R := R) n v).val .unit ◁ mat (capFlip v x) ≫ (λ_ (𝟙_ (RMat R))).hom =
      cupMat v ▷ _ ≫ mat (pairRight v (.tensor (.gen x) (.gen !x)))
    ext ⟨⟨⟩, ⟨a, b⟩⟩ ⟨⟩
    refine (RMat.whiskerLeft_comp_apply _ _ _ _ _).trans (Eq.trans ?_
      (RMat.whiskerRight_comp_apply _ _ _ _ _).symm)
    refine (RMat.sum_unitObj _).trans (Eq.trans ?_ (RMat.sum_tensorObj _).symm)
    have hE : ∀ c d : Fin n,
        mat (pairRight v (.tensor (.gen x) (.gen !x))) ((c, d), (a, b)) PUnit.unit =
          ∑ e : Fin n, ∑ g : Fin n, rPos v d a e g *
            (capMat v (c, e) PUnit.unit * capMat v (g, b) PUnit.unit : R) := fun c d => by
      refine (mat_pairTensor_gen (pairRight v (.gen x)) (pairRight v (.gen !x)) c d a b).trans ?_
      simp [crossWeight, mat_pairRight_gen]
    rw [mat_capFlip, RMat.leftUnitor_hom, RMat.perm, if_pos rfl, mul_one, RMat.smul_apply]
    exact ((Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      congrArg (cupMat v PUnit.unit (c, d) * ·) (hE c d)).trans
        (sum_cupMat_pairing_right v a b)).symm
  · exact (mat_capFlip x).trans (flipMat_cupMat x).symm

variable (v) in
/-- The turn with its ends on the left, in the opposite directions: a multiple of a turn with its
ends on the right. -/
def cupFlip (x : Bool) :
    (⟨.unit⟩ : VectorCat R n v) ⟶ ⟨.tensor (.gen !!x) (.gen !x)⟩ :=
  match x with
  | false => (↑(curlConst n v)⁻¹ : R) • cup v false
  | true => (↑(curlConst n v)⁻¹ : R) • cup v true

/-- The matrix of the opposite turn. -/
theorem mat_cupFlip (x : Bool) :
    mat (cupFlip (R := R) (n := n) v x) = (↑(curlConst n v)⁻¹ : R) • cupMat v := by
  cases x <;> rfl

/-- A multiple of `cupMat` is the transpose of `capMat`. -/
theorem flipMat_capMat (x : Bool) :
    flipMat (v := v) (u := .tensor (.gen !x) (.gen x)) (w := .unit)
        (capMat (R := R) (n := n) v) = (↑(curlConst n v)⁻¹ : R) • cupMat v := by
  refine RMat.hom_ext fun p q => ?_
  have h := congrFun (congrFun (flipMat_cupMat (R := R) (n := n) (v := v) x) q) p
  refine (Eq.trans ?_ (congrArg ((↑(curlConst n v)⁻¹ : R) * ·) h.symm))
  exact (Units.inv_mul_cancel_left (curlConst n v) _).symm

/-- A turn with its ends on the left is flippable. -/
theorem isFlippable_cap (x : Bool) :
    IsFlippable (u := .tensor (.gen !x) (.gen x)) (w := .unit)
      (cap (R := R) (n := n) v x) := by
  have hinv : ∀ r : R, (↑(curlConst n v)⁻¹ : R) * ((curlConst n v : R) * r) = r := fun r =>
    Units.inv_mul_cancel_left _ r
  refine ⟨cupFlip v x, GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_),
    GenBraiding.RibObj.hom_ext (GenBraiding.NatObj.hom_ext ?_),
    (mat_cupFlip x).trans (flipMat_capMat x).symm⟩
  · show (vectorBraiding (R := R) n v).val .unit ◁ capMat v ≫ (λ_ (𝟙_ (RMat R))).hom =
      mat (cupFlip v x) ▷ _ ≫ mat (pairLeft v (.tensor (.gen !x) (.gen x)))
    ext ⟨⟨⟩, ⟨a, b⟩⟩ ⟨⟩
    refine (RMat.whiskerLeft_comp_apply _ _ _ _ _).trans (Eq.trans ?_
      (RMat.whiskerRight_comp_apply _ _ _ _ _).symm)
    refine (RMat.sum_unitObj _).trans (Eq.trans ?_ (RMat.sum_tensorObj _).symm)
    have hE : ∀ c d : Fin n,
        mat (pairLeft v (.tensor (.gen !x) (.gen x))) ((c, d), (a, b)) PUnit.unit =
          ∑ e : Fin n, ∑ g : Fin n, rPos v d a e g *
            (capMat v (c, e) PUnit.unit * capMat v (g, b) PUnit.unit : R) := fun c d => by
      refine (mat_pairTensor_gen (cap v (!x)) (cap v x) c d a b).trans ?_
      simp [crossWeight]
      rfl
    rw [mat_cupFlip, RMat.leftUnitor_hom, RMat.perm, if_pos rfl, mul_one]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      congrArg (((↑(curlConst n v)⁻¹ : R) * cupMat v PUnit.unit (c, d)) * ·) (hE c d)).symm
    have h := sum_cupMat_pairing_right (R := R) v a b
    calc _ = (↑(curlConst n v)⁻¹ : R) * ((curlConst n v : R) * capMat v (a, b) PUnit.unit) :=
          (hinv _).symm
      _ = _ := by
          rw [← h, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
  · show (vectorBraiding (R := R) n v).val (Word.tensor (.gen !x) (.gen x)) ◁
        mat (cupFlip v x) ≫ mat (pairRight v (.tensor (.gen !x) (.gen x))) =
      capMat v ▷ _ ≫ (λ_ (𝟙_ (RMat R))).hom
    ext ⟨⟨a, b⟩, ⟨⟩⟩ ⟨⟩
    refine (RMat.whiskerLeft_comp_apply _ _ _ _ _).trans (Eq.trans ?_
      (RMat.whiskerRight_comp_apply _ _ _ _ _).symm)
    refine (RMat.sum_tensorObj _).trans (Eq.trans ?_ (RMat.sum_unitObj _).symm)
    have hE : ∀ c d : Fin n,
        mat (pairRight v (.tensor (.gen !x) (.gen x))) ((a, b), (c, d)) PUnit.unit =
          ∑ e : Fin n, ∑ g : Fin n, rPos v b c e g *
            (capMat v (a, e) PUnit.unit * capMat v (g, d) PUnit.unit : R) := fun c d => by
      refine (mat_pairTensor_gen (pairRight v (.gen !x)) (pairRight v (.gen x)) a b c d).trans ?_
      simp [crossWeight, mat_pairRight_gen]
    rw [mat_cupFlip, RMat.leftUnitor_hom, RMat.perm, if_pos rfl, mul_one]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
      congrArg (((↑(curlConst n v)⁻¹ : R) * cupMat v PUnit.unit (c, d)) * ·) (hE c d)).trans ?_
    have h := sum_cupMat_pairing (R := R) v a b
    calc _ = (↑(curlConst n v)⁻¹ : R) * ∑ c : Fin n, ∑ d : Fin n, (cupMat v PUnit.unit (c, d) : R) *
          ∑ e : Fin n, ∑ g : Fin n, rPos v b c e g *
            (capMat v (a, e) PUnit.unit * capMat v (g, d) PUnit.unit) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => mul_assoc _ _ _
      _ = capMat v (a, b) PUnit.unit := by rw [h]; exact hinv _

end VectorCat

end SLnSkein

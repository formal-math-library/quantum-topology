/-
The algebras of endomorphisms in a category of strands, with endomorphisms of some of the strands.
-/
import Canon.Lemmas.WebCategory.Strand
import Mathlib.Algebra.Algebra.Hom
import Mathlib.LinearAlgebra.BilinearMap

/-!
# Endomorphism algebras of a category of strands

* `LinearStrandCat.End`: the algebra of the endomorphisms of `m` strands.
* `LinearStrandCat.padRight`, `LinearStrandCat.padLeft`: endomorphisms with identity strands beside them.
* `LinearStrandCat.pad`: an endomorphism of `a` adjacent strands among `m`.
-/

universe u v

namespace LinearStrandCat

variable {k : Type u} [CommRing k] (S : LinearStrandCat.{u, v} k)

/-- The endomorphisms of `m` strands. -/
abbrev End (m : ℕ) : Type v := S.Hom m m

variable {S}

instance (m : ℕ) : Mul (S.End m) := ⟨fun g f => S.comp g f⟩

instance (m : ℕ) : One (S.End m) := ⟨S.one m⟩

/-- The product of endomorphisms is their composite. -/
theorem End.mul_def {m : ℕ} (g f : S.End m) : g * f = S.comp g f := rfl

/-- The unit is the identity. -/
theorem End.one_def (m : ℕ) : (1 : S.End m) = S.one m := rfl

instance (m : ℕ) : Ring (S.End m) :=
  { (inferInstance : AddCommGroup (S.End m)), (inferInstance : Mul (S.End m)),
      (inferInstance : One (S.End m)) with
    mul_assoc := fun h g f => S.comp_assoc h g f
    one_mul := fun f => S.one_comp f
    mul_one := fun f => S.comp_one f
    left_distrib := fun f g h => (S.comp f).map_add g h
    right_distrib := fun f g h => by
      show S.comp (f + g) h = S.comp f h + S.comp g h
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun f => by
      show S.comp 0 f = 0
      rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun f => (S.comp f).map_zero }

instance (m : ℕ) : Algebra k (S.End m) :=
  Algebra.ofModule
    (fun r f g => by
      show S.comp (r • f) g = r • S.comp f g
      rw [map_smul, LinearMap.smul_apply])
    (fun r f g => (S.comp f).map_smul r g)

variable (S)

/-- Tensor products of heterogeneously equal morphisms. -/
theorem tens_heq {a b c d a' b' c' d' : ℕ} (ha : a = a') (hb : b = b') (hc : c = c') (hd : d = d')
    {f : S.Hom a b} {g : S.Hom c d} {f' : S.Hom a' b'} {g' : S.Hom c' d'}
    (hf : HEq f f') (hg : HEq g g') : HEq (S.tens f g) (S.tens f' g') := by
  subst ha hb hc hd
  cases eq_of_heq hf
  cases eq_of_heq hg
  rfl

/-- Identities of equal objects. -/
theorem one_heq {a b : ℕ} (h : a = b) : HEq (S.one a) (S.one b) := by
  subst h; rfl

/-- Endomorphisms with identity strands on the right. -/
def padRight (a r : ℕ) : S.End a →ₐ[k] S.End (a + r) :=
  AlgHom.ofLinearMap (((S.tens (a := a) (b := a) (c := r) (d := r)).flip (S.one r)) :
      S.End a →ₗ[k] S.End (a + r))
    (S.tens_one a r)
    fun g f => by
      show S.tens (S.comp g f) (S.one r) = S.comp (S.tens g (S.one r)) (S.tens f (S.one r))
      rw [← S.comp_tens, S.comp_one]

/-- The value of `padRight`. -/
theorem padRight_apply {a r : ℕ} (f : S.End a) : S.padRight a r f = S.tens f (S.one r) := rfl

/-- Endomorphisms with identity strands on the left. -/
def padLeft (p a : ℕ) : S.End a →ₐ[k] S.End (p + a) :=
  AlgHom.ofLinearMap (S.tens (S.one p) : S.End a →ₗ[k] S.End (p + a))
    (S.tens_one p a)
    fun g f => by
      show S.tens (S.one p) (S.comp g f) = S.comp (S.tens (S.one p) g) (S.tens (S.one p) f)
      rw [← S.comp_tens, S.comp_one]

/-- The value of `padLeft`. -/
theorem padLeft_apply {p a : ℕ} (f : S.End a) : S.padLeft p a f = S.tens (S.one p) f := rfl

/-- Endomorphisms moved to an equal object. -/
def endCongr {a b : ℕ} (h : a = b) : S.End a →ₐ[k] S.End b :=
  h ▸ AlgHom.id k _

/-- A moved endomorphism is heterogeneously equal to itself. -/
theorem endCongr_heq {a b : ℕ} (h : a = b) (f : S.End a) : HEq (S.endCongr h f) f := by
  subst h; rfl

/-- An endomorphism of the strands `p, …, p + a - 1` as an endomorphism of `m` strands. -/
def pad (m p : ℕ) {a : ℕ} (h : p + a ≤ m) : S.End a →ₐ[k] S.End m :=
  (S.endCongr (Nat.add_sub_cancel' h)).comp
    ((S.padRight (p + a) (m - (p + a))).comp (S.padLeft p a))

/-- The value of `pad`, up to a move. -/
theorem pad_heq (m p : ℕ) {a : ℕ} (h : p + a ≤ m) (f : S.End a) :
    HEq (S.pad m p h f) (S.tens (S.tens (S.one p) f) (S.one (m - (p + a)))) :=
  S.endCongr_heq _ _

/-- An endomorphism of the first strands of a block, in the block. -/
theorem pad_padRight {m p a r : ℕ} (h : p + (a + r) ≤ m) (f : S.End a) :
    S.pad m p h (S.padRight a r f) = S.pad m p (by omega) f := by
  refine eq_of_heq ((S.pad_heq m p h _).trans (HEq.trans ?_ (S.pad_heq m p _ f).symm))
  rw [padRight_apply]
  refine HEq.trans (b := S.tens (S.tens (S.one p) f) (S.tens (S.one r)
    (S.one (m - (p + (a + r)))))) ?_ ?_
  · refine HEq.trans ?_ (S.tens_assoc _ _ _)
    exact S.tens_heq (by omega) (by omega) rfl rfl (S.tens_assoc _ _ _).symm HEq.rfl
  · rw [S.tens_one]
    exact S.tens_heq rfl rfl (by omega) (by omega) HEq.rfl (S.one_heq (by omega))

/-- An endomorphism of the last strands of a block, in the block. -/
theorem pad_padLeft {m p a r : ℕ} (h : p + (r + a) ≤ m) (f : S.End a) :
    S.pad m p h (S.padLeft r a f) = S.pad m (p + r) (by omega) f := by
  refine eq_of_heq ((S.pad_heq m p h _).trans (HEq.trans ?_ (S.pad_heq m (p + r) _ f).symm))
  rw [padLeft_apply, ← S.tens_one p r]
  exact S.tens_heq (by omega) (by omega) (by omega) (by omega) (S.tens_assoc _ _ _).symm
    (S.one_heq (by omega))

/-- Equal positions give the same endomorphism. -/
theorem pad_congr {m p p' a : ℕ} (e : p = p') (h : p + a ≤ m) (f : S.End a) :
    S.pad m p h f = S.pad m p' (by omega) f := by
  subst e; rfl

/-- Endomorphisms of disjoint blocks commute. -/
theorem commute_pad {m p a p' a' : ℕ} (hpa : p + a ≤ p') (h' : p' + a' ≤ m)
    (f : S.End a) (g : S.End a') :
    Commute (S.pad m p (by omega) f) (S.pad m p' h' g) := by
  obtain ⟨c, rfl⟩ := Nat.le.dest hpa
  have hc : Commute (S.padRight (a + c) a' (S.padRight a c f)) (S.padLeft (a + c) a' g) := by
    show S.comp _ _ = S.comp _ _
    rw [S.padRight_apply, S.padLeft_apply, ← S.comp_tens, S.comp_one, S.one_comp, ← S.comp_tens,
      S.comp_one, S.one_comp]
  have h := hc.map (S.pad m p (show p + (a + c + a') ≤ m by omega))
  rwa [S.pad_padRight, S.pad_padRight, S.pad_padLeft,
    S.pad_congr (show p + (a + c) = p + a + c by omega)] at h

/-- An endomorphism of some of the first strands, beside identity strands on the right. -/
theorem padRight_pad {m r p a : ℕ} (h : p + a ≤ m) (f : S.End a) :
    S.padRight m r (S.pad m p h f) = S.pad (m + r) p (by omega) f := by
  refine eq_of_heq (HEq.trans ?_ (S.pad_heq (m + r) p _ f).symm)
  rw [padRight_apply]
  refine HEq.trans (S.tens_heq (by omega) (by omega) rfl rfl (S.pad_heq m p h f) HEq.rfl) ?_
  refine HEq.trans (S.tens_assoc _ _ _) ?_
  rw [S.tens_one]
  exact S.tens_heq rfl rfl (by omega) (by omega) HEq.rfl (S.one_heq (by omega))

/-- An endomorphism of some of the last strands, beside identity strands on the left. -/
theorem padLeft_pad {l m p a : ℕ} (h : p + a ≤ m) (f : S.End a) :
    S.padLeft l m (S.pad m p h f) = S.pad (l + m) (l + p) (by omega) f := by
  refine eq_of_heq (HEq.trans ?_ (S.pad_heq (l + m) (l + p) _ f).symm)
  rw [padLeft_apply, ← S.tens_one l p]
  refine HEq.trans (S.tens_heq rfl rfl (by omega) (by omega) HEq.rfl (S.pad_heq m p h f)) ?_
  refine HEq.trans (S.tens_assoc _ _ _).symm ?_
  exact S.tens_heq (by omega) (by omega) (by omega) (by omega) (S.tens_assoc _ _ _).symm
    (S.one_heq (by omega))

end LinearStrandCat

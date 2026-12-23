import Canon.Other.Proofs.DiagramAlgebra.TwoKacMoody
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Actions of the generators of a 2-Kac–Moody algebra on a category

An action assigns a linear endofunctor to each signed colour and natural transformations to the
dots, crossings, units and counits. From these we form the comparison maps `σ` and say what it
means to invert them; inverses are natural.

## Main statements

* `Canon.TwoKacMoody.Action.IsInverse.crossInv_natural`, `cupInv_natural`, `capInv_natural`:
  inverses of comparisons commute with morphisms.
-/

noncomputable section

open CategoryTheory

namespace Canon.TwoKacMoody

open SignedIndex

universe u v w z

variable (k : Type z) [CommRing k] (C : Type v) [Category.{w} C] [Preadditive C] [Linear k C]
  (I : Type u)

/-- The data of an action: endofunctors for the signed colours, dots and crossings of upward
strands, units and counits. -/
structure Action where
  /-- The functor of a signed colour. -/
  G : SignedIndex I → C ⥤ C
  additive : ∀ s, (G s).Additive
  linear : ∀ s, (G s).Linear k
  /-- The dot. -/
  dot : ∀ i, G (pos i) ⟶ G (pos i)
  /-- The crossing from `E i E j` to `E j E i`. -/
  cross : ∀ i j, G (pos j) ⋙ G (pos i) ⟶ G (pos i) ⋙ G (pos j)
  /-- The unit. -/
  unit : ∀ i, 𝟭 C ⟶ G (pos i) ⋙ G (neg i)
  /-- The counit. -/
  counit : ∀ i, G (neg i) ⋙ G (pos i) ⟶ 𝟭 C

namespace Action

variable {k C I} (A : Action k C I)

instance (s : SignedIndex I) : (A.G s).Additive := A.additive s

instance (s : SignedIndex I) : (A.G s).Linear k := A.linear s

/-- The object reached from `M` along a path, the last entry acting first. -/
def pathObj : SignedSequence I → C → C
  | [], M => M
  | s :: w, M => (A.G s).obj (pathObj w M)

/-- The action of a path on morphisms. -/
def pathMap : ∀ (w : SignedSequence I) {M N : C}, (M ⟶ N) → (A.pathObj w M ⟶ A.pathObj w N)
  | [], _, _, f => f
  | s :: w, _, _, f => (A.G s).map (pathMap w f)

@[simp] lemma pathObj_nil (M : C) : A.pathObj [] M = M := rfl

@[simp] lemma pathObj_cons (s : SignedIndex I) (w : SignedSequence I) (M : C) :
    A.pathObj (s :: w) M = (A.G s).obj (A.pathObj w M) := rfl

@[simp] lemma pathMap_nil {M N : C} (f : M ⟶ N) : A.pathMap [] f = f := rfl

@[simp] lemma pathMap_cons (s : SignedIndex I) (w : SignedSequence I) {M N : C} (f : M ⟶ N) :
    A.pathMap (s :: w) f = (A.G s).map (A.pathMap w f) := rfl

lemma pathObj_append (u v : SignedSequence I) (M : C) :
    A.pathObj (u ++ v) M = A.pathObj u (A.pathObj v M) := by
  induction u with
  | nil => rfl
  | cons s u ih => simp [ih]

@[simp] lemma pathMap_id (w : SignedSequence I) (M : C) : A.pathMap w (𝟙 M) = 𝟙 _ := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]

@[simp] lemma pathMap_comp (w : SignedSequence I) {L M N : C} (f : L ⟶ M) (g : M ⟶ N) :
    A.pathMap w (f ≫ g) = A.pathMap w f ≫ A.pathMap w g := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]

@[simp] lemma pathMap_add (w : SignedSequence I) {M N : C} (f g : M ⟶ N) :
    A.pathMap w (f + g) = A.pathMap w f + A.pathMap w g := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]; rfl

@[simp] lemma pathMap_smul (w : SignedSequence I) {M N : C} (r : k) (f : M ⟶ N) :
    A.pathMap w (r • f) = r • A.pathMap w f := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih, Functor.map_smul]; rfl

@[simp] lemma pathMap_zero (w : SignedSequence I) (M N : C) :
    A.pathMap w (0 : M ⟶ N) = 0 := by
  induction w with
  | nil => rfl
  | cons s w ih => simp [ih]; rfl

lemma pathMap_eqToHom (w : SignedSequence I) {M N : C} (h : M = N) :
    A.pathMap w (eqToHom h) = eqToHom (congrArg (A.pathObj w) h) := by
  subst h
  simp

lemma pathMap_append (u v : SignedSequence I) {M N : C} (f : M ⟶ N) :
    A.pathMap (u ++ v) f = eqToHom (A.pathObj_append u v M) ≫ A.pathMap u (A.pathMap v f) ≫
      eqToHom (A.pathObj_append u v N).symm := by
  induction u with
  | nil => simp; exact (Category.id_comp _).symm
  | cons s u ih =>
    simp [ih, eqToHom_map]

/-- The crossing at an object. -/
abbrev crossApp (i j : I) (M : C) :
    (A.G (pos i)).obj ((A.G (pos j)).obj M) ⟶ (A.G (pos j)).obj ((A.G (pos i)).obj M) :=
  (A.cross i j).app M

/-- The unit at an object. -/
abbrev unitApp (i : I) (M : C) : M ⟶ (A.G (neg i)).obj ((A.G (pos i)).obj M) :=
  (A.unit i).app M

/-- The counit at an object. -/
abbrev counitApp (i : I) (M : C) : (A.G (pos i)).obj ((A.G (neg i)).obj M) ⟶ M :=
  (A.counit i).app M

/-- The crossing commutes with morphisms. -/
@[reassoc]
lemma crossApp_naturality (i j : I) {M N : C} (f : M ⟶ N) :
    (A.G (pos i)).map ((A.G (pos j)).map f) ≫ A.crossApp i j N =
      A.crossApp i j M ≫ (A.G (pos j)).map ((A.G (pos i)).map f) :=
  (A.cross i j).naturality f

/-- The unit commutes with morphisms. -/
@[reassoc]
lemma unitApp_naturality (i : I) {M N : C} (f : M ⟶ N) :
    f ≫ A.unitApp i N = A.unitApp i M ≫ (A.G (neg i)).map ((A.G (pos i)).map f) :=
  (A.unit i).naturality f

/-- The counit commutes with morphisms. -/
@[reassoc]
lemma counitApp_naturality (i : I) {M N : C} (f : M ⟶ N) :
    (A.G (pos i)).map ((A.G (neg i)).map f) ≫ A.counitApp i N = A.counitApp i M ≫ f :=
  (A.counit i).naturality f

/-- The dot with a power. -/
def dotPow (i : I) : ℕ → (A.G (pos i) ⟶ A.G (pos i))
  | 0 => 𝟙 _
  | m + 1 => dotPow i m ≫ A.dot i

lemma dotPow_zero (i : I) : A.dotPow i 0 = 𝟙 _ := rfl

lemma dotPow_succ (i : I) (m : ℕ) : A.dotPow i (m + 1) = A.dotPow i m ≫ A.dot i := rfl

lemma dotPow_succ_app (i : I) (m : ℕ) (M : C) :
    (A.dotPow i (m + 1)).app M = (A.dotPow i m).app M ≫ (A.dot i).app M := rfl

/-- The comparison `σ` from `E i F j` to `F j E i`. -/
def sigma (i j : I) (M : C) :
    (A.G (pos i)).obj ((A.G (neg j)).obj M) ⟶ (A.G (neg j)).obj ((A.G (pos i)).obj M) :=
  A.unitApp j ((A.G (pos i)).obj ((A.G (neg j)).obj M)) ≫
    (A.G (neg j)).map (A.crossApp j i ((A.G (neg j)).obj M)) ≫
      (A.G (neg j)).map ((A.G (pos i)).map (A.counitApp j M))

@[reassoc]
lemma sigma_naturality (i j : I) {M N : C} (f : M ⟶ N) :
    (A.G (pos i)).map ((A.G (neg j)).map f) ≫ A.sigma i j N =
      A.sigma i j M ≫ (A.G (neg j)).map ((A.G (pos i)).map f) := by
  simp only [sigma, Category.assoc]
  rw [unitApp_naturality_assoc]
  simp only [← Functor.map_comp]
  rw [crossApp_naturality_assoc, ← Functor.map_comp, counitApp_naturality]

/-- The counit preceded by dots. -/
def dottedCounit (i : I) (m : ℕ) (M : C) :
    (A.G (pos i)).obj ((A.G (neg i)).obj M) ⟶ M :=
  (A.dotPow i m).app ((A.G (neg i)).obj M) ≫ A.counitApp i M

/-- The unit followed by dots. -/
def dottedUnit (i : I) (m : ℕ) (M : C) : M ⟶ (A.G (neg i)).obj ((A.G (pos i)).obj M) :=
  A.unitApp i M ≫ (A.G (neg i)).map ((A.dotPow i m).app M)

@[reassoc]
lemma dottedCounit_naturality (i : I) (m : ℕ) {M N : C} (f : M ⟶ N) :
    (A.G (pos i)).map ((A.G (neg i)).map f) ≫ A.dottedCounit i m N =
      A.dottedCounit i m M ≫ f := by
  simp only [dottedCounit, Category.assoc]
  rw [(A.dotPow i m).naturality_assoc, counitApp_naturality]

@[reassoc]
lemma dottedUnit_naturality (i : I) (m : ℕ) {M N : C} (f : M ⟶ N) :
    A.dottedUnit i m M ≫ (A.G (neg i)).map ((A.G (pos i)).map f) =
      f ≫ A.dottedUnit i m N := by
  simp only [dottedUnit, Category.assoc]
  rw [unitApp_naturality_assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (congrArg _ ((A.dotPow i m).naturality f).symm)

/-- The entries of an inverse of the comparison of index `n` at `M`. -/
structure Entries (i : I) (M : C) where
  /-- The entry from `F E` to `E F`. -/
  crossInv : (A.G (neg i)).obj ((A.G (pos i)).obj M) ⟶ (A.G (pos i)).obj ((A.G (neg i)).obj M)
  /-- The entries from `1` to `E F`. -/
  cupInv : ℕ → (M ⟶ (A.G (pos i)).obj ((A.G (neg i)).obj M))
  /-- The entries from `F E` to `1`. -/
  capInv : ℕ → ((A.G (neg i)).obj ((A.G (pos i)).obj M) ⟶ M)

variable {A}

/-- The entries invert the comparison of index `n`. -/
structure IsInverse (n : ℤ) {i : I} {M : C} (e : A.Entries i M) : Prop where
  hom_inv : A.sigma i i M ≫ e.crossInv +
    ∑ m ∈ Finset.range n.toNat, A.dottedCounit i m M ≫ e.cupInv m = 𝟙 _
  inv_hom : e.crossInv ≫ A.sigma i i M +
    ∑ m ∈ Finset.range (-n).toNat, e.capInv m ≫ A.dottedUnit i m M = 𝟙 _
  crossInv_counit : ∀ m : ℕ, (m : ℤ) < n → e.crossInv ≫ A.dottedCounit i m M = 0
  cupInv_sigma : ∀ m : ℕ, (m : ℤ) < n → e.cupInv m ≫ A.sigma i i M = 0
  cupInv_counit : ∀ m l : ℕ, (m : ℤ) < n → (l : ℤ) < n →
    e.cupInv m ≫ A.dottedCounit i l M = if m = l then 𝟙 _ else 0
  unit_crossInv : ∀ m : ℕ, (m : ℤ) < -n → A.dottedUnit i m M ≫ e.crossInv = 0
  sigma_capInv : ∀ m : ℕ, (m : ℤ) < -n → A.sigma i i M ≫ e.capInv m = 0
  unit_capInv : ∀ m l : ℕ, (m : ℤ) < -n → (l : ℤ) < -n →
    A.dottedUnit i m M ≫ e.capInv l = if m = l then 𝟙 _ else 0
  cupInv_outside : ∀ m : ℕ, n ≤ m → e.cupInv m = 0
  capInv_outside : ∀ m : ℕ, -n ≤ m → e.capInv m = 0

namespace IsInverse

variable {n : ℤ} {i : I} {M N : C} {e : A.Entries i M} {e' : A.Entries i N}
  (h : IsInverse n e) (h' : IsInverse n e') (f : M ⟶ N)

include h h'

lemma crossInv_natural : (A.G (neg i)).map ((A.G (pos i)).map f) ≫ e'.crossInv =
    e.crossInv ≫ (A.G (pos i)).map ((A.G (neg i)).map f) := by
  conv_rhs => rw [← Category.comp_id ((A.G (pos i)).map ((A.G (neg i)).map f)), ← h'.hom_inv]
  conv_lhs => rw [← Category.id_comp ((A.G (neg i)).map ((A.G (pos i)).map f)), ← h.inv_hom]
  simp only [Preadditive.comp_add, Preadditive.add_comp, Preadditive.comp_sum,
    Preadditive.sum_comp, Category.assoc, sigma_naturality_assoc,
    dottedCounit_naturality_assoc, dottedUnit_naturality_assoc]
  refine congrArg₂ (· + ·) rfl ((Finset.sum_eq_zero fun m hm => ?_).trans
    (Finset.sum_eq_zero fun m hm => ?_).symm)
  · rw [h'.unit_crossInv m (by have := Finset.mem_range.1 hm; omega)]
    simp
  · rw [reassoc_of% h.crossInv_counit m (by have := Finset.mem_range.1 hm; omega)]
    simp

lemma cupInv_natural (m : ℕ) :
    f ≫ e'.cupInv m = e.cupInv m ≫ (A.G (pos i)).map ((A.G (neg i)).map f) := by
  rcases lt_or_ge (m : ℤ) n with hm | hm
  · conv_rhs => rw [← Category.comp_id ((A.G (pos i)).map ((A.G (neg i)).map f)), ← h'.hom_inv]
    simp only [Preadditive.comp_add, Preadditive.comp_sum, sigma_naturality_assoc,
      dottedCounit_naturality_assoc, reassoc_of% h.cupInv_sigma m hm, Limits.zero_comp, zero_add]
    rw [Finset.sum_eq_single m]
    · simp [reassoc_of% h.cupInv_counit m m hm hm]
    · intro l hl hne
      rw [reassoc_of% h.cupInv_counit m l hm (by have := Finset.mem_range.1 hl; omega),
        if_neg (Ne.symm hne)]
      simp
    · intro hm'
      exact absurd (Finset.mem_range.2 (by omega)) hm'
  · rw [h.cupInv_outside m hm, h'.cupInv_outside m hm]
    simp

lemma capInv_natural (m : ℕ) :
    (A.G (neg i)).map ((A.G (pos i)).map f) ≫ e'.capInv m = e.capInv m ≫ f := by
  rcases lt_or_ge (m : ℤ) (-n) with hm | hm
  · conv_lhs => rw [← Category.id_comp ((A.G (neg i)).map ((A.G (pos i)).map f)), ← h.inv_hom]
    simp only [Preadditive.add_comp, Preadditive.sum_comp, Category.assoc,
      ← sigma_naturality_assoc, dottedUnit_naturality_assoc, h'.sigma_capInv m hm,
      Limits.comp_zero, zero_add]
    rw [Finset.sum_eq_single m]
    · simp [h'.unit_capInv m m hm hm]
    · intro l hl hne
      rw [h'.unit_capInv l m (by have := Finset.mem_range.1 hl; omega) hm, if_neg hne]
      simp
    · intro hm'
      exact absurd (Finset.mem_range.2 (by omega)) hm'
  · rw [h.capInv_outside m hm, h'.capInv_outside m hm]
    simp

end IsInverse

end Action

end Canon.TwoKacMoody

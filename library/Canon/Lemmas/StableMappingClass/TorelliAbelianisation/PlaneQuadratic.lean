/-
Additive functions of symplectic planes with values in a group of exponent two.
-/
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Abel

/-!
# Additive functions of symplectic planes

Let `ω` be an alternating integral form and `X a b` an element of an abelian group of exponent two
for each pair with `ω a b = 1`, depending on the plane of the pair only and such that two
splittings of a sum of two orthogonal planes into orthogonal planes have the same total.  In
three or more planes such a function behaves like the quadratic monomial `ā b̄` in Johnson's
Boolean polynomials: the derived function `pairValue` of an orthogonal pair is symmetric and
additive up to the term `linearValue`, and that one is additive up to a constant.
-/

noncomputable section

namespace StableMappingClass.TorelliAbelianisation

variable {H V : Type*} [AddCommGroup H] [Module ℤ H] [AddCommGroup V]
  {ω : LinearMap.BilinForm ℤ H} {X : H → H → V}

/-- The laws of an additive function of symplectic planes: exponent two, dependence on the plane
only, and equal totals for two splittings of a sum of two orthogonal planes. -/
structure PlaneLaw (ω : LinearMap.BilinForm ℤ H) (X : H → H → V) : Prop where
  isAlt : ω.IsAlt
  add_self : ∀ v : V, v + v = 0
  shear : ∀ a b, ω a b = 1 → X a (b + a) = X a b
  rotate : ∀ a b, ω a b = 1 → X b (-a) = X a b
  split : ∀ a b c d, ω a b = 1 → ω c d = 1 → ω a c = 0 → ω a d = 0 → ω b c = 0 → ω b d = 0 →
    X a b + X c d = X a (b + c) + X c (d + a)

/-- Three pairwise orthogonal symplectic pairs. -/
structure SixFrame (ω : LinearMap.BilinForm ℤ H) (a b c d p q : H) : Prop where
  ab : ω a b = 1
  cd : ω c d = 1
  pq : ω p q = 1
  ac : ω a c = 0
  ad : ω a d = 0
  bc : ω b c = 0
  bd : ω b d = 0
  ap : ω a p = 0
  aq : ω a q = 0
  bp : ω b p = 0
  bq : ω b q = 0
  cp : ω c p = 0
  cq : ω c q = 0
  dp : ω d p = 0
  dq : ω d q = 0

/-- The orthogonal pair `a`, `c` starts two of three pairwise orthogonal symplectic pairs. -/
def IsFramePair (ω : LinearMap.BilinForm ℤ H) (a c : H) : Prop :=
  ∃ b d p q, SixFrame ω a b c d p q

open Classical in
/-- The value of an orthogonal pair: `X a (b + c) + X a b` for some `b` dual to `a` and
orthogonal to `c`. -/
def pairValue (ω : LinearMap.BilinForm ℤ H) (X : H → H → V) (a c : H) : V :=
  if h : ∃ b, ω a b = 1 ∧ ω b c = 0 then X a (h.choose + c) + X a h.choose else 0

/-- The failure of additivity of `pairValue a` on the symplectic pair `c`, `d`. -/
def linearValue (ω : LinearMap.BilinForm ℤ H) (X : H → H → V) (a c d : H) : V :=
  pairValue ω X a (c + d) + pairValue ω X a c + pairValue ω X a d

/-- The failure of additivity of `linearValue` on the symplectic pair `a`, `b`. -/
def constValue (ω : LinearMap.BilinForm ℤ H) (X : H → H → V) (a b c d : H) : V :=
  linearValue ω X (a + b) c d + linearValue ω X a c d + linearValue ω X b c d

namespace SixFrame

variable {a b c d p q : H}

/-- All the values of the form on the six vectors of a frame. -/
theorem values (F : SixFrame ω a b c d p q) (hω : ω.IsAlt) :
    (ω a b = 1 ∧ ω c d = 1 ∧ ω p q = 1 ∧ ω b a = -1 ∧ ω d c = -1 ∧ ω q p = -1) ∧
    (ω a c = 0 ∧ ω c a = 0 ∧ ω a d = 0 ∧ ω d a = 0 ∧ ω b c = 0 ∧ ω c b = 0) ∧
    (ω b d = 0 ∧ ω d b = 0 ∧ ω a p = 0 ∧ ω p a = 0 ∧ ω a q = 0 ∧ ω q a = 0) ∧
    (ω b p = 0 ∧ ω p b = 0 ∧ ω b q = 0 ∧ ω q b = 0 ∧ ω c p = 0 ∧ ω p c = 0) ∧
    (ω c q = 0 ∧ ω q c = 0 ∧ ω d p = 0 ∧ ω p d = 0 ∧ ω d q = 0 ∧ ω q d = 0) ∧
    (ω a a = 0 ∧ ω b b = 0 ∧ ω c c = 0 ∧ ω d d = 0 ∧ ω p p = 0 ∧ ω q q = 0) := by
  simp [← hω.neg_eq a b, ← hω.neg_eq c d, ← hω.neg_eq p q, ← hω.neg_eq a c, ← hω.neg_eq a d,
    ← hω.neg_eq b c, ← hω.neg_eq b d, ← hω.neg_eq a p, ← hω.neg_eq a q, ← hω.neg_eq b p,
    ← hω.neg_eq b q, ← hω.neg_eq c p, ← hω.neg_eq c q, ← hω.neg_eq d p, ← hω.neg_eq d q,
    hω.self_eq_zero, F.ab, F.cd, F.pq, F.ac, F.ad, F.bc, F.bd, F.ap, F.aq, F.bp, F.bq, F.cp,
    F.cq, F.dp, F.dq]

/-- Exchange of the first two pairs. -/
theorem swap (F : SixFrame ω a b c d p q) (hω : ω.IsAlt) : SixFrame ω c d a b p q := by
  constructor <;> simp [F.values hω]

/-- Cyclic permutation of the pairs. -/
theorem cycle (F : SixFrame ω a b c d p q) (hω : ω.IsAlt) : SixFrame ω c d p q a b := by
  constructor <;> simp [F.values hω]

/-- Quarter turn of the first pair. -/
theorem turn (F : SixFrame ω a b c d p q) (hω : ω.IsAlt) : SixFrame ω b (-a) c d p q := by
  constructor <;> simp [F.values hω]

/-- The first vectors of the first two pairs form a frame pair. -/
theorem framePair (F : SixFrame ω a b c d p q) : IsFramePair ω a c := ⟨b, d, p, q, F⟩

end SixFrame

namespace IsFramePair

variable {a c : H}

/-- A frame pair may be exchanged. -/
theorem symm (h : IsFramePair ω a c) (hω : ω.IsAlt) : IsFramePair ω c a := by
  obtain ⟨b, d, p, q, F⟩ := h
  exact (F.swap hω).framePair

/-- The second vector of a frame pair may be negated. -/
theorem neg_right (h : IsFramePair ω a c) (hω : ω.IsAlt) : IsFramePair ω a (-c) := by
  obtain ⟨b, d, p, q, F⟩ := h
  exact ⟨b, -d, p, q, by constructor <;> simp [F.values hω]⟩

/-- The first vector of a frame pair may be negated. -/
theorem neg_left (h : IsFramePair ω a c) (hω : ω.IsAlt) : IsFramePair ω (-a) c :=
  ((h.symm hω).neg_right hω).symm hω

end IsFramePair

namespace PlaneLaw

variable (hX : PlaneLaw ω X) {a b c d p q : H}

include hX

/-- In exponent two an element is its own negative. -/
theorem neg_eq (v : V) : -v = v := neg_eq_of_add_eq_zero_left (hX.add_self v)

/-- Equality in exponent two. -/
theorem eq_iff_add_eq_zero (v w : V) : v = w ↔ v + w = 0 := by
  rw [← sub_eq_zero, sub_eq_add_neg, hX.neg_eq]

/-- The displacement of a plane by an orthogonal vector is symmetric. -/
theorem displacement_comm (hab : ω a b = 1) (hcd : ω c d = 1) (hac : ω a c = 0) (had : ω a d = 0)
    (hbc : ω b c = 0) (hbd : ω b d = 0) :
    X a (b + c) + X a b = X c (d + a) + X c d := by
  have h := hX.split a b c d hab hcd hac had hbc hbd
  rw [hX.eq_iff_add_eq_zero] at h ⊢
  rw [← h]
  abel

/-- `pairValue` may be computed with any dual vector orthogonal to the second one. -/
theorem pairValue_eq (h : IsFramePair ω a c) {b' : H} (hab' : ω a b' = 1) (hb'c : ω b' c = 0) :
    pairValue ω X a c = X a (b' + c) + X a b' := by
  obtain ⟨b, d, p, q, F⟩ := h
  suffices key : ∀ u, ω a u = 1 → ω u c = 0 → X a (u + c) + X a u = X a (b + c) + X a b by
    have hex : ∃ u, ω a u = 1 ∧ ω u c = 0 := ⟨b', hab', hb'c⟩
    rw [pairValue, dif_pos hex, key _ hex.choose_spec.1 hex.choose_spec.2, key b' hab' hb'c]
  intro u hau huc
  have hua : ω u a = -1 := by rw [← hX.isAlt.neg_eq a u, hau]
  have hud : ω u d = -ω d u := (hX.isAlt.neg_eq d u).symm
  have v := F.values hX.isAlt
  set γ : ℤ := -ω d u with hγ
  have h1 : X a (u + c) + X a u = X c (d + γ • a + a) + X c (d + γ • a) := by
    apply hX.displacement_comm hau <;> simp [v, huc, hua, hud, hγ]
  have h2 : X a (b + γ • c + γ • q + c) + X a (b + γ • c + γ • q) =
      X c (d + γ • a + a) + X c (d + γ • a) := by
    apply hX.displacement_comm <;> simp [v]
  have h3 : X a (b + γ • c + γ • q + c) + X a (b + γ • c + γ • q) =
      X c (d + p + a) + X c (d + p) := by
    apply hX.displacement_comm <;> simp [v]
  have h4 : X a (b + c) + X a b = X c (d + p + a) + X c (d + p) := by
    apply hX.displacement_comm <;> simp [v]
  rw [h1, ← h2, h3, ← h4]

/-- `pairValue` is symmetric. -/
theorem pairValue_comm (h : IsFramePair ω a c) : pairValue ω X a c = pairValue ω X c a := by
  obtain ⟨b, d, p, q, F⟩ := h
  have v := F.values hX.isAlt
  rw [hX.pairValue_eq F.framePair F.ab F.bc,
    hX.pairValue_eq (F.swap hX.isAlt).framePair F.cd (by simp [v]),
    hX.displacement_comm F.ab F.cd F.ac F.ad F.bc F.bd]

/-- `pairValue` does not see the sign of its second argument. -/
theorem pairValue_neg_right (h : IsFramePair ω a c) :
    pairValue ω X a (-c) = pairValue ω X a c := by
  obtain ⟨b, d, p, q, F⟩ := h
  have v := F.values hX.isAlt
  rw [hX.pairValue_eq (F.framePair.neg_right hX.isAlt) F.ab (by simp [v]),
    hX.pairValue_eq F.framePair (b' := b + -c) (by simp [v]) (by simp [v])]
  simp [add_comm]

/-- `pairValue` does not see the sign of its first argument. -/
theorem pairValue_neg_left (h : IsFramePair ω a c) :
    pairValue ω X (-a) c = pairValue ω X a c := by
  rw [hX.pairValue_comm (h.neg_left hX.isAlt), hX.pairValue_neg_right (h.symm hX.isAlt),
    ← hX.pairValue_comm h]

/-- `pairValue a` is additive on an isotropic pair. -/
theorem pairValue_add {c' : H} (hc : IsFramePair ω a c) (hc' : IsFramePair ω a c')
    (hs : IsFramePair ω a (c + c')) (b : H) (hab : ω a b = 1) (hbc : ω b c = 0)
    (hbc' : ω b c' = 0) (hac : ω a c = 0) (hcc' : ω c c' = 0) :
    pairValue ω X a (c + c') = pairValue ω X a c + pairValue ω X a c' := by
  rw [hX.pairValue_eq hc hab hbc, hX.pairValue_eq hc' (b' := b + c) (by simp [hab, hac])
    (by simp [hbc', hcc']), hX.pairValue_eq hs hab (by simp [hbc, hbc']),
    hX.eq_iff_add_eq_zero]
  have e : b + (c + c') = b + c + c' := (add_assoc _ _ _).symm
  rw [e]
  calc X a (b + c + c') + X a b + (X a (b + c) + X a b + (X a (b + c + c') + X a (b + c)))
      = (X a (b + c + c') + X a (b + c + c')) + (X a b + X a b) + (X a (b + c) + X a (b + c)) := by
        abel
    _ = 0 := by simp [hX.add_self]

/-- `pairValue a` on a pair with intersection number one. -/
theorem pairValue_add_of_eq_one {c' : H} (hc : IsFramePair ω a c)
    (hc' : IsFramePair ω a (c' + a)) (hs : IsFramePair ω a (c + c')) (b : H) (hab : ω a b = 1)
    (hbc : ω b c = 0) (hbc' : ω b c' = 0) (hac : ω a c = 0) (hac' : ω a c' = 0)
    (hcc' : ω c c' = 1) :
    pairValue ω X a (c + c') = pairValue ω X a c + pairValue ω X a (c' + a) := by
  have hba : ω b a = -1 := by rw [← hX.isAlt.neg_eq a b, hab]
  have hca : ω c a = 0 := by rw [← hX.isAlt.neg_eq a c, hac, neg_zero]
  rw [hX.pairValue_eq hc hab hbc, hX.pairValue_eq hc' (b' := b + c) (by simp [hab, hac])
    (by simp [hbc', hcc', hba, hca]), hX.pairValue_eq hs hab (by simp [hbc, hbc']),
    hX.eq_iff_add_eq_zero]
  have e : b + c + (c' + a) = b + (c + c') + a := by abel
  rw [e, hX.shear a (b + (c + c')) (by simp [hab, hac, hac'])]
  calc X a (b + (c + c')) + X a b + (X a (b + c) + X a b + (X a (b + (c + c')) + X a (b + c)))
      = (X a (b + (c + c')) + X a (b + (c + c'))) + (X a b + X a b) +
          (X a (b + c) + X a (b + c)) := by abel
    _ = 0 := by simp [hX.add_self]

/-- Expansion of `pairValue` at a sum of a symplectic pair, by definition of `linearValue`. -/
theorem pairValue_add_pair (a c d : H) :
    pairValue ω X a (c + d) =
      linearValue ω X a c d + pairValue ω X a c + pairValue ω X a d := by
  rw [linearValue]
  calc pairValue ω X a (c + d) = pairValue ω X a (c + d) +
        (pairValue ω X a c + pairValue ω X a c) + (pairValue ω X a d + pairValue ω X a d) := by
        simp [hX.add_self]
    _ = _ := by abel

omit hX in
/-- `linearValue` is symmetric in its pair. -/
theorem linearValue_comm (a c d : H) : linearValue ω X a c d = linearValue ω X a d c := by
  rw [linearValue, linearValue, add_comm c d]
  abel

/-- Two orthogonal pairs give `linearValue` up to a sign in the second one. -/
theorem linearValue_eq_neg (F : SixFrame ω a b c d p q) :
    linearValue ω X a c d = linearValue ω X a p (-q) := by
  have v := F.values hX.isAlt
  have hω := hX.isAlt
  have gc : IsFramePair ω a c := F.framePair
  have gd : IsFramePair ω a d := ⟨b, -c, p, q, by constructor <;> simp [v]⟩
  have gp : IsFramePair ω a p := ⟨b, q, c, d, by constructor <;> simp [v]⟩
  have gq : IsFramePair ω a (-q) := ⟨b, p, c, d, by constructor <;> simp [v]⟩
  have gcp : IsFramePair ω a (c + p) := ⟨b, d, p, q - d, by constructor <;> simp [v]⟩
  have gdq : IsFramePair ω a (d + -q) := ⟨b, -c, -q, p + c, by constructor <;> simp [v]⟩
  have gcd : IsFramePair ω a (c + d) := ⟨b, d, p, q, by constructor <;> simp [v]⟩
  have gpq : IsFramePair ω a (p + -q) := ⟨b, q, c, d, by constructor <;> simp [v]⟩
  have gall : IsFramePair ω a (c + d + (p + -q)) := ⟨b, d, p - d, q - d, by
    constructor <;> simp [v]⟩
  have h1 : pairValue ω X a (c + d + (p + -q)) =
      pairValue ω X a (c + d) + pairValue ω X a (p + -q) := by
    apply hX.pairValue_add gcd gpq gall b <;> simp [v]
  have h2 : pairValue ω X a (c + d + (p + -q)) =
      pairValue ω X a (c + p) + pairValue ω X a (d + -q) := by
    have e : c + d + (p + -q) = c + p + (d + -q) := by abel
    rw [e] at gall ⊢
    apply hX.pairValue_add gcp gdq gall b <;> simp [v]
  have h3 : pairValue ω X a (c + p) = pairValue ω X a c + pairValue ω X a p := by
    apply hX.pairValue_add gc gp gcp b <;> simp [v]
  have h4 : pairValue ω X a (d + -q) = pairValue ω X a d + pairValue ω X a (-q) := by
    apply hX.pairValue_add gd gq gdq b <;> simp [v]
  have h := h1.symm.trans h2
  rw [h3, h4, hX.pairValue_add_pair a c d, hX.pairValue_add_pair a p (-q),
    hX.eq_iff_add_eq_zero] at h
  rw [hX.eq_iff_add_eq_zero, ← h]
  calc linearValue ω X a c d + linearValue ω X a p (-q) = linearValue ω X a c d +
        linearValue ω X a p (-q) + (pairValue ω X a c + pairValue ω X a c) +
        (pairValue ω X a d + pairValue ω X a d) + (pairValue ω X a p + pairValue ω X a p) +
        (pairValue ω X a (-q) + pairValue ω X a (-q)) := by simp [hX.add_self]
    _ = _ := by abel

/-- A quarter turn of the pair does not change `linearValue`. -/
theorem linearValue_neg (F : SixFrame ω a b c d p q) :
    linearValue ω X a c (-d) = linearValue ω X a c d := by
  have v := F.values hX.isAlt
  have gd : IsFramePair ω a d := ⟨b, -c, p, q, by constructor <;> simp [v]⟩
  have hs : linearValue ω X a d (-c) = linearValue ω X a c (-d) := by
    have gdc : IsFramePair ω a (c + -d) := ⟨b, d, p, q, by constructor <;> simp [v]⟩
    have e : d + -c = -(c + -d) := by abel
    rw [linearValue, linearValue, e, hX.pairValue_neg_right gdc,
      hX.pairValue_neg_right F.framePair, hX.pairValue_neg_right gd]
    abel
  have F' : SixFrame ω a b d (-c) p q := by constructor <;> simp [v]
  rw [← hs, hX.linearValue_eq_neg F', ← hX.linearValue_eq_neg F]

/-- `linearValue a` is the same on two orthogonal pairs. -/
theorem linearValue_eq (F : SixFrame ω a b c d p q) :
    linearValue ω X a c d = linearValue ω X a p q := by
  have v := F.values hX.isAlt
  have F' : SixFrame ω a b p q c d := by constructor <;> simp [v]
  rw [hX.linearValue_eq_neg F, hX.linearValue_neg F']

/-- `linearValue a` is the difference made by adding `a` to the second argument. -/
theorem linearValue_eq_shift (F : SixFrame ω a b c d p q) :
    linearValue ω X a c d = pairValue ω X a (d + a) + pairValue ω X a d := by
  have v := F.values hX.isAlt
  have gda : IsFramePair ω a (d + a) :=
    ⟨b + c, -c, p, q, by constructor <;> simp [v]⟩
  have gs : IsFramePair ω a (c + d) := ⟨b, d, p, q, by constructor <;> simp [v]⟩
  have h : pairValue ω X a (c + d) = pairValue ω X a c + pairValue ω X a (d + a) := by
    apply hX.pairValue_add_of_eq_one F.framePair gda gs b <;> simp [v]
  rw [linearValue, h]
  calc pairValue ω X a c + pairValue ω X a (d + a) + pairValue ω X a c + pairValue ω X a d
      = (pairValue ω X a c + pairValue ω X a c) +
          (pairValue ω X a (d + a) + pairValue ω X a d) := by
        abel
    _ = _ := by simp [hX.add_self]

/-- The same difference with the first vector of the pair. -/
theorem linearValue_eq_shift_left (F : SixFrame ω a b c d p q) :
    linearValue ω X a c d = pairValue ω X a (c + a) + pairValue ω X a c := by
  have v := F.values hX.isAlt
  have F' : SixFrame ω a b (-d) c p q := by constructor <;> simp [v]
  rw [← hX.linearValue_eq_shift F', linearValue_comm a (-d) c, hX.linearValue_neg F]

/-- `linearValue` does not see the sign of its first argument. -/
theorem linearValue_neg_left (F : SixFrame ω a b c d p q) :
    linearValue ω X (-a) c d = linearValue ω X a c d := by
  have v := F.values hX.isAlt
  have gd : IsFramePair ω a d := ⟨b, -c, p, q, by constructor <;> simp [v]⟩
  have gcd : IsFramePair ω a (c + d) := ⟨b, d, p, q, by constructor <;> simp [v]⟩
  rw [linearValue, linearValue, hX.pairValue_neg_left F.framePair, hX.pairValue_neg_left gd,
    hX.pairValue_neg_left gcd]

/-- `pairValue` at the sum of a symplectic pair in the first place. -/
theorem pairValue_pair_left (F : SixFrame ω a b c d p q) :
    pairValue ω X (a + b) c =
      linearValue ω X c a b + pairValue ω X a c + pairValue ω X b c := by
  have v := F.values hX.isAlt
  have g : IsFramePair ω (a + b) c := ⟨b, d, p, q, by constructor <;> simp [v]⟩
  have gb : IsFramePair ω b c := (F.turn hX.isAlt).framePair
  rw [hX.pairValue_comm g, hX.pairValue_add_pair, hX.pairValue_comm F.framePair,
    hX.pairValue_comm gb]

/-- `pairValue` at an isotropic sum in the first place. -/
theorem pairValue_add_left (F : SixFrame ω a b c d p q) :
    pairValue ω X (a + c) p = pairValue ω X a p + pairValue ω X c p := by
  have v := F.values hX.isAlt
  have ga : IsFramePair ω a p := ⟨b, q, c, d, by constructor <;> simp [v]⟩
  have gc : IsFramePair ω c p := ⟨d, q, a, b, by constructor <;> simp [v]⟩
  have gs : IsFramePair ω (a + c) p := ⟨b, q, c, d - b, by constructor <;> simp [v]⟩
  rw [hX.pairValue_comm gs, hX.pairValue_comm ga, hX.pairValue_comm gc]
  apply hX.pairValue_add (ga.symm hX.isAlt) (gc.symm hX.isAlt) (gs.symm hX.isAlt) q <;> simp [v]

/-- `linearValue` is additive on an isotropic pair. -/
theorem linearValue_add (F : SixFrame ω a b c d p q) :
    linearValue ω X (a + c) p q = linearValue ω X a p q + linearValue ω X c p q := by
  have v := F.values hX.isAlt
  have F1 : SixFrame ω a b c d q (-p) := by constructor <;> simp [v]
  have F2 : SixFrame ω a b c d (p + q) q := by constructor <;> simp [v]
  rw [linearValue, linearValue, linearValue, hX.pairValue_add_left F, hX.pairValue_add_left F1,
    hX.pairValue_add_left F2]
  abel

/-- `constValue` is symmetric in its two pairs. -/
theorem constValue_comm (F : SixFrame ω a b c d p q) :
    constValue ω X a b c d = constValue ω X c d a b := by
  have v := F.values hX.isAlt
  have F1 : SixFrame ω a b d (-c) p q := by constructor <;> simp [v]
  have F2 : SixFrame ω (a + b) b c d p q := by constructor <;> simp [v]
  have F3 : SixFrame ω a b (c + d) d p q := by constructor <;> simp [v]
  have h : pairValue ω X (a + b) (c + d) =
      linearValue ω X (c + d) a b + (linearValue ω X a c d + pairValue ω X a c +
        pairValue ω X a d) + (linearValue ω X b c d + pairValue ω X b c + pairValue ω X b d) := by
    rw [hX.pairValue_pair_left F3, hX.pairValue_add_pair a c d, hX.pairValue_add_pair b c d]
  rw [constValue, constValue, linearValue, h, hX.pairValue_pair_left F,
    hX.pairValue_pair_left F1]
  calc _ = linearValue ω X (c + d) a b + linearValue ω X c a b + linearValue ω X d a b +
        ((linearValue ω X a c d + linearValue ω X a c d) +
          (linearValue ω X b c d + linearValue ω X b c d) +
          (pairValue ω X a c + pairValue ω X a c) + (pairValue ω X a d + pairValue ω X a d) +
          (pairValue ω X b c + pairValue ω X b c) + (pairValue ω X b d + pairValue ω X b d)) := by
        abel
    _ = _ := by simp [hX.add_self]

/-- `constValue` is the same for two choices of its second pair. -/
theorem constValue_eq_right (F : SixFrame ω a b c d p q) :
    constValue ω X a b c d = constValue ω X a b p q := by
  have v := F.values hX.isAlt
  have F2 : SixFrame ω (a + b) b c d p q := by constructor <;> simp [v]
  rw [constValue, constValue, hX.linearValue_eq F2, hX.linearValue_eq F,
    hX.linearValue_eq (F.turn hX.isAlt)]

/-- `constValue` is the same for two choices of its first pair. -/
theorem constValue_eq_left (F : SixFrame ω a b c d p q) :
    constValue ω X a b c d = constValue ω X p q c d := by
  have v := F.values hX.isAlt
  have F1 : SixFrame ω c d a b p q := F.swap hX.isAlt
  have F2 : SixFrame ω p q c d a b := by constructor <;> simp [v]
  rw [hX.constValue_comm F, hX.constValue_eq_right F1, ← hX.constValue_comm F2]

/-- A shear of the second pair by the first does not change `linearValue` at a third. -/
theorem linearValue_shear (F : SixFrame ω a b c d p q) :
    linearValue ω X p c (d + b) = linearValue ω X p c d := by
  have v := F.values hX.isAlt
  have F1 : SixFrame ω p q c (d + b) (a - c) b := by constructor <;> simp [v]
  have F2 : SixFrame ω p q c d a b := by constructor <;> simp [v]
  rw [hX.linearValue_eq_shift_left F1, hX.linearValue_eq_shift_left F2]

/-- The value of the plane of `a` and `b + c`. -/
theorem plane_add (F : SixFrame ω a b c d p q) :
    X a (b + c) = pairValue ω X a c + X a b := by
  rw [hX.pairValue_eq F.framePair F.ab F.bc, add_assoc, hX.add_self, add_zero]

/-- `pairValue` at the difference of the first vectors and the sum of the dual vectors of two
pairs. -/
theorem pairValue_cross (F : SixFrame ω a b c d p q) :
    pairValue ω X (a - c) (b + d) =
      X a b + pairValue ω X b c + (X c d + pairValue ω X d a) := by
  have v := F.values hX.isAlt
  have F1 : SixFrame ω (a - c) b (b + d) (-c) p q := by constructor <;> simp [v]
  have F2 : SixFrame ω b (-a) c d p q := F.turn hX.isAlt
  have F3 : SixFrame ω (-d) c (-a) (-b) p q := by constructor <;> simp [v]
  have gda : IsFramePair ω d a :=
    (show SixFrame ω d (-c) a b p q by constructor <;> simp [v]).framePair
  have h1 : X (a - c) b = X a b + pairValue ω X b c := by
    rw [← hX.rotate (a - c) b (by simp [v]), ← hX.rotate a b F.ab, neg_sub, sub_eq_add_neg,
      add_comm c (-a), hX.plane_add F2]
    exact add_comm _ _
  have h2 : X (a - c) (-d) = X c d + pairValue ω X d a := by
    have h3 : X (-d) c = X c d := by
      rw [← hX.rotate c d F.cd, ← hX.rotate d (-c) (by simp [v]),
        ← hX.rotate (-c) (-d) (by simp [v]), neg_neg]
    have h4 : pairValue ω X d a = pairValue ω X (-d) (-a) := by
      rw [hX.pairValue_neg_left (gda.neg_right hX.isAlt), hX.pairValue_neg_right gda]
    rw [← hX.rotate (a - c) (-d) (by simp [v]), h4, neg_sub, sub_eq_add_neg, hX.plane_add F3,
      h3, add_comm]
  rw [hX.pairValue_eq F1.framePair (b' := -d) (by simp [v]) (by simp [v]),
    show -d + (b + d) = b by abel, h1, h2]

end PlaneLaw

end StableMappingClass.TorelliAbelianisation

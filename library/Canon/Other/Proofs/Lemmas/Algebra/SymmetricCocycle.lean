import Mathlib.Algebra.Category.Grp.Injective

/-!
# Symmetric cocycles with values in a divisible group

A symmetric cocycle of an abelian group with values in a divisible abelian group is a coboundary:
the extension that it defines is abelian, so the identity of the divisible subgroup extends to it.
-/

namespace Canon

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B] {w : A → A → B}

/-- A pair in the extension defined by a symmetric cocycle. -/
private structure CocyclePair (hsymm : ∀ a b, w a b = w b a)
    (hassoc : ∀ a b c, w a b + w (a + b) c = w a (b + c) + w b c) where
  /-- The image in the quotient. -/
  base : A
  /-- The coordinate along the subgroup. -/
  fibre : B

variable {hsymm : ∀ a b, w a b = w b a}
  {hassoc : ∀ a b c, w a b + w (a + b) c = w a (b + c) + w b c}

include hassoc in
private lemma cocycle_zero_left (c : A) : w 0 c = w 0 0 := by
  have h := hassoc 0 0 c
  simp only [zero_add] at h
  exact (add_right_cancel h).symm

private instance : Add (CocyclePair hsymm hassoc) :=
  ⟨fun p q => ⟨p.base + q.base, p.fibre + q.fibre + w p.base q.base⟩⟩

private instance : Zero (CocyclePair hsymm hassoc) := ⟨⟨0, -w 0 0⟩⟩

private instance : Neg (CocyclePair hsymm hassoc) :=
  ⟨fun p => ⟨-p.base, -p.fibre - w (-p.base) p.base - w 0 0⟩⟩

private lemma cocyclePair_ext {p q : CocyclePair hsymm hassoc} (h₁ : p.base = q.base)
    (h₂ : p.fibre = q.fibre) : p = q := by
  cases p; cases q; simp_all

private instance : AddCommGroup (CocyclePair hsymm hassoc) where
  add_assoc p q r := cocyclePair_ext (add_assoc ..) (by
    show p.fibre + q.fibre + w p.base q.base + r.fibre + w (p.base + q.base) r.base =
      p.fibre + (q.fibre + r.fibre + w q.base r.base) + w p.base (q.base + r.base)
    calc _ = p.fibre + q.fibre + r.fibre + (w p.base q.base + w (p.base + q.base) r.base) := by abel
      _ = p.fibre + q.fibre + r.fibre + (w p.base (q.base + r.base) + w q.base r.base) := by
        rw [hassoc]
      _ = _ := by abel)
  zero_add p := cocyclePair_ext (zero_add _) (by
    show -w 0 0 + p.fibre + w 0 p.base = p.fibre
    rw [cocycle_zero_left (hassoc := hassoc) p.base]
    abel)
  add_zero p := cocyclePair_ext (add_zero _) (by
    show p.fibre + -w 0 0 + w p.base 0 = p.fibre
    rw [hsymm p.base, cocycle_zero_left (hassoc := hassoc) p.base]
    abel)
  add_comm p q := cocyclePair_ext (add_comm ..) (by
    show p.fibre + q.fibre + w p.base q.base = q.fibre + p.fibre + w q.base p.base
    rw [hsymm, add_comm p.fibre])
  neg_add_cancel p := cocyclePair_ext (neg_add_cancel _) (by
    show -p.fibre - w (-p.base) p.base - w 0 0 + p.fibre + w (-p.base) p.base = -w 0 0
    abel)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- A symmetric cocycle with values in a divisible abelian group is a coboundary. -/
theorem exists_coboundary_of_symmetric_cocycle [DivisibleBy B ℤ] (w : A → A → B)
    (hsymm : ∀ a b, w a b = w b a)
    (hassoc : ∀ a b c, w a b + w (a + b) c = w a (b + c) + w b c) :
    ∃ α : A → B, ∀ a b, α a + α b = w a b + α (a + b) := by
  let i : B →+ CocyclePair hsymm hassoc :=
    AddMonoidHom.mk' (fun x => ⟨0, x - w 0 0⟩) fun x y => cocyclePair_ext (add_zero 0).symm (by
      show x + y - w 0 0 = x - w 0 0 + (y - w 0 0) + w 0 0
      abel)
  have hi : Function.Injective i := fun x y h =>
    sub_left_injective (congrArg CocyclePair.fibre h)
  obtain ⟨r, hr⟩ :=
    (Module.Baer.of_divisible B).extension_property_addMonoidHom i hi (AddMonoidHom.id B)
  refine ⟨fun a => r ⟨a, 0⟩, fun a b => ?_⟩
  show r ⟨a, 0⟩ + r ⟨b, 0⟩ = w a b + r ⟨a + b, 0⟩
  conv_rhs => rw [← show r (i (w a b)) = w a b from DFunLike.congr_fun hr _, ← map_add]
  rw [← map_add]
  refine congrArg r (cocyclePair_ext (zero_add _).symm ?_)
  show 0 + 0 + w a b = w a b - w 0 0 + 0 + w 0 (a + b)
  rw [cocycle_zero_left (hassoc := hassoc) (a + b)]
  abel

end Canon

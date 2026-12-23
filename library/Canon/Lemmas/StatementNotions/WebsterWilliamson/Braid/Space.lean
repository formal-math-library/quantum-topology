import Canon.StatementNotions.WebsterWilliamson.BraidSpace
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Maps.OpenQuotient

/-!
# The first letter of a braid word

The space of a braid word with open ends maps to that of the word without its first letter. The
fibres are the projective lines of the rows of the matrix of this letter.
-/

open scoped lp
open Soergel

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} {l : Fin (n - 1) × Bool} {w : List (Fin (n - 1) × Bool)}

namespace Coordinates

/-- The coordinates without the first letter. -/
def tail (x : Coordinates (l :: w)) : Coordinates w := (fun a ↦ x.1 a.succ, x.2)

variable (l) in
/-- The coordinates with the row of one more letter. -/
def cons (r : {r : ℂ × ℂ // r ≠ 0}) (x : Coordinates w) : Coordinates (l :: w) :=
  (Fin.cons r x.1, x.2)

theorem cons_tail (x : Coordinates (l :: w)) : cons l (x.1 0) x.tail = x :=
  Prod.ext (Fin.cons_self_tail x.1) rfl

theorem continuous_tail : Continuous (tail : Coordinates (l :: w) → Coordinates w) :=
  (continuous_pi fun a ↦ (continuous_apply (Fin.succ a)).comp continuous_fst).prodMk continuous_snd

theorem continuous_cons :
    Continuous fun z : {r : ℂ × ℂ // r ≠ 0} × Coordinates w ↦ cons l z.1 z.2 :=
  (continuous_pi (Fin.cases continuous_fst fun a ↦
    (continuous_apply a).comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd)

end Coordinates

/-- The numbers of the strands without those before the first letter. -/
def tailTorus : torus (l :: w) →* torus w where
  toFun t := ⟨fun a ↦ t.1 a.succ, fun a ↦ t.2 a.succ⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem Coordinates.tail_smul (t : torus (l :: w)) (x : Coordinates (l :: w)) :
    (t • x).tail = tailTorus t • x.tail := rfl

/-- The numbers of the strands with given numbers before the first letter. -/
theorem exists_tailTorus_eq (s : Fin n → ℂˣ) (t : torus w)
    (hs : ∀ q, q ≠ lo n l.1 → q ≠ hi n l.1 → s q = t.1 0 q)
    (hs' : s (lo n l.1) * s (hi n l.1) = t.1 0 (lo n l.1) * t.1 0 (hi n l.1)) :
    ∃ t' : torus (l :: w), tailTorus t' = t ∧ t'.1 0 = s :=
  ⟨⟨Fin.cons s t.1, Fin.cases ⟨hs, hs'⟩ t.2⟩, rfl, rfl⟩

namespace OpenBraid

/-- The point with given coordinates. -/
def mk : C(Coordinates w, OpenBraid w) := ⟨Quotient.mk _, continuous_quotient_mk'⟩

theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk : Coordinates w → OpenBraid w) :=
  MulAction.isOpenQuotientMap_quotientMk

theorem mk_eq_mk_iff {x y : Coordinates w} : mk x = mk y ↔ ∃ t : torus w, t • x = y :=
  Quotient.eq.trans (MulAction.orbitRel_apply.trans MulAction.mem_orbit_symm)

/-- The braid without its first letter. -/
def tail : C(OpenBraid (l :: w), OpenBraid w) where
  toFun := Quotient.map Coordinates.tail fun _ _ ⟨t, ht⟩ ↦
    ⟨tailTorus t, (Coordinates.tail_smul t _).symm.trans (congrArg Coordinates.tail ht)⟩
  continuous_toFun := Coordinates.continuous_tail.quotient_map' _

end OpenBraid

/-- The numbers of the strands with one more letter. -/
theorem exists_smul_cons (t : torus w) (r : {r : ℂ × ℂ // r ≠ 0}) (x : Coordinates w) :
    ∃ r', ∃ t' : torus (l :: w), t' • Coordinates.cons l r x = .cons l r' (t • x) := by
  obtain ⟨t', rfl, -⟩ := exists_tailTorus_eq (l := l) (t.1 0) t (fun _ _ _ ↦ rfl) rfl
  exact ⟨_, t', (Coordinates.cons_tail _).symm⟩

theorem smul_cons_apply_zero (t : torus (l :: w)) (r : {r : ℂ × ℂ // r ≠ 0}) (x : Coordinates w) :
    ((t • Coordinates.cons l r x).1 0).1 =
      (t.1 0 (hi n l.1) * r.1.1 / t.1 1 (lo n l.1), t.1 0 (hi n l.1) * r.1.2 / t.1 1 (hi n l.1)) :=
  rfl

/-- The numbers of the strands act freely. -/
theorem eq_one_of_smul_eq {t : torus w} {x : Coordinates w} (h : t • x = x) : t = 1 := by
  induction w with
  | nil =>
    refine Subtype.ext (funext fun a ↦ funext fun q ↦ Units.ext ?_)
    obtain rfl := Subsingleton.elim (α := Fin 1) (Fin.last 0) a
    refine smul_left_injective ℂ (x.2 q).2 ?_
    exact (congrArg (fun x : Coordinates _ ↦ (x.2 q).1) h).trans (one_smul ℂ _).symm
  | cons l w ih =>
    have h₁ : tailTorus t = 1 := ih (x := x.tail) ((Coordinates.tail_smul t x).symm.trans
      (congrArg Coordinates.tail h))
    have h₂ (q : Fin n) : t.1 1 q = 1 := congrFun (congrFun (congrArg Subtype.val h₁) 0) q
    have h₃ : (t.1 0 (hi n l.1) : ℂ) • (x.1 0).1 = (1 : ℂ) • (x.1 0).1 := by
      have h₃ := congrArg (fun x : Coordinates (l :: w) ↦ (x.1 0).1) h
      rw [← x.cons_tail, smul_cons_apply_zero, h₂, h₂] at h₃
      simpa [Prod.ext_iff, Coordinates.cons] using h₃
    have h₄ : t.1 0 (hi n l.1) = 1 := Units.ext (smul_left_injective ℂ (x.1 0).2 h₃)
    have h₅ := t.2 0
    have h₆ : t.1 0 (lo n l.1) = 1 := by
      have h₆ : t.1 0 (lo n l.1) * t.1 0 (hi n l.1) = t.1 1 (lo n l.1) * t.1 1 (hi n l.1) := h₅.2
      rwa [h₄, h₂, h₂, mul_one, mul_one] at h₆
    refine Subtype.ext (funext (Fin.cases (funext fun q ↦ ?_) fun a ↦
      congrFun (congrArg Subtype.val h₁) a))
    by_cases hq : q = lo n l.1
    · exact hq ▸ h₆
    by_cases hq' : q = hi n l.1
    · exact hq' ▸ h₄
    exact (h₅.1 q hq hq').trans (h₂ q)

namespace OpenBraid

/-- The points over a given point. -/
theorem exists_eq_mk_cons {y : OpenBraid (l :: w)} {x : Coordinates w} (h : tail y = mk x) :
    ∃ r : {r : ℂ × ℂ // r ≠ 0}, y = mk (.cons l r x) := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  obtain ⟨t, rfl⟩ := mk_eq_mk_iff.1 h
  obtain ⟨r, t', ht⟩ := exists_smul_cons (l := l) t (y.1 0) y.tail
  exact ⟨r, mk_eq_mk_iff.2 ⟨t', (congrArg _ y.cons_tail.symm).trans ht⟩⟩

/-- Two points with the same coordinates after the first letter agree if the rows of this letter are
proportional. -/
theorem mk_cons_eq_mk_cons_iff {r r' : {r : ℂ × ℂ // r ≠ 0}} {x : Coordinates w} :
    mk (.cons l r x) = mk (.cons l r' x) ↔ ∃ c : ℂˣ, r'.1 = (c : ℂ) • r.1 := by
  rw [mk_eq_mk_iff]
  refine ⟨fun ⟨t, ht⟩ ↦ ⟨t.1 0 (hi n l.1), ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · have h₁ : tailTorus t = 1 := eq_one_of_smul_eq (x := x) (congrArg Coordinates.tail ht)
    have h₂ (q : Fin n) : t.1 1 q = 1 := congrFun (congrFun (congrArg Subtype.val h₁) 0) q
    have h₃ := congrArg (fun x : Coordinates (l :: w) ↦ (x.1 0).1) ht
    rw [smul_cons_apply_zero, h₂, h₂] at h₃
    exact h₃.symm.trans (by simp [Prod.ext_iff])
  · have hne : lo n l.1 ≠ hi n l.1 := fun h ↦ by simpa [lo, hi] using congrArg Fin.val h
    obtain ⟨t, ht, ht'⟩ := exists_tailTorus_eq (l := l)
      (Function.update (Function.update 1 (hi n l.1) c) (lo n l.1) c⁻¹) (1 : torus w)
      (fun q hq hq' ↦ by simp [hq, hq']) (by simp [hne.symm])
    have h₂ (q : Fin n) : t.1 1 q = 1 := congrFun (congrFun (congrArg Subtype.val ht) 0) q
    refine ⟨t, (Coordinates.cons_tail _).symm.trans (congrArg₂ _ (Subtype.ext ?_) ?_)⟩
    · rw [smul_cons_apply_zero, h₂, h₂, ht', hc]
      simp [hne.symm, Prod.ext_iff]
    · rw [Coordinates.tail_smul, ht, one_smul]
      rfl

theorem tail_frobenius (y : OpenBraid (l :: w)) : tail y.frobenius = (tail y).frobenius := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  rfl

theorem exists_smul_cons_double (t : torus w) (x : Coordinates w) :
    ∃ t' : torus (l :: w), t' • Coordinates.cons l ⟨(0, 1), by simp⟩ x =
      .cons l ⟨(0, 1), by simp⟩ (t • x) ∧ t'.1 0 = t.1 0 := by
  obtain ⟨t', rfl, h'⟩ := exists_tailTorus_eq (l := l) (t.1 0) t (fun _ _ _ ↦ rfl) rfl
  refine ⟨t', (Coordinates.cons_tail _).symm.trans (congrArg₂ _ (Subtype.ext ?_) rfl), h'⟩
  have h₂ (q : Fin n) : t'.1 0 q = t'.1 1 q := congrFun h' q
  rw [smul_cons_apply_zero, h₂]
  simp

/-- The map that inserts a letter with triangular matrix. -/
def double : C(OpenBraid w, OpenBraid (l :: w)) where
  toFun := Quotient.map (Coordinates.cons l ⟨(0, 1), by simp⟩) fun _ x ⟨t, ht⟩ ↦
    (exists_smul_cons_double t x).imp fun _ h ↦ h.1.trans (congrArg _ ht)
  continuous_toFun := (Coordinates.continuous_cons.comp (.prodMk_right _)).quotient_map' _

theorem tail_double (x : OpenBraid w) : tail (double (l := l) x) = x := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective x
  rfl

theorem exists_smul_cons_swap (t : torus w) (x : Coordinates w) :
    ∃ t' : torus (l :: w), t' • Coordinates.cons l ⟨(1, 0), by simp⟩ x =
      .cons l ⟨(1, 0), by simp⟩ (t • x) ∧
        t'.1 0 = t.1 0 ∘ Equiv.swap (lo n l.1) (hi n l.1) := by
  obtain ⟨t', rfl, h'⟩ := exists_tailTorus_eq (l := l) (t.1 0 ∘ Equiv.swap (lo n l.1) (hi n l.1)) t
    (fun q hq hq' ↦ by simp [Equiv.swap_apply_of_ne_of_ne hq hq']) (by simp [mul_comm])
  refine ⟨t', (Coordinates.cons_tail _).symm.trans (congrArg₂ _ (Subtype.ext ?_) rfl), h'⟩
  have h₂ : t'.1 0 (hi n l.1) = t'.1 1 (lo n l.1) :=
    (congrFun h' _).trans (congrArg (t'.1 1) (Equiv.swap_apply_right _ _))
  rw [smul_cons_apply_zero, h₂]
  simp

/-- The map that inserts a letter which exchanges two strands. -/
def swap : C(OpenBraid w, OpenBraid (l :: w)) where
  toFun := Quotient.map (Coordinates.cons l ⟨(1, 0), by simp⟩) fun _ x ⟨t, ht⟩ ↦
    (exists_smul_cons_swap t x).imp fun _ h ↦ h.1.trans (congrArg _ ht)
  continuous_toFun := (Coordinates.continuous_cons.comp (.prodMk_right _)).quotient_map' _

theorem tail_swap (x : OpenBraid w) : tail (swap (l := l) x) = x := by
  obtain ⟨x, rfl⟩ := isOpenQuotientMap_mk.surjective x
  rfl

/-- The points where the matrix of the first letter is triangular. -/
theorem double_tail {y : OpenBraid (l :: w)} (h : y ∈ wall (w := l :: w) (0 : Fin (w.length + 1))) :
    double (tail y) = y := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  rw [← y.cons_tail] at h ⊢
  have h₁ : (y.1 0).1.1 = 0 := h
  have h₂ : (y.1 0).1.2 ≠ 0 := fun h₂ ↦ (y.1 0).2 (Prod.ext h₁ h₂)
  refine mk_cons_eq_mk_cons_iff.2 ⟨Units.mk0 _ h₂, Prod.ext ?_ ?_⟩
  · simpa using h₁
  · simp

theorem tail_mem_wall_iff {y : OpenBraid (l :: w)} {a : Fin w.length} :
    tail y ∈ wall a ↔ y ∈ wall (w := l :: w) (Fin.succ a) := by
  obtain ⟨y, rfl⟩ := isOpenQuotientMap_mk.surjective y
  rfl

end OpenBraid

end WebsterWilliamson

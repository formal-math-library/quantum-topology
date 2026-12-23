/-
Codes of Sol groups and the decision of their isomorphism.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Sol.SemiClassification

/-!
# Codes of the groups of Sol manifolds

A code is a monodromy of a bundle (`false`) or a gluing of a semi-bundle (`true`).  Its
presentation, its validity and the test of isomorphism of two codes are primitive recursive.

## Main results

* `LowDimensionalTopology.Sol.nonempty_code_iso_iff`: the test decides isomorphism.
-/

open Matrix Multiplicative NormalSurfaces.Conjugacy
open Primrec
open FreeGroup (invRev)

namespace LowDimensionalTopology.Sol

/-- A code of a Sol group. -/
abbrev SolCode : Type := Bool × Quad

/-- The code is valid. -/
def isSolCode (c : SolCode) : Bool :=
  bif c.1 then decide ((c.2.1 * c.2.2.2.2 - c.2.2.1 * c.2.2.2.1 = 1 ∨
      c.2.1 * c.2.2.2.2 - c.2.2.1 * c.2.2.2.1 = -1) ∧
      c.2.1 ≠ 0 ∧ c.2.2.1 ≠ 0 ∧ c.2.2.2.1 ≠ 0 ∧ c.2.2.2.2 ≠ 0)
  else decide (c.2.1 * c.2.2.2.2 - c.2.2.1 * c.2.2.2.1 = 1 ∧ 2 < (c.2.1 + c.2.2.2.2).natAbs ∨
    c.2.1 * c.2.2.2.2 - c.2.2.1 * c.2.2.2.1 = -1 ∧ c.2.1 + c.2.2.2.2 ≠ 0)

/-- The presentation of a code. -/
def solPresentation (c : SolCode) : Presentation :=
  bif c.1 then semiPresentation c.2 else bundlePresentation c.2

/-- Whether two codes give isomorphic groups. -/
def solTest (p : SolCode × SolCode) : Bool :=
  bif p.1.1 then p.2.1 && semiTest (p.1.2, p.2.2) else !p.2.1 && bundleTest (p.1.2, p.2.2)

/-- What validity means. -/
theorem isSolCode_iff (c : SolCode) :
    isSolCode c = true ↔ if c.1 = true then IsSemiData c.2 else IsBundleData c.2 := by
  obtain ⟨_ | _, x, y, z, w⟩ := c
  · simp [isSolCode, IsBundleData, matrixOf, det_fin_two, trace_fin_two, -Nat.cast_natAbs]
    rw [Int.abs_eq_natAbs]
    omega
  · simp [isSolCode, IsSemiData, matrixOf, det_fin_two]

/-- **The test decides isomorphism of Sol groups.** -/
theorem nonempty_code_iso_iff {c d : SolCode} (hc : isSolCode c = true)
    (hd : isSolCode d = true) :
    Nonempty (listedGroup (solPresentation c) ≃* listedGroup (solPresentation d)) ↔
      solTest (c, d) = true := by
  rw [isSolCode_iff] at hc hd
  obtain ⟨_ | _, a⟩ := c <;> obtain ⟨_ | _, b⟩ := d <;>
    simp only [Bool.false_eq_true, if_false, if_true] at hc hd <;>
    simp only [solTest, solPresentation, cond_true, cond_false, Bool.not_false, Bool.not_true,
      Bool.true_and, Bool.false_and]
  · exact nonempty_bundle_iso_iff hc hd
  · exact iff_of_false (fun ⟨e⟩ => (isEmpty_bundle_semi_iso hc hd).false e) Bool.false_ne_true
  · exact iff_of_false (fun ⟨e⟩ => (isEmpty_bundle_semi_iso hd hc).false e.symm)
      Bool.false_ne_true
  · exact nonempty_semi_iso_iff hc hd

/-- The entries of a matrix. -/
theorem primrec_entries : Primrec (fun a : Quad => a.1) ∧ Primrec (fun a : Quad => a.2.1) ∧
    Primrec (fun a : Quad => a.2.2.1) ∧ Primrec (fun a : Quad => a.2.2.2) :=
  ⟨Primrec.fst, fst.comp snd, fst.comp (snd.comp snd), snd.comp (snd.comp snd)⟩

/-- Validity is primitive recursive. -/
theorem primrec_isSolCode : Primrec isSolCode := by
  obtain ⟨p1, p2, p3, p4⟩ := primrec_entries
  have x := p1.comp (snd (α := Bool) (β := Quad))
  have y := p2.comp (snd (α := Bool) (β := Quad))
  have z := p3.comp (snd (α := Bool) (β := Quad))
  have w := p4.comp (snd (α := Bool) (β := Quad))
  have d := int_sub.comp (primrec_int_mul.comp x w) (primrec_int_mul.comp y z)
  have n : ∀ {f : SolCode → ℤ}, Primrec f → PrimrecPred fun c => f c ≠ 0 := fun hf =>
    (Primrec.eq.comp hf (Primrec.const 0)).not
  exact (Primrec.cond fst
    (((Primrec.eq.comp d (Primrec.const 1)).or (Primrec.eq.comp d (Primrec.const (-1)))).and
      ((n x).and ((n y).and ((n z).and (n w))))).decide
    (((Primrec.eq.comp d (Primrec.const 1)).and (Primrec.nat_lt.comp (Primrec.const 2)
      (primrec_int_natAbs.comp (int_add.comp x w)))).or
        ((Primrec.eq.comp d (Primrec.const (-1))).and (n (int_add.comp x w)))).decide).of_eq
          fun c => by
    simp [isSolCode]

/-- Words of powers are primitive recursive. -/
theorem primrec_powWord (w : List (ℕ × Bool)) {α : Type*} [Primcodable α] {f : α → ℤ}
    (hf : Primrec f) : Primrec fun a => powWord w (f a) := by
  have hle : Primrec fun a => decide (0 ≤ f a) := by
    refine (Primrec.eq.comp (Primrec.int_toNat.comp (Primrec.int_neg.comp hf))
      (Primrec.const 0)).decide.of_eq fun a => ?_
    exact decide_eq_decide.2 (by omega)
  exact Primrec.list_flatMap (Primrec.list_range.comp (primrec_int_natAbs.comp hf))
    (Primrec.cond (hle.comp fst) (Primrec.const w) (Primrec.const (invRev w))).to₂

/-- The presentation is primitive recursive. -/
theorem primrec_solPresentation : Primrec solPresentation := by
  obtain ⟨p1, p2, p3, p4⟩ := primrec_entries
  have x := p1.comp (snd (α := Bool) (β := Quad))
  have y := p2.comp (snd (α := Bool) (β := Quad))
  have z := p3.comp (snd (α := Bool) (β := Quad))
  have w := p4.comp (snd (α := Bool) (β := Quad))
  have rel : ∀ (u v v' : List (ℕ × Bool)) {f g : SolCode → ℤ}, Primrec f → Primrec g →
      Primrec fun c => u ++ invRev (powWord v (f c) ++ powWord v' (g c)) := fun u v v' _ _ hf hg =>
    list_append.comp (Primrec.const u) (primrec_invRev.comp
      (list_append.comp (primrec_powWord v hf) (primrec_powWord v' hg)))
  exact (Primrec.cond fst
    ((Primrec.const 4).pair (list_cons.comp (Primrec.const _) (list_cons.comp (Primrec.const _)
      (list_cons.comp (rel _ _ _ x z) (list_cons.comp (rel _ _ _ y w) (Primrec.const []))))))
    ((Primrec.const 3).pair (list_cons.comp (Primrec.const _) (list_cons.comp (rel _ _ _ x z)
      (list_cons.comp (rel _ _ _ y w) (Primrec.const [])))))).of_eq fun c => rfl

/-- Listing the changes of signs is primitive recursive. -/
theorem primrec_signVariants : Primrec signVariants := by
  obtain ⟨p1, p2, p3, p4⟩ := primrec_entries
  have e₁ := snd.comp (fst.comp (fst.comp (fst (α := ((Quad × ℤ) × ℤ) × ℤ) (β := ℤ))))
  have f₁ := snd.comp (fst.comp (fst (α := ((Quad × ℤ) × ℤ) × ℤ) (β := ℤ)))
  have e₂ := snd.comp (fst (α := ((Quad × ℤ) × ℤ) × ℤ) (β := ℤ))
  have f₂ := snd (α := ((Quad × ℤ) × ℤ) × ℤ) (β := ℤ)
  have a := fst.comp (fst.comp (fst.comp (fst (α := ((Quad × ℤ) × ℤ) × ℤ) (β := ℤ))))
  have m : ∀ {f g h : (((Quad × ℤ) × ℤ) × ℤ) × ℤ → ℤ}, Primrec f → Primrec g → Primrec h →
      Primrec fun v => f v * g v * h v := fun hf hg hh =>
    primrec_int_mul.comp (primrec_int_mul.comp hf hg) hh
  exact list_flatMap (Primrec.const _) (list_flatMap (Primrec.const _) (list_flatMap
    (Primrec.const _) (list_map (Primrec.const _) ((m e₁ (p1.comp a) e₂).pair
      ((m e₁ (p2.comp a) f₂).pair ((m f₁ (p3.comp a) e₂).pair
        (m f₁ (p4.comp a) f₂)))).to₂).to₂).to₂).to₂

/-- The test is primitive recursive. -/
theorem primrec_solTest : Primrec solTest := by
  obtain ⟨p1, p2, p3, p4⟩ := primrec_entries
  have a := snd.comp (fst (α := SolCode) (β := SolCode))
  have b := snd.comp (snd (α := SolCode) (β := SolCode))
  have rev : Primrec fun q : Quad => ((q.2.2.2, -q.2.1, -q.2.2.1, q.1) : Quad) :=
    p4.pair ((Primrec.int_neg.comp p2).pair ((Primrec.int_neg.comp p3).pair p1))
  have det : Primrec fun q : Quad => q.1 * q.2.2.2 - q.2.1 * q.2.2.1 :=
    int_sub.comp (primrec_int_mul.comp p1 p4) (primrec_int_mul.comp p2 p3)
  have signed : Primrec signedReverse :=
    (primrec_int_mul.comp det p4).pair ((primrec_int_mul.comp det (Primrec.int_neg.comp p2)).pair
      ((primrec_int_mul.comp det (Primrec.int_neg.comp p3)).pair (primrec_int_mul.comp det p1)))
  have hmem : PrimrecRel fun (q : Quad) (l : List Quad) => q ∈ l :=
    (Primrec.eq.exists_mem_list.comp snd fst).of_eq fun p => by simp
  have hsemi : Primrec fun p : SolCode × SolCode => semiTest (p.1.2, p.2.2) :=
    ((hmem.comp b (primrec_signVariants.comp a)).or
      (hmem.comp b (primrec_signVariants.comp (rev.comp a)))).decide.of_eq fun p => by
      simp [semiTest]
  have hbundle : Primrec fun p : SolCode × SolCode => bundleTest (p.1.2, p.2.2) :=
    Primrec.or.comp (primrec_torusConjTest.comp (a.pair b))
      (primrec_torusConjTest.comp (a.pair (signed.comp b)))
  exact Primrec.cond (fst.comp fst) (Primrec.and.comp (fst.comp snd) hsemi)
    (Primrec.and.comp (Primrec.not.comp (fst.comp snd)) hbundle)

end LowDimensionalTopology.Sol

/-
Reading a gluing of tetrahedra from its list of numbers.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateList

/-!
# Lists that write gluings

A list of numbers is tested for being the list `TetrahedralGluing.numberList` of some gluing;
the list determines the gluing.

## Main definitions and results

* `NormalSurfaces.isGluingList`: the test, with `NormalSurfaces.isGluingList_iff`.
* `NormalSurfaces.numberList_injective`, `NormalSurfaces.length_numberList`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface

namespace NormalSurfaces

/-- The marker of the face `a` of the tetrahedron `t` in the list of a gluing. -/
def markAt (c : List ℕ) (t a : ℕ) : ℕ := c.getD (1 + 7 * (4 * t + a)) 0

/-- One face of a list that writes a gluing: it is matched, in range, with another face that is
matched back by the inverse bijection, and the opposite corner goes to the opposite corner. -/
def isFaceEntry (c : List ℕ) (t a : ℕ) : Bool :=
  (markAt c t a == 1) && (decide (partnerAt c t a < c.headI) &&
    (decide (partnerFaceAt c t a < 4) &&
    ((partnerAt c (partnerAt c t a) (partnerFaceAt c t a) == t) &&
      ((partnerFaceAt c (partnerAt c t a) (partnerFaceAt c t a) == a) &&
        (!((partnerAt c t a == t) && (partnerFaceAt c t a == a)) &&
          ((imageAt c t a a == partnerFaceAt c t a) &&
            allBelow 4 fun b => decide (imageAt c t a b < 4) &&
              (imageAt c (partnerAt c t a) (partnerFaceAt c t a) (imageAt c t a b) == b)))))))

/-- Whether a list of numbers writes a gluing of all faces. -/
def isGluingList (c : List ℕ) : Bool :=
  (c.length == 1 + 28 * c.headI) && allBelow c.headI fun t => allBelow 4 fun a => isFaceEntry c t a

/-- Lists of one length that agree at the marker, partner, face and images of every face are
equal. -/
theorem list_eq_of_entries {n : ℕ} {c d : List ℕ} (hc : c.length = 1 + 28 * n)
    (hd : d.length = 1 + 28 * n) (hc0 : c.headI = n) (hd0 : d.headI = n)
    (h : ∀ t < n, ∀ a < 4, ∀ k < 7,
      c.getD (1 + (7 * (4 * t + a) + k)) 0 = d.getD (1 + (7 * (4 * t + a) + k)) 0) :
    c = d := by
  refine List.ext_getElem (by omega) fun i h₁ h₂ => ?_
  rw [← List.getD_eq_getElem _ 0 h₁, ← List.getD_eq_getElem _ 0 h₂]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · cases c <;> cases d <;> simp_all
  · have hdecomp : i = 1 + (7 * (4 * ((i - 1) / 28) + (i - 1) / 7 % 4) + (i - 1) % 7) := by omega
    rw [hdecomp]
    exact h _ (by omega) _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))

section Gluing

variable {n : ℕ}

/-- The length of the list of a gluing. -/
theorem length_numberList (g : TetrahedralGluing (Fin n)) :
    g.numberList.length = 1 + 28 * n := by
  simp [TetrahedralGluing.numberList, List.length_flatMap, PartialGluing.faceEntry,
    TetrahedralGluing.toPartialGluing]
  omega

/-- The marker of a face in the list of a gluing. -/
theorem markAt_numberList (g : TetrahedralGluing (Fin n)) (t : Fin n) (a : Fin 4) :
    markAt g.numberList t a = 1 := by
  have h := g.getD_numberList t a 0 (by norm_num)
  simpa [markAt, PartialGluing.faceEntry, TetrahedralGluing.toPartialGluing] using h

/-- The list determines the gluing. -/
theorem numberList_injective {g g' : TetrahedralGluing (Fin n)}
    (h : g.numberList = g'.numberList) : g = g' := by
  obtain ⟨p, v, _, _, _, _⟩ := g
  obtain ⟨p', v', _, _, _, _⟩ := g'
  obtain ⟨rfl, rfl⟩ : p = p' ∧ v = v' := by
    refine ⟨funext fun ⟨t, a⟩ => Prod.ext (Fin.ext ?_) (Fin.ext ?_),
      funext fun ⟨t, a⟩ => Equiv.ext fun b => Fin.ext ?_⟩
    · have := congrArg (partnerAt · t.val a.val) h
      simpa only [TetrahedralGluing.partnerAt_numberList] using this
    · have := congrArg (partnerFaceAt · t.val a.val) h
      simpa only [TetrahedralGluing.partnerFaceAt_numberList] using this
    · have := congrArg (imageAt · t.val a.val b.val) h
      simpa only [TetrahedralGluing.imageAt_numberList] using this
  rfl

/-- The list of a gluing passes the test. -/
theorem isGluingList_numberList (g : TetrahedralGluing (Fin n)) :
    isGluingList g.numberList = true := by
  simp only [isGluingList, Bool.and_eq_true, beq_iff_eq, g.headI_numberList,
    allBelow_iff_forall_fin, length_numberList, true_and]
  intro t a
  simp only [isFaceEntry, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, g.headI_numberList,
    allBelow_iff_forall_fin, markAt_numberList, TetrahedralGluing.partnerAt_numberList,
    TetrahedralGluing.partnerFaceAt_numberList, TetrahedralGluing.imageAt_numberList,
    Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq, Fin.val_inj,
    Fin.is_lt, Prod.mk.eta, g.partner_partner, g.vertexMap_partner, true_and]
  refine ⟨?_, g.vertexMap_self (t, a), fun b => ?_⟩
  · have := g.partner_ne (t, a)
    rw [Ne, Prod.ext_iff] at this
    tauto
  · simp

/-- A list passes the test exactly when it is the list of a gluing. -/
theorem isGluingList_iff {c : List ℕ} :
    isGluingList c = true ↔ ∃ (n : ℕ) (g : TetrahedralGluing (Fin n)), g.numberList = c := by
  refine ⟨fun h => ?_, fun ⟨n, g, hg⟩ => hg ▸ isGluingList_numberList g⟩
  simp only [isGluingList, Bool.and_eq_true, beq_iff_eq, allBelow_iff_forall_fin, isFaceEntry,
    decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h
  obtain ⟨hlen, hface⟩ := h
  have hp := fun t a => (hface t a).2.1
  have hf := fun t a => (hface t a).2.2.1
  have hb := fun t a b => ((hface t a).2.2.2.2.2.2.2 b).1
  let p : Fin c.headI × Fin 4 → Fin c.headI × Fin 4 :=
    fun f => (⟨_, hp f.1 f.2⟩, ⟨_, hf f.1 f.2⟩)
  let v : Fin c.headI × Fin 4 → Fin 4 → Fin 4 := fun f b => ⟨_, hb f.1 f.2 b⟩
  have hpp : ∀ f, p (p f) = f := fun f =>
    Prod.ext (Fin.ext (hface f.1 f.2).2.2.2.1) (Fin.ext (hface f.1 f.2).2.2.2.2.1)
  have hvv : ∀ f b, v (p f) (v f b) = b := fun f b =>
    Fin.ext ((hface f.1 f.2).2.2.2.2.2.2.2 b).2
  let g : TetrahedralGluing (Fin c.headI) :=
    { partner := p
      vertexMap := fun f =>
        { toFun := v f
          invFun := v (p f)
          left_inv := hvv f
          right_inv := fun b => by simpa only [hpp] using hvv (p f) b }
      partner_partner := hpp
      partner_ne := fun f e => by
        rcases (hface f.1 f.2).2.2.2.2.2.1 with h | h
        · exact h (congrArg (fun x => x.1.val) e)
        · exact h (congrArg (fun x => x.2.val) e)
      vertexMap_self := fun f => Fin.ext (hface f.1 f.2).2.2.2.2.2.2.1
      vertexMap_partner := fun f => Equiv.ext fun b => rfl }
  refine ⟨c.headI, g, list_eq_of_entries (length_numberList g) hlen g.headI_numberList rfl ?_⟩
  intro t ht a ha k hk
  have hmark := markAt_numberList g ⟨t, ht⟩ ⟨a, ha⟩
  have h1 := g.partnerAt_numberList ⟨t, ht⟩ ⟨a, ha⟩
  have h2 := g.partnerFaceAt_numberList ⟨t, ht⟩ ⟨a, ha⟩
  have h3 := fun b => g.imageAt_numberList ⟨t, ht⟩ ⟨a, ha⟩ b
  have hm := (hface ⟨t, ht⟩ ⟨a, ha⟩).1
  simp only [markAt] at hmark hm
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ (3 ≤ k ∧ k < 7)) with rfl | rfl | rfl | h'
  · rw [Nat.add_zero]
    exact hmark.trans hm.symm
  · exact h1
  · exact h2
  · obtain ⟨b, hb', rfl⟩ : ∃ b, b < 4 ∧ k = 3 + b := ⟨k - 3, by omega, by omega⟩
    exact h3 ⟨b, hb'⟩

end Gluing

end NormalSurfaces

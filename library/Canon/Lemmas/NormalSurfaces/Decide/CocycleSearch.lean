/-
The search for an edge cocycle that is not exact.
-/
import Canon.Lemmas.NormalSurfaces.Crushing.Basic
import Canon.Lemmas.NormalSurfaces.Decide.Classes

/-!
# The check on cocycles from lists

An edge cocycle modulo `p` is given in each tetrahedron by its values at the corners, one number
below `p` for each of the `4 * n` corners, the value at an edge being the difference of those at
its ends.  So whether all cocycles are exact is decided by a search among finitely many lists.

## Main definitions and results

* `NormalSurfaces.hasExactCocyclesList`, with `NormalSurfaces.hasExactCocyclesList_iff`.
* `NormalSurfaces.hasExactSmallCocyclesList`, with
  `NormalSurfaces.hasExactSmallCocyclesList_iff`.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces

/-- The number at the corner `i` of the tetrahedron `t`. -/
def cornerValue (s : List ℕ) (t i : ℕ) : ℕ := s.getD (4 * t + i) 0

/-- At the edge `i j` of the face `a` the differences of the values agree with those in the
partner modulo `p`. -/
def isCocycleEdge (c : List ℕ) (p : ℕ) (s : List ℕ) (t a i j : ℕ) : Bool :=
  (i == a) || ((j == a) ||
    ((cornerValue s (partnerAt c t a) (imageAt c t a j) + cornerValue s t i) % p ==
      (cornerValue s (partnerAt c t a) (imageAt c t a i) + cornerValue s t j) % p))

/-- The differences at the ends of the edges agree across the faces modulo `p`. -/
def isCocycleList (c : List ℕ) (p : ℕ) (s : List ℕ) : Bool :=
  allBelow c.headI fun t => allBelow 4 fun a => allBelow 4 fun i => allBelow 4 fun j =>
    isCocycleEdge c p s t a i j

/-- At the corner `i` the numbers `u` agree with those across the face `a`, and differ from those
at `a` as the numbers `s` do, modulo `p`. -/
def isPrimitiveCorner (c : List ℕ) (p : ℕ) (s u : List ℕ) (t a i : ℕ) : Bool :=
  ((i == a) || (cornerValue u (partnerAt c t a) (imageAt c t a i) % p == cornerValue u t i % p))
    && ((cornerValue u t a + cornerValue s t i) % p == (cornerValue u t i + cornerValue s t a) % p)

/-- The numbers `u` agree at glued corners and have the differences of `s` modulo `p`. -/
def isPrimitiveList (c : List ℕ) (p : ℕ) (s u : List ℕ) : Bool :=
  allBelow c.headI fun t => allBelow 4 fun a => allBelow 4 fun i => isPrimitiveCorner c p s u t a i

/-- Every cocycle modulo `p` is exact. -/
def hasExactCocyclesList (c : List ℕ) (p : ℕ) : Bool :=
  (boxList (4 * c.headI) (p - 1)).all fun s => !isCocycleList c p s ||
    (boxList (4 * c.headI) (p - 1)).any fun u => isPrimitiveList c p s u

/-- Every cocycle modulo two and every one modulo three is exact. -/
def hasExactSmallCocyclesList (c : List ℕ) : Bool :=
  hasExactCocyclesList c 2 && hasExactCocyclesList c 3

section Primrec

variable {α : Type*} [Primcodable α]

/-- A corner value is primitive recursive. -/
theorem primrec_cornerValue {s : α → List ℕ} {t i : α → ℕ} (hs : Primrec s) (ht : Primrec t)
    (hi : Primrec i) : Primrec fun x => cornerValue (s x) (t x) (i x) :=
  (Primrec.list_getD 0).comp hs
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) ht) hi)

variable {c s u : α → List ℕ} {p t a i j : α → ℕ}

/-- The test at an edge is primitive recursive. -/
theorem primrec_isCocycleEdge (hc : Primrec c) (hp : Primrec p) (hs : Primrec s) (ht : Primrec t)
    (ha : Primrec a) (hi : Primrec i) (hj : Primrec j) :
    Primrec fun x => isCocycleEdge (c x) (p x) (s x) (t x) (a x) (i x) (j x) := by
  have hto : ∀ {v : α → ℕ}, Primrec v → Primrec fun x =>
      cornerValue (s x) (partnerAt (c x) (t x) (a x)) (imageAt (c x) (t x) (a x) (v x)) :=
    fun hv => primrec_cornerValue hs (primrec_gluingEntry hc ht ha (Primrec.const 1))
      (primrec_gluingEntry hc ht ha (Primrec.nat_add.comp (Primrec.const 3) hv))
  exact Primrec.or.comp (Primrec.beq.comp hi ha) (Primrec.or.comp (Primrec.beq.comp hj ha)
    (Primrec.beq.comp
      (Primrec.nat_mod.comp (Primrec.nat_add.comp (hto hj) (primrec_cornerValue hs ht hi)) hp)
      (Primrec.nat_mod.comp (Primrec.nat_add.comp (hto hi) (primrec_cornerValue hs ht hj)) hp)))

/-- The test at a corner is primitive recursive. -/
theorem primrec_isPrimitiveCorner (hc : Primrec c) (hp : Primrec p) (hs : Primrec s)
    (hu : Primrec u) (ht : Primrec t) (ha : Primrec a) (hi : Primrec i) :
    Primrec fun x => isPrimitiveCorner (c x) (p x) (s x) (u x) (t x) (a x) (i x) :=
  Primrec.and.comp (Primrec.or.comp (Primrec.beq.comp hi ha)
    (Primrec.beq.comp
      (Primrec.nat_mod.comp
        (primrec_cornerValue hu (primrec_gluingEntry hc ht ha (Primrec.const 1))
          (primrec_gluingEntry hc ht ha (Primrec.nat_add.comp (Primrec.const 3) hi))) hp)
      (Primrec.nat_mod.comp (primrec_cornerValue hu ht hi) hp)))
    (Primrec.beq.comp
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (primrec_cornerValue hu ht ha) (primrec_cornerValue hs ht hi)) hp)
      (Primrec.nat_mod.comp
        (Primrec.nat_add.comp (primrec_cornerValue hu ht hi) (primrec_cornerValue hs ht ha)) hp))

/-- The test for a cocycle is primitive recursive. -/
theorem primrec_isCocycleList (hc : Primrec c) (hp : Primrec p) (hs : Primrec s) :
    Primrec fun x => isCocycleList (c x) (p x) (s x) := by
  let f : (((α × ℕ) × ℕ) × ℕ) × ℕ → α := fun q => q.1.1.1.1
  have hf : Primrec f :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  exact primrec_allBelow (Primrec.list_headI.comp hc)
    (primrec_allBelow (α := α × ℕ) (Primrec.const 4)
      (primrec_allBelow (α := (α × ℕ) × ℕ) (Primrec.const 4)
        (primrec_allBelow (α := ((α × ℕ) × ℕ) × ℕ) (Primrec.const 4)
          (primrec_isCocycleEdge (hc.comp hf) (hp.comp hf) (hs.comp hf)
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
            Primrec.snd).to₂).to₂).to₂).to₂

/-- The test for a primitive is primitive recursive. -/
theorem primrec_isPrimitiveList (hc : Primrec c) (hp : Primrec p) (hs : Primrec s)
    (hu : Primrec u) : Primrec fun x => isPrimitiveList (c x) (p x) (s x) (u x) := by
  let f : ((α × ℕ) × ℕ) × ℕ → α := fun q => q.1.1.1
  have hf : Primrec f := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  exact primrec_allBelow (Primrec.list_headI.comp hc)
    (primrec_allBelow (α := α × ℕ) (Primrec.const 4)
      (primrec_allBelow (α := (α × ℕ) × ℕ) (Primrec.const 4)
        (primrec_isPrimitiveCorner (hc.comp hf) (hp.comp hf) (hs.comp hf) (hu.comp hf)
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
          Primrec.snd).to₂).to₂).to₂

/-- The check of all cocycles is primitive recursive. -/
theorem primrec_hasExactCocyclesList : Primrec₂ hasExactCocyclesList := by
  have hbox : Primrec fun q : List ℕ × ℕ => boxList (4 * q.1.headI) (q.2 - 1) :=
    primrec_boxList.comp (Primrec.nat_mul.comp (Primrec.const 4)
      (Primrec.list_headI.comp Primrec.fst)) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))
  have hco : Primrec fun q : (List ℕ × ℕ) × List ℕ => isCocycleList q.1.1 q.1.2 q.2 :=
    primrec_isCocycleList (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hpr : Primrec fun q : ((List ℕ × ℕ) × List ℕ) × List ℕ =>
      isPrimitiveList q.1.1.1 q.1.1.2 q.1.2 q.2 :=
    primrec_isPrimitiveList (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
  exact (primrec_list_all hbox (Primrec.or.comp (Primrec.not.comp hco)
    (primrec_list_any (hbox.comp Primrec.fst) hpr.to₂)).to₂).to₂

/-- The check of the small cocycles is primitive recursive. -/
theorem primrec_hasExactSmallCocyclesList : Primrec hasExactSmallCocyclesList :=
  Primrec.and.comp (primrec_hasExactCocyclesList.comp Primrec.id (Primrec.const 2))
    (primrec_hasExactCocyclesList.comp Primrec.id (Primrec.const 3))

end Primrec

variable {n : ℕ} {g : TetrahedralGluing (Fin n)}

/-- The list of a value at every corner. -/
def cornerList {p : ℕ} (w : Fin n → Fin 4 → ZMod p) : List ℕ :=
  (List.finRange n).flatMap fun t => List.ofFn fun i => (w t i).val

/-- The corner list has the values of the cochain at the corners. -/
theorem cornerValue_cornerList {p : ℕ} (w : Fin n → Fin 4 → ZMod p) (t : Fin n) (i : Fin 4) :
    cornerValue (cornerList w) t i = (w t i).val := by
  rw [cornerValue, cornerList, getD_flatMap_block _ 4 (fun a => by simp) _ t (by simp) i i.isLt,
    List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  simp

/-- The corner list is among the lists searched. -/
theorem cornerList_mem_boxList {p : ℕ} [NeZero p] (w : Fin n → Fin 4 → ZMod p) :
    cornerList w ∈ boxList (4 * g.numberList.headI) (p - 1) := by
  rw [headI_numberList, mem_boxList]
  refine ⟨by simp [cornerList, List.length_flatMap, mul_comm], fun v hv => ?_⟩
  simp only [cornerList, List.mem_flatMap, List.mem_ofFn] at hv
  obtain ⟨t, -, i, rfl⟩ := hv
  exact Nat.le_sub_one_of_lt (ZMod.val_lt _)

/-- Congruences of sums as equations between residues. -/
theorem add_mod_eq_add_mod_iff (p a b c d : ℕ) :
    (a + b) % p = (c + d) % p ↔ (a : ZMod p) + b = c + d := by
  rw [← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_natCast_iff']

/-- The test for a cocycle is correct. -/
theorem isCocycleList_iff (p : ℕ) (s : List ℕ) :
    isCocycleList g.numberList p s = true ↔ IsEdgeCocycle g fun (t : Fin n) (i j : Fin 4) =>
      (cornerValue s t j : ZMod p) - cornerValue s t i := by
  simp only [isCocycleList, isCocycleEdge, headI_numberList, allBelow_iff_forall_fin,
      Bool.or_eq_true,
    beq_iff_eq, g.partnerAt_numberList, g.imageAt_numberList, Fin.val_inj,
    add_mod_eq_add_mod_iff]
  refine ⟨fun h => ⟨fun t i j k => by abel, fun f i j hi hj => ?_⟩, fun h t a i j => ?_⟩
  · rcases h f.1 f.2 i j with e | e | e
    · exact absurd e hi
    · exact absurd e hj
    · rw [sub_eq_sub_iff_add_eq_add]
      exact e.trans (add_comm _ _)
  · rcases eq_or_ne i a with hi | hi
    · exact Or.inl hi
    rcases eq_or_ne j a with hj | hj
    · exact Or.inr (Or.inl hj)
    refine Or.inr (Or.inr ?_)
    have := h.glued (t, a) i j hi hj
    rw [sub_eq_sub_iff_add_eq_add] at this
    exact this.trans (add_comm _ _)

/-- The test for a primitive is correct. -/
theorem isPrimitiveList_iff (p : ℕ) (s u : List ℕ) :
    isPrimitiveList g.numberList p s u = true ↔
      (∀ (f : Fin n × Fin 4) (i : Fin 4), i ≠ f.2 →
        (cornerValue u (g.partner f).1 (g.vertexMap f i) : ZMod p) = cornerValue u f.1 i) ∧
      ∀ (t : Fin n) (i j : Fin 4), (cornerValue s t j : ZMod p) - cornerValue s t i =
        (cornerValue u t j : ZMod p) - cornerValue u t i := by
  simp only [isPrimitiveList, isPrimitiveCorner, headI_numberList, allBelow_iff_forall_fin,
      Bool.and_eq_true,
    Bool.or_eq_true, beq_iff_eq, g.partnerAt_numberList, g.imageAt_numberList, Fin.val_inj,
    add_mod_eq_add_mod_iff]
  constructor
  · intro h
    refine ⟨fun f i hi => ((ZMod.natCast_eq_natCast_iff' _ _ _).2
      ((h f.1 f.2 i).1.resolve_left hi)), fun t i j => ?_⟩
    rw [sub_eq_sub_iff_add_eq_add, ← (h t i j).2]
    abel
  · rintro ⟨h1, h2⟩ t a i
    refine ⟨(em (i = a)).imp id fun hi =>
      (ZMod.natCast_eq_natCast_iff' _ _ _).1 (h1 (t, a) i hi), ?_⟩
    have := h2 t a i
    rw [sub_eq_sub_iff_add_eq_add] at this
    rw [← this]
    abel

/-- **The search decides whether every cocycle modulo `p` is exact.** -/
theorem hasExactCocyclesList_iff (p : ℕ) [NeZero p] :
    hasExactCocyclesList g.numberList p = true ↔
      ∀ c : Fin n → Fin 4 → Fin 4 → ZMod p, IsEdgeCocycle g c → IsExactCocycle g c := by
  simp only [hasExactCocyclesList, List.all_eq_true, List.any_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', ← Bool.not_eq_true, isCocycleList_iff, isPrimitiveList_iff]
  constructor
  · intro h c hc
    have hcd : ∀ t i j, c t i j = c t 0 j - c t 0 i := fun t i j => by
      rw [← hc.add t 0 i j]
      abel
    have hval : (fun (t : Fin n) (i j : Fin 4) =>
        (cornerValue (cornerList fun t i => c t 0 i) t j : ZMod p) -
          cornerValue (cornerList fun t i => c t 0 i) t i) = c := by
      funext t i j
      rw [cornerValue_cornerList, cornerValue_cornerList, ZMod.natCast_zmod_val,
        ZMod.natCast_zmod_val, ← hcd]
    rcases h _ (cornerList_mem_boxList (g := g) fun t i => c t 0 i) with e | ⟨u, -, h1, h2⟩
    · exact absurd (hval.symm ▸ hc) e
    · exact ⟨fun t i => cornerValue u t i, h1, fun t i j =>
        (congrFun (congrFun (congrFun hval t) i) j).symm.trans (h2 t i j)⟩
  · intro h s _
    refine (em _).symm.imp id fun hc => ?_
    obtain ⟨u, h1, h2⟩ := h _ hc
    refine ⟨cornerList u, cornerList_mem_boxList u, fun f i hi => ?_, fun t i j => ?_⟩
    · simp only [cornerValue_cornerList, ZMod.natCast_zmod_val]
      exact h1 f i hi
    · simp only [cornerValue_cornerList, ZMod.natCast_zmod_val]
      exact h2 t i j

/-- **The check before a crushing step from the list.** -/
theorem hasExactSmallCocyclesList_iff :
    hasExactSmallCocyclesList g.numberList = true ↔ HasExactSmallCocycles g := by
  rw [hasExactSmallCocyclesList, Bool.and_eq_true, hasExactCocyclesList_iff,
    hasExactCocyclesList_iff, HasExactSmallCocycles]

end NormalSurfaces

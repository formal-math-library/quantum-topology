/-
Double covers of listed complexes, as lists.
-/
import Canon.Lemmas.NormalSurfaces.Decide.Classes
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSearch
import Canon.Manifold3.SphereRecognition
import Mathlib.Data.ZMod.Basic

/-!
# Double covers of listed complexes

A list of zeros and ones gives a value mod 2 to each pair of labels. When it is even on the
triangles of the listed members it gives a double cover: the vertex over the label `v` in the
sheet `i` has the label `2 * v + i`, and each member has two lifts, fixed by the sheet over its
head. The cocycles of a list form a finite list.

## Main definitions and results

* `NormalSurfaces.Haken.bitFun`, `isCocycleList`, `cocycleList`, `coverList`.
* `NormalSurfaces.Haken.exists_mem_cocycleList`: every cocycle is in the list.
* `NormalSurfaces.Haken.isTetrahedronList_coverList`.
-/

open NormalSurface Manifold3

namespace NormalSurfaces.Haken

/-- The bit of a pair of labels. -/
def edgeBit (N : ℕ) (s : List ℕ) (u v : ℕ) : ℕ := s.getD (N * u + v) 0 % 2

/-- The values mod 2 of the pairs of labels. -/
def bitFun (N : ℕ) (s : List ℕ) (u v : Fin N) : ZMod 2 := (edgeBit N s u v : ℕ)

variable (c : ℕ × List (List ℕ))

/-- The values are even on the triangles of the members. -/
def isCocycleList (s : List ℕ) : Bool :=
  c.2.all fun l => l.all fun u => l.all fun v => l.all fun w =>
    (edgeBit (c.1 + 1) s u v + edgeBit (c.1 + 1) s v w) % 2 == edgeBit (c.1 + 1) s u w

/-- The cocycles mod 2 on the members. -/
def cocycleList : List (List ℕ) :=
  (boxList ((c.1 + 1) * (c.1 + 1)) 1).filter (isCocycleList c)

/-- The lift of a member whose head lies in the sheet `i`. -/
def liftMember (s : List ℕ) (i : ℕ) (l : List ℕ) : List ℕ :=
  l.map fun v => 2 * v + (i + edgeBit (c.1 + 1) s l.headI v) % 2

/-- The double cover of a cocycle. -/
def coverList (s : List ℕ) : ℕ × List (List ℕ) :=
  (2 * c.1 + 1, c.2.flatMap fun l => [liftMember c s 0 l, liftMember c s 1 l])

variable {c}

/-- A cover has the lifts of the members. -/
theorem mem_coverList {s l' : List ℕ} :
    l' ∈ (coverList c s).2 ↔ ∃ l ∈ c.2, ∃ i < 2, l' = liftMember c s i l := by
  simp only [coverList, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨l, hl, rfl | rfl⟩ <;> exact ⟨l, hl, _, by norm_num, rfl⟩
  · rintro ⟨l, hl, i, hi, rfl⟩
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    exacts [⟨l, hl, Or.inl rfl⟩, ⟨l, hl, Or.inr rfl⟩]

/-- The values mod 2 of a listed cocycle add up on each triangle. -/
theorem bitFun_add_of_mem {s l : List ℕ} (hs : isCocycleList c s = true) (hl : l ∈ c.2)
    {u v w : Fin (c.1 + 1)} (hu : (u : ℕ) ∈ l) (hv : (v : ℕ) ∈ l) (hw : (w : ℕ) ∈ l) :
    bitFun (c.1 + 1) s u v + bitFun (c.1 + 1) s v w = bitFun (c.1 + 1) s u w := by
  simp only [isCocycleList, List.all_eq_true, beq_iff_eq] at hs
  have h := hs l hl u hu v hv w hw
  simp only [bitFun, ← Nat.cast_add]
  rw [← ZMod.natCast_mod, h]

/-- Every function of pairs mod 2 is read from a list of zeros and ones. -/
theorem exists_bitFun_eq {N : ℕ} (f : Fin N → Fin N → ZMod 2) :
    ∃ s ∈ boxList (N * N) 1, bitFun N s = f := by
  refine ⟨List.ofFn fun k : Fin (N * N) => (f (finProdFinEquiv.symm k).1
    (finProdFinEquiv.symm k).2).val, mem_boxList.2 ⟨List.length_ofFn, fun v hv => ?_⟩, ?_⟩
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hv
    exact Nat.le_of_lt_succ (ZMod.val_lt _)
  · funext u v
    have e : N * (u : ℕ) + v = (finProdFinEquiv (u, v) : ℕ) := by
      simp [finProdFinEquiv, add_comm]
    simp only [bitFun, edgeBit, e]
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using
      (finProdFinEquiv (u, v)).isLt), List.getElem_ofFn]
    simp only [Fin.eta, Equiv.symm_apply_apply, ZMod.natCast_mod, ZMod.natCast_val, ZMod.cast_id',
      id_eq]

/-- **Every cocycle is listed.** -/
theorem exists_mem_cocycleList (hc : ∀ l ∈ c.2, ∀ v ∈ l, v ≤ c.1)
    (f : Fin (c.1 + 1) → Fin (c.1 + 1) → ZMod 2)
    (hf : ∀ l ∈ c.2, ∀ u v w : Fin (c.1 + 1), (u : ℕ) ∈ l → (v : ℕ) ∈ l → (w : ℕ) ∈ l →
      f u v + f v w = f u w) :
    ∃ s ∈ cocycleList c, bitFun (c.1 + 1) s = f := by
  obtain ⟨s, hs, hbit⟩ := exists_bitFun_eq f
  refine ⟨s, List.mem_filter.2 ⟨hs, ?_⟩, hbit⟩
  simp only [isCocycleList, List.all_eq_true, beq_iff_eq]
  intro l hl u hu v hv w hw
  have h := hf l hl ⟨u, Nat.lt_succ_of_le (hc l hl u hu)⟩ ⟨v, Nat.lt_succ_of_le (hc l hl v hv)⟩
    ⟨w, Nat.lt_succ_of_le (hc l hl w hw)⟩ hu hv hw
  simp only [← hbit, bitFun, ← Nat.cast_add] at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  exact h.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ two_pos))

/-- **A cover is a list of tetrahedra.** -/
theorem isTetrahedronList_coverList (hc : IsTetrahedronList c) (s : List ℕ) :
    IsTetrahedronList (coverList c s) := by
  intro l' hl'
  obtain ⟨l, hl, i, -, rfl⟩ := mem_coverList.1 hl'
  obtain ⟨h4, hnd, hle⟩ := hc l hl
  refine ⟨by simp [liftMember, h4], hnd.map fun a b h => ?_, fun v hv => ?_⟩
  · omega
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have := hle u hu
    simp only [coverList]
    omega

section Computability

open Primrec

/-- The bit of a pair is primitive recursive. -/
theorem primrec_edgeBit {α : Type*} [Primcodable α] {N u v : α → ℕ} {s : α → List ℕ}
    (hN : Primrec N) (hs : Primrec s) (hu : Primrec u) (hv : Primrec v) :
    Primrec fun x => edgeBit (N x) (s x) (u x) (v x) :=
  nat_mod.comp ((list_getD 0).comp hs (nat_add.comp (nat_mul.comp hN hu) hv)) (const 2)

/-- The cocycles are primitive recursive. -/
theorem primrec_cocycleList : Primrec cocycleList := by
  have hn : Primrec fun c : ℕ × List (List ℕ) => c.1 + 1 := succ.comp fst
  refine primrec_list_filter (primrec_boxList.comp (nat_mul.comp hn hn) (const 1)) ?_
  have h0 : Primrec fun q : (((((ℕ × List (List ℕ)) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
      q.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hN := hn.comp (fst.comp h0)
  have hs := snd.comp h0
  have hu : Primrec fun q : (((((ℕ × List (List ℕ)) × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
      q.1.1.2 := snd.comp (fst.comp fst)
  have hbody := (Primrec.beq.comp (nat_mod.comp (nat_add.comp
    (primrec_edgeBit hN hs hu (snd.comp fst)) (primrec_edgeBit hN hs (snd.comp fst) snd))
    (const 2)) (primrec_edgeBit hN hs hu snd)).to₂
  exact primrec_list_all (snd.comp fst) (primrec_list_all snd (primrec_list_all (snd.comp fst)
    (primrec_list_all (snd.comp (fst.comp fst)) hbody).to₂).to₂).to₂

/-- The covers are primitive recursive. -/
theorem primrec_coverList : Primrec₂ coverList := by
  have hlift : ∀ i : ℕ, Primrec fun q : ((ℕ × List (List ℕ)) × List ℕ) × List ℕ =>
      liftMember q.1.1 q.1.2 i q.2 := fun i =>
    list_map snd (nat_add.comp (nat_mul.comp (const 2) snd) (nat_mod.comp (nat_add.comp (const i)
      (primrec_edgeBit (succ.comp (fst.comp (fst.comp (fst.comp fst))))
        (snd.comp (fst.comp fst)) (list_headI.comp (snd.comp fst)) snd)) (const 2))).to₂
  exact (Primrec.pair (nat_add.comp (nat_mul.comp (const 2) (fst.comp fst)) (const 1))
    (list_flatMap (snd.comp fst) (list_cons.comp (hlift 0)
      (list_cons.comp (hlift 1) (const []))).to₂)).to₂

end Computability

end NormalSurfaces.Haken

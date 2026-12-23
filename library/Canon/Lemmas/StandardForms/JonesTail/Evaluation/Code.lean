/-
Reading a diagram and the states on its darts from the list of numbers that records it.
-/
import Canon.Lemmas.ColoredJones.Tail.VertexStable
import Canon.Diagram.Isthmus
import Canon.Lemmas.Diagram.CodeWord
import Canon.Lemmas.StandardForms.JonesTail.Evaluation.Series

/-!
# A diagram read from its list of numbers

The darts of a diagram are the numbers below four times the number of crossings.  The arcs, the
over bits, the corners of the regions and the functions on darts with bounded values are read
from the list `Diagram.PD.codeList` by primitive recursive functions.

## Main definitions

* `StandardForms.JonesTail.boxLists`: the lists of a given length with bounded entries.
* `StandardForms.JonesTail.dartValue`, `StandardForms.JonesTail.dartValues`: functions on darts
  and lists.
-/

open Finset Diagram

namespace StandardForms.JonesTail

/-- The number of crossings of a recorded diagram. -/
def numCrossingsAt (l : List ℕ) : ℕ := l.headI

/-- The number of components without crossings. -/
def loopsAt (l : List ℕ) : ℕ := l.length - 1 - 5 * numCrossingsAt l

/-- The other end of the arc at the dart with number `x`. -/
def edgeAt (l : List ℕ) (x : ℕ) : ℕ := l.getD (1 + x) 0

/-- The over bit of a crossing. -/
def oddBit (l : List ℕ) (c : ℕ) : Bool := decide (l.getD (1 + 4 * numCrossingsAt l + c) 0 = 1)

/-- Whether the dart with number `x` is over. -/
def overAt (l : List ℕ) (x : ℕ) : Bool := decide (x % 2 = 1) == oddBit l (x / 4)

/-- The next dart at the crossing. -/
def rotAt (x : ℕ) : ℕ := 4 * (x / 4) + (x + 1) % 4

/-- The partner in the `B`-smoothing. -/
def bAt (l : List ℕ) (x : ℕ) : ℕ := if overAt l x then rotAt x else 4 * (x / 4) + (x + 3) % 4

/-- The next corner of a region. -/
def cornerAt (l : List ℕ) (x : ℕ) : ℕ := rotAt (edgeAt l x)

/-- Whether `y` is a corner of the region of `x`. -/
def sameRegion (l : List ℕ) (x y : ℕ) : Bool :=
  decide (y ∈ (List.range (4 * numCrossingsAt l + 1)).map fun k => (cornerAt l)^[k] x)

/-- The lists of length `k` with entries below `M`. -/
def boxLists (M : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | k + 1 => (List.range M).flatMap fun a => (boxLists M k).map fun L => a :: L

/-- The lists of the given length with entries below `M`. -/
theorem mem_boxLists {M : ℕ} : ∀ {k : ℕ} {L : List ℕ},
    L ∈ boxLists M k ↔ L.length = k ∧ ∀ a ∈ L, a < M
  | 0, L => by
    rw [boxLists, List.mem_singleton]
    exact ⟨fun h => by simp [h], fun h => List.length_eq_zero_iff.1 h.1⟩
  | k + 1, L => by
    cases L with
    | nil => simp [boxLists]
    | cons b L =>
      simp [boxLists, mem_boxLists (k := k)]
      tauto

/-- No list occurs twice. -/
theorem nodup_boxLists (M : ℕ) : ∀ k : ℕ, (boxLists M k).Nodup
  | 0 => by simp [boxLists]
  | k + 1 => by
    rw [boxLists, List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_boxLists M k).map fun _ _ h => (List.cons.inj h).2, ?_⟩
    refine List.nodup_range.imp fun hab L hL hL' => ?_
    simp only [List.mem_map] at hL hL'
    obtain ⟨L₁, -, rfl⟩ := hL
    obtain ⟨L₂, -, h⟩ := hL'
    exact hab (List.cons.inj h).1.symm

/-- The function on darts given by a list. -/
def dartValue (D : PD) (L : List ℕ) (d : D.Dart) : ℕ := L.getD (D.dartIndex d) 0

/-- The list of a function on darts. -/
def dartValues (D : PD) (m : D.Dart → ℕ) : List ℕ := D.dartList.map m

variable (D : PD)

/-- The number of crossings is read back. -/
theorem numCrossingsAt_codeList : numCrossingsAt D.codeList = D.numCrossings := rfl

/-- The number of components without crossings is read back. -/
theorem loopsAt_codeList : loopsAt D.codeList = D.loops := by
  rw [loopsAt, numCrossingsAt_codeList, PD.CodeWord.length_codeList]
  omega

/-- The arcs are read back. -/
theorem edgeAt_dartIndex (d : D.Dart) :
    edgeAt D.codeList (D.dartIndex d) = D.dartIndex (D.edge d) := by
  rw [edgeAt, List.getD_eq_getElem?_getD, PD.CodeWord.getElem?_edge]
  rfl

/-- The over bits are read back. -/
theorem oddBit_codeList (c : D.Crossing) : oddBit D.codeList c.val = D.oddOver c := by
  rw [oddBit, numCrossingsAt_codeList, List.getD_eq_getElem?_getD, PD.CodeWord.getElem?_oddOver]
  cases D.oddOver c <;> rfl

/-- The crossing of a number. -/
theorem dartIndex_div (d : D.Dart) : D.dartIndex d / 4 = d.1.val := by
  have := ZMod.val_lt d.2
  change (4 * d.1.val + d.2.val) / 4 = _
  omega

/-- The next dart is read back. -/
theorem rotAt_dartIndex (d : D.Dart) : rotAt (D.dartIndex d) = D.dartIndex (D.rot d) := by
  obtain ⟨c, i⟩ := d
  rw [rotAt, dartIndex_div]
  change 4 * c.val + (4 * c.val + i.val + 1) % 4 = 4 * c.val + (i + 1).val
  rw [ZMod.val_add, show (1 : ZMod 4).val = 1 from rfl]
  omega

/-- Over and under are read back. -/
theorem overAt_dartIndex (d : D.Dart) : overAt D.codeList (D.dartIndex d) = D.isOver d := by
  obtain ⟨c, i⟩ := d
  rw [overAt, dartIndex_div, oddBit_codeList, D.isOver_eq c i]
  congr 1
  have key : ∀ j : ZMod 4, decide (j.val % 2 = 1) = decide (j = 1 ∨ j = 3) := by decide
  rw [← key i]
  change decide ((4 * c.val + i.val) % 2 = 1) = _
  congr 2
  omega

/-- The partner in the `B`-smoothing is read back. -/
theorem bAt_dartIndex (d : D.Dart) :
    bAt D.codeList (D.dartIndex d) = D.dartIndex (D.bPartner d) := by
  rw [bAt, overAt_dartIndex, rotAt_dartIndex, dartIndex_div, PD.bPartner, PD.smooth]
  obtain ⟨c, i⟩ := d
  cases D.isOver (c, i)
  · simp only [Bool.false_eq_true, if_false]
    change 4 * c.val + (4 * c.val + i.val + 3) % 4 = 4 * c.val + (i - 1).val
    rw [show i - 1 = i + 3 by revert i; decide, ZMod.val_add, show (3 : ZMod 4).val = 3 from rfl]
    omega
  · rfl

/-- The next corner is read back. -/
theorem cornerAt_dartIndex (d : D.Dart) :
    cornerAt D.codeList (D.dartIndex d) = D.dartIndex (D.nextCorner d) := by
  rw [cornerAt, edgeAt_dartIndex, rotAt_dartIndex]
  rfl

/-- The corners of a region are read back. -/
theorem sameRegion_dartIndex (d e : D.Dart) :
    sameRegion D.codeList (D.dartIndex d) (D.dartIndex e) = true ↔ D.nextCorner.SameCycle d e := by
  have hit : ∀ k : ℕ, (cornerAt D.codeList)^[k] (D.dartIndex d) =
      D.dartIndex ((D.nextCorner ^ k) d) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, cornerAt_dartIndex, pow_succ', Equiv.Perm.mul_apply]
  rw [sameRegion, decide_eq_true_iff, numCrossingsAt_codeList]
  simp only [List.mem_map, List.mem_range, hit]
  constructor
  · rintro ⟨k, -, hk⟩
    rw [← PD.CodeWord.dartIndex_inj D hk]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)
  · intro h
    by_cases hd : D.nextCorner d = d
    · obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      refine ⟨0, Nat.succ_pos _, ?_⟩
      simp [Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hd k]
    · obtain ⟨k, hk, hk'⟩ := Equiv.Perm.SameCycle.exists_pow_eq_of_mem_support h
        (Equiv.Perm.mem_support.2 hd)
      refine ⟨k, ?_, by rw [hk']⟩
      have h1 : (D.nextCorner.cycleOf d).support.card ≤ Fintype.card D.Dart := card_le_univ _
      have h2 : Fintype.card D.Dart = 4 * D.numCrossings := by
        simp [PD.Dart, PD.Crossing, mul_comm]
      omega

/-- A sum over the darts, by their numbers. -/
theorem sum_dart {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ d : D.Dart, f (D.dartIndex d) = ((List.range (4 * D.numCrossings)).map f).sum := by
  rw [← PD.CodeWord.map_dartIndex D, List.map_map]
  have hn : D.dartList.Nodup := by
    refine List.Nodup.of_map D.dartIndex ?_
    rw [PD.CodeWord.map_dartIndex]
    exact List.nodup_range
  rw [← List.sum_toFinset _ hn]
  refine sum_congr ?_ fun _ _ => rfl
  refine (eq_univ_of_forall fun d => ?_).symm
  have hd : D.dartIndex d ∈ D.dartList.map D.dartIndex := by
    rw [PD.CodeWord.map_dartIndex, List.mem_range]
    exact PD.CodeWord.dartIndex_lt D d
  obtain ⟨e, he, hde⟩ := List.mem_map.1 hd
  rw [List.mem_toFinset, ← PD.CodeWord.dartIndex_inj D hde]
  exact he

/-- A sum over the crossings, by their numbers. -/
theorem sum_crossing {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∑ c : D.Crossing, f c.val = ((List.range D.numCrossings).map f).sum := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  exact Fin.sum_univ_eq_sum_range f D.numCrossings

/-- A product over the darts, by their numbers. -/
theorem prod_map_range_dart {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∏ d : D.Dart, f (D.dartIndex d) = ((List.range (4 * D.numCrossings)).map f).prod :=
  sum_dart D (M := Additive M) fun x => Additive.ofMul (f x)

/-- Every number below the bound is that of a dart. -/
theorem exists_dartIndex_eq {x : ℕ} (hx : x < 4 * D.numCrossings) :
    ∃ d : D.Dart, D.dartIndex d = x := by
  have : x ∈ D.dartList.map D.dartIndex := by
    rw [PD.CodeWord.map_dartIndex]
    exact List.mem_range.2 hx
  obtain ⟨d, -, hd⟩ := List.mem_map.1 this
  exact ⟨d, hd⟩

/-- The list of a function gives it back. -/
theorem dartValue_dartValues (m : D.Dart → ℕ) (d : D.Dart) :
    dartValue D (dartValues D m) d = m d := by
  have hk := PD.CodeWord.dartIndex_lt D d
  have hlen : D.dartIndex d < D.dartList.length := (PD.CodeWord.length_dartList D).symm ▸ hk
  have hd : D.dartList[D.dartIndex d] = d := PD.CodeWord.dartIndex_inj D (by
    have := congrArg (fun l => l[D.dartIndex d]?) (PD.CodeWord.map_dartIndex D)
    simpa [hlen, hk] using this)
  simp [dartValue, dartValues, List.getD_eq_getElem?_getD, hlen, hd]

/-- The functions with values below `M` are those of the bounded lists. -/
theorem dartValues_mem_boxLists {M : ℕ} (m : D.Dart → ℕ) (h : ∀ d, m d < M) :
    dartValues D m ∈ boxLists M (4 * D.numCrossings) := by
  rw [mem_boxLists, dartValues, List.length_map, PD.CodeWord.length_dartList]
  exact ⟨rfl, fun a ha => by obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha; exact h d⟩

/-- A bounded list is the list of its function. -/
theorem dartValues_dartValue {M : ℕ} {L : List ℕ} (h : L ∈ boxLists M (4 * D.numCrossings)) :
    dartValues D (dartValue D L) = L := by
  rw [mem_boxLists] at h
  have e : dartValues D (dartValue D L) =
      (List.range (4 * D.numCrossings)).map fun x => L.getD x 0 := by
    rw [← PD.CodeWord.map_dartIndex, List.map_map]
    rfl
  rw [e]
  refine List.ext_getElem (by simp [h.1]) fun x h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, h2]

/-! ### Primitive recursion -/

open Primrec

variable {α : Type*} [Primcodable α]

/-- The number of crossings is primitive recursive. -/
theorem primrec_numCrossingsAt : Primrec numCrossingsAt := list_headI

/-- The number of loops is primitive recursive. -/
theorem primrec_loopsAt : Primrec loopsAt :=
  nat_sub.comp (nat_sub.comp list_length (const 1))
    (nat_mul.comp (const 5) primrec_numCrossingsAt)

/-- An entry of a list of numbers. -/
theorem primrec_natGetD {f : α → List ℕ} {g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a).getD (g a) 0 :=
  (list_getD (0 : ℕ)).comp hf hg

/-- The arcs are primitive recursive. -/
theorem primrec_edgeAt : Primrec₂ edgeAt :=
  (primrec_natGetD fst (nat_add.comp (const 1) snd)).to₂

/-- The next dart is primitive recursive. -/
theorem primrec_rotAt : Primrec rotAt :=
  nat_add.comp (nat_mul.comp (const 4) (nat_div.comp Primrec.id (const 4)))
    (nat_mod.comp (succ.comp Primrec.id) (const 4))

/-- The over bits are primitive recursive. -/
theorem primrec_oddBit : Primrec₂ oddBit :=
  ((Primrec.eq.comp (primrec_natGetD fst (nat_add.comp
    (nat_add.comp (const 1) (nat_mul.comp (const 4) (primrec_numCrossingsAt.comp fst))) snd))
      (const 1)).decide).to₂

/-- Over and under are primitive recursive. -/
theorem primrec_overAt : Primrec₂ overAt :=
  (Primrec.beq.comp ((Primrec.eq.comp (nat_mod.comp snd (const 2)) (const 1)).decide)
    (primrec_oddBit.comp fst (nat_div.comp snd (const 4)))).to₂

/-- The partner in the `B`-smoothing is primitive recursive. -/
theorem primrec_bAt : Primrec₂ bAt :=
  (Primrec.ite (Primrec.eq.comp (primrec_overAt.comp fst snd) (const true))
    (primrec_rotAt.comp snd)
    (nat_add.comp (nat_mul.comp (const 4) (nat_div.comp snd (const 4)))
      (nat_mod.comp (nat_add.comp snd (const 3)) (const 4)))).to₂

/-- The next corner is primitive recursive. -/
theorem primrec_cornerAt : Primrec₂ cornerAt := (primrec_rotAt.comp primrec_edgeAt).to₂

/-- The regions are primitive recursive. -/
theorem primrec_sameRegion :
    Primrec fun q : List ℕ × ℕ × ℕ => sameRegion q.1 q.2.1 q.2.2 := by
  have hit : Primrec₂ fun (q : List ℕ × ℕ × ℕ) (k : ℕ) => (cornerAt q.1)^[k] q.2.1 :=
    (nat_iterate snd (fst.comp (snd.comp fst))
      (primrec_cornerAt.comp (fst.comp (fst.comp fst)) snd).to₂).to₂
  have hm : PrimrecRel fun (L : List ℕ) (y : ℕ) => ∃ a ∈ L, a = y :=
    PrimrecRel.exists_mem_list Primrec.eq
  exact ((hm.comp (primrec_mapRange (succ.comp (nat_mul.comp (const 4)
    (primrec_numCrossingsAt.comp fst))) hit) (snd.comp snd)).decide).of_eq fun q => by
      simp [sameRegion]

/-- The bounded lists are primitive recursive. -/
theorem primrec_boxLists : Primrec₂ boxLists := by
  have hrec : ∀ M k, boxLists M k = Nat.rec (motive := fun _ => List (List ℕ)) [[]]
      (fun _ R => (List.range M).flatMap fun a => R.map fun L => a :: L) k := by
    intro M k
    induction k with
    | zero => rfl
    | succ k ih => simp only [boxLists, ih]
  have hstep : Primrec₂ fun (q : ℕ × ℕ) (p : ℕ × List (List ℕ)) =>
      (List.range q.1).flatMap fun a => p.2.map fun L => a :: L :=
    (list_flatMap (list_range.comp (fst.comp fst))
      (list_map (snd.comp (snd.comp fst)) (list_cons.comp (snd.comp fst) snd).to₂).to₂).to₂
  exact ((nat_rec' snd (const [[]]) hstep).of_eq fun q => (hrec q.1 q.2).symm).to₂

end StandardForms.JonesTail

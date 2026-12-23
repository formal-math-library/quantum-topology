/-
Chord diagrams given by matchings of points on a line and by Gauss codes.
-/
import Canon.Lemmas.FiniteTypeBound.FootMoves

/-!
# Linear chord diagrams and Gauss codes

A chord diagram on a circle is given in two ways: as a linear chord diagram, a matching of the
points `0, …, 2n - 1` on a line, up to the place where the circle is cut, and as a Gauss code up to
rotation and the names of the chords. Here the two are compared, together with the four-term
relations and the isolated chords.

## Main definitions

* `SharedLemmasB.ChordCodes.Reads w D`: the word `w` names the chords met along the line of `D`.
* `SharedLemmasB.ChordCodes.ofCode`: the class of linear chord diagrams of a diagram on a circle.

## Main results

* `SharedLemmasB.ChordCodes.circleClass_eq_of_isCutShift`: the cuts of one circle have one class.
* `SharedLemmasB.ChordCodes.isFourTerm_iff`: the diagrams of a four-term quadruple differ in the
  place of one endpoint.
* `SharedLemmasB.ChordCodes.circleClass_isFourTerm`: Gauss codes respect the four-term relations of
  linear diagrams.
* `SharedLemmasB.ChordCodes.exists_linearMap_space`, `exists_linearMap_reducedSpace`: a function that
  respects the relations of linear diagrams respects those of Gauss codes.
-/

noncomputable section

namespace SharedLemmasB.ChordCodes

open LinearChordDiagram
open ChordDiagram (IsCode OnCircles Space ReducedSpace insertAt fourTerm oneTerm)

/-- The word `w` reads the linear chord diagram `D`: it has one letter for each endpoint, and two
endpoints have the same letter exactly when they belong to one chord. -/
def Reads (w : Fin 1 → List ℕ) (D : LinearChordDiagram) : Prop :=
  (w 0).length = 2 * D.degree ∧ ∀ i < 2 * D.degree, ∀ j < 2 * D.degree,
    ((w 0)[i]? = (w 0)[j]? ↔ j = i ∨ j = D.pair i)

variable {w : Fin 1 → List ℕ} {D E : LinearChordDiagram}

/-- The word of a naming of the chords reads the diagram. -/
theorem reads_namedWord {f : ℕ → ℕ} (hf : D.IsNaming f) : Reads (D.namedWord f) D := by
  refine ⟨by simp [namedWord], fun i hi j hj => ?_⟩
  rw [← hf i hi j hj]
  simp [namedWord, hi, hj]

/-- A word that reads a diagram is the word of a naming. -/
theorem Reads.exists_isNaming (h : Reads w D) : ∃ f, D.IsNaming f ∧ D.namedWord f = w := by
  refine ⟨fun j => (w 0).getD j 0, fun i hi j hj => ?_, funext fun c => ?_⟩
  · rw [← h.2 i hi j hj]
    simp [List.getD_eq_getElem?_getD, h.1, hi, hj]
  · obtain rfl : c = 0 := Subsingleton.elim c 0
    refine List.ext_getElem (by simp [namedWord, h.1]) fun j h1 h2 => ?_
    simp [namedWord, h2]

/-- The class of a linear chord diagram is the class of every word that reads it. -/
theorem Reads.circleClass_eq (R : Type*) [CommRing R] (h : Reads w D) :
    D.circleClass R = Space.ofWords R w := by
  obtain ⟨f, hf, rfl⟩ := h.exists_isNaming
  exact circleClass_eq_ofWords hf

/-- Every Gauss code reads a linear chord diagram. -/
theorem exists_reads (hw : IsCode w) : ∃ D, Reads w D := by
  classical
  have hc : ∀ j : Fin (w 0).length, ∃ q : Fin (w 0).length, q ≠ j ∧
      ∀ x : Fin (w 0).length, (w 0)[x] = (w 0)[j] ↔ x = j ∨ x = q := by
    intro j
    have h := hw 0 (w 0)[j] (List.getElem_mem _)
    rw [Fin.sum_univ_one, ← ChordDiagram.card_filter_getElem_eq_count, Finset.card_eq_two] at h
    obtain ⟨a, b, hab, h⟩ := h
    have hm : ∀ x : Fin (w 0).length, (w 0)[x] = (w 0)[j] ↔ x = a ∨ x = b := fun x => by
      simpa using Finset.ext_iff.1 h x
    rcases (hm j).1 rfl with rfl | rfl
    · exact ⟨b, hab.symm, hm⟩
    · exact ⟨a, hab, fun x => (hm x).trans or_comm⟩
  choose q hne hq using hc
  have hqq : ∀ j, q (q j) = j := fun j => by
    have h := (hq j (q j)).2 (Or.inr rfl)
    exact (((hq (q j) j).1 h.symm).resolve_left (hne j).symm).symm
  have heven : 2 * ((w 0).length / 2) = (w 0).length := by
    have h := ChordDiagram.IsCode.length_flat hw
    rw [ChordDiagram.flat_fin_one] at h
    omega
  refine ⟨⟨(w 0).length / 2, fun j => if h : j < (w 0).length then q ⟨j, h⟩ else j, fun j => ?_,
    fun j => ?_⟩, heven.symm, fun i hi j hj => ?_⟩
  · by_cases h : j < (w 0).length
    · simp [h, hqq]
    · simp [h]
  · rw [heven]
    by_cases h : j < (w 0).length
    · rw [dif_pos h]
      exact ⟨fun e => absurd (Fin.ext e) (hne ⟨j, h⟩), fun e => absurd e (not_le.2 h)⟩
    · rw [dif_neg h]
      exact ⟨fun _ => not_lt.1 h, fun _ => rfl⟩
  · rw [heven] at hi hj
    have := hq ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Fin.ext_iff] at this
    simp only [hi, hj, List.getElem?_eq_getElem, Option.some.injEq, dif_pos]
    exact eq_comm.trans this

/-- A word that reads a linear chord diagram is a Gauss code. -/
theorem Reads.isCode (h : Reads w D) : IsCode w := by
  obtain ⟨f, hf, rfl⟩ := h.exists_isNaming
  exact isCode_namedWord hf

/-- A word reads only one linear chord diagram. -/
theorem Reads.eq (h : Reads w D) (h' : Reads w E) : D = E := by
  have hd : D.degree = E.degree := by
    have := h.1.symm.trans h'.1
    omega
  refine LinearChordDiagram.ext hd (funext fun i => ?_)
  by_cases hi : i < 2 * D.degree
  · have hj := D.pair_lt_numFeet hi
    exact ((h'.2 i (hd ▸ hi) _ (hd ▸ hj)).1 ((h.2 i hi _ hj).2 (Or.inr rfl))).resolve_left
      (D.pair_ne_of_lt hi)
  · rw [(D.pair_eq_self i).2 (not_lt.1 hi), (E.pair_eq_self i).2 (hd ▸ not_lt.1 hi)]

/-- If a word reads `D`, then the word with its first letter put at the end reads the diagram that
is cut one endpoint later. -/
theorem Reads.isCutShift_iff (h : Reads w D) :
    IsCutShift D E ↔ Reads (fun c => (w c).rotate 1) E := by
  by_cases hd : E.degree = D.degree
  swap
  · refine ⟨fun h' => absurd h'.1 hd, fun h' => absurd ?_ hd⟩
    have := h'.1
    rw [List.length_rotate, h.1] at this
    omega
  have key : ∀ j < 2 * D.degree, ∀ p < 2 * D.degree, (j + 1) % (2 * D.degree) = p ↔
      j = (p + (2 * D.degree - 1)) % (2 * D.degree) := fun j hj p hp => by
    have e₁ : (j + 1) % (2 * D.degree) = if j + 1 = 2 * D.degree then 0 else j + 1 := by
      split_ifs with e
      · rw [e, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    have e₂ : (p + (2 * D.degree - 1)) % (2 * D.degree) =
        if p = 0 then 2 * D.degree - 1 else p - 1 := by
      split_ifs with e
      · rw [e, zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      · rw [show p + (2 * D.degree - 1) = p - 1 + 2 * D.degree by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
    rw [e₁, e₂]
    split_ifs <;> omega
  have hlt : ∀ j < 2 * D.degree, (j + 1) % (2 * D.degree) < 2 * D.degree := fun j hj =>
    Nat.mod_lt _ (by omega)
  have hread : ∀ i < 2 * D.degree, ∀ j < 2 * D.degree,
      (((w 0).rotate 1)[i]? = ((w 0).rotate 1)[j]? ↔
        j = i ∨ j = (D.pair ((i + 1) % (2 * D.degree)) + (2 * D.degree - 1)) % (2 * D.degree)) :=
    fun i hi j hj => by
      rw [List.getElem?_rotate (h.1 ▸ hi), List.getElem?_rotate (h.1 ▸ hj), h.1,
        h.2 _ (hlt i hi) _ (hlt j hj), key j hj _ (hlt i hi),
        key j hj _ (D.pair_lt_numFeet (hlt i hi)), ← (key i hi _ (hlt i hi)).1 rfl]
  constructor
  · refine fun h' => ⟨by rw [List.length_rotate, h.1, hd], fun i hi j hj => ?_⟩
    rw [hd] at hi hj
    rw [hread i hi j hj, h'.2 i hi]
  · refine fun h' => ⟨hd, fun i hi => ?_⟩
    have hj := E.pair_lt_numFeet (hd.symm ▸ hi)
    exact ((hread i hi _ (hd ▸ hj)).1 ((h'.2 i (hd.symm ▸ hi) _ hj).2 (Or.inr rfl))).resolve_left
      (E.pair_ne_of_lt (hd.symm ▸ hi))

/-- If a word reads `D` and a rotated word reads `E`, then `D` and `E` are cuts of one circle. -/
theorem Reads.mk_eq_mk (h : Reads w D) {k : ℕ} (h' : Reads (fun c => (w c).rotate k) E) :
    ChordDiagram.mk D = ChordDiagram.mk E := by
  induction k generalizing E with
  | zero => rw [h.eq (by simpa using h')]
  | succ k ih =>
    obtain ⟨F, hF⟩ := exists_reads (h.isCode.rotate fun _ => k)
    exact (ih hF).trans (Quot.sound (hF.isCutShift_iff.2 (by simpa only [List.rotate_rotate])))

/-- The class of a linear chord diagram does not depend on the place where the circle is cut. -/
theorem circleClass_eq_of_isCutShift (R : Type*) [CommRing R] (h : IsCutShift D E) :
    D.circleClass R = E.circleClass R := by
  have hD := reads_namedWord D.isNaming_min
  rw [hD.circleClass_eq R, (hD.isCutShift_iff.1 h).circleClass_eq R]
  exact (Space.ofWords_of_isRotated R fun c => ⟨1, rfl⟩).symm

/-- Renaming the chords keeps the diagram that a word reads. -/
theorem Reads.map (h : Reads w D) {g : ℕ → ℕ}
    (hg : ∀ a ∈ ChordDiagram.flat w, ∀ b ∈ ChordDiagram.flat w, g a = g b → a = b) :
    Reads (fun c => (w c).map g) D := by
  refine ⟨by rw [List.length_map, h.1], fun i hi j hj => ?_⟩
  rw [← h.2 i hi j hj]
  have hi' : i < (w 0).length := h.1 ▸ hi
  have hj' : j < (w 0).length := h.1 ▸ hj
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj',
    Option.map_some, Option.some.injEq]
  exact ⟨hg _ (ChordDiagram.mem_flat.2 ⟨0, List.getElem_mem _⟩) _
    (ChordDiagram.mem_flat.2 ⟨0, List.getElem_mem _⟩), congrArg g⟩

/-- The class of the linear chord diagrams that the codes of a diagram on a circle read. -/
def ofCode : OnCircles 1 → ChordDiagram :=
  OnCircles.lift fun w => open Classical in
    if h : IsCode w then .mk (exists_reads h).choose else .mk .empty

/-- The class of a chord diagram is that of a linear chord diagram which one of its codes reads. -/
theorem ofCode_mk (h : Reads w D) (hw : IsCode w) :
    ofCode (OnCircles.mk w hw) = ChordDiagram.mk D := by
  have key : ∀ {v : Fin 1 → List ℕ} {E : LinearChordDiagram} (hv : IsCode v), Reads v E →
      (open Classical in if h : IsCode v then ChordDiagram.mk (exists_reads h).choose
        else .mk .empty) = ChordDiagram.mk E := fun {v E} hv hE => by
    rw [dif_pos hv]
    exact (exists_reads hv).choose_spec.mk_eq_mk (k := 0) (by simpa using hE)
  refine (OnCircles.lift_mk _ (fun v r hv => ?_) (fun v g hv hg => ?_) hw).trans (key hw h)
  · obtain ⟨E, hE⟩ := exists_reads hv
    obtain ⟨F, hF⟩ := exists_reads (hv.rotate r)
    have hr : (fun c => (v c).rotate (r c)) = fun c => (v c).rotate (r 0) :=
      funext fun c => by rw [Subsingleton.elim c 0]
    rw [key (hv.rotate r) hF, key hv hE]
    exact (hE.mk_eq_mk (hr ▸ hF)).symm
  · obtain ⟨E, hE⟩ := exists_reads hv
    rw [key (hv.map g hg) (hE.map hg), key hv hE]

/-- If a word with the letter `b` put in at the place `i` reads `D`, then with `b` put in at the
place `t` it reads the diagram in which the endpoint `i` is moved to the place `t`. -/
theorem Reads.moveFoot {i t b : ℕ} (h : Reads (insertAt w 0 i b) D) (hi : i < 2 * D.degree)
    (ht : t < 2 * D.degree) : Reads (insertAt w 0 t b) (D.moveFoot i t) := by
  have hl : (w 0).length + 1 = 2 * D.degree := by
    have := h.1
    rw [insertAt, Function.update_self, List.length_insertIdx] at this
    split_ifs at this with hle
    · exact this
    · omega
  have hget : ∀ x, (insertAt w 0 t b 0)[x]? = (insertAt w 0 i b 0)[moveFun t i x]? := fun x => by
    simp only [insertAt, Function.update_self, List.getElem?_insertIdx, moveFun]
    split_ifs <;> first | omega | rfl
  have hlt : ∀ x < 2 * D.degree, moveFun t i x < 2 * D.degree := fun x hx => by
    unfold moveFun
    split_ifs <;> omega
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [insertAt, Function.update_self, List.length_insertIdx_of_le_length (by omega), hl,
      degree_moveFoot]
  · rw [degree_moveFoot] at hx hy
    rw [hget, hget, h.2 _ (hlt x hx) _ (hlt y hy), pair_moveFoot D hi ht]
    constructor
    · rintro (e | e)
      · exact Or.inl (by rw [← moveFun_moveFun t i y, e, moveFun_moveFun])
      · exact Or.inr (by rw [← moveFun_moveFun t i y, e])
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (moveFun_moveFun i t _)

/-- The four diagrams of a four-term quadruple differ in one endpoint, which stands just before and
just after the two endpoints of a chord. -/
theorem isFourTerm_iff {D₁ D₂ D₃ D₄ : LinearChordDiagram} : IsFourTerm D₁ D₂ D₃ D₄ ↔
    ∃ i p, i + 1 < p ∧ p < 2 * D₁.degree ∧ D₁.pair (i + 1) = p ∧ D₂ = D₁.moveFoot i (i + 1) ∧
      D₃ = D₁.moveFoot i (p - 1) ∧ D₄ = D₁.moveFoot i p := by
  have swap_eq : ∀ q y, moveFun q (q + 1) y = Equiv.swap q (q + 1) y := fun q y => by
    simp only [moveFun, Equiv.swap_apply_def]
    split_ifs <;> omega
  have swap_eq' : ∀ q y, moveFun (q + 1) q y = Equiv.swap q (q + 1) y := fun q y => by
    simp only [moveFun, Equiv.swap_apply_def]
    split_ifs <;> omega
  have key : ∀ i p, i + 1 < p → p < 2 * D₁.degree →
      (∀ x, (D₁.moveFoot i (i + 1)).pair x =
        Equiv.swap (i + 1 - 1) (i + 1) (D₁.pair (Equiv.swap (i + 1 - 1) (i + 1) x))) ∧
      (∀ x, (D₁.moveFoot i (p - 1)).pair x =
        (fun j => if j = i + 1 - 1 then p - 1 else if i + 1 ≤ j ∧ j < p then j - 1 else j)
          (D₁.pair (if x = p - 1 then i + 1 - 1
            else if i + 1 - 1 ≤ x ∧ x < p - 1 then x + 1 else x))) ∧
      ∀ x, (D₁.moveFoot i p).pair x =
        Equiv.swap (p - 1) p ((D₁.moveFoot i (p - 1)).pair (Equiv.swap (p - 1) p x)) := by
    intro i p hip hp
    obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · rw [pair_moveFoot D₁ (by omega) (by omega), swap_eq, swap_eq', Nat.add_sub_cancel]
    · rw [pair_moveFoot D₁ (by omega) (by omega)]
      have e : ∀ y, moveFun i (q + 1 - 1) y = if y = i + 1 - 1 then q + 1 - 1 else
          if i + 1 ≤ y ∧ y < q + 1 then y - 1 else y := fun y => by
        unfold moveFun
        split_ifs <;> omega
      have e' : ∀ y, moveFun (q + 1 - 1) i y = if y = q + 1 - 1 then i + 1 - 1 else
          if i + 1 - 1 ≤ y ∧ y < q + 1 - 1 then y + 1 else y := fun y => by
        unfold moveFun
        split_ifs <;> omega
      rw [e, e']
    · rw [Nat.add_sub_cancel, ← moveFoot_moveFoot D₁ (i := i) (t := q) (by omega) (by omega) hp,
        pair_moveFoot (D₁.moveFoot i q) (by rw [degree_moveFoot]; omega) hp, swap_eq, swap_eq']
  constructor
  · rintro ⟨d₂, d₃, d₄, a, p, ha, hap, hp, h₂, h₃, h₄⟩
    obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
    have hlt : p < 2 * D₁.degree := by
      by_contra hlt
      have := (D₁.pair_eq_self p).2 (not_lt.1 hlt)
      rw [← hp, D₁.pair_pair, hp] at this
      omega
    obtain ⟨k₂, k₃, k₄⟩ := key i p hap hlt
    obtain rfl : D₃ = D₁.moveFoot i (p - 1) :=
      LinearChordDiagram.ext d₃ (funext fun x => (h₃ x).trans (k₃ x).symm)
    exact ⟨i, p, hap, hlt, hp,
      LinearChordDiagram.ext d₂ (funext fun x => (h₂ x).trans (k₂ x).symm), rfl,
      LinearChordDiagram.ext d₄ (funext fun x => (h₄ x).trans (k₄ x).symm)⟩
  · rintro ⟨i, p, hip, hp, h, rfl, rfl, rfl⟩
    obtain ⟨k₂, k₃, k₄⟩ := key i p hip hp
    exact ⟨rfl, rfl, rfl, i + 1, p, i.succ_pos, hip, h, k₂, k₃, k₄⟩

/-- The class of a linear chord diagram respects the four-term relations. -/
theorem circleClass_isFourTerm (R : Type*) [CommRing R] {D₁ D₂ D₃ D₄ : LinearChordDiagram}
    (h : IsFourTerm D₁ D₂ D₃ D₄) :
    D₂.circleClass R + D₄.circleClass R = D₁.circleClass R + D₃.circleClass R := by
  obtain ⟨i, p, hip, hp, e, rfl, rfl, rfl⟩ := isFourTerm_iff.1 h
  have := circleClass_fourTerm (R := R) D₁ (i := i) (p := i + 1) (by omega) (by omega) (by omega)
    (by omega)
  rw [e, show posWithout i (i + 1) = i from if_neg (by omega),
    show posWithout i p = p - 1 from if_neg (by omega), Nat.sub_add_cancel (by omega),
    moveFoot_self] at this
  rw [← sub_eq_zero, ← neg_eq_zero, ← this]
  abel

section Relations

variable {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A] (v : ChordDiagram → A)

/-- The four-term relation of Gauss codes, for a function that respects the four-term relations of
linear chord diagrams, when the first endpoint of the fixed chord comes first in the word. -/
theorem apply_ofCode_fourTerm (hv : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ →
      v (.mk D₂) + v (.mk D₄) = v (.mk D₁) + v (.mk D₃)) {a b i₁ i₂ : ℕ}
    (h₁ : IsCode (insertAt w 0 i₁ b)) (h₂ : IsCode (insertAt w 0 (i₁ + 1) b))
    (h₃ : IsCode (insertAt w 0 i₂ b)) (h₄ : IsCode (insertAt w 0 (i₂ + 1) b))
    (ha₁ : (w 0)[i₁]? = some a) (ha₂ : (w 0)[i₂]? = some a) (hi : i₁ < i₂) :
    v (ofCode (.mk _ h₁)) - v (ofCode (.mk _ h₂)) + v (ofCode (.mk _ h₃)) -
      v (ofCode (.mk _ h₄)) = 0 := by
  obtain ⟨D, hD⟩ := exists_reads h₁
  have hi₂ : i₂ < (w 0).length := (List.getElem?_eq_some_iff.1 ha₂).1
  have hl : (w 0).length + 1 = 2 * D.degree := by
    rw [← hD.1, insertAt, Function.update_self, List.length_insertIdx_of_le_length (by omega)]
  have hp : D.pair (i₁ + 1) = i₂ + 1 := by
    refine (((hD.2 (i₁ + 1) (by omega) (i₂ + 1) (by omega)).1 ?_).resolve_left (by omega)).symm
    simp only [insertAt, Function.update_self]
    rw [List.getElem?_insertIdx_of_gt (by omega), List.getElem?_insertIdx_of_gt (by omega)]
    exact ha₁.trans ha₂.symm
  have h := hv _ _ _ _ (isFourTerm_iff.2
    ⟨i₁, i₂ + 1, by omega, by omega, hp, rfl, rfl, rfl⟩)
  rw [Nat.add_sub_cancel] at h
  rw [ofCode_mk hD h₁, ofCode_mk (hD.moveFoot (t := i₁ + 1) (by omega) (by omega)) h₂,
    ofCode_mk (hD.moveFoot (t := i₂) (by omega) (by omega)) h₃,
    ofCode_mk (hD.moveFoot (t := i₂ + 1) (by omega) (by omega)) h₄]
  rw [sub_add_eq_add_sub, ← h]
  abel

/-- A function on chord diagrams that respects the four-term relations of linear chord diagrams
respects those of Gauss codes. -/
theorem fourTerm_le_ker (hv : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ →
      v (.mk D₂) + v (.mk D₄) = v (.mk D₁) + v (.mk D₃)) :
    fourTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R fun C => v (ofCode C)) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, a, b, c₁, c₂, i₁, i₂, h₁, h₂, h₃, h₄, ha₁, ha₂, hne, rfl⟩
  obtain rfl : c₁ = 0 := Subsingleton.elim _ _
  obtain rfl : c₂ = 0 := Subsingleton.elim _ _
  have hi : i₁ ≠ i₂ := fun e => hne (by rw [e])
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub,
    Finsupp.linearCombination_single, one_smul]
  rcases lt_or_gt_of_ne hi with h | h
  · exact apply_ofCode_fourTerm v hv h₁ h₂ h₃ h₄ ha₁ ha₂ h
  · rw [← apply_ofCode_fourTerm v hv h₃ h₄ h₁ h₂ ha₂ ha₁ h]
    abel

/-- A function on chord diagrams that vanishes on the linear chord diagrams with an isolated chord
vanishes on the Gauss codes with an isolated chord. -/
theorem oneTerm_le_ker (hv : ∀ D : LinearChordDiagram, D.HasIsolatedChord → v (.mk D) = 0) :
    oneTerm R 1 ≤ LinearMap.ker (Finsupp.linearCombination R fun C => v (ofCode C)) := by
  classical
  refine Submodule.span_le.2 ?_
  rintro _ ⟨C, hC, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul]
  obtain ⟨w, hm, c, a, s, u, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.1 hC
  obtain rfl : c = 0 := Subsingleton.elim _ _
  obtain ⟨hw, rfl⟩ := OnCircles.exists_mk_of_mem hm
  obtain ⟨D, hD⟩ := exists_reads hw
  rw [ofCode_mk hD hw]
  have hl : 2 * D.degree = s.length + u.length + 2 := by
    rw [← hD.1, hc]
    simp
    omega
  have h0 : D.pair 0 = s.length + 1 := by
    refine (((hD.2 0 (by omega) (s.length + 1) (by omega)).1 ?_).resolve_left (by omega)).symm
    simp [hc]
  refine hv D ⟨0, by omega, fun k hk hk' => ?_⟩
  rw [h0] at hk' ⊢
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  simp only [zero_add] at hk' ⊢
  have hks : k < s.length := by omega
  have hcard := hs s[k] (List.getElem_mem hks)
  rw [← ChordDiagram.card_filter_getElem_eq_count] at hcard
  obtain ⟨q, hq, hqk⟩ := Finset.exists_mem_ne (by rw [hcard]; omega) (⟨k, hks⟩ : Fin s.length)
  rw [Finset.mem_filter] at hq
  have hq' : D.pair (k + 1) = q + 1 := by
    refine (((hD.2 (k + 1) (by omega) (q + 1) (by omega)).1 ?_).resolve_left fun e => hqk
      (Fin.ext (by simpa using e))).symm
    have e : ∀ x (hx : x < s.length), (w 0)[x + 1]? = some s[x] := fun x hx => by
      rw [hc, List.getElem?_cons_succ, List.getElem?_append_left hx, List.getElem?_eq_getElem hx]
    rw [e k hks, e q q.2]
    exact congrArg some hq.2.symm
  omega

/-- A function on chord diagrams that respects the four-term relations of linear chord diagrams
gives a linear map on the Gauss codes modulo the four-term relations. -/
theorem exists_linearMap_space (hv : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ →
      v (.mk D₂) + v (.mk D₄) = v (.mk D₁) + v (.mk D₃)) :
    ∃ φ : Space R 1 →ₗ[R] A, ∀ C, φ (Space.of R C) = v (ofCode C) :=
  ⟨(fourTerm R 1).liftQ _ (fourTerm_le_ker v hv), fun C => by
    show (fourTerm R 1).liftQ _ _ (Submodule.Quotient.mk (Finsupp.single C 1)) = _
    rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]⟩

/-- If the function also vanishes on the linear chord diagrams with an isolated chord, it gives a
linear map on the unframed chord diagrams. -/
theorem exists_linearMap_reducedSpace (hv : ∀ D₁ D₂ D₃ D₄, IsFourTerm D₁ D₂ D₃ D₄ →
      v (.mk D₂) + v (.mk D₄) = v (.mk D₁) + v (.mk D₃))
    (hv' : ∀ D : LinearChordDiagram, D.HasIsolatedChord → v (.mk D) = 0) :
    ∃ φ : ReducedSpace R 1 →ₗ[R] A, ∀ C, φ (ReducedSpace.of R C) = v (ofCode C) :=
  ⟨(fourTerm R 1 ⊔ oneTerm R 1).liftQ _ (sup_le (fourTerm_le_ker v hv) (oneTerm_le_ker v hv')),
    fun C => by
      show (fourTerm R 1 ⊔ oneTerm R 1).liftQ _ _ (Submodule.Quotient.mk (Finsupp.single C 1)) = _
      rw [Submodule.liftQ_apply, Finsupp.linearCombination_single, one_smul]⟩

end Relations

end SharedLemmasB.ChordCodes

end

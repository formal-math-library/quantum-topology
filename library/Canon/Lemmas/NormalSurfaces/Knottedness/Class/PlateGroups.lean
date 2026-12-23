/-
The plates of listed groups, and functions on plates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.PlateFitting

/-!
# The plates of listed groups

When plates are made for a list of groups, the sides of one plate are those of one group. A height
of the plates has one value at each end of a plate, the same at both when a side is a lake, and a
function of the kept cells extends to the plates when it agrees across the sides of each plate.

## Main results

* `PatternedComplex.PlateData.IsPlateOf.exists_plate`,
  `PatternedComplex.PlateData.IsPlateOf.exists_cycle`.
* `PatternedComplex.PlateData.side_heights`, `PatternedComplex.PlateData.exists_cellFunction`.
-/

namespace NormalSurfaces.Knottedness

open Equiv

/-- The rows of plates listed one after the other. -/
theorem plateRows_append {α : Type*} (start : ℕ) (l₁ l₂ : List (List α × ℕ)) :
    plateRows start (l₁ ++ l₂) =
      plateRows start l₁ ++ plateRows (start + (plateRows start l₁).length) l₂ := by
  induction l₁ generalizing start with
  | nil => simp [plateRows]
  | cons p l ih => simp [plateRows, ih, capRows, add_assoc]

/-- The rows of a listed plate follow one another from some place. -/
theorem exists_offset_of_mem {α : Type*} {plates : List (List α × ℕ)} {p : List α × ℕ}
    (hp : p ∈ plates) : ∃ off, ∀ k < p.1.length + p.2,
      (plateRows 0 plates)[off + k]? = some (p.1[k]?, off + (k + 1) % (p.1.length + p.2),
        decide (p.2 = 2) && decide (k = p.1.length)) := by
  obtain ⟨l₁, l₂, rfl⟩ := List.mem_iff_append.1 hp
  refine ⟨(plateRows 0 l₁).length, fun k hk => ?_⟩
  rw [plateRows_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, plateRows,
    List.getElem?_append_left (by simpa [capRows] using hk)]
  simp [capRows, hk]

namespace PatternedComplex.PlateData

variable {C : PatternedComplex} {D : C.PlateData} {kept : Finset (Fin C.size)}
  {plates : List (List (Fin C.size) × ℕ)}

/-- The sides in the block of one plate follow one another in a cycle. -/
theorem IsPlateOf.exists_sides (h : D.IsPlateOf kept plates) {p : List (Fin C.size) × ℕ} {off : ℕ}
    (hrow : ∀ k < p.1.length + p.2, (plateRows 0 plates)[off + k]? =
      some (p.1[k]?, off + (k + 1) % (p.1.length + p.2),
        decide (p.2 = 2) && decide (k = p.1.length))) :
    ∃ e : Fin (p.1.length + p.2) → Fin D.sides, (∀ k, D.side (e k) = p.1[(k : ℕ)]?) ∧
      (∀ k, D.succ (e k) = e ⟨(k + 1) % (p.1.length + p.2), Nat.mod_lt _ (Fin.pos k)⟩) ∧
      ∀ k, (e k : ℕ) = off + k := by
  have key : ∀ k : Fin (p.1.length + p.2), ∃ j : Fin D.sides, (j : ℕ) = off + k ∧
      D.side j = p.1[(k : ℕ)]? ∧ (D.succ j : ℕ) = off + (k + 1) % (p.1.length + p.2) := fun k => by
    have e := hrow k k.2
    rw [← h.rows_eq, List.getElem?_ofFn] at e
    split_ifs at e with hj
    simp only [Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨⟨off + k, hj⟩, rfl, e.1, e.2.1⟩
  choose e he hside hsucc using key
  exact ⟨e, hside, fun k => Fin.ext (by rw [hsucc, he]), he⟩

/-- The sides of one plate belong to one group. -/
theorem IsPlateOf.exists_plate (h : D.IsPlateOf kept plates) (i : Fin D.sides) :
    ∃ p ∈ plates, ∀ k c, D.succ.SameCycle i k → D.side k = some c → c ∈ p.1 := by
  obtain ⟨p, hp, off, m, hm, hi, hrow⟩ :=
    exists_block_plateRows plates 0 i (by simp [← h.rows_eq])
  simp only [Nat.zero_add] at hrow
  obtain ⟨e, hside, hsucc, hval⟩ := h.exists_sides hrow
  refine ⟨p, hp, fun k c hk hc => ?_⟩
  obtain ⟨n, rfl⟩ := hk.exists_nat_pow_eq
  have : ∃ m, (D.succ ^ n) i = e m := by
    clear hc hk
    induction n with
    | zero => exact ⟨⟨m, hm⟩, Fin.ext (by simpa [hval] using hi)⟩
    | succ n ih =>
      obtain ⟨j, hj⟩ := ih
      exact ⟨_, by rw [pow_succ', Perm.mul_apply, hj, hsucc]⟩
  obtain ⟨j, hj⟩ := this
  rw [hj, hside] at hc
  exact List.mem_of_getElem? hc

/-- All regions of a group are at sides of one plate, with a lake side if one is asked for. -/
theorem IsPlateOf.exists_cycle (h : D.IsPlateOf kept plates) {p : List (Fin C.size) × ℕ}
    (hp : p ∈ plates) (hne : p.1 ≠ []) :
    ∃ i, (∀ c ∈ p.1, ∃ k, D.succ.SameCycle i k ∧ D.side k = some c) ∧
      (p.2 ≠ 0 → ∃ k, D.succ.SameCycle i k ∧ D.side k = none) := by
  obtain ⟨off, hrow⟩ := exists_offset_of_mem hp
  obtain ⟨e, hside, hsucc, -⟩ := h.exists_sides hrow
  have hpos : 0 < p.1.length + p.2 := Nat.add_pos_left (List.length_pos_iff.2 hne) _
  have hall : ∀ m : ℕ, ∀ hm : m < p.1.length + p.2,
      D.succ.SameCycle (e ⟨0, hpos⟩) (e ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero => exact fun _ => .refl _ _
    | succ m ih =>
      intro hm
      have := hsucc ⟨m, by omega⟩
      simp only [Nat.mod_eq_of_lt hm] at this
      exact this ▸ (ih (by omega)).apply_right
  refine ⟨e ⟨0, hpos⟩, fun c hc => ?_, fun hl => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hc
    exact ⟨e ⟨m, by omega⟩, hall m _, by rw [hside]; exact List.getElem?_eq_getElem hm⟩
  · exact ⟨e ⟨p.1.length, by omega⟩, hall _ _, by
      rw [hside]; exact List.getElem?_eq_none le_rfl⟩

/-- **A height of the plates has one value at each end of a plate**, and one value in all when a
side is a lake. -/
theorem side_heights {B : Type*} {G : D.PlateDart → B}
    (hrot : ∀ u, G (D.plateNext (D.plateFlip u)) = G u)
    (hlake : ∀ u, (∀ d, u ≠ .old d) → D.plateKind u ≠ .glued → G (D.plateNext u) = G u) :
    (∀ i, G (.side (i, 0)) = G (.cover i false) ∧ G (.side (i, 3)) = G (.cover i false) ∧
      G (.side (i, 1)) = G (.cover i true) ∧ G (.side (i, 2)) = G (.cover i true)) ∧
    (∀ i k, D.succ.SameCycle i k →
      G (.cover i false) = G (.cover k false) ∧ G (.cover i true) = G (.cover k true)) ∧
    ∀ i, D.side i = none → G (.cover i false) = G (.cover i true) := by
  have hs : ∀ i, G (.cover (D.succ i) false) = G (.cover i false) ∧
      G (.cover (D.succ.symm i) true) = G (.cover i true) := fun i =>
    ⟨hlake (.cover i false) (fun _ => nofun) (by simp [plateKind]),
      hlake (.cover i true) (fun _ => nofun) (by simp [plateKind])⟩
  have h0 : ∀ i, G (.side (i, 0)) = G (.cover i false) := fun i => by
    rw [← hrot (.side (i, 0))]
    exact (hs i).1
  have h2 : ∀ i, G (.side (i, 2)) = G (.cover i true) := fun i => by
    rw [← hrot (.side (i, 2))]
    exact (hs i).2
  have h3 : ∀ i, G (.side (i, 3)) = G (.cover i false) := fun i => by
    rw [← hrot (.side (i, 3))]
    show G (.side (D.succ.symm i, 1 - 1)) = _
    rw [sub_self, h0, ← (hs (D.succ.symm i)).1, Equiv.apply_symm_apply]
  have h1 : ∀ i, G (.side (i, 1)) = G (.cover i true) := fun i => by
    rw [← hrot (.side (i, 1))]
    show G (.side (D.succ i, 3 - 1)) = _
    rw [show (3 - 1 : Fin 4) = 2 from rfl, h2, ← (hs (D.succ i)).2, Equiv.symm_apply_apply]
  refine ⟨fun i => ⟨h0 i, h3 i, h1 i, h2 i⟩, fun i k hik => ?_, fun i hi => ?_⟩
  · obtain ⟨n, rfl⟩ := hik.exists_nat_pow_eq
    clear hik
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, (hs _).1, ← (hs (D.succ ((D.succ ^ n) i))).2,
        Equiv.symm_apply_apply]
      exact ih
  · have hk : D.plateKind (.side (i, 3)) ≠ .glued := by simp [plateKind, hi]
    rw [← h3, ← h2]
    exact (hlake (.side (i, 3)) (fun _ => nofun) hk).symm

/-- **A function of the cells extends to the plates** when it takes one value across the sides of
each plate. -/
theorem exists_cellFunction {B : Type*} [Nonempty B] (D : C.PlateData) {φ : Fin C.size → B}
    (hφ : C.IsCellFunction φ)
    (hside : ∀ i k c d, D.succ.SameCycle i k → D.side i = some c → D.side k = some d →
      φ (C.glue c) = φ (C.glue d)) :
    ∃ ψ : D.PlateDart → B, (∀ d : D.kept, ψ (.old d) = φ d) ∧
      (∀ u, ψ (D.plateNext (D.plateFlip u)) = ψ u ∧ ψ (D.plateFlip u) = ψ u) ∧
      ∀ i c, D.side i = some c → ∀ j, ψ (.side (i, j)) = φ (C.glue c) := by
  classical
  let v : Fin D.sides → B := fun i =>
    if h : ∃ c k, D.succ.SameCycle i k ∧ D.side k = some c then φ (C.glue h.choose)
    else Classical.arbitrary B
  have hv : ∀ i k, D.succ.SameCycle i k → v i = v k := fun i k hik => by
    by_cases h : ∃ c m, D.succ.SameCycle i m ∧ D.side m = some c
    · have h' : ∃ c m, D.succ.SameCycle k m ∧ D.side m = some c := by
        obtain ⟨c, m, hm, hc⟩ := h
        exact ⟨c, m, hik.symm.trans hm, hc⟩
      obtain ⟨m, hm, hc⟩ := h.choose_spec
      obtain ⟨m', hm', hc'⟩ := h'.choose_spec
      simp only [v, dif_pos h, dif_pos h']
      exact hside m m' _ _ (hm.symm.trans (hik.trans hm')) hc hc'
    · have h' : ¬ ∃ c m, D.succ.SameCycle k m ∧ D.side m = some c :=
        fun ⟨c, m, hm, hc⟩ => h ⟨c, m, hik.trans hm, hc⟩
      simp only [v, dif_neg h, dif_neg h']
  have hv₁ : ∀ i, v (D.succ i) = v i := fun i =>
    hv _ _ (Perm.SameCycle.refl D.succ i).apply_left
  have hv₂ : ∀ i, v (D.succ.symm i) = v i := fun i =>
    hv _ _ (Perm.SameCycle.symm ⟨-1, by simp [zpow_neg]⟩)
  let ψ : D.PlateDart → B := fun u => match u with
    | .old d => φ d
    | .side x => v x.1
    | .cover i _ => v i
  refine ⟨ψ, fun _ => rfl, fun u => ?_, fun i c hc j => ?_⟩
  · rcases u with d | ⟨i, j⟩ | ⟨i, _ | _⟩
    · exact ⟨((hφ (C.flip (C.flip d.1))).1.trans (by rw [C.flip_flip])), (hφ d.1).2⟩
    · fin_cases j <;> simp [ψ, plateFlip, plateNext, hv₁, hv₂]
    · simp [ψ, plateFlip, plateNext]
    · simp [ψ, plateFlip, plateNext]
  · have h : ∃ d k, D.succ.SameCycle i k ∧ D.side k = some d := ⟨c, i, .refl _ _, hc⟩
    obtain ⟨k, hk, hd⟩ := h.choose_spec
    show v i = _
    simp only [v, dif_pos h]
    exact (hside i k c _ hk hc hd).symm

end PatternedComplex.PlateData

end NormalSurfaces.Knottedness

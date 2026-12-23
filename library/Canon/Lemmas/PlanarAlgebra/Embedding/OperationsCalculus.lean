/-
Shaded planar algebras as calculi of cups, caps and insertions.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Act
import Canon.Lemmas.PlanarAlgebra.Embedding.OperationsWord
import Canon.PlanarAlgebra.Shaded.Subfactor

/-!
# The calculus of a planar algebra

The maps of single slices of a shaded planar algebra satisfy the relations of the calculus of
cups, caps and insertions: each relation is a zigzag, an exchange of heights, a turn of one disc
or a gluing.  A planar star algebra gives the reflection, and a subfactor planar algebra the
further axioms.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar
open scoped ComplexConjugate

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P} {δ : ℝ} {s t : Bool}

variable (P) in
/-- The elements of the product that live on `m` points. -/
def towerGr (s : Bool) (m : ℕ) : Submodule ℂ (Tower P s) where
  carrier := {y | ∀ k, 2 * k ≠ m → y k = 0}
  add_mem' hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' _ _ := rfl
  smul_mem' r x hx k hk := by simp [hx k hk]

/-- An element of one colour lives on its points. -/
theorem towerSingle_mem {c : Colour} (a : P c) : towerSingle a ∈ towerGr P c.1 (2 * c.2) := by
  intro k hk
  exact Pi.single_eq_of_ne (by omega) _

/-- An element on `m` points is zero or comes from one colour. -/
theorem tower_cases {m : ℕ} {y : Tower P s} (hy : y ∈ towerGr P s m) :
    y = 0 ∨ ∃ (k : ℕ) (a : P (s, k)), m = 2 * k ∧ y = towerSingle (c := (s, k)) a := by
  by_cases hm : ∃ k, m = 2 * k
  · obtain ⟨k, rfl⟩ := hm
    refine Or.inr ⟨k, y k, rfl, funext fun i => ?_⟩
    rcases eq_or_ne i k with rfl | hne
    · exact (Pi.single_eq_same (M := fun k => P (s, k)) i (y i)).symm
    · rw [hy i (by omega)]
      exact (Pi.single_eq_of_ne (M := fun k => P (s, k)) hne _).symm
  · exact Or.inl (funext fun k => hy k fun e => hm ⟨k, e.symm⟩)

section Laws

variable (h : IsPlanarAlgebra O)

/-- An element is the effect of the identity tangle. -/
theorem towerIns_unit {j : ℕ} (a : P (s, j)) :
    towerIns h 0 (towerSingle (c := (s, j)) a) (towerUnit O s) =
      towerSingle (c := (s, j)) a := by
  have e := single_act_eq_towerWord h (Picture.one (s, j)) fun _ => a
  rw [h.act_one] at e
  exact e.symm

include h in
/-- Tangles that differ by one move have the same effect. -/
theorem towerWord_eq_of_step {ι : Type} {X : ι → Colour} {Y : Colour} (x : ∀ i, P (X i))
    (T T' : Picture X Y) (hstep : Step X T.word T'.word) :
    towerWord h x Y.1 T.word = towerWord h x Y.1 T'.word := by
  rw [← single_act_eq_towerWord, ← single_act_eq_towerWord,
    h.isotopic (Relation.EqvGen.rel _ _ hstep)]

/-- Inserting the value of one tangle into the value of another is the value of the tangle that
has both. -/
theorem towerIns_act {ι₀ ι₁ : Type} {X₀ : ι₀ → Colour} {X₁ : ι₁ → Colour} {p j k : ℕ}
    (hp : p ≤ 2 * k) (ht : t = ShadedPlanar.shade s p) (S₀ : Picture X₀ (t, j))
    (S₁ : Picture X₁ (s, k)) (x₀ : ∀ i, P (X₀ i)) (x₁ : ∀ i, P (X₁ i)) :
    towerIns h p (towerSingle (O.act S₀ x₀)) (towerSingle (O.act S₁ x₁)) =
      towerWord h (X := Sum.elim X₀ X₁) (Sum.rec x₀ x₁) s
        (S₁.word.map (Slice.map Sum.inr) ++
          S₀.word.map fun g => (g.map Sum.inl).shift p) := by
  let e : (Σ b : Bool, bif b then ι₁ else ι₀) → ι₀ ⊕ ι₁
    | ⟨true, q⟩ => Sum.inr q
    | ⟨false, q⟩ => Sum.inl q
  let X' : ∀ b, (bif b then ι₁ else ι₀) → Colour := fun b q => Sum.elim X₀ X₁ (e ⟨b, q⟩)
  let Ss : ∀ b, Picture (X' b) (pairColour (t, j) (s, k) b)
    | true => S₁
    | false => S₀
  let U : Picture (pairColour (t, j) (s, k)) (s, k + j) := insPicture hp ht rfl
  let x : ∀ q : Σ b : Bool, bif b then ι₁ else ι₀, P (X' q.1 q.2) := fun q =>
    (Sum.rec x₀ x₁ : ∀ i, P (Sum.elim X₀ X₁ i)) (e q)
  have e1 : O.act (U.glue Ss) x = O.act U (pairFamily (O.act S₀ x₀) (O.act S₁ x₁)) := by
    refine (h.act_glue U Ss x).trans (congrArg (O.act U) (funext fun b => ?_))
    cases b <;> rfl
  rw [towerIns_single h hp ht, ← e1, single_act_eq_towerWord h,
    show S₁.word.map (Slice.map Sum.inr) ++ S₀.word.map (fun g => (g.map Sum.inl).shift p) =
      (U.glue Ss).word.map (Slice.map e) by
      simp only [Picture.glue, U, insPicture, glueWord, Ss, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) ?_ ?_ <;> refine List.map_congr_left fun g _ => ?_ <;>
        cases g <;> simp [e, Slice.map, Slice.shift, Slice.setPos, Slice.pos],
    towerWord_map]

/-- Nested maxima act as nested caps. -/
theorem foldl_maxes {ι : Type} {X : ι → Colour} (x : ∀ i, P (X i)) (b c : ℕ) (y : Tower P s) :
    (maxes c b).foldl (towerStep h x) y = contractWith (W := Tower P) (towerCap h) c b y := by
  induction b generalizing c y with
  | zero => rfl
  | succ b ih =>
    rw [maxes_succ, List.foldl_append, ih]
    rfl

variable (hloop : HasLoopValue O (δ : ℂ))

/-- The relations of cups, caps and insertions in a shaded planar algebra. -/
def sliceCalculus : SliceCalculus (Tower P) where
  gr := towerGr P
  unit := towerUnit O
  cup := towerCup h
  cap := towerCap h
  ins := towerIns h
  δ := δ
  unit_mem s := towerSingle_mem (c := (s, 0)) _
  cup_mem {s p m y} hy hp := by
    rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
    · simp
    rw [towerCup_single h hp, show 2 * k + 2 = 2 * (k + 1) by omega]
    exact towerSingle_mem (c := (s, k + 1)) _
  cap_mem {s p m y} hy hp := by
    rcases tower_cases hy with rfl | ⟨k, a, hm, rfl⟩
    · simp
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    obtain rfl : m = 2 * k := by omega
    rw [towerCap_single h hp]
    exact towerSingle_mem (c := (s, k)) _
  ins_mem {s t p m j x y} ht hx hy hp := by
    rcases tower_cases hx with rfl | ⟨i, a, rfl, rfl⟩
    · simp
    rcases tower_cases hy with rfl | ⟨k, b, rfl, rfl⟩
    · simp
    rw [towerIns_single h hp (ht.trans (shade_eq_shade s p)), ← Nat.mul_add]
    exact towerSingle_mem (c := (s, k + i)) _
  ins_unit {s j x} hx := by
    rcases tower_cases hx with rfl | ⟨i, a, rfl, rfl⟩
    · simp
    exact towerIns_unit h a
  unit_ins {s t p m y} ht hy hp := by
    rcases tower_cases hy with rfl | ⟨k, b, rfl, rfl⟩
    · simp
    have e := towerIns_act h hp (ht.trans (shade_eq_shade s p)) (j := 0)
      ({ word := [], valid := rfl, nodup := List.nodup_nil, mem := nofun } :
        Picture (Empty.elim : Empty → Colour) (t, 0))
      (Picture.one (s, k)) nofun fun _ => b
    rw [h.act_one] at e
    exact e.trans (towerIns_unit h b)
  ins_cup {s t p q m j x y} ht hx hy hp hq := by
    rcases tower_cases hx with rfl | ⟨i, a, rfl, rfl⟩
    · simp
    rcases tower_cases hy with rfl | ⟨k, b, rfl, rfl⟩
    · simp
    have e := towerIns_act h hp (ht.trans (shade_eq_shade s p)) (minPicture t q i hq)
      (Picture.one (s, k)) (fun _ => a) fun _ => b
    rw [h.act_one] at e
    rw [towerCup_single h hq, e]
    show towerCup h (p + q) (towerIns h (p + 0) (towerSingle (c := (t, i)) a)
      (towerIns h 0 (towerSingle (c := (s, k)) b) (towerUnit O s))) = _
    rw [towerIns_unit]
    rfl
  ins_cap {s t p q m j x y} ht hx hy hp hq := by
    rcases tower_cases hx with rfl | ⟨i, a, hj, rfl⟩
    · simp
    rcases tower_cases hy with rfl | ⟨k, b, rfl, rfl⟩
    · simp
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain rfl : j = 2 * i := by omega
    have e := towerIns_act h hp (ht.trans (shade_eq_shade s p)) (maxPicture t q i hq)
      (Picture.one (s, k)) (fun _ => a) fun _ => b
    rw [h.act_one] at e
    rw [towerCap_single h hq, e]
    show towerCap h (p + q) (towerIns h (p + 0) (towerSingle (c := (t, i + 1)) a)
      (towerIns h 0 (towerSingle (c := (s, k)) b) (towerUnit O s))) = _
    rw [towerIns_unit]
    rfl
  ins_ins {s t u p q m j i x z y} ht hu hx hz hy hp hq := by
    rcases tower_cases hx with rfl | ⟨j', a, rfl, rfl⟩
    · simp
    rcases tower_cases hz with rfl | ⟨i', c, rfl, rfl⟩
    · simp
    rcases tower_cases hy with rfl | ⟨k, b, rfl, rfl⟩
    · simp
    have hu' := hu.trans (shade_eq_shade t q)
    have e := towerIns_act h hp (ht.trans (shade_eq_shade s p))
      (insPicture (j := i') hq hu' rfl) (Picture.one (s, k)) (pairFamily c a) fun _ => b
    rw [h.act_one] at e
    rw [towerIns_single h hq hu', e]
    show towerIns h (p + q) (towerSingle (c := (u, i')) c) (towerIns h (p + 0)
      (towerSingle (c := (t, j')) a)
      (towerIns h 0 (towerSingle (c := (s, k)) b) (towerUnit O s))) = _
    rw [towerIns_unit]
    rfl
  ins_comm {s t u p q m j i x z y} ht hu hu' hx hz hy hpq hqm := by
    rcases tower_cases hx with rfl | ⟨j', a, rfl, rfl⟩
    · simp
    rcases tower_cases hz with rfl | ⟨i', c, rfl, rfl⟩
    · simp
    rcases tower_cases hy with rfl | ⟨k, b, rfl, rfl⟩
    · simp
    rw [shade_eq_shade] at ht hu hu'
    let X : Option Bool → Colour
      | none => (s, k)
      | some false => (t, j')
      | some true => (u, i')
    let v : ∀ o, P (X o)
      | none => b
      | some false => a
      | some true => c
    let T : Picture X (s, k + j' + i') :=
      { word := [Slice.disc 0 none, Slice.disc p (some false),
          Slice.disc (q + 2 * j') (some true)]
        valid := ⟨⟨le_rfl, by simp [X, ShadedPlanar.shade]⟩,
          ⟨by simp [X, Slice.inp, Slice.out]; omega, ht.symm⟩,
          ⟨by simp [X, Slice.inp, Slice.out]; omega, hu'.symm⟩,
          by simp [X, Valid, Slice.inp, Slice.out]; omega⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun o => by rcases o with _ | _ | _ <;> simp [discs_cons, discs_nil, Slice.name?] }
    let T' : Picture X (s, k + j' + i') :=
      { word := [Slice.disc 0 none, Slice.disc q (some true), Slice.disc p (some false)]
        valid := ⟨⟨le_rfl, by simp [X, ShadedPlanar.shade]⟩,
          ⟨by simp [X, Slice.inp, Slice.out]; omega, hu.symm⟩,
          ⟨by simp [X, Slice.inp, Slice.out]; omega, ht.symm⟩,
          by simp [X, Valid, Slice.inp, Slice.out]; omega⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun o => by rcases o with _ | _ | _ <;> simp [discs_cons, discs_nil, Slice.name?] }
    have hstep : Step X T.word T'.word :=
      ⟨[Slice.disc 0 none], [], [Slice.disc p (some false), Slice.disc (q + 2 * j') (some true)],
        [Slice.disc q (some true), Slice.disc p (some false)], rfl, rfl, Or.inr <| Or.inl
        ⟨Slice.disc p (some false), Slice.disc 0 (some true), q - p,
          by simp [X, Slice.pos, Slice.out, Slice.setPos]; omega,
          by simp [Slice.pos, Slice.inp, Slice.setPos]; omega⟩⟩
    have e : towerIns h (q + 2 * j') (towerSingle (c := (u, i')) c)
        (towerIns h p (towerSingle (c := (t, j')) a)
          (towerIns h 0 (towerSingle (c := (s, k)) b) (towerUnit O s))) =
      towerIns h p (towerSingle (c := (t, j')) a)
        (towerIns h q (towerSingle (c := (u, i')) c)
          (towerIns h 0 (towerSingle (c := (s, k)) b) (towerUnit O s))) :=
      towerWord_eq_of_step h v T T' hstep
    rw [towerIns_unit] at e
    exact e.symm
  cap_cap {s p q m y} hy hpq hqm := by
    rcases tower_cases hy with rfl | ⟨k, a, hm, rfl⟩
    · simp
    obtain ⟨k, rfl⟩ : ∃ i, k = i + 2 := ⟨k - 2, by omega⟩
    let X : Unit → Colour := fun _ => (s, k + 2)
    let T : Picture X (s, k) :=
      { word := [Slice.disc 0 (), Slice.max p, Slice.max q]
        valid := ⟨⟨le_rfl, by simp [X, ShadedPlanar.shade]⟩,
          by simp [X, Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [X, Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [X, Valid, Slice.inp, Slice.out]; omega⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun _ => by simp [discs_cons, discs_nil, Slice.name?] }
    let T' : Picture X (s, k) :=
      { word := [Slice.disc 0 (), Slice.max (q + 2), Slice.max p]
        valid := ⟨⟨le_rfl, by simp [X, ShadedPlanar.shade]⟩,
          by simp [X, Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [X, Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [X, Valid, Slice.inp, Slice.out]; omega⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun _ => by simp [discs_cons, discs_nil, Slice.name?] }
    have hstep : Step X T.word T'.word :=
      ⟨[Slice.disc 0 ()], [], [Slice.max p, Slice.max q], [Slice.max (q + 2), Slice.max p],
        rfl, rfl, Or.inr <| Or.inl
        ⟨Slice.max p, Slice.max 0, q - p,
          by simp [Slice.pos, Slice.out, Slice.setPos]; omega,
          by simp [Slice.pos, Slice.inp, Slice.setPos]; omega⟩⟩
    have e : towerCap h q (towerCap h p
        (towerIns h 0 (towerSingle (c := (s, k + 2)) a) (towerUnit O s))) =
      towerCap h p (towerCap h (q + 2)
        (towerIns h 0 (towerSingle (c := (s, k + 2)) a) (towerUnit O s))) :=
      towerWord_eq_of_step h (X := X) (fun _ => a) T T' hstep
    rw [towerIns_unit] at e
    exact e.symm
  cap_ins_left {s t p q m j x y} ht hx hy hpq hqm := by
    rcases tower_cases hx with rfl | ⟨i, a, rfl, rfl⟩
    · simp
    rcases tower_cases hy with rfl | ⟨k, b, hm, rfl⟩
    · simp
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    have ht₂ : t = ShadedPlanar.shade s (q + 2) := by
      rw [← shade_eq_shade, shade_add_two]
      exact ht
    rw [shade_eq_shade] at ht
    let X : Option Unit → Colour
      | none => (s, k + 1)
      | some _ => (t, i)
    let v : ∀ o, P (X o)
      | none => b
      | some _ => a
    let T : Picture X (s, k + i) :=
      { word := [Slice.disc 0 none, Slice.max p, Slice.disc q (some ())]
        valid := ⟨⟨le_rfl, by simp [X, ShadedPlanar.shade]⟩,
          by simp [X, Slice.Fits, Slice.inp, Slice.out]; omega,
          ⟨by simp [X, Slice.inp, Slice.out]; omega, ht.symm⟩,
          by simp [X, Valid, Slice.inp, Slice.out]; omega⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun o => by rcases o with _ | _ <;> simp [discs_cons, discs_nil, Slice.name?] }
    let T' : Picture X (s, k + i) :=
      { word := [Slice.disc 0 none, Slice.disc (q + 2) (some ()), Slice.max p]
        valid := ⟨⟨le_rfl, by simp [X, ShadedPlanar.shade]⟩,
          ⟨by simp [X, Slice.inp, Slice.out]; omega, ht₂.symm⟩,
          by simp [X, Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [X, Valid, Slice.inp, Slice.out]; omega⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun o => by rcases o with _ | _ <;> simp [discs_cons, discs_nil, Slice.name?] }
    have hstep : Step X T.word T'.word :=
      ⟨[Slice.disc 0 none], [], [Slice.max p, Slice.disc q (some ())],
        [Slice.disc (q + 2) (some ()), Slice.max p], rfl, rfl, Or.inr <| Or.inl
        ⟨Slice.max p, Slice.disc 0 (some ()), q - p,
          by simp [Slice.pos, Slice.out, Slice.setPos]; omega,
          by simp [Slice.pos, Slice.inp, Slice.setPos]; omega⟩⟩
    have e : towerIns h q (towerSingle (c := (t, i)) a) (towerCap h p
        (towerIns h 0 (towerSingle (c := (s, k + 1)) b) (towerUnit O s))) =
      towerCap h p (towerIns h (q + 2) (towerSingle (c := (t, i)) a)
        (towerIns h 0 (towerSingle (c := (s, k + 1)) b) (towerUnit O s))) :=
      towerWord_eq_of_step h v T T' hstep
    rw [towerIns_unit] at e
    exact e.symm
  cap_ins_right {s t p q m j x y} ht hx hy hpq hqm := by
    rcases tower_cases hx with rfl | ⟨i, a, rfl, rfl⟩
    · simp
    rcases tower_cases hy with rfl | ⟨k, b, hm, rfl⟩
    · simp
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    rw [shade_eq_shade] at ht
    let X : Option Unit → Colour
      | none => (s, k + 1)
      | some _ => (t, i)
    let v : ∀ o, P (X o)
      | none => b
      | some _ => a
    let T : Picture X (s, k + i) :=
      { word := [Slice.disc 0 none, Slice.disc p (some ()), Slice.max (q + 2 * i)]
        valid := ⟨⟨le_rfl, by simp [X, ShadedPlanar.shade]⟩,
          ⟨by simp [X, Slice.inp, Slice.out]; omega, ht.symm⟩,
          by simp [X, Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [X, Valid, Slice.inp, Slice.out]; omega⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun o => by rcases o with _ | _ <;> simp [discs_cons, discs_nil, Slice.name?] }
    let T' : Picture X (s, k + i) :=
      { word := [Slice.disc 0 none, Slice.max q, Slice.disc p (some ())]
        valid := ⟨⟨le_rfl, by simp [X, ShadedPlanar.shade]⟩,
          by simp [X, Slice.Fits, Slice.inp, Slice.out]; omega,
          ⟨by simp [X, Slice.inp, Slice.out]; omega, ht.symm⟩,
          by simp [X, Valid, Slice.inp, Slice.out]; omega⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun o => by rcases o with _ | _ <;> simp [discs_cons, discs_nil, Slice.name?] }
    have hstep : Step X T.word T'.word :=
      ⟨[Slice.disc 0 none], [], [Slice.disc p (some ()), Slice.max (q + 2 * i)],
        [Slice.max q, Slice.disc p (some ())], rfl, rfl, Or.inr <| Or.inl
        ⟨Slice.disc p (some ()), Slice.max 0, q - p,
          by simp [X, Slice.pos, Slice.out, Slice.setPos]; omega,
          by simp [Slice.pos, Slice.inp, Slice.setPos]; omega⟩⟩
    have e : towerCap h (q + 2 * i) (towerIns h p (towerSingle (c := (t, i)) a)
        (towerIns h 0 (towerSingle (c := (s, k + 1)) b) (towerUnit O s))) =
      towerIns h p (towerSingle (c := (t, i)) a) (towerCap h q
        (towerIns h 0 (towerSingle (c := (s, k + 1)) b) (towerUnit O s))) :=
      towerWord_eq_of_step h v T T' hstep
    rw [towerIns_unit] at e
    exact e
  cap_succ_cup {s p m y} hy hp := by
    rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
    · simp
    let T : Picture (fun _ : Unit => ((s, k) : Colour)) (s, k) :=
      { word := [Slice.disc 0 (), Slice.min p, Slice.max (p + 1)]
        valid := ⟨⟨le_rfl, by simp [ShadedPlanar.shade]⟩,
          by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [Valid, Slice.inp, Slice.out]⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun _ => by simp [discs_cons, discs_nil, Slice.name?] }
    have e : towerCap h (p + 1) (towerCup h p
        (towerIns h 0 (towerSingle (c := (s, k)) a) (towerUnit O s))) =
      towerIns h 0 (towerSingle (c := (s, k)) a) (towerUnit O s) :=
      towerWord_eq_of_step h (X := fun _ : Unit => ((s, k) : Colour)) (fun _ => a) T
        (Picture.one (s, k))
        ⟨[Slice.disc 0 ()], [], _, [], rfl, rfl, Or.inl ⟨⟨p, Or.inl rfl⟩, rfl⟩⟩
    rwa [towerIns_unit] at e
  cap_cup_succ {s p m y} hy hp := by
    rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
    · simp
    let T : Picture (fun _ : Unit => ((s, k) : Colour)) (s, k) :=
      { word := [Slice.disc 0 (), Slice.min (p + 1), Slice.max p]
        valid := ⟨⟨le_rfl, by simp [ShadedPlanar.shade]⟩,
          by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [Valid, Slice.inp, Slice.out]⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun _ => by simp [discs_cons, discs_nil, Slice.name?] }
    have e : towerCap h p (towerCup h (p + 1)
        (towerIns h 0 (towerSingle (c := (s, k)) a) (towerUnit O s))) =
      towerIns h 0 (towerSingle (c := (s, k)) a) (towerUnit O s) :=
      towerWord_eq_of_step h (X := fun _ : Unit => ((s, k) : Colour)) (fun _ => a) T
        (Picture.one (s, k))
        ⟨[Slice.disc 0 ()], [], _, [], rfl, rfl, Or.inl ⟨⟨p, Or.inr rfl⟩, rfl⟩⟩
    rwa [towerIns_unit] at e
  cap_cup_self {s p m y} hy hp := by
    rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
    · simp
    let T : Picture (fun _ : Unit => ((s, k) : Colour)) (s, k) :=
      { word := [Slice.disc 0 (), Slice.min p, Slice.max p]
        valid := ⟨⟨le_rfl, by simp [ShadedPlanar.shade]⟩,
          by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
          by simp [Valid, Slice.inp, Slice.out]⟩
        nodup := by simp [discs_cons, discs_nil, Slice.name?]
        mem := fun _ => by simp [discs_cons, discs_nil, Slice.name?] }
    have e : towerSingle (O.act T fun _ => a) =
        towerCap h p (towerCup h p (towerSingle (c := (s, k)) a)) := by
      rw [single_act_eq_towerWord h]
      show towerCap h p (towerCup h p
        (towerIns h 0 (towerSingle (c := (s, k)) a) (towerUnit O s))) = _
      rw [towerIns_unit]
    rw [← e, hloop (Picture.one (s, k)) T [Slice.disc 0 ()] [] p rfl rfl, map_smul, h.act_one]
  turn {s n x} _ hx := by
    rcases tower_cases hx with rfl | ⟨k, a, rfl, rfl⟩
    · simp
    let X : Unit → Colour := fun _ => (s, k)
    let T' : Picture X (s, k) :=
      { word := mins 0 (2 * k) ++ Slice.disc (2 * k) () :: maxes (2 * k) (2 * k)
        valid := by
          have h₁ := valid_mins X s (Nat.le_refl 0) (2 * k)
          have h₂ := valid_maxes X s (p := 2 * k) (a := 2 * k) le_rfl (2 * k)
          rw [Nat.zero_add] at h₁
          refine h₁.append ⟨⟨by omega, by simp [X, ShadedPlanar.shade]⟩, ?_⟩
          simpa [X, Slice.inp, Slice.out, Nat.add_comm] using h₂
        nodup := by simp [discs_append, discs_cons, discs_mins, discs_maxes, Slice.name?]
        mem := fun _ => by simp [discs_append, discs_cons, Slice.name?] }
    have e := towerWord_eq_of_step h (X := X) (fun _ => a) (Picture.one (s, k)) T'
      ⟨[], [], [Slice.disc 0 ()], T'.word, rfl, by simp,
        Or.inr <| Or.inr ⟨0, (), rfl, Or.inl (by simp [X, T'])⟩⟩
    have hnest : ∀ n, towerWord h (X := X) (fun _ => a) s (mins 0 n) =
        nestWith (W := Tower P) (towerCup h) (towerUnit O) s n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [show (mins 0 (n + 1) : List (Slice Unit)) = mins 0 n ++ [Slice.min n] by
          simp [mins, List.range_succ], towerWord_concat, ih]
        rfl
    change towerIns h 0 (towerSingle (c := (s, k)) a) (towerUnit O s) = _ at e
    rw [towerIns_unit] at e
    refine Eq.trans ?_ e.symm
    show _ = towerWord h _ s (mins 0 (2 * k) ++ Slice.disc (2 * k) () :: maxes (2 * k) (2 * k))
    rw [towerWord, List.foldl_append, List.foldl_cons, foldl_maxes]
    exact congrArg (fun y => contractWith (W := Tower P) (towerCap h) (2 * k) (2 * k)
      (towerIns h (2 * k) (towerSingle (c := (s, k)) a) y)) (hnest (2 * k)).symm

end Laws

/-- The reflection in the product of the spaces of one shading. -/
def towerAdj (h : IsPlanarStarAlgebra O) : Tower P s →ₗ⋆[ℂ] Tower P s where
  toFun y k := O.star (y k)
  map_add' _ _ := funext fun _ => h.star_add _ _
  map_smul' r _ := funext fun _ => h.star_smul r _

/-- The adjoint of zero is zero. -/
theorem star_zero_eq (h : IsPlanarStarAlgebra O) (c : Colour) : O.star (0 : P c) = 0 := by
  simpa using h.star_smul 0 (0 : P c)

/-- The reflection keeps an element in its colour. -/
theorem towerAdj_single (h : IsPlanarStarAlgebra O) {c : Colour} (a : P c) :
    towerAdj h (towerSingle a) = towerSingle (O.star a) := by
  funext k
  rcases eq_or_ne k c.2 with rfl | hne
  · simp [towerAdj, towerSingle]
  · simp [towerAdj, towerSingle, Pi.single_eq_of_ne hne, star_zero_eq h]

/-- Reflection of the value of a tangle is the value of its mirror image on the adjoints. -/
theorem towerAdj_act (h : IsPlanarStarAlgebra O) {ι : Type} {X : ι → Colour} {Y : Colour}
    (T : Picture X Y) (x : ∀ i, P (X i)) :
    towerAdj h (towerSingle (O.act T x)) =
      towerWord h.toIsPlanarAlgebra (fun i => O.star (x i)) Y.1 T.mirror.word := by
  rw [towerAdj_single, ← h.act_mirror, ← single_act_eq_towerWord]

/-- The relations with reflection in a shaded planar star algebra. -/
def starCalculus (h : IsPlanarStarAlgebra O) (hloop : HasLoopValue O (δ : ℂ)) :
    StarCalculus (Tower P) where
  toSliceCalculus := sliceCalculus h.toIsPlanarAlgebra hloop
  adj := towerAdj h
  adj_adj x := funext fun k => h.star_star _
  adj_mem {s m x} hx k hk := by simp [towerAdj, hx k hk, star_zero_eq h]
  adj_unit s := towerAdj_act h
    ({ word := [], valid := rfl, nodup := List.nodup_nil, mem := nofun } :
      Picture (Empty.elim : Empty → Colour) (s, 0)) nofun
  adj_cup {s p m y} hy hp := by
    rcases tower_cases hy with rfl | ⟨k, a, rfl, rfl⟩
    · simp [sliceCalculus]
    have e : towerAdj h (towerSingle (O.act (minPicture s p k hp) fun _ => a)) =
        towerCup h.toIsPlanarAlgebra (2 * k - p)
          (towerIns h.toIsPlanarAlgebra 0 (towerSingle (c := (s, k)) (O.star a))
            (towerUnit O s)) := by
      rw [towerAdj_act]
      simp [Picture.mirror, minPicture, mirrorWord, Slice.mirror, Slice.inp, Slice.out,
        towerWord, towerStep]
    show towerAdj h (towerCup h.toIsPlanarAlgebra p _) = towerCup h.toIsPlanarAlgebra _ _
    rw [towerCup_single _ hp, e, towerIns_unit]
    exact congrArg _ (towerAdj_single h (c := (s, k)) a).symm
  adj_cap {s p m y} hy hp := by
    rcases tower_cases hy with rfl | ⟨k, a, hm, rfl⟩
    · simp [sliceCalculus]
    obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
    obtain rfl : m = 2 * k := by omega
    have e : towerAdj h (towerSingle (O.act (maxPicture s p k hp) fun _ => a)) =
        towerCap h.toIsPlanarAlgebra (2 * k - p)
          (towerIns h.toIsPlanarAlgebra 0 (towerSingle (c := (s, k + 1)) (O.star a))
            (towerUnit O s)) := by
      rw [towerAdj_act]
      simp [Picture.mirror, maxPicture, mirrorWord, Slice.mirror, Slice.inp, Slice.out,
        towerWord, towerStep, show 2 * (k + 1) - (p + 2) = 2 * k - p by omega]
    show towerAdj h (towerCap h.toIsPlanarAlgebra p _) = towerCap h.toIsPlanarAlgebra _ _
    rw [towerCap_single _ hp, e, towerIns_unit]
    exact congrArg _ (towerAdj_single h (c := (s, k + 1)) a).symm
  adj_ins {s t p m j x y} ht hx hy hp := by
    rcases tower_cases hx with rfl | ⟨i, a, rfl, rfl⟩
    · simp [sliceCalculus]
    rcases tower_cases hy with rfl | ⟨k, b, rfl, rfl⟩
    · simp [sliceCalculus]
    have ht' := ht.trans (shade_eq_shade s p)
    have e : towerAdj h (towerSingle (O.act (insPicture (j := i) hp ht' rfl) (pairFamily a b))) =
        towerIns h.toIsPlanarAlgebra (2 * k - p) (towerSingle (c := (t, i)) (O.star a))
          (towerIns h.toIsPlanarAlgebra 0 (towerSingle (c := (s, k)) (O.star b))
            (towerUnit O s)) := by
      rw [towerAdj_act]
      simp [Picture.mirror, insPicture, mirrorWord, Slice.mirror, Slice.inp, Slice.out,
        towerWord, towerStep, pairFamily]
    show towerAdj h (towerIns h.toIsPlanarAlgebra p _ _) = towerIns h.toIsPlanarAlgebra _ _ _
    rw [towerIns_single _ hp ht', e, towerIns_unit]
    exact congrArg₂ (fun u v => towerIns h.toIsPlanarAlgebra (2 * k - p) u v)
      (towerAdj_single h (c := (t, i)) a).symm (towerAdj_single h (c := (s, k)) b).symm

/-- The number in front of the empty diagram is the only one with this property. -/
theorem scalar_eq (h : IsSubfactor O δ) {x : P (s, 0)} {c : ℂ} (hc : c • O.empty s = x) :
    O.scalar s x = c := by
  have hu : ∃! d : ℂ, d • O.empty s = x :=
    ⟨c, hc, fun d hd => smul_left_injective ℂ (h.empty_ne_zero s) (hd.trans hc.symm)⟩
  rw [Operations.scalar, dif_pos hu]
  exact smul_left_injective ℂ (h.empty_ne_zero s) (hu.exists.choose_spec.trans hc.symm)

/-- The component without points, as a multiple of the empty diagram. -/
def towerCoeff (h : IsSubfactor O δ) : Tower P s →ₗ[ℂ] ℂ where
  toFun y := O.scalar s (y 0)
  map_add' x y := by
    obtain ⟨a, ha⟩ := h.exists_smul_empty s (x 0)
    obtain ⟨b, hb⟩ := h.exists_smul_empty s (y 0)
    rw [scalar_eq h ha, scalar_eq h hb]
    exact scalar_eq h (by rw [add_smul, ha, hb]; rfl)
  map_smul' r x := by
    obtain ⟨a, ha⟩ := h.exists_smul_empty s (x 0)
    rw [scalar_eq h ha]
    exact scalar_eq h (by rw [RingHom.id_apply, smul_eq_mul, mul_smul, ha]; rfl)

/-- The coefficient of an element without points. -/
theorem towerCoeff_single (h : IsSubfactor O δ) (a : P (s, 0)) :
    towerCoeff h (towerSingle (c := (s, 0)) a) = O.scalar s a := by
  simp [towerCoeff, towerSingle]

/-- The trace of a planar algebra is the closure in its calculus. -/
theorem towerSingle_closeRight (h : IsPlanarAlgebra O) {n : ℕ} (a : P (s, n)) :
    towerSingle (O.act (Picture.closeRight s n) fun _ => a) =
      contractWith (W := Tower P) (towerCap h) 0 n (towerSingle (c := (s, n)) a) := by
  rw [single_act_eq_towerWord h]
  show (maxes 0 n).foldl _ (towerIns h 0 (towerSingle (c := (s, n)) a) (towerUnit O s)) = _
  rw [foldl_maxes, towerIns_unit]

/-- The product of a planar algebra is composition in its calculus. -/
theorem towerSingle_mul (h : IsPlanarStarAlgebra O) (hloop : HasLoopValue O (δ : ℂ)) {n : ℕ}
    (a b : P (false, n)) :
    towerSingle (O.mul a b) = (starCalculus h hloop).act n n
      (towerSingle (c := (false, n)) a) (towerSingle (c := (false, n)) b) := by
  unfold Operations.mul
  rw [single_act_eq_towerWord h.toIsPlanarAlgebra, SliceCalculus.act_apply,
    (starCalculus h hloop).ins_zero_comm (towerSingle_mem (c := (false, n)) a)
      (towerSingle_mem (c := (false, n)) b) ⟨n, two_mul n⟩]
  simp only [Picture.mul, towerWord, List.foldl_cons, foldl_maxes, towerStep, cond_false,
    cond_true]
  rw [towerIns_unit]
  rfl

/-- The calculus of a subfactor planar algebra. -/
def subfactorCalculus (h : IsSubfactor O δ) : SubfactorCalculus (Tower P) where
  toStarCalculus := starCalculus h.toIsPlanarStarAlgebra h.loop
  coeff := towerCoeff h
  coeff_unit s :=
    (towerCoeff_single h (O.empty s)).trans (scalar_eq h (one_smul ℂ _))
  eq_coeff_smul {s y} hy := by
    obtain ⟨a, ha⟩ := h.exists_smul_empty s (y 0)
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · show y 0 = O.scalar s (y 0) • towerUnit O s 0
      rw [scalar_eq h ha, ← ha]
      congr 1
    · rw [hy k (by omega), Pi.smul_apply]
      simp [sliceCalculus, starCalculus, towerUnit, towerSingle, Pi.single_eq_of_ne hk]
  finite s m := by
    have := h.finiteDimensional (s, m / 2)
    refine FiniteDimensional.of_injective
      ((LinearMap.proj (m / 2)).comp (Submodule.subtype (towerGr P s m))) fun x y e => ?_
    refine Subtype.ext (funext fun k => ?_)
    rcases eq_or_ne (2 * k) m with rfl | hk
    · have hk2 : 2 * k / 2 = k := by omega
      revert e
      rw [hk2]
      exact fun e => e
    · rw [x.2 k hk, y.2 k hk]
  δ_pos := h.pos_delta
  spherical {x} hx := by
    rcases tower_cases hx with rfl | ⟨k, a, hk, rfl⟩
    · simp
    obtain rfl : k = 1 := by omega
    have eL := single_act_eq_towerWord h.toIsPlanarAlgebra (Picture.closeLeft false 1) fun _ => a
    have eR := towerSingle_closeRight h.toIsPlanarAlgebra (n := 1) a
    show towerCoeff h (towerCap _ 0 (towerCap _ 0 (towerIns _ 1 _ (towerCup _ 0 (towerUnit O true)))))
      = towerCoeff h (contractWith (W := Tower P) (towerCap h.toIsPlanarAlgebra) 0 1 _)
    rw [← eR]
    refine Eq.trans (congrArg (towerCoeff h) eL.symm) ?_
    exact ((towerCoeff_single h _).trans (h.spherical false 1 a)).trans
      (towerCoeff_single h _).symm
  positive {n x} hx hne := by
    rcases tower_cases hx with rfl | ⟨k, a, hk, rfl⟩
    · exact absurd rfl hne
    obtain rfl : k = n := by omega
    obtain ⟨r, hr, he⟩ := h.positive k a fun ha => hne (by rw [ha, map_zero])
    refine ⟨r, hr, he ▸ ?_⟩
    show towerCoeff h (contractWith (W := Tower P) (towerCap h.toIsPlanarAlgebra) 0 k
      ((starCalculus h.toIsPlanarStarAlgebra h.loop).act k k
        (towerAdj h.toIsPlanarStarAlgebra (towerSingle (c := (false, k)) a))
        (towerSingle (c := (false, k)) a))) = _
    rw [towerAdj_single, ← towerSingle_mul, ← towerSingle_closeRight, Operations.rightTrace,
      ← towerCoeff_single h]

end PlanarEmbedding

end

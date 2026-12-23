/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Act
import Canon.PlanarAlgebra.Shaded.Algebra

/-!
# The value of a list of slices in a calculus of cups, caps and insertions

A list of slices is evaluated by reading it upwards: a minimum is a cup, a maximum a cap and a
disc the insertion of its argument.  The value does not change under the elementary moves of
planar isotopy, gluing is composition, and the mirror image gives the reflected value.

## Main definitions

* `PlanarEmbedding.SliceCalculus.eval`: the linear map of a list of slices.

## Main results

* `PlanarEmbedding.StarCalculus.eval_step`: invariance under the elementary moves.
* `PlanarEmbedding.SliceCalculus.eval_glueWord`: gluing is composition.
* `PlanarEmbedding.SliceCalculus.map_eval`: maps that commute with cups, caps and insertions
  commute with the value of every list of slices.
* `PlanarEmbedding.StarCalculus.isPlanarStarAlgebra`: operations which are computed in such a
  calculus form a planar star algebra.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar (Slice Valid Colour)

/-- The shading used for slices is the shading of the calculus. -/
theorem sliceShade_eq (s : Bool) (p : ℕ) : ShadedPlanar.shade s p = shade s p := by
  induction p with
  | zero => simp [ShadedPlanar.shade]
  | succ p ih =>
    rw [shade_succ, ← ih]
    cases s <;> cases h : p.bodd <;> simp [ShadedPlanar.shade, Nat.bodd_succ, h]

/-- A valid concatenation is valid on both parts. -/
theorem valid_append_iff {ι : Type} {X : ι → Colour} {s : Bool} {a b : ℕ}
    {w w' : List (Slice ι)} :
    Valid X s a (w ++ w') b ↔ ∃ c, Valid X s a w c ∧ Valid X s c w' b := by
  induction w generalizing a with
  | nil => simp [Valid]
  | cons g w ih => simp [Valid, ih, and_assoc]

/-- The number of strands at the top of a valid list is determined. -/
theorem valid_unique {ι : Type} {X : ι → Colour} {s : Bool} {a b b' : ℕ} {w : List (Slice ι)}
    (h : Valid X s a w b) (h' : Valid X s a w b') : b = b' := by
  induction w generalizing a with
  | nil => exact h.symm.trans h'
  | cons g w ih => exact ih h.2 h'.2

variable {W : Bool → Type*} [∀ s, AddCommGroup (W s)] [∀ s, Module ℂ (W s)]

namespace SliceCalculus

variable (K : SliceCalculus W) {s : Bool} {ι κ : Type} {c : ι → Bool}

/-- The operation of one slice. -/
def stepOp (x : ∀ i, W (c i)) : Slice ι → W s →ₗ[ℂ] W s
  | Slice.min p => K.cup p
  | Slice.max p => K.cap p
  | Slice.disc p i => K.ins p (x i)

/-- The operation of a list of slices, read upwards. -/
def eval (x : ∀ i, W (c i)) : List (Slice ι) → W s →ₗ[ℂ] W s
  | [] => LinearMap.id
  | g :: w => eval x w ∘ₗ K.stepOp x g

/-- The empty list does nothing. -/
@[simp] theorem eval_nil (x : ∀ i, W (c i)) (y : W s) : K.eval x [] y = y := rfl

/-- The first slice acts first. -/
@[simp] theorem eval_cons (x : ∀ i, W (c i)) (g : Slice ι) (w : List (Slice ι)) (y : W s) :
    K.eval x (g :: w) y = K.eval x w (K.stepOp x g y) := rfl

/-- A concatenation acts as a composite. -/
theorem eval_append (x : ∀ i, W (c i)) (u v : List (Slice ι)) (y : W s) :
    K.eval x (u ++ v) y = K.eval x v (K.eval x u y) := by
  induction u generalizing y with
  | nil => rfl
  | cons g u ih => exact ih _

/-- The arguments of a list are those of the discs in it. -/
theorem eval_congr {x x' : ∀ i, W (c i)} {w : List (Slice ι)}
    (h : ∀ i ∈ ShadedPlanar.discs w, x i = x' i) (y : W s) : K.eval x w y = K.eval x' w y := by
  induction w generalizing y with
  | nil => rfl
  | cons g w ih =>
    rw [eval_cons, eval_cons]
    have hg : K.stepOp (s := s) x g = K.stepOp x' g := by
      cases g with
      | min p => rfl
      | max p => rfl
      | disc p i => simp [stepOp, h i (by simp [ShadedPlanar.discs, Slice.name?])]
    rw [hg]
    exact ih (fun i hi => h i (by cases g <;> simp_all [ShadedPlanar.discs, Slice.name?])) _

/-! ### Linearity in one argument -/

section Update

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- A list in which a name occurs once is split at it. -/
theorem exists_split_disc {w : List (Slice ι)} {i : ι} (hn : (ShadedPlanar.discs w).Nodup)
    (hi : i ∈ ShadedPlanar.discs w) :
    ∃ u p v, w = u ++ Slice.disc p i :: v ∧ i ∉ ShadedPlanar.discs u ∧
      i ∉ ShadedPlanar.discs v := by
  obtain ⟨g, hg, hgi⟩ := List.mem_filterMap.mp hi
  obtain ⟨u, v, rfl⟩ := List.append_of_mem hg
  cases g with
  | min p => simp [Slice.name?] at hgi
  | max p => simp [Slice.name?] at hgi
  | disc p j =>
    obtain rfl : j = i := by simpa [Slice.name?] using hgi
    have h : (ShadedPlanar.discs u ++ j :: ShadedPlanar.discs v).Nodup := by
      simpa [ShadedPlanar.discs, List.filterMap_cons, Slice.name?] using hn
    rw [List.nodup_append, List.nodup_cons] at h
    exact ⟨u, p, v, rfl, fun hu => h.2.2 j hu j List.mem_cons_self rfl, h.2.1.1⟩

/-- The value is additive in each argument. -/
theorem eval_update_add {w : List (Slice ι)} (hn : (ShadedPlanar.discs w).Nodup) {i : ι}
    (hi : i ∈ ShadedPlanar.discs w) (x : ∀ i, W (c i)) (a b : W (c i)) (y : W s) :
    K.eval (Function.update x i (a + b)) w y =
      K.eval (Function.update x i a) w y + K.eval (Function.update x i b) w y := by
  obtain ⟨u, p, v, rfl, hu, hv⟩ := exists_split_disc hn hi
  have h1 : ∀ (a : W (c i)) (z : W s) (l : List (Slice ι)), i ∉ ShadedPlanar.discs l →
      K.eval (Function.update x i a) l z = K.eval x l z := fun a z l hl =>
    K.eval_congr (c := c) (x' := x)
      (fun j hj => Function.update_of_ne (fun e : j = i => hl (e ▸ hj)) a x) z
  simp [eval_append, stepOp, h1 _ _ u hu, h1 _ _ v hv]

/-- The value is homogeneous in each argument. -/
theorem eval_update_smul {w : List (Slice ι)} (hn : (ShadedPlanar.discs w).Nodup) {i : ι}
    (hi : i ∈ ShadedPlanar.discs w) (x : ∀ i, W (c i)) (r : ℂ) (a : W (c i)) (y : W s) :
    K.eval (Function.update x i (r • a)) w y = r • K.eval (Function.update x i a) w y := by
  obtain ⟨u, p, v, rfl, hu, hv⟩ := exists_split_disc hn hi
  have h1 : ∀ (a : W (c i)) (z : W s) (l : List (Slice ι)), i ∉ ShadedPlanar.discs l →
      K.eval (Function.update x i a) l z = K.eval x l z := fun a z l hl =>
    K.eval_congr (c := c) (x' := x)
      (fun j hj => Function.update_of_ne (fun e : j = i => hl (e ▸ hj)) a x) z
  simp [eval_append, stepOp, h1 _ _ u hu, h1 _ _ v hv]

end Update

/-! ### Valid lists -/

variable {X : ι → Colour} {x : ∀ i, W (X i).1}

/-- A valid slice gives the expected number of points. -/
theorem stepOp_mem (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a : ℕ} {g : Slice ι}
    (hg : g.Fits X s a) {y : W s} (hy : y ∈ K.gr s a) :
    K.stepOp x g y ∈ K.gr s (a - g.inp + g.out X) := by
  cases g with
  | min p => exact K.cup_mem hy hg
  | max p =>
    change p + 2 ≤ a at hg
    exact K.cap_mem (m := a - 2) (by rwa [Nat.sub_add_cancel (by omega)]) (by omega)
  | disc p i => exact K.ins_mem (by rw [← sliceShade_eq]; exact hg.2.symm) (hx i) hy hg.1

/-- A valid list gives the expected number of points. -/
theorem eval_mem (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b : ℕ} {w : List (Slice ι)}
    (hw : Valid X s a w b) {y : W s} (hy : y ∈ K.gr s a) : K.eval x w y ∈ K.gr s b := by
  induction w generalizing a y with
  | nil => cases hw; exact hy
  | cons g w ih => exact ih hw.2 (K.stepOp_mem hx hw.1 hy)

/-- A minimum or a disc is the insertion of a box with an even number of points. -/
theorem exists_box (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a : ℕ} {g : Slice ι}
    (hg : g.Fits X s a) (hmax : ∀ p, g ≠ Slice.max p) :
    ∃ (t : Bool) (j : ℕ) (z : W t), Even j ∧ t = shade s g.pos ∧ z ∈ K.gr t j ∧ g.out X = j ∧
      g.inp = 0 ∧ g.pos ≤ a ∧
      ∀ q, shade s q = t → ∀ m, q ≤ m → ∀ y ∈ K.gr s m,
        K.stepOp x (g.setPos q) y = K.ins q z y := by
  cases g with
  | max p => exact absurd rfl (hmax p)
  | min p =>
    refine ⟨shade s p, 2, K.cup 0 (K.unit _), even_two, rfl, K.cup_mem (K.unit_mem _) le_rfl, rfl,
      rfl, hg, fun q hq m hqm y hy => ?_⟩
    show K.cup q y = K.ins q (K.cup 0 (K.unit _)) y
    rw [K.cup_eq_ins hy hqm, hq]
  | disc p i =>
    obtain ⟨hp, hs⟩ : p ≤ a ∧ shade s p = (X i).1 := by
      rw [← sliceShade_eq]; exact hg
    exact ⟨(X i).1, 2 * (X i).2, x i, even_two_mul _, hs.symm, hx i, rfl, rfl, hp,
      fun q _ m _ y _ => rfl⟩

/-- Two slices side by side may exchange their heights. -/
theorem eval_exchange (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b : ℕ}
    {l l' : List (Slice ι)} (he : ShadedPlanar.Exchange X l l') (hl : Valid X s a l b)
    (hl' : Valid X s a l' b) {y : W s} (hy : y ∈ K.gr s a) :
    K.eval x l y = K.eval x l' y := by
  obtain ⟨g, h, d, rfl, rfl⟩ := he
  obtain ⟨hg, hh, -⟩ := hl
  obtain ⟨hh', -, -⟩ := hl'
  rw [eval_cons, eval_cons, eval_nil, eval_cons, eval_cons, eval_nil]
  by_cases hgm : ∃ p, g = Slice.max p
  · obtain ⟨p, rfl⟩ := hgm
    change p + 2 ≤ a at hg
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
    change (h.setPos (p + d)).Fits X s m at hh
    show K.stepOp x (h.setPos (p + d)) (K.cap p y) =
      K.cap p (K.stepOp x (h.setPos (p + 2 + d)) y)
    by_cases hhm : ∃ q, h = Slice.max q
    · obtain ⟨q, rfl⟩ := hhm
      change p + d + 2 ≤ m at hh
      show K.cap (p + d) (K.cap p y) = K.cap p (K.cap (p + 2 + d) y)
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      rw [show p + 2 + d = p + d + 2 by omega]
      exact (K.cap_cap hy (by omega) (by omega)).symm
    · obtain ⟨t, j, z, -, ht, hz, -, -, hpos, hst⟩ := K.exists_box hx hh (by
        intro q hq; cases h <;> simp_all [Slice.setPos])
      have hset : ∀ q q', (h.setPos q).setPos q' = h.setPos q' := fun q q' => by cases h <;> rfl
      have hposq : ∀ q, (h.setPos q).pos = q := fun q => by cases h <;> rfl
      rw [hposq] at ht hpos
      simp only [hset] at hst
      rw [hst _ ht.symm m hpos _ (K.cap_mem hy (by omega)),
        hst (p + 2 + d) (by rw [show p + 2 + d = p + d + 2 by omega, shade_add_two, ht])
          (m + 2) (by omega) _ hy,
        show p + 2 + d = p + d + 2 by omega, K.cap_ins_left ht hz hy (by omega) hpos]
  · obtain ⟨t, j, z, hj, ht, hz, hout, hinp, hpa, hst⟩ :=
      K.exists_box hx hg fun p hp => hgm ⟨p, hp⟩
    rw [hout, hinp] at hh
    rw [hinp] at hh'
    rw [hout, hinp]
    simp only [Nat.sub_zero, Nat.add_zero] at hh hh' ⊢
    have hgop : ∀ m, g.pos ≤ m → ∀ v ∈ K.gr s m, K.stepOp x g v = K.ins g.pos z v :=
      fun m hm v hv => by
        refine Eq.trans ?_ (hst g.pos ht.symm m hm v hv)
        cases g <;> rfl
    rw [hgop a hpa y hy]
    generalize g.pos = p at *
    by_cases hhm : ∃ q, h = Slice.max q
    · obtain ⟨q, rfl⟩ := hhm
      change p + d + 2 ≤ a at hh'
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
      show K.cap (p + j + d) (K.ins p z y) = K.stepOp x g (K.cap (p + d) y)
      rw [hgop m (by omega) _ (K.cap_mem hy (by omega)),
        show p + j + d = p + d + j by omega,
        K.cap_ins_right ht hz hy (by omega) (by omega)]
    · obtain ⟨t', j', z', -, ht', hz', -, -, hpos', hst'⟩ := K.exists_box hx hh' (by
        intro q hq; cases h <;> simp_all [Slice.setPos])
      have hset : ∀ q q', (h.setPos q).setPos q' = h.setPos q' := fun q q' => by cases h <;> rfl
      have hposq : ∀ q, (h.setPos q).pos = q := fun q => by cases h <;> rfl
      rw [hposq] at ht' hpos'
      simp only [hset] at hst'
      have hsh : shade s (p + d + j) = t' := by rw [shade_add_even _ _ hj, ht']
      rw [hst' _ ht'.symm a hpos' y hy,
        hgop (a + j') (by omega) _ (K.ins_mem ht' hz' hy hpos'),
        show p + j + d = p + d + j by omega,
        hst' _ hsh (a + j) (by omega) _ (K.ins_mem ht hz hy hpa)]
      exact (K.ins_comm ht ht' hsh.symm hz hz' hy (by omega) hpos').symm

/-- A zigzag is straight. -/
theorem eval_zigzag {a b : ℕ} {l : List (Slice ι)} (hz : ShadedPlanar.Zigzag l)
    (hl : Valid X s a l b) {y : W s} (hy : y ∈ K.gr s a) : K.eval x l y = y := by
  obtain ⟨p, rfl | rfl⟩ := hz
  · obtain ⟨-, h, -⟩ := hl
    change p + 1 + 2 ≤ a + 2 at h
    exact K.cap_succ_cup hy (by omega)
  · obtain ⟨h, -, -⟩ := hl
    exact K.cap_cup_succ hy h

/-- Nested minima are the insertion of nested cups on nothing. -/
theorem eval_mins {p m : ℕ} (hp : p ≤ m) {y : W s} (hy : y ∈ K.gr s m) (n : ℕ) :
    K.eval x (ShadedPlanar.mins p n) y = K.ins p (K.idn (shade s p) n) y := by
  induction n with
  | zero => simp [ShadedPlanar.mins, K.unit_ins rfl hy hp]
  | succ n ih =>
    rw [show (ShadedPlanar.mins p (n + 1) : List (Slice ι)) =
        ShadedPlanar.mins p n ++ [Slice.min (p + n)] by
      simp [ShadedPlanar.mins, List.range_succ], eval_append, ih, eval_cons, eval_nil, idn_succ,
      K.ins_cup rfl (K.idn_mem n) hy hp (by omega)]
    rfl

/-- Nested maxima are nested caps. -/
theorem eval_maxes (p n : ℕ) (y : W s) :
    K.eval x (ShadedPlanar.maxes p n) y = K.contract p n y := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [show (ShadedPlanar.maxes p (n + 1) : List (Slice ι)) =
        ShadedPlanar.maxes (p + 1) n ++ [Slice.max p] by
      simp [ShadedPlanar.maxes, List.range_succ_eq_map, Function.comp_def, List.map_reverse,
        Nat.add_assoc, Nat.add_comm 1], eval_append, ih, eval_cons, eval_nil, contract_succ]
    rfl

/-! ### Gluing and renaming -/

/-- A renamed and shifted list above an insertion is the insertion of its value. -/
theorem eval_map_shift {t : Bool} {x' : ∀ i, W (X i).1} {c' : κ → Bool} {z : ∀ k, W (c' k)}
    (f : ι → κ) (hf : ∀ i, (⟨c' (f i), z (f i)⟩ : Σ t, W t) = ⟨(X i).1, x' i⟩)
    (hx : ∀ i, x' i ∈ K.gr (X i).1 (2 * (X i).2)) {p m : ℕ} (hp : p ≤ m) (ht : t = shade s p)
    {y : W s} (hy : y ∈ K.gr s m) {a b : ℕ} {w : List (Slice ι)} (hw : Valid X t a w b)
    {v : W t} (hv : v ∈ K.gr t a) :
    K.eval z (w.map fun g => (g.map f).shift p) (K.ins p v y) = K.ins p (K.eval x' w v) y := by
  induction w generalizing a v with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [List.map_cons, eval_cons, eval_cons, ← ih hw (K.stepOp_mem hx hg hv)]
    congr 1
    cases g with
    | min q => exact (K.ins_cup ht hv hy hp hg).symm
    | max q =>
      change q + 2 ≤ a at hg
      exact (K.ins_cap (q := q) (j := a - 2) ht (by rwa [Nat.sub_add_cancel (by omega)]) hy hp
        (by omega)).symm
    | disc q i =>
      have key : ∀ A B : Σ t, W t, A = B → ∀ (q : ℕ) (u : W s),
          K.ins q A.2 u = K.ins q B.2 u := by
        rintro A B rfl q u; rfl
      refine (key _ _ (hf i) _ _).trans ?_
      refine (K.ins_ins ht ?_ hv (hx i) hy hp hg.1).symm
      rw [← sliceShade_eq]; exact hg.2.symm

/-- Gluing is composition. -/
theorem eval_glueWord {J : Type} {I : J → Type} {Z : ∀ j, I j → Colour} {Y : J → Colour}
    (S : ∀ j, ShadedPlanar.Picture (Z j) (Y j)) (z : ∀ q : Σ j, I j, W (Z q.1 q.2).1)
    (hz : ∀ q : Σ j, I j, z q ∈ K.gr (Z q.1 q.2).1 (2 * (Z q.1 q.2).2)) {a b : ℕ}
    {w : List (Slice J)} (hw : Valid Y s a w b) {y : W s} (hy : y ∈ K.gr s a) :
    K.eval z (ShadedPlanar.glueWord (fun j => (S j).word) w) y =
      K.eval (fun j => K.eval (fun i => z ⟨j, i⟩) (S j).word (K.unit (Y j).1)) w y := by
  induction w generalizing a y with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    simp only [ShadedPlanar.glueWord, List.flatMap_cons]
    rw [eval_append, eval_cons, ← ih hw (K.stepOp_mem
      (fun j => K.eval_mem (fun i => hz ⟨j, i⟩) (S j).valid (K.unit_mem _)) hg hy)]
    congr 1
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p j =>
      have ht : (Y j).1 = shade s p := by rw [← sliceShade_eq]; exact hg.2.symm
      show K.eval z ((S j).word.map fun g => (g.map (Sigma.mk j)).shift p) y = K.ins p _ y
      conv_lhs => rw [← K.unit_ins ht hy hg.1]
      exact K.eval_map_shift (Sigma.mk j) (fun _ => rfl) (fun i => hz ⟨j, i⟩) hg.1 ht hy
        (S j).valid (K.unit_mem _)

/-- Maps that commute with cups, caps and insertions commute with every valid list of slices. -/
theorem map_eval {W' : Bool → Type*} [∀ s, AddCommGroup (W' s)] [∀ s, Module ℂ (W' s)]
    (K' : SliceCalculus W') (φ : ∀ s, W s →ₗ[ℂ] W' s)
    (hcup : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ K.gr s m → p ≤ m →
      φ s (K.cup p y) = K'.cup p (φ s y))
    (hcap : ∀ {s : Bool} {p m : ℕ} {y : W s}, y ∈ K.gr s (m + 2) → p ≤ m →
      φ s (K.cap p y) = K'.cap p (φ s y))
    (hins : ∀ {s t : Bool} {p m j : ℕ} {z : W t} {y : W s}, t = shade s p → z ∈ K.gr t j →
      Even j → y ∈ K.gr s m → p ≤ m → φ s (K.ins p z y) = K'.ins p (φ t z) (φ s y))
    (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b : ℕ} {w : List (Slice ι)}
    (hw : Valid X s a w b) {y : W s} (hy : y ∈ K.gr s a) :
    φ s (K.eval x w y) = K'.eval (fun i => φ (X i).1 (x i)) w (φ s y) := by
  induction w generalizing a y with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [eval_cons, eval_cons, ih hw (K.stepOp_mem hx hg hy)]
    congr 1
    cases g with
    | min p => exact hcup hy hg
    | max p =>
      change p + 2 ≤ a at hg
      exact hcap (m := a - 2) (by rwa [Nat.sub_add_cancel (by omega)]) (by omega)
    | disc p i =>
      refine hins ?_ (hx i) (even_two_mul _) hy hg.1
      rw [← sliceShade_eq]; exact hg.2.symm

/-- A contractible closed string counts the loop value. -/
theorem eval_loop (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b p : ℕ}
    {u v : List (Slice ι)} (h : Valid X s a (u ++ [Slice.min p, Slice.max p] ++ v) b) {y : W s}
    (hy : y ∈ K.gr s a) :
    K.eval x (u ++ [Slice.min p, Slice.max p] ++ v) y = (K.δ : ℂ) • K.eval x (u ++ v) y := by
  obtain ⟨m', h, -⟩ := valid_append_iff.mp h
  obtain ⟨m, hu, hp, -⟩ := valid_append_iff.mp h
  rw [eval_append, eval_append, eval_append, eval_cons, eval_cons, eval_nil, ← map_smul]
  congr 1
  exact K.cap_cup_self (K.eval_mem hx hu hy) hp

end SliceCalculus

namespace StarCalculus

variable (K : StarCalculus W) {s : Bool} {ι : Type} {X : ι → Colour} {x : ∀ i, W (X i).1}

/-- A box turned once around to the other side is the box. -/
theorem turn_left {n : ℕ} {z : W s} (hn : Even n) (hz : z ∈ K.gr s n) :
    K.contract 0 n (K.ins n z (K.idn s n)) = z := by
  have hs : s = shade s n := (shade_even s hn).symm
  have hm : K.ins n z (K.idn s n) ∈ K.gr s (0 + n + (n + n)) := by
    convert K.ins_mem hs hz (K.idn_mem n) (by omega) using 2
    omega
  have h := K.adj_contract (b := n) (c := 0) (d := n) hm
  rw [K.adj_ins hs hz (K.idn_mem n) (by omega), K.adj_idn, Nat.add_sub_cancel_right] at h
  have ht : K.contract n n (K.ins n (K.adj z) (K.idn s n)) = K.adj z := K.turn hn (K.adj_mem hz)
  rw [ht] at h
  exact (K.adj_adj _).symm.trans ((congrArg K.adj h).trans (K.adj_adj z))

/-- A full turn of one disc changes nothing. -/
theorem eval_turn (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b : ℕ}
    {l l' : List (Slice ι)} (ht : ShadedPlanar.Turn X l l') (hl : Valid X s a l b) {y : W s}
    (hy : y ∈ K.gr s a) : K.eval x l y = K.eval x l' y := by
  obtain ⟨p, i, rfl, hl'⟩ := ht
  obtain ⟨hpa, hs⟩ : p ≤ a ∧ shade s p = (X i).1 := by
    rw [← sliceShade_eq]; exact hl.1
  set n := 2 * (X i).2 with hn
  have he : Even n := even_two_mul _
  have ht1 : (X i).1 = shade (shade s p) n := by rw [shade_even _ he, hs]
  have h0 : K.eval x (ShadedPlanar.mins p n ++ [Slice.disc (p + n) i]) y =
      K.ins p (K.ins n (x i) (K.idn (shade s p) n)) y := by
    rw [SliceCalculus.eval_append, K.eval_mins hpa hy, SliceCalculus.eval_cons,
      SliceCalculus.eval_nil]
    exact (K.ins_ins rfl ht1 (K.idn_mem n) (hx i) hy hpa (by omega)).symm
  have hm : K.ins n (x i) (K.idn (shade s p) n) ∈ K.gr (shade s p) (n + (n + n)) := by
    convert K.ins_mem ht1 (hx i) (K.idn_mem n) (by omega) using 2
    omega
  have key : ∀ c, c ≤ n → K.contract c n (K.ins n (x i) (K.idn (X i).1 n)) = x i →
      K.eval x (ShadedPlanar.mins p n ++ Slice.disc (p + n) i :: ShadedPlanar.maxes (p + c) n) y =
        K.ins p (x i) y := by
    intro c hc hxc
    rw [show ShadedPlanar.mins p n ++ Slice.disc (p + n) i :: ShadedPlanar.maxes (p + c) n =
      (ShadedPlanar.mins p n ++ [Slice.disc (p + n) i]) ++ ShadedPlanar.maxes (p + c) n by simp,
      SliceCalculus.eval_append, h0, K.eval_maxes, ← K.ins_contract rfl hm hy hc hpa]
    revert hm
    generalize shade s p = t at hs
    subst hs
    intro _
    rw [hxc]
  rw [SliceCalculus.eval_cons, SliceCalculus.eval_nil]
  rcases hl' with rfl | rfl
  · exact (key n le_rfl (K.turn he (hx i))).symm
  · show K.ins p (x i) y = _
    simpa using (key 0 (Nat.zero_le _) (K.turn_left he (hx i))).symm

/-- An elementary move of planar isotopy does not change the value. -/
theorem eval_step (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b : ℕ}
    {w w' : List (Slice ι)} (h : ShadedPlanar.Step X w w') (hw : Valid X s a w b)
    (hw' : Valid X s a w' b) {y : W s} (hy : y ∈ K.gr s a) :
    K.eval x w y = K.eval x w' y := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := h
  obtain ⟨m₂, hw, hv⟩ := valid_append_iff.mp hw
  obtain ⟨m₁, hu, hlv⟩ := valid_append_iff.mp hw
  obtain ⟨n₂, hw', hv'⟩ := valid_append_iff.mp hw'
  obtain ⟨n₁, hu', hlv'⟩ := valid_append_iff.mp hw'
  obtain rfl := valid_unique hu hu'
  rw [SliceCalculus.eval_append, SliceCalculus.eval_append, SliceCalculus.eval_append,
    SliceCalculus.eval_append]
  congr 1
  have hy' := K.eval_mem hx hu hy
  rcases hl with ⟨hz, rfl⟩ | hex | htu
  · rw [K.eval_zigzag hz hlv hy', SliceCalculus.eval_nil]
  · obtain ⟨g, k, d, rfl, rfl⟩ := hex
    refine K.eval_exchange hx ⟨g, k, d, rfl, rfl⟩ hlv (b := m₂) ?_ hy'
    have e : m₂ = n₂ := by
      obtain ⟨hg, hk, hm⟩ := hlv
      obtain ⟨hk', hg', hn⟩ := hlv'
      change _ = m₂ at hm
      change _ = n₂ at hn
      have h1 := hg.inp_le
      have h2 := hk.inp_le
      have h3 := hk'.inp_le
      have h4 := hg'.inp_le
      have e1 : ∀ q, (k.setPos q).inp = k.inp := fun q => by cases k <;> rfl
      have e2 : ∀ q, (k.setPos q).out X = k.out X := fun q => by cases k <;> rfl
      simp only [e1, e2] at hm hn h2 h3 h4
      omega
    rwa [e]
  · exact K.eval_turn hx htu hlv hy'

/-- The mirror image of a list gives the reflected value. -/
theorem eval_mirrorWord (hx : ∀ i, x i ∈ K.gr (X i).1 (2 * (X i).2)) {a b : ℕ}
    {w : List (Slice ι)} (hw : Valid X s a w b) {y : W s} (hy : y ∈ K.gr s a) :
    K.eval (fun i => K.adj (x i)) (ShadedPlanar.mirrorWord X a w) (K.adj y) =
      K.adj (K.eval x w y) := by
  induction w generalizing a y with
  | nil => rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := hw
    rw [ShadedPlanar.mirrorWord, SliceCalculus.eval_cons, SliceCalculus.eval_cons,
      ← ih hw (K.stepOp_mem hx hg hy)]
    congr 1
    cases g with
    | min p => exact (K.adj_cup hy hg).symm
    | max p =>
      change p + 2 ≤ a at hg
      obtain ⟨m, rfl⟩ : ∃ m, a = m + 2 := ⟨a - 2, by omega⟩
      show K.cap (m + 2 - (p + 2)) (K.adj y) = K.adj (K.cap p y)
      rw [K.adj_cap hy (by omega), show m + 2 - (p + 2) = m - p by omega]
    | disc p i =>
      refine (K.adj_ins ?_ (hx i) hy hg.1).symm
      rw [← sliceShade_eq]; exact hg.2.symm

section Axioms

open ShadedPlanar

universe u

variable {P : Colour → Type u} [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]

/-- Operations that are computed in a calculus, through injective maps into its graded pieces,
form a planar star algebra with the loop value of the calculus. -/
theorem isPlanarStarAlgebra (O : Operations P) (emb : ∀ c, P c →ₗ[ℂ] W c.1)
    (hinj : ∀ c, Function.Injective (emb c)) (hmem : ∀ c x, emb c x ∈ K.gr c.1 (2 * c.2))
    (hact : ∀ {κ : Type} {Z : κ → Colour} {Y : Colour} (T : Picture Z Y) (z : ∀ i, P (Z i)),
      emb Y (O.act T z) = K.eval (fun i => emb (Z i) (z i)) T.word (K.unit Y.1))
    (hstar : ∀ (c : Colour) (z : P c), emb c (O.star z) = K.adj (emb c z)) :
    IsPlanarStarAlgebra O ∧ HasLoopValue O (K.δ : ℂ) := by
  have hZ : ∀ {κ : Type} {Z : κ → Colour} (z : ∀ i, P (Z i)) (i : κ),
      emb (Z i) (z i) ∈ K.gr (Z i).1 (2 * (Z i).2) := fun z i => hmem _ _
  refine ⟨{
    multilinear := ?_
    isotopic := ?_
    act_one := ?_
    act_relabel := ?_
    act_glue := ?_
    star_star := ?_
    star_add := ?_
    star_smul := ?_
    act_mirror := ?_ }, ?_⟩
  · intro κ Z Y T
    classical
    refine ⟨MultilinearMap.mk' (fun z => O.act T z) ?_ ?_, fun z => rfl⟩
    · intro z i p q
      refine hinj Y ?_
      have key : ∀ r : P (Z i), (fun j => emb (Z j) (Function.update z i r j)) =
          Function.update (fun j => emb (Z j) (z j)) i (emb (Z i) r) := fun r =>
        funext fun j => Function.apply_update (fun j => emb (Z j)) z i r j
      rw [map_add, hact, hact, hact, key, key, key, map_add]
      exact K.eval_update_add (c := fun i => (Z i).1) T.nodup (T.mem i) _ _ _ _
    · intro z i r p
      refine hinj Y ?_
      have key : ∀ r : P (Z i), (fun j => emb (Z j) (Function.update z i r j)) =
          Function.update (fun j => emb (Z j) (z j)) i (emb (Z i) r) := fun r =>
        funext fun j => Function.apply_update (fun j => emb (Z j)) z i r j
      rw [map_smul, hact, hact, key, key, map_smul]
      exact K.eval_update_smul (c := fun i => (Z i).1) T.nodup (T.mem i) _ _ _ _
  · intro κ Z Y T T' h z
    refine hinj Y ?_
    rw [hact, hact]
    induction h with
    | rel T₁ T₂ h₁ => exact K.eval_step (hZ z) h₁ T₁.valid T₂.valid (K.unit_mem _)
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro c z
    refine hinj c ?_
    rw [hact]
    exact K.ins_unit (hmem c (z ()))
  · intro κ κ' Z Y T e z
    refine hinj Y ?_
    rw [hact, hact]
    have hsig : ∀ k k' : κ', k = k' →
        (⟨(Z k).1, emb (Z k) (z k)⟩ : Σ t, W t) = ⟨(Z k').1, emb (Z k') (z k')⟩ := by
      rintro k k' rfl; rfl
    have h := K.eval_map_shift (s := Y.1) (t := Y.1) (c' := fun i => ((Z ∘ e) i).1)
      (z := fun i => emb (Z (e i)) (z (e i))) (x' := fun k => emb (Z k) (z k)) e.symm
      (fun k => hsig _ _ (e.apply_symm_apply k)) (hZ z) (p := 0) (m := 0) le_rfl rfl
      (K.unit_mem _) T.valid (K.unit_mem _)
    rw [K.ins_unit (K.unit_mem _),
      K.ins_unit (K.eval_mem (hZ z) T.valid (K.unit_mem _))] at h
    exact h
  · intro J I Z Y Z' T S z
    refine hinj Z' ?_
    rw [hact, hact]
    simp only [hact]
    exact K.eval_glueWord S _ (fun q => hmem _ _) T.valid (K.unit_mem _)
  · exact fun z => hinj _ (by rw [hstar, hstar, K.adj_adj])
  · exact fun z z' => hinj _ (by rw [hstar, map_add, map_add, map_add, hstar, hstar])
  · exact fun r z => hinj _ (by rw [hstar, map_smul, LinearMap.map_smulₛₗ, map_smul, hstar])
  · intro κ Z Y T z
    refine hinj Y ?_
    rw [hact, hstar, hact]
    simp only [hstar]
    have h := K.eval_mirrorWord (hZ z) T.valid (K.unit_mem Y.1)
    rwa [K.adj_unit] at h
  · intro κ Z Y T T' u v p hT' hT z
    refine hinj Y ?_
    rw [map_smul, hact, hact, hT', hT]
    exact K.eval_loop (hZ z) (hT' ▸ T'.valid) (K.unit_mem _)

end Axioms

end StarCalculus

end PlanarEmbedding

end

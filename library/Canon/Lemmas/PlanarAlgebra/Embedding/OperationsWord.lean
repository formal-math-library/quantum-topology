/-
The operation of a tangle in standard form, computed one slice at a time.
-/
import Canon.Lemmas.PlanarAlgebra.Embedding.Calculus
import Canon.PlanarAlgebra.Shaded.Algebra
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Pi

/-!
# Tangles slice by slice

In a shaded planar algebra the tangles with a single extremum above one disc and those with one
disc placed on top of another give linear maps on the product of all spaces of one shading.  The
axioms imply that the operation of every tangle in standard form is the composite of these maps
along its list of slices.
-/

noncomputable section

namespace PlanarEmbedding

open ShadedPlanar

universe u

variable {P : Colour → Type u}

/-- The product of the spaces whose distinguished interval has shading `s`. -/
abbrev Tower (P : Colour → Type u) (s : Bool) : Type u :=
  ∀ k, P (s, k)

/-- The two notions of alternating shading agree. -/
theorem shade_eq_shade (s : Bool) (p : ℕ) : shade s p = ShadedPlanar.shade s p := by
  induction p with
  | zero => simp [shade, ShadedPlanar.shade]
  | succ p ih => simp [shade_succ, ih, ShadedPlanar.shade, Nat.bodd_succ]

/-- The number of strands keeps its parity along a list of slices. -/
theorem valid_mod_two {ι : Type} {X : ι → Colour} {s : Bool} {a b : ℕ} {w : List (Slice ι)}
    (h : Valid X s a w b) : a % 2 = b % 2 := by
  induction w generalizing a with
  | nil => exact congrArg (· % 2) h
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have := hg.inp_le
    have hi := ih hw
    cases g <;> simp only [Slice.inp, Slice.out] at * <;> omega

/-- A valid list of slices can be cut after any slice. -/
theorem valid_of_append {ι : Type} {X : ι → Colour} {s : Bool} {a c : ℕ}
    {w w' : List (Slice ι)} (h : Valid X s a (w ++ w') c) :
    ∃ b, Valid X s a w b ∧ Valid X s b w' c := by
  induction w generalizing a with
  | nil => exact ⟨a, rfl, h⟩
  | cons g w ih =>
    obtain ⟨b, h₁, h₂⟩ := ih h.2
    exact ⟨b, ⟨h.1, h₁⟩, h₂⟩

/-- Renaming discs without changing their colours keeps a list of slices valid. -/
theorem valid_map_iff {ι κ : Type} {X : κ → Colour} {f : ι → κ} {s : Bool} {a b : ℕ}
    {w : List (Slice ι)} :
    Valid X s a (w.map (Slice.map f)) b ↔ Valid (fun i => X (f i)) s a w b := by
  induction w generalizing a with
  | nil => rfl
  | cons g w ih =>
    cases g <;>
      simp [Valid, Slice.Fits, Slice.map, Slice.inp, Slice.out, ih]

/-- Renaming the discs renames their list. -/
theorem discs_map {ι κ : Type} (f : ι → κ) (w : List (Slice ι)) :
    discs (w.map (Slice.map f)) = (discs w).map f := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons, discs_cons, discs_cons, ih]
    cases g <;> rfl

/-- A list of slices all of whose discs satisfy a condition comes from the discs satisfying
it. -/
theorem exists_map_val {ι : Type} {Q : ι → Prop} {w : List (Slice ι)}
    (h : ∀ i ∈ discs w, Q i) :
    ∃ w' : List (Slice {i // Q i}), w'.map (Slice.map Subtype.val) = w := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons g w ih =>
    rw [discs_cons] at h
    obtain ⟨w', rfl⟩ := ih fun i hi => h i (List.mem_append_right _ hi)
    cases g with
    | min p => exact ⟨Slice.min p :: w', rfl⟩
    | max p => exact ⟨Slice.max p :: w', rfl⟩
    | disc p i =>
      exact ⟨Slice.disc p ⟨i, h i (List.mem_append_left _ (by simp [Slice.name?]))⟩ :: w', rfl⟩

/-- The discs of a list with one slice. -/
theorem discs_singleton {ι : Type} (g : Slice ι) : discs [g] = g.name?.toList := by
  cases g <;> rfl

/-- Two tangles with the same slices are equal. -/
theorem picture_eq_of_word {ι : Type} {X : ι → Colour} {Y : Colour} {T T' : Picture X Y}
    (h : T.word = T'.word) : T = T' := by
  cases T
  cases T'
  cases h
  rfl

/-- The tangle with one minimum above a disc. -/
def minPicture (s : Bool) (p k : ℕ) (hp : p ≤ 2 * k) :
    Picture (fun _ : Unit => ((s, k) : Colour)) (s, k + 1) where
  word := [Slice.disc 0 (), Slice.min p]
  valid := ⟨⟨Nat.le_refl 0, by simp [ShadedPlanar.shade]⟩,
    by simpa [Slice.Fits, Slice.inp, Slice.out] using hp,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs, Slice.name?, List.filterMap_cons]
  mem _ := by simp [discs, Slice.name?]

/-- The tangle with one maximum above a disc. -/
def maxPicture (s : Bool) (p k : ℕ) (hp : p ≤ 2 * k) :
    Picture (fun _ : Unit => ((s, k + 1) : Colour)) (s, k) where
  word := [Slice.disc 0 (), Slice.max p]
  valid := ⟨⟨Nat.le_refl 0, by simp [ShadedPlanar.shade]⟩,
    by simp [Slice.Fits, Slice.inp, Slice.out]; omega,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs, Slice.name?, List.filterMap_cons]
  mem _ := by simp [discs, Slice.name?]

/-- The colours of the two discs of an insertion: `false` is inserted into `true`. -/
abbrev pairColour (c d : Colour) : Bool → Colour := fun b => bif b then d else c

/-- The tangle with one disc inserted above another. -/
def insPicture {t s : Bool} {p j k n : ℕ} (hp : p ≤ 2 * k) (ht : t = ShadedPlanar.shade s p)
    (hn : n = k + j) : Picture (pairColour (t, j) (s, k)) (s, n) where
  word := [Slice.disc 0 true, Slice.disc p false]
  valid := ⟨⟨Nat.le_refl 0, by simp [ShadedPlanar.shade]⟩,
    ⟨by simpa [Slice.inp, Slice.out] using hp, ht.symm⟩,
    by simp [Valid, Slice.inp, Slice.out]; omega⟩
  nodup := by simp [discs, Slice.name?]
  mem b := by cases b <;> simp [discs, Slice.name?]

/-- A pair of elements as a family on the two discs of an insertion. -/
def pairFamily {c d : Colour} (x : P c) (y : P d) : ∀ b, P (pairColour c d b)
  | false => x
  | true => y

variable [∀ c, AddCommGroup (P c)] [∀ c, Module ℂ (P c)]
variable {O : Operations P}

/-- A tangle with one disc gives a linear map. -/
def unaryMap (h : IsPlanarAlgebra O) {c Y : Colour}
    (T : Picture (fun _ : Unit => c) Y) : P c →ₗ[ℂ] P Y where
  toFun a := O.act T fun _ => a
  map_add' a b := by
    obtain ⟨f, hf⟩ := h.multilinear T
    have e : ∀ a : P c, (fun _ : Unit => a) = Function.update (fun _ => (0 : P c)) () a :=
      fun a => funext fun _ => by simp
    rw [← hf, ← hf, ← hf, e (a + b), f.map_update_add, ← e, ← e]
  map_smul' r a := by
    obtain ⟨f, hf⟩ := h.multilinear T
    have e : ∀ a : P c, (fun _ : Unit => a) = Function.update (fun _ => (0 : P c)) () a :=
      fun a => funext fun _ => by simp
    rw [← hf, ← hf, e (r • a), f.map_update_smul, ← e, RingHom.id_apply]

/-- A tangle with two discs gives a bilinear map. -/
def binaryMap (h : IsPlanarAlgebra O) {c d Y : Colour}
    (T : Picture (pairColour c d) Y) : P c →ₗ[ℂ] P d →ₗ[ℂ] P Y :=
  have e₁ : ∀ (a a' : P c) (b : P d),
      pairFamily a b = Function.update (pairFamily a' b) false a := fun a a' b => by
    funext i
    cases i <;> simp [pairFamily]
  have e₂ : ∀ (a : P c) (b b' : P d),
      pairFamily a b = Function.update (pairFamily a b') true b := fun a b b' => by
    funext i
    cases i <;> simp [pairFamily]
  LinearMap.mk₂ ℂ (fun a b => O.act T (pairFamily a b))
    (fun a a' b => by
      obtain ⟨f, hf⟩ := h.multilinear T
      simp only [← hf]
      rw [e₁ (a + a') 0 b, f.map_update_add, ← e₁, ← e₁])
    (fun r a b => by
      obtain ⟨f, hf⟩ := h.multilinear T
      simp only [← hf]
      rw [e₁ (r • a) 0 b, f.map_update_smul, ← e₁])
    (fun a b b' => by
      obtain ⟨f, hf⟩ := h.multilinear T
      simp only [← hf]
      rw [e₂ a (b + b') 0, f.map_update_add, ← e₂, ← e₂])
    (fun r a b => by
      obtain ⟨f, hf⟩ := h.multilinear T
      simp only [← hf]
      rw [e₂ a (r • b) 0, f.map_update_smul, ← e₂])

variable (h : IsPlanarAlgebra O) {s t : Bool}

/-- A minimum at the position `p`, on every space of shading `s`. -/
def towerCup (p : ℕ) : Tower P s →ₗ[ℂ] Tower P s :=
  LinearMap.pi fun
    | 0 => 0
    | k + 1 => if hp : p ≤ 2 * k then unaryMap h (minPicture s p k hp) ∘ₗ LinearMap.proj k else 0

/-- A maximum at the position `p`, on every space of shading `s`. -/
def towerCap (p : ℕ) : Tower P s →ₗ[ℂ] Tower P s :=
  LinearMap.pi fun k =>
    if hp : p ≤ 2 * k then unaryMap h (maxPicture s p k hp) ∘ₗ LinearMap.proj (k + 1) else 0

open Classical in
/-- One summand of an insertion at the position `p`. -/
def towerInsTerm (s t : Bool) (p n j : ℕ) : Tower P t →ₗ[ℂ] Tower P s →ₗ[ℂ] P (s, n) :=
  if hp : j ≤ n ∧ p ≤ 2 * (n - j) ∧ t = ShadedPlanar.shade s p then
    (binaryMap h (insPicture (j := j) (k := n - j) (n := n) hp.2.1 hp.2.2 (by omega))).compl₁₂
      (LinearMap.proj j) (LinearMap.proj (n - j))
  else 0

/-- An insertion at the position `p`, on every space of shading `t` into every one of shading
`s`. -/
def towerIns (p : ℕ) : Tower P t →ₗ[ℂ] Tower P s →ₗ[ℂ] Tower P s :=
  LinearMap.mk₂ ℂ (fun x y n => ∑ j ∈ Finset.range (n + 1), towerInsTerm h s t p n j x y)
    (fun x x' y => funext fun n => by simp [Finset.sum_add_distrib])
    (fun r x y => funext fun n => by simp [Finset.smul_sum])
    (fun x y y' => funext fun n => by simp [Finset.sum_add_distrib])
    (fun r x y => funext fun n => by simp [Finset.smul_sum])

/-- An element of one colour in the product of its shading. -/
def towerSingle {c : Colour} : P c →ₗ[ℂ] Tower P c.1 :=
  LinearMap.single ℂ (fun k => P (c.1, k)) c.2

/-- The empty diagram in the product of its shading. -/
def towerUnit (O : Operations P) (s : Bool) : Tower P s :=
  towerSingle (c := (s, 0)) (O.act
    ({ word := [], valid := rfl, nodup := List.nodup_nil, mem := nofun } :
      Picture (Empty.elim : Empty → Colour) (s, 0)) nofun)

/-- A minimum on an element of one colour. -/
theorem towerCup_single {p k : ℕ} (hp : p ≤ 2 * k) (a : P (s, k)) :
    towerCup h p (towerSingle (c := (s, k)) a) =
      towerSingle (c := (s, k + 1)) (O.act (minPicture s p k hp) fun _ => a) := by
  funext n
  cases n with
  | zero => simp [towerCup, towerSingle]
  | succ n =>
    rcases eq_or_ne n k with rfl | hne
    · simp [towerCup, towerSingle, hp, unaryMap]
    · simp only [towerCup, LinearMap.pi_apply, towerSingle, LinearMap.single_apply,
        Pi.single_eq_of_ne (show n + 1 ≠ k + 1 by omega)]
      split_ifs <;> simp [Pi.single_eq_of_ne hne]

/-- A maximum on an element of one colour. -/
theorem towerCap_single {p k : ℕ} (hp : p ≤ 2 * k) (a : P (s, k + 1)) :
    towerCap h p (towerSingle (c := (s, k + 1)) a) =
      towerSingle (c := (s, k)) (O.act (maxPicture s p k hp) fun _ => a) := by
  funext n
  rcases eq_or_ne n k with rfl | hne
  · simp [towerCap, towerSingle, hp, unaryMap]
  · simp only [towerCap, LinearMap.pi_apply, towerSingle, LinearMap.single_apply,
      Pi.single_eq_of_ne hne]
    split_ifs <;> simp [Pi.single_eq_of_ne (show n + 1 ≠ k + 1 by omega)]

/-- An insertion of an element of one colour into another. -/
theorem towerIns_single {p j k : ℕ} (hp : p ≤ 2 * k) (ht : t = ShadedPlanar.shade s p)
    (a : P (t, j)) (b : P (s, k)) :
    towerIns h p (towerSingle (c := (t, j)) a) (towerSingle (c := (s, k)) b) =
      towerSingle (c := (s, k + j))
        (O.act (insPicture hp ht rfl) (pairFamily a b)) := by
  funext n
  show ∑ i ∈ Finset.range (n + 1), _ = _
  rw [Finset.sum_eq_single j (fun i _ hij => ?_) (fun hj => ?_)]
  · rcases eq_or_ne n (k + j) with rfl | hne
    · rw [towerInsTerm, dif_pos ⟨by omega, by simpa using hp, ht⟩]
      simp only [LinearMap.compl₁₂_apply, LinearMap.proj_apply, towerSingle, LinearMap.single_apply,
        Pi.single_eq_same]
      have aux : ∀ k', k' = k → ∀ (h1 : p ≤ 2 * k') (hn : k + j = k' + j),
          binaryMap h (insPicture h1 ht hn) a (Pi.single (M := fun i => P (s, i)) k b k') =
            O.act (insPicture hp ht rfl) (pairFamily a b) := by
        rintro _ rfl h1 hn
        rw [Pi.single_eq_same]
        rfl
      exact aux (k + j - j) (Nat.add_sub_cancel k j) _ _
    · rw [show towerSingle (c := (s, k + j)) (O.act (insPicture hp ht rfl) (pairFamily a b)) n = 0
        from Pi.single_eq_of_ne hne _, towerInsTerm]
      split_ifs with hc
      · simp [towerSingle, Pi.single_eq_of_ne (show n - j ≠ k by omega)]
      · simp
  · rw [towerInsTerm]
    split_ifs <;> simp [towerSingle, Pi.single_eq_of_ne hij]
  · rw [towerInsTerm, dif_neg (by simp at hj; omega)]
    simp

/-- The effect of one slice. -/
def towerStep {ι : Type} {X : ι → Colour} (x : ∀ i, P (X i)) (y : Tower P s) :
    Slice ι → Tower P s
  | Slice.min p => towerCup h p y
  | Slice.max p => towerCap h p y
  | Slice.disc p i => towerIns h p (towerSingle (x i)) y

/-- The effect of a list of slices on the empty diagram. -/
def towerWord {ι : Type} {X : ι → Colour} (x : ∀ i, P (X i)) (s : Bool)
    (w : List (Slice ι)) : Tower P s :=
  w.foldl (towerStep h x) (towerUnit O s)

/-- One more slice is one more step. -/
theorem towerWord_concat {ι : Type} {X : ι → Colour} (x : ∀ i, P (X i))
    (w : List (Slice ι)) (g : Slice ι) :
    towerWord h x s (w ++ [g]) = towerStep h x (towerWord h x s w) g := by
  simp [towerWord]

/-- Renamed discs take the renamed arguments. -/
theorem towerWord_map {ι κ : Type} {X : κ → Colour} (x : ∀ i, P (X i)) (f : ι → κ)
    (w : List (Slice ι)) :
    towerWord h x s (w.map (Slice.map f)) =
      towerWord h (X := fun i => X (f i)) (fun i => x (f i)) s w := by
  rw [towerWord, List.foldl_map]
  congr 1
  funext y g
  cases g <;> rfl

include h in
/-- Filling the disc of a one-slice tangle by a tangle appends the slice. -/
theorem act_unary_glue {ι : Type} {X : ι → Colour} {c Z : Colour} {g : ℕ → Slice Unit}
    (g' : ℕ → Slice ι) (p : ℕ) (U : Picture (fun _ : Unit => c) Z)
    (hU : U.word = [Slice.disc 0 (), g p]) (hg : g p = (g' p).map fun _ => ())
    (hn : (g' p).name? = none) (S : Picture X c) (T : Picture X Z)
    (hT : T.word = S.word ++ [g' p]) (x : ∀ i, P (X i)) :
    O.act T x = O.act U fun _ => O.act S x := by
  let e : (Σ _ : Unit, ι) ≃ ι :=
    ⟨fun q => q.2, fun i => ⟨(), i⟩, fun q => rfl, fun i => rfl⟩
  have key : T.relabel e = U.glue fun _ => S := by
    apply picture_eq_of_word
    simp only [Picture.relabel, Picture.glue, glueWord, hU, hT, hg, List.flatMap_cons,
      List.flatMap_nil, List.map_append, List.map_cons, List.map_nil, List.append_nil]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · refine List.map_congr_left fun g _ => ?_
      cases g <;> rfl
    · cases hgp : g' p with
      | min q => simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos]
      | max q => simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos]
      | disc q i => simp [hgp, Slice.name?] at hn
  rw [← h.act_relabel T e x, key]
  exact h.act_glue U (fun _ => S) fun q => x (e q)

/-- The bijection that singles out one disc. -/
def splitEquiv {ι : Type} [DecidableEq ι] (i₀ : ι) :
    (Σ b : Bool, (bif b then {i : ι // i ≠ i₀} else Unit)) ≃ ι where
  toFun
    | ⟨true, q⟩ => q.1
    | ⟨false, _⟩ => i₀
  invFun i := if hi : i = i₀ then ⟨false, ()⟩ else ⟨true, ⟨i, hi⟩⟩
  left_inv := by
    rintro ⟨_ | _, q⟩
    · simp only [dite_true]
      rfl
    · simp [q.2]
  right_inv i := by by_cases hi : i = i₀ <;> simp [hi]

/-- The operation of a tangle is the composite of the effects of its slices. -/
theorem single_act_eq_towerWord {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    (x : ∀ i, P (X i)) : towerSingle (O.act T x) = towerWord h x Y.1 T.word := by
  classical
  suffices H : ∀ (m : ℕ) (ι : Type) (X : ι → Colour) (s : Bool) (n : ℕ)
      (T : Picture X (s, n)) (x : ∀ i, P (X i)), T.word.length = m →
      towerSingle (c := (s, n)) (O.act T x) = towerWord h x s T.word from
    H _ ι X Y.1 Y.2 T x rfl
  intro m
  induction m with
  | zero =>
    intro ι X s n T x hm
    have hw : T.word = [] := List.length_eq_zero_iff.1 hm
    have hv := T.valid
    rw [hw] at hv
    obtain rfl : n = 0 := by simp [Valid] at hv; omega
    have hι : IsEmpty ι := ⟨fun i => by simpa [hw, discs] using T.mem i⟩
    have e : Empty ≃ ι := Equiv.equivOfIsEmpty Empty ι
    rw [hw, ← h.act_relabel T e x]
    show _ = towerUnit O s
    unfold towerUnit
    congr 1
    have hX : (X ∘ e) = (Empty.elim : Empty → Colour) := funext fun i => i.elim
    have aux : ∀ (X' : Empty → Colour) (_ : X' = Empty.elim) (T' : Picture X' (s, 0))
        (x' : ∀ i, P (X' i)), T'.word = [] → O.act T' x' = O.act
          ({ word := [], valid := rfl, nodup := List.nodup_nil, mem := nofun } :
            Picture (Empty.elim : Empty → Colour) (s, 0)) nofun := by
      rintro X' rfl T' x' hT'
      rw [picture_eq_of_word (T := T') (T' := ⟨[], rfl, List.nodup_nil, nofun⟩) hT',
        show x' = nofun from funext fun i => i.elim]
    exact aux _ hX _ _ (by simp [Picture.relabel, hw])
  | succ m ih =>
    intro ι X s n T x hm
    obtain ⟨w, g, hw⟩ : ∃ w g, T.word = w ++ [g] :=
      ⟨_, _, (List.dropLast_append_getLast (List.ne_nil_of_length_eq_add_one hm)).symm⟩
    have hlen : w.length = m := by simpa [hw] using hm
    obtain ⟨c, hv, hg⟩ := valid_of_append (hw ▸ T.valid)
    obtain ⟨k, rfl⟩ : ∃ k, c = 2 * k := ⟨c / 2, by have := valid_mod_two hv; omega⟩
    have hd := T.nodup
    have hmem := T.mem
    rw [hw, discs_append] at hd hmem
    obtain ⟨hfit, hend⟩ := hg
    rw [hw, towerWord_concat]
    cases g with
    | min p =>
      obtain rfl : n = k + 1 := by simp [Valid, Slice.inp, Slice.out] at hend; omega
      let S : Picture X (s, k) :=
        ⟨w, hv, by simpa [discs_singleton, Slice.name?] using hd,
          fun i => by simpa [discs_singleton, Slice.name?] using hmem i⟩
      simp only [towerStep]; rw [← ih ι X s k S x hlen, towerCup_single h hfit,
        act_unary_glue h (g := Slice.min) Slice.min p (minPicture s p k hfit) rfl rfl rfl S T hw x]
    | max p =>
      have hfit' : p + 2 ≤ 2 * k := hfit
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain rfl : n = k := by simp [Valid, Slice.inp, Slice.out] at hend; omega
      let S : Picture X (s, n + 1) :=
        ⟨w, hv, by simpa [discs_singleton, Slice.name?] using hd,
          fun i => by simpa [discs_singleton, Slice.name?] using hmem i⟩
      have hp : p ≤ 2 * n := by omega
      simp only [towerStep]; rw [← ih ι X s (n + 1) S x hlen, towerCap_single h hp,
        act_unary_glue h (g := Slice.max) Slice.max p (maxPicture s p n hp) rfl rfl rfl S T hw x]
    | disc p i₀ =>
      obtain ⟨hp, hsh⟩ := hfit
      obtain rfl : n = k + (X i₀).2 := by simp [Valid, Slice.inp, Slice.out] at hend; omega
      obtain ⟨hnd, -, hdisj⟩ := List.nodup_append.1 hd
      have hne : ∀ i ∈ discs w, i ≠ i₀ := fun i hi =>
        hdisj i hi i₀ (by simp [discs_singleton, Slice.name?])
      obtain ⟨w', hw'⟩ := exists_map_val hne
      let e := splitEquiv i₀
      let X' : ∀ b, (bif b then {i : ι // i ≠ i₀} else Unit) → Colour :=
        fun b q => X (e ⟨b, q⟩)
      let S : Picture (X' true) (s, k) :=
        ⟨w', valid_map_iff.1 (hw' ▸ hv : Valid X s 0 (w'.map (Slice.map Subtype.val)) (2 * k)),
          by
            have := hw' ▸ hnd
            rw [discs_map] at this
            exact List.Nodup.of_map _ this,
          fun q => by
            have hq := hmem q.1
            rw [List.mem_append, ← hw', discs_map] at hq
            rcases hq with hq | hq
            · exact (List.mem_map_of_injective Subtype.val_injective).1 hq
            · exact absurd (by simpa [discs_singleton, Slice.name?] using hq) q.2⟩
      let Ss : ∀ b, Picture (X' b) (pairColour (X i₀) (s, k) b)
        | true => S
        | false => Picture.one (X i₀)
      let U : Picture (pairColour (X i₀) (s, k)) (s, k + (X i₀).2) :=
        insPicture hp hsh.symm rfl
      have key : T.relabel e = U.glue Ss := by
        apply picture_eq_of_word
        simp only [Picture.relabel, Picture.glue, hw, ← hw', U, insPicture, glueWord, Ss, S, List.flatMap_cons, List.flatMap_nil,
          List.map_append, List.map_map, List.map_cons, List.map_nil, List.append_nil]
        congr 1
        · refine List.map_congr_left fun g _ => ?_
          cases g with
          | disc _ q => simp [e, splitEquiv, Slice.map, Slice.shift, Slice.setPos, Slice.pos, q.2]
          | _ => simp [Slice.map, Slice.shift, Slice.setPos, Slice.pos]
        · simp [e, splitEquiv, Picture.one, Slice.map, Slice.shift, Slice.setPos, Slice.pos]
      have hS := ih _ (X' true) s k S (fun q => x q.1) (by simpa [← hw'] using hlen)
      simp only [towerStep]; rw [← hw', towerWord_map]
      refine Eq.trans ?_ (congrArg (towerIns h p (towerSingle (x i₀))) hS)
      refine Eq.trans ?_ (towerIns_single h hp hsh.symm _ _).symm
      congr 1
      rw [← h.act_relabel T e x, key]
      refine (h.act_glue U Ss fun q => x (e q)).trans (congrArg (O.act U) (funext fun b => ?_))
      cases b
      · exact h.act_one (c := X i₀) fun u => x (e ⟨false, u⟩)
      · rfl

end PlanarEmbedding

end

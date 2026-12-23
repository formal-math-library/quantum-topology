import Canon.Other.Proofs.Knot.Tangle.UnorientedSliced
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Pi

/-!
# Vertex models of sliced diagrams

A vertex model gives each elementary unoriented tangle an operator on functions of words in a
finite alphabet. If the operators obey the local moves, the operator of a sliced diagram does not
change under regular isotopy.
-/

noncomputable section

namespace Canon

open UnorientedSlicedTangle

universe u v

/-- A weight for minima, a functional for maxima and an operator for each kind of crossing, on
the functions of two letters of `L`. -/
structure VertexModel (R : Type u) [CommRing R] (L : Type v) where
  /-- The weight of a minimum. -/
  cup : L → L → R
  /-- The functional of a maximum. -/
  cap : (L → L → R) →ₗ[R] R
  /-- The operator of a crossing. -/
  cross : Bool → (L → L → R) →ₗ[R] L → L → R

namespace VertexModel

variable {R : Type u} [CommRing R] {L : Type v}

/-- The functions of words in the letters of `L`. -/
abbrev State (R : Type u) (L : Type v) : Type max u v := List L → R

/-- An operator, applied behind the first letter. -/
def shift (F : State R L →ₗ[R] State R L) : State R L →ₗ[R] State R L where
  toFun f
    | [] => f []
    | b :: w => F (fun v => f (b :: v)) w
  map_add' f g := by
    funext w
    cases w with
    | nil => rfl
    | cons b w => exact congrFun (F.map_add (fun v => f (b :: v)) fun v => g (b :: v)) w
  map_smul' c f := by
    funext w
    cases w with
    | nil => rfl
    | cons b w => exact congrFun (F.map_smul c fun v => f (b :: v)) w

@[simp]
theorem shift_cons (F : State R L →ₗ[R] State R L) (f : State R L) (b : L) (w : List L) :
    shift F f (b :: w) = F (fun v => f (b :: v)) w :=
  rfl

/-- An operator, applied behind the first `l` letters. -/
def shiftN (l : ℕ) (F : State R L →ₗ[R] State R L) : State R L →ₗ[R] State R L := (shift)^[l] F

@[simp]
theorem shiftN_zero (F : State R L →ₗ[R] State R L) : shiftN 0 F = F :=
  rfl

theorem shiftN_succ (l : ℕ) (F : State R L →ₗ[R] State R L) :
    shiftN (l + 1) F = shift (shiftN l F) :=
  Function.iterate_succ_apply' _ _ _

theorem shiftN_add (l k : ℕ) (F : State R L →ₗ[R] State R L) :
    shiftN (l + k) F = shiftN l (shiftN k F) :=
  Function.iterate_add_apply _ _ _ _

theorem shift_comp (F G : State R L →ₗ[R] State R L) :
    shift (F ∘ₗ G) = shift F ∘ₗ shift G := by
  refine LinearMap.ext fun f => funext fun w => ?_
  cases w <;> rfl

theorem shiftN_comp (l : ℕ) (F G : State R L →ₗ[R] State R L) :
    shiftN l (F ∘ₗ G) = shiftN l F ∘ₗ shiftN l G := by
  induction l with
  | zero => rfl
  | succ l ih => rw [shiftN_succ, shiftN_succ, shiftN_succ, ih, shift_comp]

theorem shiftN_id (l : ℕ) : shiftN l (LinearMap.id : State R L →ₗ[R] State R L) = LinearMap.id := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [shiftN_succ, ih]
    refine LinearMap.ext fun f => funext fun w => ?_
    cases w <;> rfl

theorem shiftN_append (F : State R L →ₗ[R] State R L) (f : State R L) (A w : List L) :
    shiftN A.length F f (A ++ w) = F (fun v => f (A ++ v)) w := by
  induction A generalizing f with
  | nil => rfl
  | cons b A ih =>
    rw [List.length_cons, shiftN_succ, List.cons_append, shift_cons, ih]
    rfl

/-- Two operators that agree on all words long enough, behind `l` more letters. -/
theorem eqOn_shiftN {F G : State R L →ₗ[R] State R L} {k : ℕ}
    (h : ∀ f w, k ≤ List.length w → F f w = G f w) (l : ℕ) (f : State R L) (w : List L)
    (hw : l + k ≤ w.length) : shiftN l F f w = shiftN l G f w := by
  induction l generalizing f w with
  | zero => exact h f w (by omega)
  | succ l ih =>
    cases w with
    | nil => simp at hw
    | cons b w =>
      rw [shiftN_succ, shiftN_succ, shift_cons, shift_cons]
      exact ih _ _ (by simp at hw; omega)

variable (V : VertexModel R L)

/-- The operator of an elementary tangle. -/
def genOp : UnorientedGenerator → (State R L →ₗ[R] State R L)
  | .crossing o =>
    { toFun f
        | p :: q :: w => V.cross o (fun a b => f (a :: b :: w)) p q
        | _ => 0
      map_add' f g := by
        funext w
        rcases w with _ | ⟨p, _ | ⟨q, w⟩⟩
        · simp
        · simp
        · exact congrFun (congrFun (map_add (V.cross o) (fun a b => f (a :: b :: w))
            fun a b => g (a :: b :: w)) p) q
      map_smul' c f := by
        funext w
        rcases w with _ | ⟨p, _ | ⟨q, w⟩⟩
        · simp
        · simp
        · exact congrFun (congrFun (map_smul (V.cross o) c fun a b => f (a :: b :: w)) p) q }
  | .cup =>
    { toFun f
        | p :: q :: w => V.cup p q * f w
        | _ => 0
      map_add' f g := by
        funext w
        rcases w with _ | ⟨p, _ | ⟨q, w⟩⟩ <;> simp [mul_add]
      map_smul' c f := by
        funext w
        rcases w with _ | ⟨p, _ | ⟨q, w⟩⟩ <;> simp [mul_left_comm] }
  | .cap =>
    { toFun f w := V.cap fun a b => f (a :: b :: w)
      map_add' f g := funext fun w =>
        map_add V.cap (fun a b => f (a :: b :: w)) fun a b => g (a :: b :: w)
      map_smul' c f := funext fun w => map_smul V.cap c fun a b => f (a :: b :: w) }

@[simp]
theorem genOp_crossing_cons (o : Bool) (f : State R L) (p q : L) (w : List L) :
    V.genOp (.crossing o) f (p :: q :: w) = V.cross o (fun a b => f (a :: b :: w)) p q :=
  rfl

@[simp]
theorem genOp_cup_cons (f : State R L) (p q : L) (w : List L) :
    V.genOp .cup f (p :: q :: w) = V.cup p q * f w :=
  rfl

@[simp]
theorem genOp_cap (f : State R L) (w : List L) :
    V.genOp .cap f w = V.cap fun a b => f (a :: b :: w) :=
  rfl

/-- The operator of a slice. -/
def sliceOp (x : UnorientedSlice) : State R L →ₗ[R] State R L := shiftN x.left (V.genOp x.gen)

/-- The operator of a word of slices, the lowest applied first. -/
def wordOp : List UnorientedSlice → (State R L →ₗ[R] State R L)
  | [] => LinearMap.id
  | x :: w => wordOp w ∘ₗ V.sliceOp x

@[simp]
theorem wordOp_nil : V.wordOp [] = LinearMap.id :=
  rfl

@[simp]
theorem wordOp_cons (x : UnorientedSlice) (w : List UnorientedSlice) (f : State R L) :
    V.wordOp (x :: w) f = V.wordOp w (V.sliceOp x f) :=
  rfl

theorem wordOp_append (v w : List UnorientedSlice) (f : State R L) :
    V.wordOp (v ++ w) f = V.wordOp w (V.wordOp v f) := by
  induction v generalizing f <;> simp [*]

theorem wordOp_whisker (l r : ℕ) (w : List UnorientedSlice) :
    V.wordOp (w.map (·.whisker l r)) = shiftN l (V.wordOp w) := by
  induction w with
  | nil => exact (shiftN_id l).symm
  | cons x w ih =>
    rw [List.map_cons, show V.wordOp (x :: w) = V.wordOp w ∘ₗ V.sliceOp x from rfl, shiftN_comp,
      ← ih, show V.sliceOp x = shiftN x.left (V.genOp x.gen) from rfl, ← shiftN_add]
    rfl

/-- The functions agree on the words of length `n`. -/
def AgreeAt (n : ℕ) (f g : State R L) : Prop := ∀ v : List L, v.length = n → f v = g v

theorem AgreeAt.shift_congr {F : State R L →ₗ[R] State R L} {n m : ℕ}
    (hF : ∀ f g, AgreeAt n f g → AgreeAt m (F f) (F g)) (f g : State R L)
    (h : AgreeAt (n + 1) f g) : AgreeAt (m + 1) (shift F f) (shift F g) := by
  rintro (_ | ⟨b, v⟩) hv
  · simp at hv
  · exact hF _ _ (fun u hu => h _ (by simp [hu])) v (by simpa using hv)

theorem AgreeAt.genOp_congr (x : UnorientedGenerator) (r : ℕ) (f g : State R L)
    (h : AgreeAt (x.src + r) f g) : AgreeAt (x.tgt + r) (V.genOp x f) (V.genOp x g) := by
  intro v hv
  cases x with
  | crossing o =>
    rcases v with _ | ⟨p, _ | ⟨q, w⟩⟩ <;> simp [UnorientedGenerator.tgt] at hv
    · omega
    · omega
    · have hw : (fun a b => f (a :: b :: w)) = fun a b => g (a :: b :: w) :=
        funext fun a => funext fun b => h _ (by simp [UnorientedGenerator.src]; omega)
      simp [hw]
  | cup =>
    rcases v with _ | ⟨p, _ | ⟨q, w⟩⟩ <;> simp [UnorientedGenerator.tgt] at hv
    · omega
    · omega
    · simp [h w (by simp [UnorientedGenerator.src]; omega)]
  | cap =>
    simp only [UnorientedGenerator.tgt, Nat.zero_add] at hv
    have hw : (fun a b => f (a :: b :: v)) = fun a b => g (a :: b :: v) :=
      funext fun a => funext fun b => h _ (by simp [UnorientedGenerator.src]; omega)
    simp [hw]

theorem AgreeAt.sliceOp_congr (x : UnorientedSlice) (f g : State R L) (h : AgreeAt x.src f g) :
    AgreeAt x.tgt (V.sliceOp x f) (V.sliceOp x g) := by
  obtain ⟨l, y, r⟩ := x
  simp only [UnorientedSlice.src, UnorientedSlice.tgt, sliceOp] at h ⊢
  induction l generalizing f g with
  | zero => simpa using AgreeAt.genOp_congr V y r f g (by simpa using h)
  | succ l ih =>
    rw [shiftN_succ, show l + 1 + (y.tgt + r) = l + (y.tgt + r) + 1 by omega]
    exact AgreeAt.shift_congr (fun f g h => ih f g h) f g
      (by rwa [show l + (y.src + r) + 1 = l + 1 + (y.src + r) by omega])

theorem AgreeAt.wordOp_congr {n m : ℕ} {w : List UnorientedSlice} (hw : IsPath n w m)
    (f g : State R L) (h : AgreeAt n f g) : AgreeAt m (V.wordOp w f) (V.wordOp w g) := by
  induction w generalizing n f g with
  | nil => exact (show n = m from hw) ▸ h
  | cons x w ih => exact ih hw.2 _ _ (AgreeAt.sliceOp_congr V x f g (hw.1 ▸ h))

/-- Two operators that agree behind `l` letters give the same result below a word that begins
there. -/
theorem wordOp_shiftN_congr {l k r m : ℕ} {v : List UnorientedSlice}
    {F G : State R L →ₗ[R] State R L} (hv : IsPath (l + (k + r)) v m)
    (h : ∀ f w, k ≤ List.length w → F f w = G f w) (f : State R L) :
    AgreeAt m (V.wordOp v (shiftN l F f)) (V.wordOp v (shiftN l G f)) :=
  AgreeAt.wordOp_congr V hv _ _ fun u hu => eqOn_shiftN h l f u (by omega)

/-- An elementary tangle commutes with an operator beyond its strands. -/
theorem genOp_comm [Finite L] (y : UnorientedGenerator) (G : State R L →ₗ[R] State R L)
    (f : State R L) (w : List L) (hw : y.tgt ≤ w.length) :
    shiftN y.tgt G (V.genOp y f) w = V.genOp y (shiftN y.src G f) w := by
  classical
  have := Fintype.ofFinite L
  have two : ∀ F : State R L →ₗ[R] State R L, shiftN 2 F = shift (shift F) := fun _ => rfl
  have comm : ∀ (φ : (L → L → R) →ₗ[R] R) (h : L → L → State R L) (v : List L),
      G (fun u => φ fun a b => h a b u) v = φ fun a b => G (h a b) v := by
    intro φ h v
    let e : L × L → R := fun i => φ (Pi.single i.1 (Pi.single i.2 1))
    have hφ : ∀ g : L → L → R, φ g = ∑ i : L × L, g i.1 i.2 * e i := by
      intro g
      have hg : g = ∑ i : L × L, g i.1 i.2 • (Pi.single i.1 (Pi.single i.2 1) : L → L → R) := by
        funext a b
        simp [Fintype.sum_prod_type, Pi.single_apply, ite_apply, Finset.sum_apply]
      conv_lhs => rw [hg]
      simp [map_sum, e]
    rw [show (fun u => φ fun a b => h a b u) = ∑ i : L × L, e i • h i.1 i.2 by
      funext u; simp [hφ, mul_comm], map_sum, hφ]
    simp [Finset.sum_apply, mul_comm]
  cases y with
  | crossing o =>
    rcases w with _ | ⟨p, _ | ⟨q, w⟩⟩ <;> simp [UnorientedGenerator.tgt] at hw
    simp only [UnorientedGenerator.tgt, UnorientedGenerator.src, two, shift_cons,
      genOp_crossing_cons]
    exact comm ((LinearMap.proj q).comp ((LinearMap.proj p).comp (V.cross o)))
      (fun a b u => f (a :: b :: u)) w
  | cup =>
    rcases w with _ | ⟨p, _ | ⟨q, w⟩⟩ <;> simp [UnorientedGenerator.tgt] at hw
    simp only [UnorientedGenerator.tgt, UnorientedGenerator.src, two, shiftN_zero, shift_cons,
      genOp_cup_cons]
    exact congrFun (G.map_smul (V.cup p q) f) w
  | cap =>
    simp only [UnorientedGenerator.tgt, UnorientedGenerator.src, two, shiftN_zero, genOp_cap,
      shift_cons]
    exact comm V.cap (fun a b u => f (a :: b :: u)) w

/-- Models over two rings that correspond under a ring map give values that correspond. -/
theorem map_wordOp {S : Type*} [CommRing S] (ψ : R →+* S) (W : VertexModel S L)
    (hcup : ∀ p q, ψ (V.cup p q) = W.cup p q)
    (hcap : ∀ g : L → L → R, ψ (V.cap g) = W.cap fun a b => ψ (g a b))
    (hcross : ∀ o (g : L → L → R) p q,
      ψ (V.cross o g p q) = W.cross o (fun a b => ψ (g a b)) p q)
    (w : List UnorientedSlice) (f : State R L) (u : List L) :
    ψ (V.wordOp w f u) = W.wordOp w (fun v => ψ (f v)) u := by
  have gen : ∀ (y : UnorientedGenerator) (f : State R L) (u : List L),
      ψ (V.genOp y f u) = W.genOp y (fun v => ψ (f v)) u := by
    intro y f u
    cases y with
    | crossing o => rcases u with _ | ⟨p, _ | ⟨q, u⟩⟩ <;> simp [genOp, hcross]
    | cup => rcases u with _ | ⟨p, _ | ⟨q, u⟩⟩ <;> simp [genOp, hcup]
    | cap => simp [hcap]
  have shifted : ∀ (l : ℕ) (y : UnorientedGenerator) (f : State R L) (u : List L),
      ψ (shiftN l (V.genOp y) f u) = shiftN l (W.genOp y) (fun v => ψ (f v)) u := by
    intro l
    induction l with
    | zero => exact gen
    | succ l ih =>
      intro y f u
      rw [shiftN_succ, shiftN_succ]
      cases u with
      | nil => rfl
      | cons b u =>
        rw [shift_cons, shift_cons]
        exact ih y _ u
  induction w generalizing f with
  | nil => rfl
  | cons x w ih =>
    rw [wordOp_cons, wordOp_cons, ih]
    exact congrArg (fun g => W.wordOp w g u) (funext (shifted x.left x.gen f))

/-- The local moves of regular isotopy, on the weights of a vertex model. -/
structure IsRegular : Prop where
  zigzagLeft : ∀ (g : L → R) x, (V.cap fun p r => V.cup r x * g p) = g x
  zigzagRight : ∀ (g : L → R) x, (V.cap fun q r => V.cup x q * g r) = g x
  crossingPair : ∀ o (f : L → L → R), V.cross (!o) (V.cross o f) = f
  slideCup : ∀ o (g : L → R) p q s,
    V.cross o (fun b c => V.cross o (fun a b' => V.cup b' c * g a) p b) q s = V.cup p q * g s
  slideCap : ∀ o (f : L → L → L → R) x,
    (V.cap fun p q => V.cross o (fun b c => V.cross o (fun a b' => f a b' c) p b) q x) =
      V.cap fun q r => f x q r
  triangle : ∀ (f : L → L → L → R) p q s,
    V.cross true (fun a b => V.cross true
        (fun b' c => V.cross true (fun i j => f i j c) a b') b s) p q =
      V.cross true (fun b c => V.cross true
        (fun a b' => V.cross true (fun j k => f a j k) b' c) p b) q s
  curl : ∀ o (g : L → R) x,
    (V.cap fun q r => V.cross o (fun a b => V.cup b r * g a) x q) =
      V.cap fun p q => V.cross o (fun b c => V.cup p b * g c) q x

variable {V}

open UnorientedGenerator in
theorem IsRegular.move_invariant [Finite L] (hV : V.IsRegular) {w w' : List UnorientedSlice}
    (h : UnorientedSlicedTangle.Move w w') :
    ∀ {n m : ℕ}, IsPath n w m →
      ∀ (f : State R L) (v : List L), m ≤ v.length → V.wordOp w f v = V.wordOp w' f v := by
  obtain ⟨s, s', hs, rfl, rfl⟩ := h
  intro n m hp f v hv
  cases hs <;>
    simp only [List.map_cons, List.map_nil, SlicedTangle.Slice.forgetDirections,
      SlicedTangle.Generator.forgetDirections, List.length_nil, List.length_cons,
      List.length_append, Nat.zero_add, IsPath, UnorientedSlice.src,
      UnorientedSlice.tgt] at hp ⊢ <;>
    simp only [wordOp_cons, wordOp_nil, LinearMap.id_apply, sliceOp, shiftN_zero]
  case interchange g h mid =>
    have hg : g.forgetDirections.tgt = g.tgt.length ∧ g.forgetDirections.src = g.src.length := by
      cases g with
      | coupon box => exact box.elim
      | _ => exact ⟨rfl, rfl⟩
    rw [shiftN_add, shiftN_add, ← hg.1, ← hg.2]
    exact V.genOp_comm g.forgetDirections _ f v (by omega)
  case curl a o =>
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_pos (l := v) (by simp [src, tgt] at hp; omega)
    simpa [shiftN_succ] using hV.curl o (fun a => f (a :: v)) b
  case crossingPair a b o =>
    rcases v with _ | ⟨p, _ | ⟨q, v⟩⟩ <;> simp [src, tgt] at hp hv <;> try omega
    simpa using congrFun (congrFun (hV.crossingPair o fun a b => f (a :: b :: v)) p) q
  case triangle a b c =>
    rcases v with _ | ⟨p, _ | ⟨q, _ | ⟨s, v⟩⟩⟩ <;> simp [src, tgt] at hp hv <;> try omega
    simpa [shiftN_succ] using hV.triangle (fun i j k => f (i :: j :: k :: v)) p q s
  case zigzagLeft a =>
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_pos (l := v) (by simp [src, tgt] at hp; omega)
    simpa [shiftN_succ] using hV.zigzagLeft (fun a => f (a :: v)) b
  case zigzagRight a =>
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_pos (l := v) (by simp [src, tgt] at hp; omega)
    simpa [shiftN_succ] using hV.zigzagRight (fun a => f (a :: v)) b
  case slideCup x a o =>
    rcases v with _ | ⟨p, _ | ⟨q, _ | ⟨s, v⟩⟩⟩ <;> simp [src, tgt] at hp hv <;> try omega
    simpa [shiftN_succ] using hV.slideCup o (fun a => f (a :: v)) p q s
  case slideCap x a o =>
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_pos (l := v) (by simp [src, tgt] at hp; omega)
    simpa [shiftN_succ] using hV.slideCap o (fun i j k => f (i :: j :: k :: v)) b

private theorem isPath_of_whisker {l r : ℕ} :
    ∀ {w : List UnorientedSlice} {n m : ℕ}, w ≠ [] → IsPath n (w.map (·.whisker l r)) m →
      ∃ n' m', IsPath n' w m' ∧ m = l + (m' + r) := by
  intro w
  induction w with
  | nil => intro n m h; exact absurd rfl h
  | cons x w ih =>
    intro n m _ h
    have ht : (x.whisker l r).tgt = l + (x.tgt + r) := by
      simp only [UnorientedSlice.tgt, UnorientedSlice.whisker]; omega
    rcases w with _ | ⟨y, w⟩
    · refine ⟨x.src, x.tgt, ⟨rfl, rfl⟩, ?_⟩
      have := h.2
      simp only [List.map_nil, IsPath] at this
      omega
    · obtain ⟨n', m', hp, hm⟩ := ih (List.cons_ne_nil _ _) h.2
      refine ⟨x.src, m', ⟨rfl, ?_⟩, hm⟩
      have h1 := hp.1
      have h2 := h.2.1
      rw [ht] at h2
      simp only [UnorientedSlice.src, UnorientedSlice.whisker] at h2
      simp only [UnorientedSlice.src] at h1
      exact (show n' = x.tgt by omega) ▸ hp

private theorem isPath_append {n m : ℕ} {w w' : List UnorientedSlice}
    (h : IsPath n (w ++ w') m) : ∃ k, IsPath n w k ∧ IsPath k w' m := by
  induction w generalizing n with
  | nil => exact ⟨n, rfl, h⟩
  | cons x w ih =>
    obtain ⟨k, h₁, h₂⟩ := ih h.2
    exact ⟨k, ⟨h.1, h₁⟩, h₂⟩

theorem IsRegular.equivalent_invariant [Finite L] (hV : V.IsRegular) {n m : ℕ}
    {d d' : UnorientedSlicedTangle n m} (h : Equivalent d d') (f : State R L) :
    AgreeAt m (V.wordOp d.slices f) (V.wordOp d'.slices f) := by
  induction h with
  | rel d d' h =>
    obtain ⟨before, after, w, w', l, r, hR, hd, hd'⟩ := h
    have hp := hd ▸ d.isPath
    obtain ⟨k, hb, hp⟩ := isPath_append hp
    obtain ⟨k', hw, ha⟩ := isPath_append hp
    have hne : w ≠ [] := by
      obtain ⟨s, s', hs, rfl, rfl⟩ := hR
      cases hs <;> simp
    obtain ⟨n₀, m₀, hw₀, rfl⟩ := isPath_of_whisker hne hw
    rw [hd, hd', wordOp_append, wordOp_append, wordOp_append, wordOp_append, wordOp_whisker,
      wordOp_whisker]
    exact V.wordOp_shiftN_congr ha (fun f' u hu => hV.move_invariant hR hw₀ f' u hu) _
  | refl d => exact fun _ _ => rfl
  | symm d d' _ ih => exact fun v hv => (ih v hv).symm
  | trans d d' d'' _ _ ih ih' => exact fun v hv => (ih v hv).trans (ih' v hv)

end VertexModel

end Canon

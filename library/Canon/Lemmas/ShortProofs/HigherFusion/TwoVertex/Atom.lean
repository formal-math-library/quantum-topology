import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Bundles of lines over tuples of bits

The strict model behind a Morita context between the super vector spaces and the product of the
super vector spaces with the toric code.  A state is a tuple of bits, moved by flipping all of
them.  An atom is a finite set of lines, each from a state to a state with a flux, a parity and a
sign, invariant under the flip; it may be padded by passive bits, of which those on the right are
moved by the flux.  A word is a list of atoms, and its basis at a state is the set of lists of
choices of lines that follow one another.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.Atom`: padded bundles of lines.
* `ShortProofs.HigherFusion.TwoVertex.basis`: the lists of choices of a word at a state.
* `ShortProofs.HigherFusion.TwoVertex.endState`, `flux`, `parity`, `sign`, `flip`: the data of a
  list of choices.
-/

namespace ShortProofs.HigherFusion.TwoVertex

/-- A state: a tuple of bits. -/
abbrev State : Type := List (ZMod 2)

theorem eq_zero_or_one : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide

/-- Flipping every bit of a state by `c`. -/
def shift (c : ZMod 2) (z : State) : State := z.map (· + c)

@[simp] theorem shift_zero (z : State) : shift 0 z = z := by simp [shift]

@[simp] theorem shift_shift (c d : ZMod 2) (z : State) :
    shift c (shift d z) = shift (d + c) z := by
  simp [shift, Function.comp_def, add_assoc]

@[simp] theorem length_shift (c : ZMod 2) (z : State) : (shift c z).length = z.length := by
  simp [shift]

@[simp] theorem shift_nil (c : ZMod 2) : shift c [] = [] := rfl

theorem shift_append (c : ZMod 2) (z z' : State) :
    shift c (z ++ z') = shift c z ++ shift c z' := by simp [shift]

theorem shift_take (c : ZMod 2) (n : ℕ) (z : State) :
    shift c (z.take n) = (shift c z).take n := by simp [shift, List.map_take]

theorem shift_drop (c : ZMod 2) (n : ℕ) (z : State) :
    shift c (z.drop n) = (shift c z).drop n := by simp [shift, List.map_drop]

/-- A bundle of lines between tuples of `dom` and `cod` bits, invariant under the flip. -/
structure Core where
  /-- The number of bits of the source. -/
  dom : ℕ
  /-- The number of bits of the target. -/
  cod : ℕ
  /-- The lines. -/
  lines : Finset ℕ
  /-- The source of a line. -/
  start : ℕ → State
  /-- The target of a line. -/
  stop : ℕ → State
  /-- The flux of a line. -/
  flux : ℕ → ZMod 2
  /-- The parity of a line. -/
  parity : ℕ → ZMod 2
  /-- The sign with which the flip acts on a line. -/
  sign : ℕ → ZMod 2
  /-- The flip of the lines. -/
  flip : ℕ → ℕ
  length_start : ∀ b ∈ lines, (start b).length = dom
  length_stop : ∀ b ∈ lines, (stop b).length = cod
  flip_mem : ∀ b ∈ lines, flip b ∈ lines
  flip_flip : ∀ b ∈ lines, flip (flip b) = b
  start_flip : ∀ b ∈ lines, start (flip b) = shift 1 (start b)
  stop_flip : ∀ b ∈ lines, stop (flip b) = shift 1 (stop b)
  flux_flip : ∀ b ∈ lines, flux (flip b) = flux b
  parity_flip : ∀ b ∈ lines, parity (flip b) = parity b
  sign_flip : ∀ b ∈ lines, sign (flip b) = sign b

/-- An atom: a bundle with passive bits before and after it. -/
structure Atom where
  /-- The passive bits before. -/
  pre : ℕ
  /-- The bundle. -/
  core : Core
  /-- The passive bits after. -/
  post : ℕ

namespace Atom

/-- The number of bits of the source. -/
def dom (d : Atom) : ℕ := d.pre + d.core.dom + d.post

/-- The number of bits of the target. -/
def cod (d : Atom) : ℕ := d.pre + d.core.cod + d.post

/-- The lines that start at the window of a state. -/
def choices (d : Atom) (z : State) : Finset ℕ :=
  d.core.lines.filter fun b => d.core.start b = (z.drop d.pre).take d.core.dom

/-- The state after a line. -/
def step (d : Atom) (z : State) (b : ℕ) : State :=
  z.take d.pre ++ d.core.stop b ++ shift (d.core.flux b) (z.drop (d.pre + d.core.dom))

theorem mem_lines {d : Atom} {z : State} {b : ℕ} (h : b ∈ d.choices z) : b ∈ d.core.lines :=
  (Finset.mem_filter.1 h).1

theorem start_eq {d : Atom} {z : State} {b : ℕ} (h : b ∈ d.choices z) :
    d.core.start b = (z.drop d.pre).take d.core.dom :=
  (Finset.mem_filter.1 h).2

theorem length_step {d : Atom} {z : State} {b : ℕ} (hz : z.length = d.dom)
    (h : b ∈ d.choices z) : (d.step z b).length = d.cod := by
  simp only [step, List.length_append, List.length_take, length_shift, List.length_drop,
    d.core.length_stop b (mem_lines h), dom, cod] at *
  omega

theorem flip_mem_choices {d : Atom} {z : State} {b : ℕ} (h : b ∈ d.choices z) :
    d.core.flip b ∈ d.choices (shift 1 z) := by
  refine Finset.mem_filter.2 ⟨d.core.flip_mem b (mem_lines h), ?_⟩
  rw [d.core.start_flip b (mem_lines h), start_eq h, shift_take, shift_drop]

theorem step_flip {d : Atom} {z : State} {b : ℕ} (h : b ∈ d.choices z) :
    d.step (shift 1 z) (d.core.flip b) = shift 1 (d.step z b) := by
  simp only [step, shift_append, d.core.stop_flip b (mem_lines h),
    d.core.flux_flip b (mem_lines h), shift_take, shift_drop, shift_shift, add_comm]

end Atom

/-- The states of `n` bits. -/
def states : ℕ → Finset State
  | 0 => {[]}
  | n + 1 => ((Finset.univ : Finset (ZMod 2)) ×ˢ states n).image fun p => p.1 :: p.2

theorem mem_states {n : ℕ} {z : State} : z ∈ states n ↔ z.length = n := by
  induction n generalizing z with
  | zero => simp [states]
  | succ n ih => cases z <;> simp [states, ih]

/-- The lists of choices of a word at a state. -/
def basis : List Atom → State → Finset (List ℕ)
  | [], _ => {[]}
  | d :: w, z => (d.choices z).biUnion fun b => (basis w (d.step z b)).image (b :: ·)

/-- The state at the end of a list of choices. -/
def endState : List Atom → State → List ℕ → State
  | d :: w, z, b :: a => endState w (d.step z b) a
  | _, z, _ => z

/-- The sum of a quantity of lines over a list of choices. -/
def total (q : Core → ℕ → ZMod 2) : List Atom → List ℕ → ZMod 2
  | d :: w, b :: a => q d.core b + total q w a
  | _, _ => 0

/-- The flux of a list of choices. -/
abbrev flux : List Atom → List ℕ → ZMod 2 := total Core.flux

/-- The parity of a list of choices. -/
abbrev parity : List Atom → List ℕ → ZMod 2 := total Core.parity

/-- The sign of a list of choices. -/
abbrev sign : List Atom → List ℕ → ZMod 2 := total Core.sign

/-- The flip of a list of choices. -/
def flip : List Atom → List ℕ → List ℕ
  | d :: w, b :: a => d.core.flip b :: flip w a
  | _, _ => []

/-- A list of atoms is typed from `n` to `m` bits. -/
def IsTyped : ℕ → List Atom → ℕ → Prop
  | n, [], m => n = m
  | n, d :: w, m => n = d.dom ∧ IsTyped d.cod w m

theorem mem_basis_nil {z : State} {a : List ℕ} : a ∈ basis [] z ↔ a = [] := by simp [basis]

theorem mem_basis_cons {d : Atom} {w : List Atom} {z : State} {a : List ℕ} :
    a ∈ basis (d :: w) z ↔ ∃ b a', a = b :: a' ∧ b ∈ d.choices z ∧ a' ∈ basis w (d.step z b) := by
  simp only [basis, Finset.mem_biUnion, Finset.mem_image]
  exact ⟨fun ⟨b, hb, a', ha', e⟩ => ⟨b, a', e.symm, hb, ha'⟩,
    fun ⟨b, a', e, hb, ha'⟩ => ⟨b, hb, a', ha', e.symm⟩⟩

theorem cons_mem_basis {d : Atom} {w : List Atom} {z : State} {b : ℕ} {a : List ℕ} :
    b :: a ∈ basis (d :: w) z ↔ b ∈ d.choices z ∧ a ∈ basis w (d.step z b) := by
  simp [mem_basis_cons]

theorem length_of_mem : ∀ {w : List Atom} {z : State} {a : List ℕ},
    a ∈ basis w z → a.length = w.length
  | [], _, a, h => by rw [mem_basis_nil.1 h]; rfl
  | d :: w, z, a, h => by
    obtain ⟨b, a', rfl, -, h'⟩ := mem_basis_cons.1 h
    simp [length_of_mem h']

theorem length_endState : ∀ {w : List Atom} {n m : ℕ} {z : State} {a : List ℕ},
    IsTyped n w m → z.length = n → a ∈ basis w z → (endState w z a).length = m
  | [], _, _, z, a, hw, hz, _ => by simpa [endState, hz, IsTyped] using hw
  | d :: w, _, _, z, a, hw, hz, h => by
    obtain ⟨b, a', rfl, hb, h'⟩ := mem_basis_cons.1 h
    change (endState w (d.step z b) a').length = _
    exact length_endState hw.2 (Atom.length_step (hz.trans hw.1) hb) h'

theorem isTyped_append : ∀ {v w : List Atom} {n m l : ℕ},
    IsTyped n v m → IsTyped m w l → IsTyped n (v ++ w) l
  | [], w, n, m, l, hv, hw => by simpa [show n = m from hv] using hw
  | d :: v, w, n, m, l, hv, hw => ⟨hv.1, isTyped_append hv.2 hw⟩

theorem mem_basis_append : ∀ {v w : List Atom} {z : State} {a : List ℕ},
    a ∈ basis (v ++ w) z ↔ a.take v.length ∈ basis v z ∧
      a.drop v.length ∈ basis w (endState v z (a.take v.length))
  | [], w, z, a => by simp [basis, endState]
  | d :: v, w, z, a => by
    cases a with
    | nil => simp [mem_basis_cons]
    | cons b a =>
      simp only [List.cons_append, cons_mem_basis, List.length_cons, List.take_succ_cons,
        List.drop_succ_cons, endState, mem_basis_append (v := v)]
      exact and_assoc.symm

theorem append_mem_basis {v w : List Atom} {z : State} {a a' : List ℕ}
    (h : a.length = v.length) :
    a ++ a' ∈ basis (v ++ w) z ↔ a ∈ basis v z ∧ a' ∈ basis w (endState v z a) := by
  rw [mem_basis_append, ← h, List.take_left, List.drop_left]

theorem endState_append : ∀ {v : List Atom} {a : List ℕ} (w : List Atom) (z : State)
    (a' : List ℕ), a.length = v.length →
      endState (v ++ w) z (a ++ a') = endState w (endState v z a) a'
  | [], [], w, z, a', _ => by simp [endState]
  | d :: v, b :: a, w, z, a', h => endState_append (v := v) (a := a) w _ a' (by simpa using h)

theorem total_append (q : Core → ℕ → ZMod 2) : ∀ {v : List Atom} {a : List ℕ} (w : List Atom)
    (a' : List ℕ), a.length = v.length → total q (v ++ w) (a ++ a') = total q v a + total q w a'
  | [], [], w, a', _ => by simp [total]
  | d :: v, b :: a, w, a', h => by
    simp [total, total_append q (v := v) (a := a) w a' (by simpa using h), add_assoc]

theorem flip_append : ∀ {v : List Atom} {a : List ℕ} (w : List Atom) (a' : List ℕ),
    a.length = v.length → flip (v ++ w) (a ++ a') = flip v a ++ flip w a'
  | [], [], w, a', _ => by simp [flip]
  | d :: v, b :: a, w, a', h => by simp [flip, flip_append (v := v) (a := a) w a'
    (by simpa using h)]

theorem flip_mem : ∀ {w : List Atom} {z : State} {a : List ℕ},
    a ∈ basis w z → flip w a ∈ basis w (shift 1 z)
  | [], _, a, h => by simp [flip, basis]
  | d :: w, z, a, h => by
    obtain ⟨b, a', rfl, hb, h'⟩ := mem_basis_cons.1 h
    refine cons_mem_basis.2 ⟨Atom.flip_mem_choices hb, ?_⟩
    rw [Atom.step_flip hb]
    exact flip_mem h'

theorem endState_flip : ∀ {w : List Atom} {z : State} {a : List ℕ},
    a ∈ basis w z → endState w (shift 1 z) (flip w a) = shift 1 (endState w z a)
  | [], _, _, _ => by simp [endState]
  | d :: w, z, a, h => by
    obtain ⟨b, a', rfl, hb, h'⟩ := mem_basis_cons.1 h
    simp only [flip, endState, Atom.step_flip hb]
    exact endState_flip h'

theorem total_flip (q : Core → ℕ → ZMod 2)
    (hq : ∀ c : Core, ∀ b ∈ c.lines, q c (c.flip b) = q c b) :
    ∀ {w : List Atom} {z : State} {a : List ℕ},
      a ∈ basis w z → total q w (flip w a) = total q w a
  | [], _, _, _ => by simp [total]
  | d :: w, z, a, h => by
    obtain ⟨b, a', rfl, hb, h'⟩ := mem_basis_cons.1 h
    simp [total, flip, hq d.core b (Atom.mem_lines hb), total_flip q hq h']

theorem flux_flip {w : List Atom} {z : State} {a : List ℕ} (h : a ∈ basis w z) :
    flux w (flip w a) = flux w a :=
  total_flip _ (fun c => c.flux_flip) h

theorem parity_flip {w : List Atom} {z : State} {a : List ℕ} (h : a ∈ basis w z) :
    parity w (flip w a) = parity w a :=
  total_flip _ (fun c => c.parity_flip) h

theorem sign_flip {w : List Atom} {z : State} {a : List ℕ} (h : a ∈ basis w z) :
    sign w (flip w a) = sign w a :=
  total_flip _ (fun c => c.sign_flip) h

theorem flip_flip : ∀ {w : List Atom} {z : State} {a : List ℕ},
    a ∈ basis w z → flip w (flip w a) = a
  | [], _, a, h => by simp [mem_basis_nil.1 h, flip]
  | d :: w, z, a, h => by
    obtain ⟨b, a', rfl, hb, h'⟩ := mem_basis_cons.1 h
    simp [flip, d.core.flip_flip b (Atom.mem_lines hb), flip_flip h']

end ShortProofs.HigherFusion.TwoVertex

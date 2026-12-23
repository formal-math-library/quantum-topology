import Canon.Lemmas.ShortProofs.HigherFusion.TwoVertex.TwoCat
import Mathlib.Data.Fintype.EquivFin

/-!
# Words of one atom in the two-vertex model

A finite type of lines with sources, targets, fluxes, parities, signs and a flip gives a word of
one atom.  The transpose of a 2-morphism is a 2-morphism, and a pair of compatible lines gives the
2-morphism that is the sum of the entry at the pair and its signed flip.

## Main definitions

* `ShortProofs.HigherFusion.TwoVertex.Lines.arrow`: the word of one atom of a finite type of lines.
* `ShortProofs.HigherFusion.TwoVertex.transpose`: the transpose of a 2-morphism.
* `ShortProofs.HigherFusion.TwoVertex.entry`: the symmetrised matrix unit.
-/

universe u

open CategoryTheory

namespace ShortProofs.HigherFusion.TwoVertex

/-- A finite type of lines between tuples of `n` and `m` bits. -/
structure Lines (n m : ℕ) where
  /-- The lines. -/
  T : Type
  /-- There are finitely many lines. -/
  [fintype : Fintype T]
  /-- The source of a line. -/
  start : T → State
  /-- The target of a line. -/
  stop : T → State
  /-- The flux of a line. -/
  flux : T → ZMod 2
  /-- The parity of a line. -/
  parity : T → ZMod 2
  /-- The sign with which the flip acts on a line. -/
  sign : T → ZMod 2
  /-- The flip of the lines. -/
  flip : T → T
  length_start : ∀ t, (start t).length = n
  length_stop : ∀ t, (stop t).length = m
  flip_flip : ∀ t, flip (flip t) = t
  start_flip : ∀ t, start (flip t) = shift 1 (start t)
  stop_flip : ∀ t, stop (flip t) = shift 1 (stop t)
  flux_flip : ∀ t, flux (flip t) = flux t
  parity_flip : ∀ t, parity (flip t) = parity t
  sign_flip : ∀ t, sign (flip t) = sign t

namespace Lines

variable {n m : ℕ} (L : Lines n m)

instance : Fintype L.T := L.fintype

/-- The number of a line. -/
noncomputable def code (t : L.T) : ℕ := (Fintype.equivFin L.T t).val

theorem code_injective : Function.Injective L.code :=
  Fin.val_injective.comp (Fintype.equivFin L.T).injective

/-- The bundle of the lines. -/
noncomputable def core : Core where
  dom := n
  cod := m
  lines := Finset.univ.map ⟨L.code, L.code_injective⟩
  start := Function.extend L.code L.start fun _ => []
  stop := Function.extend L.code L.stop fun _ => []
  flux := Function.extend L.code L.flux fun _ => 0
  parity := Function.extend L.code L.parity fun _ => 0
  sign := Function.extend L.code L.sign fun _ => 0
  flip := Function.extend L.code (L.code ∘ L.flip) fun b => b
  length_start := by simp [L.code_injective.extend_apply, L.length_start]
  length_stop := by simp [L.code_injective.extend_apply, L.length_stop]
  flip_mem := by simp [L.code_injective.extend_apply]
  flip_flip := by simp [L.code_injective.extend_apply, L.flip_flip]
  start_flip := by simp [L.code_injective.extend_apply, L.start_flip]
  stop_flip := by simp [L.code_injective.extend_apply, L.stop_flip]
  flux_flip := by simp [L.code_injective.extend_apply, L.flux_flip]
  parity_flip := by simp [L.code_injective.extend_apply, L.parity_flip]
  sign_flip := by simp [L.code_injective.extend_apply, L.sign_flip]

/-- The atom of the lines. -/
noncomputable def atom : Atom := ⟨0, L.core, 0⟩

theorem mem_basis_atom {z : State} {a : List ℕ} (hz : z.length = n) :
    a ∈ basis [L.atom] z ↔ ∃ t, L.start t = z ∧ a = [L.code t] := by
  have htake : z.take n = z := List.take_of_length_le hz.le
  simp only [mem_basis_cons, mem_basis_nil, Atom.choices, atom, core, Finset.mem_filter,
    Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk, List.drop_zero,
    htake]
  constructor
  · rintro ⟨b, a', rfl, ⟨⟨t, rfl⟩, ht⟩, rfl⟩
    exact ⟨t, by rwa [L.code_injective.extend_apply] at ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, _, rfl, ⟨⟨t, rfl⟩, by rwa [L.code_injective.extend_apply]⟩, rfl⟩

theorem code_mem_basis (t : L.T) : [L.code t] ∈ basis [L.atom] (L.start t) :=
  (L.mem_basis_atom (L.length_start t)).2 ⟨t, rfl, rfl⟩

theorem endState_atom {z : State} (hz : z.length = n) (t : L.T) :
    endState [L.atom] z [L.code t] = L.stop t := by
  simp [endState, Atom.step, atom, core, L.code_injective.extend_apply,
    List.drop_eq_nil_of_le hz.le]

theorem flux_atom (t : L.T) : TwoVertex.flux [L.atom] [L.code t] = L.flux t := by
  simp [TwoVertex.flux, total, atom, core, L.code_injective.extend_apply]

theorem parity_atom (t : L.T) : TwoVertex.parity [L.atom] [L.code t] = L.parity t := by
  simp [TwoVertex.parity, total, atom, core, L.code_injective.extend_apply]

theorem sign_atom (t : L.T) : TwoVertex.sign [L.atom] [L.code t] = L.sign t := by
  simp [TwoVertex.sign, total, atom, core, L.code_injective.extend_apply]

theorem flip_atom (t : L.T) : TwoVertex.flip [L.atom] [L.code t] = [L.code (L.flip t)] := by
  simp [TwoVertex.flip, atom, core, L.code_injective.extend_apply]

variable {k : Type u} {i j : Fin 2} {x y : Obj k i j}

/-- The lines respect the vertices `i` and `j`. -/
def Respects (i j : Fin 2) : Prop :=
  ∀ t, (L.stop t).take i.val = (L.start t).take i.val ∧
    (L.stop t).drop (m - j.val) = shift (L.flux t) ((L.start t).drop (n - j.val))

/-- The 1-morphism of one atom of lines that respect the vertices. -/
noncomputable def arrow (L : Lines x.bits y.bits) (h : L.Respects i j) : Arrow x y where
  word := [L.atom]
  typed := ⟨by simp [Atom.dom, atom, core], by simp [Atom.cod, atom, core, IsTyped]⟩
  respects z hz a ha := by
    obtain ⟨t, rfl, rfl⟩ := (L.mem_basis_atom (mem_states.1 hz)).1 ha
    rw [L.endState_atom (L.length_start t), L.flux_atom]
    exact h t

end Lines

variable {k : Type u} [Field k] {i j : Fin 2} {x y : Obj k i j} {V W : Arrow x y}

/-- The transpose of a 2-morphism. -/
def transpose (f : V ⟶ W) : W ⟶ V where
  toFun s b a := Mat.toFun f s a b
  supp s b a h :=
    let ⟨hs, ha, hb, he, hf, hp⟩ := f.supp s a b h
    ⟨hs, hb, ha, he.symm, hf.symm, hp.symm⟩
  equivariant s b a h := by
    obtain ⟨hs, hb, ha, he, hf, hp⟩ := h
    rw [add_comm]
    exact f.equivariant s a b ⟨hs, ha, hb, he.symm, hf.symm, hp.symm⟩

theorem toFun_transpose (f : V ⟶ W) (s : State) (a b : List ℕ) :
    Mat.toFun (transpose f) s b a = Mat.toFun f s a b := rfl

/-- The matrix unit at a compatible pair of lines plus its signed flip. -/
def entry {z : State} {a b : List ℕ} (h : Compatible V.word W.word x.bits z a b) : V ⟶ W where
  toFun s p q :=
    (if s = z ∧ p = a ∧ q = b then 1 else 0) +
      if s = shift 1 z ∧ p = flip V.word a ∧ q = flip W.word b then
        unitSign k (sign V.word a + sign W.word b) else 0
  supp s p q hne := by
    by_cases h₁ : s = z ∧ p = a ∧ q = b
    · obtain ⟨rfl, rfl, rfl⟩ := h₁; exact h
    · by_cases h₂ : s = shift 1 z ∧ p = flip V.word a ∧ q = flip W.word b
      · obtain ⟨rfl, rfl, rfl⟩ := h₂; exact Mat.compatible_flip h
      · simp [h₁, h₂] at hne
  equivariant s p q hc := by
    have key : ∀ {t : State} {c d : List ℕ}, c ∈ basis V.word t → d ∈ basis W.word t →
        (shift 1 s = t ∧ flip V.word p = c ∧ flip W.word q = d ↔
          s = shift 1 t ∧ p = flip V.word c ∧ q = flip W.word d) := by
      intro t c d hc' hd'
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [CharTwo.add_self_eq_zero], (flip_flip hc.2.1).symm,
          (flip_flip hc.2.2.1).symm⟩
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨by simp [CharTwo.add_self_eq_zero], flip_flip hc', flip_flip hd'⟩
    have hsh : shift 1 (shift 1 z) = z := by simp [CharTwo.add_self_eq_zero]
    rw [if_congr (key h.2.1 h.2.2.1) rfl rfl,
      if_congr (key (flip_mem h.2.1) (flip_mem h.2.2.1)) rfl rfl, hsh, flip_flip h.2.1,
      flip_flip h.2.2.1, add_comm, mul_add]
    congr 1
    · split_ifs with h₁
      · obtain ⟨rfl, rfl, rfl⟩ := h₁; rw [mul_one]
      · rw [mul_zero]
    · split_ifs with h₂
      · obtain ⟨rfl, rfl, rfl⟩ := h₂
        rw [sign_flip h.2.1, sign_flip h.2.2.1, unitSign_mul_self]
      · rw [mul_zero]

theorem toFun_entry {z : State} {a b : List ℕ} (h : Compatible V.word W.word x.bits z a b)
    (s : State) (p q : List ℕ) :
    Mat.toFun (entry (k := k) h) s p q =
      (if s = z ∧ p = a ∧ q = b then 1 else 0) +
        if s = shift 1 z ∧ p = flip V.word a ∧ q = flip W.word b then
          unitSign k (sign V.word a + sign W.word b) else 0 :=
  rfl

end ShortProofs.HigherFusion.TwoVertex

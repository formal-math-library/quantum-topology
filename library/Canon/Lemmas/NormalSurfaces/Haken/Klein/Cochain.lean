/-
Cochains on the cells of a complex of tetrahedra with sheets permuted by labels of the edges.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Cochains on sheets

Edge labels in a group `P` that multiply in every tetrahedron and an action of `P` on a set of
sheets describe a cover of a complex of tetrahedra. A cell of the cover is a cell with the sheet
at its greatest vertex, so a cochain of the cover is a function of cells and sheets.

## Main definitions and results

* `NormalSurfaces.Haken.Klein.coboundary`: the coboundary modulo two.
* `NormalSurfaces.Haken.Klein.coboundary_coboundary`: it squares to zero.

This file contains lemmas and auxiliary definitions only.
-/

open Finset

namespace NormalSurfaces.Haken.Klein

variable {ι : Type*} [LinearOrder ι] {P : Type*} [Group P]

/-- The cells of dimension `k` of the tetrahedra. -/
def cells (tets : Finset (Finset ι)) (k : ℕ) : Finset (Finset ι) :=
  tets.biUnion (powersetCard (k + 1))

/-- A cell is a part of a tetrahedron of the right size. -/
theorem mem_cells {tets : Finset (Finset ι)} {k : ℕ} {σ : Finset ι} :
    σ ∈ cells tets k ↔ ∃ t ∈ tets, σ ⊆ t ∧ σ.card = k + 1 := by
  simp [cells, mem_powersetCard]

/-- Labels multiply along the vertices of every tetrahedron. -/
def IsLabel {G : Type*} [Mul G] (tets : Finset (Finset ι)) (N : ι → ι → G) : Prop :=
  ∀ t ∈ tets, ∀ u ∈ t, ∀ v ∈ t, ∀ w ∈ t, N u v * N v w = N u w

omit [LinearOrder ι] in
/-- A label from a vertex to itself is trivial. -/
theorem IsLabel.self {G : Type*} [Group G] {tets : Finset (Finset ι)} {N : ι → ι → G}
    (hN : IsLabel tets N) {t : Finset ι} (ht : t ∈ tets) {u : ι} (hu : u ∈ t) : N u u = 1 :=
  mul_eq_left.1 (hN t ht u hu u hu u hu)

/-- The label between the greatest vertices of two cells. -/
def sheetShift (ℓ : ι → ι → P) (σ τ : Finset ι) : P :=
  if h : σ.Nonempty ∧ τ.Nonempty then ℓ (σ.max' h.1) (τ.max' h.2) else 1

/-- The shift between cells with known greatest vertices. -/
theorem sheetShift_eq (ℓ : ι → ι → P) {σ τ : Finset ι} {a b : ι} (ha : a ∈ σ)
    (haσ : ∀ x ∈ σ, x ≤ a) (hb : b ∈ τ) (hbτ : ∀ x ∈ τ, x ≤ b) : sheetShift ℓ σ τ = ℓ a b := by
  have e : ∀ {ρ : Finset ι} {c : ι} (hc : c ∈ ρ), (∀ x ∈ ρ, x ≤ c) → ρ.max' ⟨c, hc⟩ = c :=
    fun hc h => le_antisymm (max'_le _ _ _ h) (le_max' _ _ hc)
  rw [sheetShift, dif_pos ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, e ha haσ, e hb hbτ]

variable {S : Type*} [MulAction P S] {tets : Finset (Finset ι)} {k : ℕ}

/-- The cochains of dimension `k`. -/
abbrev Cochain (tets : Finset (Finset ι)) (k : ℕ) (S : Type*) : Type _ :=
  {σ // σ ∈ cells tets k} × S → ZMod 2

/-- A cochain read on all sets of vertices. -/
def Cochain.read (d : Cochain tets k S) (σ : Finset ι) (s : S) : ZMod 2 :=
  if h : σ ∈ cells tets k then d (⟨σ, h⟩, s) else 0

omit [Group P] [MulAction P S] in
/-- A cochain is read on cells as itself. -/
theorem Cochain.read_eq (d : Cochain tets k S) (σ : {σ // σ ∈ cells tets k}) (s : S) :
    d.read σ.1 s = d (σ, s) := dif_pos σ.2

/-- **The coboundary**: the sum over the faces, read on the sheets at their greatest vertices. -/
def coboundary (tets : Finset (Finset ι)) (ℓ : ι → ι → P) (k : ℕ) :
    Cochain tets k S →ₗ[ZMod 2] Cochain tets (k + 1) S where
  toFun d q := ∑ v ∈ q.1.1, d.read (q.1.1.erase v) (sheetShift ℓ (q.1.1.erase v) q.1.1 • q.2)
  map_add' d d' := by
    ext q
    simp only [Cochain.read, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  map_smul' r d := by
    ext q
    simp only [Cochain.read, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun v _ => by split_ifs <;> simp

/-- The coboundary at a cell. -/
theorem coboundary_apply (ℓ : ι → ι → P) (d : Cochain tets k S)
    (σ : {σ // σ ∈ cells tets (k + 1)}) (s : S) :
    coboundary tets ℓ k d (σ, s) =
      ∑ v ∈ σ.1, d.read (σ.1.erase v) (sheetShift ℓ (σ.1.erase v) σ.1 • s) := rfl

/-- A face of a cell is a cell. -/
theorem erase_mem_cells {σ : Finset ι} (hσ : σ ∈ cells tets (k + 1)) {v : ι} (hv : v ∈ σ) :
    σ.erase v ∈ cells tets k := by
  obtain ⟨t, ht, hσt, hc⟩ := mem_cells.1 hσ
  exact mem_cells.2 ⟨t, ht, (erase_subset v σ).trans hσt, by rw [card_erase_of_mem hv, hc]; rfl⟩

/-- **The coboundary squares to zero.** -/
theorem coboundary_coboundary {ℓ : ι → ι → P} (hℓ : IsLabel tets ℓ) (d : Cochain tets k S) :
    coboundary tets ℓ (k + 1) (coboundary tets ℓ k d) = 0 := by
  ext ⟨⟨σ, hσ⟩, s⟩
  obtain ⟨t, ht, hσt, hc⟩ := mem_cells.1 hσ
  rw [coboundary_apply, Pi.zero_apply]
  let f : (_ : ι) × ι → ZMod 2 := fun x =>
    d.read ((σ.erase x.1).erase x.2) (sheetShift ℓ ((σ.erase x.1).erase x.2) σ • s)
  have hin : ∀ v ∈ σ, (coboundary tets ℓ k d).read (σ.erase v)
      (sheetShift ℓ (σ.erase v) σ • s) = ∑ w ∈ σ.erase v, f ⟨v, w⟩ := fun v hv => by
    rw [Cochain.read, dif_pos (erase_mem_cells hσ hv), coboundary_apply]
    refine sum_congr rfl fun w hw => ?_
    have h₂ := erase_mem_cells (erase_mem_cells hσ hv) hw
    have hn : ∀ {ρ : Finset ι} {j : ℕ}, ρ ∈ cells tets j → ρ.Nonempty := fun {ρ j} hρ => by
      obtain ⟨_, -, -, e⟩ := mem_cells.1 hρ
      exact card_pos.1 (by omega)
    simp only [f, sheetShift, dif_pos (And.intro (hn h₂) (hn (erase_mem_cells hσ hv))),
      dif_pos (And.intro (hn (erase_mem_cells hσ hv)) (hn hσ)),
      dif_pos (And.intro (hn h₂) (hn hσ)), smul_smul]
    rw [hℓ t ht _ (hσt (erase_subset v σ (erase_subset w _ (max'_mem _ (hn h₂)))))
      _ (hσt (erase_subset v σ (max'_mem _ (hn (erase_mem_cells hσ hv)))))
      _ (hσt (max'_mem _ (hn hσ)))]
  rw [sum_congr rfl hin, ← sum_sigma σ (fun v => σ.erase v) f]
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) (fun x _ => ?_) (fun x hx _ e => ?_)
    (fun x hx => ?_) fun x _ => rfl
  · simp only [f, erase_right_comm (a := x.1) (b := x.2)]
    exact CharTwo.add_self_eq_zero _
  · obtain ⟨-, h2⟩ := mem_sigma.1 hx
    exact (mem_erase.1 h2).1 (congrArg Sigma.fst e)
  · obtain ⟨h1, h2⟩ := mem_sigma.1 hx
    exact mem_sigma.2 ⟨(mem_erase.1 h2).2, mem_erase.2 ⟨(mem_erase.1 h2).1.symm, h1⟩⟩

/-- The coboundary on an edge. -/
theorem coboundary_pair {ℓ : ι → ι → P} (hℓ : IsLabel tets ℓ) (f : Cochain tets 0 S) {u v : ι}
    (huv : u < v) (hσ : {u, v} ∈ cells tets 1) (s : S) :
    coboundary tets ℓ 0 f (⟨{u, v}, hσ⟩, s) = f.read {u} (ℓ u v • s) + f.read {v} s := by
  obtain ⟨t, ht, hσt, -⟩ := mem_cells.1 hσ
  rw [coboundary_apply, sum_pair huv.ne]
  have e1 : ({u, v} : Finset ι).erase u = {v} := by ext x; simp; grind
  have e2 : ({u, v} : Finset ι).erase v = {u} := by ext x; simp; grind
  simp only [e1, e2]
  rw [sheetShift_eq ℓ (a := v) (b := v) (by simp) (by simp) (by simp) (by simp [huv.le]),
    sheetShift_eq ℓ (a := u) (b := v) (by simp) (by simp) (by simp) (by simp [huv.le]),
    hℓ.self ht (hσt (by simp)), one_smul, add_comm]

/-- The coboundary on a triangle. -/
theorem coboundary_triple {ℓ : ι → ι → P} (hℓ : IsLabel tets ℓ) (c : Cochain tets 1 S) {u v w : ι}
    (huv : u < v) (hvw : v < w) (hσ : {u, v, w} ∈ cells tets 2) (s : S) :
    coboundary tets ℓ 1 c (⟨{u, v, w}, hσ⟩, s) =
      c.read {u, v} (ℓ v w • s) + c.read {v, w} s + c.read {u, w} s := by
  obtain ⟨t, ht, hσt, -⟩ := mem_cells.1 hσ
  have huw := huv.trans hvw
  rw [coboundary_apply, sum_insert (by simp [huv.ne, huw.ne]), sum_pair hvw.ne]
  have e1 : ({u, v, w} : Finset ι).erase u = {v, w} := by ext x; simp; grind
  have e2 : ({u, v, w} : Finset ι).erase v = {u, w} := by ext x; simp; grind
  have e3 : ({u, v, w} : Finset ι).erase w = {u, v} := by ext x; simp; grind
  simp only [e1, e2, e3]
  rw [sheetShift_eq ℓ (a := w) (b := w) (by simp) (by simp [hvw.le]) (by simp)
      (by simp [huw.le, hvw.le]),
    sheetShift_eq ℓ (a := w) (b := w) (by simp) (by simp [huw.le]) (by simp)
      (by simp [huw.le, hvw.le]),
    sheetShift_eq ℓ (a := v) (b := w) (by simp) (by simp [huv.le]) (by simp)
      (by simp [huw.le, hvw.le]),
    hℓ.self ht (hσt (by simp)), one_smul]
  ac_rfl

end NormalSurfaces.Haken.Klein

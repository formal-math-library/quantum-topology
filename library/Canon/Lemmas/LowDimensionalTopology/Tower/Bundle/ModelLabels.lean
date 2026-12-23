/-
Labels for the product of a small model with an interval.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BaseModel
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.Shift
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Labels over the vertices of a model

Over a vertex of a model that is the place of a special cell stand the labels of that cell, turned
by the sides; over another vertex two new labels at the ends and one at the whole.  Over the
corners of a triangle in a fixed order this gives labels of the cells of a staircase.  Along
special cells these agree with the labels over the surface.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.ProductLabels.IsSeparatedPart`, `IsSpecialCell`.
* `LowDimensionalTopology.Tower.Bundle.BaseModel.endLabel`, `corner`, `triLabel`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.BaseModel.endBit_eq`, `endLabel_place`, `endLabel_inj`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

/-- Values that agree where closed sets covering a path meet are equal at its ends. -/
theorem eq_of_closed_cover {ι α E : Type*} [TopologicalSpace E] [Finite ι] {D : ι → Set E}
    (hD : ∀ i, IsClosed (D i)) {γ : ℝ → E} (hγ : Continuous γ)
    (hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, γ t ∈ D i) {g : ι → α}
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, γ t ∈ D i → γ t ∈ D j → g i = g j)
    {i j : ι} (hi : γ 0 ∈ D i) (hj : γ 1 ∈ D j) : g i = g j := by
  by_contra hne
  have hcl : ∀ S : Set ι, IsClosed (⋃ k ∈ S, γ ⁻¹' D k) := fun S =>
    S.toFinite.isClosed_biUnion fun k _ => (hD k).preimage hγ
  obtain ⟨t, ht, ht₁, ht₂⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc
    (⋃ k ∈ {k | g k = g i}, γ ⁻¹' D k) (⋃ k ∈ {k | g k ≠ g i}, γ ⁻¹' D k) (hcl _) (hcl _)
    (fun t ht => by
      obtain ⟨k, hk⟩ := hcov t ht
      by_cases e : g k = g i
      · exact .inl (mem_biUnion e hk)
      · exact .inr (mem_biUnion e hk))
    ⟨0, by simp, mem_biUnion (mem_ofPred.2 rfl) hi⟩
    ⟨1, by simp, mem_biUnion (mem_ofPred.2 (Ne.symm hne)) hj⟩
  obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 ht₁
  obtain ⟨m, hm, hm'⟩ := mem_iUnion₂.1 ht₂
  exact hm ((hg t ht k m hk' hm').symm.trans hk)

/-- All weight at one vertex. -/
theorem single_mem_weightsOn {V : Type*} [Fintype V] [DecidableEq V] {σ : Finset V} {p : V}
    (hp : p ∈ σ) : Pi.single p (1 : ℝ) ∈ weightsOn σ :=
  ⟨fun q => (ite_nonneg zero_le_one le_rfl).trans_eq (Pi.single_apply _ _ q).symm, by simp,
    fun q hq => Pi.single_eq_of_ne (fun e => hq (by rwa [e])) _⟩

namespace FlagSurface

variable {Φ : Type} (B : FlagSurface Φ)

/-- The cell of a kind of a flag, among all cells. -/
def cellPoint (φ : Φ) (k : Fin 3) : B.CellPoint :=
  ⟨k, B.cellOf k φ⟩

theorem cellPoint_injective (φ : Φ) : Injective (B.cellPoint φ) := fun _ _ h =>
  congrArg Sigma.fst h

theorem cellPoint_eq_iff {φ ψ : Φ} {k l : Fin 3} :
    B.cellPoint φ k = B.cellPoint ψ l ↔ k = l ∧ B.cellOf k φ = B.cellOf k ψ := by
  constructor
  · intro h
    obtain rfl : k = l := congrArg Sigma.fst h
    exact ⟨rfl, eq_of_heq (Sigma.mk.inj h).2⟩
  · rintro ⟨rfl, h⟩
    rw [cellPoint, cellPoint, h]

theorem mem_flagCells [DecidableEq B.CellPoint] {φ : Φ} {p : B.CellPoint} :
    p ∈ B.flagCells φ ↔ ∃ k, B.cellPoint φ k = p := by
  simp only [flagCells, Finset.mem_insert, Finset.mem_singleton, cellPoint, Fin.exists_fin_succ,
    eq_comm (b := p)]
  simp

end FlagSurface

namespace ProductLabels

variable {Φ : Type} {B : FlagSurface Φ} {n : ℕ} (L : ProductLabels B n) (Ml : List (List ℕ))

/-- A part with unique corners in which a label knows its edge, and its vertex from a neighbour. -/
structure IsSeparatedPart : Prop extends L.IsPartOf Ml where
  /-- Corners are unique. -/
  corners : B.HasUniqueCorners
  /-- A label knows its edge. -/
  edge_eq : ∀ φ ψ l l', L.lab φ 1 l = L.lab ψ 1 l' → B.cellOf 1 φ = B.cellOf 1 ψ
  /-- A label knows its vertex from an edge or face at it. -/
  vertex_eq : ∀ φ ψ k l l', k ≠ 0 → L.lab φ 0 l = L.lab ψ 0 l' →
    B.cellOf k φ = B.cellOf k ψ → B.cellOf 0 φ = B.cellOf 0 ψ

/-- A cell is special at some flag of it. -/
def IsSpecialCell (p : B.CellPoint) : Prop :=
  ∃ φ, B.cellOf p.1 φ = p.2 ∧ L.IsSpecial Ml p.1 φ

variable {L Ml}

theorem isSpecialCell_cellPoint {φ : Φ} {k : Fin 3} :
    L.IsSpecialCell Ml (B.cellPoint φ k) ↔ L.IsSpecial Ml k φ := by
  refine ⟨fun ⟨ψ, hψ, m, hm, hout, l, hl⟩ => ?_, fun h => ⟨φ, rfl, h⟩⟩
  obtain ⟨δ, hδ⟩ := L.exists_isShiftAt (show B.cellOf k ψ = B.cellOf k φ from hψ)
  exact ⟨m, hm, hout, flipLevel δ l, (hδ l).symm ▸ hl⟩

theorem flipLevel_cancel (ε : Bool) (l : Level) : flipLevel ε (flipLevel ε l) = l := by
  rw [flipLevel_flipLevel, Bool.xor_self, flipLevel_false]

/-- A shared cell has the labels moved by the bit. -/
theorem lab_eq_shift (hc : B.HasUniqueCorners) {k : Fin 3} {φ ψ : Φ}
    (h : B.cellOf k φ = B.cellOf k ψ) (l : Level) :
    L.lab ψ k l = L.lab φ k (flipLevel (L.shift φ ψ) l) := by
  rw [← lab_shift hc h (flipLevel (L.shift φ ψ) l), flipLevel_cancel]

/-- **A label knows its cell unless it is at two special vertices.** -/
theorem IsSeparatedPart.cell_eq_or (hL : L.IsSeparatedPart Ml) {φ ψ : Φ} {k k' : Fin 3}
    {l l' : Level} (h : L.lab φ k l = L.lab ψ k' l') : k = k' ∧
      (B.cellOf k φ = B.cellOf k ψ ∨ k = 0 ∧ L.IsSpecial Ml 0 φ ∧ L.IsSpecial Ml 0 ψ) := by
  obtain rfl := hL.kind_eq φ ψ k k' l l' h
  refine ⟨rfl, ?_⟩
  rcases hL.cell_eq φ ψ k l l' h with e | ⟨hφ, hψ⟩
  · exact .inl e
  have h2 := hL.special_ne φ k hφ
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact .inr ⟨rfl, hφ, hψ⟩
  · exact .inl (hL.edge_eq φ ψ l l' h)

end ProductLabels

namespace BaseModel

instance {Φ : Type} {B : FlagSurface Φ} [Fintype B.CellPoint] [DecidableEq B.CellPoint] {n : ℕ}
    {L : ProductLabels B n} {P : B.CellPoint → Prop} {s K : ℕ} (M : BaseModel L P s K) :
    Fintype M.Vertex :=
  M.fintypeVertex

instance {Φ : Type} {B : FlagSurface Φ} [Fintype B.CellPoint] [DecidableEq B.CellPoint] {n : ℕ}
    {L : ProductLabels B n} {P : B.CellPoint → Prop} {s K : ℕ} (M : BaseModel L P s K) :
    DecidableEq M.Vertex :=
  M.decidableEqVertex

variable {Φ : Type} {B : FlagSurface Φ} [Fintype B.CellPoint] [DecidableEq B.CellPoint] {n : ℕ}
  {L : ProductLabels B n} {Ml : List (List ℕ)} {s K : ℕ}
  (M : BaseModel L (L.IsSpecialCell Ml) s K)

/-- The points of the surface over a flag lie in the surface. -/
theorem mem_space_of_flag {φ : Φ} {y : B.CellPoint → ℝ} (hy : y ∈ weightsOn (B.flagCells φ)) :
    y ∈ trianglesSpace (range B.flagCells) :=
  mem_biUnion (mem_range_self φ) hy

theorem exists_of_ne_zero {φ : Φ} {y : B.CellPoint → ℝ} (hy : y ∈ weightsOn (B.flagCells φ))
    {p : B.CellPoint} (hp : y p ≠ 0) : ∃ k, B.cellPoint φ k = p :=
  B.mem_flagCells.1 (by_contra fun h => hp (hy.2.2 p h))

theorem exists_cellPoint_ne_zero {φ : Φ} {y : B.CellPoint → ℝ}
    (hy : y ∈ weightsOn (B.flagCells φ)) : ∃ k, y (B.cellPoint φ k) ≠ 0 := by
  by_contra! h
  refine one_ne_zero (hy.2.1.symm.trans (Finset.sum_eq_zero fun p _ => ?_))
  by_contra hp
  obtain ⟨k, rfl⟩ := exists_of_ne_zero hy hp
  exact hp (h k)

/-- **The sides at a common point differ by the bit of the flags.** -/
theorem endBit_eq (hL : L.IsSeparatedPart Ml) {φ φ' : Φ} {μ μ' : Finset M.Vertex}
    (hμ : μ ∈ M.tri) (hμ' : μ' ∈ M.tri) {y : B.CellPoint → ℝ} (hy : y ∈ M.reg φ μ)
    (hy' : y ∈ M.reg φ' μ') {w : M.Vertex} (hw : M.map y w ≠ 0) :
    M.endBit μ' w =
      (M.side φ μ ^^ M.endBit μ w ^^ L.shift φ φ' ^^ M.side φ' μ') := by
  obtain ⟨k, hk⟩ := exists_cellPoint_ne_zero (M.reg_subset φ μ y hy).1
  obtain ⟨k', hk'⟩ := exists_of_ne_zero (M.reg_subset φ' μ' y hy').1 hk
  obtain ⟨rfl, hcell⟩ := B.cellPoint_eq_iff.1 hk'
  have h := M.coherent φ φ' μ hμ μ' hμ' y hy hy' k' hk w hw true
  rw [ProductLabels.lab_eq_shift hL.corners hcell.symm (flipLevel _ _), flipLevel_flipLevel] at h
  have := @L.lab_injective φ (k', flipLevel _ (some true)) (k', some true) h
  revert this
  cases M.side φ μ <;> cases M.side φ' μ' <;> cases M.endBit μ w <;> cases M.endBit μ' w <;>
    cases L.shift φ φ' <;> simp [flipLevel]

/-- On special cells the map carries the weights to the places. -/
theorem map_place {φ : Φ} {σ : Finset B.CellPoint} (hσ : σ ⊆ B.flagCells φ)
    (hsp : ∀ p ∈ σ, L.IsSpecialCell Ml p) {y : B.CellPoint → ℝ} (hy : y ∈ weightsOn σ) :
    (∀ p ∈ σ, M.map y (M.place p) = y p) ∧
      ∀ w, M.map y w ≠ 0 → ∃ p ∈ σ, y p ≠ 0 ∧ M.place p = w := by
  rw [M.map_special σ ⟨φ, hσ, hsp⟩ y hy]
  refine ⟨fun p hp => ?_, fun w hw => ?_⟩
  · beta_reduce
    rw [Finset.sum_eq_single p (fun q hq hqp => if_neg fun e =>
      hqp (M.place_injOn (hsp q hq) (hsp p hp) e)) fun g => absurd hp g, if_pos rfl]
  · obtain ⟨p, hp, hp'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
    split_ifs at hp' with e
    exacts [⟨p, hp, hp', e⟩, absurd rfl hp']

theorem map_single {φ : Φ} {k : Fin 3} (hsp : L.IsSpecial Ml k φ) :
    M.map (Pi.single (B.cellPoint φ k) 1) = Pi.single (M.place (B.cellPoint φ k)) 1 := by
  rw [M.map_special {B.cellPoint φ k} ⟨φ, by simpa using B.mem_flagCells.2 ⟨k, rfl⟩,
    by simpa using ProductLabels.isSpecialCell_cellPoint.2 hsp⟩ _
    (single_mem_weightsOn (Finset.mem_singleton_self _))]
  funext w
  simp [Pi.single_apply, eq_comm]

/-- A special cell whose place is the vertex, at a region around it. -/
def IsPlaceAt (w : M.Vertex) (x : Φ × Finset M.Vertex × Fin 3) : Prop :=
  x.2.1 ∈ M.tri ∧ L.IsSpecial Ml x.2.2 x.1 ∧ M.place (B.cellPoint x.1 x.2.2) = w ∧
    Pi.single (B.cellPoint x.1 x.2.2) 1 ∈ M.reg x.1 x.2.1

theorem exists_isPlaceAt {p : B.CellPoint} (hp : L.IsSpecialCell Ml p) :
    ∃ x, M.IsPlaceAt (M.place p) x := by
  obtain ⟨ψ, hψ, hsp⟩ := hp
  obtain ⟨k₀, c⟩ := p
  obtain rfl : B.cellOf k₀ ψ = c := hψ
  have hmem : Pi.single (B.cellPoint ψ k₀) (1 : ℝ) ∈ weightsOn (B.flagCells ψ) :=
    single_mem_weightsOn (B.mem_flagCells.2 ⟨k₀, rfl⟩)
  obtain ⟨φ, μ, hμ, hreg⟩ := M.exists_reg _ (mem_space_of_flag hmem)
  obtain ⟨k, hk⟩ := exists_of_ne_zero (M.reg_subset φ μ _ hreg).1
    (p := B.cellPoint ψ k₀) (by simp)
  refine ⟨(φ, μ, k), hμ, ?_, congrArg M.place hk, hk.symm ▸ hreg⟩
  rw [← ProductLabels.isSpecialCell_cellPoint, hk]
  exact ProductLabels.isSpecialCell_cellPoint.2 hsp

open Classical in
/-- The label of a level over a vertex. -/
def endLabel (w : M.Vertex) (l : Level) : Fin n ⊕ M.Vertex × Level :=
  if h : ∃ x, M.IsPlaceAt w x then
    .inl (L.lab h.choose.1 h.choose.2.2
      (flipLevel (M.side h.choose.1 h.choose.2.1 ^^ M.endBit h.choose.2.1 w) l))
  else .inr (w, l)

/-- **Along special cells the labels over the model are those over the surface.** -/
theorem endLabel_place (hL : L.IsSeparatedPart Ml) {φ : Φ} {μ : Finset M.Vertex} (hμ : μ ∈ M.tri)
    {y : B.CellPoint → ℝ} (hy : y ∈ M.reg φ μ) (hsp : ∀ p, y p ≠ 0 → L.IsSpecialCell Ml p)
    {k : Fin 3} (hk : y (B.cellPoint φ k) ≠ 0) (l : Level) :
    M.endLabel (M.place (B.cellPoint φ k))
        (flipLevel (M.endBit μ (M.place (B.cellPoint φ k))) l) =
      .inl (L.lab φ k (flipLevel (M.side φ μ) l)) := by
  classical
  set w := M.place (B.cellPoint φ k)
  have hex := M.exists_isPlaceAt (hsp _ hk)
  obtain ⟨hν, hsp', hplace, hreg⟩ := hex.choose_spec
  rw [endLabel, dif_pos hex]
  set ψ := hex.choose.1
  set ν := hex.choose.2.1
  set m := hex.choose.2.2
  have hcell : B.cellPoint ψ m = B.cellPoint φ k :=
    M.place_injOn (ProductLabels.isSpecialCell_cellPoint.2 hsp') (hsp _ hk) hplace
  obtain ⟨hwk, hψφ⟩ := B.cellPoint_eq_iff.1 hcell
  have hyf := (M.reg_subset φ μ y hy).1
  set σ := Finset.univ.filter fun p => y p ≠ 0
  have hσ : σ ⊆ B.flagCells φ := fun p hp => B.mem_flagCells.2
    (exists_of_ne_zero hyf (Finset.mem_filter.1 hp).2)
  let γ : ℝ → B.CellPoint → ℝ := fun t => (1 - t) • y + t • Pi.single (B.cellPoint φ k) 1
  have hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ weightsOn σ ∧ 0 < γ t (B.cellPoint φ k) := by
    intro t ht
    refine ⟨⟨fun p => ?_, ?_, fun p hp => ?_⟩, ?_⟩
    · simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      exact add_nonneg (mul_nonneg (by linarith [ht.2]) (hyf.1 p))
        (mul_nonneg ht.1 (ite_nonneg zero_le_one le_rfl))
    · simp [γ, Finset.sum_add_distrib, ← Finset.mul_sum, hyf.2.1]
    · have : y p = 0 := by simpa [σ] using hp
      simp [γ, this, show p ≠ B.cellPoint φ k from fun e => hk (e ▸ this)]
    · have := lt_of_le_of_ne (hyf.1 _) hk.symm
      simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
      rcases ht.1.eq_or_lt with rfl | h
      · simpa using this
      · nlinarith [ht.2]
  let I := {i : Φ × Finset M.Vertex // i.2 ∈ M.tri ∧ ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ M.reg i.1 i.2}
  have : Finite Φ := Finite.of_injective (fun φ' => fun j => B.cellPoint φ' j) fun a b h =>
    B.eq_of_cellOf (B.cellPoint_eq_iff.1 (congrFun h 0)).2
      (B.cellPoint_eq_iff.1 (congrFun h 1)).2 (B.cellPoint_eq_iff.1 (congrFun h 2)).2
  let g : I → Level → Fin n := fun i m' =>
    L.lab i.1.1 k (flipLevel (M.side i.1.1 i.1.2 ^^ M.endBit i.1.2 w) m')
  have key := eq_of_closed_cover (D := fun i : I => M.reg i.1.1 i.1.2)
    (fun i => M.isClosed_reg _ _) (γ := γ) (by fun_prop) (fun t ht => ?_) (g := g)
    (fun t ht i j hi hj => funext fun m' => ?_)
    (i := ⟨(φ, μ), hμ, 0, by simp, by simpa [γ] using hy⟩)
    (j := ⟨(ψ, ν), hν, 1, by simp, by simpa [γ, hcell] using hreg⟩)
    (by simpa [γ] using hy) (by simpa [γ, hcell] using hreg)
  · have := congrFun key (flipLevel (M.endBit μ w) l)
    simp only [g, flipLevel_flipLevel] at this
    rw [flipLevel_flipLevel, Bool.xor_assoc, hwk, ← Bool.xor_assoc, ← this]
    simp
  · obtain ⟨φ', μ', hμ', h'⟩ := M.exists_reg _
      (mem_space_of_flag (φ := φ) ⟨(hγ t ht).1.1, (hγ t ht).1.2.1,
        fun p hp => (hγ t ht).1.2.2 p fun e => hp (hσ e)⟩)
    exact ⟨⟨(φ', μ'), hμ', t, ht, h'⟩, h'⟩
  · have hpos := (hγ t ht).2.ne'
    have hmap : M.map (γ t) w ≠ 0 := by
      rw [(M.map_place hσ (fun p hp => hsp p (Finset.mem_filter.1 hp).2) (hγ t ht).1).1 _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩)]
      exact hpos
    obtain ⟨k₁, h₁⟩ := exists_of_ne_zero (M.reg_subset _ _ _ hi).1 hpos
    obtain ⟨k₂, h₂⟩ := exists_of_ne_zero (M.reg_subset _ _ _ hj).1 hpos
    obtain ⟨rfl, e₁⟩ := B.cellPoint_eq_iff.1 h₁
    obtain ⟨rfl, e₂⟩ := B.cellPoint_eq_iff.1 h₂
    simp only [g]
    rw [ProductLabels.lab_eq_shift hL.corners (e₁.trans e₂.symm), flipLevel_flipLevel,
      M.endBit_eq hL i.2.1 j.2.1 hi hj hmap]
    congr 2
    cases M.side i.1.1 i.1.2 <;> cases M.side j.1.1 j.1.2 <;> cases M.endBit i.1.2 w <;>
      cases L.shift i.1.1 j.1.1 <;> rfl

/-- **A label over the vertices knows its vertex unless at two special vertices.** -/
theorem endLabel_inj (hL : L.IsSeparatedPart Ml) {w w' : M.Vertex} {l l' : Level}
    (h : M.endLabel w l = M.endLabel w' l') : (w = w' ∧ l = l') ∨
      w ≠ w' ∧ ∃ φ ψ m m', L.IsSpecial Ml 0 φ ∧ L.IsSpecial Ml 0 ψ ∧
        L.lab φ 0 m = L.lab ψ 0 m' ∧ M.place (B.cellPoint φ 0) = w ∧
        M.place (B.cellPoint ψ 0) = w' := by
  classical
  by_cases e : w = w'
  · subst e
    refine .inl ⟨rfl, ?_⟩
    unfold endLabel at h
    split_ifs at h with hx
    · set δ := M.side hx.choose.1 hx.choose.2.1 ^^ M.endBit hx.choose.2.1 w
      have : flipLevel δ l = flipLevel δ l' := congrArg Prod.snd
        (@L.lab_injective _ (_, flipLevel δ l) (_, flipLevel δ l') (Sum.inl.inj h))
      rw [← ProductLabels.flipLevel_cancel δ l, this, ProductLabels.flipLevel_cancel]
    · exact (Prod.ext_iff.1 (Sum.inr.inj h)).2
  refine .inr ⟨e, ?_⟩
  unfold endLabel at h
  split_ifs at h with hx hx'
  · obtain ⟨-, hsp, hw, -⟩ := hx.choose_spec
    obtain ⟨-, hsp', hw', -⟩ := hx'.choose_spec
    obtain ⟨hk, hc⟩ := hL.cell_eq_or (Sum.inl.inj h)
    rcases hc with hc | ⟨hk0, -, -⟩
    · refine absurd ?_ e
      rw [← hw, ← hw', B.cellPoint_eq_iff.2 ⟨rfl, hc⟩, hk]
    · rw [hk0] at hsp hw h
      rw [← hk, hk0] at hsp' hw' h
      exact ⟨_, _, _, _, hsp, hsp', Sum.inl.inj h, hw, hw'⟩
  · exact absurd (Prod.ext_iff.1 (Sum.inr.inj h)).1 e

/-- The places of special vertices first. -/
def rank (w : M.Vertex) : ℕ :=
  haveI := Classical.dec (∃ φ, L.IsSpecial Ml 0 φ ∧ M.place (B.cellPoint φ 0) = w)
  (if ∃ φ, L.IsSpecial Ml 0 φ ∧ M.place (B.cellPoint φ 0) = w then 0
    else Fintype.card M.Vertex) + Fintype.equivFin M.Vertex w

theorem rank_injective : Injective M.rank := by
  intro a b h
  have ha := (Fintype.equivFin M.Vertex a).isLt
  have hb := (Fintype.equivFin M.Vertex b).isLt
  refine (Fintype.equivFin M.Vertex).injective (Fin.ext ?_)
  simp only [rank] at h
  split_ifs at h <;> omega

theorem rank_lt {φ : Φ} (hφ : L.IsSpecial Ml 0 φ) {w : M.Vertex}
    (hw : ∀ ψ, L.IsSpecial Ml 0 ψ → M.place (B.cellPoint ψ 0) ≠ w) :
    M.rank (M.place (B.cellPoint φ 0)) < M.rank w := by
  classical
  have := (Fintype.equivFin M.Vertex (M.place (B.cellPoint φ 0))).isLt
  simp only [rank]
  rw [if_pos ⟨φ, hφ, rfl⟩, if_neg fun ⟨ψ, h, h'⟩ => hw ψ h h']
  omega

theorem card_image_rank (μ : M.tri) : (μ.1.image M.rank).card = 3 := by
  rw [Finset.card_image_of_injective _ M.rank_injective, M.card_mem μ.1 μ.2]

theorem exists_corner (μ : M.tri) (i : Fin 3) :
    ∃ w ∈ μ.1, M.rank w = (μ.1.image M.rank).orderEmbOfFin (M.card_image_rank μ) i :=
  Finset.mem_image.1 (Finset.orderEmbOfFin_mem _ (M.card_image_rank μ) i)

/-- The vertices of a triangle in the order of their ranks. -/
def corner (μ : M.tri) (i : Fin 3) : M.Vertex :=
  (M.exists_corner μ i).choose

theorem rank_corner_strictMono (μ : M.tri) : StrictMono fun i => M.rank (M.corner μ i) := by
  intro i j h
  simp only [corner, (M.exists_corner μ _).choose_spec.2]
  exact (Finset.orderEmbOfFin _ _).strictMono h

theorem corner_injective (μ : M.tri) : Injective (M.corner μ) := fun _ _ h =>
  (M.rank_corner_strictMono μ).injective (congrArg M.rank h)

theorem range_corner (μ : M.tri) : range (M.corner μ) = ↑μ.1 := by
  refine subset_antisymm (range_subset_iff.2 fun i => (M.exists_corner μ i).choose_spec.1)
    fun w hw => ?_
  have : M.rank w ∈ range ((μ.1.image M.rank).orderEmbOfFin (M.card_image_rank μ)) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem _ hw
  obtain ⟨i, hi⟩ := this
  exact ⟨i, M.rank_injective (((M.exists_corner μ i).choose_spec.2).trans hi)⟩

/-- The labels of the cells of the staircase over a triangle. -/
def triLabel (μ : M.tri) (p : Fin 3 × Level) : Fin n ⊕ M.Vertex × Level :=
  M.endLabel (M.corner μ p.1) (flipLevel (M.endBit μ.1 (M.corner μ p.1)) p.2)

/-- No triangle has the places of two special vertices. -/
def HasLoneVertices : Prop :=
  ∀ μ ∈ M.tri, ∀ φ ψ, L.IsSpecial Ml 0 φ → L.IsSpecial Ml 0 ψ →
    M.place (B.cellPoint φ 0) ∈ μ → M.place (B.cellPoint ψ 0) ∈ μ → B.cellOf 0 φ = B.cellOf 0 ψ

theorem triLabel_injective (hL : L.IsSeparatedPart Ml) (hM : M.HasLoneVertices) (μ : M.tri) :
    Injective (M.triLabel μ) := by
  rintro ⟨i, l⟩ ⟨j, m⟩ h
  have hmem : ∀ i, M.corner μ i ∈ μ.1 := fun i => (M.exists_corner μ i).choose_spec.1
  rcases M.endLabel_inj hL h with ⟨hw, hl⟩ | ⟨hne, φ, ψ, -, -, hφ, hψ, -, hw, hw'⟩
  · obtain rfl := M.corner_injective μ hw
    have := congrArg (flipLevel (M.endBit μ.1 (M.corner μ i))) hl
    simp only [flipLevel_flipLevel, Bool.xor_self, flipLevel_false] at this
    rw [this]
  · refine absurd ?_ hne
    have hc := hM μ.1 μ.2 φ ψ hφ hψ (hw ▸ hmem i) (hw' ▸ hmem j)
    exact (congrArg M.place (B.cellPoint_eq_iff.2 ⟨rfl, hc⟩) ▸ hw.symm).trans hw'

end BaseModel

end LowDimensionalTopology.Tower.Bundle

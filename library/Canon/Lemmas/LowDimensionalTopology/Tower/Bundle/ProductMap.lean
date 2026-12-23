/-
Points of a product and their images over a model.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.ModelLabels
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.StairCells

/-!
# A product over a surface and over its model

A point of a product is weights on the cells of a flag and a level, as a point of a staircase.
Its image has the mapped weights on the corners of a triangle, with the level turned by the side.
Points are related so one to one; on special cells the image has the same labels.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.ProductLabels.flagPoint`, `BaseModel.triPoint`, `BaseModel.IsImage`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.BaseModel.IsImage.unique`, `IsImage.unique_source`,
  `IsImage.eq_push`.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower.Bundle

theorem sideSign_sideSign (a b : Bool) (z : ℝ) :
    sideSign (!a) (sideSign (!b) z) = sideSign (!(a ^^ b)) z := by
  cases a <;> cases b <;> simp [sideSign]

theorem abs_sideSign (b : Bool) (z : ℝ) : |sideSign b z| = |z| := by
  cases b <;> simp [sideSign]

theorem pushWeights_apply_of_injective {N N' : Type*} [Fintype N] [DecidableEq N']
    {ρ : N → N'} (hρ : Injective ρ) (x : N → ℝ) (i : N) : pushWeights ρ x (ρ i) = x i := by
  rw [pushWeights_apply, Finset.sum_apply, Finset.sum_eq_single i
    (fun j _ hj => Pi.single_eq_of_ne (hρ.ne hj).symm _) (by simp), Pi.single_eq_same]

namespace ProductLabels

variable {Φ : Type} {B : FlagSurface Φ} {n : ℕ} (L : ProductLabels B n)

/-- The labels of the cells over a flag. -/
def flagLabel (φ : Φ) (p : Fin 3 × Level) : Fin n :=
  L.lab φ p.1 p.2

/-- The point of weights over a flag and a level. -/
def flagPoint (φ : Φ) (y : B.CellPoint → ℝ) (z : ℝ) : Fin n → ℝ :=
  stairPoint (L.flagLabel φ) (y ∘ B.cellPoint φ) z

theorem flagLabel_injective (φ : Φ) : Injective (L.flagLabel φ) :=
  L.lab_injective φ

variable {L} [Fintype B.CellPoint] [DecidableEq B.CellPoint]

omit [Fintype B.CellPoint] in
theorem flagCells_subset_range (φ : Φ) :
    ↑(B.flagCells φ) ⊆ Set.range (B.cellPoint φ) := fun _ hp =>
  let ⟨k, hk⟩ := B.mem_flagCells.1 hp; ⟨k, hk⟩

/-- **One point from two flags with the cells.** -/
theorem flagPoint_shift (hc : B.HasUniqueCorners) {φ φ' : Φ} {y : B.CellPoint → ℝ}
    (hy : y ∈ weightsOn (B.flagCells φ)) (hy' : y ∈ weightsOn (B.flagCells φ')) (z : ℝ) :
    L.flagPoint φ' y (sideSign (!L.shift φ φ') z) = L.flagPoint φ y z :=
  stairPoint_congr (B.cellPoint_injective φ)
    (fun _ hv => ⟨BaseModel.exists_of_ne_zero hy hv, BaseModel.exists_of_ne_zero hy' hv⟩)
    (fun _ _ _ _ _ _ h h' hlt =>
      (B.cellPoint_eq_iff.1 h).1 ▸ (B.cellPoint_eq_iff.1 h').1 ▸ hlt)
    (B.cellPoint_injective φ') _ fun i j h _ l => by
      obtain ⟨rfl, e⟩ := B.cellPoint_eq_iff.1 h
      exact lab_eq_shift hc e l

/-- **A point determines weights and level, or is over special cells.** -/
theorem IsSeparatedPart.flagPoint_eq {Ml : List (List ℕ)} (hL : L.IsSeparatedPart Ml)
    {φ φ' : Φ} {y y' : B.CellPoint → ℝ} {z z' : ℝ} (hy : y ∈ weightsOn (B.flagCells φ))
    (hy' : y' ∈ weightsOn (B.flagCells φ')) (hz : |z| ≤ 1) (hz' : |z'| ≤ 1)
    (he : L.flagPoint φ y z = L.flagPoint φ' y' z') :
    y = y' ∧ z' = sideSign (!L.shift φ φ') z ∨
      (∀ p, y p ≠ 0 → L.IsSpecialCell Ml p) ∧ ∀ p, y' p ≠ 0 → L.IsSpecialCell Ml p := by
  by_cases hsep : ∀ i j l l', y (B.cellPoint φ i) ≠ 0 → y' (B.cellPoint φ' j) ≠ 0 →
      L.flagLabel φ (i, l) = L.flagLabel φ' (j, l') → B.cellPoint φ i = B.cellPoint φ' j
  · obtain rfl : y = y' := eq_of_stairPoint_eq (L.flagLabel_injective φ)
      (L.flagLabel_injective φ')
      (B.cellPoint_injective φ) (B.cellPoint_injective φ')
      (fun _ => BaseModel.exists_of_ne_zero hy) (fun _ => BaseModel.exists_of_ne_zero hy') hsep he
    refine .inl ⟨rfl, level_eq_of_stairPoint_eq (L.flagLabel_injective φ')
      (B.cellPoint_injective φ) (B.cellPoint_injective φ') hy' (flagCells_subset_range φ') hz hz'
      (fun _ hv => ⟨BaseModel.exists_of_ne_zero hy hv, BaseModel.exists_of_ne_zero hy' hv⟩)
      (fun _ _ _ _ _ _ h h' hlt =>
        (B.cellPoint_eq_iff.1 h).1 ▸ (B.cellPoint_eq_iff.1 h').1 ▸ hlt) _ ?_ he⟩
    intro i j h _ l
    obtain ⟨rfl, e⟩ := B.cellPoint_eq_iff.1 h
    exact lab_eq_shift hL.corners e l
  right
  push Not at hsep
  obtain ⟨i, j, l, l', hi, hj, hlab, hne⟩ := hsep
  obtain ⟨rfl, hc | ⟨rfl, hs, hs'⟩⟩ := hL.cell_eq_or hlab
  · exact absurd (B.cellPoint_eq_iff.2 ⟨rfl, hc⟩) hne
  -- every other cell with weight would tell the vertex
  have key : ∀ {ψ ψ' : Φ} {u u' : B.CellPoint → ℝ} {v v' : ℝ} {m m' : Level},
      u ∈ weightsOn (B.flagCells ψ) → L.flagPoint ψ u v = L.flagPoint ψ' u' v' →
      L.lab ψ 0 m = L.lab ψ' 0 m' → B.cellOf 0 ψ ≠ B.cellOf 0 ψ' →
      L.IsSpecial Ml 0 ψ → ∀ p, u p ≠ 0 → L.IsSpecialCell Ml p := by
    intro ψ ψ' u u' v v' m m' hu hp hm hc0 hsp p hp0
    obtain ⟨k, rfl⟩ := BaseModel.exists_of_ne_zero hu hp0
    by_cases hk : k = 0
    · subst hk
      exact isSpecialCell_cellPoint.2 hsp
    obtain ⟨t, ht⟩ := exists_stair_ne_zero (Z := u ∘ B.cellPoint ψ) hp0 v
    have h₁ := stairPoint_apply (L.flagLabel_injective ψ) (u ∘ B.cellPoint ψ) (k, t) (z := v)
    rw [show stairPoint (L.flagLabel ψ) (u ∘ B.cellPoint ψ) v =
      stairPoint (L.flagLabel ψ') (u' ∘ B.cellPoint ψ') v' from hp] at h₁
    obtain ⟨k', t', e, -, -⟩ := exists_of_stairPoint_ne_zero (h₁ ▸ ht)
    obtain ⟨rfl, hc | ⟨rfl, -, -⟩⟩ := hL.cell_eq_or e
    · exact absurd (hL.vertex_eq ψ ψ' k' m m' hk hm hc.symm) hc0
    · exact absurd rfl hk
  have hc0 : B.cellOf 0 φ ≠ B.cellOf 0 φ' := fun e => hne (B.cellPoint_eq_iff.2 ⟨rfl, e⟩)
  exact ⟨key hy he hlab hc0 hs, key hy' he.symm hlab.symm hc0.symm hs'⟩

end ProductLabels

namespace BaseModel

variable {Φ : Type} {B : FlagSurface Φ} [Fintype B.CellPoint] [DecidableEq B.CellPoint] {n : ℕ}
  {L : ProductLabels B n} {Ml : List (List ℕ)} {s K : ℕ}
  (M : BaseModel L (L.IsSpecialCell Ml) s K)

/-- The point of weights over a triangle and a level. -/
def triPoint (μ : M.tri) (u : M.Vertex → ℝ) (z : ℝ) : Fin n ⊕ M.Vertex × Level → ℝ :=
  stairPoint (M.triLabel μ) (u ∘ M.corner μ) z

/-- A point and its image over the model. -/
def IsImage (x : Fin n → ℝ) (x' : Fin n ⊕ M.Vertex × Level → ℝ) : Prop :=
  ∃ φ, ∃ μ : M.tri, ∃ y z, y ∈ M.reg φ μ ∧ |z| ≤ 1 ∧ x = L.flagPoint φ y z ∧
    x' = M.triPoint μ (M.map y) (sideSign (!M.side φ μ) z)

theorem exists_corner_of_ne_zero {μ : M.tri} {u : M.Vertex → ℝ} (hu : u ∈ weightsOn μ.1)
    {w : M.Vertex} (hw : u w ≠ 0) : w ∈ range (M.corner μ) :=
  M.range_corner μ ▸ by_contra fun h => hw (hu.2.2 w h)

theorem corner_lt {μ μ' : M.tri} {i i' j j' : Fin 3} (h : M.corner μ i = M.corner μ' j)
    (h' : M.corner μ i' = M.corner μ' j') (hlt : i < i') : j < j' := by
  refine (M.rank_corner_strictMono μ').lt_iff_lt.1 ?_
  rw [← h, ← h']
  exact M.rank_corner_strictMono μ hlt

/-- **One point from two triangles with the vertices.** -/
theorem triPoint_congr {μ μ' : M.tri} {u : M.Vertex → ℝ} (hu : u ∈ weightsOn μ.1)
    (hu' : u ∈ weightsOn μ'.1) (ε : Bool)
    (hε : ∀ w, u w ≠ 0 → M.endBit μ'.1 w = (M.endBit μ.1 w ^^ ε)) (z : ℝ) :
    M.triPoint μ' u (sideSign (!ε) z) = M.triPoint μ u z :=
  stairPoint_congr (M.corner_injective μ)
    (fun _ hv => ⟨M.exists_corner_of_ne_zero hu hv, M.exists_corner_of_ne_zero hu' hv⟩)
    (fun _ _ _ _ _ _ h h' => M.corner_lt h h') (M.corner_injective μ') ε fun i j h hi l => by
      simp only [triLabel, flipLevel_flipLevel, ← h, hε _ hi]

variable {M} (hL : L.IsSeparatedPart Ml) (hM : M.HasLoneVertices)

include hL in
/-- **Over special cells the image has the same labels.** -/
theorem triPoint_eq_push {φ : Φ} {μ : M.tri} {y : B.CellPoint → ℝ} (hy : y ∈ M.reg φ μ)
    (hsp : ∀ p, y p ≠ 0 → L.IsSpecialCell Ml p) (z : ℝ) :
    M.triPoint μ (M.map y) (sideSign (!M.side φ μ) z) =
      pushWeights Sum.inl (L.flagPoint φ y z) := by
  classical
  obtain ⟨hyf, hym⟩ := M.reg_subset φ μ y hy
  set σ := Finset.univ.filter fun p => y p ≠ 0
  have hσ : σ ⊆ B.flagCells φ := fun p hp =>
    by_contra fun h => (Finset.mem_filter.1 hp).2 (hyf.2.2 p h)
  have hyσ : y ∈ weightsOn σ := ⟨hyf.1, hyf.2.1, fun p hp => by simpa [σ] using hp⟩
  obtain ⟨hplace, hsurj⟩ := M.map_place hσ (fun p hp => hsp p (Finset.mem_filter.1 hp).2) hyσ
  let c : Fin 3 → M.Vertex ⊕ Fin 3 := fun i =>
    if y (B.cellPoint φ i) ≠ 0 then .inl (M.place (B.cellPoint φ i)) else .inr i
  let U : M.Vertex ⊕ Fin 3 → ℝ := Sum.elim (M.map y) fun _ => 0
  have hUc : U ∘ c = y ∘ B.cellPoint φ := funext fun i => by
    by_cases h : y (B.cellPoint φ i) = 0
    · simp [U, c, h]
    · simpa [U, c, h] using hplace _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hc : Injective c := fun i i' e => by
    simp only [c] at e
    split_ifs at e with h h'
    · exact B.cellPoint_injective φ (M.place_injOn (hsp _ h) (hsp _ h') (Sum.inl.inj e))
    · exact Sum.inr.inj e
  have key := stairPoint_congr (lam := Sum.inl ∘ L.flagLabel φ) (lam' := M.triLabel μ) (Y := U)
    (z := z) hc (c' := Sum.inl ∘ M.corner μ) ?_ ?_ (Sum.inl_injective.comp (M.corner_injective μ))
    (M.side φ μ) ?_
  · rw [hUc, show U ∘ Sum.inl ∘ M.corner μ = M.map y ∘ M.corner μ from rfl] at key
    rw [ProductLabels.flagPoint, pushWeights_stairPoint]
    exact key
  · rintro (w | i) hv
    · obtain ⟨p, -, hp, rfl⟩ := hsurj w hv
      obtain ⟨k, rfl⟩ := exists_of_ne_zero hyf hp
      obtain ⟨j, hj⟩ := M.exists_corner_of_ne_zero hym hv
      exact ⟨⟨k, by simp [c, hp]⟩, ⟨j, congrArg Sum.inl hj⟩⟩
    · exact absurd rfl hv
  · intro i i' j j' hi hi' hj hj' hlt
    have hi₀ : y (B.cellPoint φ i) ≠ 0 := by rwa [← comp_apply (f := y), ← hUc]
    have hi₁ : y (B.cellPoint φ i') ≠ 0 := by rwa [← comp_apply (f := y), ← hUc]
    have hs := ProductLabels.isSpecialCell_cellPoint.1 (hsp _ hi₁)
    have h2 := hL.special_ne φ i' hs
    obtain rfl : i = 0 := by omega
    simp only [c, if_pos hi₀, if_pos hi₁, comp_apply] at hj hj'
    refine (M.rank_corner_strictMono μ).lt_iff_lt.1 ?_
    rw [← Sum.inl.inj hj, ← Sum.inl.inj hj']
    refine M.rank_lt (ProductLabels.isSpecialCell_cellPoint.1 (hsp _ hi₀)) fun ψ hψ e => ?_
    have := congrArg Sigma.fst
      (M.place_injOn (ProductLabels.isSpecialCell_cellPoint.2 hψ) (hsp _ hi₁) e)
    exact hlt.ne this
  · intro i j hij hi l
    have hi₀ : y (B.cellPoint φ i) ≠ 0 := by rwa [← comp_apply (f := y), ← hUc]
    simp only [c, if_pos hi₀, comp_apply] at hij
    rw [triLabel, ← Sum.inl.inj hij]
    exact M.endLabel_place hL μ.2 hy hsp hi₀ l

include hL hM in
/-- **A point over the model determines the weights, or they are at special vertices.** -/
theorem triPoint_eq {μ μ' : M.tri} {u u' : M.Vertex → ℝ} {z z' : ℝ} (hu : u ∈ weightsOn μ.1)
    (hu' : u' ∈ weightsOn μ'.1) (he : M.triPoint μ u z = M.triPoint μ' u' z') :
    u = u' ∨ ∃ φ ψ, L.IsSpecial Ml 0 φ ∧ L.IsSpecial Ml 0 ψ ∧
      (∀ w, u w ≠ 0 → w = M.place (B.cellPoint φ 0)) ∧
      ∀ w, u' w ≠ 0 → w = M.place (B.cellPoint ψ 0) := by
  by_cases hsep : ∀ i j l l', u (M.corner μ i) ≠ 0 → u' (M.corner μ' j) ≠ 0 →
      M.triLabel μ (i, l) = M.triLabel μ' (j, l') → M.corner μ i = M.corner μ' j
  · exact .inl (eq_of_stairPoint_eq (M.triLabel_injective hL hM μ)
      (M.triLabel_injective hL hM μ') (M.corner_injective μ) (M.corner_injective μ')
      (fun _ => M.exists_corner_of_ne_zero hu) (fun _ => M.exists_corner_of_ne_zero hu') hsep he)
  right
  push Not at hsep
  obtain ⟨i, j, l, l', hi, hj, hlab, hne⟩ := hsep
  rcases M.endLabel_inj hL hlab with ⟨e, -⟩ | ⟨-, φ, ψ, m, m', hφ, hψ, hm, hw, hw'⟩
  · exact absurd e hne
  -- another vertex with weight would be in both triangles
  have key : ∀ {ν ν' : M.tri} {v v' : M.Vertex → ℝ} {a a' : ℝ} {φ ψ : Φ} {m m' : Level},
      v ∈ weightsOn ν.1 → v' ∈ weightsOn ν'.1 → M.triPoint ν v a = M.triPoint ν' v' a' →
      L.IsSpecial Ml 0 φ → L.IsSpecial Ml 0 ψ → L.lab φ 0 m = L.lab ψ 0 m' →
      M.place (B.cellPoint φ 0) ∈ ν.1 → M.place (B.cellPoint ψ 0) ∈ ν'.1 →
      M.place (B.cellPoint φ 0) ≠ M.place (B.cellPoint ψ 0) →
      ∀ w, v w ≠ 0 → w = M.place (B.cellPoint φ 0) := by
    intro ν ν' v v' a a' φ ψ m m' hv hv' hp hφ hψ hm hφν hψν hne w hw
    obtain ⟨k, rfl⟩ := M.exists_corner_of_ne_zero hv hw
    obtain ⟨t, ht⟩ := exists_stair_ne_zero (Z := v ∘ M.corner ν) hw a
    have h₁ := stairPoint_apply (M.triLabel_injective hL hM ν) (v ∘ M.corner ν) (k, t) (z := a)
    rw [show stairPoint (M.triLabel ν) (v ∘ M.corner ν) a =
      stairPoint (M.triLabel ν') (v' ∘ M.corner ν') a' from hp] at h₁
    obtain ⟨k', t', e, -, -⟩ := exists_of_stairPoint_ne_zero (h₁ ▸ ht)
    have hkν : M.corner ν k ∈ ν.1 := (M.exists_corner ν k).choose_spec.1
    rcases M.endLabel_inj hL e with ⟨e', -⟩ | ⟨-, χ, χ', -, -, -, hχ', -, -, hw₂⟩
    · refine absurd ?_ hne
      have hk' : M.corner ν k ∈ ν'.1 := e' ▸ (M.exists_corner ν' k').choose_spec.1
      rw [B.cellPoint_eq_iff.2 ⟨rfl, M.eq_of_lab ν.1 ν.2 ν'.1 ν'.2 φ ψ m m' hm
        (ProductLabels.isSpecialCell_cellPoint.2 hφ) (ProductLabels.isSpecialCell_cellPoint.2 hψ)
        hφν hψν ⟨_, Finset.mem_inter.2 ⟨hkν, hk'⟩⟩⟩]
    · rw [← hw₂, B.cellPoint_eq_iff.2 ⟨rfl, hM ν.1 ν.2 χ' φ hχ' hφ (hw₂ ▸ hkν) hφν⟩]
  have hφμ : M.place (B.cellPoint φ 0) ∈ μ.1 := hw ▸ (M.exists_corner μ i).choose_spec.1
  have hψμ : M.place (B.cellPoint ψ 0) ∈ μ'.1 := hw' ▸ (M.exists_corner μ' j).choose_spec.1
  have hpne : M.place (B.cellPoint φ 0) ≠ M.place (B.cellPoint ψ 0) := hw ▸ hw' ▸ hne
  exact ⟨φ, ψ, hφ, hψ, key hu hu' he hφ hψ hm hφμ hψμ hpne,
    key hu' hu he.symm hψ hφ hm.symm hψμ hφμ hpne.symm⟩

include hL in
/-- **A point has one image.** -/
theorem IsImage.unique {x : Fin n → ℝ} {a b : Fin n ⊕ M.Vertex × Level → ℝ}
    (ha : M.IsImage x a) (hb : M.IsImage x b) : a = b := by
  obtain ⟨φ, μ, y, z, hy, hz, rfl, rfl⟩ := ha
  obtain ⟨φ', μ', y', z', hy', hz', he, rfl⟩ := hb
  obtain ⟨hyf, hym⟩ := M.reg_subset φ μ y hy
  obtain ⟨hyf', hym'⟩ := M.reg_subset φ' μ' y' hy'
  rcases hL.flagPoint_eq hyf hyf' hz hz' he with ⟨rfl, rfl⟩ | ⟨hsp, hsp'⟩
  · rw [← M.triPoint_congr hym hym' (M.side φ μ ^^ L.shift φ φ' ^^ M.side φ' μ') (fun w hw => ?_),
      sideSign_sideSign, sideSign_sideSign]
    · congr 3
      cases M.side φ μ <;> cases L.shift φ φ' <;> cases M.side φ' μ' <;> rfl
    · rw [M.endBit_eq hL μ.2 μ'.2 hy hy' hw]
      cases M.side φ μ <;> cases M.endBit μ.1 w <;> simp
  · rw [triPoint_eq_push hL hy hsp, triPoint_eq_push hL hy' hsp', he]

include hL hM in
/-- **An image is of one point.** -/
theorem IsImage.unique_source {x x' : Fin n → ℝ} {a : Fin n ⊕ M.Vertex × Level → ℝ}
    (ha : M.IsImage x a) (hb : M.IsImage x' a) : x = x' := by
  classical
  obtain ⟨φ, μ, y, z, hy, hz, rfl, rfl⟩ := ha
  obtain ⟨φ', μ', y', z', hy', hz', rfl, he⟩ := hb
  obtain ⟨hyf, hym⟩ := M.reg_subset φ μ y hy
  obtain ⟨hyf', hym'⟩ := M.reg_subset φ' μ' y' hy'
  rcases triPoint_eq hL hM hym hym' he with e | ⟨ψ, ψ', hψ, hψ', hu, hu'⟩
  · obtain rfl := M.bijOn.injOn (mem_space_of_flag hyf) (mem_space_of_flag hyf') e
    have hbit : ∀ w, M.map y w ≠ 0 → M.endBit μ'.1 w =
        (M.endBit μ.1 w ^^ (M.side φ μ ^^ L.shift φ φ' ^^ M.side φ' μ')) := fun w hw => by
      rw [M.endBit_eq hL μ.2 μ'.2 hy hy' hw]
      cases M.side φ μ <;> cases M.endBit μ.1 w <;> simp
    have hlev := level_eq_of_stairPoint_eq (M.triLabel_injective hL hM μ')
      (M.corner_injective μ) (M.corner_injective μ') hym' (M.range_corner μ').ge
      (by rwa [abs_sideSign]) (by rwa [abs_sideSign])
      (fun _ hv => ⟨M.exists_corner_of_ne_zero hym hv, M.exists_corner_of_ne_zero hym' hv⟩)
      (fun _ _ _ _ _ _ h h' => M.corner_lt h h')
      (M.side φ μ ^^ L.shift φ φ' ^^ M.side φ' μ') (fun i j h hi l => by
        simp only [triLabel, flipLevel_flipLevel, ← h, hbit _ hi]) he
    have : z' = sideSign (!L.shift φ φ') z := by
      have := congrArg (sideSign (!M.side φ' μ')) hlev
      rw [sideSign_sideSign, sideSign_sideSign, sideSign_sideSign] at this
      revert this
      cases M.side φ μ <;> cases L.shift φ φ' <;> cases M.side φ' μ' <;> simp [sideSign]
    rw [this, ProductLabels.flagPoint_shift hL.corners hyf hyf']
  · have single : ∀ {χ χ₀ : Φ} {ν : M.tri} {v : B.CellPoint → ℝ}, v ∈ M.reg χ ν →
        L.IsSpecial Ml 0 χ₀ → (∀ w, M.map v w ≠ 0 → w = M.place (B.cellPoint χ₀ 0)) →
        ∀ p, v p ≠ 0 → L.IsSpecialCell Ml p := by
      intro χ χ₀ ν v hv hχ h p hp
      obtain ⟨hvf, hvm⟩ := M.reg_subset χ ν v hv
      have hmap : M.map v = M.map (Pi.single (B.cellPoint χ₀ 0) 1) := by
        rw [M.map_single hχ]
        funext w
        by_cases hw : w = M.place (B.cellPoint χ₀ 0)
        · subst hw
          rw [Pi.single_eq_same, ← hvm.2.1, Finset.sum_eq_single _
            (fun w _ hw => by_contra fun g => hw (h w g)) (by simp)]
        · rw [Pi.single_eq_of_ne hw]
          exact by_contra fun g => hw (h w g)
      have := M.bijOn.injOn (mem_space_of_flag hvf) (mem_space_of_flag
        (single_mem_weightsOn (B.mem_flagCells.2 ⟨0, rfl⟩))) hmap
      rw [this] at hp
      obtain rfl : p = B.cellPoint χ₀ 0 := by_contra fun g => hp (Pi.single_eq_of_ne g _)
      exact ProductLabels.isSpecialCell_cellPoint.2 hχ
    rw [triPoint_eq_push hL hy (single hy hψ hu),
      triPoint_eq_push hL hy' (single hy' hψ' hu')] at he
    funext i
    have := congrFun he (Sum.inl i)
    rwa [pushWeights_apply_of_injective Sum.inl_injective,
      pushWeights_apply_of_injective Sum.inl_injective] at this

include hL in
/-- **Every point of the product has an image.** -/
theorem exists_isImage {φ : Φ} {y : B.CellPoint → ℝ} (hy : y ∈ weightsOn (B.flagCells φ)) {z : ℝ}
    (hz : |z| ≤ 1) : ∃ a, M.IsImage (L.flagPoint φ y z) a := by
  obtain ⟨φ', μ, hμ, hy'⟩ := M.exists_reg y (mem_space_of_flag hy)
  exact ⟨_, φ', ⟨μ, hμ⟩, y, sideSign (!L.shift φ φ') z, hy', (abs_sideSign _ _).trans_le hz,
    (ProductLabels.flagPoint_shift hL.corners hy (M.reg_subset _ _ _ hy').1 z).symm, rfl⟩

/-- Every point over the model is an image, of a point over the weights it comes from. -/
theorem exists_isImage_source (μ : M.tri) {u : M.Vertex → ℝ} (hu : u ∈ weightsOn μ.1) {z : ℝ}
    (hz : |z| ≤ 1) : ∃ φ, M.inv u ∈ M.reg φ μ.1 ∧
      M.IsImage (L.flagPoint φ (M.inv u) (sideSign (!M.side φ μ) z)) (M.triPoint μ u z) := by
  obtain ⟨φ, hφ⟩ := M.exists_reg_inv μ.1 μ.2 u hu
  refine ⟨φ, hφ, φ, μ, M.inv u, sideSign (!M.side φ μ) z, hφ, (abs_sideSign _ _).trans_le hz,
    rfl, ?_⟩
  rw [M.invOn.2 (mem_biUnion μ.2 hu), sideSign_sideSign, Bool.xor_self]
  rfl

end BaseModel

end LowDimensionalTopology.Tower.Bundle

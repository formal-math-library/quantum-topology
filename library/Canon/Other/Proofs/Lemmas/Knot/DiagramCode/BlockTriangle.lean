import Canon.Other.Proofs.Lemmas.Knot.BlockBigon

/-!
# Sliding a block of triangles

Three bundles of parallels that cross pairwise round a triangle, one of them over at both of its
grids, can be slid over one another: on every parallel the two runs of crossings change places.
The slide is a conjugation of the edges by a permutation of the slots, and it keeps the bracket,
as it is made of single slides.
-/

namespace Canon.UnorientedDiagram

variable {D : UnorientedDiagram} {p q r : ℕ}

/-- The diagram whose edges are those of `D` carried along by a permutation of the slots. -/
def moveSlots (D : UnorientedDiagram) (σ : Equiv.Perm (Fin D.numCrossings × Fin 4)) :
    UnorientedDiagram where
  numCrossings := D.numCrossings
  numFreeCircles := D.numFreeCircles
  edge := σ.symm.trans (D.edge.trans σ)
  edge_edge x := by simp [D.edge_edge]
  edge_ne x h := D.edge_ne (σ.symm x) (σ.injective (h.trans (σ.apply_symm_apply x).symm))

theorem moveSlots_edge (σ : Equiv.Perm (Fin D.numCrossings × Fin 4))
    (x : Fin D.numCrossings × Fin 4) : (D.moveSlots σ).edge (σ x) = σ (D.edge x) :=
  congrArg (fun y => σ (D.edge y)) (σ.symm_apply_apply x)

theorem moveSlots_edge_of_eq {σ : Equiv.Perm (Fin D.numCrossings × Fin 4)}
    {x y x' y' : Fin D.numCrossings × Fin 4} (h : D.edge x = y) (hx : σ x = x') (hy : σ y = y') :
    (D.moveSlots σ).edge x' = y' := by
  rw [← hx, moveSlots_edge, h, hy]

theorem moveSlots_one : D.moveSlots 1 = D :=
  rfl

/-- The slide on one side of the parallels of a bundle that cross the grid `K` and then the grid
`K'`: the runs in the two grids change places, each keeping its order. The slots `u` in `K` and
`v` in `K'` face the same way along the bundle. -/
structure SideMoves {α : Type*} (σ : α × Fin 4 → α × Fin 4) (K : Fin p → Fin q → α) (u : Fin 4)
    (K' : Fin q → Fin r → α) (v : Fin 4) : Prop where
  /-- A crossing in the first grid whose place is taken by the second. -/
  fst_snd : ∀ (i : Fin p) (o : Fin q) (z : Fin r), (i : ℕ) + z + 1 = p →
    σ (K i o, u) = (K' o z, v)
  /-- A crossing in the first grid whose place stays in the first run. -/
  fst_fst : ∀ (i i' : Fin p) (o : Fin q), (i : ℕ) + r = i' → σ (K i o, u) = (K i' o, u)
  /-- A crossing in the second grid whose place stays in the second run. -/
  snd_snd : ∀ (o : Fin q) (z z' : Fin r), p + (z : ℕ) = z' → σ (K' o z, v) = (K' o z', v)
  /-- A crossing in the second grid whose place is taken by the first. -/
  snd_fst : ∀ (i : Fin p) (o : Fin q) (z : Fin r), (i : ℕ) + z + 1 = r →
    σ (K' o z, v) = (K i o, u)

/-- Both sides of the parallels that lead on from the corner `K` to the corner `K'` slide. -/
def IsSideSlide {α : Type*} (σ : α × Fin 4 → α × Fin 4) (K : Fin p → Fin q → α) (f : Fin 4)
    (K' : Fin q → Fin r → α) (f' : Fin 4) : Prop :=
  SideMoves σ K (f + 3) K' f' ∧ SideMoves σ K (f + 1) K' (f' + 2)

namespace SideMoves

variable {α : Type*} {σ σ₁ σ₂ : Equiv.Perm (α × Fin 4)} {u v : Fin 4}

/-- Two slides that split the middle bundle make one. -/
theorem trans_mid {q₁ q₂ : ℕ} {K : Fin p → Fin (q₁ + q₂) → α} {K' : Fin (q₁ + q₂) → Fin r → α}
    (h₁ : SideMoves σ₁ (fun i o => K i (Fin.castAdd q₂ o)) u (fun o => K' (Fin.castAdd q₂ o)) v)
    (h₂ : SideMoves σ₂ (fun i o => K i (Fin.natAdd q₁ o)) u (fun o => K' (Fin.natAdd q₁ o)) v)
    (f₁ : ∀ (i : Fin p) (o : Fin q₂) s, σ₁ (K i (Fin.natAdd q₁ o), s) = (K i (Fin.natAdd q₁ o), s))
    (f₁' : ∀ (o : Fin q₂) (z : Fin r) s,
      σ₁ (K' (Fin.natAdd q₁ o) z, s) = (K' (Fin.natAdd q₁ o) z, s))
    (f₂ : ∀ (i : Fin p) (o : Fin q₁) s,
      σ₂ (K i (Fin.castAdd q₂ o), s) = (K i (Fin.castAdd q₂ o), s))
    (f₂' : ∀ (o : Fin q₁) (z : Fin r) s,
      σ₂ (K' (Fin.castAdd q₂ o) z, s) = (K' (Fin.castAdd q₂ o) z, s)) :
    SideMoves (σ₂ * σ₁) K u K' v := by
  constructor
  · intro i o z h
    induction o using Fin.addCases with
    | left o => rw [Equiv.Perm.mul_apply, h₁.fst_snd i o z h, f₂']
    | right o => rw [Equiv.Perm.mul_apply, f₁, h₂.fst_snd i o z h]
  · intro i i' o h
    induction o using Fin.addCases with
    | left o => rw [Equiv.Perm.mul_apply, h₁.fst_fst i i' o h, f₂]
    | right o => rw [Equiv.Perm.mul_apply, f₁, h₂.fst_fst i i' o h]
  · intro o z z' h
    induction o using Fin.addCases with
    | left o => rw [Equiv.Perm.mul_apply, h₁.snd_snd o z z' h, f₂']
    | right o => rw [Equiv.Perm.mul_apply, f₁', h₂.snd_snd o z z' h]
  · intro i o z h
    induction o using Fin.addCases with
    | left o => rw [Equiv.Perm.mul_apply, h₁.snd_fst i o z h, f₂]
    | right o => rw [Equiv.Perm.mul_apply, f₁', h₂.snd_fst i o z h]

/-- Two slides that split the first run make one: the inner part goes first. -/
theorem trans_fst {p₁ p₂ : ℕ} {K : Fin (p₁ + p₂) → Fin q → α} {K' : Fin q → Fin r → α}
    (h₁ : SideMoves σ₁ (fun i => K (Fin.castAdd p₂ i)) u K' v)
    (h₂ : SideMoves σ₂ (fun i => K (Fin.natAdd p₁ i)) u K' v)
    (f₁ : ∀ (i : Fin p₂) o s, σ₁ (K (Fin.natAdd p₁ i) o, s) = (K (Fin.natAdd p₁ i) o, s))
    (f₂ : ∀ (i : Fin p₁) o s, σ₂ (K (Fin.castAdd p₂ i) o, s) = (K (Fin.castAdd p₂ i) o, s)) :
    SideMoves (σ₂ * σ₁) K u K' v := by
  constructor
  · intro i o z h
    have hz := z.isLt
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.val_castAdd] at h
      rw [Equiv.Perm.mul_apply, h₁.fst_snd i o ⟨z - p₂, by omega⟩ (by simp; omega),
        h₂.snd_snd o _ z (by simp; omega)]
    | right i =>
      simp only [Fin.val_natAdd] at h
      rw [Equiv.Perm.mul_apply, f₁, h₂.fst_snd i o z (by omega)]
  · intro i i' o h
    induction i using Fin.addCases with
    | left i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.val_castAdd] at h
        rw [Equiv.Perm.mul_apply, h₁.fst_fst i i' o h, f₂]
      | right i' =>
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h
        have := i.isLt
        rw [Equiv.Perm.mul_apply, h₁.fst_snd i o ⟨p₁ - 1 - i, by omega⟩ (by simp; omega),
          h₂.snd_fst i' o _ (by simp; omega)]
    | right i =>
      induction i' using Fin.addCases with
      | left i' =>
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h
        omega
      | right i' =>
        simp only [Fin.val_natAdd] at h
        rw [Equiv.Perm.mul_apply, f₁, h₂.fst_fst i i' o (by omega)]
  · intro o z z' h
    have hz := z'.isLt
    rw [Equiv.Perm.mul_apply, h₁.snd_snd o z ⟨p₁ + z, by omega⟩ rfl,
      h₂.snd_snd o _ z' (by simp; omega)]
  · intro i o z h
    have hz := z.isLt
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.val_castAdd] at h
      rw [Equiv.Perm.mul_apply, h₁.snd_fst i o z h, f₂]
    | right i =>
      simp only [Fin.val_natAdd] at h
      rw [Equiv.Perm.mul_apply, h₁.snd_snd o z ⟨p₁ + z, by omega⟩ rfl,
        h₂.snd_fst i o _ (by simp; omega)]

/-- Two slides that split the second run make one: the inner part goes first. -/
theorem trans_snd {r₁ r₂ : ℕ} {K : Fin p → Fin q → α} {K' : Fin q → Fin (r₁ + r₂) → α}
    (h₁ : SideMoves σ₁ K u (fun o z => K' o (Fin.castAdd r₂ z)) v)
    (h₂ : SideMoves σ₂ K u (fun o z => K' o (Fin.natAdd r₁ z)) v)
    (f₁ : ∀ o (z : Fin r₂) s, σ₁ (K' o (Fin.natAdd r₁ z), s) = (K' o (Fin.natAdd r₁ z), s))
    (f₂ : ∀ o (z : Fin r₁) s, σ₂ (K' o (Fin.castAdd r₂ z), s) = (K' o (Fin.castAdd r₂ z), s)) :
    SideMoves (σ₂ * σ₁) K u K' v := by
  constructor
  · intro i o z h
    induction z using Fin.addCases with
    | left z =>
      simp only [Fin.val_castAdd] at h
      rw [Equiv.Perm.mul_apply, h₁.fst_snd i o z h, f₂]
    | right z =>
      simp only [Fin.val_natAdd] at h
      rw [Equiv.Perm.mul_apply, h₁.fst_fst i ⟨i + r₁, by omega⟩ o rfl,
        h₂.fst_snd _ o z (by simp; omega)]
  · intro i i' o h
    have hi := i'.isLt
    rw [Equiv.Perm.mul_apply, h₁.fst_fst i ⟨i + r₁, by omega⟩ o rfl,
      h₂.fst_fst _ i' o (by simp; omega)]
  · intro o z z' h
    induction z using Fin.addCases with
    | left z =>
      induction z' using Fin.addCases with
      | left z' =>
        simp only [Fin.val_castAdd] at h
        rw [Equiv.Perm.mul_apply, h₁.snd_snd o z z' h, f₂]
      | right z' =>
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h
        have := z.isLt
        rw [Equiv.Perm.mul_apply, h₁.snd_fst ⟨r₁ - 1 - z, by omega⟩ o z (by simp; omega),
          h₂.fst_snd _ o z' (by simp; omega)]
    | right z =>
      induction z' using Fin.addCases with
      | left z' =>
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h
        omega
      | right z' =>
        simp only [Fin.val_natAdd] at h
        rw [Equiv.Perm.mul_apply, f₁, h₂.snd_snd o z z' (by omega)]
  · intro i o z h
    have hi := i.isLt
    induction z using Fin.addCases with
    | left z =>
      simp only [Fin.val_castAdd] at h
      rw [Equiv.Perm.mul_apply, h₁.snd_fst ⟨i - r₂, by omega⟩ o z (by simp; omega),
        h₂.fst_fst _ i o (by simp; omega)]
    | right z =>
      simp only [Fin.val_natAdd] at h
      rw [Equiv.Perm.mul_apply, f₁, h₂.snd_fst i o z (by omega)]

end SideMoves

variable {K₁ : Fin p → Fin q → Fin D.numCrossings} {f₁ : Fin 4}
  {K₂ : Fin q → Fin r → Fin D.numCrossings} {f₂ : Fin 4}
  {K₃ : Fin r → Fin p → Fin D.numCrossings} {f₃ : Fin 4}

/-- Three corners in a cycle whose bundles lead on from each to the next, one bundle being over
at both its corners. -/
structure IsBlockTriangle (D : UnorientedDiagram) (K₁ : Fin p → Fin q → Fin D.numCrossings)
    (f₁ : Fin 4) (K₂ : Fin q → Fin r → Fin D.numCrossings) (f₂ : Fin 4)
    (K₃ : Fin r → Fin p → Fin D.numCrossings) (f₃ : Fin 4) : Prop where
  /-- The first corner. -/
  corner₁ : D.IsCorner K₁ f₁
  /-- The second corner. -/
  corner₂ : D.IsCorner K₂ f₂
  /-- The third corner. -/
  corner₃ : D.IsCorner K₃ f₃
  /-- The bundle from the first corner to the second. -/
  join₁₂ : D.CornersJoin K₁ f₁ K₂ f₂
  /-- The bundle from the second corner to the third. -/
  join₂₃ : D.CornersJoin K₂ f₂ K₃ f₃
  /-- The bundle from the third corner to the first. -/
  join₃₁ : D.CornersJoin K₃ f₃ K₁ f₁
  /-- The first two corners have no crossing in common. -/
  disjoint₁₂ : ∀ (i : Fin p) (o o' : Fin q) (z : Fin r), K₁ i o ≠ K₂ o' z
  /-- The last two corners have no crossing in common. -/
  disjoint₂₃ : ∀ (o : Fin q) (z z' : Fin r) (i : Fin p), K₂ o z ≠ K₃ z' i
  /-- The third and the first corner have no crossing in common. -/
  disjoint₃₁ : ∀ (z : Fin r) (i i' : Fin p) (o : Fin q), K₃ z i ≠ K₁ i' o
  /-- One bundle is over at both its corners. -/
  parity : ((f₁ + 1 : Fin 4) : ℕ) % 2 = 1 ∧ (f₂ : ℕ) % 2 = 1 ∨
    ((f₂ + 1 : Fin 4) : ℕ) % 2 = 1 ∧ (f₃ : ℕ) % 2 = 1 ∨
    ((f₃ + 1 : Fin 4) : ℕ) % 2 = 1 ∧ (f₁ : ℕ) % 2 = 1

/-- `σ` slides the three bundles of a block triangle and fixes all other crossings. -/
structure IsBlockSlide (σ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4)
    (K₁ : Fin p → Fin q → Fin D.numCrossings)
    (f₁ : Fin 4) (K₂ : Fin q → Fin r → Fin D.numCrossings) (f₂ : Fin 4)
    (K₃ : Fin r → Fin p → Fin D.numCrossings) (f₃ : Fin 4) : Prop where
  /-- The side from the first corner to the second. -/
  side₁₂ : IsSideSlide σ K₁ f₁ K₂ f₂
  /-- The side from the second corner to the third. -/
  side₂₃ : IsSideSlide σ K₂ f₂ K₃ f₃
  /-- The side from the third corner to the first. -/
  side₃₁ : IsSideSlide σ K₃ f₃ K₁ f₁
  /-- The crossings off the block stay. -/
  fixed : ∀ c, (∀ i o, K₁ i o ≠ c) → (∀ o z, K₂ o z ≠ c) → (∀ z i, K₃ z i ≠ c) →
    ∀ s, σ (c, s) = (c, s)

theorem IsBlockTriangle.rotate (h : D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃) :
    D.IsBlockTriangle K₂ f₂ K₃ f₃ K₁ f₁ where
  corner₁ := h.corner₂
  corner₂ := h.corner₃
  corner₃ := h.corner₁
  join₁₂ := h.join₂₃
  join₂₃ := h.join₃₁
  join₃₁ := h.join₁₂
  disjoint₁₂ := h.disjoint₂₃
  disjoint₂₃ := h.disjoint₃₁
  disjoint₃₁ := h.disjoint₁₂
  parity := by
    rcases h.parity with h | h | h
    exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]

theorem IsBlockSlide.rotate {σ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
    (h : IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃) : IsBlockSlide σ K₂ f₂ K₃ f₃ K₁ f₁ :=
  ⟨h.side₂₃, h.side₃₁, h.side₁₂, fun c h₂ h₃ h₁ => h.fixed c h₁ h₂ h₃⟩

section Slide

variable {σ : Equiv.Perm (Fin D.numCrossings × Fin 4)}

/-- After a slide the run in the second grid is still straight. -/
theorem IsSideSlide.edge_snd {K : Fin p → Fin q → Fin D.numCrossings}
    {K' : Fin q → Fin r → Fin D.numCrossings} {f f' : Fin 4} (hs : IsSideSlide σ K f K' f')
    (hK : D.IsCorner K f) (hK' : D.IsCorner K' f') (hj : D.CornersJoin K f K' f') (o : Fin q)
    (z z' : Fin r) (h : (z : ℕ) + 1 = z') :
    (D.moveSlots σ).edge (K' o z', f') = (K' o z, f' + 2) := by
  by_cases h1 : (z' : ℕ) < p
  · exact moveSlots_edge_of_eq (by
        rw [← hK.forth ⟨p - 1 - z', by omega⟩ ⟨p - 1 - z, by omega⟩ o (by simp; omega),
          D.edge_edge])
      (hs.1.fst_snd _ o z' (by simp; omega)) (hs.2.fst_snd _ o z (by simp; omega))
  by_cases h2 : (z : ℕ) < p
  · exact moveSlots_edge_of_eq (by
        rw [← hj ⟨0, by omega⟩ o ⟨0, by omega⟩ rfl rfl, D.edge_edge])
      (hs.1.snd_snd o _ z' (by simp; omega)) (hs.2.fst_snd _ o z (by simp; omega))
  · exact moveSlots_edge_of_eq (hK'.back o ⟨z - p, by omega⟩ ⟨z' - p, by omega⟩ (by simp; omega))
      (hs.1.snd_snd o _ z' (by simp; omega)) (hs.2.snd_snd o _ z (by simp; omega))

/-- After a slide the run in the first grid is still straight. -/
theorem IsSideSlide.edge_fst {K : Fin p → Fin q → Fin D.numCrossings}
    {K' : Fin q → Fin r → Fin D.numCrossings} {f f' : Fin 4} (hs : IsSideSlide σ K f K' f')
    (hK : D.IsCorner K f) (hK' : D.IsCorner K' f') (hj : D.CornersJoin K f K' f') (o : Fin q)
    (i i' : Fin p) (h : (i : ℕ) + 1 = i') :
    (D.moveSlots σ).edge (K i' o, f + 1) = (K i o, f + 3) := by
  by_cases h1 : (i' : ℕ) < r
  · exact moveSlots_edge_of_eq (by
        rw [← hK'.back o ⟨r - 1 - i', by omega⟩ ⟨r - 1 - i, by omega⟩ (by simp; omega),
          D.edge_edge])
      (hs.2.snd_fst i' o _ (by simp; omega)) (hs.1.snd_fst i o _ (by simp; omega))
  by_cases h2 : (i : ℕ) < r
  · exact moveSlots_edge_of_eq (hj ⟨i' - r, by omega⟩ o ⟨r - 1 - i, by omega⟩ (by simp; omega)
        (by simp; omega))
      (hs.2.fst_fst _ i' o (by simp; omega)) (hs.1.snd_fst i o _ (by simp; omega))
  · exact moveSlots_edge_of_eq (hK.forth ⟨i - r, by omega⟩ ⟨i' - r, by omega⟩ o (by simp; omega))
      (hs.2.fst_fst _ i' o (by simp; omega)) (hs.1.fst_fst _ i o (by simp; omega))

/-- After the slide the first corner is still a corner. -/
theorem IsBlockSlide.isCorner₁ (hσ : IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃)
    (h : D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃) : (D.moveSlots σ).IsCorner K₁ f₁ :=
  ⟨h.corner₁.injective,
    fun i o o' ho => hσ.side₃₁.edge_snd h.corner₃ h.corner₁ h.join₃₁ i o o' ho,
    fun i i' o hi => hσ.side₁₂.edge_fst h.corner₁ h.corner₂ h.join₁₂ o i i' hi⟩

end Slide

/-- The twelve ends at a triangle change places in pairs. -/
theorem triangleSlide_sides {a b c : Fin D.numCrossings} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (s t u : Fin 4) :
    let τ := D.triangleSlide a b c s t u
    (τ (a, s + 2) = (b, t) ∧ τ (b, t) = (a, s + 2) ∧ τ (a, s) = (b, t + 2) ∧
      τ (b, t + 2) = (a, s)) ∧
    (τ (b, t + 3) = (c, u) ∧ τ (c, u) = (b, t + 3) ∧ τ (b, t + 1) = (c, u + 2) ∧
      τ (c, u + 2) = (b, t + 1)) ∧
    (τ (c, u + 3) = (a, s + 3) ∧ τ (a, s + 3) = (c, u + 3) ∧ τ (c, u + 1) = (a, s + 1) ∧
      τ (a, s + 1) = (c, u + 1)) := by
  simp [triangleSlide, Equiv.Perm.mul_apply, Equiv.swap_apply_def, hab, hab.symm, hbc, hbc.symm,
    hca, hca.symm]

/-- Carrying the edges along by the slide of a triangle is a third move. -/
theorem IsTriangle.isReidemeisterThree_moveSlots {a b c : Fin D.numCrossings} {s t u : Fin 4}
    (h : D.IsTriangle a b c s t u) {τ : Equiv.Perm (Fin D.numCrossings × Fin 4)}
    (hτ : ∀ x, D.triangleSlide a b c s t u x = τ x) :
    D.IsReidemeisterThree (D.moveSlots τ) :=
  ⟨rfl, a, b, c, s, t, u, Equiv.refl (Fin D.numCrossings), h, fun x => by
    simp only [hτ]
    exact (moveSlots_edge τ x).symm⟩

/-- A single triangle slides by the third move. -/
theorem IsBlockTriangle.exists_slide_one {K₁ K₂ K₃ : Fin 1 → Fin 1 → Fin D.numCrossings}
    (h : D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃)
    (hpar : ((f₁ + 1 : Fin 4) : ℕ) % 2 = 1 ∧ (f₂ : ℕ) % 2 = 1) :
    ∃ σ : Equiv.Perm (Fin D.numCrossings × Fin 4), IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃ ∧
      (D.moveSlots σ).kauffmanBracket = D.kauffmanBracket := by
  set a := K₁ 0 0
  set b := K₂ 0 0
  set c := K₃ 0 0
  have hab : a ≠ b := h.disjoint₁₂ 0 0 0 0
  have hbc : b ≠ c := h.disjoint₂₃ 0 0 0 0
  have hca : c ≠ a := h.disjoint₃₁ 0 0 0 0
  have e12 : f₁ + 1 + 2 = f₁ + 3 := by rw [add_assoc]; rfl
  have e13 : f₁ + 1 + 3 = f₁ := by rw [add_assoc]; simp
  have e11 : f₁ + 1 + 1 = f₁ + 2 := by rw [add_assoc]; rfl
  obtain ⟨⟨g1, g2, g3, g4⟩, ⟨g5, g6, g7, g8⟩, g9, g10, g11, g12⟩ :=
    triangleSlide_sides (D := D) hab hbc hca (f₁ + 1) f₂ f₃
  rw [e12] at g1 g2
  rw [e13] at g9 g10
  rw [e11] at g11 g12
  have key : ∀ {K K' : Fin 1 → Fin 1 → Fin D.numCrossings} {u v : Fin 4}
      (τ : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4),
      τ (K 0 0, u) = (K' 0 0, v) → τ (K' 0 0, v) = (K 0 0, u) → SideMoves τ K u K' v := by
    intro K K' u v τ h1 h2
    refine ⟨fun i o z _ => ?_, fun i i' o hi => ?_, fun o z z' hz => ?_, fun i o z _ => ?_⟩
    · rwa [Subsingleton.elim i 0, Subsingleton.elim o 0, Subsingleton.elim z 0]
    · exfalso; omega
    · exfalso; omega
    · rwa [Subsingleton.elim i 0, Subsingleton.elim o 0, Subsingleton.elim z 0]
  refine ⟨D.triangleSlide a b c (f₁ + 1) f₂ f₃, ⟨⟨key _ g1 g2, key _ g3 g4⟩,
    ⟨key _ g5 g6, key _ g7 g8⟩, ⟨key _ g9 g10, key _ g11 g12⟩, fun d h₁ h₂ h₃ s => ?_⟩, ?_⟩
  · have hne : ∀ {x : Fin D.numCrossings} (r : Fin 4), x ≠ d → (d, s) ≠ (x, r) := fun r hx hh =>
      hx (congrArg Prod.fst hh).symm
    simp only [triangleSlide, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (hne _ (h₁ 0 0)) (hne _ (h₂ 0 0)),
      Equiv.swap_apply_of_ne_of_ne (hne _ (h₂ 0 0)) (hne _ (h₃ 0 0)),
      Equiv.swap_apply_of_ne_of_ne (hne _ (h₃ 0 0)) (hne _ (h₁ 0 0)), a, b, c]
  · have h31 : D.edge (c, f₃ + 1) = (a, f₁ + 1 + 3) := by
      rw [e13]; exact h.join₃₁ 0 0 0 rfl rfl
    exact (IsTriangle.isReidemeisterThree_moveSlots
      ⟨hab, hbc, hca, h.join₁₂ 0 0 0 rfl rfl, h.join₂₃ 0 0 0 rfl rfl, h31, hpar.1, hpar.2⟩
      fun _ => rfl).kauffmanBracket_eq.symm

/-- Slides of two parts of the bundle between the first two corners compose. -/
theorem IsBlockTriangle.exists_slide_add {q₁ q₂ : ℕ} (hq₁ : 0 < q₁)
    {K₁ : Fin p → Fin (q₁ + q₂) → Fin D.numCrossings}
    {K₂ : Fin (q₁ + q₂) → Fin r → Fin D.numCrossings}
    {K₃ : Fin r → Fin p → Fin D.numCrossings}
    (h : D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃)
    (ih₁ : ∀ {D : UnorientedDiagram} {K₁ : Fin p → Fin q₁ → Fin D.numCrossings}
      {K₂ : Fin q₁ → Fin r → Fin D.numCrossings} {K₃ : Fin r → Fin p → Fin D.numCrossings},
      D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃ →
      ∃ σ : Equiv.Perm (Fin D.numCrossings × Fin 4), IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃ ∧
        (D.moveSlots σ).kauffmanBracket = D.kauffmanBracket)
    (ih₂ : ∀ {D : UnorientedDiagram} {K₁ : Fin p → Fin q₂ → Fin D.numCrossings}
      {K₂ : Fin q₂ → Fin r → Fin D.numCrossings} {K₃ : Fin r → Fin p → Fin D.numCrossings},
      D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃ →
      ∃ σ : Equiv.Perm (Fin D.numCrossings × Fin 4), IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃ ∧
        (D.moveSlots σ).kauffmanBracket = D.kauffmanBracket) :
    ∃ σ : Equiv.Perm (Fin D.numCrossings × Fin 4), IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃ ∧
      (D.moveSlots σ).kauffmanBracket = D.kauffmanBracket := by
  let A₁ : Fin p → Fin q₁ → Fin D.numCrossings := fun i o => K₁ i (Fin.castAdd q₂ o)
  let A₂ : Fin q₁ → Fin r → Fin D.numCrossings := fun o => K₂ (Fin.castAdd q₂ o)
  let B₁ : Fin p → Fin q₂ → Fin D.numCrossings := fun i o => K₁ i (Fin.natAdd q₁ o)
  let B₂ : Fin q₂ → Fin r → Fin D.numCrossings := fun o => K₂ (Fin.natAdd q₁ o)
  have hA : D.IsBlockTriangle A₁ f₁ A₂ f₂ K₃ f₃ :=
    { corner₁ := ⟨fun i i' o o' hh => (h.corner₁.injective _ _ _ _ hh).imp_right
          (Fin.castAdd_injective _ _ ·),
        fun i o o' ho => h.corner₁.back i _ _ ho, fun i i' o hi => h.corner₁.forth i i' _ hi⟩
      corner₂ := ⟨fun o o' z z' hh => (h.corner₂.injective _ _ _ _ hh).imp_left
          (Fin.castAdd_injective _ _ ·),
        fun o z z' hz => h.corner₂.back _ z z' hz, fun o o' z ho => h.corner₂.forth _ _ z ho⟩
      corner₃ := h.corner₃
      join₁₂ := fun i o z hi hz => h.join₁₂ i _ z hi hz
      join₂₃ := fun o z i ho hi => h.join₂₃ _ z i ho hi
      join₃₁ := fun z i o hz ho => h.join₃₁ z i _ hz ho
      disjoint₁₂ := fun i o o' z => h.disjoint₁₂ i _ _ z
      disjoint₂₃ := fun o z z' i => h.disjoint₂₃ _ z z' i
      disjoint₃₁ := fun z i i' o => h.disjoint₃₁ z i i' _
      parity := h.parity }
  obtain ⟨σ₁, hσ₁, hb₁⟩ := ih₁ hA
  have hne : ∀ (o : Fin q₁) (o' : Fin q₂), Fin.castAdd q₂ o ≠ Fin.natAdd q₁ o' := fun o o' hh => by
    have := congrArg Fin.val hh
    simp at this; omega
  have fix₁ : ∀ i o s, σ₁ (B₁ i o, s) = (B₁ i o, s) := fun i o s => hσ₁.fixed _
    (fun i' o' hh => hne o' o (h.corner₁.injective _ _ _ _ hh).2)
    (fun o' z hh => h.disjoint₁₂ _ _ _ _ hh.symm) (fun z i' hh => h.disjoint₃₁ _ _ _ _ hh) s
  have fix₂ : ∀ o z s, σ₁ (B₂ o z, s) = (B₂ o z, s) := fun o z s => hσ₁.fixed _
    (fun i' o' hh => h.disjoint₁₂ _ _ _ _ hh)
    (fun o' z' hh => hne o' o (h.corner₂.injective _ _ _ _ hh).1)
    (fun z' i' hh => h.disjoint₂₃ _ _ _ _ hh.symm) s
  have hB : (D.moveSlots σ₁).IsBlockTriangle B₁ f₁ B₂ f₂ K₃ f₃ :=
    { corner₁ := ⟨fun i i' o o' hh => (h.corner₁.injective _ _ _ _ hh).imp_right
          (Fin.natAdd_injective _ _ ·),
        fun i o o' ho => moveSlots_edge_of_eq
          (h.corner₁.back i _ _ (by simp; omega)) (fix₁ _ _ _) (fix₁ _ _ _),
        fun i i' o hi => moveSlots_edge_of_eq
          (h.corner₁.forth i i' _ hi) (fix₁ _ _ _) (fix₁ _ _ _)⟩
      corner₂ := ⟨fun o o' z z' hh => (h.corner₂.injective _ _ _ _ hh).imp_left
          (Fin.natAdd_injective _ _ ·),
        fun o z z' hz => moveSlots_edge_of_eq
          (h.corner₂.back _ z z' hz) (fix₂ _ _ _) (fix₂ _ _ _),
        fun o o' z ho => moveSlots_edge_of_eq
          (h.corner₂.forth _ _ z (by simp; omega)) (fix₂ _ _ _) (fix₂ _ _ _)⟩
      corner₃ := hσ₁.rotate.rotate.isCorner₁ hA.rotate.rotate
      join₁₂ := fun i o z hi hz =>
        moveSlots_edge_of_eq (h.join₁₂ i _ z hi hz) (fix₁ _ _ _) (fix₂ _ _ _)
      join₂₃ := fun o z i ho hi => moveSlots_edge_of_eq
        (h.corner₂.forth (Fin.castAdd q₂ ⟨q₁ - 1, by omega⟩) _ z (by simp; omega))
        (fix₂ _ _ _) (hσ₁.side₂₃.1.fst_snd ⟨q₁ - 1, by omega⟩ z i (by simp; omega))
      join₃₁ := fun z i o hz ho => by
        have hh := moveSlots_edge_of_eq
          (h.corner₁.back i (Fin.castAdd q₂ ⟨q₁ - 1, by omega⟩) (Fin.natAdd q₁ o) (by simp; omega))
          (fix₁ i o f₁) (hσ₁.side₃₁.2.snd_fst z i ⟨q₁ - 1, by omega⟩ (by simp; omega))
        exact (congrArg (D.moveSlots σ₁).edge hh.symm).trans ((D.moveSlots σ₁).edge_edge _)
      disjoint₁₂ := fun i o o' z => h.disjoint₁₂ i _ _ z
      disjoint₂₃ := fun o z z' i => h.disjoint₂₃ _ z z' i
      disjoint₃₁ := fun z i i' o => h.disjoint₃₁ z i i' _
      parity := h.parity }
  obtain ⟨σ₂, hσ₂, hb₂⟩ : ∃ σ : Equiv.Perm (Fin D.numCrossings × Fin 4),
      IsBlockSlide (D := D) σ B₁ f₁ B₂ f₂ K₃ f₃ ∧
        ((D.moveSlots σ₁).moveSlots σ).kauffmanBracket = (D.moveSlots σ₁).kauffmanBracket := by
    obtain ⟨σ, hσ, hb⟩ := ih₂ hB
    exact ⟨σ, ⟨hσ.side₁₂, hσ.side₂₃, hσ.side₃₁, hσ.fixed⟩, hb⟩
  have fix₁' : ∀ i o s, σ₂ (A₁ i o, s) = (A₁ i o, s) := fun i o s => hσ₂.fixed _
    (fun i' o' hh => hne o o' (h.corner₁.injective _ _ _ _ hh).2.symm)
    (fun o' z hh => h.disjoint₁₂ _ _ _ _ hh.symm) (fun z i' hh => h.disjoint₃₁ _ _ _ _ hh) s
  have fix₂' : ∀ o z s, σ₂ (A₂ o z, s) = (A₂ o z, s) := fun o z s => hσ₂.fixed _
    (fun i' o' hh => h.disjoint₁₂ _ _ _ _ hh)
    (fun o' z' hh => hne o o' (h.corner₂.injective _ _ _ _ hh).1.symm)
    (fun z' i' hh => h.disjoint₂₃ _ _ _ _ hh.symm) s
  refine ⟨σ₂ * σ₁, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun c h₁ h₂ h₃ s => ?_⟩, ?_⟩
  · exact .trans_mid hσ₁.side₁₂.1 hσ₂.side₁₂.1 fix₁ fix₂ fix₁' fix₂'
  · exact .trans_mid hσ₁.side₁₂.2 hσ₂.side₁₂.2 fix₁ fix₂ fix₁' fix₂'
  · exact .trans_fst hσ₁.side₂₃.1 hσ₂.side₂₃.1 fix₂ fix₂'
  · exact .trans_fst hσ₁.side₂₃.2 hσ₂.side₂₃.2 fix₂ fix₂'
  · exact .trans_snd hσ₁.side₃₁.1 hσ₂.side₃₁.1 fix₁ fix₁'
  · exact .trans_snd hσ₁.side₃₁.2 hσ₂.side₃₁.2 fix₁ fix₁'
  · rw [Equiv.Perm.mul_apply, hσ₁.fixed c (fun i o => h₁ i _) (fun o z => h₂ _ z) h₃]
    exact hσ₂.fixed c (fun i o => h₁ i _) (fun o z => h₂ _ z) h₃ s
  · exact hb₂.trans hb₁

/-- A block triangle can be slid, and the slide keeps the bracket. -/
theorem IsBlockTriangle.exists_slide_of_eq :
    ∀ (N : ℕ) {D : UnorientedDiagram} {p q r : ℕ} {K₁ : Fin p → Fin q → Fin D.numCrossings}
      {f₁ : Fin 4} {K₂ : Fin q → Fin r → Fin D.numCrossings} {f₂ : Fin 4}
      {K₃ : Fin r → Fin p → Fin D.numCrossings} {f₃ : Fin 4}, p + q + r = N →
      D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃ →
      ∃ σ : Equiv.Perm (Fin D.numCrossings × Fin 4), IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃ ∧
        (D.moveSlots σ).kauffmanBracket = D.kauffmanBracket := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih => ?_
  have split : ∀ {D : UnorientedDiagram} {p q r : ℕ} {K₁ : Fin p → Fin q → Fin D.numCrossings}
      {f₁ : Fin 4} {K₂ : Fin q → Fin r → Fin D.numCrossings} {f₂ : Fin 4}
      {K₃ : Fin r → Fin p → Fin D.numCrossings} {f₃ : Fin 4}, p + q + r = N → 1 < q →
      D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃ →
      ∃ σ : Equiv.Perm (Fin D.numCrossings × Fin 4), IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃ ∧
        (D.moveSlots σ).kauffmanBracket = D.kauffmanBracket := by
    intro D p q r K₁ f₁ K₂ f₂ K₃ f₃ hN hq h
    obtain ⟨q', rfl⟩ : ∃ q', q = 1 + q' := ⟨q - 1, by omega⟩
    exact h.exists_slide_add Nat.one_pos (fun hh => ih (p + 1 + r) (by omega) rfl hh)
      (fun hh => ih (p + q' + r) (by omega) rfl hh)
  have zero : ∀ {D : UnorientedDiagram} {p q r : ℕ} {K₁ : Fin p → Fin q → Fin D.numCrossings}
      {f₁ : Fin 4} {K₂ : Fin q → Fin r → Fin D.numCrossings} {f₂ : Fin 4}
      {K₃ : Fin r → Fin p → Fin D.numCrossings} {f₃ : Fin 4}, p = 0 →
      IsBlockSlide (1 : Equiv.Perm (Fin D.numCrossings × Fin 4)) K₁ f₁ K₂ f₂ K₃ f₃ := by
    intro D p q r K₁ f₁ K₂ f₂ K₃ f₃ hp
    subst hp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun _ _ _ _ _ => rfl⟩ <;>
      refine ⟨fun i o z hh => ?_, fun i i' o hh => ?_, fun o z z' hh => ?_, fun i o z hh => ?_⟩
    all_goals first
      | exact i.elim0
      | exact o.elim0
      | exact z.elim0
      | (obtain rfl : i = i' := Fin.ext (by omega); rfl)
      | (obtain rfl : z = z' := Fin.ext (by omega); rfl)
  intro D p q r K₁ f₁ K₂ f₂ K₃ f₃ hN h
  by_cases hp0 : p = 0
  · exact ⟨1, zero hp0, by rw [moveSlots_one]⟩
  by_cases hq0 : q = 0
  · exact ⟨1, (zero hq0).rotate.rotate, by rw [moveSlots_one]⟩
  by_cases hr0 : r = 0
  · exact ⟨1, (zero hr0).rotate, by rw [moveSlots_one]⟩
  by_cases hq : 1 < q
  · exact split hN hq h
  by_cases hr : 1 < r
  · obtain ⟨σ, hσ, hb⟩ := split (by omega) hr h.rotate
    exact ⟨σ, hσ.rotate.rotate, hb⟩
  by_cases hp : 1 < p
  · obtain ⟨σ, hσ, hb⟩ := split (by omega) hp h.rotate.rotate
    exact ⟨σ, hσ.rotate, hb⟩
  obtain rfl : p = 1 := by omega
  obtain rfl : q = 1 := by omega
  obtain rfl : r = 1 := by omega
  rcases h.parity with hpar | hpar | hpar
  · exact h.exists_slide_one hpar
  · obtain ⟨σ, hσ, hb⟩ := h.rotate.exists_slide_one hpar
    exact ⟨σ, hσ.rotate.rotate, hb⟩
  · obtain ⟨σ, hσ, hb⟩ := h.rotate.rotate.exists_slide_one hpar
    exact ⟨σ, hσ.rotate, hb⟩

/-- A block triangle can be slid, and the slide keeps the bracket. -/
theorem IsBlockTriangle.exists_slide (h : D.IsBlockTriangle K₁ f₁ K₂ f₂ K₃ f₃) :
    ∃ σ : Equiv.Perm (Fin D.numCrossings × Fin 4), IsBlockSlide σ K₁ f₁ K₂ f₂ K₃ f₃ ∧
      (D.moveSlots σ).kauffmanBracket = D.kauffmanBracket :=
  IsBlockTriangle.exists_slide_of_eq (p + q + r) rfl h

end Canon.UnorientedDiagram

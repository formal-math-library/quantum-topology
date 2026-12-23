import Canon.Models.TangleStacking.StackingNearPlanes

open Set Topology Real
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle ChainWalk

variable {Lab : Type w}

variable (T₁ T₂ : RibbonTangle Lab) (h : T₁.target = T₂.source)

/-- The label of an annulus of the composite: that of the factor's annulus, or that of the bands
of its cycle. -/
def annLabel : AnnKind T₁ T₂ h → Lab
  | .inl (.inl a) => T₁.label (.inr a)
  | .inl (.inr a) => T₂.label (.inr a)
  | .inr c => pieceLabel T₁ T₂ (cycleRep T₁ T₂ h c).1

/-- The labels of the composite: of its bands, then of its annuli. -/
def stackLabelAll : Fin (stackBands T₁ T₂ h) ⊕ Fin (stackAnnuli T₁ T₂ h) → Lab :=
  Sum.elim (stackLabel T₁ T₂ h) fun j => annLabel T₁ T₂ h (annEquiv T₁ T₂ h j)

/-- The stacked tangle: `T₂` placed above `T₁`, the bands joined at the seam. -/
def stackTangle : RibbonTangle Lab where
  source := T₁.source
  target := T₂.target
  bands := stackBands T₁ T₂ h
  annuli := stackAnnuli T₁ T₂ h
  toFun := ⟨stackFun T₁ T₂ h, continuous_stackFun⟩
  isEmbedding := isEmbedding_stackFun
  smooth_band i := ⟨stackBandMap T₁ T₂ h i, (stackBand_smooth h i).1, fun _ _ => rfl,
    (stackBand_smooth h i).2⟩
  smooth_annulus j := annVal_smooth (annEquiv T₁ T₂ h j)
  label := stackLabelAll T₁ T₂ h
  slot := stackSlot T₁ T₂ h
  slot_spec i e := by
    cases e
    · rcases hk : stackSlot T₁ T₂ h (i, false) with k | k
      · obtain ⟨h1, h2⟩ := stackBand_slot_false_inl i hk
        exact ⟨h1, fun s => h2 s⟩
      · obtain ⟨h1, h2⟩ := stackBand_slot_false_inr i hk
        exact ⟨h1, fun s => h2 s⟩
    · rcases hk : stackSlot T₁ T₂ h (i, true) with k | k
      · obtain ⟨h1, h2⟩ := stackBand_slot_true_inl i hk
        exact ⟨h1, fun s => h2 s⟩
      · obtain ⟨h1, h2⟩ := stackBand_slot_true_inr i hk
        exact ⟨h1, fun s => h2 s⟩
  mem_Icc x := by
    rcases x with ⟨i, t, s⟩ | ⟨j, p⟩
    · exact stackBandMap_mem_Icc h i t s
    · exact Ioo_subset_Icc_self (annVal_mem_Ioo _ p)
  mem_Ioo x := by
    rcases x with ⟨i, t, s⟩ | ⟨j, p⟩
    · rcases stackBandMap_mem_Ioo i t s with hI | ht | ht
      · exact Or.inl hI
      · exact Or.inr ⟨i, false, s, by
          have : t = 0 := Subtype.ext ht
          rw [this]
          rfl⟩
      · exact Or.inr ⟨i, true, s, by
          have : t = 1 := Subtype.ext ht
          rw [this]
          rfl⟩
    · exact Or.inl (annVal_mem_Ioo _ p)
  straight := by
    obtain ⟨ε, hε, hεs, hrest⟩ := stackFun_near_planes T₁ T₂ h
    refine ⟨ε, hε, fun i e t s hte => ?_, hrest⟩
    have hb := stackBand_straight i e t s (lt_of_lt_of_le hte hεs)
    rcases hs : stackSlot T₁ T₂ h (i, e) with k | k
    · simp only [hs] at hb
      exact hb
    · simp only [hs] at hb
      exact hb

/-- The ends of the stacked tangle: the bottom of `T₁`, the top of `T₂`. -/
theorem stackTangle_source : (stackTangle T₁ T₂ h).source = T₁.source := rfl

/-- The ends of the stacked tangle: the bottom of `T₁`, the top of `T₂`. -/
theorem stackTangle_target : (stackTangle T₁ T₂ h).target = T₂.target := rfl

end TangleStacking

/-
Cutting gate surfaces along lines and points of lines.
-/
import Canon.Lemmas.StableMappingClass.EarleEells.FixLine
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Cutting gate surfaces

Removing a pair of gates cuts a gate surface along a line. Lengthening a pair of gates of a
separated gate surface by a small amount gives a larger surface, in which the complement of the
old end of the line is again a gate surface, with the new piece of the line as one more pair of
gates.

## Main definitions and results

* `StableMappingClass.EarleEells.GateData.erase`, `StableMappingClass.EarleEells.GateData.lengthen`,
  `StableMappingClass.EarleEells.GateData.split`.
* `StableMappingClass.EarleEells.GateData.compl_line_subset_range`,
  `StableMappingClass.EarleEells.GateData.compl_point_subset_range`.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.EarleEells.GateData

variable (D : GateData)

/-- The gate data without the pair of a gate. -/
@[implicit_reducible]
def erase (e : D.Gate) : GateData where
  Sheet := D.Sheet
  Gate := {g : D.Gate // g ≠ e ∧ g ≠ D.mate e}
  sheet g := D.sheet g.1
  lo g := D.lo g.1
  hi g := D.hi g.1
  mate g := ⟨D.mate g.1,
    fun h => g.2.2 ((D.mate_mate g.1).symm.trans (congrArg D.mate h)),
    fun h => g.2.1 ((D.mate_mate g.1).symm.trans ((congrArg D.mate h).trans (D.mate_mate e)))⟩
  lo_lt_hi g := D.lo_lt_hi g.1
  mate_mate g := Subtype.ext (D.mate_mate g.1)
  mate_ne g h := D.mate_ne g.1 (congrArg Subtype.val h)
  length_mate g := D.length_mate g.1
  disjoint g g' hs hne := D.disjoint g.1 g'.1 hs fun h => hne (Subtype.ext h)

/-- The inclusion of the cut surface. -/
def eraseHom (e : D.Gate) : Hom (D.erase e) D where
  onSheet := id
  onGate := Subtype.val
  sheet_onGate _ := rfl
  mate_onGate _ := rfl
  interval_subset _ := subset_rfl
  shift_onGate _ := rfl

/-- The cut surface covers the complement of the line. -/
theorem compl_line_subset_range (e : D.Gate) : (D.line e)ᶜ ⊆ range (D.eraseHom e).toFun := by
  intro p hp
  rcases D.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨g, x, hx, rfl⟩
  · exact ⟨(D.erase e).sheetPoint j z, (D.eraseHom e).toFun_sheetPoint hz⟩
  · refine ⟨(D.erase e).linePoint ⟨g, fun h => hp ⟨x, h ▸ hx, by rw [h]⟩, fun h => hp ?_⟩ x,
      (D.eraseHom e).toFun_linePoint hx⟩
    subst h
    refine ⟨D.shift e - x, ?_, ?_⟩
    · simpa [D.shift_mate, D.mate_mate] using D.shift_sub_mem hx
    · have := D.linePoint_mate hx
      rwa [D.mate_mate, D.shift_mate] at this

/-- A gap `δ` leaves the gates long and their neighbourhoods of radius `δ` disjoint. -/
structure HasGap (δ : ℝ) : Prop where
  /-- The gap is positive. -/
  pos : 0 < δ
  /-- The gap is shorter than the gates. -/
  lt_length : ∀ g, 2 * δ < D.hi g - D.lo g
  /-- Gates of one sheet stay disjoint. -/
  apart : ∀ g g', D.sheet g = D.sheet g' → g ≠ g' →
    D.hi g + 2 * δ < D.lo g' ∨ D.hi g' + 2 * δ < D.lo g

/-- Small numbers are gaps of finite separated gate data. -/
theorem eventually_hasGap [Finite D.Gate] (hD : D.IsSeparated) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), D.HasGap δ := by
  have key : ∀ c : ℝ, 0 < c → ∀ᶠ δ in 𝓝[>] (0 : ℝ), 2 * δ < c := fun c hc =>
    nhdsWithin_le_nhds (((continuous_const_mul (2 : ℝ)).tendsto 0).eventually
      (Iio_mem_nhds (by simpa using hc)))
  have h1 := eventually_all.2 fun g : D.Gate => key _ (sub_pos.2 (D.lo_lt_hi g))
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ g g', D.sheet g = D.sheet g' → g ≠ g' →
      D.hi g + 2 * δ < D.lo g' ∨ D.hi g' + 2 * δ < D.lo g := by
    refine eventually_all.2 fun g => eventually_all.2 fun g' => ?_
    by_cases h : D.sheet g = D.sheet g' ∧ g ≠ g'
    · rcases hD g g' h.1 h.2 with hlt | hlt
      · filter_upwards [key _ (sub_pos.2 hlt)] with δ hδ _ _
        exact Or.inl (by linarith)
      · filter_upwards [key _ (sub_pos.2 hlt)] with δ hδ _ _
        exact Or.inr (by linarith)
    · exact Eventually.of_forall fun δ h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [h1, h2, self_mem_nhdsWithin] with δ hl ha hp using ⟨hp, hl, ha⟩

variable {D} {δ : ℝ}

/-- Neighbourhoods of radius a gap of different gates of a sheet are disjoint. -/
theorem HasGap.disjoint_expanded (hδ : D.HasGap δ) {g g' : D.Gate} (hs : D.sheet g = D.sheet g')
    (hne : g ≠ g') :
    Disjoint (Ioo (D.lo g - δ) (D.hi g + δ)) (Ioo (D.lo g' - δ) (D.hi g' + δ)) := by
  refine disjoint_left.2 fun x h h' => ?_
  rcases hδ.apart g g' hs hne with hlt | hlt
  · linarith [h.2, h'.1]
  · linarith [h.1, h'.2]

open Classical in
/-- The gate data with the gate `e` lengthened on the right and its mate on the left. -/
@[implicit_reducible]
def lengthen (D : GateData) (e : D.Gate) {δ : ℝ} (hδ : D.HasGap δ) : GateData where
  Sheet := D.Sheet
  Gate := D.Gate
  sheet := D.sheet
  lo g := if g = D.mate e then D.lo g - δ else D.lo g
  hi g := if g = e then D.hi g + δ else D.hi g
  mate := D.mate
  lo_lt_hi g := by
    have h1 := D.lo_lt_hi g
    have h2 := hδ.pos
    split_ifs <;> linarith
  mate_mate := D.mate_mate
  mate_ne := D.mate_ne
  length_mate g := by
    have hl := D.length_mate g
    have hne := D.mate_ne e
    by_cases h1 : g = e
    · subst h1
      rw [if_pos rfl, if_neg (Ne.symm hne), if_neg hne, if_pos rfl]
      linarith
    by_cases h2 : g = D.mate e
    · subst h2
      rw [if_neg hne, if_pos rfl, D.mate_mate, if_pos rfl, if_neg (Ne.symm hne)]
      rw [D.mate_mate] at hl
      linarith
    have h3 : D.mate g ≠ e := fun h => h2 (by rw [← h, D.mate_mate])
    have h4 : D.mate g ≠ D.mate e := fun h => h1 (by rw [← D.mate_mate g, h, D.mate_mate])
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
    exact hl
  disjoint g g' hs hne := by
    have hp := hδ.pos
    refine (hδ.disjoint_expanded hs hne).mono ?_ ?_ <;>
      refine Ioo_subset_Ioo ?_ ?_ <;> split_ifs <;> linarith

/-- The lengthened gate data with the pair of `e` split at the old ends. -/
@[implicit_reducible]
def split (D : GateData) (e : D.Gate) {δ : ℝ} (hδ : D.HasGap δ) : GateData where
  Sheet := D.Sheet
  Gate := D.Gate ⊕ Bool
  sheet := Sum.elim D.sheet fun b => bif b then D.sheet e else D.sheet (D.mate e)
  lo := Sum.elim D.lo fun b => bif b then D.hi e else D.lo (D.mate e) - δ
  hi := Sum.elim D.hi fun b => bif b then D.hi e + δ else D.lo (D.mate e)
  mate := Sum.map D.mate not
  lo_lt_hi := by
    have := hδ.pos
    rintro (g | (_ | _))
    · exact D.lo_lt_hi g
    all_goals (simp; linarith)
  mate_mate := by rintro (g | b) <;> simp [D.mate_mate]
  mate_ne := by rintro (g | (_ | _)) <;> simp [D.mate_ne]
  length_mate := by
    rintro (g | (_ | _))
    · exact D.length_mate g
    all_goals simp
  disjoint := by
    have hp := hδ.pos
    have hle : D.sheet e = D.sheet (D.mate e) →
        Disjoint (Ioo (D.hi e) (D.hi e + δ)) (Ioo (D.lo (D.mate e) - δ) (D.lo (D.mate e))) :=
      fun hs => (hδ.disjoint_expanded hs (D.mate_ne e).symm).mono
        (Ioo_subset_Ioo (by linarith [D.lo_lt_hi e]) le_rfl)
        (Ioo_subset_Ioo le_rfl (by linarith [D.lo_lt_hi (D.mate e)]))
    have h1 : ∀ g, D.sheet g = D.sheet e →
        Disjoint (Ioo (D.lo g) (D.hi g)) (Ioo (D.hi e) (D.hi e + δ)) := by
      intro g hs
      rcases eq_or_ne g e with rfl | hne
      · exact disjoint_left.2 fun x h h' => by linarith [h.2, h'.1]
      · exact (hδ.disjoint_expanded hs hne).mono (Ioo_subset_Ioo (by linarith) (by linarith))
          (Ioo_subset_Ioo (by linarith [D.lo_lt_hi e]) le_rfl)
    have h2 : ∀ g, D.sheet g = D.sheet (D.mate e) →
        Disjoint (Ioo (D.lo g) (D.hi g)) (Ioo (D.lo (D.mate e) - δ) (D.lo (D.mate e))) := by
      intro g hs
      rcases eq_or_ne g (D.mate e) with rfl | hne
      · exact disjoint_left.2 fun x h h' => by linarith [h.1, h'.2]
      · exact (hδ.disjoint_expanded hs hne).mono (Ioo_subset_Ioo (by linarith) (by linarith))
          (Ioo_subset_Ioo le_rfl (by linarith [D.lo_lt_hi (D.mate e)]))
    rintro (g | (_ | _)) (g' | (_ | _)) hs hne
    · exact D.disjoint g g' hs fun h => hne (congrArg Sum.inl h)
    · exact h2 g hs
    · exact h1 g hs
    · exact (h2 g' hs.symm).symm
    · exact absurd rfl hne
    · exact (hle hs.symm).symm
    · exact (h1 g' hs.symm).symm
    · exact hle hs
    · exact absurd rfl hne

variable (e : D.Gate) (hδ : D.HasGap δ)

/-- The shift of the identifications is kept by lengthening. -/
theorem shift_lengthen (g : D.Gate) : (D.lengthen e hδ).shift g = D.shift g := by
  simp only [shift, lengthen]
  have hne := D.mate_ne e
  by_cases h1 : g = D.mate e
  · subst h1
    rw [if_pos rfl, D.mate_mate, if_pos rfl]
    ring
  have h3 : D.mate g ≠ e := fun h => h1 (by rw [← h, D.mate_mate])
  rw [if_neg h1, if_neg h3]

/-- The surface in the lengthened one. -/
def lengthenHom : Hom D (D.lengthen e hδ) where
  onSheet := id
  onGate := id
  sheet_onGate _ := rfl
  mate_onGate _ := rfl
  interval_subset g := by
    have hp := hδ.pos
    simp only [interval, lengthen, id]
    refine Ioo_subset_Ioo ?_ ?_ <;> split_ifs <;> linarith
  shift_onGate g := shift_lengthen e hδ g

/-- The surface in the split one. -/
def splitHom : Hom D (D.split e hδ) where
  onSheet := id
  onGate := Sum.inl
  sheet_onGate _ := rfl
  mate_onGate _ := rfl
  interval_subset _ := subset_rfl
  shift_onGate _ := rfl

/-- The split surface in the lengthened one. -/
def joinHom : Hom (D.split e hδ) (D.lengthen e hδ) where
  onSheet := id
  onGate := Sum.elim id fun b => bif b then e else D.mate e
  sheet_onGate := by rintro (g | (_ | _)) <;> rfl
  mate_onGate := by
    rintro (g | (_ | _))
    · rfl
    · exact D.mate_mate e
    · rfl
  interval_subset := by
    have hp := hδ.pos
    rintro (g | (_ | _))
    · exact (lengthenHom e hδ).interval_subset g
    · simp only [interval, lengthen, split, Sum.elim_inr, cond_false]
      rw [if_pos trivial, if_neg (D.mate_ne e)]
      exact Ioo_subset_Ioo le_rfl (D.lo_lt_hi _).le
    · simp only [interval, lengthen, split, Sum.elim_inr, cond_true]
      rw [if_pos trivial, if_neg (D.mate_ne e).symm]
      exact Ioo_subset_Ioo (D.lo_lt_hi _).le le_rfl
  shift_onGate := by
    rintro (g | (_ | _))
    · exact shift_lengthen e hδ g
    · change (D.lengthen e hδ).shift (D.mate e) = D.lo (D.mate e) - δ + (D.hi e + δ)
      rw [shift_lengthen, shift, D.mate_mate]
      ring
    · change (D.lengthen e hδ).shift e = D.hi e + D.lo (D.mate e)
      rw [shift_lengthen, shift]
      linarith [D.length_mate e]

/-- The inclusion of the surface in the lengthened one factors through the split one. -/
theorem joinHom_splitHom (p : D.Point) :
    (joinHom e hδ).toFun ((splitHom e hδ).toFun p) = (lengthenHom e hδ).toFun p := by
  rcases D.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨g, x, hx, rfl⟩
  · rw [(splitHom e hδ).toFun_sheetPoint hz, (joinHom e hδ).toFun_sheetPoint hz,
      (lengthenHom e hδ).toFun_sheetPoint hz]
    rfl
  · rw [(splitHom e hδ).toFun_linePoint hx, (lengthenHom e hδ).toFun_linePoint hx]
    exact (joinHom e hδ).toFun_linePoint hx

/-- The split surface covers the complement of the old end of the line. -/
theorem compl_point_subset_range :
    ({(D.lengthen e hδ).linePoint e (D.hi e)} : Set (D.lengthen e hδ).Point)ᶜ ⊆
      range (joinHom e hδ).toFun := by
  set L := D.lengthen e hδ
  intro p hp
  have hmain : ∀ x ∈ L.interval e, L.linePoint e x ≠ L.linePoint e (D.hi e) →
      L.linePoint e x ∈ range (joinHom e hδ).toFun := by
    intro x hx hne
    have hx' : x ∈ Ioo (D.lo e) (D.hi e + δ) := by
      have : L.interval e = Ioo (D.lo e) (D.hi e + δ) := by
        simp [L, lengthen, interval, (D.mate_ne e).symm]
      rwa [this] at hx
    rcases lt_or_gt_of_ne (fun h : x = D.hi e => hne (by rw [h])) with h | h
    · exact ⟨(D.split e hδ).linePoint (Sum.inl e) x, (joinHom e hδ).toFun_linePoint ⟨hx'.1, h⟩⟩
    · exact ⟨(D.split e hδ).linePoint (Sum.inr true) x, (joinHom e hδ).toFun_linePoint ⟨h, hx'.2⟩⟩
  rcases L.exists_rep p with ⟨j, z, hz, rfl⟩ | ⟨g, x, hx, rfl⟩
  · exact ⟨(D.split e hδ).sheetPoint j z, (joinHom e hδ).toFun_sheetPoint hz⟩
  by_cases h1 : g = e
  · rw [h1] at hx hp ⊢
    exact hmain x hx hp
  by_cases h2 : g = D.mate e
  · rw [h2] at hx hp ⊢
    rw [← L.linePoint_mate hx] at hp ⊢
    have h3 := L.shift_sub_mem hx
    rw [show L.mate (D.mate e) = e from D.mate_mate e] at hp h3 ⊢
    exact hmain _ h3 hp
  refine ⟨(D.split e hδ).linePoint (Sum.inl g) x, (joinHom e hδ).toFun_linePoint ?_⟩
  have : L.interval g = D.interval g := by simp [L, lengthen, interval, h1, h2]
  rwa [this] at hx

/-- Erasing keeps gate data separated. -/
theorem IsSeparated.erase (hD : D.IsSeparated) : (D.erase e).IsSeparated :=
  fun g g' hs hne => hD g.1 g'.1 hs fun h => hne (Subtype.ext h)

end StableMappingClass.EarleEells.GateData

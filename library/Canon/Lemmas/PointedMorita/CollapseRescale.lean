import Canon.Lemmas.PointedMorita.OpenCube
import Canon.Lemmas.PointedMorita.RestrictedCovers

/-!
# Collapse-and-rescale maps

Gwilliam and Scheimbauer take the source, the target and the composite of cells by push-forward
along piecewise linear maps of the unit interval, which collapse an interval to a point and rescale
the rest linearly.  We show that the restrictions of covers that forget the points between two
numbers are given by these maps, up to a rescaling.

## Main definitions

* `PointedMorita.collapseRescale`: the collapse-and-rescale maps.

## Main results

* `PointedMorita.exists_orderIso_restrictCollapse`: restrictions of covers are given by
  collapse-and-rescale maps.
-/

open FactorizationHomology Set

noncomputable section

namespace PointedMorita

/-- The *collapse-and-rescale map* for `b ≤ a`: it collapses the interval from `b` to `a` to a point
and rescales the rest of the unit interval linearly to the unit interval.

See more: gwilliam-scheimbauer-duals-adjoints p.14 -/
def collapseRescale (b a x : ℝ) : ℝ :=
  if x ≤ b then x / (1 - (a - b)) else if x ≤ a then b / (1 - (a - b))
    else (x - (a - b)) / (1 - (a - b))

variable {b a : ℝ}

theorem collapseRescale_eq (h : b ≤ a) (x : ℝ) :
    collapseRescale b a x = (min x b + max (x - a) 0) / (1 - (a - b)) := by
  unfold collapseRescale
  split_ifs with h₁ h₂
  · rw [min_eq_left h₁, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right (not_le.1 h₁).le, max_eq_right (by linarith), add_zero]
  · rw [min_eq_right (not_le.1 h₁).le, max_eq_left (by linarith)]
    ring_nf

/-- A collapse-and-rescale map identifies two points if and only if they lie in the interval that it
collapses. -/
theorem collapseRescale_eq_iff (h : b ≤ a) (h' : a - b < 1) {x x' : ℝ} (hx : x ≤ x') :
    collapseRescale b a x = collapseRescale b a x' ↔ x = x' ∨ b ≤ x ∧ x' ≤ a := by
  rw [collapseRescale_eq h, collapseRescale_eq h, div_left_inj' (by linarith)]
  constructor
  · intro e
    have h₁ : min x b ≤ min x' b := min_le_min_right _ hx
    have h₂ : max (x - a) 0 ≤ max (x' - a) 0 := max_le_max_right _ (by linarith)
    have h₃ : min x b = min x' b := by linarith
    have h₄ : max (x - a) 0 = max (x' - a) 0 := by linarith
    grind
  · rintro (rfl | ⟨h₁, h₂⟩)
    · rfl
    · rw [min_eq_right h₁, min_eq_right (h₁.trans hx), max_eq_right (by linarith),
        max_eq_right (by linarith)]

/-- A collapse-and-rescale map is a monotone surjection of the unit interval. -/
theorem exists_unit_collapseRescale (hb : 0 ≤ b) (h : b ≤ a) (ha : a ≤ 1) (h' : a - b < 1) :
    ∃ ρ : Icc (0 : ℝ) 1 →o Icc (0 : ℝ) 1, Function.Surjective ρ ∧
      ∀ x, (ρ x : ℝ) = collapseRescale b a x := by
  have hc : 0 < 1 - (a - b) := by linarith
  have hm : Monotone (collapseRescale b a) := fun x x' hx => by
    rw [collapseRescale_eq h, collapseRescale_eq h]
    gcongr
  have h₀ : collapseRescale b a 0 = 0 := by
    rw [collapseRescale_eq h, min_eq_left hb, max_eq_right (by linarith)]
    simp
  have h₁ : collapseRescale b a 1 = 1 := by
    rw [collapseRescale_eq h, min_eq_right (h.trans ha), max_eq_left (by linarith),
      div_eq_one_iff_eq hc.ne']
    ring
  refine ⟨⟨fun x => ⟨collapseRescale b a x, h₀.ge.trans (hm x.2.1),
    (hm x.2.2).trans_eq h₁⟩, fun _ _ hx => hm hx⟩, fun y => ?_, fun _ => rfl⟩
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc zero_le_one
    (f := fun x : ℝ => (min x b + max (x - a) 0) / (1 - (a - b))) (by fun_prop)
    (show (y : ℝ) ∈ Icc _ _ by
      simp only [← collapseRescale_eq h, h₀, h₁]
      exact y.2)
  exact ⟨⟨x, hx⟩, Subtype.ext ((collapseRescale_eq h x).trans hxy)⟩

/-- Monotone surjections that collapse the same intervals differ by a rescaling. -/
theorem exists_orderIso_comp_eq {A B B' : Type*} [LinearOrder A] [PartialOrder B] [PartialOrder B']
    {ρ : A →o B} {ρ' : A →o B'} (hρ : Function.Surjective ρ) (hρ' : Function.Surjective ρ')
    (h : ∀ x x', x ≤ x' → (ρ x = ρ x' ↔ ρ' x = ρ' x')) : ∃ τ : B ≃o B', ∀ x, τ (ρ x) = ρ' x := by
  obtain ⟨σ, hσ⟩ := exists_comp_eq hρ fun x x' hx => (h x x' hx).1
  obtain ⟨σ', hσ'⟩ := exists_comp_eq hρ' fun x x' hx => (h x x' hx).2
  have h₁ (x : A) : σ (ρ x) = ρ' x := congrArg (fun f : A →o B' => f x) hσ
  have h₂ (x : A) : σ' (ρ' x) = ρ x := congrArg (fun f : A →o B => f x) hσ'
  refine ⟨OrderIso.ofHomInv σ σ' (OrderHom.ext _ _ (funext fun y => ?_))
    (OrderHom.ext _ _ (funext fun y => ?_)), h₁⟩
  · obtain ⟨x, rfl⟩ := hρ' y
    exact (congrArg σ (h₂ x)).trans (h₁ x)
  · obtain ⟨x, rfl⟩ := hρ y
    exact (congrArg σ' (h₁ x)).trans (h₂ x)

variable {n m : ℕ} {R : ClosedCover n m} {K : Fin (n + 1 + m) → SimplexCategory} {α : K ⟶ R.index}
  {d : Fin n} {b a : EReal}

theorem restrictCollapse_eq_iff_of_gap
    (h : ∀ x, (∀ j, x ∉ Icc (R.left d ((α _).toOrderHom j)) (R.right d ((α _).toOrderHom j))) ↔
      x ∈ Ioo b a) {x x' : EReal} (hx : x ≤ x') :
    R.restrictCollapse α d x = R.restrictCollapse α d x' ↔ x = x' ∨ b ≤ x ∧ x' ≤ a := by
  rw [ClosedCover.restrictCollapse_eq_iff _ _ _ hx]
  rcases hx.eq_or_lt with rfl | hx
  · exact ⟨fun _ => .inl rfl, fun _ j => (min_le_left _ _).trans (le_max_left _ _)⟩
  · rw [or_iff_right hx.ne, ← Ioo_subset_Ioo_iff hx]
    constructor
    · intro h' y hy
      refine (h y).1 fun j hj => ?_
      rcases hj.1.lt_or_eq with hl | hl
      · exact ((max_lt hy.1 hl).trans_le (le_min hy.2.le hj.2)).not_ge (h' j)
      · exact ((max_le hy.1.le hl.le).trans_lt (lt_min hy.2 (hl.symm.trans_lt
          (R.left_lt_right d _)))).not_ge (h' j)
    · intro h' j
      by_contra hlt
      obtain ⟨y, h₁, h₂⟩ := exists_between (not_le.1 hlt)
      exact (h y).2 (h' ⟨(le_max_left _ _).trans_lt h₁, h₂.trans_le (min_le_left _ _)⟩) j
        ⟨((le_max_right _ _).trans_lt h₁).le, (h₂.trans_le (min_le_right _ _)).le⟩

/-- **The restrictions of covers are given by collapse-and-rescale maps.**  If the intervals that
are kept cover everything but the points between `b` and `a`, then the restriction of the cover is
given by the collapse-and-rescale map for `b` and `a`, up to a rescaling. -/
theorem exists_orderIso_restrictCollapse (hba : b ≤ a)
    (h : ∀ x, (∀ j, x ∉ Icc (R.left d ((α _).toOrderHom j)) (R.right d ((α _).toOrderHom j))) ↔
      x ∈ Ioo b a) :
    ∃ τ : EReal ≃o EReal, ∀ x, (unitLine (τ (R.restrictCollapse α d x)) : ℝ) =
      collapseRescale (unitLine b) (unitLine a) (unitLine x) := by
  have hle : (unitLine b : ℝ) ≤ unitLine a := unitLine.monotone hba
  have hlt : (unitLine a : ℝ) - unitLine b < 1 := by
    have ha := (unitLine a).2.2
    have hb := (unitLine b).2.1
    rcases (le_top (a := a)).lt_or_eq with ha' | rfl
    · linarith [lt_of_lt_of_eq (Subtype.coe_lt_coe.2 (unitLine.strictMono ha')) unitLine_top]
    rcases (bot_le (a := b)).lt_or_eq with hb' | rfl
    · linarith [lt_of_eq_of_lt unitLine_bot.symm (Subtype.coe_lt_coe.2 (unitLine.strictMono hb'))]
    obtain ⟨y, h₁, h₂⟩ := exists_between (R.left_lt_right d ((α _).toOrderHom 0))
    exact absurd ⟨h₁.le, h₂.le⟩ ((h y).2 ⟨bot_le.trans_lt h₁, h₂.trans_le le_top⟩ 0)
  obtain ⟨ρ, hρ, hρ'⟩ := exists_unit_collapseRescale (unitLine b).2.1 hle (unitLine a).2.2 hlt
  obtain ⟨τ, hτ⟩ := exists_orderIso_comp_eq (R.surjective_restrictCollapse α d)
    (ρ' := ρ.comp (OrderHomClass.toOrderHom unitLine)) (hρ.comp unitLine.surjective)
    fun x x' hx => by
      rw [restrictCollapse_eq_iff_of_gap h hx]
      refine Iff.trans ?_ (Subtype.coe_inj (a := ρ (unitLine x)) (b := ρ (unitLine x')))
      rw [hρ', hρ', collapseRescale_eq_iff hle hlt (unitLine.monotone hx), Subtype.coe_inj,
        unitLine.injective.eq_iff, Subtype.coe_le_coe, Subtype.coe_le_coe, unitLine.le_iff_le,
        unitLine.le_iff_le]
  exact ⟨τ.trans unitLine.symm, fun x => by
    rw [OrderIso.trans_apply, OrderIso.apply_symm_apply, hτ]
    exact hρ' _⟩

end PointedMorita

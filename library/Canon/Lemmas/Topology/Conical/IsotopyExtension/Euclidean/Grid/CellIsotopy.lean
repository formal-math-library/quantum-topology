/-
The isotopy left over near one cell, as a short isotopy of the normal coordinates.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Grid.Normal
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Grid.Remainder
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Locus.Glue

/-!
# The isotopy left over near one cell

When a flow is exact near the proper faces of a cell, the isotopy left over stands still near
the boundary of the cell.  Continued by the identity outside the cell it is a short isotopy for
the factor of the normal coordinates of the cell, trivial at the parameters at which the isotopy
stands still over the cell.

## Main definitions

* `Topology.CubicalGrid.centre a z`, `Topology.CubicalGrid.normalAxes z`.
* `Topology.CubicalGrid.normalWindow a z r`: the points with normal coordinates near those of
  the centre.

## Main results

* `Topology.EuclideanFactor.exists_cellIsotopy`.
-/

open Set Filter

noncomputable section

namespace Topology

open PartialFamily CubicalGrid EuclideanFactor

namespace CubicalGrid

variable {m : ℕ}

/-- The centre of a cell. -/
def centre (a : ℝ) (z : Fin m → ℤ) : Fin m → ℝ := fun i => a * z i

/-- The normal coordinate axes of a cell: those of the even entries. -/
def normalAxes (z : Fin m → ℤ) : Finset (Fin m) := Finset.univ.filter fun i => Even (z i)

theorem mem_normalAxes {z : Fin m → ℤ} {i : Fin m} : i ∈ normalAxes z ↔ Even (z i) := by
  simp [normalAxes]

/-- The points whose normal coordinates are `r`-near those of the centre. -/
def normalWindow (a : ℝ) (z : Fin m → ℤ) (r : ℝ) : Set (Fin m → ℝ) :=
  normalCoord (normalAxes z) ⁻¹' Metric.ball (normalCoord (normalAxes z) (centre a z)) r

theorem isOpen_normalWindow {a r : ℝ} (z : Fin m → ℤ) : IsOpen (normalWindow a z r) :=
  Metric.isOpen_ball.preimage (continuous_pi fun _ => continuous_apply _)

theorem abs_lt_of_mem_normalWindow {a r : ℝ} {z : Fin m → ℤ} {x : Fin m → ℝ}
    (hx : x ∈ normalWindow a z r) {i : Fin m} (hi : Even (z i)) : |x i - a * z i| < r := by
  obtain ⟨j, rfl⟩ := exists_orderEmbOfFin_eq (mem_normalAxes.2 hi)
  have h : dist (normalCoord (normalAxes z) x) (normalCoord (normalAxes z) (centre a z)) < r := hx
  have h' := (dist_le_pi_dist _ _ j).trans_lt h
  rwa [Real.dist_eq] at h'

theorem mem_box_of_mem_normalWindow {a r r' : ℝ} {z : Fin m → ℤ} {x : Fin m → ℝ}
    (hx : x ∈ normalWindow a z r') (hr : r' ≤ r)
    (ht : tangentDist (normalAxes z) (centre a z) x < a + r) : x ∈ box a z r := by
  intro i
  rcases Int.even_or_odd (z i) with hi | hi
  · rw [halfWidth_even hi, zero_add]
    exact (abs_lt_of_mem_normalWindow hx hi).trans_le hr
  · rw [halfWidth_odd hi]
    exact (abs_le_tangentDist (c := centre a z) x
      (fun h => Int.not_even_iff_odd.2 hi (mem_normalAxes.1 h))).trans_lt ht

end CubicalGrid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {Y : ConicallySmoothStratifiedSpace}

namespace EuclideanFactor

variable {m : ℕ}

/-- **The isotopy left over near a cell**: continued by the identity outside the cell it is short
for the normal coordinates, it is trivial where the isotopy is and it is the isotopy left over
near the cell. -/
theorem exists_cellIsotopy (P : EuclideanFactor (Fin m → ℝ) Y) {H Φ : PartialFamily (ℝ × E) Y}
    {U K : Set E} {B : Set (Fin m → ℝ)} {S : Set (Fin m → ℤ)} {W : Set Y.carrier}
    {z : Fin m → ℤ} {h h₁ ρ δ a r ε : ℝ} (hr : 0 < r) (hra : r ≤ a / 2)
    (hfaces : ∀ f, IsFace f z → f ≠ z → f ∈ S) (hzB : box a z (a / 2) ⊆ B) (hKU : K ⊆ U)
    (hs : P.IsShortIsotopy H U B ∅ h ρ δ) (hh₁ : h ≤ h₁)
    (hΦ : P.GridSolution H.clamp.mulTime Φ a B S (Icc (0 : ℝ) 1 ×ˢ K) W r ε)
    (hW : W ⊆ P.domain ∩ P.height ⁻¹' Iio h₁) (hε : 0 < ε) (hεr : ε ≤ r / 16) (hδ : 0 < δ)
    (hδr : δ ≤ r / 16) :
    ∃ G, (P.normalFactor (normalAxes z) (centre a z) (a - r / 2) h₁).IsShortIsotopy G (interior K)
        (Metric.ball (normalCoord (normalAxes z) (centre a z)) (r / 4)) ∅ 0 1 (δ + ε) ∧
      (∀ e, H.TrivialAt e ∨ P.IsStill H a B z e → G.TrivialAt e) ∧
      ∀ e ∈ interior K, ∀ y ∈ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2)),
        G.fn ((1, e), y) = (H.leftOver Φ).fn ((1, e), y) := by
  have ha : 0 < a := by linarith
  set R := H.leftOver Φ
  set dt := tangentDist (normalAxes z) (centre a z)
  set O₁ : Set ((ℝ × E) × Y.carrier) :=
    (univ ×ˢ interior K) ×ˢ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2))
  set O₂ : Set ((ℝ × E) × Y.carrier) :=
    (univ ×ˢ interior K) ×ˢ P.over (normalWindow a z (r / 4) ∩ {x | a - r / 2 < dt x})
  have hO₁ : IsOpen O₁ := (isOpen_univ.prod isOpen_interior).prod
    (isOpen_over ((isOpen_normalWindow z).inter (isOpen_box z)))
  have hO₂ : IsOpen O₂ := (isOpen_univ.prod isOpen_interior).prod
    (isOpen_over ((isOpen_normalWindow z).inter
      (isOpen_lt continuous_const continuous_tangentDist)))
  have hB₁ : ∀ {y}, y ∈ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2)) → y ∈ P.over B :=
    fun hy => over_mono (inter_subset_right.trans ((box_mono (by linarith)).trans hzB)) hy
  -- near the boundary of the cell the isotopy left over stands still
  have hstill : ∀ {τ : ℝ} {e y}, e ∈ interior K →
      y ∈ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2)) → a - r / 2 ≤ dt (P.coord y) →
        R.fn ((τ, e), y) = y := by
    intro τ e y he hy ht
    obtain ⟨i, hi, hti⟩ := exists_le_abs_of_le_tangentDist (by linarith) ht
    have hodd : Odd (z i) := Int.not_even_iff_odd.1 fun h => hi (mem_normalAxes.2 h)
    obtain ⟨f, hf, hfz, hyf⟩ := exists_face_of_le_abs (box_mono (by linarith) hy.2.2) hodd
      (show a - r < |P.coord y i - a * z i| from (by linarith : a - r < a - r / 2).trans_le hti)
    exact hΦ.leftOver_eq_self hs hKU (interior_subset he) (hfaces f hf hfz)
      ((hf.box_subset ha.le).trans hzB) (hB₁ hy) ⟨hy.1, hyf⟩
  -- the isotopy left over keeps the cell
  have hkeep : ∀ {τ : ℝ} {e y}, e ∈ interior K →
      y ∈ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2)) → dt (P.coord y) < a - r / 2 →
        R.fn ((τ, e), y) ∈ P.domain ∧
          ∀ i, Odd (z i) → |P.coord (R.fn ((τ, e), y)) i - a * z i| ≤ a := by
    intro τ e y he hy ht
    obtain ⟨hw, v, hv, hc⟩ := hΦ.leftOver_close hs (fun _ h => (hW h).1) (τ := τ)
      (hKU (interior_subset he)) (hB₁ hy)
    refine ⟨hw, fun i hi => (hc i).abs_le_of_odd ha hi ?_ hr hε.le⟩
    have h1 : |v i - P.coord y i| < δ :=
      lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist v _ i) hv
    have h2 : |P.coord y i - a * z i| < a - r / 2 :=
      (abs_le_tangentDist (c := centre a z) _
        fun h => Int.not_even_iff_odd.2 hi (mem_normalAxes.1 h)).trans_lt ht
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have key : ∀ p y y', (p, y) ∈ (R.restr hO₁).source →
      (p, y') ∈ ((PartialFamily.refl (ℝ × E) Y).restr hO₂).source →
        ((R.restr hO₁).fn (p, y) = ((PartialFamily.refl (ℝ × E) Y).restr hO₂).fn (p, y') ↔
          y = y') := by
    rintro ⟨τ, e⟩ y y' ⟨-, ⟨-, he⟩, hy⟩ ⟨-, ⟨-, -⟩, hy'⟩
    simp only [restr_fn, refl_fn]
    constructor
    · intro hRy
      rcases le_or_gt (a - r / 2) (dt (P.coord y)) with ht | ht
      · exact (hstill he hy ht).symm.trans hRy
      · obtain ⟨-, hw⟩ := hkeep (τ := τ) he hy ht
        have hy'₁ : y' ∈ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2)) := by
          refine ⟨hy'.1, hy'.2.1, fun i => ?_⟩
          rcases Int.even_or_odd (z i) with hi | hi
          · rw [halfWidth_even hi, zero_add]
            exact (abs_lt_of_mem_normalWindow hy'.2.1 hi).trans_le (by linarith)
          · rw [halfWidth_odd hi, ← hRy]
            exact (hw i hi).trans_lt (by linarith)
        exact R.eq_of_fn_eq (hs.mem_leftOver_source hΦ.isMove (hKU (interior_subset he))
          (hB₁ hy)).1 (hs.mem_leftOver_source hΦ.isMove (hKU (interior_subset he)) (hB₁ hy'₁)).1
          (hRy.trans (hstill he hy'₁ hy'.2.2.le).symm)
    · rintro rfl
      exact hstill he hy hy'.2.2.le
  let F : Bool → PartialFamily (ℝ × E) Y := fun b =>
    bif b then R.restr hO₁ else (PartialFamily.refl _ Y).restr hO₂
  obtain ⟨G, hGs, -, hG⟩ := exists_glue F (fun b => (F b).source) (fun b => (F b).open_source)
    (fun _ => subset_rfl)
    (by
      rintro (_ | _) (_ | _) w ⟨h1, h2⟩
      · rfl
      · exact ((key _ _ _ h2 h1).2 rfl).symm
      · exact (key _ _ _ h1 h2).2 rfl
      · rfl)
    (by
      rintro (_ | _) (_ | _) p y y' h1 h2 h
      · exact (F false).eq_of_fn_eq h1 h2 h
      · exact ((key _ _ _ h2 h1).1 h.symm).symm
      · exact (key _ _ _ h1 h2).1 h
      · exact (F true).eq_of_fn_eq h1 h2 h)
  have hGs : G.source = (F true).source ∪ (F false).source := by
    rw [hGs, union_eq_iUnion]
    exact iUnion_congr fun b => by cases b <;> rfl
  have hG₁ := hG true
  have hG₂ := hG false
  have hmem : ∀ {τ : ℝ} {e y}, e ∈ interior K →
      y ∈ P.over (normalWindow a z (r / 4)) →
      (y ∈ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2)) ∧ ((τ, e), y) ∈ G.source ∧
          G.fn ((τ, e), y) = R.fn ((τ, e), y)) ∨
        (a - r / 2 < dt (P.coord y) ∧ ((τ, e), y) ∈ G.source ∧ G.fn ((τ, e), y) = y) := by
    intro τ e y he hy
    by_cases ht : a - r / 2 < dt (P.coord y)
    · have h2 : ((τ, e), y) ∈ ((PartialFamily.refl (ℝ × E) Y).restr hO₂).source :=
        ⟨trivial, ⟨trivial, he⟩, hy.1, hy.2, ht⟩
      exact Or.inr ⟨ht, hGs ▸ Or.inr h2, hG₂ h2⟩
    · have hy₁ : y ∈ P.over (normalWindow a z (r / 4) ∩ box a z (r / 2)) :=
        ⟨hy.1, hy.2, mem_box_of_mem_normalWindow hy.2 (by linarith) (by
          push Not at ht
          linarith)⟩
      have h1 : ((τ, e), y) ∈ (R.restr hO₁).source :=
        ⟨(hs.mem_leftOver_source hΦ.isMove (hKU (interior_subset he)) (hB₁ hy₁)).1,
          ⟨trivial, he⟩, hy₁⟩
      exact Or.inl ⟨hy₁, hGs ▸ Or.inl h1, hG₁ h1⟩
  refine ⟨G, ⟨fun e y hy => ?_, fun τ _ e he y hy => ?_, fun τ _ e he y hy => ?_,
    fun τ _ e he y hy => ?_, fun τ _ e he y hy hle => ?_, fun _ hw => hw.elim⟩,
    fun e he τ y hy => ?_, fun e he y hy => ?_⟩
  · rw [hGs] at hy
    rcases hy with hy | hy
    · exact (hG₁ hy).trans (hΦ.leftOver_startsAtId hs.startsAtId e y hy.1)
    · exact hG₂ hy
  · rcases hmem (τ := τ) he (show y ∈ P.over _ from hy) with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> exact h
  · rcases hmem (τ := τ) he (show y ∈ P.over _ from hy) with ⟨hy₁, -, h⟩ | ⟨-, -, h⟩ <;>
      rw [h]
    · exact (hΦ.leftOver_close hs (fun _ h => (hW h).1) (hKU (interior_subset he)) (hB₁ hy₁)).1
    · exact hy.1
  · rcases hmem (τ := τ) he (show y ∈ P.over _ from hy) with ⟨hy₁, -, h⟩ | ⟨-, -, h⟩ <;>
      rw [h]
    · obtain ⟨-, v, hv, hc⟩ := hΦ.leftOver_close hs (fun _ h => (hW h).1) (τ := τ)
        (hKU (interior_subset he)) (hB₁ hy₁)
      refine (dist_pi_lt_iff (by linarith)).2 fun j => ?_
      set i := (normalAxes z).orderEmbOfFin rfl j
      have hi : Even (z i) := mem_normalAxes.1 (Finset.orderEmbOfFin_mem _ rfl j)
      have h1 : |v i - P.coord y i| < δ :=
        lt_of_le_of_lt (by rw [← Real.dist_eq]; exact dist_le_pi_dist v _ i) hv
      have h2 := abs_lt_of_mem_normalWindow hy₁.2.1 hi
      have h3 : |P.coord (R.fn ((τ, e), y)) i - v i| < ε := (hc i).lt_of_even ha hi (by
        rw [abs_lt] at h1 h2 ⊢
        constructor <;> linarith)
      show |P.coord (R.fn ((τ, e), y)) i - P.coord y i| < δ + ε
      rw [abs_lt] at h1 h3 ⊢
      constructor <;> linarith
    · simpa using add_pos hδ hε
  · rcases hmem (τ := τ) he (show y ∈ P.over _ from hy) with ⟨hy₁, -, h⟩ | ⟨-, -, h⟩
    · rw [h]
      rcases le_max_iff.1 (show (0 : ℝ) ≤ max (P.height y - h₁) (dt (P.coord y) - (a - r / 2))
        from hle) with h' | h'
      · exact hΦ.leftOver_eq_self_of_height hs (hKU (interior_subset he)) (hB₁ hy₁) (by linarith)
          fun hy' => not_le.2 (show P.height y < h₁ from (hW hy').2) (by linarith)
      · exact hstill he hy₁ (by linarith)
    · exact h
  · rw [hGs] at hy
    rcases hy with hy | hy
    · refine (hG₁ hy).trans ?_
      rcases he with he | he
      · exact hΦ.leftOver_trivialAt he τ y hy.1
      · exact hΦ.leftOver_eq_self_of_isStill hs hra (hKU (interior_subset hy.2.1.2)) he
          (hB₁ hy.2.2) ⟨hy.2.2.1, box_mono (by linarith) hy.2.2.2.2⟩
    · exact hG₂ hy
  · exact hG₁ ⟨(hs.mem_leftOver_source hΦ.isMove (hKU (interior_subset he)) (hB₁ hy)).1,
      ⟨trivial, he⟩, hy⟩

end EuclideanFactor

end Topology

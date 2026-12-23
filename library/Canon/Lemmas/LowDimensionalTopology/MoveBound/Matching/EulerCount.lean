/-
The Euler count of a surface given by chord systems.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Matching.Retract
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Euler count of a surface given by chord systems

Between two successive levels a polygon is a bigon when the two chords at a point join the same
points, and it has at least four chords otherwise.  The valence of a point is the number of its
polygons that are no bigons.  Counting points, chords and polygons, the sum over the interior
points of four less the valence is at least four times the Euler characteristic, less twice the
number of vertices, plus the valences of the vertices and a third of the corners of the polygons
with more than four chords.

## Main definitions

* `LowDimensionalTopology.Matching.Sheet.IsBigon`, `valence`, `vertexValence`, `IsSquareCorner`.

## Main results

* `LowDimensionalTopology.Matching.card_corners_add_le`: the count on two involutions.
* `LowDimensionalTopology.Matching.Sheet.four_mul_eulerChar`: points, chords and polygons.
* `LowDimensionalTopology.Matching.Sheet.euler_count`: the inequality on valences.
-/

namespace LowDimensionalTopology.Matching

open Equiv StateCircles FlagSurface NormalSurfaces.Knottedness Finset

section Involutions

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {a b : Perm Φ}

/-- **The count of corners on two involutions.** One of them keeps a mark and the other changes
it. The classes where they commute have four flags, the others at least eight, and more than
eight at a corner where the fourth power of their product moves the flag. -/
theorem card_corners_add_le (t : Φ → Bool) (ha : ∀ φ, a (a φ) = φ) (hb : ∀ φ, b (b φ) = φ)
    (haf : ∀ φ, a φ ≠ φ) (hta : ∀ φ, t (a φ) = t φ) (htb : ∀ φ, t (b φ) = !t φ)
    (big : Φ → Prop) [DecidablePred big]
    (hbig : ∀ φ, big φ → a (b (a (b (a (b (a (b φ))))))) ≠ φ) :
    3 * (univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ)).card +
        (univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ) ∧ big φ).card +
        12 * numCircles a b ≤ 3 * Fintype.card Φ := by
  classical
  let s := circleSetoid a b
  let cls : Φ → Quotient s := Quotient.mk s
  have hca : ∀ φ, cls (a φ) = cls φ := fun φ =>
    Quotient.sound (Setoid.symm' s (circleSetoid_left a b φ))
  have hcb : ∀ φ, cls (b φ) = cls φ := fun φ =>
    Quotient.sound (Setoid.symm' s (circleSetoid_right a b φ))
  have htne : ∀ {φ ψ}, t φ ≠ t ψ → φ ≠ ψ := fun h e => h (congrArg t e)
  -- commuting corners fill their classes
  have hcomm : ∀ φ ψ, cls φ = cls ψ → (a (b φ) = b (a φ) ↔ a (b ψ) = b (a ψ)) := by
    intro φ ψ h
    have hle : s ≤ Setoid.ker fun φ => decide (a (b φ) = b (a φ)) := by
      refine circleSetoid_le (fun φ => ?_) fun φ => ?_ <;>
        simp only [Setoid.ker_def, decide_eq_decide]
      · rw [ha]; constructor <;> intro e <;> rw [← e, ha]
      · rw [hb]; constructor <;> intro e <;> rw [e, hb]
    simpa [Setoid.ker_def] using hle (Quotient.exact h)
  have key : ∀ q : Quotient s,
      3 * ((univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ)).filter (cls · = q)).card +
        ((univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ) ∧ big φ).filter (cls · = q)).card +
        12 ≤ 3 * (univ.filter (cls · = q)).card := by
    intro q
    set T := univ.filter fun φ => cls φ = q ∧ t φ = true with hT
    have hTF : (univ.filter fun φ => cls φ = q ∧ t φ = false).card = T.card := by
      refine card_bij' (fun φ _ => b φ) (fun φ _ => b φ) ?_ ?_ ?_ ?_ <;>
        simp_all
    have hsplit : (univ.filter (cls · = q)).card = 2 * T.card := by
      have hu : univ.filter (cls · = q) =
          T ∪ univ.filter (fun φ => cls φ = q ∧ t φ = false) := by
        ext φ; cases h : t φ <;> simp [hT, h]
      rw [hu, card_union_of_disjoint (disjoint_left.2 fun φ h h' => by simp_all), hTF, two_mul]
    have heven : Even T.card := by
      refine Finset.even_card_of_involution T (fun φ => a φ) (fun φ hφ => ?_) (fun φ _ => ha φ)
        fun φ _ => haf φ
      simp only [hT, mem_filter, mem_univ, true_and] at hφ ⊢
      exact ⟨(hca φ).trans hφ.1, (hta φ).trans hφ.2⟩
    obtain ⟨φ, hφ⟩ : T.Nonempty := by
      obtain ⟨φ, rfl⟩ := Quotient.exists_rep q
      cases hφ : t φ
      · exact ⟨b φ, mem_filter.2 ⟨mem_univ _, hcb φ, by rw [htb, hφ]; rfl⟩⟩
      · exact ⟨φ, mem_filter.2 ⟨mem_univ _, rfl, hφ⟩⟩
    simp only [hT, mem_filter, mem_univ, true_and] at hφ
    have hTpos : 2 ≤ T.card := by
      have : 0 < T.card := card_pos.2 ⟨φ, by simp [hT, hφ]⟩
      obtain ⟨j, hj⟩ := heven
      omega
    by_cases hs : a (b φ) = b (a φ)
    · -- all corners of a commuting class commute
      have hz : ∀ p : Φ → Prop, ∀ [DecidablePred p], (∀ ψ, p ψ → a (b ψ) ≠ b (a ψ)) →
          ((univ.filter p).filter (cls · = q)).card = 0 := by
        intro p _ hp
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ψ hψ e => ?_)
        exact hp ψ (mem_filter.1 hψ).2 ((hcomm φ ψ (hφ.1.trans e.symm)).1 hs)
      rw [hz _ fun ψ h => h.2, hz _ fun ψ h => h.2.1, hsplit]
      omega
    · have hU : ((univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ)).filter (cls · = q)) = T := by
        ext ψ
        simp only [hT, mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨h.2, h.1.1⟩,
          fun h => ⟨⟨h.2, fun e => hs ((hcomm φ ψ (hφ.1.trans h.1.symm)).2 e)⟩, h.1⟩⟩
      have hW : ((univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ) ∧ big φ).filter
          (cls · = q)).card ≤ T.card := by
        rw [← hU]
        refine card_le_card fun ψ hψ => ?_
        simp only [mem_filter, mem_univ, true_and] at hψ ⊢
        exact ⟨⟨hψ.1.1, hψ.1.2.1⟩, hψ.2⟩
      -- the first four flags of a corner that does not commute
      have four : ∀ ψ ∈ T, ∃ f : Finset Φ, f ⊆ T ∧ f.card = 4 ∧
          f = {ψ, a ψ, b (a (b ψ)), a (b (a (b ψ)))} := by
        intro ψ hψ
        simp only [hT, mem_filter, mem_univ, true_and] at hψ
        have hne : a (b ψ) ≠ b (a ψ) := fun e => hs ((hcomm φ ψ (hφ.1.trans hψ.1.symm)).2 e)
        have h₁ : b (a (b ψ)) ≠ ψ := fun e => haf (b ψ) (b.injective (by rw [e, hb]))
        have h₂ : b (a (b ψ)) ≠ a ψ := fun e => hne (b.injective (by rw [e, hb]))
        have h₃ : a (b (a (b ψ))) ≠ ψ := fun e => h₂ (a.injective (by rw [e, ha]))
        have h₄ : a (b (a (b ψ))) ≠ a ψ := fun e => h₁ (a.injective e)
        refine ⟨_, ?_, ?_, rfl⟩
        · intro χ hχ
          simp only [mem_insert, mem_singleton] at hχ
          rcases hχ with rfl | rfl | rfl | rfl <;> simp [hT, hta, htb, hca, hcb, hψ]
        · rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
            <;> simp [(haf ψ).symm, h₁.symm, h₂.symm, h₃.symm, h₄.symm,
              (haf (b (a (b ψ)))).symm]
      have hφT : φ ∈ T := by simp [hT, hφ]
      obtain ⟨f, hf, hfc, -⟩ := four φ hφT
      have h4 : 4 ≤ T.card := hfc ▸ card_le_card hf
      rw [hU, hsplit]
      rcases h4.eq_or_lt with h4' | h4'
      · suffices hW0 : ((univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ) ∧ big φ).filter
            (cls · = q)).card = 0 by omega
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun ψ hψ e => ?_)
        simp only [mem_filter, mem_univ, true_and] at hψ
        have hψT : ψ ∈ T := by simp [hT, e, hψ.1]
        obtain ⟨g, hg, hgc, rfl⟩ := four ψ hψT
        have hgT := eq_of_subset_of_card_le hg (by omega)
        have hmem : b (a (b (a ψ))) ∈ T := by simp [hT, hta, htb, hca, hcb, e, hψ.1]
        rw [← hgT] at hmem
        simp only [mem_insert, mem_singleton] at hmem
        have e' : b (a (b (a ψ))) = a (b (a (b ψ))) := by
          rcases hmem with h | h | h | h
          · exact absurd (b.injective (by rw [h, hb]) : a (b (a ψ)) = b ψ) fun h' =>
              hψ.2.1 (by rw [← h', ha])
          · exact absurd (b.injective (by rw [h, hb]) : a (b (a ψ)) = b (a ψ)) (haf _)
          · exact absurd (b.injective (a.injective (b.injective h))) (haf ψ)
          · exact h
        refine hbig ψ hψ.2.2 ?_
        rw [← e', hb, ha, hb, ha]
      · obtain ⟨j, hj⟩ := heven
        omega
  have hsum : ∀ A : Finset Φ, A.card = ∑ q : Quotient s, (A.filter (cls · = q)).card :=
    fun A => card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have hcount : numCircles a b = Fintype.card (Quotient s) := Nat.card_eq_fintype_card
  rw [hcount, hsum (univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ)),
    hsum (univ.filter fun φ => t φ = true ∧ a (b φ) ≠ b (a φ) ∧ big φ), ← card_univ (α := Φ),
    hsum univ, show 12 * Fintype.card (Quotient s) = ∑ _q : Quotient s, 12 by simp [mul_comm],
    mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun q _ => key q

end Involutions

variable {n : ℕ} {R : Rim n}

namespace Sheet

variable (S : Sheet R)

/-- The two chords at a point on successive levels join the same points. -/
def IsBigon (k : ZMod n) (p : Point n) : Prop :=
  S.mate (k + 1) (next p) = next (S.mate k p)

instance (k : ZMod n) (p : Point n) : Decidable (S.IsBigon k p) :=
  inferInstanceAs (Decidable (_ = _))

/-- The polygon at a corner has at most four chords. -/
def IsSquareCorner (k : ZMod n) (p : Point n) : Prop :=
  let f := fun q => next.symm (S.mate (k + 1) (next q))
  S.mate k (f (S.mate k (f p))) = p

instance (k : ZMod n) (p : Point n) : Decidable (S.IsSquareCorner k p) :=
  inferInstanceAs (Decidable (_ = _))

variable [NeZero n]

/-- The number of polygons at an interior point that are no bigons. -/
def valence (x : Fin n × ℤ) : ℕ :=
  (univ.filter fun k => ¬ S.IsBigon k (.inl x)).card

/-- The number of polygons at a vertex that are no bigons. -/
def vertexValence (s : Fin n) : ℕ :=
  ((Finset.Ico (R.lo s) (R.hi s)).filter fun l : ℤ => ¬ S.IsBigon l (.inr (s, l))).card

/-- The corners of the polygons with more than four chords. -/
def manySidedCorners : Finset (ZMod n × Point n) :=
  (univ : Finset (ZMod n)).biUnion fun k =>
    ((R.levelPts S.pts k).filter fun p =>
      R.Meets p true ∧ ¬ S.IsBigon k p ∧ ¬ S.IsSquareCorner k p).image fun p => (k, p)

omit [NeZero n] in
/-- The change of end and side, on a corner seen from its level. -/
theorem changeEnd_changeSide_val (x : R.Flag S.pts) (hx : x.1.2.2 = true) :
    (S.changeEnd (R.changeSide S.pts x)).1 =
      (x.1.1 + 1, S.mate (x.1.1 + 1) (next x.1.2.1), false) := by
  obtain ⟨⟨k, p, b⟩, hp⟩ := x
  obtain rfl : b = true := hx
  rfl

omit [NeZero n] in
/-- Bigons are the corners at which the changes of end and side commute. -/
theorem comm_iff_isBigon (x : R.Flag S.pts) (hx : x.1.2.2 = true) :
    S.changeEnd (R.changeSide S.pts x) = R.changeSide S.pts (S.changeEnd x) ↔
      S.IsBigon x.1.1 x.1.2.1 := by
  rw [← Subtype.coe_inj, S.changeEnd_changeSide_val x hx, Rim.changeSide_val, changeEnd_val, hx]
  simp [Rim.stepFlag, IsBigon]

omit [NeZero n] in
/-- Squares are the corners that the fourth power of the two changes fixes. -/
theorem pow_four_iff_isSquareCorner (x : R.Flag S.pts) (hx : x.1.2.2 = true) :
    S.changeEnd (R.changeSide S.pts (S.changeEnd (R.changeSide S.pts
      (S.changeEnd (R.changeSide S.pts (S.changeEnd (R.changeSide S.pts x))))))) = x ↔
      S.IsSquareCorner x.1.1 x.1.2.1 := by
  obtain ⟨⟨k, p, b⟩, hp⟩ := x
  obtain rfl : b = true := hx
  rw [← Subtype.coe_inj]
  simp [changeEnd_val, Rim.changeSide_val, Rim.stepFlag, IsSquareCorner]

omit [NeZero n] in
/-- The flags in the boundary are two for each vertex. -/
theorem card_boundary_flags :
    Nat.card {u : R.Flag S.pts // R.changePolygon S.pts u = u} = 2 * n := by
  classical
  let f : Fin n × Bool → {u : R.Flag S.pts // R.changePolygon S.pts u = u} := fun x =>
    match x with
    | (s, true) => ⟨⟨((R.lo s : ZMod n), R.startPt s, true), S.startPt_mem_iff.2 rfl,
        R.not_isEnd_of_isStart ⟨s, rfl⟩⟩, (R.changePolygon_eq_self_iff _ _).2 (by
          simp [Rim.Meets, Rim.startPt])⟩
    | (s, false) => ⟨⟨((R.hi s : ZMod n), R.endPt s, false), S.endPt_mem_iff.2 rfl, by
        simp [Rim.Meets, Rim.endPt, (R.lo_lt_hi s).ne']⟩, (R.changePolygon_eq_self_iff _ _).2 (by
          simp [Rim.Meets, Rim.endPt])⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨s, _ | _⟩ ⟨t, _ | _⟩ h <;>
        simp [f, Subtype.ext_iff, Rim.startPt, Rim.endPt] at h <;> simp [h]
    · rintro ⟨⟨⟨k, p, b⟩, hp, hb⟩, hu⟩
      rw [R.changePolygon_eq_self_iff] at hu
      cases b
      · obtain ⟨s, rfl⟩ : R.IsEnd p := by simpa [Rim.Meets] using hu
        obtain rfl := S.endPt_mem_iff.1 hp
        exact ⟨(s, false), rfl⟩
      · obtain ⟨s, rfl⟩ : R.IsStart p := by simpa [Rim.Meets] using hu
        obtain rfl := S.startPt_mem_iff.1 hp
        exact ⟨(s, true), rfl⟩
  rw [← Nat.card_eq_of_bijective f hf]
  simp [mul_comm]

/-- **Points, chords and polygons.** -/
theorem four_mul_eulerChar :
    4 * eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) +
        Nat.card (R.Flag S.pts) =
      4 * S.pts.card + 2 * n + 4 * numCircles S.changeEnd (R.changeSide S.pts) := by
  classical
  have h := S.isBorderedSurface
  have h₁ := numCircles_double_add (a := S.changeEnd) h.invol₂ h.invol₀ h.ne₀
  have h₂ := h.isFlagSurface_double.card_eq_four_mul
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at h₂
  rw [S.card_boundary_flags] at h₁
  rw [eulerChar, S.numCircles_points, weight]
  push_cast
  omega

/-- The corners that are no bigons, counted at their points. -/
theorem card_corners [Fintype (R.Flag S.pts)] :
    (univ.filter fun u : R.Flag S.pts => u.1.2.2 = true ∧
        S.changeEnd (R.changeSide S.pts u) ≠ R.changeSide S.pts (S.changeEnd u)).card =
      ∑ x ∈ S.pts, S.valence x + ∑ s, S.vertexValence s := by
  classical
  let A : Finset ((Fin n × ℤ) × ZMod n ⊕ Fin n × ℤ) :=
    ((S.pts ×ˢ univ).filter fun w => ¬ S.IsBigon w.2 (.inl w.1)).disjSum
      (univ.biUnion fun s : Fin n => ((Finset.Ico (R.lo s) (R.hi s)).filter fun l : ℤ =>
        ¬ S.IsBigon l (.inr (s, l))).image fun l => (s, l))
  have hA : A.card = ∑ x ∈ S.pts, S.valence x + ∑ s, S.vertexValence s := by
    simp only [A, card_disjSum]
    congr 1
    · rw [card_filter, sum_product]
      exact sum_congr rfl fun x _ => (card_filter _ _).symm
    · rw [card_biUnion]
      · exact sum_congr rfl fun s _ => card_image_of_injective _ fun l l' h => (Prod.ext_iff.1 h).2
      · intro s _ t _ hst
        refine disjoint_left.2 fun w hw hw' => hst ?_
        simp only [mem_image] at hw hw'
        obtain ⟨l, -, rfl⟩ := hw
        obtain ⟨l', -, h⟩ := hw'
        exact (congrArg Prod.fst h).symm
  rw [← hA]
  refine card_bij' (fun u _ => match u.1.2.1 with
      | .inl x => .inl (x, u.1.1)
      | .inr x => .inr x)
    (fun w hw => match w, hw with
      | .inl w, hw => ⟨(w.2, .inl w.1, true), by simp [A] at hw; simp [hw.1, R.meets_inl]⟩
      | .inr w, hw => ⟨((w.2 : ZMod n), .inr w, true), by
          obtain ⟨s, l⟩ := w
          simp [A] at hw
          simp [Rim.Meets]; omega⟩) ?_ ?_ ?_ ?_
  · rintro ⟨⟨k, p, b⟩, hp⟩ hu
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨rfl, hu⟩ := hu
    rw [ne_eq, S.comm_iff_isBigon _ rfl] at hu
    rcases p with x | ⟨s, l⟩
    · simpa [A] using ⟨by simpa using hp.1, hu⟩
    · simp [Rim.Meets] at hp
      simp [A, hp.1.1, lt_of_le_of_ne hp.1.1.2 hp.2]
      rwa [hp.1.2]
  · rintro (w | ⟨s, l⟩) hw <;> simp [A] at hw <;>
      simp only [mem_filter, mem_univ, true_and, ne_eq] <;> rw [S.comm_iff_isBigon _ rfl]
    · exact hw.2
    · exact hw.2
  · rintro ⟨⟨k, p, b⟩, hp⟩ hu
    simp only [mem_filter, mem_univ, true_and] at hu
    obtain ⟨rfl, -⟩ := hu
    rcases p with x | ⟨s, l⟩
    · rfl
    · simp [Rim.Meets] at hp
      exact Subtype.ext (by simp [hp.1.2])
  · rintro (w | w) hw <;> rfl

/-- **The Euler count on valences.** -/
theorem euler_count :
    3 * (4 * eulerChar S.changeEnd (R.changeSide S.pts) (R.changePolygon S.pts) +
        ∑ s, (S.vertexValence s : ℤ)) + S.manySidedCorners.card ≤
      3 * ∑ x ∈ S.pts, (4 - (S.valence x : ℤ)) + 6 * n := by
  classical
  have := Fintype.ofFinite (R.Flag S.pts)
  have hbs := S.isBorderedSurface
  have key := card_corners_add_le (a := S.changeEnd) (b := R.changeSide S.pts)
    (fun u => u.1.2.2) hbs.invol₀ hbs.invol₁ hbs.ne₀ (fun u => rfl) (fun u => by
      obtain ⟨⟨k, p, b⟩, hp⟩ := u
      cases b <;> rfl)
    (fun u => u.1.2.2 = true ∧ ¬ S.IsSquareCorner u.1.1 u.1.2.1)
    (fun u hu e => hu.2 ((S.pow_four_iff_isSquareCorner u hu.1).1 e))
  rw [S.card_corners] at key
  have hmany : S.manySidedCorners.card ≤ (univ.filter fun u : R.Flag S.pts => u.1.2.2 = true ∧
      S.changeEnd (R.changeSide S.pts u) ≠ R.changeSide S.pts (S.changeEnd u) ∧
      (u.1.2.2 = true ∧ ¬ S.IsSquareCorner u.1.1 u.1.2.1)).card := by
    refine (card_le_card fun w hw => ?_).trans (card_image_le (f := fun u => (u.1.1, u.1.2.1)))
    simp only [manySidedCorners, mem_biUnion, mem_univ, true_and, Finset.mem_image,
      mem_filter] at hw
    obtain ⟨k, p, ⟨hp, hm, hbig, hsq⟩, rfl⟩ := hw
    refine mem_image.2 ⟨⟨(k, p, true), hp, hm⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and, ne_eq]
    exact ⟨fun e => hbig ((S.comm_iff_isBigon _ rfl).1 e), hsq⟩
  have he := S.four_mul_eulerChar
  rw [Nat.card_eq_fintype_card] at he
  rw [sum_sub_distrib]
  simp only [sum_const, nsmul_eq_mul]
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  omega

end Sheet

end LowDimensionalTopology.Matching

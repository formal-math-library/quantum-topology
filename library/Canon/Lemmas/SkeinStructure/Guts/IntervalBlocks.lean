/-
Segments that agree up to reversal sweep an interval bundle piece.
-/
import Canon.Manifold3.CharacteristicSubmanifold

/-!
# Interval bundles from blocks

Let segments, one for each point of a compact space, have exactly their ends in `P`, and let two
of them that meet be one segment, run through in the same or in the opposite direction.  Then
their union is an interval bundle piece.  The space is, for a union of prisms, the sum of the
bases of the prisms.

## Main results

* `SkeinStructure.Guts.exists_intervalBundle_segments`: the union has a structure of interval
  bundle in which every set made of whole segments is saturated.
* `SkeinStructure.Guts.isIntervalBundlePiece_range`: the union is an interval bundle piece.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- The point at the parameter `s` of the half segment that runs to the end `e`. -/
def halfSegment (e : Bool) (s : I) : I :=
  ⟨if e then (1 + (s : ℝ)) / 2 else (1 - s) / 2, by
    have := s.2.1
    have := s.2.2
    cases e <;> constructor <;> simp <;> linarith⟩

/-- A half segment is continuous in its parameter. -/
theorem continuous_halfSegment (e : Bool) : Continuous (halfSegment e) := by
  cases e <;> exact Continuous.subtype_mk (by simp; fun_prop) _

/-- A half segment runs to its end. -/
theorem halfSegment_one (e : Bool) : halfSegment e 1 = if e then 1 else 0 := by
  cases e <;> ext <;> simp [halfSegment]

/-- The flip of the interval exchanges the two half segments. -/
theorem symm_halfSegment (e : Bool) (s : I) :
    unitInterval.symm (halfSegment e s) = halfSegment (!e) s := by
  cases e <;> ext <;> simp [halfSegment] <;> ring

/-- Two half segments meet only in the midpoint. -/
theorem halfSegment_eq_iff {e e' : Bool} {s t : I} :
    halfSegment e s = halfSegment e' t ↔ s = t ∧ (e = e' ∨ s = 0) := by
  have := s.2.1
  have := t.2.1
  refine ⟨fun h => ?_, ?_⟩
  · have h' : (halfSegment e s : ℝ) = halfSegment e' t := congrArg Subtype.val h
    rcases e with _ | _ <;> rcases e' with _ | _ <;> simp only [halfSegment, Bool.false_eq_true,
      if_false, if_true] at h' <;>
      refine ⟨Subtype.ext (by linarith), ?_⟩ <;>
      first | exact Or.inl rfl | exact Or.inr (Subtype.ext (show (s : ℝ) = 0 by linarith))
  · rintro ⟨rfl, rfl | rfl⟩
    · rfl
    · cases e <;> cases e' <;> ext <;> simp [halfSegment]

variable {X K : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace K] [CompactSpace K]

/-- **Blocks sweep an interval bundle.**  Segments over a compact space with their ends alone in
`P`, two of which that meet are equal up to reversal, sweep an interval bundle, and its fibres
saturate every set that holds whole each segment it meets. -/
theorem exists_intervalBundle_segments {P : Set X} (φ : K × I → X) (hφ : Continuous φ)
    (hline : ∀ k, Function.Injective fun u => φ (k, u))
    (hP : ∀ k u, φ (k, u) ∈ P ↔ u = 0 ∨ u = 1)
    (hmeet : ∀ k l s t, φ (k, s) = φ (l, t) →
      (t = s ∧ ∀ u, φ (l, u) = φ (k, u)) ∨
        (t = unitInterval.symm s ∧ ∀ u, φ (l, u) = φ (k, unitInterval.symm u))) :
    ∃ (τ : ↥(range φ ∩ P) → ↥(range φ ∩ P)) (g : ↥(range φ ∩ P) × I → X),
      Continuous τ ∧ (∀ y, τ y ≠ y) ∧ Continuous g ∧ IsClosedMap g ∧ (∀ y, g (y, 1) = y) ∧
      (∀ y y' s t, g (y, s) = g (y', t) ↔ s = t ∧ (y = y' ∨ (s = 0 ∧ y' = τ y))) ∧
      range g = range φ ∧
      ∀ Q : Set X, (∀ k u, φ (k, u) ∈ Q → ∀ u', φ (k, u') ∈ Q) →
        ∀ y s, g (y, s) ∈ Q → ∀ s', g (y, s') ∈ Q := by
  let q : K × Bool → ↥(range φ ∩ P) := fun p =>
    ⟨φ (p.1, halfSegment p.2 1), mem_range_self _,
      (hP _ _).2 (by cases p.2 <;> simp [halfSegment_one])⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk (hφ.comp (continuous_fst.prodMk ?_)) _
    exact (continuous_of_discreteTopology (f := fun e => halfSegment e 1)).comp continuous_snd
  have hqs : Function.Surjective q := by
    rintro ⟨_, ⟨⟨k, u⟩, rfl⟩, hu⟩
    rcases (hP k u).1 hu with rfl | rfl
    · exact ⟨(k, false), Subtype.ext (by simp [q, halfSegment_one])⟩
    · exact ⟨(k, true), Subtype.ext (by simp [q, halfSegment_one])⟩
  have hqm : IsQuotientMap q := hq.isClosedMap.isQuotientMap hq hqs
  -- one end determines its half segment and the other end
  have key : ∀ k e l e' s t, φ (k, halfSegment e s) = φ (l, halfSegment e' t) ↔
      s = t ∧ (q (k, e) = q (l, e') ∨ s = 0 ∧ q (l, e') = q (k, !e)) := by
    intro k e l e' s t
    constructor
    · intro h
      rcases hmeet _ _ _ _ h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · obtain ⟨rfl, he⟩ := halfSegment_eq_iff.1 h₁.symm
        refine ⟨rfl, ?_⟩
        rcases eq_or_ne e e' with rfl | hne
        · exact Or.inl (Subtype.ext (h₂ _).symm)
        · obtain rfl : e' = !e := by revert hne; cases e <;> cases e' <;> simp
          exact Or.inr ⟨he.resolve_left hne, Subtype.ext (h₂ _)⟩
      · rw [symm_halfSegment] at h₁
        obtain ⟨rfl, he⟩ := halfSegment_eq_iff.1 h₁.symm
        refine ⟨rfl, ?_⟩
        rcases eq_or_ne (!e) e' with rfl | hne
        · exact Or.inl (Subtype.ext ((h₂ _).trans (by rw [symm_halfSegment, Bool.not_not])).symm)
        · obtain rfl : e' = e := by revert hne; cases e <;> cases e' <;> simp
          exact Or.inr ⟨he.resolve_left hne,
            Subtype.ext ((h₂ _).trans (by rw [symm_halfSegment]))⟩
    · rintro ⟨rfl, h | ⟨rfl, h⟩⟩
      · rcases hmeet _ _ _ _ (congrArg Subtype.val h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · obtain rfl : e' = e := ((halfSegment_eq_iff.1 h₁).2).resolve_right one_ne_zero
          exact (h₂ _).symm
        · rw [symm_halfSegment] at h₁
          obtain rfl : e' = !e := ((halfSegment_eq_iff.1 h₁).2).resolve_right one_ne_zero
          rw [h₂, symm_halfSegment, Bool.not_not]
      · rcases hmeet _ _ _ _ (congrArg Subtype.val h) with ⟨-, h₂⟩ | ⟨-, h₂⟩
        · rw [← h₂, halfSegment_eq_iff.2 ⟨rfl, Or.inr rfl⟩]
        · rw [h₂, symm_halfSegment, halfSegment_eq_iff.2 ⟨rfl, Or.inr rfl⟩]
  -- the other end
  let τ : ↥(range φ ∩ P) → ↥(range φ ∩ P) := fun x =>
    q ((Function.surjInv hqs x).1, !(Function.surjInv hqs x).2)
  have hτq : ∀ k e, τ (q (k, e)) = q (k, !e) := fun k e => by
    generalize hp : Function.surjInv hqs (q (k, e)) = p
    have h := Function.surjInv_eq hqs (q (k, e))
    rw [hp] at h
    obtain ⟨l, e'⟩ := p
    show q ((Function.surjInv hqs (q (k, e))).1, !(Function.surjInv hqs (q (k, e))).2) = _
    rw [hp]
    have h0 := (key l e' k e 0 0).2 ⟨rfl, Or.inl h⟩
    rcases hmeet _ _ _ _ (congrArg Subtype.val h) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · obtain rfl : e = e' := ((halfSegment_eq_iff.1 h₁).2).resolve_right one_ne_zero
      exact Subtype.ext (h₂ _).symm
    · rw [symm_halfSegment] at h₁
      obtain rfl : e = !e' := ((halfSegment_eq_iff.1 h₁).2).resolve_right one_ne_zero
      exact Subtype.ext ((h₂ _).trans (by rw [symm_halfSegment, Bool.not_not])).symm
  let h : ↥(range φ ∩ P) × I → X := fun p =>
    φ ((Function.surjInv hqs p.1).1, halfSegment (Function.surjInv hqs p.1).2 p.2)
  have hhq : ∀ k e s, h (q (k, e), s) = φ (k, halfSegment e s) := fun k e s =>
    (key _ _ _ _ _ _).2 ⟨rfl, Or.inl (Function.surjInv_eq hqs (q (k, e)))⟩
  have : CompactSpace ↥(range φ ∩ P) := hqs.compactSpace hq
  have hh : Continuous h := by
    have hQ : IsQuotientMap (Prod.map q (id : I → I)) :=
      (hq.prodMap continuous_id).isClosedMap.isQuotientMap (hq.prodMap continuous_id)
        (hqs.prodMap Function.surjective_id)
    rw [hQ.continuous_iff, show h ∘ Prod.map q id =
      fun p => φ (p.1.1, halfSegment p.1.2 p.2) from funext fun p => hhq p.1.1 p.1.2 p.2]
    refine hφ.comp ((continuous_fst.comp continuous_fst).prodMk ?_)
    have : Continuous fun p : Bool × I => halfSegment p.1 p.2 :=
      continuous_prod_of_discrete_left.2 continuous_halfSegment
    exact this.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  refine ⟨τ, h, ?_, fun x => ?_, hh, hh.isClosedMap, fun x => ?_, fun x y s t => ?_, ?_,
    fun Q hQ y s hy s' => hQ _ _ hy _⟩
  · rw [hqm.continuous_iff, show τ ∘ q = fun p => q (p.1, !p.2) from funext fun p => hτq p.1 p.2]
    exact hq.comp (continuous_fst.prodMk
      ((continuous_of_discreteTopology (f := not)).comp continuous_snd))
  · obtain ⟨⟨k, e⟩, rfl⟩ := hqs x
    intro hfix
    rw [hτq] at hfix
    have := hline k (congrArg Subtype.val hfix)
    cases e <;> simp [halfSegment_one] at this
  · obtain ⟨⟨k, e⟩, rfl⟩ := hqs x
    rw [hhq]
  · obtain ⟨⟨k, e⟩, rfl⟩ := hqs x
    obtain ⟨⟨l, e'⟩, rfl⟩ := hqs y
    rw [hhq, hhq, key, hτq]
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, rfl⟩
      exact mem_range_self _
    · rintro _ ⟨⟨k, u⟩, rfl⟩
      rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · refine ⟨(q (k, false), ⟨1 - 2 * u, by linarith [u.2.1], by linarith [u.2.1]⟩), ?_⟩
        rw [hhq]
        exact congrArg (fun v => φ (k, v)) (Subtype.ext (by simp [halfSegment]))
      · refine ⟨(q (k, true), ⟨2 * u - 1, by linarith [u.2.2], by linarith [u.2.2]⟩), ?_⟩
        rw [hhq]
        exact congrArg (fun v => φ (k, v)) (Subtype.ext (by simp [halfSegment]))

/-- The segments sweep an interval bundle piece. -/
theorem isIntervalBundlePiece_range {P : Set X} (φ : K × I → X) (hφ : Continuous φ)
    (hline : ∀ k, Function.Injective fun u => φ (k, u))
    (hP : ∀ k u, φ (k, u) ∈ P ↔ u = 0 ∨ u = 1)
    (hmeet : ∀ k l s t, φ (k, s) = φ (l, t) →
      (t = s ∧ ∀ u, φ (l, u) = φ (k, u)) ∨
        (t = unitInterval.symm s ∧ ∀ u, φ (l, u) = φ (k, unitInterval.symm u))) :
    Manifold3.IsIntervalBundlePiece P (range φ) := by
  obtain ⟨τ, g, h1, h2, h3, h4, h5, h6, h7, -⟩ :=
    exists_intervalBundle_segments φ hφ hline hP hmeet
  exact ⟨τ, g, h1, h2, h3, h4, h5, h6, h7⟩

end SkeinStructure.Guts

end

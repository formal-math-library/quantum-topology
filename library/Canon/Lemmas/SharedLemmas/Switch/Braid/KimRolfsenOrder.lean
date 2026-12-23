import Canon.Braid.KimRolfsenOrder
import Canon.Lemmas.Braid.Combing.Increasing
import Canon.Lemmas.GroupTheory.MagnusOrder
import Canon.OrderedGroup.Orderable

/-!
# Pure braid groups are bi-orderable, by the ordering of Kim and Rolfsen

The first proof in the library compares pure braids by a lexicographic relation of its own. Here
the ordering of Kim and Rolfsen itself is shown to be a strict total order that is invariant under
multiplication on both sides. A pure braid on `m + 1` strands is a braid on the first `m` strands
followed by a factor of the last strand, and the ordering compares the braids on the first `m`
strands first and then, by the Magnus ordering, the factors of the last strand. So both properties
follow by induction on the number of strands.

## Main results

* `SharedLemmas.PureBraidOrder.kimRolfsenLT_inclSucc_mul_iff`: the ordering on `m + 1` strands.
* `SharedLemmas.PureBraidOrder.isStrictTotalOrder_kimRolfsenLT`: a strict total order.
* `SharedLemmas.PureBraidOrder.kimRolfsenLT_mul`: invariance under multiplication on both sides.
* `Braid.PureBraidGroup.pureBraidGroup_biOrderable_switched`: pure braid groups are bi-orderable.
-/

namespace SharedLemmas.PureBraidOrder

open Braid Braid.Combing
open Braid.PureBraidGroup (KimRolfsenLT combedProduct strandHom inclSucc)
open FreeGroup (MagnusLT)

/-! ### The Magnus ordering -/

section Magnus

variable {X : Type*} [LinearOrder X]

/-- The Magnus ordering compares the Magnus expansions at the first word, by length and then
lexicographically, at which they differ. -/
theorem magnusLT_iff_seriesLT (u v : FreeGroup X) :
    MagnusLT u v ↔
      FreeGroup.SeriesLT (FreeGroup.magnus ℤ X u).val (FreeGroup.magnus ℤ X v).val := by
  have h : ∀ w w' : List X, List.Shortlex (· < ·) w w' ↔ FreeGroup.WordPrecedes w w' :=
    fun _ _ => List.shortlex_def
  simp only [MagnusLT, FreeGroup.SeriesLT, h]

/-- The Magnus ordering is a strict total order. -/
theorem isStrictTotalOrder_magnusLT : IsStrictTotalOrder (FreeGroup X) MagnusLT where
  trichotomous u v h1 h2 :=
    ((FreeGroup.magnus_seriesLT_trichotomy u v).resolve_left
      fun h => h1 ((magnusLT_iff_seriesLT u v).mpr h)).resolve_right
      fun h => h2 ((magnusLT_iff_seriesLT v u).mpr h)
  irrefl u h := FreeGroup.seriesLT_irrefl _ ((magnusLT_iff_seriesLT u u).mp h)
  trans u v w h1 h2 := (magnusLT_iff_seriesLT u w).mpr
    (((magnusLT_iff_seriesLT u v).mp h1).trans ((magnusLT_iff_seriesLT v w).mp h2))

/-- The Magnus ordering is invariant under multiplication on both sides. -/
theorem magnusLT_mul_mul {u v : FreeGroup X} (h : MagnusLT u v) (f g : FreeGroup X) :
    MagnusLT (f * u * g) (f * v * g) :=
  (magnusLT_iff_seriesLT _ _).mpr (FreeGroup.magnus_seriesLT_mul_right g
    (FreeGroup.magnus_seriesLT_mul_left f ((magnusLT_iff_seriesLT u v).mp h)))

end Magnus

variable {m : ℕ}

/-- The action of a pure braid on the free group preserves the Magnus ordering, because it sends
every generator to a conjugate of itself. -/
theorem magnusLT_pureArtin (p : ↥(PureBraidGroup m)) {u v : FreeGroup (Fin m)}
    (h : MagnusLT u v) : MagnusLT (pureArtin m p u) (pureArtin m p v) :=
  (magnusLT_iff_seriesLT _ _).mpr (FreeGroup.magnus_seriesLT_map
    (φ := (pureArtin m p).toMonoidHom) (fun i => pureArtin_conj p i)
    ((magnusLT_iff_seriesLT u v).mp h))

/-! ### The ordering of Kim and Rolfsen -/

/-- A braid on the first `m` strands with given Artin coordinates, followed by a factor of the last
strand: this factor is the last Artin coordinate. -/
theorem combedProduct_lastCases (b : (j : Fin m) → FreeGroup (Fin j)) (u : FreeGroup (Fin m)) :
    combedProduct (m + 1) (Fin.lastCases (motive := fun j : Fin (m + 1) => FreeGroup (Fin j)) u b) =
      inclSucc m (combedProduct m b) * strandHom (m + 1) (Fin.last m) u := by
  refine (incProd_succ _).trans ?_
  simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
  rfl

/-- Two braids on `m + 1` strands: the braids on the first `m` strands are compared first, and the
factors of the last strand decide when these agree. -/
theorem kimRolfsenLT_inclSucc_mul_iff (r r' : ↥(PureBraidGroup m)) (u u' : FreeGroup (Fin m)) :
    KimRolfsenLT (inclSucc m r * strandHom (m + 1) (Fin.last m) u)
        (inclSucc m r' * strandHom (m + 1) (Fin.last m) u') ↔
      KimRolfsenLT r r' ∨ r = r' ∧ MagnusLT u u' := by
  constructor
  · rintro ⟨b, b', hb, hb', j, hlt, hj⟩
    obtain ⟨rfl, rfl⟩ := inclSucc_mul_strandHom_injective ((incProd_succ b).symm.trans hb)
    obtain ⟨rfl, rfl⟩ := inclSucc_mul_strandHom_injective ((incProd_succ b').symm.trans hb')
    induction j using Fin.lastCases with
    | last =>
      exact Or.inr ⟨congrArg (incProd m)
        (funext fun i => hlt i.castSucc (Fin.castSucc_lt_last i)), hj⟩
    | cast j =>
      exact Or.inl ⟨_, _, rfl, rfl, j,
        fun i hi => hlt i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hi), hj⟩
  · rintro (⟨b, b', rfl, rfl, j, hlt, hj⟩ | ⟨rfl, hu⟩)
    · refine ⟨_, _, combedProduct_lastCases b u, combedProduct_lastCases b' u', j.castSucc,
        fun i hi => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr (hi.trans (Fin.castSucc_lt_last j)).ne
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hlt i (Fin.castSucc_lt_castSucc_iff.mp hi)
      · rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact hj
    · obtain ⟨b, rfl⟩ := (incProd_bijective m).2 r
      refine ⟨_, _, combedProduct_lastCases b u, combedProduct_lastCases b u', Fin.last m,
        fun i hi => ?_, ?_⟩
      · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hi.ne
        rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      · rw [Fin.lastCases_last, Fin.lastCases_last]
        exact hu

/-- The ordering of Kim and Rolfsen is a strict total order. -/
theorem isStrictTotalOrder_kimRolfsenLT (m : ℕ) :
    IsStrictTotalOrder ↥(PureBraidGroup m) KimRolfsenLT := by
  induction m with
  | zero =>
    have : Subsingleton (BraidGroup 0) := BraidGroup.subsingleton_of_le_one (by omega)
    exact
      { trichotomous := fun β β' _ _ => Subsingleton.elim β β'
        irrefl := fun _ ⟨_, _, _, _, j, _⟩ => j.elim0
        trans := fun _ _ _ ⟨_, _, _, _, j, _⟩ => j.elim0 }
  | succ m ih =>
    have hM := isStrictTotalOrder_magnusLT (X := Fin m)
    refine
      { trichotomous := fun β β' h1 h2 => ?_
        irrefl := fun β h => ?_
        trans := fun β β' β'' h1 h2 => ?_ }
    · obtain ⟨r, u, rfl⟩ := exists_inclSucc_mul_strandHom β
      obtain ⟨r', u', rfl⟩ := exists_inclSucc_mul_strandHom β'
      rw [kimRolfsenLT_inclSucc_mul_iff, not_or] at h1 h2
      obtain rfl : r = r' := ih.trichotomous r r' h1.1 h2.1
      rw [hM.trichotomous u u' (fun h => h1.2 ⟨rfl, h⟩) fun h => h2.2 ⟨rfl, h⟩]
    · obtain ⟨r, u, rfl⟩ := exists_inclSucc_mul_strandHom β
      rcases (kimRolfsenLT_inclSucc_mul_iff r r u u).mp h with h | ⟨-, h⟩
      · exact ih.irrefl r h
      · exact hM.irrefl u h
    · obtain ⟨r, u, rfl⟩ := exists_inclSucc_mul_strandHom β
      obtain ⟨r', u', rfl⟩ := exists_inclSucc_mul_strandHom β'
      obtain ⟨r'', u'', rfl⟩ := exists_inclSucc_mul_strandHom β''
      rw [kimRolfsenLT_inclSucc_mul_iff] at h1 h2 ⊢
      rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
      · exact Or.inl (ih.trans r r' r'' h1 h2)
      · exact Or.inl h1
      · exact Or.inl h2
      · exact Or.inr ⟨rfl, hM.trans u u' u'' h1 h2⟩

/-- A factor of the last strand moves to the right past a braid on the first `m` strands, which acts
on it. -/
theorem strandHom_last_mul_inclSucc (r : ↥(PureBraidGroup m)) (u : FreeGroup (Fin m)) :
    strandHom (m + 1) (Fin.last m) u * inclSucc m r =
      inclSucc m r * strandHom (m + 1) (Fin.last m) ((pureArtin m r)⁻¹ u) := by
  have h := inclSucc_mul_freeToBraid (r : BraidGroup m) ((pureArtin m r)⁻¹ u)
  rw [← pureArtin_apply, MulAut.apply_inv_self, mul_inv_eq_iff_eq_mul] at h
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, PureBraidGroup.strandHom_last,
    PureBraidGroup.strandHom_last]
  exact h.symm

/-- The ordering of Kim and Rolfsen is invariant under multiplication on both sides. -/
theorem kimRolfsenLT_mul {β β' : ↥(PureBraidGroup m)} (h : KimRolfsenLT β β')
    (γ δ : ↥(PureBraidGroup m)) : KimRolfsenLT (γ * β * δ) (γ * β' * δ) := by
  induction m with
  | zero =>
    obtain ⟨_, _, _, _, j, _⟩ := h
    exact j.elim0
  | succ m ih =>
    obtain ⟨s, v, rfl⟩ := exists_inclSucc_mul_strandHom γ
    obtain ⟨t, w, rfl⟩ := exists_inclSucc_mul_strandHom δ
    obtain ⟨r, u, rfl⟩ := exists_inclSucc_mul_strandHom β
    obtain ⟨r', u', rfl⟩ := exists_inclSucc_mul_strandHom β'
    have key : ∀ (r : ↥(PureBraidGroup m)) (u : FreeGroup (Fin m)),
        inclSucc m s * strandHom (m + 1) (Fin.last m) v *
          (inclSucc m r * strandHom (m + 1) (Fin.last m) u) *
            (inclSucc m t * strandHom (m + 1) (Fin.last m) w) =
        inclSucc m (s * r * t) * strandHom (m + 1) (Fin.last m)
          ((pureArtin m t)⁻¹ ((pureArtin m r)⁻¹ v * u) * w : FreeGroup (Fin m)) := by
      intro r u
      calc _ = inclSucc m s * (strandHom (m + 1) (Fin.last m) v * inclSucc m r) *
              strandHom (m + 1) (Fin.last m) u * inclSucc m t *
                strandHom (m + 1) (Fin.last m) w := by simp only [mul_assoc]
        _ = inclSucc m (s * r) * (strandHom (m + 1) (Fin.last m)
              ((pureArtin m r)⁻¹ v * u : FreeGroup (Fin m)) * inclSucc m t) *
                strandHom (m + 1) (Fin.last m) w := by
          rw [strandHom_last_mul_inclSucc, map_mul, map_mul]
          simp only [mul_assoc]
        _ = _ := by
          rw [strandHom_last_mul_inclSucc, map_mul _ _ w, map_mul (inclSucc m) (s * r) t]
          simp only [mul_assoc]
    rw [key, key, kimRolfsenLT_inclSucc_mul_iff]
    rcases (kimRolfsenLT_inclSucc_mul_iff r r' u u').mp h with hr | ⟨rfl, hu⟩
    · exact Or.inl (ih hr s t)
    · refine Or.inr ⟨rfl, ?_⟩
      have h1 := magnusLT_pureArtin t⁻¹ (magnusLT_mul_mul hu ((pureArtin m r)⁻¹ v) 1)
      rw [map_inv, mul_one, mul_one] at h1
      simpa only [one_mul] using magnusLT_mul_mul h1 1 w

end SharedLemmas.PureBraidOrder

namespace Braid.PureBraidGroup

open SharedLemmas.PureBraidOrder

/-- Every pure braid group is bi-orderable: the ordering of Kim and Rolfsen is a strict total order
invariant under multiplication on both sides. -/
theorem pureBraidGroup_biOrderable_switched (n : ℕ) : Group.BiOrderable ↥(PureBraidGroup n) :=
  ⟨KimRolfsenLT, isStrictTotalOrder_kimRolfsenLT n,
    fun f _ _ h => by simpa only [mul_one] using kimRolfsenLT_mul h f 1,
    fun f _ _ h => by simpa only [one_mul] using kimRolfsenLT_mul h 1 f⟩

end Braid.PureBraidGroup

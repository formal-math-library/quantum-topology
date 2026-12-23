/-
One knot of a parametrised link is moved by a family of knots.
-/
import Canon.Lemmas.Skein.RogerYang.Span.Straighten
import Canon.Lemmas.Skein.ComponentCount

/-!
# Moving one knot

One knot of a parametrised generalized framed link may be replaced by another band that avoids
the rest of the link and the lines over the punctures, and a smooth family of such bands is an
isotopy.

## Main statements

* `Skein.RogerYang.Disc.IsLinkParam.comp_knots`: some of the knots with the arcs.
* `Skein.RogerYang.Disc.IsLinkParam.update_knot`: one knot replaced.
* `Skein.RogerYang.Disc.mk_eq_of_knotFamily`: a family in place of one knot is an isotopy.
-/

open scoped Manifold ContDiff
open Set Function Skein.RogerYang.Straighten

noncomputable section

namespace Skein.RogerYang.Disc

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar} {n k m : ℕ} {a : Fin m → ℝ × ℝ → Sbar × ℝ}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- A part of a band family sweeps out a part of its points. -/
theorem bandSet_comp_subset (c : Fin n → ℝ × ℝ → Sbar × ℝ) (e : Fin k → Fin n) :
    bandSet (fun i => c (e i)) ⊆ bandSet c := fun _ ⟨i, s, t, ht, h⟩ => ⟨e i, s, t, ht, h⟩

/-- Some of the knots of a link, with its arcs, form a link. -/
theorem IsLinkParam.comp_knots {c : Fin n → ℝ × ℝ → Sbar × ℝ} (h : IsLinkParam V c a)
    {e : Fin k → Fin n} (he : Injective e) : IsLinkParam V (fun i => c (e i)) a := by
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨fun i => b1 _, fun i => b2 _, fun i => b3 _,
      fun i j s t s' t' ht ht' e' => (b4 _ _ s t s' t' ht ht' e').imp (fun e'' => he e'') id,
      fun i => b5 _⟩,
    fun p hp => h2 p (bandSet_comp_subset c e hp), h3, h4, h5, h6, h7, h8,
    h9.mono_left (bandSet_comp_subset c e)⟩

variable {c : Fin (k + 1) → ℝ × ℝ → Sbar × ℝ} {i : Fin (k + 1)}

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The points of a band family: one band and the others. -/
theorem bandSet_eq_union (c : Fin (k + 1) → ℝ × ℝ → Sbar × ℝ) (i : Fin (k + 1)) :
    bandSet c = bandSet (fun _ : Fin 1 => c i) ∪ bandSet (fun j => c (i.succAbove j)) := by
  refine subset_antisymm ?_
    (union_subset (bandSet_comp_subset c fun _ => i) (bandSet_comp_subset c i.succAbove))
  rintro p ⟨j, s, t, ht, rfl⟩
  rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨l, rfl⟩
  exacts [Or.inl ⟨0, s, t, ht, rfl⟩, Or.inr ⟨l, s, t, ht, rfl⟩]

omit [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar] in
/-- The points of a link with one knot replaced. -/
theorem bandSystemSet_update (g : ℝ × ℝ → Sbar × ℝ) :
    bandSystemSet (update c i g) a =
      bandSet (fun _ : Fin 1 => g) ∪ bandSystemSet (fun j => c (i.succAbove j)) a := by
  rw [bandSystemSet, bandSet_eq_union (update c i g) i, bandSystemSet, union_assoc]
  simp

/-- One knot may be replaced by a band off the rest of the link and off the punctures. -/
theorem IsLinkParam.update_knot (h : IsLinkParam V c a) (i : Fin (k + 1))
    {g : ℝ × ℝ → Sbar × ℝ} (hg : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => g)
    (hV : ∀ p ∈ bandSet fun _ : Fin 1 => g, p.1 ∉ V)
    (hd : Disjoint (bandSet fun _ : Fin 1 => g)
      (bandSystemSet (fun j => c (i.succAbove j)) a)) :
    IsLinkParam V (update c i g) a := by
  have hr := IsLinkParam.comp_knots h (Fin.succAbove_right_injective (p := i))
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg
  have hset : bandSet (update c i g) =
      bandSet (fun _ : Fin 1 => g) ∪ bandSet fun j => c (i.succAbove j) := by
    rw [bandSet_eq_union (update c i g) i]
    simp
  refine ⟨⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j j' s t s' t' ht ht' e => ?_, fun j => ?_⟩,
    fun p hp => ?_, h3, h4, h5, h6, h7, h8, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using g1 0
    · simpa [hj] using b1 j
  · rcases eq_or_ne j i with rfl | hj
    · simpa using g2 0
    · simpa [hj] using b2 j
  · rcases eq_or_ne j i with rfl | hj
    · rw [update_self]
      exact g3 0
    · rw [update_of_ne hj]
      exact b3 j
  · by_cases hj : j = i <;> by_cases hj' : j' = i
    · subst hj hj'
      exact ⟨rfl, (g4 0 0 s t s' t' ht ht' (by simpa using e)).2⟩
    · subst hj
      rw [update_self, update_of_ne hj'] at e
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj'
      exact (disjoint_left.1 hd ⟨0, s, t, ht, rfl⟩ (Or.inl ⟨l, s', t', ht', e.symm⟩)).elim
    · subst hj'
      rw [update_self, update_of_ne hj] at e
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      exact (disjoint_left.1 hd ⟨0, s', t', ht', rfl⟩ (Or.inl ⟨l, s, t, ht, e⟩)).elim
    · rw [update_of_ne hj, update_of_ne hj'] at e
      exact b4 j j' s t s' t' ht ht' e
  · rcases eq_or_ne j i with rfl | hj
    · simpa using g5 0
    · simpa [hj] using b5 j
  · rw [hset] at hp
    exact hp.elim (hV p) (hr.2.1 p)
  · rw [hset]
    exact disjoint_union_left.2 ⟨hd.mono_right subset_union_right, hr.2.2.2.2.2.2.2.2⟩

variable [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar]

/-- **A family of bands in place of one knot is an isotopy.** -/
theorem mk_eq_of_knotFamily (h : IsLinkParam V c a) {L : Link V} (hL : L.1 = bandSystemSet c a)
    (i : Fin (k + 1)) {𝒞 : ℝ → ℝ × ℝ → Sbar × ℝ}
    (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ fun p : ℝ × ℝ × ℝ => 𝒞 p.1 p.2)
    (h0 : ∀ s t, |t| ≤ 1 → 𝒞 0 (s, t) = c i (s, t))
    (hband : ∀ u ∈ Icc (0 : ℝ) 1, IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun _ : Fin 1 => 𝒞 u)
    (hV : ∀ u ∈ Icc (0 : ℝ) 1, ∀ p ∈ bandSet fun _ : Fin 1 => 𝒞 u, p.1 ∉ V)
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, Disjoint (bandSet fun _ : Fin 1 => 𝒞 u)
      (bandSystemSet (fun j => c (i.succAbove j)) a)) :
    ∃ h' : IsLinkParam V (update c i (𝒞 1)) a, LinkClass.mk (linkOf h') = LinkClass.mk L := by
  have hu : ∀ u ∈ Icc (0 : ℝ) 1, IsLinkParam V (update c i (𝒞 u)) a := fun u hu =>
    IsLinkParam.update_knot h i (hband u hu) (hV u hu) (hd u hu)
  refine ⟨hu 1 ⟨zero_le_one, le_rfl⟩, (Quot.sound ?_).symm⟩
  refine ⟨k + 1, m, fun u => update c i (𝒞 u), fun _ => a,
    ⟨fun j => ?_, h.isSmoothBandDeformation_const.2⟩, hu, ?_, rfl⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hsm
    · simpa [hj] using h.isSmoothBandDeformation_const.1 j
  · rw [hL, bandSystemSet_update, bandSystemSet, bandSet_eq_union c i, union_assoc]
    refine congrArg₂ _ ?_ rfl
    ext p
    constructor
    · rintro ⟨l, s, t, ht, rfl⟩
      exact ⟨l, s, t, ht, h0 s t ht⟩
    · rintro ⟨l, s, t, ht, rfl⟩
      exact ⟨l, s, t, ht, (h0 s t ht).symm⟩

end Skein.RogerYang.Disc

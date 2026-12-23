/-
Two immersed discs with one labelled spine as cells with one rim.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.DiscImage

/-!
# Two cells with one rim

Two triangulations of a space are images of discs with one word of labels on the rims and have
the same points on the spine.  Coordinates on the two discs can be chosen to agree on rim points
of equal position, so that the two characteristic maps agree on the circle.

## Main results

* `DiscMoves.exists_isCell_pair`: the two cells.
-/

open Set Function Metric AbstractSimplicialComplex

noncomputable section

namespace ShortProofs.TuraevViroExtended.DiscMoves

variable {U U₂ V : Type*} [Fintype U] [DecidableEq U] [Fintype U₂] [DecidableEq U₂]
  [DecidableEq V] {X : Type*} [TopologicalSpace X] {n n₂ : ℕ}
  {L : AbstractSimplicialComplex (Fin n)} {L₂ : AbstractSimplicialComplex (Fin n₂)}

omit [Fintype U] [Fintype U₂] [DecidableEq U] [DecidableEq V] in
/-- A cycle without repetitions maps onto any cycle of its length. -/
theorem exists_map_eq {w : List U} {w₂ : List U₂} (hn : w₂.Nodup) (hne : w ≠ [])
    (h : w₂.length = w.length) : ∃ f : U₂ → U, w₂.map f = w := by
  refine ⟨fun u => if hu : u ∈ w₂ then w[w₂.idxOf u]'(h ▸ List.idxOf_lt_length_iff.2 hu)
    else w.head hne, List.ext_getElem (by simp [h]) fun k h₁ h₂ => ?_⟩
  have hk : k < w₂.length := by simpa using h₁
  simp only [List.getElem_map, dif_pos (List.getElem_mem hk), hn.idxOf_getElem k hk]

/-- A point of a side with its two weights. -/
theorem exists_eq_pair {a b : U} (hab : a ≠ b) {y : U → ℝ}
    (hy : y ∈ (closedFace {a, b} : Set (U → ℝ))) :
    ∃ z : stdSimplex ℝ (Fin 2), ∀ {k : ℕ} (π : U → Fin k),
      affineImage π y = (stdSimplex.map ![π a, π b] z : Fin k → ℝ) := by
  have hsum : y a + y b = 1 := by
    rw [← hy.1.2, Finset.sum_eq_add _ _ hab
      (fun i _ hi => hy.2 i (by simp [hi.1, hi.2])) (by simp) (by simp)]
  refine ⟨⟨![y a, y b], Fin.forall_fin_two.2 ⟨hy.1.1 a, hy.1.1 b⟩, by simpa using hsum⟩,
    fun {k} π => ?_⟩
  have hy' : y = affineImage ![a, b] ![y a, y b] := funext fun i => by
    rw [affineImage_apply, Finset.sum_filter, Fin.sum_univ_two]
    by_cases h1 : i = a
    · subst h1; simp [hab.symm]
    by_cases h2 : i = b
    · subst h2; simp [hab]
    simp [Ne.symm h1, Ne.symm h2, hy.2 i (by simp [h1, h2])]
  conv_lhs => rw [hy', affineImage_comp]
  rw [show π ∘ ![a, b] = ![π a, π b] from funext fun j => by fin_cases j <;> rfl]
  rfl

/-- **Two cells with one rim.**  The spaces of `L` and `L₂` are `X`, their triangles are images of
discs with one word of labels on the rims and the sides of the second spine have the same points
in both.  Then given coordinates on the first disc extend to coordinates of the second agreeing
on rim points of equal position, whose characteristic map agrees with that of the first on the
circle. -/
theorem exists_isCell_pair (h : L.stdRealization ≃ₜ X) (h₂ : L₂.stdRealization ≃ₜ X)
    {ρ : Fin n → V} {ρ₂ : Fin n₂ → V}
    {w : List U} {D : Finset (Finset U)} (hd : Disc w D) {π : U → Fin n}
    {w₂ : List U₂} {D₂ : Finset (Finset U₂)} (hd₂ : Disc w₂ D₂) {π₂ : U₂ → Fin n₂}
    (hπ₂ : IsImmersed π₂ w₂ D₂)
    (hD₂ : ∀ s, s ∈ L₂.faces ↔ s.Nonempty ∧ ∃ t ∈ D₂, s ⊆ t.image π₂)
    (hword : w.map (ρ ∘ π) = w₂.map (ρ₂ ∘ π₂))
    (hturn : ∀ a b c, (a, b) ∈ sides w₂ → (b, c) ∈ sides w₂ → π₂ a ≠ π₂ c)
    (hone : ∃ r ∈ sides w₂, ∀ r' ∈ sides w₂,
      ({π₂ r'.1, π₂ r'.2} : Finset (Fin n₂)) = {π₂ r.1, π₂ r.2} → r' = r)
    (hspine : ∀ i j i' j', ρ i = ρ₂ i' → ρ j = ρ₂ j' →
      ({ρ i, ρ j} : Finset V) ∈
        {e : Finset V | ∃ r ∈ sides (w₂.map (ρ₂ ∘ π₂)), e = {r.1, r.2}} →
      ∀ (z : stdSimplex ℝ (Fin 2))
        (hz : (stdSimplex.map ![i, j] z : Fin n → ℝ) ∈ L.stdRealization)
        (hz' : (stdSimplex.map ![i', j'] z : Fin n₂ → ℝ) ∈ L₂.stdRealization),
        h ⟨_, hz⟩ = h₂ ⟨_, hz'⟩)
    {q : (U → ℝ) → ℂ} (hq : IsCoordinates q w D) {χ : ℂ → X}
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩) :
    ∃ (χ₂ : ℂ → X) (q₂ : (U₂ → ℝ) → ℂ) (f : U₂ → U),
      IsCell χ₂ ∧ EqOn χ χ₂ (sphere 0 1) ∧
      (∃ b ∈ sphere (0 : ℂ) 1, ∀ b' ∈ sphere (0 : ℂ) 1, χ b' = χ b → b' = b) ∧
      IsCoordinates q₂ w₂ D₂ ∧
      (∀ y ∈ discBody D₂, ∃ hy : affineImage π₂ y ∈ L₂.stdRealization,
        χ₂ (q₂ y) = h₂ ⟨_, hy⟩) ∧
      w₂.map f = w ∧ ∀ y ∈ rimBody w₂, q₂ y = q (affineImage f y) := by
  have hne : w ≠ [] := fun e => by simpa [e] using hd.three_le_length
  obtain ⟨f, hf⟩ := exists_map_eq hd₂.nodup hne (by simpa using (congrArg List.length hword).symm)
  have hlab : ∀ u ∈ w₂, ρ (π (f u)) = ρ₂ (π₂ u) := by
    have := hword
    rw [← hf, List.map_map] at this
    exact List.map_inj_left.1 this
  obtain ⟨q₂, hq₂, hqq⟩ := hd.exists_coordinates_eq hd₂ hq hf
  obtain ⟨χ₂, hcell₂, hχ₂⟩ := exists_isCell h₂ hd₂ hπ₂ hD₂ hturn hq₂
  have heq : EqOn χ χ₂ (sphere 0 1) := fun z hz => by
    obtain ⟨y, hy, rfl⟩ := hq₂.bijOn.surjOn (sphere_subset_closedBall hz)
    have hyr := (hq₂.mem_sphere y hy).1 hz
    obtain ⟨r, hr, hyf⟩ := mem_iUnion₂.1 hyr
    have hr' : (f r.1, f r.2) ∈ sides w := by
      rw [← hf, sides_map]
      exact List.mem_map.2 ⟨r, hr, rfl⟩
    obtain ⟨zz, hzz⟩ := exists_eq_pair (fun e => hπ₂.side_ne r hr (congrArg π₂ e)) hyf
    have hfy : affineImage f y ∈ discBody D :=
      hd.rimBody_subset ((bijOn_affineImage_rimBody hf hd.nodup).mapsTo hyr)
    obtain ⟨m, e⟩ := hχ _ hfy
    obtain ⟨m₂, e₂⟩ := hχ₂ y hy
    rw [e₂, hqq y hyr, e]
    have key : affineImage π (affineImage f y) =
        (stdSimplex.map ![π (f r.1), π (f r.2)] zz : Fin n → ℝ) :=
      (affineImage_comp π f y).trans (hzz _)
    refine ((congrArg h (Subtype.ext key)).trans (hspine _ _ (π₂ r.1) (π₂ r.2)
      (hlab _ (mem_of_mem_sides hr).1) (hlab _ (mem_of_mem_sides hr).2) ?_ zz (key ▸ m)
      (hzz π₂ ▸ m₂))).trans (congrArg h₂ (Subtype.ext (hzz π₂).symm))
    refine ⟨(ρ₂ (π₂ r.1), ρ₂ (π₂ r.2)), by rw [sides_map]; exact List.mem_map.2 ⟨r, hr, rfl⟩, ?_⟩
    rw [hlab _ (mem_of_mem_sides hr).1, hlab _ (mem_of_mem_sides hr).2]
  obtain ⟨b, hb, hb'⟩ := exists_unique_preimage hd₂ hπ₂ hq₂ hχ₂ hone
  exact ⟨χ₂, q₂, f, hcell₂, heq,
    ⟨b, hb, fun b' hb'' e => hb' b' hb'' (by rw [← heq hb'', ← heq hb, e])⟩,
    hq₂, hχ₂, hf, hqq⟩

end ShortProofs.TuraevViroExtended.DiscMoves

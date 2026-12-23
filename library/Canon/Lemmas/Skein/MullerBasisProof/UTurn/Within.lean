/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn
import Canon.Lemmas.Surface.NormalCurve.CurveSystem
import Canon.Lemmas.Surface.NormalCurve.Face

/-!
# U-turn moves inside a part of a triangulated surface

Let `A` be a set of faces of a triangulated surface without boundary, `K` the union of the faces
in `A` and `L` the union of the other faces; `K ∩ L` is the wall between the two parts.  An
edge-transverse curve system without returning pieces in the faces outside `A` is normalised by
U-turn moves which stay in `K`: the curves are not moved at the times at which they are in `L`,
and the arcs in `K` are moved within `K` with fixed ends on the wall.  The moves end when no
piece returns, or with a piece of a face in `A` which returns to the wall.

For the closure of a bordered surface `A` is the set of the faces of the surface, and a piece
which returns to the wall shows that an arc of the surface is homotopic with fixed ends into a
boundary side.

## Main definitions

* `Surface.LoopHomotopicWithin K L γ γ'`: a free homotopy of closed curves which fixes the times
  in `L` and keeps the times in `K` in `K`.
* `Surface.IdealTriangulation.HasNoReturnOutside`,
  `Surface.IdealTriangulation.HasReturnToWall`: no piece outside `A` returns; a piece in `A`
  returns to the wall.

## Main statements

* `Surface.IdealTriangulation.exists_ssubset_or_hasReturnToWall`: one move.
* `Surface.IdealTriangulation.exists_hasNoReturn_or_hasReturnToWall`: the normalisation.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

/-- The closed curve `γ` of period `1` is *freely homotopic to `γ'` within `K`, relative to `L`*:
there is a continuous family of closed curves from `γ` to `γ'` which does not move the times at
which `γ` is in `L` and keeps the times at which `γ` is in `K` in `K`, and `γ'` is in `L` only
at times at which `γ` is. -/
def LoopHomotopicWithin {X : Type*} [TopologicalSpace X] (K L : Set X) (γ γ' : ℝ → X) : Prop :=
  ∃ H : ℝ × ℝ → X, Continuous H ∧ (∀ t, H (0, t) = γ t) ∧ (∀ t, H (1, t) = γ' t) ∧
    (∀ u t, H (u, t + 1) = H (u, t)) ∧ (∀ u t, γ t ∈ L → H (u, t) = γ t) ∧
    (∀ u t, γ t ∈ K → H (u, t) ∈ K) ∧ ∀ t, γ' t ∈ L → γ t ∈ L

namespace LoopHomotopicWithin

variable {X : Type*} [TopologicalSpace X] {K L : Set X} {γ γ' γ'' : ℝ → X}

/-- A closed curve is homotopic to itself within every subset. -/
theorem refl (hγ : Continuous γ) (hp : Function.Periodic γ 1) :
    LoopHomotopicWithin K L γ γ :=
  ⟨fun p => γ p.2, hγ.comp continuous_snd, fun _ => rfl, fun _ => rfl, fun _ t => hp t,
    fun _ _ _ => rfl, fun _ _ h => h, fun _ h => h⟩

/-- A homotopy within a subset is a free homotopy. -/
theorem loopHomotopic (h : LoopHomotopicWithin K L γ γ') : LoopHomotopic γ γ' := by
  obtain ⟨H, hH, h0, h1, hp, -⟩ := h
  exact ⟨H, hH, h0, h1, hp⟩

/-- The times in `L` are not moved. -/
theorem eq_of_mem (h : LoopHomotopicWithin K L γ γ') {t : ℝ} (ht : γ t ∈ L) : γ' t = γ t := by
  obtain ⟨H, -, -, h1, -, hL, -⟩ := h
  rw [← h1 t, hL 1 t ht]

/-- The times in `K` stay in `K`. -/
theorem mem_of_mem (h : LoopHomotopicWithin K L γ γ') {t : ℝ} (ht : γ t ∈ K) : γ' t ∈ K := by
  obtain ⟨H, -, -, h1, -, -, hK, -⟩ := h
  rw [← h1 t]
  exact hK 1 t ht

/-- The moved curve is in `L` exactly at the times at which the old one is. -/
theorem mem_iff (h : LoopHomotopicWithin K L γ γ') {t : ℝ} : γ' t ∈ L ↔ γ t ∈ L := by
  refine ⟨?_, fun ht => by rwa [h.eq_of_mem ht]⟩
  obtain ⟨H, -, -, -, -, -, -, hL'⟩ := h
  exact hL' t

/-- Homotopies within a subset are composed. -/
theorem trans (h : LoopHomotopicWithin K L γ γ') (h' : LoopHomotopicWithin K L γ' γ'') :
    LoopHomotopicWithin K L γ γ'' := by
  have heq := @eq_of_mem _ _ K L γ γ' h
  have hmem := @mem_of_mem _ _ K L γ γ' h
  obtain ⟨H, hH, h0, h1, hp, hL, hK, hL'⟩ := h
  obtain ⟨H', hH', h0', h1', hp', hM, hK', hM'⟩ := h'
  refine ⟨fun p => if p.1 ≤ 1 / 2 then H (2 * p.1, p.2) else H' (2 * p.1 - 1, p.2), ?_,
    fun t => ?_, fun t => ?_, fun u t => ?_, fun u t ht => ?_, fun u t ht => ?_,
    fun t ht => hL' t (hM' t ht)⟩
  · refine Continuous.if_le (hH.comp (by fun_prop)) (hH'.comp (by fun_prop)) continuous_fst
      continuous_const fun p hp2 => ?_
    have e1 : 2 * p.1 = 1 := by linarith
    show H (2 * p.1, p.2) = H' (2 * p.1 - 1, p.2)
    rw [e1, sub_self, h1, h0']
  · simp [h0]
  · have : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
    simp only [this, if_false]
    norm_num [h1']
  · by_cases hu : u ≤ 1 / 2
    · simp only [hu, if_true, hp]
    · simp only [hu, if_false, hp']
  · by_cases hu : u ≤ 1 / 2
    · simp only [hu, if_true]
      exact hL _ t ht
    · simp only [hu, if_false]
      have ht' : γ' t ∈ L := by rwa [heq ht]
      exact (hM _ t ht').trans (heq ht)
  · by_cases hu : u ≤ 1 / 2
    · simp only [hu, if_true]
      exact hK _ t ht
    · simp only [hu, if_false]
      exact hK' _ t (hmem ht)

end LoopHomotopicWithin

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}

/-- The curve `γ` has *no returning piece outside* the set `A` of faces: no piece of it in a face
which is not in `A` starts and ends on one side of the face. -/
def HasNoReturnOutside (lam : IdealTriangulation S F E) (A : Set F) (γ : ℝ → S) : Prop :=
  ∀ f ∉ A, ∀ (k : Fin 3) (y : ℝ → Fin 3 → ℝ) (t₁ t₂ : ℝ), t₁ < t₂ →
    ContinuousOn y (Icc t₁ t₂) →
    (∀ t ∈ Icc t₁ t₂, ∃ h : y t ∈ idealTriangle, lam.faceMap f ⟨y t, h⟩ = γ t) →
    (∀ t ∈ Ioo t₁ t₂, ∀ j, 0 < y t j) → y t₁ (k + 2) = 0 → y t₂ (k + 2) ≠ 0

/-- The curve `γ` has a piece in a face in `A` which *returns to the wall*: less than a period
long, it starts and ends on one side of the face, whose edge is also a side of a face which is
not in `A`. -/
def HasReturnToWall (lam : IdealTriangulation S F E) (A : Set F) (γ : ℝ → S) : Prop :=
  ∃ f ∈ A, ∃ (k : Fin 3) (y : ℝ → Fin 3 → ℝ) (t₁ t₂ : ℝ), t₁ < t₂ ∧ t₂ < t₁ + 1 ∧
    ContinuousOn y (Icc t₁ t₂) ∧
    (∀ t ∈ Icc t₁ t₂, ∃ h : y t ∈ idealTriangle, lam.faceMap f ⟨y t, h⟩ = γ t) ∧
    (∀ t ∈ Ioo t₁ t₂, ∀ j, 0 < y t j) ∧ y t₁ (k + 2) = 0 ∧ y t₂ (k + 2) = 0 ∧
    ∃ g ∉ A, ∃ l, lam.side g l = lam.side f k

variable {lam : IdealTriangulation S F E} {A : Set F}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of an open face in `A` is in no face outside `A`. -/
theorem faceMap_notMem_iUnion_of_pos {f : F} (hf : f ∈ A) {x : idealTriangle}
    (hx : ∀ i, 0 < (x : Fin 3 → ℝ) i) : lam.faceMap f x ∉ ⋃ g ∈ Aᶜ, lam.faceSet g := by
  intro h
  obtain ⟨g, hg, x', hx'⟩ := mem_iUnion₂.1 h
  exact hg ((lam.eq_of_faceMap_eq_of_pos hx hx'.symm).1 ▸ hf)

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of a side of a face in `A` whose edge has only sides of faces in `A` is in no face
outside `A`. -/
theorem faceMap_notMem_iUnion_of_side {f f' : F} {k l : Fin 3} (hf : f ∈ A) (hf' : f' ∈ A)
    (hne : (f', l) ≠ (f, k)) (hs : lam.side f' l = lam.side f k) {x : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) : lam.faceMap f x ∉ ⋃ g ∈ Aᶜ, lam.faceSet g := by
  intro h
  obtain ⟨g, hg, x', hx'⟩ := mem_iUnion₂.1 h
  rcases lam.faceMap_eq_faceMap_iff.1 hx'.symm with ⟨rfl, -⟩ | ⟨k', l', hne', hside, hk', -⟩
  · exact hg hf
  · obtain rfl : k' = k := side_unique x.2 hk' hx
    rcases lam.side_le_two (f', l) (f, k') (g, l') hs hside with e | e | e
    · exact hne e
    · exact hg ((Prod.mk.inj e).1 ▸ hf)
    · exact hg ((Prod.mk.inj e).1 ▸ hf')

/-- **One move within a part of the surface.**  If a curve of an edge-transverse curve system
without returning pieces outside `A` has a returning piece, then either a U-turn move within the
faces in `A` gives a system with fewer points on the edges, or some piece in a face in `A`
returns to the wall. -/
theorem exists_ssubset_or_hasReturnToWall [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (ht : ∀ i, lam.IsEdgeTransverse (γ i))
    (hA : ∀ i, lam.HasNoReturnOutside A (γ i)) {i₀ : Fin n} (hr : ¬ lam.HasNoReturn (γ i₀)) :
    (∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ i, lam.IsEdgeTransverse (γ' i)) ∧
      (∀ i, LoopHomotopicWithin (⋃ g ∈ A, lam.faceSet g) (⋃ g ∈ Aᶜ, lam.faceSet g)
        (γ i) (γ' i)) ∧
      (⋃ i, range (γ' i)) ∩ ⋃ e, lam.edgeSet e ⊂ (⋃ i, range (γ i)) ∩ ⋃ e, lam.edgeSet e) ∨
    ∃ i, lam.HasReturnToWall A (γ i) := by
  obtain ⟨i, m, t, f, a, b, y, j, hI⟩ := exists_isInnermostReturn h hγ ht hr
  have hc := hI.cut
  have hj : t j < t (j + 1) := hc.strictMono (lt_add_one j)
  obtain ⟨hfar, -, hne, hside, hlt1⟩ := hc.far_eq hI.side_eq
  have hy2 : y j (t (j + 1)) (a j + 2) = 0 := by rw [hI.side_eq]; exact hc.stop j
  have hfj : f j ∈ A := by
    by_contra hf
    exact hA i (f j) hf (a j) (y j) (t j) (t (j + 1)) hj (hc.contDiffOn j).continuousOn
      (hc.lift j) (hc.pos_of_mem_Ioo j) (hc.start j) hy2
  by_cases hfj' : f (j - 1) ∈ A
  swap
  · exact Or.inr ⟨i, f j, hfj, a j, y j, t j, t (j + 1), hj, hlt1,
      (hc.contDiffOn j).continuousOn, hc.lift j, hc.pos_of_mem_Ioo j, hc.start j, hy2,
      f (j - 1), hfj', b (j - 1), hside⟩
  obtain ⟨s₂, s₃, ν, hs₂, hs₃, h23, hlt, hν, hνa, hνb, hd, hinj, hdisj, hopen, G, hG, hG0, hG1,
    hGa, hGb, hGK⟩ := hI.exists_arc_replacement h hγ
  have hedge : ∀ s ∈ Icc s₂ s₃, ∀ e, ν s ∉ lam.edgeSet e := fun s hs e => by
    obtain ⟨x, hx, hxs⟩ := hopen s hs
    rw [← hxs]
    exact lam.faceMap_notMem_edgeSet_of_pos hx e
  -- the arc of the curve in the window is in no face outside `A`
  have hwin : ∀ q ∈ Icc s₂ s₃, γ i q ∉ ⋃ g ∈ Aᶜ, lam.faceSet g := by
    intro q hq
    rcases lt_or_ge q (t j) with h1 | h1
    · have hl := hc.lift (j - 1)
      have hpos := hc.pos_of_mem_Ioo (j - 1)
      rw [sub_add_cancel] at hl hpos
      obtain ⟨hm, e⟩ := hl q ⟨hs₂.1.le.trans hq.1, h1.le⟩
      rw [← e]
      exact faceMap_notMem_iUnion_of_pos hfj' (hpos q ⟨hs₂.1.trans_le hq.1, h1⟩)
    rcases le_or_gt q (t (j + 1)) with h2 | h2
    · obtain ⟨hm, e⟩ := hc.lift j q ⟨h1, h2⟩
      rw [← e]
      rcases h1.eq_or_lt with h1' | h1'
      · exact faceMap_notMem_iUnion_of_side hfj hfj' hne hside
          (show y j q (a j + 2) = 0 from h1' ▸ hc.start j)
      rcases h2.eq_or_lt with h2' | h2'
      · exact faceMap_notMem_iUnion_of_side hfj hfj' hne hside
          (show y j q (a j + 2) = 0 from h2'.symm ▸ hy2)
      · exact faceMap_notMem_iUnion_of_pos hfj (hc.pos_of_mem_Ioo j q ⟨h1', h2'⟩)
    · have hl := hc.lift (j + 1)
      have hpos := hc.pos_of_mem_Ioo (j + 1)
      rw [show j + 1 + 1 = j + 2 by ring, hfar] at hl
      rw [show j + 1 + 1 = j + 2 by ring] at hpos
      obtain ⟨hm, e⟩ := hl q ⟨h2.le, hq.2.trans hs₃.2.le⟩
      rw [← e]
      exact faceMap_notMem_iUnion_of_pos hfj' (hpos q ⟨h2, hq.2.trans_lt hs₃.2⟩)
  refine Or.inl ⟨Function.update γ i (spliceCurve s₂ s₃ (γ i) ν),
    hγ.update_spliceCurve i h23 hlt hν hνa hνb hd
      (fun s _ => BoundarylessManifold.isInteriorPoint) hinj hdisj,
    fun k => ?_, fun k => ?_, iUnion_range_update_spliceCurve_inter_ssubset hγ.eq_imp i
      (fun s hs h => by
        obtain ⟨e, he⟩ := mem_iUnion.1 h
        exact hedge s hs e he)
      ⟨t j, ⟨hs₂.2, hj.trans hs₃.1⟩, mem_iUnion.2 ((hc.mem_edgeSet_iff (t j)).2 ⟨j, rfl⟩)⟩⟩
  · rcases eq_or_ne k i with rfl | hk
    · rw [Function.update_self]
      exact (ht k).spliceCurve (hγ.periodic k) h23 hedge
    · rw [Function.update_of_ne hk]
      exact ht k
  rcases eq_or_ne k i with rfl | hk
  swap
  · rw [Function.update_of_ne hk]
    exact LoopHomotopicWithin.refl (hγ.contMDiff k).continuous (hγ.periodic k)
  rw [Function.update_self]
  have hp := hγ.periodic k
  have hper : ∀ s : ℝ, γ k (s - ⌊s - s₂⌋) = γ k s := fun s => by
    simpa using (hp.int_mul ⌊s - s₂⌋).sub_eq s
  have hq : ∀ s : ℝ, s₂ ≤ s - ⌊s - s₂⌋ := fun s => (sub_floor_sub_mem_Ico s₂ s).1
  refine ⟨fun p => spliceCurve s₂ s₃ (γ k) (fun s => G (max 0 (min 1 p.1), s)) p.2,
    continuous_spliceCurve_family (hγ.contMDiff k).continuous hp h23.le hlt hG hGa hGb,
    fun s => ?_, fun s => ?_, fun u s => spliceCurve_periodic s₂ s₃ (γ k) _ s,
    fun u s hs => ?_, fun u s hs => ?_, fun s hs => ?_⟩
  · simp only [spliceCurve_apply]
    split_ifs with h'
    · rw [show max (0 : ℝ) (min 1 0) = 0 by norm_num, hG0 _ ⟨hq s, h'⟩, hper]
    · exact hper s
  · simp only [spliceCurve_apply]
    split_ifs with h'
    · rw [show max (0 : ℝ) (min 1 1) = 1 by norm_num, hG1 _ ⟨hq s, h'⟩]
    · rfl
  · simp only [spliceCurve_apply]
    split_ifs with h'
    · exact absurd (hper s ▸ hs) (hwin _ ⟨hq s, h'⟩)
    · exact hper s
  · simp only [spliceCurve_apply]
    split_ifs with h'
    · rcases hGK (max 0 (min 1 u), s - ⌊s - s₂⌋)
        ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, hq s, h'⟩ with h'' | h''
      · exact mem_iUnion₂.2 ⟨f j, hfj, h''⟩
      · exact mem_iUnion₂.2 ⟨f (j - 1), hfj', h''⟩
    · rwa [hper s]
  · rw [spliceCurve_apply] at hs
    split_ifs at hs with h'
    · obtain ⟨x, hx, hxs⟩ := hopen _ ⟨hq s, h'⟩
      exact absurd (hxs.symm ▸ hs) (faceMap_notMem_iUnion_of_pos hfj' hx)
    · rwa [hper s] at hs

/-- **Normalisation within a part of the surface.**  An edge-transverse curve system without
returning pieces outside `A` is moved, each curve within the faces in `A` relative to the other
faces, to an edge-transverse curve system which meets the edges in a subset of the points of the
given one and which has no returning piece, or has a piece in a face in `A` returning to the
wall. -/
theorem exists_hasNoReturn_or_hasReturnToWall [T2Space S] [BoundarylessManifold (𝓡∂ 2) S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {n : ℕ}
    {γ : Fin n → ℝ → S} (hγ : IsCurveSystem γ) (ht : ∀ i, lam.IsEdgeTransverse (γ i))
    (hA : ∀ i, lam.HasNoReturnOutside A (γ i)) :
    ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ i, lam.IsEdgeTransverse (γ' i)) ∧
      (∀ i, LoopHomotopicWithin (⋃ g ∈ A, lam.faceSet g) (⋃ g ∈ Aᶜ, lam.faceSet g)
        (γ i) (γ' i)) ∧
      (⋃ i, range (γ' i)) ∩ ⋃ e, lam.edgeSet e ⊆ (⋃ i, range (γ i)) ∩ ⋃ e, lam.edgeSet e ∧
      ((∀ i, lam.HasNoReturn (γ' i)) ∨ ∃ i, lam.HasReturnToWall A (γ' i)) := by
  suffices H : ∀ (N : ℕ) (γ : Fin n → ℝ → S), IsCurveSystem γ →
      (∀ i, lam.IsEdgeTransverse (γ i)) → (∀ i, lam.HasNoReturnOutside A (γ i)) →
      ((⋃ j, range (γ j)) ∩ ⋃ e, lam.edgeSet e).ncard = N →
      ∃ γ' : Fin n → ℝ → S, IsCurveSystem γ' ∧ (∀ i, lam.IsEdgeTransverse (γ' i)) ∧
        (∀ i, LoopHomotopicWithin (⋃ g ∈ A, lam.faceSet g) (⋃ g ∈ Aᶜ, lam.faceSet g)
          (γ i) (γ' i)) ∧
        (⋃ i, range (γ' i)) ∩ ⋃ e, lam.edgeSet e ⊆ (⋃ i, range (γ i)) ∩ ⋃ e, lam.edgeSet e ∧
        ((∀ i, lam.HasNoReturn (γ' i)) ∨ ∃ i, lam.HasReturnToWall A (γ' i)) from
    H _ γ hγ ht hA rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro γ hγ ht hA hN
    have hrefl : ∀ i, LoopHomotopicWithin (⋃ g ∈ A, lam.faceSet g) (⋃ g ∈ Aᶜ, lam.faceSet g)
        (γ i) (γ i) := fun i =>
      LoopHomotopicWithin.refl (hγ.contMDiff i).continuous (hγ.periodic i)
    by_cases hr : ∀ i, lam.HasNoReturn (γ i)
    · exact ⟨γ, hγ, ht, hrefl, Subset.rfl, Or.inl hr⟩
    obtain ⟨i, hi⟩ := not_forall.1 hr
    rcases exists_ssubset_or_hasReturnToWall h hγ ht hA hi with
      ⟨γ₁, hγ₁, ht₁, hH₁, hlt⟩ | hw
    swap
    · exact ⟨γ, hγ, ht, hrefl, Subset.rfl, Or.inr hw⟩
    have hlt' := Set.ncard_lt_ncard hlt (finite_iUnion_range_inter_iUnion_edgeSet hγ ht)
    -- the pieces outside `A` are those of the old system
    have hA₁ : ∀ k, lam.HasNoReturnOutside A (γ₁ k) := by
      intro k g hg l z t₁ t₂ h12 hz hlift hpos
      refine hA k g hg l z t₁ t₂ h12 hz (fun s hs => ?_) hpos
      obtain ⟨hm, e⟩ := hlift s hs
      have hs₁ : γ₁ k s ∈ ⋃ g ∈ Aᶜ, lam.faceSet g := mem_iUnion₂.2 ⟨g, hg, _, e⟩
      exact ⟨hm, e.trans ((hH₁ k).eq_of_mem ((hH₁ k).mem_iff.1 hs₁))⟩
    obtain ⟨γ₂, hγ₂, ht₂, hH₂, hsub, hr₂⟩ := ih _ (hN ▸ hlt') γ₁ hγ₁ ht₁ hA₁ rfl
    exact ⟨γ₂, hγ₂, ht₂, fun k => (hH₁ k).trans (hH₂ k), hsub.trans hlt.subset, hr₂⟩

end IdealTriangulation

end Surface

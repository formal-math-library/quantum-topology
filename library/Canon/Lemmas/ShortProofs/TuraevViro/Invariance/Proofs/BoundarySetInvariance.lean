/-
An invariant value of two triangulations of no class with the same boundary.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.Proofs.BoundaryInvariance
import Canon.Lemmas.ShortProofs.TuraevViro.Invariance.Proofs.Fullness

/-!
# One value of triangulations with the same boundary faces

Two triangulations of a compact oriented three-manifold, of no class, whose boundary faces
correspond with their points and with the order on boundary edges, have the same value of a
quantity invariant under changes.  Neither boundary has to be a full subcomplex: both are made
full first.

## Main results

* `ShortProofs.TVInvariance.eq_of_boundarySet`: the equality of the values.
-/

open Set Function AbstractSimplicialComplex DefectTQFT
open scoped Manifold

noncomputable section

namespace ShortProofs.TVInvariance

/-- A triangulation of the empty space is unique. -/
theorem triangulation_eq_of_isEmpty {X : Type} [TopologicalSpace X] [IsEmpty X]
    (S T : TriangulationB X) : S = T := by
  have h : ∀ R : TriangulationB X, R.numVertices = 0 := fun R => by
    by_contra h0
    exact isEmptyElim (R.toHomeomorph (R.complex.vertex ⟨0, Nat.pos_of_ne_zero h0⟩))
  obtain ⟨n, F, hne, hdc, hsm, φ⟩ := S
  obtain ⟨m, G, hne', hdc', hsm', ψ⟩ := T
  obtain rfl : n = 0 := h ⟨n, F, hne, hdc, hsm, φ⟩
  obtain rfl : m = 0 := h ⟨m, G, hne', hdc', hsm', ψ⟩
  have hempty : ∀ {H : Set (Finset (Fin 0))}, (∀ s ∈ H, s.Nonempty) → H = ∅ := fun hH =>
    eq_empty_iff_forall_notMem.2 fun s hs => (hH s hs).ne_empty s.eq_empty_of_isEmpty
  obtain rfl := hempty hne
  obtain rfl := hempty hne'
  obtain rfl : φ = ψ := Homeomorph.ext fun y => isEmptyElim (φ y)
  rfl

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) 1 X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ (2 + 1)) 1 X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] in
open Classical in
/-- A point on the boundary vertices of the full triangulation comes from a boundary face. -/
theorem exists_point_of_full {T T' : TriangulationB X} {Bd : Set (Finset (Fin T.numVertices))}
    (hsub : Bd ⊆ T.faces) {ι : Fin T.numVertices → Fin T'.numVertices} (hι : Injective ι)
    (hfaces : ∀ s : Finset (Fin T.numVertices), (∀ a ∈ s, {a} ∈ Bd) →
      (s.image ι ∈ T'.faces ↔ s ∈ Bd))
    (y : T'.complex.stdRealization)
    (hy : ∀ i, (y : Fin T'.numVertices → ℝ) i ≠ 0 → ∃ a, {a} ∈ Bd ∧ ι a = i) :
    ∃ y₀ : T.complex.stdRealization,
      (∀ a, (y : Fin T'.numVertices → ℝ) (ι a) = (y₀ : Fin T.numVertices → ℝ) a) ∧
        Finset.univ.filter (fun a => (y₀ : Fin T.numVertices → ℝ) a ≠ 0) ∈ Bd := by
  set u := Finset.univ.filter fun a => (y : Fin T'.numVertices → ℝ) (ι a) ≠ 0
  have hu : u.image ι = Finset.univ.filter fun i => (y : Fin T'.numVertices → ℝ) i ≠ 0 := by
    ext i
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, u]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ha
    · intro hi
      obtain ⟨a, -, rfl⟩ := hy i hi
      exact ⟨a, hi, rfl⟩
  have huB : ∀ a ∈ u, {a} ∈ Bd := fun a ha => by
    obtain ⟨b, hb, e⟩ := hy _ (Finset.mem_filter.1 ha).2
    exact hι e ▸ hb
  have hmem : u ∈ Bd := (hfaces u huB).1 (hu ▸ support_mem_faces y)
  obtain ⟨s, -, hys⟩ := mem_iUnion₂.1 y.2
  refine ⟨⟨fun a => (y : Fin T'.numVertices → ℝ) (ι a), mem_iUnion₂.2 ⟨u, hsub hmem,
    ⟨fun a => hys.1.1 _, ?_⟩, fun a ha => by_contra fun hne =>
      ha (Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩)⟩⟩, fun _ => rfl, hmem⟩
  exact (Fintype.sum_of_injective ι hι _ _ (fun i hi => by_contra fun hne => hi <| by
    obtain ⟨a, -, e⟩ := hy i hne
    exact ⟨a, e⟩) fun _ => rfl).trans hys.1.2

open Classical in
/-- **One value relative to the boundary faces.**  The boundary vertices of two triangulations
with fundamental signs are numbered by `left` and `right`; if the boundary faces, their points and
the order on boundary edges correspond, an invariant quantity has the same value on both. -/
theorem eq_of_boundarySet {α : Sort*}
    {v : ∀ T : TriangulationB X, (T.Simplex 3 → ℤˣ) →
      (Fin T.numVertices → Fin T.numVertices → PUnit.{1}) → α}
    (hv : IsChangeInvariant (d := 2) o v) {T T' : TriangulationB X}
    {Bd : Set (Finset (Fin T.numVertices))} (hsub : Bd ⊆ T.faces)
    (hBd : IsBoundarySet (m := 2) T Bd)
    {Bd' : Set (Finset (Fin T'.numVertices))} (hsub' : Bd' ⊆ T'.faces)
    (hBd' : IsBoundarySet (m := 2) T' Bd')
    {n : ℕ} {left : Fin n → Fin T.numVertices} {right : Fin n → Fin T'.numVertices}
    (hleft : Injective left) (hright : Injective right)
    (hrl : ∀ a, a ∈ range left ↔ {a} ∈ Bd) (hrr : ∀ a, a ∈ range right ↔ {a} ∈ Bd')
    (hiff : ∀ s : Finset (Fin n), s.image left ∈ Bd ↔ s.image right ∈ Bd')
    (hlt : ∀ u w, {left u, left w} ∈ Bd → left u < left w → right u < right w)
    (hsame : ∀ (y : T.complex.stdRealization) (z : T'.complex.stdRealization),
      Finset.univ.filter (fun a => (y : Fin T.numVertices → ℝ) a ≠ 0) ∈ Bd →
      Finset.univ.filter (fun a => (z : Fin T'.numVertices → ℝ) a ≠ 0) ∈ Bd' →
      (∀ u, (y : Fin T.numVertices → ℝ) (left u) = (z : Fin T'.numVertices → ℝ) (right u)) →
        T.toHomeomorph y = T'.toHomeomorph z)
    {ε : T.Simplex 3 → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    {ε' : T'.Simplex 3 → ℤˣ} (hε' : Manifold.IsFundamentalCycle o (T'.signedChain ε'))
    (h : Fin T.numVertices → Fin T.numVertices → PUnit.{1})
    (h' : Fin T'.numVertices → Fin T'.numVertices → PUnit.{1}) :
    v T' ε' h' = v T ε h := by
  rcases isEmpty_or_nonempty X with hX | hX
  · obtain rfl := triangulation_eq_of_isEmpty T T'
    have : IsEmpty (T.Simplex 3) := ⟨fun s => isEmptyElim (s.toSingular stdSimplex.barycenter)⟩
    rw [Subsingleton.elim ε' ε, Subsingleton.elim h' h]
  obtain ⟨U, ι, δ, hι, hV, hfaces, hpts, hδ, hval⟩ :=
    exists_isBoundaryVertexSet_eq hv T Bd hsub hBd hε h
  obtain ⟨U', ι', δ', hι', hV', hfaces', hpts', hδ', hval'⟩ :=
    exists_isBoundaryVertexSet_eq hv T' Bd' hsub' hBd' hε' h'
  have hb : ∀ u, {left u} ∈ Bd := fun u => (hrl _).1 (mem_range_self u)
  have hb' : ∀ u, {right u} ∈ Bd' := fun u => (hrr _).1 (mem_range_self u)
  let L : Fin n ↪ Fin U.numVertices := ⟨ι ∘ left, hι.injective.comp hleft⟩
  let R : Fin n ↪ Fin U'.numVertices := ⟨ι' ∘ right, hι'.injective.comp hright⟩
  have hL : ∀ s : Finset (Fin n), s.image L ∈ U.faces ↔ s.image left ∈ Bd := fun s => by
    rw [show s.image L = (s.image left).image ι from
      (Finset.image_image (f := left) (g := ι)).symm]
    refine hfaces _ fun a ha => ?_
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
    exact hb u
  have hR : ∀ s : Finset (Fin n), s.image R ∈ U'.faces ↔ s.image right ∈ Bd' := fun s => by
    rw [show s.image R = (s.image right).image ι' from
      (Finset.image_image (f := right) (g := ι')).symm]
    refine hfaces' _ fun a ha => ?_
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
    exact hb' u
  have hrange : ∀ i, i ∈ (Finset.univ.filter fun a => ({a} : Finset _) ∈ Bd).image ι ↔
      i ∈ range L := fun i => by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ← hrl]
    constructor
    · rintro ⟨a, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨left u, mem_range_self u, rfl⟩
  have hrange' : ∀ i, i ∈ (Finset.univ.filter fun a => ({a} : Finset _) ∈ Bd').image ι' ↔
      i ∈ range R := fun i => by
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, ← hrr]
    constructor
    · rintro ⟨a, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨right u, mem_range_self u, rfl⟩
  let M : FieldTheoryResults.Orbifold.BoundaryMatch U U' ((𝓡∂ (2 + 1)).boundary X) :=
    { card := n
      left := L
      right := R
      mem_iff := fun s => (hL s).trans ((hiff s).trans (hR s).symm)
      mem_left := fun y => (hV y).trans (forall₂_congr fun i _ => hrange i)
      mem_right := fun y => (hV' y).trans (forall₂_congr fun i _ => hrange' i)
      apply_eq := fun y z hy hz e => by
        obtain ⟨y₀, hy₀, hyB⟩ := exists_point_of_full hsub hι.injective hfaces y fun i hi => by
          obtain ⟨u, rfl⟩ := hy i hi
          exact ⟨left u, hb u, rfl⟩
        obtain ⟨z₀, hz₀, hzB⟩ := exists_point_of_full hsub' hι'.injective hfaces' z fun i hi => by
          obtain ⟨u, rfl⟩ := hz i hi
          exact ⟨right u, hb' u, rfl⟩
        rw [hpts y₀ y hyB hy₀, hpts' z₀ z hzB hz₀]
        exact hsame y₀ z₀ hyB hzB fun u => by rw [← hy₀, ← hz₀]; exact e u }
  have key := eq_of_boundaryMatch M hv (fun u w huw hlt' => hι'.lt_iff_lt.2 (hlt u w
    (by simpa using (hL {u, w}).1 (by simpa using huw)) (hι.lt_iff_lt.1 hlt'))) hδ hδ'
    (fun _ _ => PUnit.unit) fun _ _ => PUnit.unit
  exact (hval' _).symm.trans (key.trans (hval _))

end ShortProofs.TVInvariance

end

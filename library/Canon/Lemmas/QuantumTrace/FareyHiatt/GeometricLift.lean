/-
Ideal triangulations of a surface and of its Farey set: isotopies and diagonal exchanges.
-/
import Canon.Lemmas.QuantumTrace.Bridge.Transport
import Canon.Lemmas.QuantumTrace.FareyHiatt.SurfaceMarking
import Canon.Lemmas.FareySet.FlipCover
import Canon.Lemmas.FareySet.FlipInnerEdge
import Canon.Lemmas.FareySet.FlipSquare
import Canon.Lemmas.FareySet.LiftUnique
import Canon.Lemmas.Surface.IdealRealization.ExchangeUnique
import Canon.Lemmas.Surface.IdealRealization.Hausdorff

/-!
# Geometric lifts of the ideal triangulations of a surface

Let `p : X → S` be a universal cover of a surface with its cusps, as in the structure
`FareySet.IdealTriangulation`.  An ideal triangulation `T` on the Farey set is a *geometric
lift* of an ideal triangulation `mu` of `S` when the lifted faces of `T` are lifts of the faces
of an ideal triangulation of `S` with the same edges as `mu`.  The faces of that triangulation
need not be those of `mu` with the same parametrisations: only the edges, as subsets of the
surface, are compared.

## Main statements

* `FareySet.IdealTriangulation.IsGeometricLift.unique`: an ideal triangulation of the surface
  has at most one geometric lift.
* `FareySet.IdealTriangulation.IsGeometricLift.of_isIsotopic`: the geometric lift follows the
  isotopies, with a re-indexing of the edges.
* `FareySet.IdealTriangulation.IsGeometricLift.exists_isFlip`: a diagonal exchange of the
  triangulation of the surface, in two different faces, is lifted by a diagonal exchange on the
  Farey set.
-/

open Filter Topology Surface

namespace Surface

namespace IdealTriangulation

open SquareChart Set

variable {S : Type*} [TopologicalSpace S] {F F' E : Type*} [DecidableEq F] [DecidableEq F']

/-- **The diagonal exchange depends only on the edges, whatever the faces.**  Let two ideal
triangulations of the same space, with faces indexed by two sets, have the same edges, as
subsets of the space.  Then a diagonal exchange of the first in two different faces and a
diagonal exchange of the second in two different faces, at the edge with the same index, are
isotopic, the edges corresponding through the identity of labels. -/
theorem IsDiagonalExchange.isIsotopic_of_edgeSet_eq_of_ne {T₁ T₁' : IdealTriangulation S F E}
    {T₂ T₂' : IdealTriangulation S F' E} {f₁ f₂ : F} {k₁ k₂ : Fin 3} {g₁ g₂ : F'}
    {l₁ l₂ : Fin 3} (he : ∀ e, T₂.edgeSet e = T₁.edgeSet e)
    (h₁ : T₁.IsDiagonalExchange T₁' f₁ k₁ f₂ k₂) (hf : f₁ ≠ f₂)
    (h₂ : T₂.IsDiagonalExchange T₂' g₁ l₁ g₂ l₂) (hg : g₁ ≠ g₂)
    (hi : T₂.side g₁ l₁ = T₁.side f₁ k₁) : T₁'.IsIsotopic T₂' (Equiv.refl E) := by
  have hd := h₁.2.1
  have hT₂ : InSquare T₁ f₁ k₁ f₂ k₂ T₂ g₁ l₁ g₂ l₂ :=
    ⟨hg, h₂.2.1, hi, fun e _ => he e, by
      rw [he, edgeSet_eq_image hf hd]
      exact image_subset_range _ _⟩
  have hT₁' := h₁.inSquare hf
  have h2 := h₂.inSquare hg
  have hT₂' : InSquare T₁ f₁ k₁ f₂ k₂ T₂' g₁ l₁ g₂ l₂ :=
    ⟨hg, h2.2.1, h2.2.2.1.trans hi,
      fun e hne => (h2.2.2.2.1 e fun h => hne (h.trans hi)).trans (he e), by
        rw [← hT₂.range_eq hf hd, ← hi]
        exact h2.2.2.2.2⟩
  obtain ⟨G, hGc, hG, hGchart⟩ := hT₂.exists_homeomorph_square hf hd
  -- the comparison of the two parametrisations of the square keeps the ends of the diagonal
  have eP := hT₂.eq_or_eq_of_accumulates hf hd hGc hG hGchart cornerP_mem
    (by rw [he]; exact accumulates_cornerP hf hd)
  have eR := hT₂.eq_or_eq_of_accumulates hf hd hGc hG hGchart cornerR_mem
    (by rw [he]; exact accumulates_cornerR hf hd)
  have aA := (h₂.accumulates_cornerA hg).map hGc hGchart
  have aB := (h₂.accumulates_cornerB hg).map hGc hGchart
  rw [hi] at aA aB
  have hGA : G cornerA ∈ corners := hGc ▸ mem_image_of_mem G cornerA_mem
  have hGB : G cornerB ∈ corners := hGc ▸ mem_image_of_mem G cornerB_mem
  have hne : G cornerA ≠ G cornerB := fun h => cornerA_ne_cornerB (G.injective h)
  have hAB : ∀ w : Square, w ∈ corners → w ≠ cornerP → w ≠ cornerR →
      Accumulates T₁ f₁ k₁ f₂ k₂ (T₁'.edgeSet (T₁.side f₁ k₁)) w := by
    intro w hw h1 h2
    rcases eq_corner_of_mem hw with rfl | rfl | rfl | rfl
    · exact absurd rfl h1
    · exact absurd rfl h2
    · exact h₁.accumulates_cornerA hf
    · exact h₁.accumulates_cornerB hf
  have hGAP : G cornerA ≠ cornerP := fun h => by
    rcases eP with e | e
    · exact cornerA_ne_cornerP (G.injective (h.trans e))
    · exact cornerA_ne_cornerR (G.injective (h.trans e))
  have hGAR : G cornerA ≠ cornerR := fun h => by
    rcases eR with e | e
    · exact cornerA_ne_cornerP (G.injective (h.trans e))
    · exact cornerA_ne_cornerR (G.injective (h.trans e))
  have hGBP : G cornerB ≠ cornerP := fun h => by
    rcases eP with e | e
    · exact cornerB_ne_cornerP (G.injective (h.trans e))
    · exact cornerB_ne_cornerR (G.injective (h.trans e))
  have hGBR : G cornerB ≠ cornerR := fun h => by
    rcases eR with e | e
    · exact cornerB_ne_cornerP (G.injective (h.trans e))
    · exact cornerB_ne_cornerR (G.injective (h.trans e))
  exact isIsotopic_of_inSquare hf hd hT₁' hT₂' hGA hGB hne (hAB _ hGA hGAP hGAR)
    (hAB _ hGB hGBP hGBR) aA aB

end IdealTriangulation

end Surface

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {X : Type*} [TopologicalSpace X] [MulAction G X] [SimplyConnectedSpace X]
  {p : X → S} {cusp : C → Filter X} {E E' : Type*} {F F' : Type*}

/-- The ideal triangulation `T` on the Farey set is a *geometric lift* of the ideal
triangulation `mu` of the surface: there is an ideal triangulation `mu₀` of the surface with the
same edges as `mu`, as subsets of the surface, whose faces are indexed by an initial segment of
the integers, with a map of the corners of the lifted faces of `T` onto the corners of the faces
of `mu₀` which has the four properties of a lift, and such that every lifted face of `T` is a
lift of a face of `mu₀` through the covering map, with its vertices at the cusps. -/
def IsGeometricLift (T : IdealTriangulation G p cusp E) (mu : Surface.IdealTriangulation S F E) :
    Prop :=
  ∃ (n : ℕ) (mu₀ : Surface.IdealTriangulation S (Fin n) E) (π : C × C × C → Fin n × Fin 3),
    IsCornerMap G T.label mu₀.side π ∧ HasFaceLifts p cusp T.label mu₀ π ∧
      ∀ e, mu₀.edgeSet e = mu.edgeSet e

/-- **The geometric lift is unique.**  Two ideal triangulations on the Farey set which are
geometric lifts of the same ideal triangulation of the surface are equal. -/
theorem IsGeometricLift.unique {T T' : IdealTriangulation G p cusp E}
    {mu : Surface.IdealTriangulation S F E} (h : T.IsGeometricLift mu)
    (h' : T'.IsGeometricLift mu) : T = T' := by
  obtain ⟨n, mu₀, π, hπ, hL, he⟩ := h
  obtain ⟨n', mu₀', π', hπ', hL', he'⟩ := h'
  have := mu.t2Space
  have := mu.locallyCompactSpace
  have := mu.locallyConnectedSpace
  have hiso : mu₀'.IsIsotopic mu₀ (Equiv.refl E) :=
    ⟨Homeomorph.refl S, Homeomorph.IsotopicB.refl _, fun e => by
      rw [Equiv.refl_apply, he, he']
      exact Set.image_id _⟩
  exact ext_label <| label_eq_of_isIsotopic T.isQuotientCoveringMap T.disjoint_cusp
    T.map_smul_cusp T.tendsto_cusp (fun l hl hc ht => T.exists_le_cusp l hl ht hc)
    T'.isLabelling T.isLabelling hπ' hπ hL' hL hiso

/-- **The geometric lift follows the isotopies.**  Let `T` be a geometric lift of the ideal
triangulation `mu` of the surface, and let `mu'` be an ideal triangulation isotopic to `mu`,
the edge of `mu` with the index `e` corresponding to the edge of `mu'` with the index `σ e`.
Then an ideal triangulation on the Farey set whose labelling is that of `T` re-indexed through
`σ` is a geometric lift of `mu'`. -/
theorem IsGeometricLift.of_isIsotopic {T : IdealTriangulation G p cusp E}
    {mu : Surface.IdealTriangulation S F E} {mu' : Surface.IdealTriangulation S F' E'}
    (h : T.IsGeometricLift mu) {σ : E ≃ E'} (hiso : mu.IsIsotopic mu' σ)
    {T' : IdealTriangulation G p cusp E'} (hT' : ∀ s, T'.label s = (T.label s).map σ) :
    T'.IsGeometricLift mu' := by
  obtain ⟨n, mu₀, π, hπ, hL, he⟩ := h
  obtain ⟨φ, ⟨Φ⟩, hedge⟩ := hiso
  have := mu.t2Space
  have := mu.locallyCompactSpace
  have := mu.locallyConnectedSpace
  have hΦ : ∀ t, IsHomeomorph fun x => Φ (t, x) := fun t => Φ.prop' t
  have hΦ0 : ∀ x, Φ (0, x) = x := fun x => Φ.apply_zero x
  have hΦ1 : ∀ x, Φ (1, x) = φ x := fun x => Φ.apply_one x
  obtain ⟨H, hH, hH0⟩ := exists_lift_homotopy T.isQuotientCoveringMap.isCoveringMap
    Φ.toHomotopy.toContinuousMap hΦ0
  have hcor : ∀ v x y : C, IsCorner T'.label v x y ↔ IsCorner T.label v x y := fun v x y => by
    simp only [IsCorner, hT', Option.isSome_map]
  refine ⟨n, (mu₀.congr φ).relabel σ, π, ⟨?_, ?_, ?_, ?_⟩, ?_, fun e' => ?_⟩
  · intro v x y hc
    rw [hT', hπ.label_eq v x y ((hcor v x y).mp hc)]
    rfl
  · exact fun v x y hc => hπ.rotate v x y ((hcor v x y).mp hc)
  · intro q
    obtain ⟨v, x, y, hc, hq⟩ := hπ.surj q
    exact ⟨v, x, y, (hcor v x y).mpr hc, hq⟩
  · exact fun v x y v' x' y' hc hc' =>
      hπ.eq_iff v x y v' x' y' ((hcor v x y).mp hc) ((hcor v' x' y').mp hc')
  · intro v x y hc
    obtain ⟨L, hLc, hLp, hLv, hLx, hLy⟩ := hL v x y ((hcor v x y).mp hc)
    have hend : ∀ l : Filter X, l.NeBot → (∀ s ∈ l, ∃ t ∈ l, t ⊆ s ∧ IsPreconnected t) →
        Tendsto p l (cocompact S) → ∃ c : C, l ≤ cusp c :=
      fun l hl hc ht => T.exists_le_cusp l hl ht hc
    have key : ∀ (k : Fin 3) (c : C), Tendsto L (vertexFilter k) (cusp c) →
        Tendsto (fun z => H (1, L z)) (vertexFilter k) (cusp c) := by
      intro k c hk
      have := neBot_vertexFilter k
      exact tendsto_lift_cusp T.disjoint_cusp hend Φ.toHomotopy.toContinuousMap hΦ H hH hH0
        (fun s hs => exists_isPreconnected_vertexFilter k hs) hLc hk
        ((T.tendsto_cusp c).comp hk) 1
    refine ⟨fun z => H (1, L z), by fun_prop, fun z => ?_, key _ v hLv, key _ x hLx,
      key _ y hLy⟩
    rw [hH, hLp]
    exact hΦ1 _
  · rw [← σ.apply_symm_apply e', Surface.IdealTriangulation.relabel_edgeSet,
      Surface.IdealTriangulation.congr_edgeSet, he, hedge]

/-- **An edge between two different faces can be exchanged.**  Let `T` be a lift of a table of
sides in which no edge is a side three times, and let the edge `i` be the side `k₁` of the
face `f₁` and the side `k₂` of another face `f₂`.  Then `T` has a diagonal exchange in `i`. -/
theorem IsLiftOfSide.exists_isFlip {T : IdealTriangulation G p cusp E} {side : F → Fin 3 → E}
    (h : T.IsLiftOfSide side) (hle : Surface.SideLeTwo side) {f₁ f₂ : F} {k₁ k₂ : Fin 3}
    (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂) :
    ∃ T' : IdealTriangulation G p cusp E, T.IsFlip T' (side f₁ k₁) := by
  have := T.isFareyAction
  refine (T.exists_isFlip_iff _).2 ⟨?_, ?_⟩
  · obtain ⟨π, h1, h2, h3, h4⟩ := h
    obtain ⟨v, x, y, hc, hq⟩ := h3 (f₁, k₁)
    obtain ⟨v', x', y', hc', hq'⟩ := h3 (f₂, k₂)
    have hl : T.label s(v, x) = some (side f₁ k₁) := by rw [h1 v x y hc, hq]
    have hl' : T.label s(v', x') = some (side f₁ k₁) := by rw [h1 v' x' y' hc', hq', h₁₂]
    obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ _ hl' hl
    have hcg : IsCorner T.label (g • v') (g • x') (g • y') := isCorner_smul T.label_smul g hc'
    have hqg : π (g • v', g • x', g • y') = (f₂, k₂) := by
      rw [← hq']
      exact ((h4 v' x' y' _ _ _ hc' hcg).mpr ⟨g, rfl⟩).symm
    rw [Sym2.map_mk, Sym2.eq_iff] at hg
    -- the face on the other side of the lift `{v, x}`
    obtain ⟨z, hz⟩ : ∃ z, IsCorner T.label x v z := by
      rcases hg with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exfalso
        rw [e1, e2] at hcg hqg
        have hyz : g • y' = y := IsCorner.unique T.not_crosses hcg hc
        rw [hyz, hq] at hqg
        exact hf (Prod.mk.inj hqg).1
      · rw [e1, e2] at hcg
        exact ⟨_, hcg⟩
    intro a b hab
    obtain ⟨g', hg'⟩ := T.exists_smul_eq _ _ _ hl hab
    have c1 := (isCorner_smul T.label_smul g' hc).1
    have c2 := (isCorner_smul T.label_smul g' hz).1
    rw [Sym2.map_mk, Sym2.eq_iff] at hg'
    rcases hg' with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2] at c1 c2
      exact ⟨_, sbtw_cyclic_left c2⟩
    · rw [e1, e2] at c1 c2
      exact ⟨_, sbtw_cyclic_left c1⟩
  · rw [h.cornerCount_eq]
    convert Set.ncard_empty (F × Fin 3)
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨e1, e2⟩
    have hk : c.2 ≠ c.2 + 2 := by
      generalize c.2 = k
      revert k
      decide
    have key : ∀ (f' : F) (k' : Fin 3), side f' k' = side f₁ k₁ → c.1 = f' := by
      intro f' k' hfk
      rcases hle (c.1, c.2) (c.1, c.2 + 2) (f', k') (e1.trans e2.symm) (e2.trans hfk.symm)
        with e | e | e
      · exact absurd (Prod.mk.inj e).2 hk
      · exact (Prod.mk.inj e).1
      · exact (Prod.mk.inj e).1
    exact hf ((key f₁ k₁ rfl).symm.trans (key f₂ k₂ h₁₂.symm))

/-- **A diagonal exchange of the surface is lifted by a diagonal exchange on the Farey set.**
Let `T` be a geometric lift of the ideal triangulation `mu` of the surface and a lift of its
table of sides, and let `mu'` be obtained from `mu` by the diagonal exchange in two different
faces `f₁` and `f₂`.  Then `T` has a diagonal exchange in the common edge of the two faces
which is a geometric lift of `mu'`. -/
theorem IsGeometricLift.exists_isFlip [DecidableEq F] {T : IdealTriangulation G p cusp E}
    {mu mu' : Surface.IdealTriangulation S F E} (h : T.IsGeometricLift mu)
    (hside : T.IsLiftOfSide mu.side) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    (hex : mu.IsDiagonalExchange mu' f₁ k₁ f₂ k₂) :
    ∃ T' : IdealTriangulation G p cusp E, T.IsFlip T' (mu.side f₁ k₁) ∧
      T'.IsGeometricLift mu' := by
  obtain ⟨T', hF⟩ := hside.exists_isFlip mu.side_le_two hf hex.2.1
  refine ⟨T', hF, ?_⟩
  obtain ⟨n, mu₀, π, hπ, hL, he⟩ := h
  obtain ⟨mu₀', π', g₁, g₂, l₁, l₂, hg, hgi, hex₀, c1, c2, c3, c4, c5⟩ :=
    hF.exists_corner_map_lift mu₀ π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff hL
  have hiso : mu₀'.IsIsotopic mu' (Equiv.refl E) :=
    Surface.IdealTriangulation.IsDiagonalExchange.isIsotopic_of_edgeSet_eq_of_ne
      (fun e => (he e).symm) hex₀ hg hex hf hgi.symm
  have h₀ : T'.IsGeometricLift mu₀' := ⟨n, mu₀', π', ⟨c1, c2, c3, c4⟩, c5, fun _ => rfl⟩
  exact h₀.of_isIsotopic hiso fun s => by simp

end IdealTriangulation

end FareySet

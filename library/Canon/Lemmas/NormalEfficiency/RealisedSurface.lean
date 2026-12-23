/-
The Euler characteristic and the connectedness of a surface made of pieces.
-/
import Canon.Lemmas.Links3.NormalSurface.PieceCounts
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.NormalEfficiency.DiscChains
import Canon.Lemmas.NormalSurfaces.Surface.ClosedSurface
import Canon.Lemmas.NormalSurfaces.Surface.PolygonEuler
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.ThreeDIndex.EdgeEnds

/-!
# The Euler characteristic and the connectedness of a surface made of pieces

A normal surface is a vector of numbers of discs, and a subset of the space of a gluing with the
same face pairings has this vector when it is made of so many discs of each type.  The discs, their
arcs and the points on the edges are the cells of a decomposition of that subset into polygons.  So
the Euler characteristic counted by cells is the one of singular homology, and chains of discs that
share arcs detect the connectedness of the subset.

## Main results

* `ComparisonTheorems.NormalEfficiency.hasEulerCharacteristic_of_hasPieceCoordinates` and
  `ComparisonTheorems.NormalEfficiency.connectedSpace_iff_isConnectedCoordinates`: both facts for piece
  coordinates, octagons allowed.
* `ComparisonTheorems.NormalEfficiency.eulerCharacteristic_eq_eulerChar` and
  `ComparisonTheorems.NormalEfficiency.connectedSpace_iff_isConnected`: both facts for normal surfaces.
-/

open Set Metric AlgebraicTopology TetrahedralGluing Surface

open scoped Manifold

namespace ComparisonTheorems.NormalEfficiency

open _root_.NormalSurface (pieceSides sum_arcNumber_eq_pieceSides)

variable {τ : Type} {g : TetrahedralGluing τ} {S : Set g.space} {x : τ × Fin 10 → ℕ}

/-- Twice the Euler characteristic of a space made of polygons: every edge has two sides. -/
theorem two_mul_eulerCharacteristic {X : Type} [TopologicalSpace X] [T2Space X] {ι : Type}
    [Fintype ι] (P : PolygonPresentation X ι) : 2 * eulerCharacteristic X =
      2 * P.vertexSet.ncard - (∑ i, P.sides i : ℕ) + 2 * Fintype.card ι := by
  have h := NormalSurfaces.two_mul_eulerCharacteristic_carrier (P := P) univ
  have hX : NormalSurfaces.carrier P univ = univ := eq_univ_of_forall fun y => by
    obtain ⟨i, z, hz, hy⟩ := P.cover y
    exact ⟨i, mem_univ i, z, hz, hy⟩
  have h1 : NormalSurfaces.cornerSet P univ = P.vertexSet := by
    ext y
    simp [NormalSurfaces.cornerSet, PolygonPresentation.vertexSet]
  have h2 : {s : P.Side | s.1 ∈ univ}.ncard = ∑ i, P.sides i := by
    simp [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h3 : {s : P.Side | s.1 ∈ univ ∧ (P.partner s).1 ∉ univ}.ncard = 0 := by simp
  rw [eulerCharacteristic_eq_of_homeomorph ((Homeomorph.setCongr hX).trans (Homeomorph.Set.univ X)),
    h1, h2, h3, ncard_univ, Nat.card_eq_fintype_card] at h
  simpa using h

/-- **The Euler characteristic of a surface made of pieces** is that of its cells. -/
theorem hasEulerCharacteristic_of_hasPieceCoordinates [Fintype τ] (h : g.HasPieceCoordinates S x)
    (hrev : g.HasNoReversedEdge) (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    g.HasEulerCharacteristic x (eulerCharacteristic S) := by
  have := g.t2Space_space
  obtain ⟨P, hsides, hV, -⟩ := h.exists_cell_presentation hoct
  have hA : ∑ i : Σ t : τ, Σ k : Fin 10, Fin (x (t, k)), P.sides i =
      ∑ t, ∑ a, ∑ b, arcSum x (t, a) b := by
    rw [hsides, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [arcSum, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← Finset.sum_mul, sum_arcNumber_eq_pieceSides]
    rw [mul_comm]
  have hF : Fintype.card (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) = ∑ p, x p := by
    simp [Fintype.card_sigma, Fintype.sum_prod_type]
  have h2 := two_mul_eulerCharacteristic P
  rw [hA, hF, h.surfaceWeight_eq_coordinateWeight hrev hV] at h2
  rw [HasEulerCharacteristic, eulerTwice, h2]
  push_cast
  ring

/-- A connected surface stays connected when finitely many points are removed. -/
theorem isPreconnected_compl_of_finite {X : Type*} [TopologicalSpace X] [T2Space X]
    [PreconnectedSpace X] (hX : ∀ x : X, ∃ e : OpenPartialHomeomorph ℂ X, x ∈ e.target)
    {F : Set X} (hF : F.Finite) : IsPreconnected Fᶜ := by
  choose e he using hX
  let _ : ChartedSpace ℂ X :=
    { atlas := range fun x => (e x).symm
      chartAt := fun x => (e x).symm
      mem_chart_source := he
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  rw [compl_eq_univ_sdiff]
  refine Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ)) ?_ isOpen_univ isPreconnected_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) hF
  rw [Complex.rank_real_complex]
  norm_num

/-- **A surface made of pieces is connected exactly when its coordinates are.** -/
theorem connectedSpace_iff_isConnectedCoordinates [Finite τ] (h : g.HasPieceCoordinates S x)
    (hoct : ∀ t, ∑ o : Fin 3, x (t, o.natAdd 7) ≤ 1) :
    ConnectedSpace S ↔ g.IsConnectedCoordinates x := by
  refine ⟨fun hS => ?_, fun hcon => isConnected_iff_connectedSpace.1
    (NormalSurfaces.isConnected_of_hasPieceCoordinates h hcon hoct)⟩
  have := Fintype.ofFinite τ
  have := g.t2Space_space
  obtain ⟨P, -, -, hadj⟩ := h.exists_cell_presentation hoct
  obtain ⟨y⟩ : Nonempty S := inferInstance
  obtain ⟨i₀, -⟩ := P.cover y
  have : Nonempty (Σ t : τ, Σ k : Fin 10, Fin (x (t, k))) := ⟨i₀⟩
  obtain ⟨-, hall⟩ := P.isConnected_of_isPreconnected_compl_vertexSet
    (isPreconnected_compl_of_finite (NormalSurfaces.exists_planeChart_of_hasPieceCoordinates h)
      P.finite_vertexSet)
  refine ⟨⟨(i₀.1, i₀.2.1), i₀.2.2.pos⟩, fun p q hp hq => ?_⟩
  exact (hall ⟨p.1, p.2.1, p.2.2, hp⟩ ⟨q.1, q.2.1, q.2.2, hq⟩).lift
    (fun i => (i.1, i.2.1, (i.2.2 : ℕ))) fun i j hij => (hadj i j).1 hij

section NormalSurface

open TuraevViro TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {g : TetrahedralGluing T.Tet}

/-- A gluing with the same pairings has no reversed edge if there is none. -/
theorem hasNoReversedEdge_of_not_hasReversedEdge (hg : T.HasSamePairings g)
    (hT : ¬T.HasReversedEdge) : g.HasNoReversedEdge := by
  suffices ∀ x y, Relation.EqvGen g.PairGlued x y → Relation.EqvGen T.DirectedEdgeStep x y from
    fun t i j hij h => hT ⟨t, i, j, hij, this _ _ (Quot.eqvGen_exact h)⟩
  intro x y h
  induction h with
  | refl x => exact .refl x
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih ih' => exact .trans _ _ _ ih ih'
  | rel x y h =>
    obtain ⟨a, hi, hj, rfl⟩ := h
    obtain ⟨⟨f, s⟩, hf⟩ := T.side.surjective (x.1, a)
    obtain ⟨hf₁, hf₂⟩ := Prod.ext_iff.1 hf
    cases s
    · rw [← hf, (hg f).1, (hg f).2]
      exact .rel _ _ ⟨f, hf₁.symm, fun h => hi (hf₂.symm.trans h.symm),
        fun h => hj (hf₂.symm.trans h.symm), rfl⟩
    · have hp : g.partner (x.1, a) = T.side (f, false) := by
        rw [← hf, ← (hg f).1, g.partner_partner]
      have hv : g.vertexMap (x.1, a) = (T.perm f)⁻¹ := by
        rw [← hf, ← (hg f).1, g.vertexMap_partner, (hg f).2]
      rw [hp, hv]
      have key : ∀ k, a ≠ k → (T.perm f)⁻¹ k ≠ (T.side (f, false)).2 := fun k hk h => by
        rw [Equiv.Perm.inv_eq_iff_eq, T.perm_apex] at h
        exact hk (hf₂.symm.trans h.symm)
      refine .symm _ _ (.rel _ _ ⟨f, rfl, key _ hi, key _ hj, ?_⟩)
      refine Prod.ext hf₁.symm (Prod.ext ?_ ?_) <;> simp

/-- There is no octagon in a normal surface. -/
theorem sum_octagons_le_one (N : T.NormalSurface) (t : T.Tet) :
    ∑ o : Fin 3, N.pieceCoordinates (t, o.natAdd 7) ≤ 1 := by
  simp [N.pieceCoordinates_octagon]

/-- **The Euler characteristic of a realised normal surface** is the number of its points on edges
less that of its arcs in faces plus that of its discs. -/
theorem eulerCharacteristic_eq_eulerChar (hg : T.HasSamePairings g) (hT : ¬T.HasReversedEdge)
    (N : T.NormalSurface) {S : Set g.space} (h : g.HasPieceCoordinates S N.pieceCoordinates) :
    eulerCharacteristic S = N.eulerChar := by
  have hrev := hasNoReversedEdge_of_not_hasReversedEdge hg hT
  have hχ := hasEulerCharacteristic_of_hasPieceCoordinates h hrev (sum_octagons_le_one N)
  rw [Published3.Links.PieceCounts.hasEulerCharacteristic_iff hrev
    (g.arcSum_eq_of_hasPieceCoordinates h),
    Published3.NormalSurface.eulerCharacteristic_pieceCoordinates hg] at hχ
  exact_mod_cast hχ.symm

/-- **A realised normal surface is connected** exactly when any two of its discs are joined by a
chain of discs that share arcs. -/
theorem connectedSpace_iff_isConnected (hg : T.HasSamePairings g) (N : T.NormalSurface)
    {S : Set g.space} (h : g.HasPieceCoordinates S N.pieceCoordinates) :
    ConnectedSpace S ↔ N.IsConnected :=
  (connectedSpace_iff_isConnectedCoordinates h (sum_octagons_le_one N)).trans
    (isConnectedCoordinates_iff N hg)

end NormalSurface

end ComparisonTheorems.NormalEfficiency

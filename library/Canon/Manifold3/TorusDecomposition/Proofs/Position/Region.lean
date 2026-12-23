/-
The region cut off by a returning piece, in a manifold that may have boundary.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Position.OneSided
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceMultiplicity
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PiecePush
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Region
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.RimRegion

/-!
# The region cut off by a returning piece

Let a second surface cross a collared surface in a manifold with or without boundary, and let
each vertex of the tree of the first surface have two neighbours.  Then a piece of the second off
the first, with its paths between rim points homotopic into the first, cuts off a compact region
as in the sides of Waldhausen's proof.  If no component of the first surface is swallowed by it,
the part of the first surface in that region is connected and carries those paths.  The two
neighbours replace the boundary, which the surfaces there reach, and the absence of boundary in
the closed case.

## Main results

* `NormalSurfaces.TorusPosition.piece_of_path_in_closure`: paths in the closure of a one-sided
  piece from the rim into the piece lead to the end of their edge on its side.
* `NormalSurfaces.TorusPosition.sheet_at_edge`
* `NormalSurfaces.TorusPosition.exists_pieceRegion_of_neighbours`
* `NormalSurfaces.TorusPosition.exists_path_homotopic_into_rimRegion_of_neighbours`
-/

noncomputable section

open Set Topology Filter Canon
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open scoped unitInterval Topology.Homotopy

namespace NormalSurfaces.TorusPosition

/-- Removing a closed set from a locally path connected set keeps it locally path connected. -/
theorem locallyPathConnectedSpace_sdiff {M : Type*} [TopologicalSpace M] {T S : Set M}
    [LocallyPathConnectedSpace T] (hS : IsClosed S) : LocallyPathConnectedSpace ↥(T \ S) := by
  have h : IsOpenEmbedding (inclusion (sdiff_subset : T \ S ⊆ T)) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert hS.isOpen_compl.preimage (continuous_subtype_val : Continuous (Subtype.val : T → M))
      using 1
    exact Set.ext fun z => ⟨fun h => h.2, fun h => ⟨z.2, h⟩⟩
  exact h.locallyPathConnectedSpace

/-- The left edge of a square is homotopic to the other three. -/
theorem square_homotopic {M : Type*} [TopologicalSpace M] (H : C(I × I, M)) {a b c d : M}
    (left : Path a b) (bot : Path a c) (right : Path c d) (top : Path b d)
    (hl : ∀ u, left u = H (0, u)) (hb : ∀ u, bot u = H (u, 0)) (hr : ∀ u, right u = H (1, u))
    (ht : ∀ u, top u = H (u, 1)) :
    qmk left = ((qmk bot).trans (qmk right)).trans (qmk top).symm := by
  let G : C(ℝ × ℝ, M) := H.comp ⟨fun p => (projIcc 0 1 zero_le_one p.1,
    projIcc 0 1 zero_le_one p.2), by fun_prop⟩
  obtain rfl : G (0, 0) = a := by rw [← left.source, hl]; simp [G]
  obtain rfl : G (0, 1) = b := by rw [← left.target, hl]; simp [G]
  obtain rfl : G (1, 0) = c := by rw [← bot.target, hb]; simp [G]
  obtain rfl : G (1, 1) = d := by rw [← right.target, hr]; simp [G]
  let L : Path ((0 : ℝ), (0 : ℝ)) (0, 1) := ⟨⟨fun u => (0, u), by fun_prop⟩, by simp, by simp⟩
  let B : Path ((0 : ℝ), (0 : ℝ)) (1, 0) := ⟨⟨fun u => (u, 0), by fun_prop⟩, by simp, by simp⟩
  let R : Path ((1 : ℝ), (0 : ℝ)) (1, 1) := ⟨⟨fun u => (1, u), by fun_prop⟩, by simp, by simp⟩
  let U : Path ((0 : ℝ), (1 : ℝ)) (1, 1) := ⟨⟨fun u => (u, 1), by fun_prop⟩, by simp, by simp⟩
  have key := (SimplyConnectedSpace.paths_homotopic L ((B.trans R).trans U.symm)).map G
  rw [show left = L.map G.continuous from Path.ext (funext fun u => by simp [hl, G, L]),
    show bot = B.map G.continuous from Path.ext (funext fun u => by simp [hb, G, B]),
    show right = R.map G.continuous from Path.ext (funext fun u => by simp [hr, G, R]),
    show top = U.map G.continuous from Path.ext (funext fun u => by simp [ht, G, U]),
    Path.Homotopic.Quotient.eq.2 key, ← Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans, Path.map_trans,
    Path.map_trans, Path.map_symm]

variable {M : Type} [TopologicalSpace M] [T2Space M] [LocallyPathConnectedSpace M]

/-- A path in the closure of a one-sided piece from the rim to a point of the piece leads to the
end, on the side of the piece, of the edge of its start. -/
theorem piece_of_path_in_closure {D : TwoSidedCut M} {T E : Set M}
    (C : SideCrossing D.surface T E) (hT : IsClosed T) [LocallyPathConnectedSpace T]
    [LocallyPathConnectedSpace ↥(T \ D.surface)] {y₀ : M} {a : ℝ} (ha : a ≠ 0)
    (hside : ∀ p ∈ C.rim (pathComponentIn (T \ D.surface) y₀), ∀ᶠ y in 𝓝 (p : M),
      y ∈ pathComponentIn (T \ D.surface) y₀ →
        ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2)
    {z w : M} (hz : z ∈ D.surface) (hw : w ∈ pathComponentIn (T \ D.surface) y₀)
    (ω : Path z w) (hω : ∀ t, ω t ∈ closure (pathComponentIn (T \ D.surface) y₀))
    {x₀ : M} (q : Quotient x₀ z) :
    Piece.of (W := D.surfaceᶜ) (pathComponentIn_subset hw).2 (q.trans (qmk ω)) =
      D.side ha (Piece.of hz q) := by
  set S := D.surface
  set P := pathComponentIn (T \ S) y₀
  set K := closure P
  have hPS : ∀ {y}, y ∈ P → y ∈ Sᶜ := fun hy => (pathComponentIn_subset hy).2
  obtain ⟨Φ, hΦ, hΦ0, hΦP, hΦpos⟩ := C.exists_push hT D.isCompact.isClosed ⟨D, a, rfl, ha, hside⟩
  have hzK : z ∈ K := ω.source ▸ hω 0
  have hzT : z ∈ T := closure_minimal (fun y hy => (pathComponentIn_subset hy).1) hT hzK
  let χ : C(I, M) := ⟨fun s => Φ (s, z), hΦ.comp_continuous (by fun_prop)
    fun _ => ⟨trivial, hzK⟩⟩
  have hev : ∀ᶠ s in 𝓝 (0 : I), χ s ∈ range D.collar ∧
      (χ s ∈ P → ∀ h : χ s ∈ range D.collar, 0 < a * (D.coord ⟨χ s, h⟩).2) :=
    (χ.continuous.tendsto' 0 _ (hΦ0 z)).eventually
      ((Filter.eventually_mem_set.2 (D.isOpenEmbedding.isOpen_range.mem_nhds
        (D.surface_subset_range hz))).and (hside ⟨z, hz, hzT⟩ hzK))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hev
  let t₁ : I := ⟨min (r / 2) 1, le_min (half_pos hr).le zero_le_one, min_le_right _ _⟩
  have ht₁ : 0 < (t₁ : ℝ) := lt_min (half_pos hr) one_pos
  have hnear : ∀ u : I, χ (t₁ * u) ∈ range D.collar ∧
      (χ (t₁ * u) ∈ P → ∀ h : χ (t₁ * u) ∈ range D.collar, 0 < a * (D.coord ⟨_, h⟩).2) :=
    fun u => by
      refine hr' ?_
      rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, Set.Icc.coe_mul,
        abs_of_nonneg (mul_nonneg t₁.2.1 u.2.1)]
      calc (t₁ : ℝ) * u ≤ t₁ := mul_le_of_le_one_right t₁.2.1 u.2.2
        _ ≤ r / 2 := min_le_left _ _
        _ < r := half_lt_self hr
  let H : C(I × I, M) := ⟨fun p => Φ (t₁ * p.1, ω p.2),
    hΦ.comp_continuous (by fun_prop) fun p => ⟨trivial, hω p.2⟩⟩
  let bot : Path z (Φ (t₁, z)) :=
    ⟨⟨fun u => χ (t₁ * u), by fun_prop⟩, by simp [χ, hΦ0], by simp [χ]⟩
  let right : Path (Φ (t₁, z)) (Φ (t₁, w)) :=
    ⟨⟨fun u => Φ (t₁, ω u), hΦ.comp_continuous (by fun_prop) fun u => ⟨trivial, hω u⟩⟩,
      by simp, by simp⟩
  let top : Path w (Φ (t₁, w)) :=
    ⟨⟨fun u => Φ (t₁ * u, w), hΦ.comp_continuous (by fun_prop) fun u =>
      ⟨trivial, subset_closure hw⟩⟩, by simp [hΦ0], by simp⟩
  have hsq := square_homotopic H ω bot right top (fun u => by simp [H, hΦ0])
    (fun u => by simp [H, bot, χ]) (fun u => by simp [H, right]) (fun u => by simp [H, top])
  have hy : Φ (t₁, z) ∈ P := hΦpos t₁ ht₁ z hzK
  have hbotR : ∀ u, bot u ∈ range D.collar := fun u => (hnear u).1
  have hyR : Φ (t₁, z) ∈ range D.collar := bot.target ▸ hbotR 1
  have hpos : 0 < a * (D.coord ⟨Φ (t₁, z), hyR⟩).2 := by
    have h := (hnear 1).2
    simp only [χ, mul_one, ContinuousMap.coe_mk] at h
    exact h hy hyR
  have hend : ∀ {u : M} (hu : u ∈ Sᶜ) (he : u = D.collar ((D.coord ⟨_, hyR⟩).1,
      (D.coord ⟨_, hyR⟩).2)) (ζ : Path z u), (∀ t, ζ t ∈ range D.collar) →
      Piece.of hu (q.trans (qmk ζ)) = D.side ha (Piece.of hz q) := by
    rintro _ hu rfl ζ hζ
    exact D.of_trans_collar hz ha (fun h => by rw [h, mul_zero] at hpos; exact hpos.false)
      hpos ζ hζ q
  rw [hsq, ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc,
    Piece.of_trans (W := Sᶜ) (hPS (hΦpos t₁ ht₁ w (subset_closure hw))) _ _ top.symm
      fun u => hPS (hΦP _ w hw),
    Piece.of_trans (W := Sᶜ) (hPS hy) _ _ right fun u => hPS (hΦpos t₁ ht₁ _ (hω u))]
  exact hend (hPS hy) (D.collar_coord ⟨_, hyR⟩).symm bot hbotR

variable {X : Type*} [TopologicalSpace X]

/-- In a covering, let the loops at the start stay in the surface and let each path to a point of
a closed set be a loop in the surface followed by a path in the surface or in the closed piece.
Then the loops fix the edge of the start and the closed set lies at that edge and at its end on
the side of the piece. -/
theorem sheet_at_edge {D : TwoSidedCut M} {T E : Set M} (C : SideCrossing D.surface T E)
    (hT : IsClosed T) [LocallyPathConnectedSpace T]
    [LocallyPathConnectedSpace ↥(T \ D.surface)] {y₀ : M} {a : ℝ} (ha : a ≠ 0)
    (hside : ∀ p ∈ C.rim (pathComponentIn (T \ D.surface) y₀), ∀ᶠ y in 𝓝 (p : M),
      y ∈ pathComponentIn (T \ D.surface) y₀ →
        ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2)
    (hpaths : ∀ z ∈ closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (T \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ D.surface) ∧ θ.Homotopic η)
    {π : X → M} (hπc : Continuous π) {x₁ : X} (hx₁ : π x₁ ∈ D.surface)
    (hloop : ∀ Γ : Path x₁ x₁, ∃ η : Path (π x₁) (π x₁), (∀ t, η t ∈ D.surface) ∧
      qmk (Γ.map hπc) = qmk η)
    {Sig : Set X}
    (hsig : ∀ x ∈ Sig, ∀ Γ : Path x₁ x, ∃ (η : Path (π x₁) (π x₁)) (ω : Path (π x₁) (π x)),
      (∀ t, η t ∈ D.surface) ∧ ((∀ t, ω t ∈ D.surface) ∨
        ∀ t, ω t ∈ closure (pathComponentIn (T \ D.surface) y₀)) ∧
      qmk (Γ.map hπc) = (qmk η).trans (qmk ω)) :
    (∀ Γ : Path x₁ x₁, (FundamentalGroup.fromPath (qmk (Γ.map hπc))) •
        Piece.of hx₁ (qmk (Path.refl _)) = Piece.of hx₁ (qmk (Path.refl _))) ∧
      (∀ x ∈ Sig, ∀ (h : π x ∈ D.surface) (Γ : Path x₁ x),
        Piece.of h (qmk (Γ.map hπc)) = Piece.of hx₁ (qmk (Path.refl _))) ∧
      ∀ x ∈ Sig, ∀ (h : π x ∉ D.surface) (Γ : Path x₁ x),
        Piece.of (W := D.surfaceᶜ) h (qmk (Γ.map hπc)) =
          D.side ha (Piece.of hx₁ (qmk (Path.refl _))) := by
  set S := D.surface
  set K := closure (pathComponentIn (T \ S) y₀)
  have hofS : ∀ {u} (hu : u ∈ S) (η : Path (π x₁) u), (∀ t, η t ∈ S) →
      Piece.of hu (qmk η) = Piece.of hx₁ (qmk (Path.refl _)) := fun hu η hη => by
    refine Eq.trans ?_ (Piece.of_trans hx₁ hu (qmk (Path.refl _)) η hη)
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
  refine ⟨fun Γ => ?_, fun x hx h Γ => ?_, fun x hx h Γ => ?_⟩
  · refine (inv_smul_eq_iff.1 ?_).symm
    rw [Piece.smul_of, inv_inv, Path.Homotopic.Quotient.mk_refl,
      Path.Homotopic.Quotient.trans_refl]
    obtain ⟨η, hη, he⟩ := hloop Γ
    show Piece.of hx₁ (qmk (Γ.map hπc)) = _
    rw [he]
    exact hofS hx₁ η hη
  · obtain ⟨η, ω, hη, hω, he⟩ := hsig x hx Γ
    obtain ⟨ω', hω', hωe⟩ : ∃ ω' : Path (π x₁) (π x), (∀ t, ω' t ∈ S) ∧ qmk ω = qmk ω' := by
      rcases hω with hω | hω
      · exact ⟨ω, hω, rfl⟩
      · obtain ⟨ω', hω', hh⟩ := hpaths _ ⟨by simpa using hω 0, hx₁⟩ _
          ⟨by simpa using hω 1, h⟩ ω hω
        exact ⟨ω', hω', Path.Homotopic.Quotient.eq.2 hh⟩
    rw [he, hωe, Piece.of_trans hx₁ h _ ω' hω']
    exact hofS hx₁ η hη
  · obtain ⟨η, ω, hη, hω, he⟩ := hsig x hx Γ
    rcases hω with hω | hω
    · exact absurd (by simpa using hω 1) h
    have hxP : π x ∈ pathComponentIn (T \ S) y₀ :=
      SideCrossing.closure_piece_sdiff_subset hT D.isCompact.isClosed
        ⟨by simpa using hω 1, h⟩
    rw [he, piece_of_path_in_closure C hT ha hside hx₁ hxP ω hω, hofS hx₁ η hη]

omit [T2Space M] [LocallyPathConnectedSpace M] in
/-- Over a lift of a piece and a set over the surface which contains the lifted rim, a path from
the lifted start to a point of either is homotopic, downstairs, to a path in the surface or in the
closed piece. -/
theorem exists_path_in_surface_or_piece {S P : Set M} {π : X → M} (hπc : Continuous π)
    {G : M → X} (hG : ContinuousOn G (closure P)) (hπG : ∀ z ∈ closure P, π (G z) = z)
    (hGP : ∀ x ∈ G '' P, ∀ y ∈ G '' P, ∀ Γ : Path x y,
      ∃ Γ' : Path x y, (∀ t, Γ' t ∈ G '' P) ∧ Γ.Homotopic Γ')
    {A : Set X} (hAS : A ⊆ π ⁻¹' S) (hKA : ∀ z ∈ closure P ∩ S, G z ∈ A)
    (hApaths : ∀ x ∈ A, ∀ y ∈ A, ∀ Γ : Path x y,
      ∃ Γ' : Path x y, (∀ t, Γ' t ∈ A) ∧ Γ.Homotopic Γ')
    (hKS : ∀ y ∈ closure P, y ∉ S → y ∈ P) {z₁ w₁ : M} (hz₁ : G z₁ ∈ A) (hw₁ : w₁ ∈ P)
    (χ : Path z₁ w₁) (hχ : ∀ t, χ t ∈ closure P) {x : X} (hx : x ∈ G '' closure P ∪ A)
    (Γ : Path (G z₁) x) :
    ∃ ω : Path (π (G z₁)) (π x), ((∀ t, ω t ∈ S) ∨ ∀ t, ω t ∈ closure P) ∧
      qmk (Γ.map hπc) = qmk ω := by
  by_cases hA : x ∈ A
  · obtain ⟨Γ', hΓ', hh⟩ := hApaths _ hz₁ x hA Γ
    exact ⟨Γ'.map hπc, .inl fun t => hAS (hΓ' t),
      Path.Homotopic.Quotient.eq.2 (hh.map ⟨π, hπc⟩)⟩
  obtain ⟨w, hw, rfl⟩ := hx.resolve_right hA
  have hwP : w ∈ P := hKS w hw fun h => hA (hKA w ⟨hw, h⟩)
  let lft : Path (G z₁) (G w₁) :=
    ⟨⟨fun s => G (χ s), hG.comp_continuous χ.continuous hχ⟩, congrArg G χ.source,
      congrArg G χ.target⟩
  obtain ⟨Γ', hΓ', hh⟩ := hGP _ (mem_image_of_mem G hw₁) _ (mem_image_of_mem G hwP)
    (lft.symm.trans Γ)
  refine ⟨(lft.trans Γ').map hπc, .inr fun t => ?_, ?_⟩
  · simp only [Path.map_coe, Function.comp_apply, Path.trans_apply]
    split_ifs
    · show π (G (χ _)) ∈ closure P
      rw [hπG _ (hχ _)]
      exact hχ _
    · obtain ⟨v, hv, he⟩ := hΓ' ⟨2 * (t : ℝ) - 1, _⟩
      rw [← he, hπG v (subset_closure hv)]
      exact subset_closure hv
  · refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map ?_ ⟨π, hπc⟩)
    rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.eq.2 hh]
    simp [← Path.Homotopic.Quotient.trans_assoc]

/-- A returning piece cuts off a compact region: the closure of a connected open set off both
surfaces, one side of the piece and of the first surface, one quadrant along the rim, in which
paths between points of the closed piece are homotopic into it. -/
theorem exists_pieceRegion_of_neighbours [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x))
    {D D' : TwoSidedCut M} (C : SideCrossing D.surface D'.surface (manifoldBoundary 3 M))
    (hSinj : IsPi1Injective D.surface)
    (hbig : ∀ (b : M) {v w : Piece b D.surfaceᶜ}, (D.graph b).Adj v w →
      ∃ w', (D.graph b).Adj v w' ∧ w' ≠ w)
    (hT : IsTopologicalManifoldWithBoundary 2 D'.surface)
    (hTE : D'.surface ∩ manifoldBoundary 3 M ⊆ D.surface) {y₀ : M}
    (hy₀ : y₀ ∈ D'.surface \ D.surface) {a : ℝ} (ha : a ≠ 0)
    (hside : ∀ p ∈ C.rim (pathComponentIn (D'.surface \ D.surface) y₀), ∀ᶠ y in 𝓝 (p : M),
      y ∈ pathComponentIn (D'.surface \ D.surface) y₀ →
        ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2)
    (hpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ D.surface) ∧ θ.Homotopic η)
    {z₁ : M} (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface) :
    let P := pathComponentIn (D'.surface \ D.surface) y₀
    let S := D.surface
    ∃ W : Set M, IsCompact W ∧
      IsOpen (W \ (S ∪ closure P)) ∧ IsPreconnected (W \ (S ∪ closure P)) ∧
      (W \ (S ∪ closure P)).Nonempty ∧ closure (W \ (S ∪ closure P)) = W ∧
      W \ (S ∪ closure P) ⊆ manifoldInterior 3 M ∧
      closure P ⊆ W ∧ W ∩ manifoldBoundary 3 M ⊆ closure P ∩ S ∧
      (∀ y ∈ P, ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in 𝓝 y,
        (u ∈ W ↔ ∃ h : u ∈ range D'.collar, 0 ≤ c * (D'.coord ⟨u, h⟩).2)) ∧
      (∀ s ∈ W ∩ S, s ∉ closure P → ∀ᶠ u in 𝓝 s,
        (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2)) ∧
      (∀ s ∈ S, ∀ᶠ u in 𝓝 s, u ∈ W → ∀ h : u ∈ range D.collar,
        0 ≤ a * (D.coord ⟨u, h⟩).2) ∧
      (∀ p ∈ C.rim P, ∃ G ∈ 𝓝 p, ∃ ε : ℝ, 0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧
        ((p : M) ∈ manifoldBoundary 3 M → 0 < s ∧ 0 < t) ∧
        ∀ q : SideCrossingDomain S D'.surface (manifoldBoundary 3 M),
          q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
            (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
            (C.tube q ∈ closure P ↔ q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
            (C.tube q ∈ W ∩ S ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2)) ∧
      ∀ z ∈ closure P, ∀ z' ∈ closure P, ∀ η : Path z z', (∀ u, η u ∈ W) →
        ∃ θ : Path z z', (∀ u, θ u ∈ closure P) ∧ η.Homotopic θ := by
  intro P S
  classical
  let T := D'.surface
  let K := closure P
  have hP : C.IsOneSided P := ⟨D, a, rfl, ha, hside⟩
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := D.locallyPathConnectedSpace_surface
  have := hT.locallyPathConnectedSpace
  have hTc : IsClosed T := D'.isCompact.isClosed
  have hSc : IsClosed S := D.isCompact.isClosed
  have : LocallyPathConnectedSpace ↥(T \ S) := locallyPathConnectedSpace_sdiff hSc
  have hPS : ∀ {y}, y ∈ P → y ∉ S := fun hy => (pathComponentIn_subset hy).2
  have hKS : ∀ {y}, y ∈ K → y ∉ S → y ∈ P := fun {y} hy hyS =>
    SideCrossing.closure_piece_sdiff_subset hTc hSc ⟨hy, hyS⟩
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (b : M) (l : Path b b), range l ⊆ N →
      l.Homotopic (Path.refl b) :=
    letI := hM.atlas
    fun x => exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  obtain ⟨V⟩ := exists_pieceEnclosure hM hπ₂ C hSinj hT hTE hy₀ ha hside hpaths hz₁
  suffices key : (∀ x ∈ V.region, V.proj x ∉ S) ∧
      (∀ q, V.proj q ∈ S → ∀ᶠ x in 𝓝 q, x ∈ V.region →
        ∀ h : V.proj x ∈ range D.collar, 0 < a * (D.coord ⟨V.proj x, h⟩).2) ∧
      ∀ u ∉ S, ∃ b, JoinedIn Sᶜ u b ∧ b ∉ V.proj '' V.region from
    V.exists_region hM rfl C hT hTE hy₀ hP ha hside key.1 key.2.1 key.2.2
  obtain ⟨X, π, G, A, Δ, hπ, _, _, hG, hπG, hGP, hAc, hAS, hKA, -, hApaths, hΔc, hdis, hΔloc, -,
    -⟩ := V
  dsimp only
  have : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hπ.isLocalHomeomorph
  have hπc := hπ.continuous
  set x₁ := G z₁
  have hx₁ : π x₁ ∈ S := by rw [hπG z₁ hz₁.1]; exact hz₁.2
  have hx₁A : x₁ ∈ A := hKA z₁ hz₁
  set Sig : Set X := G '' K ∪ A
  have hKT : K ⊆ T := hTc.closure_subset_iff.2 fun y hy => (pathComponentIn_subset hy).1
  have hSig : IsClosed Sig := (((D'.isCompact.of_isClosed_subset isClosed_closure hKT
    ).image_of_continuousOn hG).isClosed).union hAc
  -- a path in the closed piece from the start into the piece, and its lift
  obtain ⟨Φ, hΦ, hΦ0, -, hΦpos⟩ := C.exists_push hTc hSc hP
  have hΦK : ∀ s, Φ (s, z₁) ∈ K := fun s => by
    rcases s.2.1.eq_or_lt with h | h
    · rw [show s = 0 from Subtype.ext h.symm, hΦ0]
      exact hz₁.1
    · exact subset_closure (hΦpos s h _ hz₁.1)
  have hy₁ : Φ (1, z₁) ∈ P := hΦpos 1 (by simp) _ hz₁.1
  let χ : Path z₁ (Φ (1, z₁)) :=
    ⟨⟨fun s => Φ (s, z₁), hΦ.comp_continuous (by fun_prop) fun _ => ⟨trivial, hz₁.1⟩⟩,
      hΦ0 z₁, rfl⟩
  have hsig : ∀ x ∈ Sig, ∀ Γ : Path x₁ x, ∃ (η : Path (π x₁) (π x₁)) (ω : Path (π x₁) (π x)),
      (∀ t, η t ∈ S) ∧ ((∀ t, ω t ∈ S) ∨ ∀ t, ω t ∈ K) ∧
      qmk (Γ.map hπc) = (qmk η).trans (qmk ω) := fun x hx Γ => by
    obtain ⟨ω, hω, he⟩ := exists_path_in_surface_or_piece hπc hG hπG hGP hAS hKA hApaths
      (fun _ => hKS) hx₁A hy₁ χ (fun s => hΦK s) hx Γ
    exact ⟨Path.refl _, ω, fun _ => hx₁, hω, by
      rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans, he]⟩
  have hloop : ∀ Γ : Path x₁ x₁, ∃ η : Path (π x₁) (π x₁), (∀ t, η t ∈ S) ∧
      qmk (Γ.map hπc) = qmk η := fun Γ => by
    obtain ⟨Γ', hΓ', hh⟩ := hApaths x₁ hx₁A x₁ hx₁A Γ
    exact ⟨Γ'.map hπc, fun t => hAS (hΓ' t), Path.Homotopic.Quotient.eq.2 (hh.map ⟨π, hπc⟩)⟩
  obtain ⟨hloops, hedge, hvertex⟩ :=
    sheet_at_edge C hTc ha hside hpaths hπc hx₁ hloop hsig
  obtain ⟨hvert, hfar⟩ :=
    D.enclosed_at_vertex hloc hπ ha (hbig _) hloops hΔc hdis hSig hΔloc hedge hvertex
  have hSigP : ∀ x ∈ Sig, π x ∉ S → π x ∈ P ∧ x = G (π x) := fun x hx hxS => by
    rcases hx with ⟨z, hz, rfl⟩ | hx
    · rw [hπG z hz] at hxS ⊢
      exact ⟨hKS hz hxS, rfl⟩
    · exact absurd (hAS hx) hxS
  have hθ : ∀ u, u ≠ 1 → χ.symm u ∈ P := fun u hu => hΦpos _ (by
    refine lt_of_le_of_ne (unitInterval.symm u).2.1 fun h => hu (Subtype.ext ?_)
    have : ((unitInterval.symm u : I) : ℝ) = 0 := congrArg Subtype.val h.symm
    rw [unitInterval.coe_symm_eq] at this
    show (u : ℝ) = 1
    linarith) _ hz₁.1
  have hmiss : ∀ x ∈ Δ, π x ∉ P := D.notMem_piece_of_enclosed hloc hπ ha (hbig _) hloops hΔc hdis
    hSig hΔloc hedge hvertex (isPathConnected_pathComponentIn hy₀) (fun _ hy => hPS hy)
    (hG.mono subset_closure) (fun w hw => hπG w (subset_closure hw))
    (fun w hw => .inl (mem_image_of_mem G (subset_closure hw))) hSigP hz₁.2 χ.symm hθ
    fun γ hγ0 hγ => by
      have h : ⇑γ = fun u => G (χ.symm u) := hπ.eq_of_comp_eq γ.continuous
        (hG.comp_continuous χ.symm.continuous fun u => hΦK _)
        (funext fun u => (hγ u).trans (hπG _ (hΦK _)).symm) 0 (by rw [hγ0, χ.symm.source])
      exact .inl ⟨χ.symm 1, hΦK _, (congrFun h 1).symm⟩
  refine ⟨fun x hx => (hvert x hx).1, hfar, fun u hu => ?_⟩
  by_cases hU : ∃ x ∈ Δ, JoinedIn Sᶜ u (π x)
  · obtain ⟨x, hx, hux⟩ := hU
    obtain ⟨hxS, hxv⟩ := hvert x hx
    let Γ := PathConnectedSpace.somePath x₁ x
    have hlftS : π (G (Φ (1, z₁))) ∉ S := by rw [hπG _ (subset_closure hy₁)]; exact hPS hy₁
    have he := hvertex _ (.inl (mem_image_of_mem G (subset_closure hy₁))) hlftS
      (PathConnectedSpace.somePath _ _)
    obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 ((hxv Γ).trans he.symm)
    refine ⟨Φ (1, z₁), hux.trans ⟨η.cast rfl (hπG _ (subset_closure hy₁)).symm, hη⟩, ?_⟩
    rintro ⟨x', hx', e⟩
    exact hmiss x' hx' (e.symm ▸ hy₁)
  · exact ⟨u, JoinedIn.refl hu, fun ⟨x, hx, e⟩ => hU ⟨x, hx, e.symm ▸ JoinedIn.refl hu⟩⟩

/-- The part of the first surface in the region of a returning piece is path connected and each
path in the closed piece between rim points is homotopic into it, when each point of the first
surface is joined in it to a point that is in the region only in the closed piece. -/
theorem exists_path_homotopic_into_rimRegion_of_neighbours [ConnectedSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x))
    {D D' : TwoSidedCut M} (C : SideCrossing D.surface D'.surface (manifoldBoundary 3 M))
    (hSm : IsTopologicalManifoldWithBoundary 2 D.surface)
    (hbig : ∀ (b : M) {v w : Piece b D.surfaceᶜ}, (D.graph b).Adj v w →
      ∃ w', (D.graph b).Adj v w' ∧ w' ≠ w)
    (hTm : IsTopologicalManifoldWithBoundary 2 D'.surface)
    {y₀ : M} (hy₀ : y₀ ∈ D'.surface \ D.surface) {a : ℝ} (ha : a ≠ 0)
    (hside : ∀ p ∈ C.rim (pathComponentIn (D'.surface \ D.surface) y₀), ∀ᶠ y in 𝓝 (p : M),
      y ∈ pathComponentIn (D'.surface \ D.surface) y₀ →
        ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2)
    (hKinj : IsPi1Injective (closure (pathComponentIn (D'.surface \ D.surface) y₀)))
    {W : Set M} (hW : IsCompact W)
    (hclU : closure (W \ (D.surface ∪ closure (pathComponentIn (D'.surface \ D.surface) y₀))) = W)
    (hKW : closure (pathComponentIn (D'.surface \ D.surface) y₀) ⊆ W)
    (hWE : W ∩ manifoldBoundary 3 M ⊆
      closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface)
    (hPside : ∀ y ∈ pathComponentIn (D'.surface \ D.surface) y₀, ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ u in 𝓝 y,
      (u ∈ W ↔ ∃ h : u ∈ range D'.collar, 0 ≤ c * (D'.coord ⟨u, h⟩).2))
    (hQside : ∀ s ∈ W ∩ D.surface, s ∉ closure (pathComponentIn (D'.surface \ D.surface) y₀) →
      ∀ᶠ u in 𝓝 s, (u ∈ W ↔ ∃ h : u ∈ range D.collar, 0 ≤ a * (D.coord ⟨u, h⟩).2))
    (hrim : ∀ p ∈ C.rim (pathComponentIn (D'.surface \ D.surface) y₀), ∃ G ∈ 𝓝 p, ∃ ε : ℝ,
      0 < ε ∧ ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧
      ((p : M) ∈ manifoldBoundary 3 M → 0 < s ∧ 0 < t) ∧
      ∀ q : SideCrossingDomain D.surface D'.surface (manifoldBoundary 3 M),
        q.1.1 ∈ G → |q.1.2.1| < ε → |q.1.2.2| < ε →
          (C.tube q ∈ W ↔ 0 ≤ s * q.1.2.1 ∧ 0 ≤ t * q.1.2.2) ∧
          (C.tube q ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ↔
            q.1.2.2 = 0 ∧ 0 ≤ s * q.1.2.1) ∧
          (C.tube q ∈ W ∩ D.surface ↔ q.1.2.1 = 0 ∧ 0 ≤ t * q.1.2.2))
    (hpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ D.surface) ∧ θ.Homotopic η)
    (hWpaths : ∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀),
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀), ∀ η : Path z z',
        (∀ u, η u ∈ W) →
        ∃ θ : Path z z', (∀ u, θ u ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) ∧
          η.Homotopic θ)
    {z₁ : M} (hz₁ : z₁ ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface)
    (hmeet : ∀ s ∈ D.surface, ∃ b, JoinedIn D.surface s b ∧
      (b ∈ W → b ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀))) :
    IsPathConnected (W ∩ D.surface) ∧
      ∀ z ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ u, θ u ∈ closure (pathComponentIn (D'.surface \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ u, η u ∈ W ∩ D.surface) ∧ θ.Homotopic η := by
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := hSm.locallyPathConnectedSpace
  refine exists_path_homotopic_into_rimRegion_of_far hM hπ₂ rfl C hSm hTm hy₀
    ⟨D, a, rfl, ha, hside⟩ hKinj hW ha hclU hKW hWE hPside hQside hrim hWpaths hz₁
    hmeet fun V => ?_
  obtain ⟨X, π, x₁, Sig, Δ, hπ, _, hx₁, hloop, hSig, hwall, hΔc, hdis, hΔloc, -⟩ := V
  subst hx₁
  dsimp only
  set S := D.surface
  have := hTm.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥(D'.surface \ S) :=
    locallyPathConnectedSpace_sdiff D.isCompact.isClosed
  have : LocallyPathConnectedSpace X :=
    locallyPathConnectedSpace_of_isLocalHomeomorph hπ.isLocalHomeomorph
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (b : M) (l : Path b b), range l ⊆ N →
      l.Homotopic (Path.refl b) :=
    letI := hM.atlas
    fun x => exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  have hπc := hπ.continuous
  obtain ⟨hloops, hedge, hvertex⟩ := sheet_at_edge C D'.isCompact.isClosed ha hside hpaths hπc
    hz₁.2 (Sig := Sig) (fun Γ => by
      obtain ⟨Γ', hΓ', hh⟩ := hloop Γ
      exact ⟨Γ'.map hπc, hΓ', Path.Homotopic.Quotient.eq.2 (hh.map ⟨π, hπc⟩)⟩)
    fun x hx Γ => by
      obtain ⟨ω, hω⟩ : ∃ ω : Path x₁ x, (∀ t, π (ω t) ∈ S) ∨
          ∀ t, π (ω t) ∈ closure (pathComponentIn (D'.surface \ S) y₀) := by
        rcases (hwall x hx).2 with ⟨ω, hω⟩ | ⟨ω, hω⟩
        exacts [⟨ω, .inl hω⟩, ⟨ω, .inr hω⟩]
      obtain ⟨Γ', hΓ', hh⟩ := hloop (Γ.trans ω.symm)
      refine ⟨Γ'.map hπc, ω.map hπc, hΓ', hω, ?_⟩
      rw [← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
      refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map ?_ ⟨π, hπc⟩)
      rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
        ← Path.Homotopic.Quotient.eq.2 hh]
      simp [Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨-, hfar⟩ := D.enclosed_at_vertex hloc hπ ha (hbig _) hloops hΔc hdis hSig hΔloc
    hedge hvertex
  intro q hq
  filter_upwards [hfar q hq] with x hx hR hneg hxΔ
  exact (hx hxΔ hR).not_gt hneg

end NormalSurfaces.TorusPosition

end

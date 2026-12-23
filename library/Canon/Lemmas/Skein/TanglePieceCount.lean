/-
The number of pieces of a boundary tangle: an isotopy invariant which a trivial loop raises by
one.
-/
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.RibbonGrid
import Canon.Lemmas.Skein.TangleBands
import Canon.Lemmas.Topology.FinitePieces

/-!
# The number of pieces of a boundary tangle

The set of points of a boundary tangle is the union of finitely many pairwise disjoint compact
connected bands, its annuli and its rectangles.  The number of these bands is the number of
connected components of the set of points, so it depends only on the tangle, and it is the same
for isotopic tangles, an isotopy being a family of parametrisations with a fixed number of bands.
The union with a trivial loop has one more piece.

Hence, for every element `d` of a commutative ring, the linear form on the free module on the
isotopy classes of stated boundary tangles which sends the class of a tangle with `k` pieces to
`d ^ k` kills the trivial loop relators `T ⊔ O - d T`.  It does not kill the skein expressions
of the crossings: the crossing tangle of the square grid has two pieces and its two smoothings
have one piece each.

The statements on trivial loops and on relators are written with the standard pictures and the
relators spelled out, so that they can be used beneath the file naming the relations.

## Main definitions and statements

* `Skein.StatedTangle.numPieces`: the number of pieces of a stated boundary tangle.
* `Skein.IsTangleParam.card_connectedComponents`: a parametrisation with `n` annuli and `m`
  rectangles has `n + m` pieces.
* `Skein.StatedTangle.numPieces_eq_of_isotopicB`: isotopic tangles have the same number of
  pieces.
* `Skein.StatedTangle.numPieces_eq_add_one_of_standardAnnulus`: a trivial loop is one more piece.
* `Skein.exists_linearMap_pow_numPieces`: the linear form `T ↦ d ^ numPieces T`, which kills the
  trivial loop relators for `d = -(A² + A⁻²)`.
* `Skein.RibbonGrid.numPieces_plus`, `Skein.RibbonGrid.numPieces_zero`,
  `Skein.RibbonGrid.numPieces_infty`: the crossing tangle of the square grid has two pieces, its
  smoothings one each.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*}

/-- The number of pieces of a stated boundary tangle: the number of connected components of its
set of points.  In a Hausdorff surface it is the number of annuli and rectangles of every
parametrisation of the tangle. -/
def StatedTangle.numPieces (T : StatedTangle I X L) : ℕ :=
  Nat.card (ConnectedComponents T.1.1)

section Param

variable {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- The bands of a boundary tangle: its annuli and its rectangles. -/
def tangleBand (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ) :
    Fin n ⊕ Fin m → Set (S × ℝ) :=
  Sum.elim (band c) fun j => a j '' bandRect

omit [TopologicalSpace S] in
/-- The set of points of a boundary tangle is the union of its bands. -/
theorem bandSystemSet_eq_iUnion_tangleBand (c : Fin n → ℝ × ℝ → S × ℝ)
    (a : Fin m → ℝ × ℝ → S × ℝ) : bandSystemSet c a = ⋃ k, tangleBand c a k := by
  ext x
  simp only [bandSystemSet, arcBandSet, bandSet_eq_iUnion, mem_union, mem_iUnion, Sum.exists,
    tangleBand, Sum.elim_inl, Sum.elim_inr]

/-- A rectangle of a boundary tangle is compact. -/
theorem IsTangleParam.isCompact_rect (h : IsTangleParam I X c a) (j : Fin m) :
    IsCompact (a j '' bandRect) :=
  (isCompact_Icc.prod isCompact_Icc : IsCompact bandRect).image_of_continuousOn
    (h.1.2.1 j).continuousOn

/-- A rectangle of a boundary tangle is connected. -/
theorem IsTangleParam.isConnected_rect (h : IsTangleParam I X c a) (j : Fin m) :
    IsConnected (a j '' bandRect) := by
  have hne : (bandRect : Set (ℝ × ℝ)).Nonempty :=
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hpre : IsPreconnected (bandRect : Set (ℝ × ℝ)) :=
    isPreconnected_Icc.prod isPreconnected_Icc
  exact ⟨hne.image _, hpre.image _ (h.1.2.1 j).continuousOn⟩

/-- The bands of a boundary tangle are connected. -/
theorem IsTangleParam.isConnected_tangleBand (h : IsTangleParam I X c a) (k : Fin n ⊕ Fin m) :
    IsConnected (tangleBand c a k) := by
  cases k with
  | inl i => exact h.1.1.isConnected_band i
  | inr j => exact h.isConnected_rect j

variable [T2Space S]

/-- The bands of a boundary tangle are closed. -/
theorem IsTangleParam.isClosed_tangleBand (h : IsTangleParam I X c a) (k : Fin n ⊕ Fin m) :
    IsClosed (tangleBand c a k) := by
  cases k with
  | inl i => exact (h.1.1.isCompact_band i).isClosed
  | inr j => exact (h.isCompact_rect j).isClosed

omit [T2Space S] in
/-- The bands of a boundary tangle are pairwise disjoint. -/
theorem IsTangleParam.pairwise_disjoint_tangleBand (h : IsTangleParam I X c a) :
    Pairwise (Function.onFun Disjoint (tangleBand c a)) := by
  intro k k' hkk'
  rw [Function.onFun, Set.disjoint_left]
  have hd := Set.disjoint_left.1 h.1.2.2.2.2.2
  cases k with
  | inl i =>
    cases k' with
    | inl i' =>
      exact Set.disjoint_left.1 (h.1.1.pairwise_disjoint_band fun e => hkk' (congrArg Sum.inl e))
    | inr j' =>
      intro x hx hx'
      exact hd ((bandSet_eq_iUnion c).symm ▸ mem_iUnion.2 ⟨i, hx⟩) (mem_iUnion.2 ⟨j', hx'⟩)
  | inr j =>
    cases k' with
    | inl i' =>
      intro x hx hx'
      exact hd ((bandSet_eq_iUnion c).symm ▸ mem_iUnion.2 ⟨i', hx'⟩) (mem_iUnion.2 ⟨j, hx⟩)
    | inr j' =>
      rintro x ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
      exact hkk' (congrArg Sum.inr (h.1.2.2.2.1 j' j p' hp' p hp e).1.symm)

/-- In a Hausdorff surface, the set of points of a boundary tangle with `n` annuli and `m`
rectangles has `n + m` connected components. -/
theorem IsTangleParam.card_connectedComponents (h : IsTangleParam I X c a) :
    Nat.card (ConnectedComponents (bandSystemSet c a)) = n + m := by
  rw [bandSystemSet_eq_iUnion_tangleBand,
    FinitePieces.card_connectedComponents h.isConnected_tangleBand h.isClosed_tangleBand
      h.pairwise_disjoint_tangleBand, Nat.card_sum, Nat.card_fin, Nat.card_fin]

end Param

variable [T2Space S]

/-- In a Hausdorff surface, a stated boundary tangle with a parametrisation by `n` annuli and `m`
rectangles has `n + m` pieces. -/
theorem StatedTangle.numPieces_eq {T : StatedTangle I X L} {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (h : IsTangleParam I X c a)
    (hT : T.1.1 = bandSystemSet c a) : T.numPieces = n + m := by
  rw [StatedTangle.numPieces, hT]
  exact h.card_connectedComponents

/-- Isotopic stated boundary tangles have the same number of pieces: an isotopy is a family of
parametrisations with a fixed number of annuli and of rectangles. -/
theorem StatedTangle.numPieces_eq_of_isotopicB {T T' : StatedTangle I X L}
    (h : T.IsotopicB T') : T.numPieces = T'.numPieces := by
  obtain ⟨n, m, c, a, σ, -, hca, hT, hT'⟩ := h
  rw [StatedTangle.numPieces_eq (hca 0 (left_mem_Icc.2 zero_le_one)) (congrArg Prod.fst hT),
    StatedTangle.numPieces_eq (hca 1 (right_mem_Icc.2 zero_le_one)) (congrArg Prod.fst hT')]

/-- A stated boundary tangle whose points are those of another one together with a connected
closed set that misses it has one more piece. -/
theorem StatedTangle.numPieces_eq_add_one {T T' : StatedTangle I X L} {W : Set (S × ℝ)}
    (hW : IsConnected W) (hWc : IsClosed W) (hd : Disjoint W T.1.1) (hT : T'.1.1 = T.1.1 ∪ W) :
    T'.numPieces = T.numPieces + 1 := by
  obtain ⟨n, m, c, a, σ, hca, hB, -⟩ := T.2
  have hd' : ∀ k, Disjoint (tangleBand c a k) W := fun k =>
    (hd.mono_right (by
      rw [hB, bandSystemSet_eq_iUnion_tangleBand]
      exact subset_iUnion _ k)).symm
  rw [StatedTangle.numPieces_eq hca hB, StatedTangle.numPieces, hT, hB,
    bandSystemSet_eq_iUnion_tangleBand,
    FinitePieces.card_connectedComponents_union hca.isConnected_tangleBand
      hca.isClosed_tangleBand hca.pairwise_disjoint_tangleBand hW hWc hd', Nat.card_sum,
    Nat.card_fin, Nat.card_fin]

/-- **A trivial loop is one more piece**, with the standard pictures written out: if the points
of `T'` are those of `T` together with the image of the standard flat annulus under a continuous
map `φ` of `ℝ³`, and the image of the standard ball misses `T`, then `T'` has one more piece
than `T`.  This is the case when `T'` is the union of `T` with a trivial loop. -/
theorem StatedTangle.numPieces_eq_add_one_of_standardAnnulus {T T' : StatedTangle I X L}
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hφ : Continuous φ)
    (hd : Disjoint (φ '' standardBall) T.1.1) (hT : T'.1.1 = T.1.1 ∪ φ '' standardAnnulus) :
    T'.numPieces = T.numPieces + 1 :=
  StatedTangle.numPieces_eq_add_one (isConnected_standardAnnulus.image _ hφ.continuousOn)
    (isCompact_standardAnnulus.image hφ).isClosed
    (hd.mono_left (image_mono standardAnnulus_subset_standardBall)) hT

/-- The number of pieces of an isotopy class of stated boundary tangles: the number of pieces of
any of its members. -/
def StatedTangle.Class.numPieces (c : StatedTangle.Class I X L) : ℕ :=
  Quot.lift (fun T : StatedTangle I X L => T.numPieces)
    (fun _ _ h => StatedTangle.numPieces_eq_of_isotopicB h) c

/-- The number of pieces of the class of a stated boundary tangle is that of the tangle. -/
theorem StatedTangle.Class.numPieces_mk (T : StatedTangle I X L) :
    StatedTangle.Class.numPieces (Quot.mk _ T : StatedTangle.Class I X L) = T.numPieces :=
  rfl

/-- **The linear form of the number of pieces.**  For every element `d` of a commutative ring `R`
there is a linear form on the free `R`-module on the isotopy classes of stated boundary tangles
which sends the class of every tangle `T` to `d ^ numPieces T`. -/
theorem exists_linearMap_pow_numPieces (I : ModelWithCorners ℝ E H) (X : Set S) (L : Type*)
    (R : Type*) [CommRing R] (d : R) :
    ∃ g : (StatedTangle.Class I X L →₀ R) →ₗ[R] R,
      ∀ T : StatedTangle I X L,
        g (Finsupp.single (α := StatedTangle.Class I X L) (Quot.mk _ T) 1) =
          d ^ T.numPieces := by
  refine ⟨Finsupp.linearCombination R fun c : StatedTangle.Class I X L => d ^ c.numPieces,
    fun T => ?_⟩
  have h1 : Finsupp.linearCombination R (fun c : StatedTangle.Class I X L => d ^ c.numPieces)
      (Finsupp.single (α := StatedTangle.Class I X L) (Quot.mk _ T) 1) = _ :=
    Finsupp.linearCombination_single R 1 _
  exact h1.trans (one_smul _ _)

/-- **The linear form of the number of pieces kills the trivial loop relators**, written out.
For a unit `A` of a commutative ring `R` and `d = -(A² + A⁻²)`, the linear form sending the class
of every stated boundary tangle `T` to `d ^ numPieces T` vanishes on every expression
`T ⊔ O + (A² + A⁻²) T`, where the points of `T ⊔ O` are those of `T` together with the image of
the standard flat annulus under a continuous map of `ℝ³` whose image of the standard ball misses
`T`. -/
theorem exists_linearMap_pow_numPieces_loop (I : ModelWithCorners ℝ E H) (X : Set S) (L : Type*)
    (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ g : (StatedTangle.Class I X L →₀ R) →ₗ[R] R,
      (∀ T : StatedTangle I X L,
        g (Finsupp.single (α := StatedTangle.Class I X L) (Quot.mk _ T) 1) =
          (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R))) ^ T.numPieces) ∧
      ∀ (T T' : StatedTangle I X L) (φ : EuclideanSpace ℝ (Fin 3) → S × ℝ), Continuous φ →
        Disjoint (φ '' standardBall) T.1.1 → T'.1.1 = T.1.1 ∪ φ '' standardAnnulus →
        g (Finsupp.single (α := StatedTangle.Class I X L) (Quot.mk _ T') 1 +
          ((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            Finsupp.single (α := StatedTangle.Class I X L) (Quot.mk _ T) 1) = 0 := by
  obtain ⟨g, hg⟩ := exists_linearMap_pow_numPieces I X L R
    (-((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)))
  refine ⟨g, hg, fun T T' φ hφ hd hT => ?_⟩
  rw [map_add, map_smul, hg, hg, StatedTangle.numPieces_eq_add_one_of_standardAnnulus hφ hd hT,
    pow_succ, smul_eq_mul]
  ring

namespace RibbonGrid

variable {π : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  (hπ : IsLatticeCover (I.prod 𝓘(ℝ, ℝ)) π gridLattice) (X : Set S) (L : Type*)

/-- The crossing tangle of the square grid has two pieces. -/
theorem numPieces_plus : (plus hπ X L).numPieces = 2 :=
  StatedTangle.numPieces_eq
    (isTangleParam_of_isBandFamily (hπ.isBandFamily isBandFamilyMod_crossBands)
      fun j : Fin 0 => j.elim0)
    (show bandSet (fun i p => π (crossBands i p)) = _ from
      (bandSystemSet_fin_zero_right _ _).symm)

/-- The `0`-smoothing of the crossing tangle of the square grid has one piece. -/
theorem numPieces_zero : (zero hπ X L).numPieces = 1 :=
  StatedTangle.numPieces_eq
    (isTangleParam_of_isBandFamily (hπ.isBandFamily (isBandFamilyMod_stairBands (Or.inl rfl)))
      fun j : Fin 0 => j.elim0)
    (show bandSet (fun i p => π (stairBands 1 i p)) = _ from
      (bandSystemSet_fin_zero_right _ _).symm)

/-- The `∞`-smoothing of the crossing tangle of the square grid has one piece. -/
theorem numPieces_infty : (infty hπ X L).numPieces = 1 :=
  StatedTangle.numPieces_eq
    (isTangleParam_of_isBandFamily (hπ.isBandFamily (isBandFamilyMod_stairBands (Or.inr rfl)))
      fun j : Fin 0 => j.elim0)
    (show bandSet (fun i p => π (stairBands (-1) i p)) = _ from
      (bandSystemSet_fin_zero_right _ _).symm)

end RibbonGrid

end Skein

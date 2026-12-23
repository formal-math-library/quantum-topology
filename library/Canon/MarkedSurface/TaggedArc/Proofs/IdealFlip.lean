/-
Flips of ideal triangulations by arcs, and their signed adjacency matrices.
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationLift
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.Surface.SignedAdjacency.Flip

/-!
# Flips of ideal triangulations by arcs

An arc which is not the inner side of a self-folded triangle is replaced by exactly one other
arc, which mutates the signed adjacency matrix; every ideal triangulation has exactly one such
matrix, and all of them have one exchange type.

## Main results

* `MarkedSurface.injective_update_of_isIdealTriangulation`,
  `MarkedSurface.IsSignedAdjacencyMatrix.transpose_eq_neg`.
* `MarkedSurface.IsPositiveLift.existsUnique_flip`, `IsPositiveLift.matrix_flip`.
* `MarkedSurface.IsPositiveLift.sameExchangeType`, `IsPositiveLift.finite_and_ncard_eq`.
-/

open Filter Topology Set
open scoped Manifold

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S]
  {M : Finset S} {G C E ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {o : Manifold.Orientation (𝓡∂ 2) S} {T : FareySet.IdealTriangulation G p cusp ι}
  {κ : Type*} [DecidableEq κ] {A : κ → Arc (𝓡∂ 2) M}

omit [T2Space S] [CompactSpace S] in
/-- Signed adjacency matrices are skew-symmetric. -/
theorem IsSignedAdjacencyMatrix.transpose_eq_neg {B : Matrix κ κ ℤ}
    (hB : IsSignedAdjacencyMatrix o A B) : B.transpose = -B := by
  obtain ⟨R, rfl⟩ := hB
  ext i j
  simp only [Realisation.matrix, Matrix.transpose_apply, Matrix.neg_apply,
    Matrix.submatrix_apply, Surface.IdealTriangulation.signedAdjacency_eq_signedCount]
  exact Surface.signedCount_apply_eq_neg _ _

/-- **An arc which is not folded has exactly one flip.** -/
theorem IsPositiveLift.existsUnique_flip (hT : IsPositiveLift o T) (hι : T.HasEnoughEdges)
    (hinj : Function.Injective A) (hA : IsIdealTriangulation (range A)) (R : Realisation o A)
    {k : κ} (hk : ¬ R.IsFolded k) :
    ∃! γ, γ ≠ A k ∧ IsIdealTriangulation (range (Function.update A k γ)) := by
  have := T.isFareyAction
  obtain ⟨U, -, hU⟩ := exists_arcs_eq_image_arcOrbit T hA
  obtain ⟨x, ⟨hne, htri⟩, huniq⟩ := T.existsUnique_flip_arcs hι U
    (x := arcOrbit T (A k)) (hU ▸ mem_image_of_mem _ (mem_range_self k)) fun l hl q => by
      rw [hU] at hl
      obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hl
      exact hT.not_isLoopAround_of_not_isFolded hinj hA R hk i q
  have himg : ∀ γ, arcOrbit T '' range (Function.update A k γ) =
      insert (arcOrbit T γ) (U.arcs \ {arcOrbit T (A k)}) := fun γ => by
    rw [ArcSystem.range_update_eq hinj, image_insert_eq, image_sdiff (arcOrbit_injective T),
      image_singleton, hU]
  obtain ⟨γ, rfl⟩ := arcOrbit_surjective T x
  refine ⟨γ, ⟨fun e => hne (e ▸ rfl), ?_⟩, fun γ' ⟨hne', htri'⟩ => arcOrbit_injective T
    (huniq _ ⟨(arcOrbit_injective T).ne hne', ?_⟩)⟩
  · rw [isIdealTriangulation_iff_image_arcOrbit T, himg]
    exact htri
  · rw [← himg]
    exact (isIdealTriangulation_iff_image_arcOrbit T _).1 htri'

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡∂ 2) 1 S] in
/-- A flipped arc is none of the other arcs of the triangulation. -/
theorem injective_update_of_isIdealTriangulation (hinj : Function.Injective A)
    (hA : IsIdealTriangulation (range A)) {k : κ} {γ : Arc (𝓡∂ 2) M} (hγ : γ ≠ A k)
    (hA' : IsIdealTriangulation (range (Function.update A k γ))) :
    Function.Injective (Function.update A k γ) := by
  have hγA : ∀ i, i ≠ k → γ ≠ A i := by
    -- otherwise the arc `A k` would be compatible with the flipped triangulation
    rintro i hik rfl
    obtain ⟨j, hj⟩ := hA'.2 (A k) fun b ⟨j, hj⟩ => by
      by_cases hjk : j = k
      · rw [← hj, hjk, Function.update_self]
        exact hA.1 (mem_range_self k) (mem_range_self i) hγ.symm
      · rw [← hj, Function.update_of_ne hjk]
        exact hA.1 (mem_range_self k) (mem_range_self j) (hinj.ne (Ne.symm hjk))
    by_cases hjk : j = k
    · rw [hjk, Function.update_self] at hj
      exact hγ hj
    · rw [Function.update_of_ne hjk] at hj
      exact hjk (hinj hj)
  intro i j h
  by_cases hi : i = k <;> by_cases hj : j = k
  · rw [hi, hj]
  · rw [hi, Function.update_self, Function.update_of_ne hj] at h
    exact absurd h (hγA j hj)
  · rw [hj, Function.update_self, Function.update_of_ne hi] at h
    exact absurd h.symm (hγA i hi)
  · rw [Function.update_of_ne hi, Function.update_of_ne hj] at h
    exact hinj h

/-- **A flip mutates the signed adjacency matrix.** -/
theorem IsPositiveLift.matrix_flip (hT : IsPositiveLift o T) (hι : T.HasEnoughEdges)
    (hinj : Function.Injective A) (hA : IsIdealTriangulation (range A)) (R : Realisation o A)
    {k : κ} (hk : ¬ R.IsFolded k) {γ : Arc (𝓡∂ 2) M} (hγ : γ ≠ A k)
    (hA' : IsIdealTriangulation (range (Function.update A k γ))) {B B' : Matrix κ κ ℤ}
    (hB : IsSignedAdjacencyMatrix o A B)
    (hB' : IsSignedAdjacencyMatrix o (Function.update A k γ) B') :
    B' = Cluster.matrixMutation id B k := by
  classical
  have := T.isFareyAction
  have hinj' := injective_update_of_isIdealTriangulation hinj hA hγ hA'
  have htri : ∀ {A' : κ → Arc (𝓡∂ 2) M}, IsIdealTriangulation (range A') →
      (T.arcSystem hι).IsTriangulation (range fun a => arcOrbit T (A' a)) := fun {A'} h => by
    rw [show (fun a => arcOrbit T (A' a)) = arcOrbit T ∘ A' from rfl, range_comp]
    exact (isIdealTriangulation_iff_image_arcOrbit T _).1 h
  have hcomp : (fun a => arcOrbit T (Function.update A k γ a)) =
      Function.update (fun a => arcOrbit T (A a)) k (arcOrbit T γ) :=
    funext fun a => Function.apply_update (fun _ => arcOrbit T) A k γ a
  exact T.isArcMatrix_flip hι ((arcOrbit_injective T).comp hinj) (htri hA)
    (hT.not_isLoopAround_of_not_isFolded hinj hA R hk) ((arcOrbit_injective T).ne hγ)
    (hcomp ▸ htri hA') ((hT.isSignedAdjacencyMatrix_iff hinj hA B).1 hB)
    (hcomp ▸ (hT.isSignedAdjacencyMatrix_iff hinj' hA' B').1 hB')

omit [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S] [CompactSpace S]
  [IsManifold (𝓡∂ 2) 1 S] [DecidableEq κ] in
/-- The labels of labelled arcs are the inner indices. -/
theorem exists_equiv_innerEdge (U : FareySet.IdealTriangulation G p cusp ι)
    {X : κ → FareySet.ArcOrbit C G} {e : κ ↪ ι} (h : U.ArcsAt X e) :
    ∃ f : κ ≃ {i // U.IsInnerEdge i}, ∀ a, (f a).1 = e a := by
  have hin : ∀ a, U.IsInnerEdge (e a) := fun a => by
    obtain ⟨s, hi, hs, hX⟩ := (X a).exists_mk
    exact (U.isInnerPair_iff (h.1 a s (by rw [← hX]; rfl))).1 hi
  refine ⟨Equiv.ofBijective (fun a => ⟨e a, hin a⟩) ⟨fun a b he => e.injective
    (congrArg Subtype.val he), fun i => ?_⟩, fun a => rfl⟩
  obtain ⟨a, ha⟩ := h.2 i.1 i.2
  exact ⟨a, Subtype.ext ha⟩

/-- **All ideal triangulations have one exchange type.** -/
theorem IsPositiveLift.sameExchangeType (hT : IsPositiveLift o T) (hinj : Function.Injective A)
    (hA : IsIdealTriangulation (range A)) {κ' : Type*} [DecidableEq κ']
    {A' : κ' → Arc (𝓡∂ 2) M} (hinj' : Function.Injective A')
    (hA' : IsIdealTriangulation (range A')) {B : Matrix κ κ ℤ} {B' : Matrix κ' κ' ℤ}
    (hB : IsSignedAdjacencyMatrix o A B) (hB' : IsSignedAdjacencyMatrix o A' B') :
    Cluster.SameExchangeType B B' := by
  classical
  obtain ⟨U, n, side, e, hl, ha, rfl⟩ := (hT.isSignedAdjacencyMatrix_iff hinj hA B).1 hB
  obtain ⟨U', n', side', e', hl', ha', rfl⟩ := (hT.isSignedAdjacencyMatrix_iff hinj' hA' B').1 hB'
  obtain ⟨f, hf⟩ := exists_equiv_innerEdge U ha
  obtain ⟨f', hf'⟩ := exists_equiv_innerEdge U' ha'
  obtain ⟨g, hg⟩ := hl'.sameExchangeType hl
  refine ⟨f.trans (g.trans f'.symm), ?_⟩
  have hlift := hg.lift (p := fun X Y : Matrix κ' κ' ℤ => ∃ i, Y = Cluster.matrixMutation id X i)
    (Matrix.reindex f'.symm f'.symm) (fun X Y ⟨i, hY⟩ => ⟨f'.symm i, by
      subst hY
      ext a b
      simp [Cluster.matrixMutation, Equiv.eq_symm_apply]⟩)
  convert hlift using 1
  · ext a b
    simp [← hf]
  · ext a b
    simp [← hf']

/-- **Ideal triangulations are finite and have equally many arcs.** -/
theorem IsPositiveLift.finite_and_ncard_eq (hT : IsPositiveLift o T) {X Y : Set (Arc (𝓡∂ 2) M)}
    (hX : IsIdealTriangulation X) (hY : IsIdealTriangulation Y) :
    X.Finite ∧ X.ncard = Y.ncard := by
  classical
  have := T.finite_index
  have hX' : IsIdealTriangulation (range ((↑) : X → Arc (𝓡∂ 2) M)) := by
    rwa [Subtype.range_coe]
  have hY' : IsIdealTriangulation (range ((↑) : Y → Arc (𝓡∂ 2) M)) := by
    rwa [Subtype.range_coe]
  obtain ⟨B, hB, -⟩ := hT.existsUnique_isSignedAdjacencyMatrix Subtype.val_injective hX'
  obtain ⟨B', hB', -⟩ := hT.existsUnique_isSignedAdjacencyMatrix Subtype.val_injective hY'
  obtain ⟨U, n, side, e, -⟩ := (hT.isSignedAdjacencyMatrix_iff Subtype.val_injective hX' B).1 hB
  obtain ⟨f, -⟩ := hT.sameExchangeType Subtype.val_injective hX' Subtype.val_injective hY' hB hB'
  have : Finite X := Finite.of_injective e e.injective
  exact ⟨X.toFinite, Nat.card_congr f⟩

end MarkedSurface

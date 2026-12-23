/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Cut.Commute
import Canon.Lemmas.Skein.Cut.Preimage
import Canon.Lemmas.Skein.Cut.Sheet
import Canon.Lemmas.Skein.Cut.States
import Canon.Lemmas.Skein.EndWeightBoundary
import Canon.Lemmas.Skein.Pictures
import Canon.Lemmas.Skein.RibbonPictures
import Canon.Lemmas.Skein.StatedAlgebra
import Canon.Lemmas.Skein.Wall.ArcSqueeze

/-!
# The relations of the stated skein module off the wall, in the cut surface

Let `j : S₁ → S` cut the oriented surface `S` along the wall `W` (`Skein.IsWallCut`).  A stated
tangle of `S` transverse to the wall has finitely many lifts to `S₁`
(`Skein.IsSplittingHom.lifts`), one for every choice of states of its ends over the wall, and
the state sum of the cut is the sum of their classes in the stated skein module of `S₁`.

A picture of one of the defining relations of the stated skein module of `S` whose ball, or
half-ball, does not meet the wall has the same wall ends in all its members, and it lifts to a
picture of the same relation in `S₁`: the lifts of its members with the same states over the
wall are the members of a picture in the lift of the ball.  So the state sums of the members
satisfy the relation.  With the invariance of the state sum under the moves at the wall, this
makes the state sum a linear map of stated skein modules, the splitting homomorphism.

## Main results

* `Skein.StatedTangle.IsSkeinTripleOff.wallEnds_eq` and its three companions: the members of a
  picture off the wall have the same wall ends.
* `Skein.IsCutMap.eq_of_wallLabels_eq`: a lift is determined by its states over the wall.
* `Skein.IsCutMap.exists_bijOn_lifts`: the lifts of two transverse tangles with the same wall
  ends correspond, a lift to the lift with the same states over the wall.
* `Skein.IsCutMap.finsum_lifts_eq_smul_add_smul`: a linear relation between the classes of
  corresponding lifts is a relation between the state sums.
* `Skein.IsCutMap.isSkeinTriple_lift`, `Skein.IsCutMap.isTrivialLoopUnion_lift`,
  `Skein.IsCutMap.isTrivialArcUnion_lift`, `Skein.IsCutMap.isStateExchange_lift`: the lifts of
  the pictures off the wall.
* `Skein.IsWallCut.finsum_lifts_skeinTriple`, `Skein.IsWallCut.finsum_lifts_trivialLoop`,
  `Skein.IsWallCut.finsum_lifts_trivialArc`, `Skein.IsWallCut.finsum_lifts_trivialArc_eq_zero`,
  `Skein.IsWallCut.finsum_lifts_stateExchange`: the five relations between the state sums.
-/

open scoped Manifold ContDiff Topology
open Set

universe u

namespace Skein

/-! ### The wall ends of a picture off the wall -/

section WallEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type u}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {o : Manifold.Orientation I S}
  {c : Set S}

omit [FiniteDimensional ℝ E] in
/-- Two stated tangles that coincide outside a set which does not meet the wall have the same
wall ends. -/
theorem wallEnds_eq_of_diff_eq {T T' : StatedSurfaceTangle I S} {D : Set (S × ℝ)}
    (hD : Disjoint D (Prod.fst ⁻¹' c)) (h : T.1.1 \ D = T'.1.1 \ D) :
    wallEnds c T = wallEnds c T' := by
  have key : ∀ {A B : Set (S × ℝ)}, A \ D = B \ D → ∀ p ∈ A, p.1 ∈ c → p ∈ B := by
    intro A B hAB p hp hpc
    have h1 : p ∈ A \ D := ⟨hp, fun hpD => Set.disjoint_left.1 hD hpD hpc⟩
    rw [hAB] at h1
    exact h1.1
  ext p
  exact ⟨fun hp => ⟨key h p hp.1 hp.2, hp.2⟩, fun hp => ⟨key h.symm p hp.1 hp.2, hp.2⟩⟩

namespace StatedTangle

/-- The three members of a skein triple off the wall have the same wall ends. -/
theorem IsSkeinTripleOff.wallEnds_eq {Tp TA TB : StatedSurfaceTangle I S}
    (h : IsSkeinTripleOff o c Tp TA TB) :
    wallEnds c Tp = wallEnds c TA ∧ wallEnds c Tp = wallEnds c TB := by
  obtain ⟨φ, -, hφ, -, -, -, -, hA, hB, -, -⟩ := h
  exact ⟨wallEnds_eq_of_diff_eq hφ hA, wallEnds_eq_of_diff_eq hφ hB⟩

/-- A union with a trivial loop off the wall does not change the wall ends. -/
theorem IsTrivialLoopUnionOff.wallEnds_eq {T T' : StatedSurfaceTangle I S}
    (h : IsTrivialLoopUnionOff o c T T') : wallEnds c T' = wallEnds c T := by
  obtain ⟨φ, -, hφ, -, hB, -⟩ := h
  refine wallEnds_eq_of_diff_eq hφ ?_
  rw [hB, union_sdiff_distrib, sdiff_eq_empty.2 (image_mono standardAnnulus_subset_standardBall),
    union_empty]

omit [FiniteDimensional ℝ E] in
/-- A union with a trivial arc at the boundary off the wall does not change the wall ends. -/
theorem IsTrivialArcUnionOff.wallEnds_eq {μ ν : ℤˣ} {T T' : StatedSurfaceTangle I S}
    (h : IsTrivialArcUnionOff o c μ ν T T') : wallEnds c T' = wallEnds c T := by
  obtain ⟨ψ, f, -, -, hψ, -, -, hB, -⟩ := h
  refine wallEnds_eq_of_diff_eq hψ ?_
  rw [hB, union_sdiff_distrib, sdiff_eq_empty.2 (image_mono returnArc_subset_standardHalfBall),
    union_empty]

omit [FiniteDimensional ℝ E] in
/-- The three members of an exchange of states at the boundary off the wall have the same wall
ends. -/
theorem IsStateExchangeOff.wallEnds_eq {μ ν : ℤˣ} {T₁ T₂ T₃ : StatedSurfaceTangle I S}
    (h : IsStateExchangeOff o c μ ν T₁ T₂ T₃) :
    wallEnds c T₁ = wallEnds c T₂ ∧ wallEnds c T₁ = wallEnds c T₃ := by
  obtain ⟨ψ, f, -, -, hψ, -, -, h13, h21, -, -, -⟩ := h
  refine ⟨?_, wallEnds_eq_of_diff_eq hψ h13⟩
  unfold wallEnds
  rw [h21]

end StatedTangle

end WallEnds

variable {S₁ S : Type u} [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
  [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o₁ : Manifold.Orientation (𝓡∂ 2) S₁}
  {o : Manifold.Orientation (𝓡∂ 2) S} {j : S₁ → S} {W : Set S}
  {R : Type*} [CommRing R] {r : Rˣ}

open IsSplittingHom

/-! ### Lifts and their states -/

/-- Two lifts with the same states over the wall have the same ends with a given state over the
wall. -/
theorem IsSplittingHom.mem_ends_iff_of_wallLabels_eq {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    {T₁ T₁' : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT₁ : T₁ ∈ lifts j T) (hT₁' : T₁' ∈ lifts j T')
    (hw : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      wallLabels (fun _ : Unit => j) W fun _ => T₁') {l : ℤˣ} {p : S₁ × ℝ} (hp : j p.1 ∈ W) :
    p ∈ T₁.1.2 l ↔ p ∈ T₁'.1.2 l := by
  have key : ∀ {U : StatedSurfaceTangle (𝓡∂ 2) S} {U₁ U₁' : StatedSurfaceTangle (𝓡∂ 2) S₁},
      U₁' ∈ lifts j U → wallLabels (fun _ : Unit => j) W (fun _ => U₁) =
        wallLabels (fun _ : Unit => j) W (fun _ => U₁') → p ∈ U₁.1.2 l → p ∈ U₁'.1.2 l := by
    intro U U₁ U₁' hU₁' h hpU
    have h1 : (j p.1, p.2) ∈ wallLabels (fun _ : Unit => j) W (fun _ => U₁) l :=
      ⟨hp, (), p.1, rfl, hpU⟩
    rw [h] at h1
    obtain ⟨-, _, y, hy, hmem⟩ := h1
    exact (hU₁'.2.2 () () l (y, p.2) p hy rfl).1 hmem
  exact ⟨key hT₁' hw, key hT₁ hw.symm⟩

namespace IsCutMap

/-- **The states of corresponding lifts.**  Let `T₁` be a lift of `T` and `T₁'` a lift of `T'`
with the same states over the wall.  If the state of `T'` is that of `T` with two more ends
`V₁`, `V₂` over the boundary, labelled `μ` and `ν`, then the state of `T₁'` is that of `T₁` with
the preimages of `V₁` and `V₂` labelled `μ` and `ν`. -/
theorem snd_eq_addEnds_of_wallLabels_eq (hj : IsCutMap j W)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} {T₁ T₁' : StatedSurfaceTangle (𝓡∂ 2) S₁}
    (hT₁ : T₁ ∈ lifts j T) (hT₁' : T₁' ∈ lifts j T')
    (hw : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      wallLabels (fun _ : Unit => j) W fun _ => T₁')
    {V₁ V₂ : Set (S × ℝ)} (hV₁ : V₁ ⊆ Prod.fst ⁻¹' (𝓡∂ 2).boundary S)
    (hV₂ : V₂ ⊆ Prod.fst ⁻¹' (𝓡∂ 2).boundary S) {μ ν : ℤˣ}
    (he : T'.1.2 = addEnds T.1.2 V₁ V₂ μ ν) :
    T₁'.1.2 = addEnds T₁.1.2 (Prod.map j (id : ℝ → ℝ) ⁻¹' V₁)
      (Prod.map j (id : ℝ → ℝ) ⁻¹' V₂) μ ν := by
  funext l
  ext p
  constructor
  · intro hp
    rcases (hj.mem_boundary_iff p.1).1 (T₁'.fst_mem_of_mem_ends hp) with hb | hW
    · have h1 : (j p.1, p.2) ∈ addEnds T.1.2 V₁ V₂ μ ν l := by
        rw [← he]
        exact (hT₁'.2.1 () l p hb).1 hp
      rcases h1 with (h1 | h1) | h1
      · exact Or.inl (Or.inl ((hT₁.2.1 () l p hb).2 h1))
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
    · exact Or.inl (Or.inl ((mem_ends_iff_of_wallLabels_eq hT₁ hT₁' hw hW).2 hp))
  · rintro ((hp | hp) | hp)
    · rcases (hj.mem_boundary_iff p.1).1 (T₁.fst_mem_of_mem_ends hp) with hb | hW
      · refine (hT₁'.2.1 () l p hb).2 ?_
        rw [he]
        exact Or.inl (Or.inl ((hT₁.2.1 () l p hb).1 hp))
      · exact (mem_ends_iff_of_wallLabels_eq hT₁ hT₁' hw hW).1 hp
    · refine (hT₁'.2.1 () l p (hV₁ hp.1)).2 ?_
      rw [he]
      exact Or.inl (Or.inr hp)
    · refine (hT₁'.2.1 () l p (hV₂ hp.1)).2 ?_
      rw [he]
      exact Or.inr hp

/-- **The states of corresponding lifts.**  Two lifts, with the same states over the wall, of two
stated tangles which have the same states have the same states. -/
theorem snd_eq_of_wallLabels_eq (hj : IsCutMap j W) {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    {T₁ T₁' : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT₁ : T₁ ∈ lifts j T) (hT₁' : T₁' ∈ lifts j T')
    (hw : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      wallLabels (fun _ : Unit => j) W fun _ => T₁') (he : T.1.2 = T'.1.2) :
    T₁.1.2 = T₁'.1.2 := by
  funext l
  ext p
  constructor
  · intro hp
    rcases (hj.mem_boundary_iff p.1).1 (T₁.fst_mem_of_mem_ends hp) with hb | hW
    · refine (hT₁'.2.1 () l p hb).2 ?_
      rw [← he]
      exact (hT₁.2.1 () l p hb).1 hp
    · exact (mem_ends_iff_of_wallLabels_eq hT₁ hT₁' hw hW).1 hp
  · intro hp
    rcases (hj.mem_boundary_iff p.1).1 (T₁'.fst_mem_of_mem_ends hp) with hb | hW
    · refine (hT₁.2.1 () l p hb).2 ?_
      rw [he]
      exact (hT₁'.2.1 () l p hb).1 hp
    · exact (mem_ends_iff_of_wallLabels_eq hT₁ hT₁' hw hW).2 hp

/-- **A lift is determined by its states over the wall.**  Two lifts of a stated tangle with the
same states over the wall are equal. -/
theorem eq_of_wallLabels_eq (hj : IsCutMap j W) {T : StatedSurfaceTangle (𝓡∂ 2) S}
    {T₁ T₁' : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT₁ : T₁ ∈ lifts j T) (hT₁' : T₁' ∈ lifts j T)
    (hw : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      wallLabels (fun _ : Unit => j) W fun _ => T₁') : T₁ = T₁' :=
  Subtype.ext (Prod.ext ((hT₁.1 ()).trans (hT₁'.1 ()).symm)
    (hj.snd_eq_of_wallLabels_eq hT₁ hT₁' hw rfl))

section Sums

variable [T2Space S₁]

/-- **The lifts of two tangles with the same wall ends correspond.**  Let the stated tangles `T`
and `T'`, transverse to the wall, have the same wall ends.  Then there is a bijection from the
lifts of `T` to the lifts of `T'` which sends every lift to the lift with the same states over
the wall: a lift is a choice of states of the wall ends. -/
theorem exists_bijOn_lifts (hj : IsCutMap j W) {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hT : T.IsWallTransverse W) (hT' : T'.IsWallTransverse W)
    (he : wallEnds W T = wallEnds W T') :
    ∃ Θ : StatedSurfaceTangle (𝓡∂ 2) S₁ → StatedSurfaceTangle (𝓡∂ 2) S₁,
      BijOn Θ (lifts j T) (lifts j T') ∧ ∀ T₁ ∈ lifts j T,
        wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
          wallLabels (fun _ : Unit => j) W fun _ => Θ T₁ := by
  have hex : ∀ {U U' : StatedSurfaceTangle (𝓡∂ 2) S}, U.IsWallTransverse W →
      U'.IsWallTransverse W → wallEnds W U = wallEnds W U' →
      ∀ U₁ ∈ lifts j U, ∃ U₁' ∈ lifts j U', wallLabels (fun _ : Unit => j) W (fun _ => U₁) =
        wallLabels (fun _ : Unit => j) W fun _ => U₁' := by
    intro U U' hU hU' hUU' U₁ hU₁
    have hΛ := hj.isWallLabelling_wallLabels hU hU₁
    rw [hUU'] at hΛ
    obtain ⟨U₁', ⟨h1, h2⟩, -⟩ := hj.existsUnique_mem_lifts hU' hΛ
    exact ⟨U₁', h1, h2.symm⟩
  have : Nonempty (StatedSurfaceTangle (𝓡∂ 2) S₁) := ⟨StatedTangle.empty _ _ _⟩
  choose! Θ hΘ using hex hT hT' he
  refine ⟨Θ, ⟨fun T₁ hT₁ => (hΘ T₁ hT₁).1, fun T₁ hT₁ T₂ hT₂ h12 => ?_, fun U₁ hU₁ => ?_⟩,
    fun T₁ hT₁ => (hΘ T₁ hT₁).2⟩
  · refine hj.eq_of_wallLabels_eq hT₁ hT₂ ((hΘ T₁ hT₁).2.trans ?_)
    rw [h12]
    exact (hΘ T₂ hT₂).2.symm
  · obtain ⟨T₁, hT₁, hs⟩ := hex hT' hT he.symm U₁ hU₁
    exact ⟨T₁, hT₁, hj.eq_of_wallLabels_eq (hΘ T₁ hT₁).1 hU₁ ((hΘ T₁ hT₁).2.symm.trans hs.symm)⟩

/-- **A relation between corresponding lifts is a relation between the state sums.**  Let the
stated tangles `T` and `T'`, transverse to the wall, have the same wall ends.  If the classes of
the lifts of `T` and `T'` with the same states over the wall satisfy `[T₁] = a [T₁']` in the
stated skein module of the cut surface, then the sums of the classes of the lifts satisfy the
same relation. -/
theorem finsum_lifts_eq_smul (hj : IsCutMap j W) {T T' : StatedSurfaceTangle (𝓡∂ 2) S}
    (hT : T.IsWallTransverse W) (hT' : T'.IsWallTransverse W)
    (he : wallEnds W T = wallEnds W T') (a : R)
    (key : ∀ T₁ ∈ lifts j T, ∀ T₁' ∈ lifts j T',
      wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
        wallLabels (fun _ : Unit => j) W (fun _ => T₁') →
      StatedSkein.mk o₁ R r T₁ = a • StatedSkein.mk o₁ R r T₁') :
    ∑ᶠ T₁ ∈ lifts j T, StatedSkein.mk o₁ R r T₁ =
      a • ∑ᶠ T₁ ∈ lifts j T', StatedSkein.mk o₁ R r T₁ := by
  obtain ⟨Θ, hΘ, hw⟩ := hj.exists_bijOn_lifts hT hT' he
  have hfin : (lifts j T).Finite := finite_lifts j T
  have h1 : ∑ᶠ T₁ ∈ lifts j T', StatedSkein.mk o₁ R r T₁ =
      ∑ᶠ T₁ ∈ lifts j T, StatedSkein.mk o₁ R r (Θ T₁) :=
    (finsum_mem_eq_of_bijOn Θ hΘ fun _ _ => rfl).symm
  rw [h1, smul_finsum_mem hfin]
  exact finsum_mem_congr rfl fun T₁ hT₁ => key T₁ hT₁ (Θ T₁) (hΘ.mapsTo hT₁) (hw T₁ hT₁)

/-- **A relation between corresponding lifts is a relation between the state sums.**  Let the
stated tangles `T`, `T'` and `T''`, transverse to the wall, have the same wall ends.  If the
classes of the lifts of the three with the same states over the wall satisfy
`[T₁] = a [T₁'] + b [T₁'']` in the stated skein module of the cut surface, then the sums of the
classes of the lifts satisfy the same relation. -/
theorem finsum_lifts_eq_smul_add_smul (hj : IsCutMap j W)
    {T T' T'' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) (hT'' : T''.IsWallTransverse W)
    (he' : wallEnds W T = wallEnds W T') (he'' : wallEnds W T = wallEnds W T'') (a b : R)
    (key : ∀ T₁ ∈ lifts j T, ∀ T₁' ∈ lifts j T', ∀ T₁'' ∈ lifts j T'',
      wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
        wallLabels (fun _ : Unit => j) W (fun _ => T₁') →
      wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
        wallLabels (fun _ : Unit => j) W (fun _ => T₁'') →
      StatedSkein.mk o₁ R r T₁ =
        a • StatedSkein.mk o₁ R r T₁' + b • StatedSkein.mk o₁ R r T₁'') :
    ∑ᶠ T₁ ∈ lifts j T, StatedSkein.mk o₁ R r T₁ =
      a • ∑ᶠ T₁ ∈ lifts j T', StatedSkein.mk o₁ R r T₁ +
        b • ∑ᶠ T₁ ∈ lifts j T'', StatedSkein.mk o₁ R r T₁ := by
  obtain ⟨Θ', hΘ', hw'⟩ := hj.exists_bijOn_lifts hT hT' he'
  obtain ⟨Θ'', hΘ'', hw''⟩ := hj.exists_bijOn_lifts hT hT'' he''
  have hfin : (lifts j T).Finite := finite_lifts j T
  have h1 : ∑ᶠ T₁ ∈ lifts j T', StatedSkein.mk o₁ R r T₁ =
      ∑ᶠ T₁ ∈ lifts j T, StatedSkein.mk o₁ R r (Θ' T₁) :=
    (finsum_mem_eq_of_bijOn Θ' hΘ' fun _ _ => rfl).symm
  have h2 : ∑ᶠ T₁ ∈ lifts j T'', StatedSkein.mk o₁ R r T₁ =
      ∑ᶠ T₁ ∈ lifts j T, StatedSkein.mk o₁ R r (Θ'' T₁) :=
    (finsum_mem_eq_of_bijOn Θ'' hΘ'' fun _ _ => rfl).symm
  rw [h1, h2, smul_finsum_mem hfin, smul_finsum_mem hfin, ← finsum_mem_add_distrib hfin]
  exact finsum_mem_congr rfl fun T₁ hT₁ => key T₁ hT₁ (Θ' T₁) (hΘ'.mapsTo hT₁) (Θ'' T₁)
    (hΘ''.mapsTo hT₁) (hw' T₁ hT₁) (hw'' T₁ hT₁)

end Sums

/-! ### The pictures without crossings -/

/-- **A trivial loop off the wall lifts to a trivial loop.**  Let `T'` be the union of `T` with a
trivial loop in a ball which does not meet the wall.  Then a lift of `T'` is the union of the
lift of `T` with the same states over the wall with a trivial loop. -/
theorem isTrivialLoopUnion_lift (hj : IsCutMap j W) (hjo : o₁.Preserves o j)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (ht : StatedTangle.IsTrivialLoopUnionOff o W T T')
    {T₁ T₁' : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT₁ : T₁ ∈ lifts j T) (hT₁' : T₁' ∈ lifts j T')
    (hw : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      wallLabels (fun _ : Unit => j) W fun _ => T₁') :
    StatedTangle.IsTrivialLoopUnion o₁ T₁ T₁' := by
  obtain ⟨φ, hφ, hφW, hdisj, hB, he⟩ := ht
  obtain ⟨φ₁, hφ₁, him⟩ := hj.exists_isOrientedBall_lift hjo hφ hφW
  have hB₁ : T₁.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 := hT₁.1 ()
  have hB₁' : T₁'.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T'.1.1 := hT₁'.1 ()
  refine ⟨φ₁, hφ₁, ?_, ?_, ?_⟩
  · rw [him _ Subset.rfl, hB₁]
    exact hdisj.preimage _
  · rw [hB₁', hB₁, him _ standardAnnulus_subset_standardBall, hB, preimage_union]
  · exact (hj.snd_eq_of_wallLabels_eq hT₁ hT₁' hw he.symm).symm

/-- **A trivial arc at the boundary off the wall lifts to a trivial arc.**  Let `T'` be the union
of `T` with a trivial arc in a half-ball which does not meet the wall.  Then a lift of `T'` is
the union of the lift of `T` with the same states over the wall with a trivial arc with the same
states. -/
theorem isTrivialArcUnion_lift (hj : IsCutMap j W) (hjo : o₁.Preserves o j) {μ ν : ℤˣ}
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (ht : StatedTangle.IsTrivialArcUnionOff o W μ ν T T')
    {T₁ T₁' : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT₁ : T₁ ∈ lifts j T) (hT₁' : T₁' ∈ lifts j T')
    (hw : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      wallLabels (fun _ : Unit => j) W fun _ => T₁') :
    StatedTangle.IsTrivialArcUnion o₁ μ ν T₁ T₁' := by
  obtain ⟨ψ, f, hψ, hf, hψW, hdisj, hno, hB, he⟩ := ht
  obtain ⟨ψ₁, hψ₁, hjψ, him⟩ := hj.exists_isOrientedHalfDisc_lift hjo hψ hψW
  have hB₁ : T₁.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 := hT₁.1 ()
  have hB₁' : T₁'.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T'.1.1 := hT₁'.1 ()
  have hj0 : j (ψ₁ 0) = ψ 0 := hjψ 0 zero_mem_standardHalfDisc
  have hb0 : j (ψ₁ 0) ∈ (𝓡∂ 2).boundary S := by
    rw [hj0]
    exact (hψ.2.2.2 0).2 rfl
  have hbd : ∀ {A : Set (EuclideanHalfSpace 2 × ℝ)}, (∀ p ∈ A, p.1.1 0 = 0) →
      Prod.map ψ f '' A ⊆ Prod.fst ⁻¹' (𝓡∂ 2).boundary S := by
    rintro A hA _ ⟨p, hp, rfl⟩
    exact (hψ.2.2.2 p.1).2 (hA p hp)
  refine ⟨ψ₁, f, hψ₁, hf, ?_, ?_, ?_, ?_⟩
  · rw [him _ Subset.rfl, hB₁]
    exact hdisj.preimage _
  · rw [him _ lowerEnd_subset_standardHalfBall, him _ upperEnd_subset_standardHalfBall, hB₁]
    refine hj.noEndBetween hb0 ?_
    rw [hj0]
    exact hno
  · rw [hB₁', hB₁, him _ returnArc_subset_standardHalfBall, hB, preimage_union]
  · rw [him _ lowerEnd_subset_standardHalfBall, him _ upperEnd_subset_standardHalfBall]
    exact hj.snd_eq_addEnds_of_wallLabels_eq hT₁ hT₁' hw (hbd fun p hp => hp.1)
      (hbd fun p hp => hp.1) he

/-- **An exchange of states at the boundary off the wall lifts to an exchange of states.**  Let
`T`, `T'`, `T''` be related by an exchange of states in a half-ball which does not meet the
wall.  Then lifts of the three with the same states over the wall are related by an exchange of
states. -/
theorem isStateExchange_lift (hj : IsCutMap j W) (hjo : o₁.Preserves o j) {μ ν : ℤˣ}
    {T T' T'' : StatedSurfaceTangle (𝓡∂ 2) S}
    (ht : StatedTangle.IsStateExchangeOff o W μ ν T T' T'')
    {T₁ T₁' T₁'' : StatedSurfaceTangle (𝓡∂ 2) S₁} (hT₁ : T₁ ∈ lifts j T)
    (hT₁' : T₁' ∈ lifts j T') (hT₁'' : T₁'' ∈ lifts j T'')
    (hw' : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      wallLabels (fun _ : Unit => j) W fun _ => T₁')
    (hw'' : wallLabels (fun _ : Unit => j) W (fun _ => T₁) =
      wallLabels (fun _ : Unit => j) W fun _ => T₁'') :
    StatedTangle.IsStateExchange o₁ μ ν T₁ T₁' T₁'' := by
  obtain ⟨ψ, f, hψ, hf, hψW, h1, h3, h13, h21, hno, he1, he2⟩ := ht
  obtain ⟨ψ₁, hψ₁, hjψ, him⟩ := hj.exists_isOrientedHalfDisc_lift hjo hψ hψW
  have hB₁ : T₁.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T.1.1 := hT₁.1 ()
  have hB₁' : T₁'.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T'.1.1 := hT₁'.1 ()
  have hB₁'' : T₁''.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' T''.1.1 := hT₁''.1 ()
  have hj0 : j (ψ₁ 0) = ψ 0 := hjψ 0 zero_mem_standardHalfDisc
  have hb0 : j (ψ₁ 0) ∈ (𝓡∂ 2).boundary S := by
    rw [hj0]
    exact (hψ.2.2.2 0).2 rfl
  have hbd : ∀ {A : Set (EuclideanHalfSpace 2 × ℝ)}, (∀ p ∈ A, p.1.1 0 = 0) →
      Prod.map ψ f '' A ⊆ Prod.fst ⁻¹' (𝓡∂ 2).boundary S := by
    rintro A hA _ ⟨p, hp, rfl⟩
    exact (hψ.2.2.2 p.1).2 (hA p hp)
  refine ⟨ψ₁, f, hψ₁, hf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [him _ Subset.rfl, him _ inter_subset_right, hB₁, ← preimage_inter, h1]
  · rw [him _ Subset.rfl, him _ inter_subset_right, hB₁'', ← preimage_inter, h3]
  · rw [him _ Subset.rfl, hB₁, hB₁'', ← preimage_sdiff, ← preimage_sdiff, h13]
  · rw [hB₁', hB₁, h21]
  · rw [him _ lowerEnd_subset_standardHalfBall, him _ upperEnd_subset_standardHalfBall, hB₁'']
    refine hj.noEndBetween hb0 ?_
    rw [hj0]
    exact hno
  · rw [him _ lowerEnd_subset_standardHalfBall, him _ upperEnd_subset_standardHalfBall]
    exact hj.snd_eq_addEnds_of_wallLabels_eq hT₁'' hT₁ hw''.symm (hbd fun p hp => hp.1)
      (hbd fun p hp => hp.1) he1
  · rw [him _ lowerEnd_subset_standardHalfBall, him _ upperEnd_subset_standardHalfBall]
    exact hj.snd_eq_addEnds_of_wallLabels_eq hT₁'' hT₁' (hw''.symm.trans hw')
      (hbd fun p hp => hp.1) (hbd fun p hp => hp.1) he2

/-! ### The crossing -/

omit [IsManifold (𝓡∂ 2) ∞ S₁] [IsManifold (𝓡∂ 2) ∞ S] in
/-- **The ribbons of a crossing off the wall are lengthwise pieces of the cut bands.**  Let the
bands `cl₁`, `a₁` of a tangle of the cut surface cover the bands `cl`, `a` of a tangle of `S` as
the pieces of the bands divided at the wall do: every closed band covers a closed band, and
every rectangle covers a piece of a band, run through at constant speed.  If a ribbon `σ` of a
standard picture, seen through a chart `φ` off the wall, is a lengthwise piece of a band of `S`,
then, seen through a chart `φ₁` of the cut surface whose points on the ribbon are the only points
over those of `φ`, it is a lengthwise piece of a band of the cut surface: the ribbon does not run
over an end of a rectangle, because such an end lies over the wall or over the boundary. -/
theorem crossStrip_lift (hj : IsCutMap j W) {n m n₁ m₁ : ℕ} {cl : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} {cl₁ : Fin n₁ → ℝ × ℝ → S₁ × ℝ} {a₁ : Fin m₁ → ℝ × ℝ → S₁ × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) cl a)
    (hp₁ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S₁) cl₁ a₁)
    (hset : bandSystemSet cl₁ a₁ = Prod.map j (id : ℝ → ℝ) ⁻¹' bandSystemSet cl a)
    (hc₁ : ∀ i₁, ∃ i, ∀ s t, |t| ≤ 1 → Prod.map j (id : ℝ → ℝ) (cl₁ i₁ (s, t)) = cl i (s, t))
    (ha₁ : ∀ k, ∃ (b : ℝ × ℝ → S × ℝ) (u v : ℝ),
      ((∃ i, b = cl i) ∨ ∃ j', b = a j' ∧ 0 ≤ u ∧ v ≤ 1) ∧ u < v ∧
      ∀ p ∈ bandRect, Prod.map j (id : ℝ → ℝ) (a₁ k p) = b (u + p.1 * (v - u), p.2))
    {φ : EuclideanSpace ℝ (Fin 3) → S × ℝ} {φ₁ : EuclideanSpace ℝ (Fin 3) → S₁ × ℝ}
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφW : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, (φ (σ (t, s))).1 ∉ W)
    (hφ₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ q : S₁ × ℝ,
      Prod.map j (id : ℝ → ℝ) q = φ (σ (t, s)) ↔ q = φ₁ (σ (t, s)))
    (h : IsCrossStrip cl φ σ ∨ IsArcCrossStrip a φ σ) :
    IsCrossStrip cl₁ φ₁ σ ∨ IsArcCrossStrip a₁ φ₁ σ := by
  have h0 : (0 : ℝ) ∈ Icc (-3 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have h0' : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1' : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h0'' : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  -- a point of the cut surface over a point of the ribbon is the point of the lifted ribbon
  have hlift : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ q : S₁ × ℝ,
      Prod.map j (id : ℝ → ℝ) q = φ (σ (t, s)) → q = φ₁ (σ (t, s)) :=
    fun t ht s hs' q => (hφ₁ t ht s hs' q).1
  have hdown : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      Prod.map j (id : ℝ → ℝ) (φ₁ (σ (t, s))) = φ (σ (t, s)) :=
    fun t ht s hs' => (hφ₁ t ht s hs' _).2 rfl
  -- the ends of the rectangles of the cut surface lie over the boundary of the cut surface
  have hend : ∀ k, ∀ p ∈ bandRect, (p.1 = 0 ∨ p.1 = 1) →
      (a₁ k p).1 ∈ (𝓡∂ 2).boundary S₁ := fun k p hp' h01 =>
    TangleStack.mem_boundary_prod_real_iff.1 ((hp₁.1.2.2.2.2.1 k p hp').2 h01)
  -- a point of the ribbon over which an end of a rectangle lies is a boundary point
  have hbdry : ∀ k, ∀ p ∈ bandRect, (p.1 = 0 ∨ p.1 = 1) → ∀ t ∈ Icc (-3 : ℝ) 3,
      ∀ s ∈ Icc (-1 : ℝ) 1, Prod.map j (id : ℝ → ℝ) (a₁ k p) = φ (σ (t, s)) →
      (φ (σ (t, s))).1 ∈ (𝓡∂ 2).boundary S := by
    intro k p hp' h01 t ht s hs' heq
    have h1 : j (a₁ k p).1 = (φ (σ (t, s))).1 := congrArg Prod.fst heq
    rcases (hj.mem_boundary_iff _).1 (hend k p hp' h01) with hb | hW
    · rwa [h1] at hb
    · rw [h1] at hW
      exact absurd hW (hφW t ht s hs')
  -- the middle point of the lifted ribbon lies on a band of the cut surface
  have hP : φ₁ (σ (0, 0)) ∈ bandSystemSet cl₁ a₁ := by
    rw [hset]
    change Prod.map j (id : ℝ → ℝ) (φ₁ (σ (0, 0))) ∈ bandSystemSet cl a
    rw [hdown 0 h0 0 h0']
    rcases h with ⟨i, t₀, c, e, -, -, hst⟩ | ⟨jj, t₀, c, e, -, -, hst⟩
    · exact Or.inl ⟨i, t₀ + c * 0, e * 0, by simp, hst 0 h0 0 h0'⟩
    · obtain ⟨h1, h2, h3⟩ := hst 0 h0 0 h0'
      exact Or.inr (mem_iUnion.2 ⟨jj, _, ⟨⟨h1, h2⟩, by simp⟩, h3⟩)
  rcases hP with ⟨i₁, s', t', ht', hP⟩ | hP
  · -- the middle point lies on a closed band of the cut surface
    obtain ⟨i', hi'⟩ := hc₁ i₁
    have hPj : cl i' (s', t') = φ (σ (0, 0)) := by
      rw [← hi' s' t' ht', hP, hdown 0 h0 0 h0']
    rcases h with ⟨i, t₀, c, e, hc, he, hst⟩ | ⟨jj, t₀, c, e, hc, he, hst⟩
    · obtain ⟨rfl, -, k, hk⟩ := hp.1.1.2.2.2.1 i' i s' t' (t₀ + c * 0) (e * 0) ht' (by simp)
        (hPj.trans (hst 0 h0 0 h0').symm)
      refine Or.inl ⟨i₁, s', c, e, hc, he, fun t ht s hs' => hlift t ht s hs' _ ?_⟩
      have hes : |e * s| ≤ 1 := by
        rw [abs_mul, he, one_mul]
        exact abs_le.2 hs'
      rw [hi' _ _ hes, ← hst t ht s hs']
      have hper : Function.Periodic (fun x => cl i' (x, e * s)) 1 :=
        fun x => hp.1.1.2.1 i' x (e * s)
      have h2 := (hper.int_mul k) (s' + c * t)
      have h3 : s' + c * t + (k : ℝ) * 1 = t₀ + c * t := by linarith
      rw [h3] at h2
      exact h2.symm
    · obtain ⟨h1, h2, h3⟩ := hst 0 h0 0 h0'
      have hmem : φ (σ (0, 0)) ∈ arcBandSet a := mem_iUnion.2 ⟨jj, _, ⟨⟨h1, h2⟩, by simp⟩, h3⟩
      have hmem' : φ (σ (0, 0)) ∈ bandSet cl := ⟨i', s', t', ht', hPj⟩
      exact absurd hmem (Set.disjoint_left.1 hp.1.2.2.2.2.2 hmem')
  · -- the middle point lies on a rectangle of the cut surface
    obtain ⟨k, p', hp', hPk⟩ := mem_iUnion.1 hP
    obtain ⟨b, u, v, hb, huv, hcov⟩ := ha₁ k
    have huv' : 0 < v - u := sub_pos.2 huv
    have hPj : b (u + p'.1 * (v - u), p'.2) = φ (σ (0, 0)) := by
      rw [← hcov p' hp', hPk, hdown 0 h0 0 h0']
    have hpu : u ≤ u + p'.1 * (v - u) := by nlinarith [hp'.1.1]
    have hpv : u + p'.1 * (v - u) ≤ v := by nlinarith [hp'.1.2]
    -- it suffices that the ribbon is a lengthwise piece of `b` between the parameters `u`, `v`
    suffices key : ∃ c e : ℝ, c ≠ 0 ∧ |e| = 1 ∧ ∀ t ∈ Icc (-3 : ℝ) 3,
        (u ≤ u + p'.1 * (v - u) + c * t ∧ u + p'.1 * (v - u) + c * t ≤ v) ∧
        ∀ s ∈ Icc (-1 : ℝ) 1, b (u + p'.1 * (v - u) + c * t, e * s) = φ (σ (t, s)) by
      obtain ⟨c, e, hc, he, hkey⟩ := key
      refine Or.inr ⟨k, p'.1, c / (v - u), e, div_ne_zero hc huv'.ne', he, fun t ht s hs' => ?_⟩
      obtain ⟨⟨hl, hu⟩, hst⟩ := hkey t ht
      have hmul : (p'.1 + c / (v - u) * t) * (v - u) = p'.1 * (v - u) + c * t := by
        field_simp
      have h01 : p'.1 + c / (v - u) * t ∈ Icc (0 : ℝ) 1 := by
        constructor
        · by_contra hneg
          have hneg := not_le.1 hneg
          nlinarith
        · by_contra hneg
          have hneg := not_le.1 hneg
          nlinarith
      have hes : e * s ∈ Icc (-1 : ℝ) 1 := by
        have h1 : |e * s| ≤ 1 := by
          rw [abs_mul, he, one_mul]
          exact abs_le.2 hs'
        exact abs_le.1 h1
      refine ⟨h01.1, h01.2, hlift t ht s hs' _ ?_⟩
      rw [hcov (p'.1 + c / (v - u) * t, e * s) ⟨h01, hes⟩]
      change b (u + (p'.1 + c / (v - u) * t) * (v - u), e * s) = _
      rw [hmul, ← add_assoc]
      exact hst s hs'
    -- an end of the rectangle under a point of the ribbon lies over the boundary
    have hedge : ∀ {c e : ℝ}, (∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b (u + p'.1 * (v - u) + c * t, e * s) = φ (σ (t, s))) → ∀ t ∈ Icc (-3 : ℝ) 3,
        (u + p'.1 * (v - u) + c * t = u → (b (u, 0)).1 ∈ (𝓡∂ 2).boundary S) ∧
        (u + p'.1 * (v - u) + c * t = v → (b (v, 0)).1 ∈ (𝓡∂ 2).boundary S) := by
      intro c e hst t ht
      have hst0 := hst t ht 0 h0'
      rw [mul_zero] at hst0
      constructor
      · intro htu
        rw [htu] at hst0
        rw [hst0]
        refine hbdry k (0, 0) ⟨h0'', h0'⟩ (Or.inl rfl) t ht 0 h0' ?_
        rw [hcov _ ⟨h0'', h0'⟩, ← hst0]
        simp
      · intro htv
        rw [htv] at hst0
        rw [hst0]
        refine hbdry k (1, 0) ⟨h1', h0'⟩ (Or.inr rfl) t ht 0 h0' ?_
        rw [hcov _ ⟨h1', h0'⟩, ← hst0]
        simp
    -- the ribbon crosses no end of the rectangle: find the parameter of a crossing
    have hcross : ∀ {c : ℝ} {t : ℝ}, t ∈ Icc (-3 : ℝ) 3 → ∀ w : ℝ,
        (u + p'.1 * (v - u) + c * t ≤ w ∧ w ≤ u + p'.1 * (v - u)) ∨
          (u + p'.1 * (v - u) ≤ w ∧ w ≤ u + p'.1 * (v - u) + c * t) →
        ∃ t' ∈ Icc (-3 : ℝ) 3, u + p'.1 * (v - u) + c * t' = w := by
      intro c t ht w hw
      have hcont : ContinuousOn (fun x : ℝ => u + p'.1 * (v - u) + c * x) (uIcc 0 t) :=
        (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      have hmem : w ∈ uIcc (u + p'.1 * (v - u) + c * 0) (u + p'.1 * (v - u) + c * t) := by
        rw [mul_zero, add_zero, mem_uIcc]
        rcases hw with hw | hw
        · exact Or.inr hw
        · exact Or.inl hw
      obtain ⟨t', ht', htw⟩ := intermediate_value_uIcc hcont hmem
      exact ⟨t', uIcc_subset_Icc h0 ht ht', htw⟩
    rcases hb with ⟨i', rfl⟩ | ⟨jj', rfl, hu0, hv1⟩
    · -- the rectangle covers a piece of a closed band
      rcases h with ⟨i, t₀, c, e, hc, he, hst⟩ | ⟨jj, t₀, c, e, hc, he, hst⟩
      · obtain ⟨rfl, -, z, hz⟩ := hp.1.1.2.2.2.1 i' i (u + p'.1 * (v - u)) p'.2 (t₀ + c * 0)
          (e * 0) (abs_le.2 hp'.2) (by simp) (hPj.trans (hst 0 h0 0 h0').symm)
        have hst' : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
            cl i' (u + p'.1 * (v - u) + c * t, e * s) = φ (σ (t, s)) := by
          intro t ht s hs'
          rw [← hst t ht s hs']
          have hper : Function.Periodic (fun x => cl i' (x, e * s)) 1 :=
            fun x => hp.1.1.2.1 i' x (e * s)
          have h2 := (hper.int_mul z) (u + p'.1 * (v - u) + c * t)
          have h3 : u + p'.1 * (v - u) + c * t + (z : ℝ) * 1 = t₀ + c * t := by linarith
          rw [h3] at h2
          exact h2.symm
        have hint : ∀ x : ℝ, (cl i' (x, 0)).1 ∉ (𝓡∂ 2).boundary S := fun x hx =>
          Set.disjoint_left.1 ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).disjoint_interior_boundary
            (hp.1.1.2.2.2.2 i' x 0 (by simp)) (TangleStack.mem_boundary_prod_real_iff.2 hx)
        refine ⟨c, e, hc, he, fun t ht => ⟨⟨?_, ?_⟩, hst' t ht⟩⟩
        · by_contra hneg
          have hneg := not_le.1 hneg
          obtain ⟨t', ht', htw⟩ := hcross ht u (Or.inl ⟨hneg.le, hpu⟩)
          exact hint u ((hedge hst' t' ht').1 htw)
        · by_contra hneg
          have hneg := not_le.1 hneg
          obtain ⟨t', ht', htw⟩ := hcross ht v (Or.inr ⟨hpv, hneg.le⟩)
          exact hint v ((hedge hst' t' ht').2 htw)
      · obtain ⟨h1, h2, h3⟩ := hst 0 h0 0 h0'
        have hmem : φ (σ (0, 0)) ∈ arcBandSet a :=
          mem_iUnion.2 ⟨jj, _, ⟨⟨h1, h2⟩, by simp⟩, h3⟩
        have hmem' : φ (σ (0, 0)) ∈ bandSet cl :=
          ⟨i', u + p'.1 * (v - u), p'.2, abs_le.2 hp'.2, hPj⟩
        exact absurd hmem (Set.disjoint_left.1 hp.1.2.2.2.2.2 hmem')
    · -- the rectangle covers a piece of a rectangle
      have hpar : (u + p'.1 * (v - u), p'.2) ∈ bandRect :=
        ⟨⟨hu0.trans hpu, hpv.trans hv1⟩, hp'.2⟩
      rcases h with ⟨i, t₀, c, e, hc, he, hst⟩ | ⟨jj, t₀, c, e, hc, he, hst⟩
      · have hmem : φ (σ (0, 0)) ∈ arcBandSet a := mem_iUnion.2 ⟨jj', _, hpar, hPj⟩
        have hmem' : φ (σ (0, 0)) ∈ bandSet cl :=
          ⟨i, t₀ + c * 0, e * 0, by simp, hst 0 h0 0 h0'⟩
        exact absurd hmem (Set.disjoint_left.1 hp.1.2.2.2.2.2 hmem')
      · obtain ⟨h1, h2, h3⟩ := hst 0 h0 0 h0'
        obtain ⟨rfl, hpp⟩ := hp.1.2.2.2.1 jj' jj _ hpar _ ⟨⟨h1, h2⟩, by simp⟩ (hPj.trans h3.symm)
        have ht₀ : u + p'.1 * (v - u) = t₀ := by
          have := congrArg Prod.fst hpp
          simpa using this
        have hst' : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
            a jj' (u + p'.1 * (v - u) + c * t, e * s) = φ (σ (t, s)) := by
          intro t ht s hs'
          rw [ht₀]
          exact (hst t ht s hs').2.2
        have hbd : ∀ x ∈ Icc (0 : ℝ) 1, (a jj' (x, 0)).1 ∈ (𝓡∂ 2).boundary S →
            x = 0 ∨ x = 1 := fun x hx hxb =>
          (hp.1.2.2.2.2.1 jj' (x, 0) ⟨hx, h0'⟩).1 (TangleStack.mem_boundary_prod_real_iff.2 hxb)
        refine ⟨c, e, hc, he, fun t ht => ⟨⟨?_, ?_⟩, hst' t ht⟩⟩
        · by_contra hneg
          have hneg := not_le.1 hneg
          obtain ⟨t', ht', htw⟩ := hcross ht u (Or.inl ⟨hneg.le, hpu⟩)
          rcases hbd u ⟨hu0, huv.le.trans hv1⟩ ((hedge hst' t' ht').1 htw) with hu | hu
          · have := (hst t ht 0 h0').1
            rw [ht₀] at hneg
            linarith
          · linarith
        · by_contra hneg
          have hneg := not_le.1 hneg
          obtain ⟨t', ht', htw⟩ := hcross ht v (Or.inr ⟨hpv, hneg.le⟩)
          rcases hbd v ⟨hu0.trans huv.le, hv1⟩ ((hedge hst' t' ht').2 htw) with hv | hv
          · linarith
          · have := (hst t ht 0 h0').2.1
            rw [ht₀] at hneg
            linarith

/-- **A skein triple off the wall lifts to a skein triple.**  Let `Tp`, `TA`, `TB` be a skein
triple in a ball which does not meet the wall, the crossing `Tp` being transverse to the wall.
Then lifts of the three tangles with the same states over the wall form a skein triple: the
bands of the parametrisation of `Tp` of which the two ribbons of the crossing are lengthwise
pieces, divided at the wall, lift to bands of the lift of `Tp`. -/
theorem isSkeinTriple_lift [T2Space S₁] (hj : IsCutMap j W) (hjo : o₁.Preserves o j)
    {Tp TA TB : StatedSurfaceTangle (𝓡∂ 2) S} (hTp : Tp.IsWallTransverse W)
    (ht : StatedTangle.IsSkeinTripleOff o W Tp TA TB)
    {Up UA UB : StatedSurfaceTangle (𝓡∂ 2) S₁} (hUp : Up ∈ lifts j Tp) (hUA : UA ∈ lifts j TA)
    (hUB : UB ∈ lifts j TB)
    (hwA : wallLabels (fun _ : Unit => j) W (fun _ => Up) =
      wallLabels (fun _ : Unit => j) W fun _ => UA)
    (hwB : wallLabels (fun _ : Unit => j) W (fun _ => Up) =
      wallLabels (fun _ : Unit => j) W fun _ => UB) :
    StatedTangle.IsSkeinTriple o₁ Up UA UB := by
  obtain ⟨φ, hφ, hφW, ⟨n, m, cl, a, hp, hset, hcl, ha, hover, hunder⟩, hpic, hA, hB, hdA, hdB,
    heA, heB⟩ := ht
  -- the bands of the crossing, divided at the wall, lift to the cut surface
  have hW : ∀ p ∈ bandSystemSet cl a, ∀ q ∈ bandSystemSet cl a, p.1 ∈ W → q.1 ∈ W →
      connectedComponentIn W p.1 = connectedComponentIn W q.1 → p.2 = q.2 → p = q := by
    obtain ⟨-, -, -, -, -, -, -, -, -, h⟩ := hTp
    rw [hset] at h
    exact h
  obtain ⟨n₁, m₁, cl₁, a₁, hp₁, hset₁, hc₁, ha₁, -⟩ :=
    hj.exists_isTangleParam_preimage hp hcl ha (hj.apply_eq_of_component_heights hp hW)
  -- the ball lifts to the cut surface
  obtain ⟨φ₁, hφ₁, him⟩ := hj.exists_isOrientedBall_lift hjo hφ hφW
  have hpt : ∀ x ∈ standardBall, ∀ q : S₁ × ℝ,
      Prod.map j (id : ℝ → ℝ) q = φ x ↔ q = φ₁ x := by
    intro x hx q
    have h1 := him {x} (singleton_subset_iff.2 hx)
    rw [image_singleton, image_singleton] at h1
    exact ⟨fun hq => (h1 ▸ (show q ∈ Prod.map j (id : ℝ → ℝ) ⁻¹' {φ x} from hq) : q ∈ {φ₁ x}),
      fun hq => (show q ∈ Prod.map j (id : ℝ → ℝ) ⁻¹' {φ x} from h1 ▸ hq)⟩
  have hBp : Up.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' Tp.1.1 := hUp.1 ()
  have hBA : UA.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' TA.1.1 := hUA.1 ()
  have hBB : UB.1.1 = Prod.map j (id : ℝ → ℝ) ⁻¹' TB.1.1 := hUB.1 ()
  have hstrip : ∀ σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ p ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, σ p ∈ standardBall) →
      (IsCrossStrip cl φ σ ∨ IsArcCrossStrip a φ σ) →
      IsCrossStrip cl₁ φ₁ σ ∨ IsArcCrossStrip a₁ φ₁ σ := fun σ hσ h =>
    hj.crossStrip_lift hp hp₁ hset₁ hc₁ ha₁
      (fun t ht s hs' hW' => Set.disjoint_left.1 hφW
        (mem_image_of_mem φ (hσ (t, s) ⟨ht, hs'⟩)) hW')
      (fun t ht s hs' => hpt _ (hσ (t, s) ⟨ht, hs'⟩)) h
  refine ⟨φ₁, hφ₁, ⟨n₁, m₁, cl₁, a₁, hp₁, ?_,
    hstrip overRibbon (fun p hp' => overRibbon_mem_standardBall hp') hover,
    hstrip underRibbon (fun p hp' => underRibbon_mem_standardBall hp') hunder⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hBp, hset₁, hset]
  · rw [him _ Subset.rfl, him _ inter_subset_right, hBp, ← preimage_inter, hpic]
  · rw [him _ Subset.rfl, him _ inter_subset_right, hBA, ← preimage_inter, hA]
  · rw [him _ Subset.rfl, him _ inter_subset_right, hBB, ← preimage_inter, hB]
  · rw [him _ Subset.rfl, hBp, hBA, ← preimage_sdiff, ← preimage_sdiff, hdA]
  · rw [him _ Subset.rfl, hBp, hBB, ← preimage_sdiff, ← preimage_sdiff, hdB]
  · exact hj.snd_eq_of_wallLabels_eq hUp hUA hwA heA
  · exact hj.snd_eq_of_wallLabels_eq hUp hUB hwB heB

end IsCutMap

/-! ### The relations between the state sums -/

namespace IsWallCut

variable [T2Space S₁]

/-- **The skein relation for the state sum of a cut.**  For a skein triple of stated tangles
transverse to the wall whose ball does not meet the wall, the state sum of the crossing is
`q = r²` times that of its `0`-smoothing plus `q⁻¹` times that of its `∞`-smoothing. -/
theorem finsum_lifts_skeinTriple (h : IsWallCut o₁ o j W)
    {Tp TA TB : StatedSurfaceTangle (𝓡∂ 2) S} (hp : Tp.IsWallTransverse W)
    (hA : TA.IsWallTransverse W) (hB : TB.IsWallTransverse W)
    (ht : StatedTangle.IsSkeinTripleOff o W Tp TA TB) :
    ∑ᶠ T₁ ∈ lifts j Tp, StatedSkein.mk o₁ R r T₁ =
      ((r ^ 2 : Rˣ) : R) • ∑ᶠ T₁ ∈ lifts j TA, StatedSkein.mk o₁ R r T₁ +
        (((r ^ 2)⁻¹ : Rˣ) : R) • ∑ᶠ T₁ ∈ lifts j TB, StatedSkein.mk o₁ R r T₁ :=
  h.isCutMap.finsum_lifts_eq_smul_add_smul hp hA hB ht.wallEnds_eq.1 ht.wallEnds_eq.2 _ _
    fun _ hUp _ hUA _ hUB hwA hwB => StatedSkein.mk_skein
      (h.isCutMap.isSkeinTriple_lift h.preserves hp ht hUp hUA hUB hwA hwB)

/-- **The trivial loop relation for the state sum of a cut.**  If `T'` is the union of `T` with
a trivial loop in a ball which does not meet the wall, both being transverse to the wall, then
the state sum of `T'` is `-(q² + q⁻²)` times that of `T`, with `q = r²`. -/
theorem finsum_lifts_trivialLoop (h : IsWallCut o₁ o j W)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) (ht : StatedTangle.IsTrivialLoopUnionOff o W T T') :
    ∑ᶠ T₁ ∈ lifts j T', StatedSkein.mk o₁ R r T₁ =
      -((((r ^ 2 : Rˣ) : R) * ((r ^ 2 : Rˣ) : R) +
        (((r ^ 2)⁻¹ : Rˣ) : R) * (((r ^ 2)⁻¹ : Rˣ) : R)) •
          ∑ᶠ T₁ ∈ lifts j T, StatedSkein.mk o₁ R r T₁) := by
  rw [← neg_smul]
  refine h.isCutMap.finsum_lifts_eq_smul hT' hT ht.wallEnds_eq _ fun T₁' hT₁' T₁ hT₁ hw => ?_
  rw [neg_smul]
  exact StatedSkein.mk_loop (h.isCutMap.isTrivialLoopUnion_lift h.preserves ht hT₁ hT₁' hw.symm)

/-- **The trivial arc relation for the state sum of a cut.**  If `T'` is the union of `T` with a
trivial arc in a half-ball which does not meet the wall, with the state `+` on the higher end
and the state `-` on the lower end, both tangles being transverse to the wall, then the state
sum of `T'` is `r⁻¹`, that is `q^(-1/2)`, times that of `T`. -/
theorem finsum_lifts_trivialArc (h : IsWallCut o₁ o j W)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W) (ht : StatedTangle.IsTrivialArcUnionOff o W 1 (-1) T T') :
    ∑ᶠ T₁ ∈ lifts j T', StatedSkein.mk o₁ R r T₁ =
      ((r⁻¹ : Rˣ) : R) • ∑ᶠ T₁ ∈ lifts j T, StatedSkein.mk o₁ R r T₁ :=
  h.isCutMap.finsum_lifts_eq_smul hT' hT ht.wallEnds_eq _ fun _ hT₁' _ hT₁ hw =>
    StatedSkein.mk_trivialArc (h.isCutMap.isTrivialArcUnion_lift h.preserves ht hT₁ hT₁' hw.symm)

/-- **The trivial arc relation for the state sum of a cut.**  If `T'` is the union of `T` with a
trivial arc in a half-ball which does not meet the wall, with the same state on its two ends,
both tangles being transverse to the wall, then the state sum of `T'` is zero. -/
theorem finsum_lifts_trivialArc_eq_zero (h : IsWallCut o₁ o j W)
    {T T' : StatedSurfaceTangle (𝓡∂ 2) S} (hT : T.IsWallTransverse W)
    (hT' : T'.IsWallTransverse W)
    (ht : StatedTangle.IsTrivialArcUnionOff o W 1 1 T T' ∨
      StatedTangle.IsTrivialArcUnionOff o W (-1) (-1) T T') :
    ∑ᶠ T₁ ∈ lifts j T', StatedSkein.mk o₁ R r T₁ = 0 := by
  have hends : wallEnds W T' = wallEnds W T := ht.elim (fun ht => ht.wallEnds_eq)
    fun ht => ht.wallEnds_eq
  refine (h.isCutMap.finsum_lifts_eq_smul hT' hT hends 0 fun T₁' hT₁' T₁ hT₁ hw => ?_).trans
    (zero_smul R _)
  rw [zero_smul]
  exact StatedSkein.mk_trivialArc_eq_zero (ht.imp
    (fun ht => h.isCutMap.isTrivialArcUnion_lift h.preserves ht hT₁ hT₁' hw.symm)
    fun ht => h.isCutMap.isTrivialArcUnion_lift h.preserves ht hT₁ hT₁' hw.symm)

/-- **The state exchange relation for the state sum of a cut.**  Let `T₁`, `T₂`, `T₃` be stated
tangles transverse to the wall, related by an exchange of states in a half-ball which does not
meet the wall: `T₁` has the state `-` on the higher and `+` on the lower of two consecutive
ends, `T₂` has the two states exchanged and `T₃` a cap in place of the two strands.  Then the
state sum of `T₁` is `r⁴`, that is `q²`, times that of `T₂` plus `r⁻¹`, that is `q^(-1/2)`,
times that of `T₃`. -/
theorem finsum_lifts_stateExchange (h : IsWallCut o₁ o j W)
    {T₁ T₂ T₃ : StatedSurfaceTangle (𝓡∂ 2) S} (h₁ : T₁.IsWallTransverse W)
    (h₂ : T₂.IsWallTransverse W) (h₃ : T₃.IsWallTransverse W)
    (ht : StatedTangle.IsStateExchangeOff o W (-1) 1 T₁ T₂ T₃) :
    ∑ᶠ T' ∈ lifts j T₁, StatedSkein.mk o₁ R r T' =
      ((r ^ 4 : Rˣ) : R) • ∑ᶠ T' ∈ lifts j T₂, StatedSkein.mk o₁ R r T' +
        ((r⁻¹ : Rˣ) : R) • ∑ᶠ T' ∈ lifts j T₃, StatedSkein.mk o₁ R r T' :=
  h.isCutMap.finsum_lifts_eq_smul_add_smul h₁ h₂ h₃ ht.wallEnds_eq.1 ht.wallEnds_eq.2 _ _
    fun _ hU₁ _ hU₂ _ hU₃ hw₂ hw₃ => StatedSkein.mk_stateExchange
      (h.isCutMap.isStateExchange_lift h.preserves ht hU₁ hU₂ hU₃ hw₂ hw₃)

end IsWallCut

end Skein

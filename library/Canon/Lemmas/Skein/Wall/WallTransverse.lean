/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.FamilyTrans
import Canon.Lemmas.Skein.Wall.GermDiffeo
import Canon.Lemmas.Skein.Wall.WallBoxStep
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallFinite

/-!
# Transversality to the wall by a chain of box steps

Finitely many germs of tangles are carried to germs whose cores cross the wall transversally by
the end of one smooth family of diffeomorphisms of the thickened surface.  The wall points of the
cores form a compact set, which is covered by the open unit discs of finitely many wall charts
centred at wall points.  One box step for each of these charts makes the cores transverse over
its disc and keeps what was reached before; the steps are run through one after the other by one
smooth family.  The points of the cores which do not lie over the discs are kept off the wall by
asking the family to map one more compact set into one more open set.

The chain is proved from the box step as a hypothesis, in the form in which it is used: for the
germs of the given numbers of components and one more pair of a compact set and an open set.
The box step itself is
`Skein.KRel.IsWallChart.exists_diffeomorph_family_isCoreTransverseOver_union`.

## Main results

* `Skein.KRel.exists_centred_isWallChart`: a wall chart centred at a given point of the wall.
* `Skein.KRel.exists_diffeomorph_family_isCoreTransverseOver_of_finset`: the chain of box steps
  over a finite set of wall charts, run through by one smooth family.
* `Skein.KRel.exists_diffeomorph_family_isCoreTransverse_of_boxStep`: transversality to the wall
  by one smooth family of diffeomorphisms, from the box step.
* `Skein.KRel.exists_diffeomorph_family_isCoreTransverse`: transversality to the wall by one
  smooth family of diffeomorphisms.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-! ### Cores under a diffeomorphism, and the points of the cores -/

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- Every point of a core of a germ of a tangle is the point of a parameter in `[0, 1]`. -/
theorem IsTangleGerm.core_mem_image_Icc {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) k) : core c a k s ∈ core c a k '' Icc (0 : ℝ) 1 := by
  rcases k with i | j
  · have hper : Function.Periodic (fun s : ℝ => c i (s, 0)) 1 := fun s => hg.closed.2.1 i s 0
    have hfr : c i (Int.fract s, 0) = c i (s, 0) := by
      have h2 := hper.int_mul ⌊s⌋ (Int.fract s)
      simp only [mul_one, Int.fract_add_floor] at h2
      exact h2.symm
    exact ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hfr⟩
  · exact ⟨s, hs, rfl⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The points of a core of a germ of a tangle form a compact set. -/
theorem IsTangleGerm.isCompact_core_image {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ}
    {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) (k : Fin n ⊕ Fin m) :
    IsCompact (core c a k '' Icc (0 : ℝ) 1) :=
  isCompact_Icc.image_of_continuousOn ((hg.continuousOn_core k).mono (Icc_subset_coreDom k))

/-! ### Wall charts centred at a point of the wall -/

/-- The open unit disc of the base chart of a wall chart is an open set of the surface. -/
theorem IsWallChart.isOpen_symm_image_ball {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ) :
    IsOpen (e.symm '' Metric.ball 0 1) :=
  e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by
    rw [OpenPartialHomeomorph.symm_source, hψ.isFibreChart.target_eq]
    exact subset_univ _)

/-- The image of a set of the plane under the inverse of the base chart of a wall chart lies in
the domain of the chart. -/
theorem IsWallChart.mem_source_of_mem_symm_image {o : Manifold.Orientation I S} {W : Set S}
    {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ : IsWallChart o W e ψ)
    {A : Set (EuclideanSpace ℝ (Fin 2))} {x : S} (hx : x ∈ e.symm '' A) : x ∈ e.source := by
  obtain ⟨y, -, rfl⟩ := hx
  exact e.map_target (by rw [hψ.isFibreChart.target_eq]; exact mem_univ _)

/-- Every point of the wall is the centre of a wall chart: it lies in the open unit disc of the
base chart. -/
theorem exists_centred_isWallChart {o : Manifold.Orientation I S} {W : Set S}
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {x : S} (hx : x ∈ W) :
    ∃ p : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 3) → S × ℝ),
      IsWallChart o W p.1 p.2 ∧ x ∈ p.1.symm '' Metric.ball 0 1 := by
  obtain ⟨e, ψ, hψ, hxe⟩ := hchart x hx
  obtain ⟨e', ψ', hψ', hsrc, he'⟩ := hψ.translate (e x 1)
  have h0 : e x 0 = 0 := (hψ.mem_wall_iff x hxe).1 hx
  have hzero : e' x = 0 := by
    rw [he' x hxe]
    ext i
    fin_cases i <;> simp [h0]
  refine ⟨(e', ψ'), hψ', ⟨0, Metric.mem_ball_self one_pos, ?_⟩⟩
  show e'.symm 0 = x
  rw [← hzero, e'.left_inv (hsrc ▸ hxe)]

/-! ### The chain of box steps -/

/-- **The chain of box steps over a finite set of wall charts, as one smooth family.**  Suppose
that the box step holds for the wall `W`, the closed set `Q`, germs with the given numbers of
components and the index type `κ`.  Let `s` be a finite set of wall charts whose open unit discs,
minus `Q`, lie in a set `R` of the surface.  Then there is a smooth family of diffeomorphisms
`Ψ v` of the thickened surface, starting at the identity, such that for the times `0 ≤ v ≤ 1`
the moved points do not lie over `Q` and lie over the interior of the surface, and the compact
sets `K k` are mapped into the open sets `U k`; `Ψ 1` keeps the points over `R` over `R` and
carries every germ to one whose cores cross the wall transversally over the discs of the charts
minus `Q`; cores which cross the wall transversally do so at all times; and a germ in good
position is in good position at all times. -/
theorem exists_diffeomorph_family_isCoreTransverseOver_of_finset
    {o : Manifold.Orientation I S} {W X : Set S} {ι : Type*} {n m : ι → ℕ} {Q : Set S}
    {κ : Type*}
    (hbox : ∀ (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ), IsWallChart o W e ψ →
      ∀ (c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ) (a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ),
      (∀ j, IsTangleGerm I X (c j) (a j)) →
      ∀ K U : κ → Set (S × ℝ), (∀ k, IsCompact (K k)) → (∀ k, IsOpen (U k)) →
      (∀ k, K k ⊆ U k) →
      ∃ (φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) (B : Set (S × ℝ)),
        IsClosed B ∧ (∀ x ∈ B, x.1 ∈ e.symm '' Metric.closedBall 0 1) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧ (∀ x, φ 0 x = x) ∧
        (∀ v x, φ v x ≠ x → x ∈ B ∧ x.1 ∈ e.symm '' Metric.ball 0 1 \ Q ∧
          (φ v x).1 ∈ e.symm '' Metric.ball 0 1 \ Q) ∧
        (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, φ v '' K k ⊆ U k) ∧
        (∀ j (R : Set S), IsCoreTransverseOver o W (c j) (a j) R →
          IsCoreTransverseOver o W (fun i q => φ 1 (c j i q)) (fun i q => φ 1 (a j i q))
            (R ∪ (e.symm '' Metric.ball 0 1 \ Q))) ∧
        (∀ j, IsCoreTransverse o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
          IsCoreTransverse o W (fun i q => φ v (c j i q)) (fun i q => φ v (a j i q))) ∧
        ∀ j, IsCoreGood o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
          IsCoreGood o W (fun i q => φ v (c j i q)) (fun i q => φ v (a j i q)))
    {c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ} {a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ}
    (hg : ∀ j, IsTangleGerm I X (c j) (a j)) {K U : κ → Set (S × ℝ)}
    (hK : ∀ k, IsCompact (K k)) (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) (R : Set S)
    (s : Finset (OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 3) → S × ℝ)))
    (hs : ∀ p ∈ s, IsWallChart o W p.1 p.2 ∧ p.1.symm '' Metric.ball 0 1 \ Q ⊆ R) :
    ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ x, Ψ v x ≠ x → x.1 ∉ Q ∧ I.IsInteriorPoint x.1) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
      (∀ x : S × ℝ, x.1 ∈ R → (Ψ 1 x).1 ∈ R) ∧
      (∀ j, IsCoreTransverseOver o W (fun i q => Ψ 1 (c j i q)) (fun i q => Ψ 1 (a j i q))
        (⋃ p ∈ s, p.1.symm '' Metric.ball 0 1 \ Q)) ∧
      (∀ j, IsCoreTransverse o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreTransverse o W (fun i q => Ψ v (c j i q)) (fun i q => Ψ v (a j i q))) ∧
      ∀ j, IsCoreGood o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreGood o W (fun i q => Ψ v (c j i q)) (fun i q => Ψ v (a j i q)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => Diffeomorph.refl (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) ∞, contMDiff_snd, fun x => rfl,
      fun v _ x hx => absurd rfl hx, fun v _ k => ?_, fun x hx => hx, fun j => ?_,
      fun j hj v _ => hj, fun j hj v _ => hj⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact hKU k hx
    · exact (isCoreTransverseOver_empty o W (c j) (a j)).mono (by simp)
  | insert p s hps ih =>
    obtain ⟨Ψ, hΨ, hΨ0, hmoved, hKΨ, hRΨ, hover, hT, hG⟩ :=
      ih fun p' hp' => hs p' (Finset.mem_insert_of_mem hp')
    obtain ⟨hp, hpR⟩ := hs p (Finset.mem_insert_self p s)
    have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hfix : ∀ x : S × ℝ, x.1 ∈ I.boundary S → Ψ 1 x = x := by
      intro x hx
      by_contra h
      exact (I.isBoundaryPoint_iff_not_isInteriorPoint x.1).1 hx (hmoved 1 h01 x h).2
    obtain ⟨φ, B, -, -, hφ, hφ0, hmove, hφK, hφR, hφT, hφG⟩ :=
      hbox p.1 p.2 hp (fun j i q => Ψ 1 (c j i q)) (fun j i q => Ψ 1 (a j i q))
        (fun j => (hg j).comp_diffeomorph (Ψ 1) hfix) (fun k => Ψ 1 '' K k) U
        (fun k => (hK k).image (Ψ 1).continuous) hU (fun k => hKΨ 1 h01 k)
    obtain ⟨Ξ, hΞ, hΞ0, hΞ1, hΞv⟩ := exists_diffeomorph_family_trans hΨ hφ hΨ0 hφ0
    have hfun1 : ∀ j, (fun i q => Ξ 1 (c j i q)) = fun i q => φ 1 (Ψ 1 (c j i q)) :=
      fun j => funext fun i => funext fun q => hΞ1 _
    have hfun1' : ∀ j, (fun i q => Ξ 1 (a j i q)) = fun i q => φ 1 (Ψ 1 (a j i q)) :=
      fun j => funext fun i => funext fun q => hΞ1 _
    refine ⟨Ξ, hΞ, hΞ0, fun v hv x hx => ?_, fun v hv k => ?_, fun x hx => ?_, fun j => ?_,
      fun j hj v hv => ?_, fun j hj v hv => ?_⟩
    · rcases hΞv v hv with ⟨v', hv', h⟩ | ⟨v', hv', h⟩
      · rw [h] at hx
        exact hmoved v' hv' x hx
      · rw [h] at hx
        by_cases hΨx : Ψ 1 x = x
        · rw [hΨx] at hx
          obtain ⟨-, ⟨hD, hQ'⟩, -⟩ := hmove v' x hx
          exact ⟨hQ', hp.isInteriorPoint (hp.mem_source_of_mem_symm_image hD)⟩
        · exact hmoved 1 h01 x hΨx
    · rcases hΞv v hv with ⟨v', hv', h⟩ | ⟨v', hv', h⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [h]
        exact hKΨ v' hv' k ⟨x, hx, rfl⟩
      · rintro _ ⟨x, hx, rfl⟩
        rw [h]
        exact hφK v' hv' k ⟨Ψ 1 x, ⟨x, hx, rfl⟩, rfl⟩
    · rw [hΞ1]
      by_cases h : φ 1 (Ψ 1 x) = Ψ 1 x
      · rw [h]
        exact hRΨ x hx
      · exact hpR (hmove 1 _ h).2.2
    · rw [hfun1 j, hfun1' j]
      refine (hφR j _ (hover j)).mono ?_
      rw [Finset.set_biUnion_insert]
      rintro y (hy | hy)
      · exact Or.inr hy
      · exact Or.inl hy
    · rcases hΞv v hv with ⟨v', hv', h⟩ | ⟨v', hv', h⟩
      · have h1 : (fun i q => Ξ v (c j i q)) = fun i q => Ψ v' (c j i q) :=
          funext fun i => funext fun q => h _
        have h2 : (fun i q => Ξ v (a j i q)) = fun i q => Ψ v' (a j i q) :=
          funext fun i => funext fun q => h _
        rw [h1, h2]
        exact hT j hj v' hv'
      · have h1 : (fun i q => Ξ v (c j i q)) = fun i q => φ v' (Ψ 1 (c j i q)) :=
          funext fun i => funext fun q => h _
        have h2 : (fun i q => Ξ v (a j i q)) = fun i q => φ v' (Ψ 1 (a j i q)) :=
          funext fun i => funext fun q => h _
        rw [h1, h2]
        exact hφT j (hT j hj 1 h01) v' hv'
    · rcases hΞv v hv with ⟨v', hv', h⟩ | ⟨v', hv', h⟩
      · have h1 : (fun i q => Ξ v (c j i q)) = fun i q => Ψ v' (c j i q) :=
          funext fun i => funext fun q => h _
        have h2 : (fun i q => Ξ v (a j i q)) = fun i q => Ψ v' (a j i q) :=
          funext fun i => funext fun q => h _
        rw [h1, h2]
        exact hG j hj v' hv'
      · have h1 : (fun i q => Ξ v (c j i q)) = fun i q => φ v' (Ψ 1 (c j i q)) :=
          funext fun i => funext fun q => h _
        have h2 : (fun i q => Ξ v (a j i q)) = fun i q => φ v' (Ψ 1 (a j i q)) :=
          funext fun i => funext fun q => h _
        rw [h1, h2]
        exact hφG j (hG j hj 1 h01) v' hv'

/-! ### Transversality to the wall -/

/-- **Transversality to the wall by a chain of box steps.**  Suppose that the box step holds for
the closed wall `W`, the closed set `Q` off the wall, germs with the given numbers of components
and one more pair of a compact set and an open set than the given pairs `K k`, `U k`.  Then
finitely many germs of tangles are carried to germs whose cores cross the wall transversally by
the end of one smooth family of diffeomorphisms `Ψ v` of the thickened surface, starting at the
identity, which fixes the points over `Q` and over the boundary, maps the compact sets `K k`
into the open sets `U k` containing them, keeps transverse, at all times, the cores which are
transverse, and keeps in good position, at all times, the germs which are in good position. -/
theorem exists_diffeomorph_family_isCoreTransverse_of_boxStep
    (o : Manifold.Orientation I S) {W X : Set S} (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {Q : Set S} (hQW : Disjoint Q W) {κ : Type*}
    (hbox : ∀ (e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ), IsWallChart o W e ψ →
      ∀ (c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ) (a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ),
      (∀ j, IsTangleGerm I X (c j) (a j)) →
      ∀ K U : Option κ → Set (S × ℝ), (∀ k, IsCompact (K k)) → (∀ k, IsOpen (U k)) →
      (∀ k, K k ⊆ U k) →
      ∃ (φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ)) (B : Set (S × ℝ)),
        IsClosed B ∧ (∀ x ∈ B, x.1 ∈ e.symm '' Metric.closedBall 0 1) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧ (∀ x, φ 0 x = x) ∧
        (∀ v x, φ v x ≠ x → x ∈ B ∧ x.1 ∈ e.symm '' Metric.ball 0 1 \ Q ∧
          (φ v x).1 ∈ e.symm '' Metric.ball 0 1 \ Q) ∧
        (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, φ v '' K k ⊆ U k) ∧
        (∀ j (R : Set S), IsCoreTransverseOver o W (c j) (a j) R →
          IsCoreTransverseOver o W (fun i q => φ 1 (c j i q)) (fun i q => φ 1 (a j i q))
            (R ∪ (e.symm '' Metric.ball 0 1 \ Q))) ∧
        (∀ j, IsCoreTransverse o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
          IsCoreTransverse o W (fun i q => φ v (c j i q)) (fun i q => φ v (a j i q))) ∧
        ∀ j, IsCoreGood o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
          IsCoreGood o W (fun i q => φ v (c j i q)) (fun i q => φ v (a j i q)))
    {c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ} {a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ}
    (hg : ∀ j, IsTangleGerm I X (c j) (a j)) {K U : κ → Set (S × ℝ)}
    (hK : ∀ k, IsCompact (K k)) (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, x.1 ∈ Q ∪ I.boundary S → Ψ v x = x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
      (∀ j, IsCoreTransverse o W (fun i q => Ψ 1 (c j i q)) (fun i q => Ψ 1 (a j i q))) ∧
      (∀ j, IsCoreTransverse o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreTransverse o W (fun i q => Ψ v (c j i q)) (fun i q => Ψ v (a j i q))) ∧
      ∀ j, IsCoreGood o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreGood o W (fun i q => Ψ v (c j i q)) (fun i q => Ψ v (a j i q)) := by
  classical
  -- the points of the cores
  set P : Set (S × ℝ) := ⋃ j, ⋃ k, core (c j) (a j) k '' Icc (0 : ℝ) 1 with hP
  have hPc : IsCompact P :=
    isCompact_iUnion fun j => isCompact_iUnion fun k => (hg j).isCompact_core_image k
  have hmemP : ∀ j k, ∀ s ∈ coreDom (n := n j) (m := m j) k, core (c j) (a j) k s ∈ P :=
    fun j k s hs => mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, (hg j).core_mem_image_Icc k hs⟩⟩
  -- the wall points of the shadows of the cores
  have hZc : IsCompact (W ∩ Prod.fst '' P) :=
    (hPc.image continuous_fst).inter_left hW
  -- a centred wall chart at every point of the wall
  choose p hp hpmem using fun x : W => exists_centred_isWallChart hchart x.2
  obtain ⟨t, ht⟩ := hZc.elim_finite_subcover (fun x : W => (p x).1.symm '' Metric.ball 0 1)
    (fun x => (hp x).isOpen_symm_image_ball) fun x hx => mem_iUnion.2 ⟨⟨x, hx.1⟩, hpmem ⟨x, hx.1⟩⟩
  set T : Finset (OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)) ×
      (EuclideanSpace ℝ (Fin 3) → S × ℝ)) := t.image p with hT
  have hTchart : ∀ p' ∈ T, IsWallChart o W p'.1 p'.2 := by
    intro p' hp'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hp'
    exact hp x
  -- the union of the discs
  set O : Set S := ⋃ p' ∈ T, p'.1.symm '' Metric.ball 0 1 with hO
  have hOo : IsOpen O := isOpen_biUnion fun p' hp' => (hTchart p' hp').isOpen_symm_image_ball
  have hZO : W ∩ Prod.fst '' P ⊆ O := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact mem_biUnion (Finset.mem_image_of_mem p hy) hxy
  set R : Set S := ⋃ p' ∈ T, p'.1.symm '' Metric.ball 0 1 \ Q with hR
  have hOR : ∀ x, x ∈ O → x ∉ Q → x ∈ R := by
    intro x hx hxQ
    obtain ⟨p', hp', hxp⟩ := mem_iUnion₂.1 hx
    exact mem_biUnion hp' ⟨hxp, hxQ⟩
  -- one more pair: the points of the cores off the discs stay off the wall
  set K₀ : Set (S × ℝ) := P ∩ Prod.fst ⁻¹' Oᶜ with hK₀
  set U₀ : Set (S × ℝ) := Prod.fst ⁻¹' Wᶜ with hU₀
  have hK₀c : IsCompact K₀ := hPc.inter_right (hOo.isClosed_compl.preimage continuous_fst)
  have hU₀o : IsOpen U₀ := hW.isOpen_compl.preimage continuous_fst
  have hK₀U₀ : K₀ ⊆ U₀ := fun x hx hxW => hx.2 (hZO ⟨hxW, x, hx.1, rfl⟩)
  obtain ⟨Ψ, hΨ, hΨ0, hmoved, hKΨ, hRΨ, hover, hTr, hG⟩ :=
    exists_diffeomorph_family_isCoreTransverseOver_of_finset hbox hg
      (K := fun k : Option κ => k.elim K₀ K) (U := fun k : Option κ => k.elim U₀ U)
      (fun k => by rcases k with _ | k; exacts [hK₀c, hK k])
      (fun k => by rcases k with _ | k; exacts [hU₀o, hU k])
      (fun k => by rcases k with _ | k; exacts [hK₀U₀, hKU k]) R T
      fun p' hp' => ⟨hTchart p' hp', subset_biUnion_of_mem (u := fun p' : OpenPartialHomeomorph S
        (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 3) → S × ℝ) =>
          p'.1.symm '' Metric.ball 0 1 \ Q) hp'⟩
  have h01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hstep : ∀ v : ℝ, Fibred.step v ∈ Icc (0 : ℝ) 1 := Fibred.step_mem_Icc
  have hstep0 : Fibred.step 0 = 0 := Fibred.step_eq_zero (by norm_num)
  have hstep1 : Fibred.step 1 = 1 := Fibred.step_eq_one (by norm_num)
  have hfix : ∀ v ∈ Icc (0 : ℝ) 1, ∀ x : S × ℝ, x.1 ∈ Q ∪ I.boundary S → Ψ v x = x := by
    intro v hv x hx
    by_contra h
    obtain ⟨h1, h2⟩ := hmoved v hv x h
    rcases hx with hx | hx
    · exact h1 hx
    · exact (I.isBoundaryPoint_iff_not_isInteriorPoint x.1).1 hx h2
  refine ⟨fun v => Ψ (Fibred.step v), ?_, fun x => ?_, fun v x hx => hfix _ (hstep v) x hx,
    fun v _ k => ?_, fun j => ?_, fun j hj v _ => hTr j hj _ (hstep v),
    fun j hj v _ => hG j hj _ (hstep v)⟩
  · have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
        fun q : ℝ × S × ℝ => (Fibred.step q.1, q.2) :=
      (Fibred.contDiff_step.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact hΨ.comp h1
  · show Ψ (Fibred.step 0) x = x
    rw [hstep0, hΨ0]
  · exact hKΨ _ (hstep v) (some k)
  · show IsCoreTransverse o W (fun i q => Ψ (Fibred.step 1) (c j i q))
      (fun i q => Ψ (Fibred.step 1) (a j i q))
    rw [hstep1]
    refine (hover j).isCoreTransverse fun k s hs hsW => ?_
    rw [core_comp] at hsW ⊢
    have hmem := hmemP j k s hs
    by_cases hO' : (core (c j) (a j) k s).1 ∈ O
    · by_cases hQ' : (core (c j) (a j) k s).1 ∈ Q
      · rw [hfix 1 h01 _ (Or.inl hQ')] at hsW
        exact absurd hsW (disjoint_left.1 hQW hQ')
      · exact hRΨ _ (hOR _ hO' hQ')
    · exact absurd hsW (hKΨ 1 h01 none ⟨_, ⟨hmem, hO'⟩, rfl⟩)

/-- **Transversality to the wall.**  Let `W` be a closed subset of a Hausdorff surface each point
of which lies in a wall chart, and let `Q` be a closed set disjoint from `W`.  Finitely many
germs of tangles are carried to germs whose cores cross the wall transversally by the end of one
smooth family of diffeomorphisms `Ψ v` of the thickened surface, starting at the identity, which
fixes the points over `Q` and over the boundary, maps the compact sets `K k` into the open sets
`U k` containing them, keeps transverse, at all times, the cores which are transverse, and keeps
in good position, at all times, the germs which are in good position. -/
theorem exists_diffeomorph_family_isCoreTransverse [T2Space S]
    (o : Manifold.Orientation I S) {W X : Set S} (hW : IsClosed W)
    (hchart : ∀ x ∈ W, ∃ e ψ, IsWallChart o W e ψ ∧ x ∈ e.source) {ι : Type*} [Finite ι]
    {n m : ι → ℕ} {c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ} {a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ}
    (hg : ∀ j, IsTangleGerm I X (c j) (a j)) {Q : Set S} (hQ : IsClosed Q) (hQW : Disjoint Q W)
    {κ : Type*} [Finite κ] {K U : κ → Set (S × ℝ)} (hK : ∀ k, IsCompact (K k))
    (hU : ∀ k, IsOpen (U k)) (hKU : ∀ k, K k ⊆ U k) :
    ∃ Ψ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × S × ℝ => Ψ q.1 q.2) ∧ (∀ x, Ψ 0 x = x) ∧
      (∀ v x, x.1 ∈ Q ∪ I.boundary S → Ψ v x = x) ∧
      (∀ v ∈ Icc (0 : ℝ) 1, ∀ k, Ψ v '' K k ⊆ U k) ∧
      (∀ j, IsCoreTransverse o W (fun i q => Ψ 1 (c j i q)) (fun i q => Ψ 1 (a j i q))) ∧
      (∀ j, IsCoreTransverse o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreTransverse o W (fun i q => Ψ v (c j i q)) (fun i q => Ψ v (a j i q))) ∧
      ∀ j, IsCoreGood o W (c j) (a j) → ∀ v ∈ Icc (0 : ℝ) 1,
        IsCoreGood o W (fun i q => Ψ v (c j i q)) (fun i q => Ψ v (a j i q)) :=
  exists_diffeomorph_family_isCoreTransverse_of_boxStep o hW hchart hQW
    (fun _ _ hψ _ _ hg' _ _ hK' hU' hKU' =>
      hψ.exists_diffeomorph_family_isCoreTransverseOver_union hW hchart hg' hQ hK' hU' hKU') hg hK
    hU hKU

end Skein.KRel

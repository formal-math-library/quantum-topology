import Canon.Lemmas.Export.Skein.VerticalLift
import Canon.Lemmas.QuantumTrace.Lead.StatedStack
import Canon.Lemmas.Skein.TangleEnds

/-!
# Families of stated arcs

Officially a diagram of a surface is lifted to a stated tangle by heights along its curves and the
vertical framing, `Export.IsVerticalLift`.  The proofs use the lifts of diagrams without crossings
whose components are arcs, `Skein.IsStatedArcFamily`, and name the heights, the half-width of the
bands and the states.

## Main result

* `Published3.Links.StatedArcFamily.isStatedArcFamily_iff`: such a family is an official lift of
  its arcs, with the named bands and states.
-/

open Set Skein
open scoped Manifold ContDiff

namespace Published3.Links.StatedArcFamily

variable {D : Type*}

/-- A point over a disjoint family of arcs lies on their vertical bands when its height is within
the half-width. -/
theorem mem_bands_iff {m : ℕ} {α : Fin m → ℝ → D} {η : Fin m → ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hinj : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, α i s = α j t → i = j ∧ s = t)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    (α j t, x) ∈ (⋃ i, verticalBand (α i) (η i) r '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1)) ↔
      |x - η j t| ≤ r := by
  rw [mem_iUnion]
  constructor
  · rintro ⟨i, ⟨s, u⟩, ⟨hs, hu⟩, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    obtain ⟨rfl, rfl⟩ := hinj i s hs j t ht e1
    rw [← e2, add_sub_cancel_left, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_le.2 hu)
  · intro h
    refine ⟨j, (t, (x - η j t) / r), ⟨ht, abs_le.1 ?_⟩, Prod.ext rfl ?_⟩
    · rw [abs_div, abs_of_pos hr]
      exact div_le_one_of_le₀ h hr.le
    · simp only [verticalBand]
      field_simp
      ring

variable [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D] [IsManifold (𝓡∂ 2) ∞ D]

/-- **Families of stated arcs.**  A stated tangle is the family of vertical bands of half-width `r`
over the arcs `α j`, at the heights `η j` and with the states `σ j`, exactly when it is an official
lift of the diagram of these arcs, the diagram has no crossings, and the bands and the ends with
their states are the given ones. -/
theorem isStatedArcFamily_iff (T : StatedSurfaceTangle (𝓡∂ 2) D) {m : ℕ} (α : Fin m → ℝ → D)
    (η : Fin m → ℝ → ℝ) (r : ℝ) (σ : Fin m → Bool → ℤˣ) :
    IsStatedArcFamily T α η r σ ↔
      Export.IsVerticalLift T (fun _ => false) α ∧
      (∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, α i s = α j t → i = j ∧ s = t) ∧
      0 < r ∧ T.1 = (bandSystemSet (fun i : Fin 0 => i.elim0) fun j => verticalBand (α j) (η j) r,
        bandEnds (fun j => verticalBand (α j) (η j) r) σ) := by
  have hset : (bandSystemSet (fun i : Fin 0 => i.elim0) fun j => verticalBand (α j) (η j) r) =
      ⋃ i, verticalBand (α i) (η i) r '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) := by
    rw [bandSystemSet, bandSet_fin_zero, empty_union]
    rfl
  constructor
  · rintro ⟨hr, h1, h2, h3, h4, h, rfl⟩
    have h4' : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, α i s = α j t → i = j ∧ s = t :=
      fun i s hs j t ht e => h4 i j s hs t ht e
    refine ⟨Export.isVerticalLift_of_crossingless (η := η) (r := r)
      (fun i => ⟨h1 i, h2 i, fun h => absurd h (by simp)⟩)
      (fun i s hs j t ht e => ?_) hr (fun i => ⟨h3 i, fun h => absurd h (by simp)⟩) hset, h4', hr,
      rfl⟩
    obtain ⟨rfl, rfl⟩ := h4' i s hs j t ht e
    exact ⟨rfl, Or.inl rfl⟩
  · rintro ⟨⟨h1, -, η', r', hr', hη', hT'⟩, hinj, hr, hT⟩
    change T.1.1 = ⋃ i, verticalBand (α i) (η' i) r' '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1) 1) at hT'
    have hη : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, η j t = η' j t := by
      intro j t ht
      have h (x : ℝ) : |x - η j t| ≤ r ↔ |x - η' j t| ≤ r' := by
        rw [← mem_bands_iff hr hinj j ht, ← mem_bands_iff hr' hinj j ht, ← hT', hT, hset]
      have e1 := (abs_le.1 ((h (η j t + r)).1 (by simp [abs_of_pos hr]))).2
      have e2 := (abs_le.1 ((h (η j t - r)).1 (by simp [abs_of_pos hr]))).1
      have e3 := (abs_le.1 ((h (η' j t + r')).2 (by simp [abs_of_pos hr']))).2
      have e4 := (abs_le.1 ((h (η' j t - r')).2 (by simp [abs_of_pos hr']))).1
      linarith
    have hmem (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x : ℝ} (hx : |x - η j t| ≤ r) :
        (α j t, x) ∈ T.1.1 := by
      rw [hT, hset]
      exact (mem_bands_iff hr hinj j ht x).2 hx
    have hbd : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (α j t ∈ (𝓡∂ 2).boundary D ↔ t = 0 ∨ t = 1) := by
      intro j t ht
      have h1 := Set.ext_iff.1 T.iUnion_ends_eq_inter_boundary (α j t, η j t)
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h1
      constructor
      · intro hb
        obtain ⟨l, hl⟩ := h1.2 ⟨hmem j ht (by simp [hr.le]), hb, mem_univ _⟩
        rw [hT] at hl
        obtain ⟨i, s, -, ⟨-, e⟩ | ⟨-, e⟩⟩ := hl
        · exact Or.inl (hinj i 0 (by simp) j t ht (congrArg Prod.fst e)).2.symm
        · exact Or.inr (hinj i 1 (by simp) j t ht (congrArg Prod.fst e)).2.symm
      · rintro (rfl | rfl)
        · refine (h1.1 ⟨σ j false, ?_⟩).2.1
          rw [hT]
          exact ⟨j, 0, by simp, Or.inl ⟨rfl, by simp [verticalBand]⟩⟩
        · refine (h1.1 ⟨σ j true, ?_⟩).2.1
          rw [hT]
          exact ⟨j, 0, by simp, Or.inr ⟨rfl, by simp [verticalBand]⟩⟩
    have h01 : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
      rintro t (rfl | rfl) <;> simp
    have hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary D) (fun i : Fin 0 => i.elim0)
        fun j => verticalBand (α j) (η j) r := by
      refine isTangleParam_verticalArcs (r := fun _ => r) (isBandFamily_fin_zero _ _) ?_
        (fun j => (h1 j).1) (fun j => (h1 j).2.1) (fun j => (hη' j).1.congr (hη j)) (fun _ => hr)
        (fun i j s hs t ht e => Or.inl (hinj i s hs j t ht e)) hbd
        (fun j => ⟨(hbd j 0 (by simp)).2 (Or.inl rfl), (hbd j 1 (by simp)).2 (Or.inr rfl)⟩)
        fun i j s hs t ht e => ?_
      · rw [bandSet_fin_zero]
        exact disjoint_bot_left
      · refine or_iff_not_imp_right.2 fun h => hinj i s (h01 s hs) j t (h01 t ht) ?_
        obtain ⟨h2, h3⟩ := abs_le.1 (not_lt.1 h)
        obtain ⟨_, _, _, _, _, hq, hB, -⟩ := T.2
        have hb (k : Fin m) {u : ℝ} (hu : u ∈ ({0, 1} : Set ℝ)) (x : ℝ) :
            (α k u, x) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (D × ℝ) := by
          rw [ModelWithCorners.boundary_of_boundaryless_right]
          exact ⟨(hbd k u (h01 u hu)).2 hu, mem_univ _⟩
        exact congrArg Prod.fst (hq.2.2.2 (α i s, (η i s + η j t) / 2)
          (hB ▸ hmem i (h01 s hs) (abs_le.2 ⟨by linarith, by linarith⟩))
          (α j t, (η i s + η j t) / 2)
          (hB ▸ hmem j (h01 t ht) (abs_le.2 ⟨by linarith, by linarith⟩)) (hb i hs _) (hb j ht _) e
          rfl)
    exact ⟨hr, fun j => (h1 j).1, fun j => (h1 j).2.1, fun j => (hη' j).1.congr (hη j),
      fun i j s hs t ht e => hinj i s hs j t ht e, hp, Subtype.ext hT⟩

end Published3.Links.StatedArcFamily

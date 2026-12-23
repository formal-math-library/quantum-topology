/-
A bent slab and two crossing slabs in four-space, for the tests of local flatness.
-/
import Canon.Lemmas.Topology.PiecewiseLinear.CubeEmbedding

/-!
# Bent and crossing slabs

* `LocallyFlatSanity.bentSlab`: the slab `p 3 = |p 0|`, folded along a plane.
* `LocallyFlatSanity.exists_bent_chart`: the fold is straightened by PL charts.
* `LocallyFlatSanity.crossedSlabs`: two slabs that cross in a square.
* `LocallyFlatSanity.not_flat_crossedSlabs`: no embedded cube at the centre puts both into one
  hyperplane.
-/

noncomputable section

namespace LocallyFlatSanity

open Set Topology Filter Geometry.SimplicialComplex

/-- The points of `[-1, 1]³ × ℝ` on the graph of `|p 0|`. -/
def bentSlab : Set (Fin 4 → ℝ) :=
  {p | |p 0| ≤ 1 ∧ |p 1| ≤ 1 ∧ |p 2| ≤ 1 ∧ p 3 = |p 0|}

/-- Near each point of the bent slab a PL chart of the cube `[-3, 3]⁴` straightens the fold. -/
theorem exists_bent_chart {x : Fin 4 → ℝ} (hx : x ∈ bentSlab) :
    ∃ g : (Fin 4 → ℝ) → Fin 4 → ℝ, IsPLEmbeddingOn (Icc (-1) 1) g ∧ g 0 = x ∧
      g '' Icc (-1) 1 ⊆ Icc (-3) 3 ∧ g '' Icc (-1) 1 ∈ 𝓝[Icc (-3) 3] x ∧
        ∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ bentSlab → p 3 = 0 := by
  classical
  let g : (Fin 4 → ℝ) → Fin 4 → ℝ := fun p =>
    x + p + Pi.single 3 (|x 0 + p 0| - |x 0|)
  let ℓ : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ :=
    (LinearMap.proj 0 : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toAffineMap + AffineMap.const ℝ _ (x 0)
  have hℓ : ∀ p, ℓ p = x 0 + p 0 := fun p => by simp [ℓ, add_comm]
  have g0 : ∀ p, g p 0 = x 0 + p 0 := fun p => by simp [g]
  have g3 : ∀ p, g p 3 = p 3 + |x 0 + p 0| := fun p => by
    simp [g, hx.2.2.2]; ring
  obtain ⟨T, hT, hsp, hsign⟩ := exists_space_eq_Icc (-1 : Fin 4 → ℝ) 1 (finite_singleton ℓ)
  have hg : IsPLEmbeddingOn (Icc (-1 : Fin 4 → ℝ) 1) g := by
    refine isPLEmbeddingOn_of_cells T hT hsp (fun p _ q _ h => ?_) fun σ hσ => ?_
    · have e0 : p 0 = q 0 := by
        have := congrFun h 0
        rw [g0, g0] at this
        exact add_left_cancel this
      simp only [g, e0, add_left_inj, add_right_inj] at h
      exact h
    · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ p ∈ convexHull ℝ (σ : Set (Fin 4 → ℝ)),
          |x 0 + p 0| = c * (x 0 + p 0) :=
        (hsign σ hσ ℓ rfl).elim
          (fun h => ⟨1, fun p hp => by rw [one_mul, abs_of_nonneg (hℓ p ▸ h p hp)]⟩)
          fun h => ⟨-1, fun p hp => by rw [neg_one_mul, abs_of_nonpos (hℓ p ▸ h p hp)]⟩
      refine ⟨AffineMap.const ℝ _ x + AffineMap.id ℝ _ +
        AffineMap.pi fun i => if i = 3 then c • ℓ - AffineMap.const ℝ _ |x 0| else 0,
          fun p hp => ?_⟩
      ext i
      fin_cases i <;> simp [g, hc p hp, hℓ]
  have hg0 : g 0 = x := by simp [g]
  refine ⟨g, hg, hg0, ?_, mem_nhdsWithin_of_mem_nhds
    (hg0 ▸ mem_interior_iff_mem_nhds.1 (mem_interior_image_cube (by simp) hg)),
    fun p _ h => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hb : ∀ i, |p i| ≤ 1 := fun i => abs_le.2 ⟨hp.1 i, hp.2 i⟩
    obtain ⟨h0, h1, h2, -⟩ := hx
    rw [abs_le] at h0 h1 h2
    have a0 := abs_le.1 (hb 0); have a1 := abs_le.1 (hb 1)
    have a2 := abs_le.1 (hb 2); have a3 := abs_le.1 (hb 3)
    have ha : |x 0 + p 0| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have := abs_nonneg (x 0 + p 0)
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · show (-3 : ℝ) ≤ g p 0; rw [g0]; linarith
      · show (-3 : ℝ) ≤ g p 1; simp [g]; linarith
      · show (-3 : ℝ) ≤ g p 2; simp [g]; linarith
      · show (-3 : ℝ) ≤ g p 3; rw [g3]; linarith
    · fin_cases i
      · show g p 0 ≤ 3; rw [g0]; linarith
      · show g p 1 ≤ 3; simp [g]; linarith
      · show g p 2 ≤ 3; simp [g]; linarith
      · show g p 3 ≤ 3; rw [g3]; linarith
  · have := h.2.2.2
    rw [g3, g0] at this
    linarith

/-- The union of the slabs `p 3 = 0` and `p 2 = 0` of the unit cube. -/
def crossedSlabs : Set (Fin 4 → ℝ) :=
  {p ∈ Icc (-1) 1 | p 3 = 0 ∨ p 2 = 0}

/-- No PL embedded cube centred at the origin takes only points with last coordinate `0` to both
slabs: by invariance of domain one slab fills the hyperplane near `0`. -/
theorem not_flat_crossedSlabs {g : (Fin 4 → ℝ) → Fin 4 → ℝ}
    (hg : IsPLEmbeddingOn (Icc (-1) 1) g) (hg0 : g 0 = 0) :
    ¬∀ p ∈ Icc (-1 : Fin 4 → ℝ) 1, g p ∈ crossedSlabs → p 3 = 0 := by
  intro hflat
  set C : Set (Fin 4 → ℝ) := Icc (-1) 1
  have hne : Nonempty (Fin 4 → ℝ) := ⟨0⟩
  set W : Set (Fin 4 → ℝ) := interior (g '' C) ∩ interior C with hW
  have hW0 : (0 : Fin 4 → ℝ) ∈ W :=
    ⟨hg0 ▸ mem_interior_image_cube (by simp) hg, zero_mem_interior_cube 4⟩
  have hWo : IsOpen W := isOpen_interior.inter isOpen_interior
  let inv := Function.invFunOn g C
  let π : (Fin 4 → ℝ) → Fin 3 → ℝ := fun p => ![p 0, p 1, p 2]
  have hinv : ∀ y ∈ W, inv y ∈ C ∧ g (inv y) = y := fun y hy =>
    have h : y ∈ g '' C := interior_subset hy.1
    ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hψc : ContinuousOn (fun y => π (inv y)) W :=
    (by fun_prop : Continuous π).comp_continuousOn ((hg.continuousOn_invFunOn isCompact_Icc).mono
      fun y hy => interior_subset hy.1)
  have hψi : InjOn (fun y => π (inv y)) (W ∩ crossedSlabs) := by
    rintro y ⟨hy, hyX⟩ z ⟨hz, hzX⟩ h
    obtain ⟨my, ey⟩ := hinv y hy
    obtain ⟨mz, ez⟩ := hinv z hz
    have y3 := hflat _ my (ey.symm ▸ hyX)
    have z3 := hflat _ mz (ez.symm ▸ hzX)
    rw [← ey, ← ez]
    congr 1
    ext i
    fin_cases i
    exacts [congrFun h 0, congrFun h 1, congrFun h 2, y3.trans z3.symm]
  let a : (Fin 3 → ℝ) → Fin 4 → ℝ := fun q => ![q 0, q 1, q 2, 0]
  let c : ℝ → Fin 4 → ℝ := fun s => ![0, 0, 0, s]
  have hac : Continuous a := by fun_prop
  have ha0 : a 0 = 0 := by ext i; fin_cases i <;> simp [a]
  have haU : ∀ q ∈ a ⁻¹' W, a q ∈ W ∩ crossedSlabs :=
    fun q hq => ⟨hq, interior_subset hq.2, Or.inl (by simp [a])⟩
  have hopen : IsOpen ((fun q => π (inv (a q))) '' (a ⁻¹' W)) := by
    refine Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hWo.preimage hac)
      (hψc.comp hac.continuousOn fun q hq => hq) fun q hq q' hq' h => ?_
    have e := hψi (haU q hq) (haU q' hq') h
    ext i
    fin_cases i
    exacts [congrFun e 0, congrFun e 1, congrFun e 2]
  have hc0 : c 0 = 0 := by ext i; fin_cases i <;> simp [c]
  have hcW : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ W :=
    (by fun_prop : Continuous c).continuousAt.preimage_mem_nhds (hWo.mem_nhds (hc0 ▸ hW0))
  have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), π (inv (c s)) ∈ (fun q => π (inv (a q))) '' (a ⁻¹' W) := by
    refine ContinuousAt.preimage_mem_nhds (f := fun s => π (inv (c s))) ?_ ?_
    · exact (hψc.continuousAt (hWo.mem_nhds (hc0 ▸ hW0))).comp
        (by fun_prop : Continuous c).continuousAt
    · exact hopen.mem_nhds ⟨0, by simpa [ha0] using hW0, by simp [ha0, hc0]⟩
  obtain ⟨s, ⟨⟨hsW, q, hq, hqs⟩, hs⟩⟩ := (((hcW.and hmem).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s)).exists
  have e := hψi (haU q hq) ⟨hsW, interior_subset hsW.2, Or.inr (by simp [c])⟩ hqs
  have := congrFun e 3
  simp [a, c] at this
  linarith

end LocallyFlatSanity

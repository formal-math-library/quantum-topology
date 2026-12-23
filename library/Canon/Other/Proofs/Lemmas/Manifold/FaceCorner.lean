import Canon.Other.Proofs.Lemmas.Manifold.Cylinder

/-!
# Faces of manifolds with corners meet at corners

Let `f : A × [0, ∞) → M` be the collar of a compact face and `g : (Y × [0, 1]) × [0, ∞) → M` the
collar of a side. If the end `u = 1` of the side stays off the face and the boundary of `A` is
met by the side only at `u = 0`, then the face meets the side only at `u = 0`: the meeting times
of a fixed point of `Y` in `(0, 1]` form a set which is open and closed and misses `1`.
-/

open scoped Manifold Topology ContDiff
open Function Set Topology Filter

noncomputable section

namespace Canon.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {A : Type*} [TopologicalSpace A] [ChartedSpace H' A]
  [IsManifold J ∞ A]
  {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {K : ModelWithCorners ℝ E₀ H₀} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H₀ Y]

/-- A face and a side of a manifold with corners meet only over the end `u = 0` of the side. -/
theorem eq_zero_of_face_meets_side [T2Space M] [CompactSpace A]
    {f : A × EuclideanHalfSpace 1 → M}
    (hf : IsLocalDiffeomorph (J.prod (𝓡∂ 1)) I ∞ f)
    {g : (Y × Icc (0 : ℝ) 1) × EuclideanHalfSpace 1 → M}
    (hg : IsLocalDiffeomorph ((K.prod (𝓡∂ 1)).prod (𝓡∂ 1)) I ∞ g)
    (hend : ∀ a y, f (a, 0) ≠ g ((y, ⟨1, by norm_num⟩), 0))
    (hA : ∀ a y (u : Icc (0 : ℝ) 1), J.IsBoundaryPoint a → f (a, 0) = g ((y, u), 0) →
      (u : ℝ) = 0)
    {a : A} {y : Y} {u : Icc (0 : ℝ) 1} (h : f (a, 0) = g ((y, u), 0)) : (u : ℝ) = 0 := by
  by_contra hu
  have hgc : Continuous fun r : ℝ ↦ g ((y, projIcc 0 1 zero_le_one r), 0) :=
    hg.contMDiff.continuous.comp ((continuous_const.prodMk continuous_projIcc).prodMk
      continuous_const)
  set S : Set ℝ := {r | g ((y, projIcc 0 1 zero_le_one r), 0) ∈ range fun a ↦ f (a, 0)}
    with hS
  have hclosed : IsClosed S := ((isCompact_range
    (hf.contMDiff.continuous.comp (continuous_id.prodMk continuous_const))).isClosed).preimage hgc
  have hopen : ∀ r ∈ Ioc (0 : ℝ) 1, r ∈ S → S ∈ 𝓝 r := by
    rintro r hr ⟨b, hb⟩
    have hbI : J.IsInteriorPoint b := (J.isInteriorPoint_or_isBoundaryPoint b).resolve_right
      fun hb' ↦ by
        have := hA b y _ hb' hb
        rw [projIcc_of_mem zero_le_one ⟨hr.1.le, hr.2⟩] at this
        exact hr.1.ne' this
    have hO : IsOpen (f '' ({c | J.IsInteriorPoint c} ×ˢ univ)) :=
      hf.isLocalHomeomorph.isOpenMap _
        ((J.isOpen_interior (M := A) (n := ∞) (by simp)).prod isOpen_univ)
    filter_upwards [hgc.continuousAt.preimage_mem_nhds
      (hO.mem_nhds ⟨(b, 0), ⟨hbI, mem_univ _⟩, hb⟩)] with s hs
    obtain ⟨⟨c, t⟩, ⟨hc, -⟩, he⟩ := hs
    have hbd : (J.prod (𝓡∂ 1)).IsBoundaryPoint (c, t) := by
      rw [(hf (c, t)).isBoundaryPoint_iff (by simp), he,
        ← (hg ((y, projIcc 0 1 zero_le_one s), 0)).isBoundaryPoint_iff (by simp)]
      change _ ∈ ((K.prod (𝓡∂ 1)).prod (𝓡∂ 1)).boundary _
      rw [ModelWithCorners.boundary_prod]
      exact Or.inl ⟨mem_univ _, isBoundaryPoint_halfLine_iff.2 halfLineCoord_zero⟩
    change (c, t) ∈ (J.prod (𝓡∂ 1)).boundary _ at hbd
    rw [ModelWithCorners.boundary_prod] at hbd
    rcases hbd with ⟨-, ht⟩ | ⟨hc', -⟩
    · obtain rfl : t = 0 := halfLineCoord_eq_zero.1 (isBoundaryPoint_halfLine_iff.1 ht)
      exact ⟨c, he⟩
    · exact absurd hc' ((J.isInteriorPoint_iff_not_isBoundaryPoint c).1 hc)
  have h1 : (1 : ℝ) ∉ S := by
    rintro ⟨b, hb⟩
    refine hend b y ?_
    simpa [projIcc_right] using hb
  have hu0 : (0 : ℝ) < (u : ℝ) := u.2.1.lt_of_ne (Ne.symm hu)
  have huS : (u : ℝ) ∈ S := ⟨a, h.trans (by rw [projIcc_val])⟩
  have hsub : Ioc (0 : ℝ) 1 ⊆ interior S ∪ Sᶜ := fun r hr ↦ by
    by_cases hrS : r ∈ S
    · exact Or.inl (mem_interior_iff_mem_nhds.2 (hopen r hr hrS))
    · exact Or.inr hrS
  obtain ⟨r, -, hr₁, hr₂⟩ := isPreconnected_Ioc _ _ isOpen_interior hclosed.isOpen_compl hsub
    ⟨u, ⟨hu0, u.2.2⟩, mem_interior_iff_mem_nhds.2 (hopen u ⟨hu0, u.2.2⟩ huS)⟩
    ⟨1, ⟨zero_lt_one, le_rfl⟩, h1⟩
  exact hr₂ (interior_subset hr₁)

end Canon.Manifold

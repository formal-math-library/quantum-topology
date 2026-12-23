/-
Regular curves of the ideal triangle and the vertical bands over them.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealRealization.Boundary
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Lemmas.Skein.VerticalBand

/-!
# Regular curves of the ideal triangle

The glued space of a single triangle whose three sides carry three different labels is the
ideal triangle with its charts: a smooth surface whose boundary is the union of the three sides.
A regular curve of the triangle, given in barycentric coordinates, which meets the sides exactly
at its two end points, carries vertical bands that parametrise boundary tangles, for any two
different heights of its end points.  Two such curves are written out: for every `k` a segment
around the corner between the sides `k + 1` and `k`, and an arc of parabola that leaves the side
`k` and returns to it.

## Main results

* `Surface.mfderivWithin_comp_curve_ne_zero`: a regular curve composed with an immersion of a
  part of the plane is a regular curve.
* `Surface.IdealRealization.mk_mem_boundary_iff_of_injective`: the boundary of the ideal
  triangle with its charts is the union of its sides.
* `Skein.exists_isTangleParam_triangle`: the vertical band over a regular curve of the triangle
  parametrises a boundary tangle.
* `Skein.cornerPath`, `Skein.returnPath`: the segment around a corner and the arc that returns
  to a side, with the properties that make them regular curves of the triangle.
-/

open Topology Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Surface

section Immersion

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S]

/-- A linear map from the Euclidean plane that sends the standard basis to a basis is
injective. -/
theorem injective_of_single_eq_basis {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] V) (b : Basis (Fin 2) ℝ V)
    (hb : ∀ i, b i = L (EuclideanSpace.single i (1 : ℝ))) : Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hsum : v = ∑ i : Fin 2, v i • (EuclideanSpace.single i (1 : ℝ) :
      EuclideanSpace ℝ (Fin 2)) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_two]
  rw [hsum, map_sum] at hv
  simp only [map_smul, ← hb] at hv
  have hli := Fintype.linearIndependent_iff.1 b.linearIndependent (fun i => v i) hv
  ext j
  exact hli j

/-- A curve of the Euclidean plane one of whose coordinates has a nonzero derivative has a
nonzero velocity. -/
theorem deriv_ne_zero_of_apply {c : ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hc : DifferentiableAt ℝ c t) (h : ∃ i, deriv (fun s => c s i) t ≠ 0) : deriv c t ≠ 0 := by
  obtain ⟨i, hi⟩ := h
  intro h0
  apply hi
  have h1 : HasDerivAt (fun s => c s i) ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
      (deriv c t)) t :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
      hc.hasDerivAt
  rw [h1.deriv, h0, map_zero]

/-- A regular curve of the plane composed with a map which is smooth on a set `D` of the plane,
with injective differential at the points of `D`, is a regular curve of the surface: smooth on
`[0, 1]` with nonzero velocity there. -/
theorem mfderivWithin_comp_curve_ne_zero {g : EuclideanSpace ℝ (Fin 2) → S}
    {D : Set (EuclideanSpace ℝ (Fin 2))}
    (hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g D)
    (hinj : ∀ p ∈ D, Function.Injective
      (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g D p))
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} (hc : ContDiff ℝ ∞ c)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ D) (hc' : ∀ t ∈ Icc (0 : ℝ) 1, deriv c t ≠ 0) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (g ∘ c) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) I (g ∘ c) (Icc 0 1) t ≠ 0 := by
  have hmaps : Icc (0 : ℝ) 1 ⊆ c ⁻¹' D := hmem
  have hcm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ c := hc.contMDiff
  refine ⟨hsm.comp hcm.contMDiffOn hmaps, fun t ht h0 => ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_Icc_zero_one t ht)
  have hcd : DifferentiableAt ℝ c t := hc.differentiable (by simp) t
  rw [mfderivWithin_comp t ((hsm _ (hmem t ht)).mdifferentiableWithinAt (by simp))
    hcd.mdifferentiableAt.mdifferentiableWithinAt hmaps hu] at h0
  have h1 : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g D
      (c t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) c (Icc 0 1) t (1 : ℝ)) = 0 :=
    DFunLike.congr_fun h0 (1 : ℝ)
  have h2 := hinj _ (hmem t ht) (h1.trans (map_zero _).symm)
  rw [mfderivWithin_eq_fderivWithin, hcd.fderivWithin (uniqueDiffOn_Icc_zero_one t ht)] at h2
  exact hc' t ht h2

end Immersion

/-! ### The ideal triangle with its charts -/

section Triangle

variable {F E : Type*} {side : F → Fin 3 → E}

/-- In a single triangle with three different edges no edge is a side three times. -/
theorem sideLeTwo_of_injective [Subsingleton F] (hside : ∀ f, Function.Injective (side f)) :
    SideLeTwo side := fun p q _ hpq _ => by
  obtain ⟨f, k⟩ := p
  obtain ⟨g, l⟩ := q
  obtain rfl := Subsingleton.elim f g
  exact Or.inl (Prod.ext rfl (hside f hpq))

instance instFactSideLeTwoTriangleSide : Fact (SideLeTwo IdealTriangulation.triangleSide) :=
  ⟨sideLeTwo_of_injective fun _ _ _ h => h⟩

/-- Every side of a single triangle with three different edges is glued to no other side. -/
theorem isBoundarySide_of_injective [Subsingleton F] (hside : ∀ f, Function.Injective (side f))
    (f : F) (k : Fin 3) : IdealRealization.IsBoundarySide side f k := fun p hp => by
  obtain ⟨g, l⟩ := p
  obtain rfl := Subsingleton.elim f g
  exact Prod.ext rfl (hside f hp)

/-- Nothing is glued in a single triangle with three different edges. -/
theorem not_sideGlued_of_subsingleton [Subsingleton F] (hside : ∀ f, Function.Injective (side f))
    (p q : (_ : F) × idealTriangle) : ¬ SideGlued side p q := by
  rintro ⟨k, l, hne, hs, -⟩
  obtain ⟨f, x⟩ := p
  obtain ⟨g, y⟩ := q
  obtain rfl := Subsingleton.elim f g
  exact hne (Prod.ext rfl (hside f hs))

namespace IdealRealization

/-- The ideal triangle is embedded in its glued space: nothing is glued. -/
theorem mk_injective_of_injective [Subsingleton F] (hside : ∀ f, Function.Injective (side f))
    (f : F) : Function.Injective (mk side f) := by
  intro x y h
  rcases (mk_eq_mk_iff (sideLeTwo_of_injective hside)).1 h with ⟨-, h'⟩ | h'
  · exact h'
  · exact absurd h' (not_sideGlued_of_subsingleton hside _ _)

/-- The boundary of the ideal triangle with its charts is the union of its three sides: a point
is a boundary point exactly when one of its barycentric coordinates vanishes. -/
theorem mk_mem_boundary_iff_of_injective [Fact (SideLeTwo side)] [Subsingleton F]
    (hside : ∀ f, Function.Injective (side f)) (f : F) (x : idealTriangle) :
    mk side f x ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ ∃ j, (x : Fin 3 → ℝ) j = 0 := by
  rw [mk_mem_boundary_iff]
  constructor
  · rintro ⟨j, hj, -⟩
    exact ⟨j + 2, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨j + 1, ?_, isBoundarySide_of_injective hside _ _⟩
    have : j + 1 + 2 = j := by fin_cases j <;> rfl
    rw [this]
    exact hj

/-- The point of the side `k` at the parameter `t` depends continuously on `t`. -/
theorem continuous_sideAt (k : Fin 3) : Continuous (sideAt k) := by
  refine continuous_pi fun i => ?_
  unfold sideAt
  split_ifs <;> fun_prop

/-- Two points of a side which is glued to no other side lie in the same connected component of
the boundary of the glued space. -/
theorem connectedComponentIn_boundary_mk_sideAt [Fact (SideLeTwo side)] (f : F) (k : Fin 3)
    (hk : IsBoundarySide side f k) {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) :
    connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side))
        (mk side f ⟨sideAt k t, sideAt_mem k ht.1 ht.2⟩) =
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side))
        (mk side f ⟨sideAt k t', sideAt_mem k ht'.1 ht'.2⟩) := by
  let φ : Ioo (0 : ℝ) 1 → IdealRealization side := fun t =>
    mk side f ⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩
  have hφ : Continuous φ :=
    (continuous_mk side f).comp
      (((continuous_sideAt k).comp continuous_subtype_val).subtype_mk _)
  have : PreconnectedSpace (Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hsub : range φ ⊆ (𝓡∂ 2).boundary (IdealRealization side) := by
    rintro _ ⟨t, rfl⟩
    exact (mk_mem_boundary_iff f _).2 ⟨k, sideAt_add_two k _, hk⟩
  have h1 : φ ⟨t', ht'⟩ ∈ connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side))
      (φ ⟨t, ht⟩) :=
    (isPreconnected_range hφ).subset_connectedComponentIn ⟨⟨t, ht⟩, rfl⟩ hsub ⟨⟨t', ht'⟩, rfl⟩
  exact connectedComponentIn_eq h1

end IdealRealization

end Triangle

namespace IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] {T : IdealTriangulation S F E}

/-- A point of the surface lies on one edge at most. -/
theorem eq_of_mem_edgeSet {e e' : E} {s : S} (h : s ∈ T.edgeSet e) (h' : s ∈ T.edgeSet e') :
    e = e' := by
  by_contra hne
  exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) h h'

/-- A point of the side `k` of the face `f` lies on the edge of that side. -/
theorem IsSidePoint.mem_edgeSet {f : F} {k : Fin 3} {t : ℝ} {s : S}
    (h : T.IsSidePoint f k t s) : s ∈ T.edgeSet (T.side f k) :=
  mem_edgeSet_iff_isSidePoint.2 ⟨f, k, t, rfl, h⟩

/-- In a face with three different edges, a point lies on one side at most. -/
theorem index_eq_of_mem_edgeSet {f : F} (hside : Function.Injective (T.side f)) {k k' : Fin 3}
    {s : S} (h : s ∈ T.edgeSet (T.side f k)) (h' : s ∈ T.edgeSet (T.side f k')) : k = k' :=
  hside (eq_of_mem_edgeSet h h')

/-- In the glued space of a pattern of triangles, triangulated by its own triangles, a point of
a side at the parameter `t` is the image of the point `Surface.sideAt k t` of the triangle. -/
theorem IsSidePoint.eq_mk_sideAt [Finite F] {side : F → Fin 3 → E}
    {hsurj : ∀ e : E, ∃ f k, side f k = e} {hle : SideLeTwo side} {f : F} {k : Fin 3} {t : ℝ}
    {s : IdealRealization side} (h : (ofSide side hsurj hle).IsSidePoint f k t s) :
    ∃ ht : t ∈ Ioo (0 : ℝ) 1,
      s = IdealRealization.mk side f ⟨sideAt k t, sideAt_mem k ht.1 ht.2⟩ := by
  have ht := h.pos_lt_one
  exact ⟨ht, h.eq ((ofSide side hsurj hle).isSidePoint_faceMap_sideAt f k ht.1 ht.2)⟩

/-- In the glued space of a pattern of triangles, two points of a side which is glued to no
other side lie in the same connected component of the boundary. -/
theorem IsSidePoint.connectedComponentIn_boundary_eq [Finite F] {side : F → Fin 3 → E}
    [hs : Fact (SideLeTwo side)] {hsurj : ∀ e : E, ∃ f k, side f k = e} {f : F} {k : Fin 3}
    (hk : IdealRealization.IsBoundarySide side f k) {t t' : ℝ} {s s' : IdealRealization side}
    (h : (ofSide side hsurj hs.out).IsSidePoint f k t s)
    (h' : (ofSide side hsurj hs.out).IsSidePoint f k t' s') :
    connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side)) s =
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side)) s' := by
  obtain ⟨ht, rfl⟩ := h.eq_mk_sideAt
  obtain ⟨ht', rfl⟩ := h'.eq_mk_sideAt
  exact IdealRealization.connectedComponentIn_boundary_mk_sideAt f k hk ht ht'

end IdealTriangulation

end Surface

namespace Skein

open Surface

variable {F E : Type*} {side : F → Fin 3 → E}

/-- **Vertical bands over a regular curve of the ideal triangle.**  Let `x` be a curve of the
ideal triangle, given by its barycentric coordinates, which is smooth with a nonzero velocity
and injective on `[0, 1]` and which meets the sides of the triangle exactly at the times `0` and
`1`.  Then for any two different heights `h₀`, `h₁` the vertical band over the curve `γ` of the
triangle given by `x`, with the heights `h₀ + (h₁ - h₀) τ` and the half-width `|h₀ - h₁| / 3`,
parametrises a boundary tangle of the thickened triangle, and `γ` is injective on `[0, 1]`. -/
theorem exists_isTangleParam_triangle [Fact (SideLeTwo side)] [Subsingleton F]
    (hside : ∀ f, Function.Injective (side f)) (f : F) {x : ℝ → Fin 3 → ℝ}
    (hx : ∀ i, ContDiff ℝ ∞ fun τ => x τ i)
    (hsum : ∀ τ, x τ 0 + x τ 1 + x τ 2 = 1) (hmem : ∀ τ ∈ Icc (0 : ℝ) 1, x τ ∈ idealTriangle)
    (hx' : ∀ τ ∈ Icc (0 : ℝ) 1, ∃ i, deriv (fun s => x s i) τ ≠ 0) (hinj : InjOn x (Icc 0 1))
    (hbd : ∀ τ ∈ Icc (0 : ℝ) 1, (∃ j, x τ j = 0) ↔ τ = 0 ∨ τ = 1) {h₀ h₁ : ℝ} (hne : h₀ ≠ h₁) :
    ∃ γ : ℝ → IdealRealization side,
      (∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1), γ τ = IdealRealization.mk side f ⟨x τ, hmem τ hτ⟩) ∧
      InjOn γ (Icc 0 1) ∧
      IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0)
        (fun _ : Fin 1 => verticalBand γ (fun τ => h₀ + (h₁ - h₀) * τ) (|h₀ - h₁| / 3)) := by
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ => !₂[x τ 1, x τ 2]
  have hpc : ∀ τ, planeToTriangle (c τ) = x τ := by
    intro τ
    funext i
    have := hsum τ
    fin_cases i
    · change 1 - x τ 1 - x τ 2 = x τ 0
      linarith
    · rfl
    · rfl
  have hc : ContDiff ℝ ∞ c := by
    rw [contDiff_piLp]
    intro i
    fin_cases i
    · exact hx 1
    · exact hx 2
  have hcmem : ∀ τ ∈ Icc (0 : ℝ) 1, c τ ∈ planeToTriangle ⁻¹' idealTriangle := by
    intro τ hτ
    change planeToTriangle (c τ) ∈ idealTriangle
    rw [hpc]
    exact hmem τ hτ
  have hc' : ∀ τ ∈ Icc (0 : ℝ) 1, deriv c τ ≠ 0 := by
    intro τ hτ
    refine deriv_ne_zero_of_apply (hc.differentiable (by simp) τ) ?_
    by_contra hcon
    push Not at hcon
    have h1 : deriv (fun s => x s 1) τ = 0 := hcon 0
    have h2 : deriv (fun s => x s 2) τ = 0 := hcon 1
    have hd : ∀ i, DifferentiableAt ℝ (fun s => x s i) τ := fun i =>
      (hx i).differentiable (by simp) τ
    have h0 : deriv (fun s => x s 0) τ = 0 := by
      have he : (fun s => x s 0) = fun s => 1 - x s 1 - x s 2 := by
        funext s
        have := hsum s
        linarith
      have hh : HasDerivAt (fun s => 1 - x s 1 - x s 2)
          (0 - deriv (fun s => x s 1) τ - deriv (fun s => x s 2) τ) τ :=
        ((hasDerivAt_const τ (1 : ℝ)).sub (hd 1).hasDerivAt).sub (hd 2).hasDerivAt
      rw [he, hh.deriv, h1, h2]
      simp
    obtain ⟨i, hi⟩ := hx' τ hτ
    fin_cases i
    · exact hi h0
    · exact hi h1
    · exact hi h2
  let γ : ℝ → IdealRealization side := IdealRealization.planeFace side f ∘ c
  have hγ : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1),
      γ τ = IdealRealization.mk side f ⟨x τ, hmem τ hτ⟩ := by
    intro τ hτ
    change IdealRealization.planeFace side f (c τ) = _
    rw [IdealRealization.planeFace_of_mem f (hcmem τ hτ)]
    congr 1
    exact Subtype.ext (hpc τ)
  obtain ⟨hsm, hder⟩ := mfderivWithin_comp_curve_ne_zero
    (IdealRealization.contMDiffOn_planeFace (side := side) f)
    (fun p hp => by
      obtain ⟨b, hb, -⟩ := IdealRealization.exists_basis_mfderivWithin_planeFace
        (side := side) f hp
      exact injective_of_single_eq_basis
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
          (IdealRealization.planeFace side f) (planeToTriangle ⁻¹' idealTriangle) p :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] _).toLinearMap b hb)
    hc hcmem hc'
  let η : ℝ → ℝ := fun τ => h₀ + (h₁ - h₀) * τ
  have hη : ContDiffOn ℝ ∞ η (Icc 0 1) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
  have hr : 0 < |h₀ - h₁| / 3 := div_pos (abs_pos.2 (sub_ne_zero.2 hne)) (by norm_num)
  have hinjγ : InjOn γ (Icc 0 1) := by
    intro τ hτ τ' hτ' he
    rw [hγ τ hτ, hγ τ' hτ'] at he
    have := IdealRealization.mk_injective_of_injective hside f he
    exact hinj hτ hτ' (congrArg Subtype.val this)
  have hbdγ : ∀ τ ∈ Icc (0 : ℝ) 1,
      (γ τ ∈ (𝓡∂ 2).boundary (IdealRealization side) ↔ τ = 0 ∨ τ = 1) := by
    intro τ hτ
    rw [hγ τ hτ, IdealRealization.mk_mem_boundary_iff_of_injective hside]
    exact hbd τ hτ
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h := isTangleParam_verticalArc (X := (𝓡∂ 2).boundary (IdealRealization side))
    (fun i : Fin 0 => i.elim0) hsm hder hη hr hinjγ hbdγ ((hbdγ 0 h0mem).2 (Or.inl rfl))
    ((hbdγ 1 h1mem).2 (Or.inr rfl)) (fun _ => by
      have : η 0 - η 1 = h₀ - h₁ := by simp only [η]; ring
      rw [this]
      linarith [abs_pos.2 (sub_ne_zero.2 hne)])
  exact ⟨γ, hγ, hinjγ, h⟩

/-! ### The arcs of the Elementary Cases -/

/-- Every index of `Fin 3` is one of `k`, `k + 1`, `k + 2`. -/
theorem fin_three_cyclic (k i : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by
  revert k i
  decide

/-- The segment of the triangle from the middle of the side `k + 1` to the middle of the side
`k`, in barycentric coordinates: it cuts off the vertex `k + 1`. -/
def cornerPath (k : Fin 3) (τ : ℝ) : Fin 3 → ℝ := fun i =>
  if i = k then τ / 2 else if i = k + 1 then 1 / 2 else (1 - τ) / 2

/-- The arc of parabola of the triangle that leaves the side `k` at the parameter `1 / 3` and
returns to it at the parameter `2 / 3`, in barycentric coordinates. -/
def returnPath (k : Fin 3) (τ : ℝ) : Fin 3 → ℝ := fun i =>
  if i = k + 1 then (1 + τ) / 3 else if i = k + 2 then τ * (1 - τ) / 3
  else (1 + (1 - τ) ^ 2) / 3

@[simp] theorem cornerPath_self (k : Fin 3) (τ : ℝ) : cornerPath k τ k = τ / 2 := by
  simp [cornerPath]

@[simp] theorem cornerPath_add_one (k : Fin 3) (τ : ℝ) : cornerPath k τ (k + 1) = 1 / 2 := by
  have h : k + 1 ≠ k := by revert k; decide
  simp [cornerPath, h]

@[simp] theorem cornerPath_add_two (k : Fin 3) (τ : ℝ) :
    cornerPath k τ (k + 2) = (1 - τ) / 2 := by
  have h : k + 2 ≠ k := by revert k; decide
  have h' : k + 2 ≠ k + 1 := by revert k; decide
  simp [cornerPath, h, h']

@[simp] theorem returnPath_add_one (k : Fin 3) (τ : ℝ) :
    returnPath k τ (k + 1) = (1 + τ) / 3 := by
  simp [returnPath]

@[simp] theorem returnPath_add_two (k : Fin 3) (τ : ℝ) :
    returnPath k τ (k + 2) = τ * (1 - τ) / 3 := by
  have h : k + 2 ≠ k + 1 := by revert k; decide
  simp [returnPath, h]

@[simp] theorem returnPath_self (k : Fin 3) (τ : ℝ) :
    returnPath k τ k = (1 + (1 - τ) ^ 2) / 3 := by
  have h : k ≠ k + 1 := by revert k; decide
  have h' : k ≠ k + 2 := by revert k; decide
  simp [returnPath, h, h']

/-- The sum of the three values of a function on `Fin 3`, in the cyclic order from `k`. -/
theorem sum_fin_three_cyclic (x : Fin 3 → ℝ) (k : Fin 3) :
    x 0 + x 1 + x 2 = x k + x (k + 1) + x (k + 2) := by
  fin_cases k
  · rfl
  · change x 0 + x 1 + x 2 = x 1 + x 2 + x 0
    ring
  · change x 0 + x 1 + x 2 = x 2 + x 0 + x 1
    ring

/-- A property of the indices of `Fin 3` holds for all of them when it holds for `k`, `k + 1`
and `k + 2`. -/
theorem forall_fin_three_cyclic {P : Fin 3 → Prop} (k : Fin 3) :
    (∀ i, P i) ↔ P k ∧ P (k + 1) ∧ P (k + 2) := by
  refine ⟨fun h => ⟨h _, h _, h _⟩, fun h i => ?_⟩
  rcases fin_three_cyclic k i with rfl | rfl | rfl
  exacts [h.1, h.2.1, h.2.2]

/-- A property of the indices of `Fin 3` holds for one of them when it holds for `k`, `k + 1`
or `k + 2`. -/
theorem exists_fin_three_cyclic {P : Fin 3 → Prop} (k : Fin 3) :
    (∃ i, P i) ↔ P k ∨ P (k + 1) ∨ P (k + 2) := by
  constructor
  · rintro ⟨i, hi⟩
    rcases fin_three_cyclic k i with rfl | rfl | rfl
    exacts [Or.inl hi, Or.inr (Or.inl hi), Or.inr (Or.inr hi)]
  · rintro (h | h | h)
    exacts [⟨_, h⟩, ⟨_, h⟩, ⟨_, h⟩]

/-- The segment around a corner is a smooth curve. -/
theorem contDiff_cornerPath (k i : Fin 3) : ContDiff ℝ ∞ fun τ => cornerPath k τ i := by
  unfold cornerPath
  split_ifs <;> fun_prop

/-- The arc of parabola is a smooth curve. -/
theorem contDiff_returnPath (k i : Fin 3) : ContDiff ℝ ∞ fun τ => returnPath k τ i := by
  unfold returnPath
  split_ifs <;> fun_prop

/-- The barycentric coordinates of the segment around a corner add up to `1`. -/
theorem cornerPath_sum (k : Fin 3) (τ : ℝ) :
    cornerPath k τ 0 + cornerPath k τ 1 + cornerPath k τ 2 = 1 := by
  rw [sum_fin_three_cyclic _ k, cornerPath_self, cornerPath_add_one, cornerPath_add_two]
  ring

/-- The barycentric coordinates of the arc of parabola add up to `1`. -/
theorem returnPath_sum (k : Fin 3) (τ : ℝ) :
    returnPath k τ 0 + returnPath k τ 1 + returnPath k τ 2 = 1 := by
  rw [sum_fin_three_cyclic _ k, returnPath_self, returnPath_add_one, returnPath_add_two]
  ring

/-- The segment around a corner stays in the ideal triangle. -/
theorem cornerPath_mem (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    cornerPath k τ ∈ idealTriangle := by
  obtain ⟨h0, h1⟩ := hτ
  rw [mem_idealTriangle_iff, forall_fin_three_cyclic k, forall_fin_three_cyclic (P := fun i =>
    cornerPath k τ i ≠ 1) k]
  simp only [cornerPath_self, cornerPath_add_one, cornerPath_add_two]
  refine ⟨⟨by linarith, by norm_num, by linarith⟩, cornerPath_sum k τ, ?_, by norm_num, ?_⟩
  · intro h
    linarith
  · intro h
    linarith

/-- The arc of parabola stays in the ideal triangle. -/
theorem returnPath_mem (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    returnPath k τ ∈ idealTriangle := by
  obtain ⟨h0, h1⟩ := hτ
  rw [mem_idealTriangle_iff, forall_fin_three_cyclic k, forall_fin_three_cyclic (P := fun i =>
    returnPath k τ i ≠ 1) k]
  simp only [returnPath_self, returnPath_add_one, returnPath_add_two]
  refine ⟨⟨by positivity, by linarith, by nlinarith⟩, returnPath_sum k τ, ?_, ?_, ?_⟩
  · intro h
    nlinarith
  · intro h
    linarith
  · intro h
    nlinarith

/-- The segment around a corner has a nonzero velocity. -/
theorem deriv_cornerPath_ne_zero (k : Fin 3) (τ : ℝ) :
    ∃ i, deriv (fun s => cornerPath k s i) τ ≠ 0 := by
  refine ⟨k, ?_⟩
  have h : HasDerivAt (fun s => cornerPath k s k) (1 / 2) τ := by
    simp only [cornerPath_self]
    exact (hasDerivAt_id τ).div_const 2
  rw [h.deriv]
  norm_num

/-- The arc of parabola has a nonzero velocity. -/
theorem deriv_returnPath_ne_zero (k : Fin 3) (τ : ℝ) :
    ∃ i, deriv (fun s => returnPath k s i) τ ≠ 0 := by
  refine ⟨k + 1, ?_⟩
  have h : HasDerivAt (fun s => returnPath k s (k + 1)) (1 / 3) τ := by
    simp only [returnPath_add_one]
    exact ((hasDerivAt_id τ).const_add 1).div_const 3
  rw [h.deriv]
  norm_num

/-- The segment around a corner is injective. -/
theorem injective_cornerPath (k : Fin 3) : Function.Injective (cornerPath k) := by
  intro τ τ' h
  have := congrFun h k
  simp only [cornerPath_self] at this
  linarith

/-- The arc of parabola is injective. -/
theorem injective_returnPath (k : Fin 3) : Function.Injective (returnPath k) := by
  intro τ τ' h
  have := congrFun h (k + 1)
  simp only [returnPath_add_one] at this
  linarith

/-- The segment around a corner meets the sides of the triangle at its two ends only. -/
theorem cornerPath_eq_zero_iff (k : Fin 3) (τ : ℝ) :
    (∃ j, cornerPath k τ j = 0) ↔ τ = 0 ∨ τ = 1 := by
  rw [exists_fin_three_cyclic k]
  simp only [cornerPath_self, cornerPath_add_one, cornerPath_add_two]
  constructor
  · rintro (h | h | h)
    · exact Or.inl (by linarith)
    · norm_num at h
    · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inl (by norm_num)
    · exact Or.inr (Or.inr (by norm_num))

/-- The arc of parabola meets the sides of the triangle at its two ends only. -/
theorem returnPath_eq_zero_iff (k : Fin 3) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (∃ j, returnPath k τ j = 0) ↔ τ = 0 ∨ τ = 1 := by
  obtain ⟨h0, h1⟩ := hτ
  rw [exists_fin_three_cyclic k]
  simp only [returnPath_self, returnPath_add_one, returnPath_add_two]
  constructor
  · rintro (h | h | h)
    · nlinarith
    · linarith
    · have h' : τ * (1 - τ) = 0 := by linarith
      rcases mul_eq_zero.1 h' with h'' | h''
      · exact Or.inl h''
      · exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inr (by norm_num))
    · exact Or.inr (Or.inr (by norm_num))

/-- The segment around a corner starts at the middle of the side `k + 1`. -/
theorem sideAt_eq_cornerPath_zero (k : Fin 3) : sideAt (k + 1) (1 / 2) = cornerPath k 0 := by
  have e : k + 1 + 2 = k := by revert k; decide
  have e' : k + 1 + 1 = k + 2 := by revert k; decide
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · have h := sideAt_add_two (k + 1) (1 / 2 : ℝ)
    rw [e] at h
    rw [h, cornerPath_self]
    norm_num
  · rw [sideAt_self, cornerPath_add_one]
    norm_num
  · have h := sideAt_add_one (k + 1) (1 / 2 : ℝ)
    rw [e'] at h
    rw [h, cornerPath_add_two]
    norm_num

/-- The segment around a corner finishes at the middle of the side `k`. -/
theorem sideAt_eq_cornerPath_one (k : Fin 3) : sideAt k (1 / 2) = cornerPath k 1 := by
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · rw [sideAt_self, cornerPath_self]
    norm_num
  · rw [sideAt_add_one, cornerPath_add_one]
  · rw [sideAt_add_two, cornerPath_add_two]
    norm_num

/-- The arc of parabola starts at the point of the side `k` at the parameter `1 / 3`. -/
theorem sideAt_eq_returnPath_zero (k : Fin 3) : sideAt k (1 / 3) = returnPath k 0 := by
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · rw [sideAt_self, returnPath_self]
    norm_num
  · rw [sideAt_add_one, returnPath_add_one]
    norm_num
  · rw [sideAt_add_two, returnPath_add_two]
    norm_num

/-- The arc of parabola finishes at the point of the side `k` at the parameter `2 / 3`. -/
theorem sideAt_eq_returnPath_one (k : Fin 3) : sideAt k (2 / 3) = returnPath k 1 := by
  refine fin3_ext_cyclic k ?_ ?_ ?_
  · rw [sideAt_self, returnPath_self]
    norm_num
  · rw [sideAt_add_one, returnPath_add_one]
    norm_num
  · rw [sideAt_add_two, returnPath_add_two]
    norm_num

end Skein

/-
The half-spin of an arc: a slice disc of a knotted circle.
-/
import Canon.Lemmas.TopManifold.SubmanifoldBasic
import Canon.Lemmas.TopManifold.Inversion

/-!
# The half-spin of an arc

Let `t ↦ (v t, a t, b t)`, `l ≤ t ≤ r`, be an arc in the half-space `ρ ≥ 0` of `ℝ³` that meets the
plane `ρ = 0` in its two ends.  Turning it through the half-plane `q ≥ 0` of two new coordinates
`(q, p)` about this plane, the point `(ρ, u, z)` sweeping the half turn `q + |p| = ρ`, gives a
disc in the closed half-space `q ≥ 0` of `ℝ⁴`.  Its boundary is the arc together with its mirror
image in the plane `p = 0`: the connected sum of the knot closing the arc and of its mirror
image.  This is the classical slice disc of such a sum.

The disc is locally flat wherever the arc is locally a graph over its first or its second
coordinate.  The charts are global changes of coordinates of `ℝ⁴`: shears by a continuous left
inverse of that coordinate, which exists by Tietze's extension theorem.

## Main definitions

* `TopManifold.spun v a b l r`: the half-spin of an arc.
* `TopManifold.spunTrefoilDisc`, `TopManifold.doubledTrefoilArc`: the half-spin of the part
  `-3 ≤ t ≤ 3` of the polynomial trefoil `t ↦ (45 + 4t² - t⁴, t³ - 3t, t⁵ - 10t)`, and the
  closed curve formed by this arc and its mirror image.

## Main results

* `TopManifold.hasFlatChartAt_of_coords`, `TopManifold.hasBoundaryChartAt_of_coords`: submanifold
  charts of the half-space of `ℝ⁴` from homeomorphisms of the coordinates.
* `TopManifold.spun_chart_radial`, `TopManifold.spun_chart_graph`: charts of a half-spin.
* `TopManifold.isProperSubmanifold_spunTrefoilDisc`: the half-spin of the trefoil arc is a proper
  `2`-dimensional submanifold of the half-space.
* `TopManifold.exists_homeomorph_spunTrefoilDisc`: it is a closed disc, whose boundary circle is
  the arc together with its mirror image.
* `TopManifold.IsProperSubmanifold.image_of_isOpenEmbedding_of_isCompact`: compact proper
  submanifolds are carried along open embeddings into Hausdorff spaces.
-/

open Set Topology

namespace TopManifold

/-- The four coordinates of a point of `ℝ⁴`, as a homeomorphism onto the product. -/
noncomputable def coords4 : EuclideanSpace ℝ (Fin 4) ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun y := (y 0, y 1, y 2, y 3)
  invFun p := !₂[p.1, p.2.1, p.2.2.1, p.2.2.2]
  left_inv y := by
    ext i
    fin_cases i <;> simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The coordinates of a point of `ℝ⁴`. -/
theorem coords4_apply (y : EuclideanSpace ℝ (Fin 4)) : coords4 y = (y 0, y 1, y 2, y 3) := rfl

/-- The first coordinate of the point of `ℝ⁴` with given coordinates. -/
@[simp] theorem coords4_symm_apply_zero (p : ℝ × ℝ × ℝ × ℝ) : coords4.symm p 0 = p.1 := rfl

/-- The second coordinate of the point of `ℝ⁴` with given coordinates. -/
@[simp] theorem coords4_symm_apply_one (p : ℝ × ℝ × ℝ × ℝ) : coords4.symm p 1 = p.2.1 := rfl

/-- The third coordinate of the point of `ℝ⁴` with given coordinates. -/
@[simp] theorem coords4_symm_apply_two (p : ℝ × ℝ × ℝ × ℝ) : coords4.symm p 2 = p.2.2.1 := rfl

/-- The fourth coordinate of the point of `ℝ⁴` with given coordinates. -/
@[simp] theorem coords4_symm_apply_three (p : ℝ × ℝ × ℝ × ℝ) : coords4.symm p 3 = p.2.2.2 := rfl

/-- A point of `ℝ⁴` lies in the coordinate plane of the first two coordinates exactly when its
last two coordinates vanish. -/
theorem coords4_symm_mem_coordPlane (p : ℝ × ℝ × ℝ × ℝ) :
    coords4.symm p ∈ coordPlane 4 2 ↔ p.2.2 = (0, 0) := by
  rw [mem_coordPlane_four_two_iff, coords4_symm_apply_two, coords4_symm_apply_three,
    Prod.ext_iff]

/-- A homeomorphism of the coordinates that keeps the first one induces a homeomorphism of the
closed half-space of `ℝ⁴`. -/
noncomputable def halfSpaceHomeomorph (T : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ)
    (hT : ∀ p, (T p).1 = p.1) : EuclideanHalfSpace 4 ≃ₜ EuclideanHalfSpace 4 where
  toFun y := ⟨coords4.symm (T (coords4 y.1)), by
    rw [coords4_symm_apply_zero, hT]
    exact y.2⟩
  invFun y := ⟨coords4.symm (T.symm (coords4 y.1)), by
    have h := hT (T.symm (coords4 y.1))
    rw [T.apply_symm_apply] at h
    rw [coords4_symm_apply_zero, ← h]
    exact y.2⟩
  left_inv y := by simp
  right_inv y := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of the homeomorphism of the half-space induced by a homeomorphism of the
coordinates. -/
theorem halfSpaceHomeomorph_apply (T : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ)
    (hT : ∀ p, (T p).1 = p.1) (y : EuclideanHalfSpace 4) :
    (halfSpaceHomeomorph T hT y).1 = coords4.symm (T (coords4 y.1)) := rfl

/-- **Boundary charts from global coordinates.**  Let `T` be a homeomorphism of the coordinates of
`ℝ⁴` that keeps the first one, and `D` a subset of the closed half-space which, on a neighbourhood
`N` of a boundary point `y`, consists of the points that `T` carries into the plane of the first
two coordinates.  Then `D` has a submanifold chart of type (β) at `y`. -/
theorem hasBoundaryChartAt_of_coords (T : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ)
    (hT : ∀ p, (T p).1 = p.1) {D N : Set (EuclideanHalfSpace 4)} {y : EuclideanHalfSpace 4}
    (hy : y.1 0 = 0) (hN : IsOpen N) (hyN : y ∈ N)
    (h : ∀ x ∈ N, x ∈ D ↔ (T (coords4 x.1)).2.2 = (0, 0)) : HasBoundaryChartAt 4 2 D y := by
  refine ⟨by norm_num, (halfSpaceHomeomorph T hT).toOpenPartialHomeomorph.restrOpen N hN,
    ⟨mem_univ _, hyN⟩, ?_, image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_⟩
  · change (halfSpaceHomeomorph T hT y).1 0 = 0
    rw [halfSpaceHomeomorph_apply, coords4_symm_apply_zero, hT]
    exact hy
  · have hxN : x ∈ N := hx.2
    change x ∈ D ↔ (halfSpaceHomeomorph T hT x).1 ∈ coordPlane 4 2
    rw [halfSpaceHomeomorph_apply, coords4_symm_mem_coordPlane]
    exact h x hxN

/-- **Flat charts from global coordinates.**  Let `T` be a homeomorphism of the coordinates of
`ℝ⁴`, and `D` a subset of the closed half-space which, among the interior points of a
neighbourhood `N` of an interior point `y`, consists of the points that `T` carries into the plane
of the first two coordinates.  Then `D` has a submanifold chart of type (α) at `y`. -/
theorem hasFlatChartAt_of_coords (T : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ)
    {D N : Set (EuclideanHalfSpace 4)} {y : EuclideanHalfSpace 4}
    (hy : 0 < y.1 0) (hN : IsOpen N) (hyN : y ∈ N)
    (h : ∀ x ∈ N, 0 < x.1 0 → (x ∈ D ↔ (T (coords4 x.1)).2.2 = (0, 0))) :
    HasFlatChartAt 4 2 D y := by
  refine ⟨((halfSpaceInteriorChart 4).restrOpen N hN).trans
    (coords4.trans (T.trans coords4.symm)).toOpenPartialHomeomorph, ?_,
    image_source_inter_eq_of_mem_iff _ _ _ fun x hx => ?_⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    exact ⟨hy, hyN⟩
  · simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.restrOpen_source,
      Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ] at hx
    change x ∈ D ↔ coords4.symm (T (coords4 x.1)) ∈ coordPlane 4 2
    rw [coords4_symm_mem_coordPlane]
    exact h x hx.2 hx.1


/-! ### Local inverses of the coordinates of a curve -/

/-- A real function that is continuous and injective on a compact interval has a left inverse
there that is defined and continuous on the whole line. -/
theorem exists_continuous_leftInverse {f : ℝ → ℝ} {s₁ s₂ : ℝ} (hf : ContinuousOn f (Icc s₁ s₂))
    (hinj : InjOn f (Icc s₁ s₂)) : ∃ φ : ℝ → ℝ, Continuous φ ∧ ∀ t ∈ Icc s₁ s₂, φ (f t) = t := by
  have hc : Continuous fun t : Icc s₁ s₂ => f t := hf.domRestrict
  have he : IsClosedEmbedding fun t : Icc s₁ s₂ => f t :=
    hc.isClosedEmbedding fun x y h => Subtype.ext (hinj x.2 y.2 h)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension' he ⟨Subtype.val, continuous_subtype_val⟩
  exact ⟨g, g.continuous, fun t ht => congrFun hg ⟨t, ht⟩⟩

/-- A value strictly between the values of a continuous function at the ends of an interval is
taken in the open interval. -/
theorem exists_mem_Ioo_eq {f : ℝ → ℝ} {s₁ s₂ ρ : ℝ} (h : s₁ ≤ s₂)
    (hf : ContinuousOn f (Icc s₁ s₂))
    (hρ : ρ ∈ Ioo (min (f s₁) (f s₂)) (max (f s₁) (f s₂))) : ∃ t ∈ Ioo s₁ s₂, f t = ρ := by
  have h1 : ρ ∈ uIcc (f s₁) (f s₂) := ⟨hρ.1.le, hρ.2.le⟩
  have hf' : ContinuousOn f (uIcc s₁ s₂) := by rwa [uIcc_of_le h]
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hf' h1
  rw [uIcc_of_le h] at ht
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
  · rintro rfl
    rcases le_total (f s₁) (f s₂) with h' | h'
    · rw [min_eq_left h'] at hρ
      exact lt_irrefl _ hρ.1
    · rw [max_eq_left h'] at hρ
      exact lt_irrefl _ hρ.2
  · rintro rfl
    rcases le_total (f s₁) (f t) with h' | h'
    · rw [max_eq_right h'] at hρ
      exact lt_irrefl _ hρ.2
    · rw [min_eq_right h'] at hρ
      exact lt_irrefl _ hρ.1

/-- A function that is continuous and injective on a compact interval takes, at an interior
point, a value strictly between its values at the ends. -/
theorem mem_Ioo_min_max_of_injOn {f : ℝ → ℝ} {s₁ s₂ t₀ : ℝ} (hf : ContinuousOn f (Icc s₁ s₂))
    (hinj : InjOn f (Icc s₁ s₂)) (ht : t₀ ∈ Ioo s₁ s₂) :
    f t₀ ∈ Ioo (min (f s₁) (f s₂)) (max (f s₁) (f s₂)) := by
  have h12 : s₁ ≤ s₂ := (ht.1.trans ht.2).le
  have ht' : t₀ ∈ Icc s₁ s₂ := ⟨ht.1.le, ht.2.le⟩
  rcases hf.strictMonoOn_of_injOn_Icc' h12 hinj with hm | hm
  · have h1 := hm (left_mem_Icc.2 h12) ht' ht.1
    have h2 := hm ht' (right_mem_Icc.2 h12) ht.2
    rw [min_eq_left (h1.trans h2).le, max_eq_right (h1.trans h2).le]
    exact ⟨h1, h2⟩
  · have h1 := hm (left_mem_Icc.2 h12) ht' ht.1
    have h2 := hm ht' (right_mem_Icc.2 h12) ht.2
    rw [min_eq_right (h2.trans h1).le, max_eq_left (h2.trans h1).le]
    exact ⟨h2, h1⟩

/-! ### Shears of the coordinates -/

/-- The shear of the last two coordinates of `ℝ⁴` by functions of the sum of the first coordinate
and the absolute value of the second. -/
noncomputable def radialShear (A B : ℝ → ℝ) (hA : Continuous A) (hB : Continuous B) :
    ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun p := (p.1, p.2.1, p.2.2.1 - A (p.1 + |p.2.1|), p.2.2.2 - B (p.1 + |p.2.1|))
  invFun p := (p.1, p.2.1, p.2.2.1 + A (p.1 + |p.2.1|), p.2.2.2 + B (p.1 + |p.2.1|))
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The change of coordinates of `ℝ⁴` that lists the second and third coordinates first, then the
sum of the first coordinate and the absolute value of the second minus a function of the third,
then the fourth coordinate minus a function of the third. -/
noncomputable def graphShear (V B : ℝ → ℝ) (hV : Continuous V) (hB : Continuous B) :
    ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun p := (p.2.1, p.2.2.1, p.1 + |p.2.1| - V p.2.2.1, p.2.2.2 - B p.2.2.1)
  invFun e := (e.2.2.1 - |e.1| + V e.2.1, e.1, e.2.1, e.2.2.2 + B e.2.1)
  left_inv p := by
    rcases p with ⟨p0, p1, p2, p3⟩
    exact Prod.ext (by ring) (Prod.ext rfl (Prod.ext rfl (by ring)))
  right_inv e := by
    rcases e with ⟨e0, e1, e2, e3⟩
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext (by ring) (by ring)))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The change of coordinates of `ℝ⁴` that keeps the first coordinate, lists the third next, then
the sum of the first coordinate and `σ` times the second minus a function of the third, then the
fourth coordinate minus a function of the third; here `σ` is a sign. -/
noncomputable def sideShear (σ : ℝ) (hσ : σ * σ = 1) (V B : ℝ → ℝ) (hV : Continuous V)
    (hB : Continuous B) : ℝ × ℝ × ℝ × ℝ ≃ₜ ℝ × ℝ × ℝ × ℝ where
  toFun p := (p.1, p.2.2.1, p.1 + σ * p.2.1 - V p.2.2.1, p.2.2.2 - B p.2.2.1)
  invFun e := (e.1, σ * (e.2.2.1 - e.1 + V e.2.1), e.2.1, e.2.2.2 + B e.2.1)
  left_inv p := by
    rcases p with ⟨p0, p1, p2, p3⟩
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (by ring)))
    change σ * (p0 + σ * p1 - V p2 - p0 + V p2) = p1
    linear_combination p1 * hσ
  right_inv e := by
    rcases e with ⟨e0, e1, e2, e3⟩
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (by ring)))
    change e0 + σ * (σ * (e2 - e0 + V e1)) - V e1 = e2
    linear_combination (e2 - e0 + V e1) * hσ
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-! ### The half-spin of an arc -/

/-- The half-spin of the arc `t ↦ (v t, a t, b t)`, `l ≤ t ≤ r`, of `ℝ³`: the points
`(q, p, u, z)` of the closed half-space `q ≥ 0` of `ℝ⁴` with `(q + |p|, u, z)` on the arc.  The
point `(ρ, u, z)` of the arc sweeps the half turn `q + |p| = ρ`, `q ≥ 0` about the plane
`q = p = 0`. -/
def spun (v a b : ℝ → ℝ) (l r : ℝ) : Set (EuclideanHalfSpace 4) :=
  {y | ∃ t ∈ Icc l r, y.1 0 + |y.1 1| = v t ∧ y.1 2 = a t ∧ y.1 3 = b t}

section Spun

variable {v a b : ℝ → ℝ} {l r : ℝ}

/-- The points of the half-space whose turning radius and last two coordinates avoid a part of
the arc cut out by a closed set of parameters form an open set. -/
theorem isOpen_spun_avoid (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    {O : Set ℝ} (hO : IsOpen O) :
    IsOpen {y : EuclideanHalfSpace 4 | (y.1 0 + |y.1 1|, y.1 2, y.1 3) ∉
      (fun t => (v t, a t, b t)) '' (Icc l r \ O)} := by
  have hc : IsClosed ((fun t => (v t, a t, b t)) '' (Icc l r \ O)) :=
    ((isCompact_Icc.diff hO).image (by fun_prop)).isClosed
  exact hc.isOpen_compl.preimage (by fun_prop)

/-- A point of the half-spin whose parameter lies in `O` avoids the part of the arc with
parameters outside `O`, when the arc has no double points. -/
theorem notMem_image_diff_of_mem (hinj : InjOn (fun t => (v t, a t, b t)) (Icc l r))
    {O : Set ℝ} {y : EuclideanHalfSpace 4} {t₀ : ℝ} (ht₀ : t₀ ∈ Icc l r) (htO : t₀ ∈ O)
    (hy : y.1 0 + |y.1 1| = v t₀ ∧ y.1 2 = a t₀ ∧ y.1 3 = b t₀) :
    (y.1 0 + |y.1 1|, y.1 2, y.1 3) ∉ (fun t => (v t, a t, b t)) '' (Icc l r \ O) := by
  rintro ⟨t, ⟨ht, htO'⟩, h⟩
  have h' : (fun t => (v t, a t, b t)) t = (fun t => (v t, a t, b t)) t₀ := by
    rw [h, hy.1, hy.2.1, hy.2.2]
  exact htO' (hinj ht ht₀ h' ▸ htO)

/-- A point of the half-spin that avoids the part of the arc with parameters outside `O` has a
parameter in `O`. -/
theorem exists_param_of_notMem {O : Set ℝ} {x : EuclideanHalfSpace 4} (hx : x ∈ spun v a b l r)
    (hN : (x.1 0 + |x.1 1|, x.1 2, x.1 3) ∉ (fun t => (v t, a t, b t)) '' (Icc l r \ O)) :
    ∃ t ∈ Icc l r ∩ O, x.1 0 + |x.1 1| = v t ∧ x.1 2 = a t ∧ x.1 3 = b t := by
  obtain ⟨t, ht, h1, h2, h3⟩ := hx
  refine ⟨t, ⟨ht, ?_⟩, h1, h2, h3⟩
  by_contra htO
  exact hN ⟨t, ⟨ht, htO⟩, by rw [h1, h2, h3]⟩

/-- Near a point of the arc around which the first coordinate `v` has a continuous left inverse
`ν`, the half-spin is the graph of `(a ∘ ν, b ∘ ν)` over the turning radius. -/
theorem mem_spun_iff_radial {O W : Set ℝ} {s₁ s₂ : ℝ} (hOs : Icc l r ∩ O ⊆ Icc s₁ s₂)
    {ν : ℝ → ℝ} (hν : ∀ t ∈ Icc s₁ s₂, ν (v t) = t)
    (hWv : ∀ ρ ∈ W, 0 ≤ ρ → ∃ t ∈ Icc l r ∩ O, v t = ρ) {x : EuclideanHalfSpace 4}
    (hxW : x.1 0 + |x.1 1| ∈ W)
    (hN : (x.1 0 + |x.1 1|, x.1 2, x.1 3) ∉ (fun t => (v t, a t, b t)) '' (Icc l r \ O)) :
    x ∈ spun v a b l r ↔
      x.1 2 - a (ν (x.1 0 + |x.1 1|)) = 0 ∧ x.1 3 - b (ν (x.1 0 + |x.1 1|)) = 0 := by
  constructor
  · intro hx
    obtain ⟨t, ht, h1, h2, h3⟩ := exists_param_of_notMem hx hN
    rw [h1, hν t (hOs ht), h2, h3]
    simp
  · rintro ⟨h2, h3⟩
    obtain ⟨t, ht, hvt⟩ := hWv _ hxW (add_nonneg x.2 (abs_nonneg _))
    rw [← hvt, hν t (hOs ht)] at h2 h3
    exact ⟨t, ht.1, hvt.symm, sub_eq_zero.1 h2, sub_eq_zero.1 h3⟩

/-- Near a point of the arc around which the second coordinate `a` has a continuous left inverse
`α`, the half-spin is the graph of `(v ∘ α, b ∘ α)` over the third coordinate of `ℝ⁴`. -/
theorem mem_spun_iff_graph {O W : Set ℝ} {s₁ s₂ : ℝ} (hOs : Icc l r ∩ O ⊆ Icc s₁ s₂)
    {α : ℝ → ℝ} (hα : ∀ t ∈ Icc s₁ s₂, α (a t) = t)
    (hWa : ∀ u ∈ W, ∃ t ∈ Icc l r ∩ O, a t = u) {x : EuclideanHalfSpace 4}
    (hxW : x.1 2 ∈ W)
    (hN : (x.1 0 + |x.1 1|, x.1 2, x.1 3) ∉ (fun t => (v t, a t, b t)) '' (Icc l r \ O)) :
    x ∈ spun v a b l r ↔
      x.1 0 + |x.1 1| - v (α (x.1 2)) = 0 ∧ x.1 3 - b (α (x.1 2)) = 0 := by
  constructor
  · intro hx
    obtain ⟨t, ht, h1, h2, h3⟩ := exists_param_of_notMem hx hN
    rw [h2, hα t (hOs ht), h1, h3]
    simp
  · rintro ⟨h1, h3⟩
    obtain ⟨t, ht, hat⟩ := hWa _ hxW
    rw [← hat, hα t (hOs ht)] at h1 h3
    exact ⟨t, ht.1, sub_eq_zero.1 h1, hat.symm, sub_eq_zero.1 h3⟩

/-- The half-spin of an arc is closed in the half-space. -/
theorem isClosed_spun (hv : Continuous v) (ha : Continuous a) (hb : Continuous b) :
    IsClosed (spun v a b l r) := by
  have hc : IsClosed ((fun t => (v t, a t, b t)) '' Icc l r) :=
    (isCompact_Icc.image (by fun_prop)).isClosed
  have h : spun v a b l r = (fun y : EuclideanHalfSpace 4 => (y.1 0 + |y.1 1|, y.1 2, y.1 3)) ⁻¹'
      ((fun t => (v t, a t, b t)) '' Icc l r) := by
    ext y
    constructor
    · rintro ⟨t, ht, h1, h2, h3⟩
      exact ⟨t, ht, by simp only [h1, h2, h3]⟩
    · rintro ⟨t, ht, h⟩
      simp only [Prod.mk.injEq] at h
      exact ⟨t, ht, h.1.symm, h.2.1.symm, h.2.2.symm⟩
  rw [h]
  exact hc.preimage (by fun_prop)

/-- **Charts of a half-spin where the radius is a coordinate.**  Let the arc have no double
points and let its first coordinate `v` be injective on an interval `[s₁, s₂]` containing the
parameters in the open set `O`, every non-negative number of the open set `W` being a value of
`v` at such a parameter.  Then the half-spin has a submanifold chart of type (α) or (β) at each
of its points with parameter `t₀` in `O` and `v t₀` in `W`. -/
theorem spun_chart_radial (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (hinj : InjOn (fun t => (v t, a t, b t)) (Icc l r)) {O W : Set ℝ} (hO : IsOpen O)
    (hW : IsOpen W) {s₁ s₂ : ℝ} (hOs : Icc l r ∩ O ⊆ Icc s₁ s₂) (hvinj : InjOn v (Icc s₁ s₂))
    (hWv : ∀ ρ ∈ W, 0 ≤ ρ → ∃ t ∈ Icc l r ∩ O, v t = ρ) {y : EuclideanHalfSpace 4} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc l r ∩ O) (hvW : v t₀ ∈ W)
    (hy : y.1 0 + |y.1 1| = v t₀ ∧ y.1 2 = a t₀ ∧ y.1 3 = b t₀) :
    HasFlatChartAt 4 2 (spun v a b l r) y ∨ HasBoundaryChartAt 4 2 (spun v a b l r) y := by
  obtain ⟨ν, hνc, hν⟩ := exists_continuous_leftInverse hv.continuousOn hvinj
  set N : Set (EuclideanHalfSpace 4) := {x | x.1 0 + |x.1 1| ∈ W} ∩
    {x | (x.1 0 + |x.1 1|, x.1 2, x.1 3) ∉ (fun t => (v t, a t, b t)) '' (Icc l r \ O)} with hNdef
  have hN : IsOpen N := (hW.preimage (by fun_prop)).inter (isOpen_spun_avoid hv ha hb hO)
  have hyN : y ∈ N :=
    ⟨show y.1 0 + |y.1 1| ∈ W by rw [hy.1]; exact hvW,
      notMem_image_diff_of_mem hinj ht₀.1 ht₀.2 hy⟩
  have key : ∀ x ∈ N, x ∈ spun v a b l r ↔
      (radialShear (a ∘ ν) (b ∘ ν) (ha.comp hνc) (hb.comp hνc) (coords4 x.1)).2.2 = (0, 0) :=
    fun x hx => (mem_spun_iff_radial hOs hν hWv hx.1 hx.2).trans Prod.mk_inj.symm
  rcases (y.2 : 0 ≤ y.1 0).eq_or_lt with h0 | h0
  · exact Or.inr (hasBoundaryChartAt_of_coords _ (fun p => rfl) h0.symm hN hyN key)
  · exact Or.inl (hasFlatChartAt_of_coords _ h0 hN hyN fun x hx _ => key x hx)

/-- **Charts of a half-spin where the second coordinate of the arc is a coordinate.**  Let the
arc have no double points and let its second coordinate `a` be injective on an interval
`[s₁, s₂]` containing the parameters in the open set `O`, every number of the open set `W` being
a value of `a` at such a parameter.  Then the half-spin has a submanifold chart of type (α) or
(β) at each of its points with parameter `t₀` in `O`, `a t₀` in `W` and `v t₀` positive. -/
theorem spun_chart_graph (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (hinj : InjOn (fun t => (v t, a t, b t)) (Icc l r)) {O W : Set ℝ} (hO : IsOpen O)
    (hW : IsOpen W) {s₁ s₂ : ℝ} (hOs : Icc l r ∩ O ⊆ Icc s₁ s₂) (hainj : InjOn a (Icc s₁ s₂))
    (hWa : ∀ u ∈ W, ∃ t ∈ Icc l r ∩ O, a t = u) {y : EuclideanHalfSpace 4} {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc l r ∩ O) (haW : a t₀ ∈ W) (hpos : 0 < v t₀)
    (hy : y.1 0 + |y.1 1| = v t₀ ∧ y.1 2 = a t₀ ∧ y.1 3 = b t₀) :
    HasFlatChartAt 4 2 (spun v a b l r) y ∨ HasBoundaryChartAt 4 2 (spun v a b l r) y := by
  obtain ⟨α, hαc, hα⟩ := exists_continuous_leftInverse ha.continuousOn hainj
  set N : Set (EuclideanHalfSpace 4) := {x | x.1 2 ∈ W} ∩
    {x | (x.1 0 + |x.1 1|, x.1 2, x.1 3) ∉ (fun t => (v t, a t, b t)) '' (Icc l r \ O)} with hNdef
  have hN : IsOpen N := (hW.preimage (by fun_prop)).inter (isOpen_spun_avoid hv ha hb hO)
  have hyN : y ∈ N :=
    ⟨show y.1 2 ∈ W by rw [hy.2.1]; exact haW, notMem_image_diff_of_mem hinj ht₀.1 ht₀.2 hy⟩
  have key : ∀ x ∈ N, x ∈ spun v a b l r ↔
      x.1 0 + |x.1 1| - v (α (x.1 2)) = 0 ∧ x.1 3 - b (α (x.1 2)) = 0 :=
    fun x hx => mem_spun_iff_graph hOs hα hWa hx.1 hx.2
  rcases (y.2 : 0 ≤ y.1 0).eq_or_lt with h0 | h0
  · have hy1 : |y.1 1| = v t₀ := by rw [← hy.1, ← h0, zero_add]
    rcases lt_trichotomy (y.1 1) 0 with h1 | h1 | h1
    · have hN' : IsOpen (N ∩ {x : EuclideanHalfSpace 4 | x.1 1 < 0}) :=
        hN.inter (isOpen_lt (by fun_prop) continuous_const)
      refine Or.inr (hasBoundaryChartAt_of_coords
        (sideShear (-1) (by norm_num) (v ∘ α) (b ∘ α) (hv.comp hαc) (hb.comp hαc))
        (fun p => rfl) h0.symm hN' ⟨hyN, h1⟩ ?_)
      rintro x ⟨hx, hx1⟩
      have hx1' : x.1 1 < 0 := hx1
      have habs : |x.1 1| = -1 * x.1 1 := by rw [abs_of_neg hx1']; ring
      rw [key x hx, habs]
      exact Prod.mk_inj.symm
    · rw [h1, abs_zero] at hy1
      exact absurd hy1 hpos.ne
    · have hN' : IsOpen (N ∩ {x : EuclideanHalfSpace 4 | 0 < x.1 1}) :=
        hN.inter (isOpen_lt continuous_const (by fun_prop))
      refine Or.inr (hasBoundaryChartAt_of_coords
        (sideShear 1 (by norm_num) (v ∘ α) (b ∘ α) (hv.comp hαc) (hb.comp hαc))
        (fun p => rfl) h0.symm hN' ⟨hyN, h1⟩ ?_)
      rintro x ⟨hx, hx1⟩
      have hx1' : 0 < x.1 1 := hx1
      have habs : |x.1 1| = 1 * x.1 1 := by rw [abs_of_pos hx1', one_mul]
      rw [key x hx, habs]
      exact Prod.mk_inj.symm
  · exact Or.inl (hasFlatChartAt_of_coords
      (graphShear (v ∘ α) (b ∘ α) (hv.comp hαc) (hb.comp hαc)) h0 hN hyN
      fun x hx _ => (key x hx).trans Prod.mk_inj.symm)

/-- Charts of a half-spin at the points whose parameter is interior to an interval on which the
first coordinate of the arc is injective. -/
theorem spun_chart_radial_Ioo (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (hinj : InjOn (fun t => (v t, a t, b t)) (Icc l r)) {s₁ s₂ : ℝ} (hs : Icc s₁ s₂ ⊆ Icc l r)
    (hvinj : InjOn v (Icc s₁ s₂)) {y : EuclideanHalfSpace 4} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo s₁ s₂)
    (hy : y.1 0 + |y.1 1| = v t₀ ∧ y.1 2 = a t₀ ∧ y.1 3 = b t₀) :
    HasFlatChartAt 4 2 (spun v a b l r) y ∨ HasBoundaryChartAt 4 2 (spun v a b l r) y := by
  refine spun_chart_radial hv ha hb hinj (O := Ioo s₁ s₂)
    (W := Ioo (min (v s₁) (v s₂)) (max (v s₁) (v s₂))) isOpen_Ioo isOpen_Ioo
    (fun t ht => Ioo_subset_Icc_self ht.2) hvinj (fun ρ hρ _ => ?_)
    ⟨hs (Ioo_subset_Icc_self ht₀), ht₀⟩ (mem_Ioo_min_max_of_injOn hv.continuousOn hvinj ht₀) hy
  obtain ⟨t, ht, h⟩ := exists_mem_Ioo_eq (ht₀.1.trans ht₀.2).le hv.continuousOn hρ
  exact ⟨t, ⟨hs (Ioo_subset_Icc_self ht), ht⟩, h⟩

/-- Charts of a half-spin at the points whose parameter is interior to an interval on which the
second coordinate of the arc is injective, and where the first coordinate is positive. -/
theorem spun_chart_graph_Ioo (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (hinj : InjOn (fun t => (v t, a t, b t)) (Icc l r)) {s₁ s₂ : ℝ} (hs : Icc s₁ s₂ ⊆ Icc l r)
    (hainj : InjOn a (Icc s₁ s₂)) {y : EuclideanHalfSpace 4} {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo s₁ s₂)
    (hpos : 0 < v t₀) (hy : y.1 0 + |y.1 1| = v t₀ ∧ y.1 2 = a t₀ ∧ y.1 3 = b t₀) :
    HasFlatChartAt 4 2 (spun v a b l r) y ∨ HasBoundaryChartAt 4 2 (spun v a b l r) y := by
  refine spun_chart_graph hv ha hb hinj (O := Ioo s₁ s₂)
    (W := Ioo (min (a s₁) (a s₂)) (max (a s₁) (a s₂))) isOpen_Ioo isOpen_Ioo
    (fun t ht => Ioo_subset_Icc_self ht.2) hainj (fun u hu => ?_)
    ⟨hs (Ioo_subset_Icc_self ht₀), ht₀⟩ (mem_Ioo_min_max_of_injOn ha.continuousOn hainj ht₀)
    hpos hy
  obtain ⟨t, ht, h⟩ := exists_mem_Ioo_eq (ht₀.1.trans ht₀.2).le ha.continuousOn hu
  exact ⟨t, ⟨hs (Ioo_subset_Icc_self ht), ht⟩, h⟩

/-- Charts of a half-spin at the point swept by the right end of the arc, when this end lies on
the axis plane and the first coordinate of the arc is injective near it. -/
theorem spun_chart_right (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (hinj : InjOn (fun t => (v t, a t, b t)) (Icc l r)) {s₁ : ℝ} (hl : l ≤ s₁) (hr : s₁ < r)
    (hvinj : InjOn v (Icc s₁ r)) (hvr : v r = 0) (hvs : 0 < v s₁) {y : EuclideanHalfSpace 4}
    (hy : y.1 0 + |y.1 1| = v r ∧ y.1 2 = a r ∧ y.1 3 = b r) :
    HasFlatChartAt 4 2 (spun v a b l r) y ∨ HasBoundaryChartAt 4 2 (spun v a b l r) y := by
  refine spun_chart_radial hv ha hb hinj (O := Ioi s₁) (W := Iio (v s₁)) isOpen_Ioi isOpen_Iio
    (fun t ht => ⟨le_of_lt ht.2, ht.1.2⟩) hvinj (fun ρ hρ hρ0 => ?_)
    ⟨right_mem_Icc.2 (hl.trans hr.le), hr⟩ (by rw [hvr]; exact hvs) hy
  have hρ' : ρ ∈ Icc (v r) (v s₁) := ⟨by rw [hvr]; exact hρ0, le_of_lt hρ⟩
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc' hr.le hv.continuousOn hρ'
  refine ⟨t, ⟨⟨hl.trans ht.1, ht.2⟩, lt_of_le_of_ne ht.1 ?_⟩, h⟩
  rintro rfl
  exact absurd h (ne_of_gt hρ)

/-- Charts of a half-spin at the point swept by the left end of the arc, when this end lies on
the axis plane and the first coordinate of the arc is injective near it. -/
theorem spun_chart_left (hv : Continuous v) (ha : Continuous a) (hb : Continuous b)
    (hinj : InjOn (fun t => (v t, a t, b t)) (Icc l r)) {s₂ : ℝ} (hl : l < s₂) (hr : s₂ ≤ r)
    (hvinj : InjOn v (Icc l s₂)) (hvl : v l = 0) (hvs : 0 < v s₂) {y : EuclideanHalfSpace 4}
    (hy : y.1 0 + |y.1 1| = v l ∧ y.1 2 = a l ∧ y.1 3 = b l) :
    HasFlatChartAt 4 2 (spun v a b l r) y ∨ HasBoundaryChartAt 4 2 (spun v a b l r) y := by
  refine spun_chart_radial hv ha hb hinj (O := Iio s₂) (W := Iio (v s₂)) isOpen_Iio isOpen_Iio
    (fun t ht => ⟨ht.1.1, le_of_lt ht.2⟩) hvinj (fun ρ hρ hρ0 => ?_)
    ⟨left_mem_Icc.2 (hl.le.trans hr), hl⟩ (by rw [hvl]; exact hvs) hy
  have hρ' : ρ ∈ Icc (v l) (v s₂) := ⟨by rw [hvl]; exact hρ0, le_of_lt hρ⟩
  obtain ⟨t, ht, h⟩ := intermediate_value_Icc hl.le hv.continuousOn hρ'
  refine ⟨t, ⟨⟨ht.1, ht.2.trans hr⟩, lt_of_le_of_ne ht.2 ?_⟩, h⟩
  rintro rfl
  exact absurd h (ne_of_gt hρ)

end Spun

/-! ### The polynomial trefoil arc -/

/-- The first coordinate of the polynomial trefoil arc. -/
def trefoilV (t : ℝ) : ℝ := 45 + 4 * t ^ 2 - t ^ 4

/-- The second coordinate of the polynomial trefoil arc. -/
def trefoilA (t : ℝ) : ℝ := t ^ 3 - 3 * t

/-- The third coordinate of the polynomial trefoil arc. -/
def trefoilB (t : ℝ) : ℝ := t ^ 5 - 10 * t

/-- The first coordinate of the polynomial trefoil arc is continuous. -/
theorem continuous_trefoilV : Continuous trefoilV := by
  unfold trefoilV
  fun_prop

/-- The second coordinate of the polynomial trefoil arc is continuous. -/
theorem continuous_trefoilA : Continuous trefoilA := by
  unfold trefoilA
  fun_prop

/-- The third coordinate of the polynomial trefoil arc is continuous. -/
theorem continuous_trefoilB : Continuous trefoilB := by
  unfold trefoilB
  fun_prop

/-- The polynomial arc `t ↦ (45 + 4t² - t⁴, t³ - 3t, t⁵ - 10t)` has no double points. -/
theorem trefoilArc_injective (s t : ℝ)
    (h1 : 45 + 4 * s ^ 2 - s ^ 4 = 45 + 4 * t ^ 2 - t ^ 4)
    (h2 : s ^ 3 - 3 * s = t ^ 3 - 3 * t) (h3 : s ^ 5 - 10 * s = t ^ 5 - 10 * t) : s = t := by
  by_contra hne
  have hst : s - t ≠ 0 := sub_ne_zero.2 hne
  have e2 : s ^ 2 + s * t + t ^ 2 = 3 := by
    have h : (s - t) * (s ^ 2 + s * t + t ^ 2 - 3) = 0 := by linear_combination h2
    linarith [(mul_eq_zero.1 h).resolve_left hst]
  have e1 : (s + t) * (4 - s ^ 2 - t ^ 2) = 0 := by
    have h : (s - t) * ((s + t) * (4 - s ^ 2 - t ^ 2)) = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h).resolve_left hst
  have e3 : s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 + s * t ^ 3 + t ^ 4 = 10 := by
    have h : (s - t) * (s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 + s * t ^ 3 + t ^ 4 - 10) = 0 := by
      linear_combination h3
    linarith [(mul_eq_zero.1 h).resolve_left hst]
  rcases mul_eq_zero.1 e1 with h | h
  · obtain rfl : t = -s := by linarith
    have hs : s ^ 2 = 3 := by linear_combination e2
    have h4 : s ^ 4 = 10 := by linear_combination e3
    have h9 : s ^ 4 = 9 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs]; norm_num
    linarith
  · have hA : s ^ 2 + t ^ 2 = 4 := by linarith
    have hB : s * t = -1 := by linarith
    have h11 : s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 + s * t ^ 3 + t ^ 4 = 11 := by
      rw [show s ^ 4 + s ^ 3 * t + s ^ 2 * t ^ 2 + s * t ^ 3 + t ^ 4 =
        (s ^ 2 + t ^ 2) ^ 2 - (s * t) ^ 2 + s * t * (s ^ 2 + t ^ 2) by ring, hA, hB]
      norm_num
    linarith

/-- The polynomial trefoil arc has no double points. -/
theorem injOn_trefoilArc :
    InjOn (fun t => (trefoilV t, trefoilA t, trefoilB t)) (Icc (-3 : ℝ) 3) := by
  intro s _ t _ h
  simp only [Prod.mk.injEq] at h
  exact trefoilArc_injective s t h.1 h.2.1 h.2.2

/-- Two parameters with the same second coordinate are equal or satisfy a quadratic relation. -/
theorem eq_or_of_trefoilA_eq {s t : ℝ} (h : trefoilA s = trefoilA t) :
    s = t ∨ s ^ 2 + s * t + t ^ 2 = 3 := by
  have h0 : (s - t) * (s ^ 2 + s * t + t ^ 2 - 3) = 0 := by
    unfold trefoilA at h
    linear_combination h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · exact Or.inr (by linarith)

/-- Two parameters with the same first coordinate are equal, opposite, or on a circle. -/
theorem eq_or_of_trefoilV_eq {s t : ℝ} (h : trefoilV s = trefoilV t) :
    s = t ∨ s + t = 0 ∨ s ^ 2 + t ^ 2 = 4 := by
  have h0 : (s - t) * ((s + t) * (4 - s ^ 2 - t ^ 2)) = 0 := by
    unfold trefoilV at h
    linear_combination h
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact Or.inl (sub_eq_zero.1 h1)
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (by linarith))

/-- The second coordinate of the trefoil arc is injective on `[1, 3]`. -/
theorem injOn_trefoilA_right : InjOn trefoilA (Icc (1 : ℝ) 3) := by
  intro s hs t ht h
  rcases eq_or_of_trefoilA_eq h with h1 | h1
  · exact h1
  · have hst := mul_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 ht.1)
    have hs1 : s = 1 := by nlinarith [hs.1, ht.1]
    have ht1 : t = 1 := by nlinarith [hs.1, ht.1]
    rw [hs1, ht1]

/-- The second coordinate of the trefoil arc is injective on `[-3, -1]`. -/
theorem injOn_trefoilA_left : InjOn trefoilA (Icc (-3 : ℝ) (-1)) := by
  intro s hs t ht h
  rcases eq_or_of_trefoilA_eq h with h1 | h1
  · exact h1
  · have hs' : 0 ≤ -1 - s := by linarith [hs.2]
    have ht' : 0 ≤ -1 - t := by linarith [ht.2]
    have hs1 : s = -1 := by nlinarith [mul_nonneg hs' ht']
    have ht1 : t = -1 := by nlinarith [mul_nonneg hs' ht']
    rw [hs1, ht1]

/-- The second coordinate of the trefoil arc is injective on `[-1, 1]`. -/
theorem injOn_trefoilA_mid : InjOn trefoilA (Icc (-1 : ℝ) 1) := by
  intro s hs t ht h
  rcases eq_or_of_trefoilA_eq h with h1 | h1
  · exact h1
  · have h2 : (s - t) ^ 2 ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hs.2) (by linarith [hs.1] : (0 : ℝ) ≤ 1 + s),
        mul_nonneg (sub_nonneg.2 ht.2) (by linarith [ht.1] : (0 : ℝ) ≤ 1 + t)]
    have h3 : s - t = 0 := by
      have := sq_nonneg (s - t)
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 this)
    linarith

/-- The first coordinate of the trefoil arc is injective on `[1/2, 5/4]`. -/
theorem injOn_trefoilV_pos : InjOn trefoilV (Icc (1 / 2 : ℝ) (5 / 4)) := by
  intro s hs t ht h
  rcases eq_or_of_trefoilV_eq h with h1 | h1 | h1
  · exact h1
  · linarith [hs.1, ht.1]
  · nlinarith [hs.1, hs.2, ht.1, ht.2]

/-- The first coordinate of the trefoil arc is injective on `[-5/4, -1/2]`. -/
theorem injOn_trefoilV_neg : InjOn trefoilV (Icc (-5 / 4 : ℝ) (-1 / 2)) := by
  intro s hs t ht h
  rcases eq_or_of_trefoilV_eq h with h1 | h1 | h1
  · exact h1
  · linarith [hs.2, ht.2]
  · nlinarith [hs.1, hs.2, ht.1, ht.2]

/-- The first coordinate of the trefoil arc is injective on `[2, 3]`. -/
theorem injOn_trefoilV_right : InjOn trefoilV (Icc (2 : ℝ) 3) := by
  intro s hs t ht h
  rcases eq_or_of_trefoilV_eq h with h1 | h1 | h1
  · exact h1
  · linarith [hs.1, ht.1]
  · have hs2 : s = 2 := by nlinarith [hs.1, ht.1]
    have ht2 : t = 2 := by nlinarith [hs.1, ht.1]
    rw [hs2, ht2]

/-- The first coordinate of the trefoil arc is injective on `[-3, -2]`. -/
theorem injOn_trefoilV_left : InjOn trefoilV (Icc (-3 : ℝ) (-2)) := by
  intro s hs t ht h
  rcases eq_or_of_trefoilV_eq h with h1 | h1 | h1
  · exact h1
  · linarith [hs.2, ht.2]
  · have hs2 : s = -2 := by nlinarith [hs.2, ht.2]
    have ht2 : t = -2 := by nlinarith [hs.2, ht.2]
    rw [hs2, ht2]

/-- The half-spin of the polynomial trefoil arc `t ↦ (45 + 4t² - t⁴, t³ - 3t, t⁵ - 10t)`,
`-3 ≤ t ≤ 3`: the points `(q, p, u, z)` of the closed half-space of `ℝ⁴` with `(q + |p|, u, z)` on
the arc.  The arc lies in the half-space `ρ ≥ 0` of `ℝ³` and meets the plane `ρ = 0` in its two
ends; it is the part of Shastri's polynomial trefoil `(t³ - 3t, t⁴ - 4t², t⁵ - 10t)` that carries
the three crossings. -/
def spunTrefoilDisc : Set (EuclideanHalfSpace 4) :=
  {y : EuclideanHalfSpace 4 | ∃ t ∈ Icc (-3 : ℝ) 3,
    y.1 0 + |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧ y.1 3 = t ^ 5 - 10 * t}

/-- The polynomial trefoil arc together with its mirror image in the plane `p = 0`, inside the
boundary `q = 0` of the half-space of `ℝ⁴`: a closed curve of the type of the square knot, the
connected sum of the trefoil and its mirror image. -/
def doubledTrefoilArc : Set (EuclideanHalfSpace 4) :=
  {y : EuclideanHalfSpace 4 | y.1 0 = 0 ∧ ∃ t ∈ Icc (-3 : ℝ) 3,
    |y.1 1| = 45 + 4 * t ^ 2 - t ^ 4 ∧ y.1 2 = t ^ 3 - 3 * t ∧ y.1 3 = t ^ 5 - 10 * t}

/-- **The half-spin of the polynomial trefoil arc is locally flat.**  The half-spin of the arc
`t ↦ (45 + 4t² - t⁴, t³ - 3t, t⁵ - 10t)`, `-3 ≤ t ≤ 3`, is a proper `2`-dimensional submanifold of
the closed half-space of `ℝ⁴`. -/
theorem isProperSubmanifold_spunTrefoilDisc : IsProperSubmanifold 4 2 spunTrefoilDisc := by
  change IsProperSubmanifold 4 2 (spun trefoilV trefoilA trefoilB (-3) 3)
  have hv := continuous_trefoilV
  have ha := continuous_trefoilA
  have hb := continuous_trefoilB
  have hinj := injOn_trefoilArc
  refine ⟨by norm_num, isClosed_spun hv ha hb, fun y hy => ?_⟩
  obtain ⟨t, ht, h⟩ := hy
  rcases eq_or_lt_of_le ht.2 with h3 | h3
  · subst h3
    exact spun_chart_right hv ha hb hinj (s₁ := 2) (by norm_num) (by norm_num)
      injOn_trefoilV_right (by norm_num [trefoilV]) (by norm_num [trefoilV]) h
  rcases eq_or_lt_of_le ht.1 with h3' | h3'
  · subst h3'
    exact spun_chart_left hv ha hb hinj (s₂ := -2) (by norm_num) (by norm_num)
      injOn_trefoilV_left (by norm_num [trefoilV]) (by norm_num [trefoilV]) h
  have hpos : 0 < trefoilV t := by
    have h9 : 0 < (3 - t) * (3 + t) := mul_pos (sub_pos.2 h3) (by linarith)
    have h5 : 0 < t ^ 2 + 5 := by positivity
    have := mul_pos h9 h5
    unfold trefoilV
    nlinarith
  rcases lt_trichotomy t (-1) with h1 | h1 | h1
  · exact spun_chart_graph_Ioo hv ha hb hinj (s₁ := -3) (s₂ := -1)
      (Icc_subset_Icc le_rfl (by norm_num)) injOn_trefoilA_left ⟨h3', h1⟩ hpos h
  · subst h1
    exact spun_chart_radial_Ioo hv ha hb hinj (s₁ := -5 / 4) (s₂ := -1 / 2)
      (Icc_subset_Icc (by norm_num) (by norm_num)) injOn_trefoilV_neg
      ⟨by norm_num, by norm_num⟩ h
  rcases lt_trichotomy t 1 with h2 | h2 | h2
  · exact spun_chart_graph_Ioo hv ha hb hinj (s₁ := -1) (s₂ := 1)
      (Icc_subset_Icc (by norm_num) (by norm_num)) injOn_trefoilA_mid ⟨h1, h2⟩ hpos h
  · subst h2
    exact spun_chart_radial_Ioo hv ha hb hinj (s₁ := 1 / 2) (s₂ := 5 / 4)
      (Icc_subset_Icc (by norm_num) (by norm_num)) injOn_trefoilV_pos
      ⟨by norm_num, by norm_num⟩ h
  · exact spun_chart_graph_Ioo hv ha hb hinj (s₁ := 1) (s₂ := 3)
      (Icc_subset_Icc (by norm_num) le_rfl) injOn_trefoilA_right ⟨h2, h3⟩ hpos h

/-! ### The half-spin of the trefoil arc is a disc -/

/-- The half-width of the unit disc at the first coordinate of `x`. -/
private noncomputable def rad (x : EuclideanSpace ℝ (Fin 2)) : ℝ := √(1 - x 0 ^ 2)

/-- The scaling factor of the parametrisation. -/
private noncomputable def kap (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  9 * (9 * x 0 ^ 2 + 5) * rad x

/-- The parametrisation of the half-spun disc by the unit disc. -/
private noncomputable def param (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[kap x * (rad x - |x 1|), kap x * x 1, (3 * x 0) ^ 3 - 3 * (3 * x 0),
    (3 * x 0) ^ 5 - 10 * (3 * x 0)]

/-- The square of the norm of a point of the plane, in coordinates. -/
private theorem norm_sq_eq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => by positivity)]
  simp [Fin.sum_univ_two]

/-- The coordinates of a point of the closed unit disc. -/
private theorem sq_add_sq_le {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
  rw [← norm_sq_eq]
  exact pow_le_one₀ (norm_nonneg x) (mem_closedBall_zero_iff.1 hx)

/-- The square of the half-width of the unit disc. -/
private theorem rad_sq {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    rad x ^ 2 = 1 - x 0 ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_add_sq_le hx, sq_nonneg (x 1)])

/-- The half-width of the unit disc is non-negative. -/
private theorem rad_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rad x := Real.sqrt_nonneg _

/-- The scaling factor of the parametrisation is non-negative. -/
private theorem kap_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ kap x :=
  mul_nonneg (by positivity) (rad_nonneg x)

/-- The second coordinate of a point of the closed unit disc is at most the half-width. -/
private theorem abs_le_rad {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    |x 1| ≤ rad x :=
  Real.abs_le_sqrt (by linarith [sq_add_sq_le hx])

/-- The scaling factor times the half-width is the first coordinate of the arc. -/
private theorem kap_mul_rad {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    kap x * rad x = 45 + 4 * (3 * x 0) ^ 2 - (3 * x 0) ^ 4 := by
  rw [kap, mul_assoc, ← sq, rad_sq hx]
  ring

/-- The parametrisation takes the closed unit disc into the closed half-space. -/
private theorem param_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    0 ≤ param x 0 := by
  simp only [param]
  exact mul_nonneg (kap_nonneg x) (sub_nonneg.2 (abs_le_rad hx))

/-- The first coordinate of the parametrisation. -/
private theorem param_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    param x 0 = kap x * (rad x - |x 1|) := rfl

/-- The second coordinate of the parametrisation. -/
private theorem param_apply_one (x : EuclideanSpace ℝ (Fin 2)) : param x 1 = kap x * x 1 := rfl

/-- The third coordinate of the parametrisation. -/
private theorem param_apply_two (x : EuclideanSpace ℝ (Fin 2)) :
    param x 2 = (3 * x 0) ^ 3 - 3 * (3 * x 0) := rfl

/-- The fourth coordinate of the parametrisation. -/
private theorem param_apply_three (x : EuclideanSpace ℝ (Fin 2)) :
    param x 3 = (3 * x 0) ^ 5 - 10 * (3 * x 0) := rfl

/-- The turning radius of a point of the parametrised disc is the first coordinate of the
arc. -/
private theorem param_sum {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    param x 0 + |param x 1| = 45 + 4 * (3 * x 0) ^ 2 - (3 * x 0) ^ 4 := by
  rw [param_apply_zero, param_apply_one, abs_mul, abs_of_nonneg (kap_nonneg x), ← kap_mul_rad hx]
  ring

/-- The parameter of the arc that belongs to a point of the closed unit disc. -/
private theorem mem_Icc_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ Metric.closedBall 0 1) :
    3 * x 0 ∈ Icc (-3 : ℝ) 3 := by
  have h := sq_add_sq_le hx
  constructor <;> nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 - 1), sq_nonneg (x 0 + 1)]

/-- The parametrisation as a map from the closed unit disc to the half-spun disc. -/
private noncomputable def toDisc (p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    spunTrefoilDisc :=
  ⟨⟨param p.1, param_mem p.2⟩, 3 * p.1 0, mem_Icc_of_mem p.2, param_sum p.2, rfl, rfl⟩

/-- The parametrisation is continuous. -/
private theorem continuous_param : Continuous param := by
  have h0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 0 := by fun_prop
  have h1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) => x 1 := by fun_prop
  have hr : Continuous rad := by unfold rad; fun_prop
  have hk : Continuous kap := by unfold kap; fun_prop
  unfold param
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · exact hk.mul (hr.sub h1.abs)
  · exact hk.mul h1
  · show Continuous fun x : EuclideanSpace ℝ (Fin 2) => (3 * x 0) ^ 3 - 3 * (3 * x 0)
    fun_prop
  · show Continuous fun x : EuclideanSpace ℝ (Fin 2) => (3 * x 0) ^ 5 - 10 * (3 * x 0)
    fun_prop

/-- The parametrisation of the half-spun disc is continuous. -/
private theorem continuous_toDisc : Continuous toDisc :=
  ((continuous_param.comp continuous_subtype_val).subtype_mk _).subtype_mk _

/-- The parametrisation of the half-spun disc is injective. -/
private theorem injective_toDisc : Function.Injective toDisc := by
  rintro ⟨x, hx⟩ ⟨x', hx'⟩ h
  have hp : param x = param x' :=
    congrArg (fun q : spunTrefoilDisc => (q.1.1 : EuclideanSpace ℝ (Fin 4))) h
  have e0 : 3 * x 0 = 3 * x' 0 := by
    refine trefoilArc_injective _ _ ?_ ?_ ?_
    · rw [← param_sum hx, ← param_sum hx', hp]
    · rw [← param_apply_two, ← param_apply_two, hp]
    · rw [← param_apply_three, ← param_apply_three, hp]
  have e0' : x 0 = x' 0 := by linarith
  have hr : rad x = rad x' := by rw [rad, rad, e0']
  have hk : kap x = kap x' := by rw [kap, kap, e0', hr]
  have h1 : kap x * x 1 = kap x * x' 1 := by
    rw [← param_apply_one, hp, param_apply_one, hk]
  have e1 : x 1 = x' 1 := by
    rcases eq_or_ne (kap x) 0 with hz | hz
    · have hrz : rad x = 0 := by
        rcases mul_eq_zero.1 hz with h | h
        · nlinarith [sq_nonneg (x 0)]
        · exact h
      have a := abs_le_rad hx
      have a' := abs_le_rad hx'
      rw [hrz] at a
      rw [← hr, hrz] at a'
      rw [abs_eq_zero.1 (le_antisymm a (abs_nonneg _)),
        abs_eq_zero.1 (le_antisymm a' (abs_nonneg _))]
    · exact mul_left_cancel₀ hz h1
  refine Subtype.ext ?_
  show x = x'
  ext i
  fin_cases i
  · exact e0'
  · exact e1

/-- The parametrisation of the half-spun disc is onto. -/
private theorem surjective_toDisc : Function.Surjective toDisc := by
  rintro ⟨⟨y, hy0⟩, t, ht, hsum, h2, h3⟩
  simp only at hsum h2 h3 hy0
  set r : ℝ := √(1 - (t / 3) ^ 2) with hr
  set κ : ℝ := 9 * (9 * (t / 3) ^ 2 + 5) * r with hκ
  have ht2 : t ^ 2 ≤ 9 := by nlinarith [ht.1, ht.2]
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 1 - (t / 3) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hκ0 : 0 ≤ κ := mul_nonneg (by positivity) hr0
  have hκr : κ * r = 45 + 4 * t ^ 2 - t ^ 4 := by
    rw [hκ, mul_assoc, ← sq, hrsq]
    ring
  have habs : |y 1| ≤ κ * r := by rw [hκr, ← hsum]; linarith
  -- the point of the unit disc
  let x : EuclideanSpace ℝ (Fin 2) := !₂[t / 3, y 1 / κ]
  have hx0 : x 0 = t / 3 := rfl
  have hx1 : x 1 = y 1 / κ := rfl
  have hradx : rad x = r := rfl
  have hkapx : kap x = κ := rfl
  have hmul : κ * (y 1 / κ) = y 1 := by
    rcases eq_or_ne κ 0 with hz | hz
    · have : y 1 = 0 := by
        rw [hz, zero_mul] at habs
        exact abs_eq_zero.1 (le_antisymm habs (abs_nonneg _))
      rw [this, zero_div, mul_zero]
    · field_simp
  have hle : |y 1 / κ| ≤ r := by
    rcases eq_or_lt_of_le hκ0 with hz | hz
    · rw [← hz, div_zero, abs_zero]
      exact hr0
    · rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm]
      exact habs
  have hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [mem_closedBall_zero_iff]
    refine (sq_le_one_iff₀ (norm_nonneg x)).1 ?_
    rw [norm_sq_eq, hx0, hx1]
    have := sq_le_sq' (neg_le_of_abs_le hle) (le_of_abs_le hle)
    rw [hrsq] at this
    linarith
  refine ⟨⟨x, hx⟩, ?_⟩
  refine Subtype.ext (Subtype.ext ?_)
  show param x = y
  ext i
  fin_cases i
  · show kap x * (rad x - |x 1|) = y 0
    rw [hkapx, hradx, hx1, mul_sub, hκr, ← abs_of_nonneg hκ0, ← abs_mul, abs_of_nonneg hκ0, hmul,
      ← hsum]
    ring
  · show kap x * x 1 = y 1
    rw [hkapx, hx1, hmul]
  · show (3 * x 0) ^ 3 - 3 * (3 * x 0) = y 2
    rw [hx0, h2]
    ring
  · show (3 * x 0) ^ 5 - 10 * (3 * x 0) = y 3
    rw [hx0, h3]
    ring

/-- The parametrisation takes exactly the unit circle into the boundary of the half-space. -/
private theorem toDisc_apply_zero_eq_zero_iff
    (p : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    (toDisc p).1.1 0 = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  obtain ⟨x, hx⟩ := p
  show kap x * (rad x - |x 1|) = 0 ↔ ‖x‖ = 1
  have hsq := rad_sq hx
  have habs := abs_le_rad hx
  have key : rad x - |x 1| = 0 ↔ ‖x‖ = 1 := by
    rw [← pow_left_inj₀ (norm_nonneg x) zero_le_one two_ne_zero, one_pow, norm_sq_eq, sub_eq_zero]
    constructor
    · intro h
      rw [← sq_abs (x 1), ← h, hsq]
      ring
    · intro h
      have h2 : rad x ^ 2 = |x 1| ^ 2 := by rw [hsq, sq_abs]; linarith
      exact (pow_left_inj₀ (rad_nonneg x) (abs_nonneg _) two_ne_zero).1 h2
  rw [← key, mul_eq_zero]
  constructor
  · rintro (h | h)
    · have hrz : rad x = 0 := by
        rcases mul_eq_zero.1 h with h | h
        · nlinarith [sq_nonneg (x 0)]
        · exact h
      rw [hrz] at habs ⊢
      rw [le_antisymm habs (abs_nonneg _), sub_zero]
    · exact h
  · exact Or.inr

/-- **The half-spin of the trefoil arc is a disc.**  It is homeomorphic to the closed unit disc
of the plane, by a homeomorphism that carries the unit circle onto the arc together with its
mirror image. -/
theorem exists_homeomorph_spunTrefoilDisc :
    ∃ h : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ spunTrefoilDisc,
      (fun p => ((h p : spunTrefoilDisc) : EuclideanHalfSpace 4)) ''
        {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} = doubledTrefoilArc := by
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : T2Space (EuclideanHalfSpace 4) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  refine ⟨Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective toDisc ⟨injective_toDisc, surjective_toDisc⟩) continuous_toDisc, ?_⟩
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, ht, hsum, h2, h3⟩ := (toDisc p).2
    have h0 : (toDisc p).1.1 0 = 0 := (toDisc_apply_zero_eq_zero_iff p).2 hp
    rw [h0, zero_add] at hsum
    exact ⟨h0, t, ht, hsum, h2, h3⟩
  · rintro ⟨h0, t, ht, hsum, h2, h3⟩
    obtain ⟨p, hp⟩ := surjective_toDisc ⟨y, t, ht, by rw [h0, zero_add, hsum], h2, h3⟩
    refine ⟨p, (toDisc_apply_zero_eq_zero_iff p).1 ?_, ?_⟩
    · rw [hp]
      exact h0
    · show ((toDisc p : spunTrefoilDisc) : EuclideanHalfSpace 4) = y
      rw [hp]


/-! ### Open embeddings -/

/-- A compact proper submanifold is carried by an open embedding into a Hausdorff space to a
proper submanifold. -/
theorem IsProperSubmanifold.image_of_isOpenEmbedding_of_isCompact {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [T2Space N] {n k : ℕ} [NeZero n] {e : M → N}
    (he : IsOpenEmbedding e) {S : Set M} (hS : IsProperSubmanifold n k S) (hc : IsCompact S) :
    IsProperSubmanifold n k (e '' S) := by
  refine ⟨hS.1, (hc.image he.continuous).isClosed, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hpre : e ⁻¹' (e '' S) = S := he.injective.preimage_image S
  rcases hS.2.2 x hx with h | h
  · exact Or.inl (HasFlatChartAt.of_isOpenEmbedding he (by rwa [hpre]))
  · exact Or.inr (HasBoundaryChartAt.of_isOpenEmbedding he (by rwa [hpre]))

/-- The closed half-space of `ℝⁿ` embeds as an open subset of the closed unit ball: the inverse
of the inversion chart. -/
theorem isOpenEmbedding_closedBallChart_symm (n : ℕ) [NeZero n] :
    IsOpenEmbedding (closedBallChart n).symm :=
  (closedBallChart n).symm.isOpenEmbedding rfl

end TopManifold

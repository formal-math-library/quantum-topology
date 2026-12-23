/-
The product ends of a 3-manifold are surfaces.
-/
import Canon.Lemmas.Jordan.DiscNormal
import Canon.Lemmas.TopManifold.AmbientChart
import Canon.Lemmas.Topology.LineFactor
import Canon.Published3.Manifold3.ProductEnds
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Product ends are surfaces

The official product ends of a 3-manifold are surfaces in its boundary, which a product region joins
and which fill the boundary together with it.  By invariance of domain they are closed, and the
region is a side between them.  Where an end meets the region, the region is a collar on one side of
the end.  A factor of the plane with the line is a curve, so a part of the collar is an embedded disc
of the plane, and by the Schoenflies theorem its outside is a half plane near each point of its
frontier.  So any closed set in which a side begins is a surface.

## Main results

* `Published3.Links.ProductEndData.exists_chart_of_collar`: a subset of a surface is a surface with
  boundary where a collar of it begins.
* `Published3.Links.ProductEndData.exists_isSide`: product ends have a side between them.
* `Published3.Links.ProductEndData.IsSide.mem_range_iff`: the side begins at the boundary curves.
* `Published3.Links.ProductEndData.nonempty_chartedSpace`: product ends are surfaces.
-/

open Set Function Topology Metric
open scoped Manifold

namespace Published3.Links.ProductEndData

/-! ### The plane -/

/-- The outside of an embedded disc of the plane is a half plane near each point of its frontier. -/
theorem exists_chart_outside {K : Set ℂ} (hK : Convex ℝ K) (hc : IsCompact K)
    (hne : (interior K).Nonempty) {F : ℂ → ℂ} (hF : ContinuousOn F K) (hi : InjOn F K) {z : ℂ}
    (hz : z ∈ K) (hz' : z ∉ interior K) :
    ∃ Θ : OpenPartialHomeomorph ℂ (EuclideanSpace ℝ (Fin 2)), F z ∈ Θ.source ∧ Θ (F z) 0 = 0 ∧
      ∀ w ∈ Θ.source, 0 ≤ Θ w 0 ↔ w ∉ F '' interior K := by
  obtain ⟨h, h1, h2, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hK hne
    hc.isBounded
  rw [hc.isClosed.closure_eq] at h2
  have hm : MapsTo h.symm (closedBall 0 1) K := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := h2.superset hw
    rwa [h.symm_apply_apply]
  -- a homeomorphism `Ψ` of the plane makes the disc round
  obtain ⟨R, hR, hR'⟩ := (hc.image_of_continuousOn hF).isBounded.exists_pos_norm_lt
  obtain ⟨Ψ, -, hΨ⟩ := Jordan.exists_homeomorph_image_ball (γ := F ∘ h.symm) (half_pos hR)
    (half_lt_self hR) (hF.comp h.symm.continuous.continuousOn hm)
    (hi.comp h.symm.injective.injOn hm)
    fun w hw => mem_ball_zero_iff.2 (hR' _ (mem_image_of_mem F (hm hw)))
  have hin (w : ℂ) : ‖Ψ w‖ < R / 2 ↔ w ∈ F '' interior K := by
    rw [← mem_ball_zero_iff, ← hΨ, image_comp, ← h1, ← image_comp h.symm, h.symm_comp_self,
      image_id, Ψ.injective.mem_set_image]
  have h3 : ‖Ψ (F z)‖ = R / 2 := by
    refine le_antisymm ?_ (not_lt.1 fun h => ?_)
    · have h4 : z ∈ closure (interior K) := by
        rwa [hK.closure_interior_eq_closure_of_nonempty_interior hne, hc.isClosed.closure_eq]
      exact closure_minimal (t := {w | ‖Ψ w‖ ≤ R / 2}) (fun w hw => ((hin w).2 hw).le)
        (isClosed_le (by fun_prop) continuous_const)
        (((hF z hz).mono interior_subset).mem_closure_image h4)
    · obtain ⟨x, hx, hx'⟩ := (hin _).1 h
      exact hz' (hi (interior_subset hx) hz hx' ▸ hx)
  have h0 : Ψ (F z) ≠ 0 := norm_pos_iff.1 (by rw [h3]; positivity)
  -- the logarithm makes the outside of the round disc a half plane
  let Θ : OpenPartialHomeomorph ℂ (EuclideanSpace ℝ (Fin 2)) :=
    (Ψ.trans (Homeomorph.mulRight₀ (Ψ (F z))⁻¹ (inv_ne_zero h0))).transOpenPartialHomeomorph
      (Complex.expOpenPartialHomeomorph.symm.transHomeomorph
        Complex.orthonormalBasisOneI.repr.toHomeomorph)
  have hs (w : ℂ) : w ∈ Θ.source ↔ Ψ w * (Ψ (F z))⁻¹ ∈ Complex.slitPlane := Iff.rfl
  have hΘ (w : ℂ) : Θ w 0 = Real.log ‖Ψ w * (Ψ (F z))⁻¹‖ := by
    rw [← Complex.log_re]
    exact congrFun (Complex.orthonormalBasisOneI_repr_apply _) 0
  refine ⟨Θ, ?_, ?_, fun w hw => ?_⟩
  · rw [hs, mul_inv_cancel₀ h0]
    exact Complex.one_mem_slitPlane
  · rw [hΘ, mul_inv_cancel₀ h0, norm_one, Real.log_one]
  · rw [hΘ, ← hin, not_lt, Real.log_nonneg_iff
      (norm_pos_iff.2 (Complex.slitPlane_ne_zero ((hs w).1 hw))), norm_mul, norm_inv, h3,
      ← div_eq_mul_inv, one_le_div (half_pos hR)]

/-! ### Subsets of surfaces -/

/-- A subset of a surface that meets an embedded cylinder in one of its ends, and is a neighbourhood
of a point of the end together with it, is near the point a surface whose boundary is the end. -/
theorem exists_chart_of_collar {N S : Type*} [TopologicalSpace N] [TopologicalSpace S] [T2Space S]
    (hN : ∀ y : N, ∃ Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)), y ∈ Ψ.source)
    {f : S × unitInterval → N} (hf : IsEmbedding f) (ho : IsOpen (f '' {x | x.2 ∈ Ioo 0 1}))
    {A : Set N} (hA : ∀ x, f x ∈ A ↔ x.2 = 0) (s : S) (hn : A ∪ range f ∈ 𝓝 (f (s, 0)))
    (a : A) (ha : a = f (s, 0)) :
    ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace 2), a ∈ Φ.source ∧ (Φ a).1 0 = 0 := by
  have hN (y : N) : ∃ c : OpenPartialHomeomorph N ℂ, y ∈ c.source := by
    obtain ⟨Ψ, h⟩ := hN y
    exact ⟨Ψ.transHomeomorph Complex.orthonormalBasisOneI.repr.symm.toHomeomorph, h⟩
  -- the product of `S` with the line is a surface
  let g : S × ℝ → N := f ∘ Prod.map id unitInterval.sigmoid
  have hg : IsOpenEmbedding g := by
    refine ⟨hf.comp (IsEmbedding.id.prodMap isEmbedding_sigmoid), ?_⟩
    convert ho
    rw [range_comp, range_prodMap, range_id, unitInterval.range_sigmoid, univ_prod]
    rfl
  have : Nonempty (S × ℝ) := ⟨(s, 0)⟩
  obtain ⟨c₁, hc₁⟩ := hN (g (s, 0))
  obtain ⟨U₁, V₁, hU₁, hV₁, hs₁, h₁, hUV₁⟩ := isOpen_prod_iff.1
    (c₁.open_source.preimage hg.continuous) s 0 hc₁
  obtain ⟨δ, hδ, hδV⟩ := Metric.isOpen_iff.1 hV₁ 0 h₁
  obtain ⟨c, hc⟩ := hN (f (s, 0))
  obtain ⟨U₂, V₂, hU₂, hV₂, hs₂, h₂, hUV₂⟩ := isOpen_prod_iff.1
    (c.open_source.preimage hf.continuous) s 0 hc
  obtain ⟨ε, hε, hεV⟩ : ∃ ε : unitInterval, 0 < ε ∧ Icc 0 ε ⊆ V₂ := by
    obtain ⟨ε, hε, h⟩ := (nhds_bot_basis (α := unitInterval)).mem_iff.1 (hV₂.mem_nhds h₂)
    obtain ⟨ε', hε', h'⟩ := exists_between (show (0 : unitInterval) < ε from hε)
    exact ⟨ε', hε', fun t ht => h (ht.2.trans_lt h')⟩
  -- so near the point `S` is an arc
  have hU : (U₁ ∩ U₂) ×ˢ Ioo (-δ) δ ⊆ ((hg.toOpenPartialHomeomorph g).trans c₁).source := by
    intro x hx
    refine ⟨trivial, hUV₁ ⟨hx.1.1, hδV ?_⟩⟩
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact hx.2
  obtain ⟨γ, α, β, hα, hβ, hγ, hγi, hγU, hγ0, hγn⟩ := LineFactor.exists_arc_mem_nhds _ hU hδ
    (hU₁.inter hU₂) ⟨hs₁, hs₂⟩
  -- a rectangle of the cylinder, in a chart
  let K : Set ℂ := Icc α β ×ℂ Icc 0 (ε : ℝ)
  let F (z : ℂ) : ℂ := c (f (γ z.re, projIcc 0 1 zero_le_one z.im))
  have hK : Convex ℝ K := ((convex_Icc α β).linear_preimage Complex.reLm).inter
    ((convex_Icc 0 (ε : ℝ)).linear_preimage Complex.imLm)
  have hKi : interior K = Ioo α β ×ℂ Ioo 0 (ε : ℝ) := by
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
  have hε' : 0 < (ε : ℝ) := hε
  have hp (z : ℂ) (hz : z ∈ K) : (projIcc (0 : ℝ) 1 zero_le_one z.im : ℝ) = z.im :=
    congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hz.2.1, hz.2.2.trans ε.2.2⟩)
  have hKs (z : ℂ) (hz : z ∈ K) : f (γ z.re, projIcc 0 1 zero_le_one z.im) ∈ c.source :=
    hUV₂ ⟨(hγU hz.1).2, hεV
      ⟨unitInterval.nonneg', Subtype.coe_le_coe.1 ((hp z hz).trans_le hz.2.2)⟩⟩
  have hF : ContinuousOn F K :=
    c.continuousOn.comp (hf.continuous.comp_continuousOn
      ((hγ.comp Complex.continuous_re.continuousOn fun z hz => hz.1).prodMk (by fun_prop))) hKs
  have hFi : InjOn F K := fun z hz w hw h => by
    have h := hf.injective (c.injOn (hKs z hz) (hKs w hw) h)
    exact Complex.ext (hγi hz.1 hw.1 (congrArg Prod.fst h)) <| (hp z hz).symm.trans <|
      (congrArg (fun x => (x.2 : ℝ)) h).trans (hp w hw)
  obtain ⟨Θ, hΘs, hΘ0, hΘ⟩ := exists_chart_outside hK (isCompact_Icc.reProdIm isCompact_Icc)
    (hKi ▸ ⟨⟨0, ε / 2⟩, ⟨hα, hβ⟩, half_pos hε', half_lt_self hε'⟩) hF hFi (z := 0)
    ⟨⟨hα.le, hβ.le⟩, le_rfl, hε'.le⟩ (hKi ▸ fun h => lt_irrefl _ h.2.1)
  have hF0 : F 0 = c a := by
    rw [ha, ← hγ0]
    exact congrArg (fun t => c (f (γ 0, t))) (projIcc_left (α := ℝ) zero_le_one)
  -- in a neighbourhood whose part of the cylinder is in the rectangle, `A` is the outside
  obtain ⟨O, hO, hOf⟩ := hf.isInducing.isOpen_iff.1
    ((isOpen_interior (s := γ '' Ioo α β)).prod (isOpen_Iio (a := ε)))
  let Θ' := (c.trans Θ).restrOpen (O ∩ interior (A ∪ range f)) (hO.inter isOpen_interior)
  have hA' (z : N) (hz : z ∈ Θ'.source) : z ∈ A ↔ 0 ≤ Θ' z 0 := by
    obtain ⟨⟨hzc, hzΘ⟩, hzO, hzA⟩ := hz
    refine Iff.trans ?_ (hΘ _ hzΘ).symm
    rw [hKi]
    constructor
    · rintro h ⟨x, hx, hxz⟩
      have hxK : x ∈ K := interior_subset (hKi ▸ hx)
      rw [← c.injOn (hKs x hxK) hzc hxz, hA] at h
      exact hx.2.1.ne ((congrArg Subtype.val h).symm.trans (hp x hxK))
    · intro h
      by_contra h'
      obtain ⟨⟨s', t⟩, rfl⟩ := (interior_subset hzA).resolve_left h'
      obtain ⟨hs', ht⟩ := hOf.subset hzO
      obtain ⟨r, hr, rfl⟩ := interior_subset hs'
      have ht0 : 0 < t := unitInterval.pos_iff_ne_zero.2 fun h => h' ((hA _).2 h)
      exact h ⟨⟨r, t⟩, ⟨hr, ht0, ht⟩,
        congrArg (fun t => c (f (γ r, t))) (projIcc_val zero_le_one t)⟩
  have ha' : (a : N) ∈ Θ'.source := by
    refine ⟨⟨ha ▸ hc, show c a ∈ Θ.source from hF0 ▸ hΘs⟩, ?_, ?_⟩
    · rw [ha]
      exact hOf.superset ⟨mem_interior_iff_mem_nhds.2 hγn, hε⟩
    · rw [ha]
      exact mem_interior_iff_mem_nhds.2 hn
  obtain ⟨Φ, h, h'⟩ := TopManifold.exists_halfSpace_chart_of_ambient Θ' A hA' a ha'
  exact ⟨Φ, h, h'.trans (show Θ (c a) 0 = 0 by rw [← hF0, hΘ0])⟩

/-- A subset of a manifold without boundary has a chart in the half-space at each of its interior
points, which sends the point off the bounding hyperplane. -/
theorem exists_chart_of_mem_nhds {n : ℕ} [NeZero n] {N : Type*} [TopologicalSpace N] {A : Set N}
    (a : A) (Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin n))) (ha : (a : N) ∈ Ψ.source)
    (hA : A ∈ 𝓝 (a : N)) :
    ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace n), a ∈ Φ.source ∧ (Φ a).1 0 ≠ 0 := by
  let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 (1 - Ψ a 0)
  have ho : IsOpen {y : EuclideanSpace ℝ (Fin n) | 0 < y 0} :=
    isOpen_lt continuous_const (by fun_prop)
  let Θ := ((Ψ.transHomeomorph (Homeomorph.addRight v)).trans
    (OpenPartialHomeomorph.ofSet _ ho)).restrOpen (interior A) isOpen_interior
  have h1 : (Ψ a + v) 0 = 1 := by simp [v]
  obtain ⟨Φ, h, h'⟩ := TopManifold.exists_halfSpace_chart_of_ambient Θ A
    (fun z hz => iff_of_true (interior_subset hz.2) (le_of_lt hz.1.2)) a
    ⟨⟨ha, one_pos.trans_eq h1.symm⟩, mem_interior_iff_mem_nhds.2 hA⟩
  exact ⟨Φ, h, h'.trans h1 ▸ one_ne_zero⟩

/-- Every point of the boundary of a manifold has a chart of the boundary in Euclidean space. -/
theorem exists_chart_boundary {n : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) X] (x : (𝓡∂ (n + 1)).boundary X) :
    ∃ Ψ : OpenPartialHomeomorph ((𝓡∂ (n + 1)).boundary X) (EuclideanSpace ℝ (Fin n)),
      x ∈ Ψ.source := by
  have h := TopManifold.exists_chart_boundary (n := n) (X := X)
  rw [TopManifold.boundary_eq_modelBoundary] at h
  exact h x

/-! ### Sides -/

/-- The embedded closed cylinder `f` is a side between the disjoint closed sets `A` and `B` in `W`:
it meets them exactly in its two ends, and the three fill `W`. -/
structure IsSide {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] (W A B : Set X)
    (f : S × unitInterval → X) : Prop where
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  disjoint : Disjoint A B
  isEmbedding : IsEmbedding f
  isClosed_range : IsClosed (range f)
  union_eq : A ∪ B ∪ range f = W
  mem_left_iff : ∀ x, f x ∈ A ↔ x.2 = 0
  mem_right_iff : ∀ x, f x ∈ B ↔ x.2 = 1

namespace IsSide

variable {X S : Type*} [TopologicalSpace X] [TopologicalSpace S] {W A B : Set X}
  {f : S × unitInterval → X}

/-- The cylinder run through backwards is a side between the same sets in the other order. -/
theorem symm (h : IsSide W A B f) :
    IsSide W B A (f ∘ (Homeomorph.refl S).prodCongr unitInterval.symmHomeomorph) where
  isClosed_left := h.isClosed_right
  isClosed_right := h.isClosed_left
  disjoint := h.disjoint.symm
  isEmbedding := h.isEmbedding.comp (Homeomorph.isEmbedding _)
  isClosed_range := by rw [(Homeomorph.surjective _).range_comp]; exact h.isClosed_range
  union_eq := by rw [(Homeomorph.surjective _).range_comp, union_comm B, h.union_eq]
  mem_left_iff _ := (h.mem_right_iff _).trans unitInterval.symm_eq_one
  mem_right_iff _ := (h.mem_left_iff _).trans unitInterval.symm_eq_zero

/-- A side in a subset is a side in the subspace. -/
theorem codRestrict (h : IsSide W A B f) (hf : ∀ x, f x ∈ W) :
    IsSide univ ((↑) ⁻¹' A : Set W) ((↑) ⁻¹' B) (Set.codRestrict f W hf) := by
  have hr : range (Set.codRestrict f W hf) = (↑) ⁻¹' range f := by
    ext x
    exact exists_congr fun y => Subtype.ext_iff
  refine ⟨h.isClosed_left.preimage continuous_subtype_val,
    h.isClosed_right.preimage continuous_subtype_val, h.disjoint.preimage _,
    h.isEmbedding.codRestrict W hf, hr ▸ h.isClosed_range.preimage continuous_subtype_val, ?_,
    h.mem_left_iff, h.mem_right_iff⟩
  rw [hr, ← preimage_union, ← preimage_union, h.union_eq, Subtype.coe_preimage_self]

/-- In a surface without boundary the set in which a side begins is a surface, whose boundary is the
end of the side. -/
theorem exists_chart_of_univ [T2Space S] (h : IsSide univ A B f)
    (hX : ∀ y : X, ∃ Ψ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin 2)), y ∈ Ψ.source) (a : A) :
    ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace 2),
      a ∈ Φ.source ∧ ((Φ a).1 0 = 0 ↔ (a : X) ∈ range f) := by
  have hB : (a : X) ∉ B := h.disjoint.notMem_of_mem_left a.2
  by_cases ha : (a : X) ∈ range f
  · obtain ⟨⟨s, t⟩, hs⟩ := id ha
    obtain rfl : t = 0 := (h.mem_left_iff (s, t)).1 (hs ▸ a.2)
    have ho : f '' {x | x.2 ∈ Ioo 0 1} = (A ∪ B)ᶜ := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩ (h' | h')
        · exact hx.1.ne' ((h.mem_left_iff x).1 h')
        · exact hx.2.ne ((h.mem_right_iff x).1 h')
      · intro hy
        obtain ⟨x, rfl⟩ := (h.union_eq.superset (mem_univ y)).resolve_left hy
        exact ⟨x, ⟨unitInterval.pos_iff_ne_zero.2 fun h' => hy (.inl ((h.mem_left_iff x).2 h')),
          unitInterval.lt_one_iff_ne_one.2 fun h' => hy (.inr ((h.mem_right_iff x).2 h'))⟩, rfl⟩
    obtain ⟨Φ, h1, h2⟩ := exists_chart_of_collar hX h.isEmbedding
      (ho ▸ (h.isClosed_left.union h.isClosed_right).isOpen_compl) h.mem_left_iff s
      (Filter.mem_of_superset (h.isClosed_right.isOpen_compl.mem_nhds (hs ▸ hB)) fun y hy =>
        (h.union_eq.superset (mem_univ y)).imp_left fun h' => h'.resolve_right hy) a hs.symm
    exact ⟨Φ, h1, iff_of_true h2 ha⟩
  · obtain ⟨Ψ, hΨ⟩ := hX a
    obtain ⟨Φ, h1, h2⟩ := exists_chart_of_mem_nhds a Ψ hΨ (Filter.mem_of_superset
      ((h.isClosed_right.union h.isClosed_range).isOpen_compl.mem_nhds fun h' => h'.elim hB ha)
      fun y hy => ((h.union_eq.superset (mem_univ y)).resolve_right
        fun h' => hy (.inr h')).resolve_right fun h' => hy (.inl h'))
    exact ⟨Φ, h1, iff_of_false h2 ha⟩

variable [ChartedSpace (EuclideanHalfSpace 3) X]

/-- In the boundary of a 3-manifold the set in which a side begins is a surface, whose boundary is
the end of the side. -/
theorem exists_chart [T2Space S] (h : IsSide ((𝓡∂ 3).boundary X) A B f) (a : A) :
    ∃ Φ : OpenPartialHomeomorph A (EuclideanHalfSpace 2),
      a ∈ Φ.source ∧ ((Φ a).1 0 = 0 ↔ (a : X) ∈ range f) := by
  have hf (x) : f x ∈ (𝓡∂ 3).boundary X := h.union_eq.subset (.inr (mem_range_self x))
  let e : A ≃ₜ ((↑) ⁻¹' A : Set ((𝓡∂ 3).boundary X)) :=
    { toFun := fun a => ⟨⟨a, h.union_eq.subset (.inl (.inl a.2))⟩, a.2⟩
      invFun := fun a => ⟨a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨Φ, h1, h2⟩ := (h.codRestrict hf).exists_chart_of_univ exists_chart_boundary (e a)
  exact ⟨e.transOpenPartialHomeomorph Φ, h1, h2.trans (exists_congr fun _ => Subtype.ext_iff)⟩

/-- A surface in which a side begins meets the side in its boundary curves. -/
theorem mem_range_iff [T2Space S] {P : Type*} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] {b : P → X} (hb : IsEmbedding b)
    (h : IsSide ((𝓡∂ 3).boundary X) (range b) B f) (p : P) :
    b p ∈ range f ↔ p ∈ (𝓡∂ 2).boundary P := by
  obtain ⟨Φ, h1, h2⟩ := h.exists_chart (hb.toHomeomorph p)
  exact h2.symm.trans (Brouwer.isBoundaryPoint_halfSpace_iff
    (hb.toHomeomorph.transOpenPartialHomeomorph Φ) h1).symm

end IsSide

/-! ### Invariance of domain -/

/-- Invariance of domain for maps of open sets of the plane to a surface. -/
private theorem isOpen_image_of_injOn {N : Type*} [TopologicalSpace N]
    (hN : ∀ y : N, ∃ Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)), y ∈ Ψ.source)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) {g : EuclideanSpace ℝ (Fin 2) → N}
    (hg : ContinuousOn g U) (hi : InjOn g U) : IsOpen (g '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨Ψ, hΨ⟩ := hN (g u)
  have ho : IsOpen ((Ψ ∘ g) '' (U ∩ g ⁻¹' Ψ.source)) :=
    Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl (hg.isOpen_inter_preimage hU Ψ.open_source)
      (Ψ.continuousOn.comp (hg.mono inter_subset_left) fun _ h => h.2)
      fun v hv w hw h => hi hv.1 hw.1
        (Ψ.injOn (show g v ∈ Ψ.source from hv.2) (show g w ∈ Ψ.source from hw.2) h)
  refine Filter.mem_of_superset ((Ψ.isOpen_inter_preimage ho).mem_nhds
    ⟨hΨ, mem_image_of_mem (Ψ ∘ g) ⟨hu, hΨ⟩⟩) ?_
  rintro w ⟨hw, v, hv, h⟩
  exact ⟨v, hv.1, Ψ.injOn (show g v ∈ Ψ.source from hv.2) hw h⟩

/-- A surface with boundary in a surface is open together with a half-open collar that begins at its
boundary. -/
private theorem isOpen_range_union_collar {N S P : Type*} [TopologicalSpace N] [TopologicalSpace S]
    [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    (hN : ∀ y : N, ∃ Ψ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 2)), y ∈ Ψ.source)
    {i : P → N} (hi : Continuous i) (hi' : Injective i) {f : S × unitInterval → N}
    (hf : IsEmbedding f) (h0 : ∀ x, f x ∈ range i ↔ x.2 = 0)
    (hb : ∀ p, p ∈ (𝓡∂ 2).boundary P ↔ i p ∈ range f) :
    IsOpen (range i ∪ f '' {x | x.2 ≠ 1}) := by
  -- the retraction `c` of the plane to the half plane moves `v` by `m v`
  have hx : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v 0 := by fun_prop
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 2), e 0 = 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨m, hmc, hm⟩ : ∃ m : EuclideanSpace ℝ (Fin 2) → ℝ,
      Continuous m ∧ ∀ v, m v = max (-v 0) 0 :=
    ⟨fun v => max (-v 0) 0, hx.neg.max continuous_const, fun _ => rfl⟩
  have hmp (v : EuclideanSpace ℝ (Fin 2)) (h : 0 ≤ v 0) : m v = 0 := by
    rw [hm, max_eq_right (neg_nonpos.2 h)]
  have hmn (v : EuclideanSpace ℝ (Fin 2)) (h : v 0 ≤ 0) : m v = -v 0 := by
    rw [hm, max_eq_left (neg_nonneg.2 h)]
  have hm0 (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ m v := by
    rw [hm]
    exact le_max_right _ _
  have hadd (v : EuclideanSpace ℝ (Fin 2)) : (v + m v • e) 0 = v 0 + m v := by simp [he]
  have hnn (v : EuclideanSpace ℝ (Fin 2)) : 0 ≤ (v + m v • e) 0 := by
    rw [hadd, hm]
    linarith [le_max_left (-v 0) 0]
  have hc' : Continuous fun v : EuclideanSpace ℝ (Fin 2) => v + m v • e :=
    continuous_id.add (hmc.smul continuous_const)
  obtain ⟨c, hc, hcv⟩ : ∃ c : EuclideanSpace ℝ (Fin 2) → EuclideanHalfSpace 2,
      Continuous c ∧ ∀ v, (c v).1 = v + m v • e :=
    ⟨fun v => ⟨v + m v • e, hnn v⟩, hc'.subtype_mk _, fun _ => rfl⟩
  have hci (v w : EuclideanSpace ℝ (Fin 2)) (h : c v = c w) (h' : m v = m w) : v = w := by
    have h1 : v + m v • e = w + m w • e := by rw [← hcv, ← hcv, h]
    rw [h'] at h1
    exact add_right_cancel h1
  have hcs (u : EuclideanHalfSpace 2) : c u.1 = u :=
    Subtype.ext ((hcv u.1).trans (by rw [hmp u.1 u.2, zero_smul, add_zero]))
  -- inner points of the surface
  have hint (p : P) (hp : p ∉ (𝓡∂ 2).boundary P) : range i ∈ 𝓝 (i p) := by
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 2), p ∈ Φ.source :=
      ⟨chartAt (EuclideanHalfSpace 2) p, mem_chart_source _ p⟩
    have ho : IsOpen ((fun v => i (Φ.symm (c v))) ''
        ({v : EuclideanSpace ℝ (Fin 2) | 0 < v 0} ∩ c ⁻¹' Φ.target)) := by
      refine isOpen_image_of_injOn hN
        ((isOpen_lt continuous_const hx).inter (Φ.open_target.preimage hc)) ?_ ?_
      · exact hi.comp_continuousOn
          (Φ.continuousOn_symm.comp hc.continuousOn fun v hv => hv.2)
      · intro v hv w hw h
        exact hci v w (Φ.symm.injOn (show c v ∈ Φ.symm.source from hv.2)
          (show c w ∈ Φ.symm.source from hw.2) (hi' h))
          ((hmp v (le_of_lt hv.1)).trans (hmp w (le_of_lt hw.1)).symm)
    have hz : (Φ p).1 0 ≠ 0 := fun h =>
      hp ((Brouwer.isBoundaryPoint_halfSpace_iff Φ hΦ).2 h)
    have hz' : 0 < (Φ p).1 0 := lt_of_le_of_ne (Φ p).2 hz.symm
    have ht : c (Φ p).1 ∈ Φ.target := by
      rw [hcs (Φ p)]
      exact Φ.map_source hΦ
    have hv : i (Φ.symm (c (Φ p).1)) = i p := by rw [hcs (Φ p), Φ.left_inv hΦ]
    refine Filter.mem_of_superset (ho.mem_nhds ⟨(Φ p).1, ⟨hz', ht⟩, hv⟩) ?_
    rintro _ ⟨v, -, rfl⟩
    exact mem_range_self _
  -- points of the collar: a chart of the surface extends over the lines of the collar
  have hcol (s : S) (t : unitInterval) (ht : t ≠ 1) :
      range i ∪ f '' {x | x.2 ≠ 1} ∈ 𝓝 (f (s, t)) := by
    have : Nonempty S := ⟨s⟩
    obtain ⟨p, hp⟩ := (h0 (s, 0)).2 rfl
    have hpb : p ∈ (𝓡∂ 2).boundary P := (hb p).2 ⟨(s, 0), hp.symm⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : OpenPartialHomeomorph P (EuclideanHalfSpace 2), p ∈ Φ.source :=
      ⟨chartAt (EuclideanHalfSpace 2) p, mem_chart_source _ p⟩
    have hb1 : ∀ q ∈ (𝓡∂ 2).boundary P, ∃ s, f (s, 0) = i q := by
      intro q hq
      obtain ⟨⟨s', t'⟩, h⟩ := (hb q).1 hq
      obtain rfl : t' = 0 := (h0 (s', t')).1 ⟨q, h.symm⟩
      exact ⟨s', h⟩
    choose! σ hσ using hb1
    have hσ' : ContinuousOn (fun q => (σ q, (0 : unitInterval))) ((𝓡∂ 2).boundary P) :=
      hf.isInducing.continuousOn_iff.2 (hi.continuousOn.congr fun q hq => hσ q hq)
    have hσc : ContinuousOn σ ((𝓡∂ 2).boundary P) := hσ'.fst
    have hbd (v : EuclideanSpace ℝ (Fin 2)) (hv : c v ∈ Φ.target) (h : v 0 ≤ 0) :
        Φ.symm (c v) ∈ (𝓡∂ 2).boundary P := by
      have h1 : (Φ (Φ.symm (c v))).1 0 = 0 := by
        rw [Φ.right_inv hv, hcv, hadd, hmn v h, add_neg_cancel]
      exact (Brouwer.isBoundaryPoint_halfSpace_iff Φ (Φ.map_target hv)).2 h1
    have hlt (v : EuclideanSpace ℝ (Fin 2)) (h : -1 < v 0) : m v < 1 := by
      rw [hm]
      exact max_lt (by linarith) one_pos
    have hpr (v : EuclideanSpace ℝ (Fin 2)) (h : -1 < v 0) :
        (projIcc (0 : ℝ) 1 zero_le_one (m v) : ℝ) = m v :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨hm0 v, (hlt v h).le⟩)
    have hag (v : EuclideanSpace ℝ (Fin 2)) (hv : c v ∈ Φ.target) (h : v 0 = 0) :
        i (Φ.symm (c v)) = f (σ (Φ.symm (c v)), projIcc 0 1 zero_le_one (m v)) := by
      rw [hmp v h.ge, projIcc_left]
      exact (hσ _ (hbd v hv h.le)).symm
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | -1 < v 0} ∩ c ⁻¹' Φ.target
    have hU : IsOpen U := (isOpen_lt continuous_const hx).inter (Φ.open_target.preimage hc)
    have hq : ContinuousOn (fun v => Φ.symm (c v)) U :=
      Φ.continuousOn_symm.comp hc.continuousOn fun v hv => hv.2
    obtain ⟨G, hGc, hG1, hG2⟩ : ∃ G : EuclideanSpace ℝ (Fin 2) → N, ContinuousOn G U ∧
        (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ v 0 → G v = i (Φ.symm (c v))) ∧
        ∀ v ∈ U, v 0 ≤ 0 →
          G v = f (σ (Φ.symm (c v)), projIcc 0 1 zero_le_one (m v)) := by
      refine ⟨fun v => if 0 ≤ v 0 then i (Φ.symm (c v)) else
        f (σ (Φ.symm (c v)), projIcc 0 1 zero_le_one (m v)), ?_, fun v h => if_pos h,
        fun v hv h => ?_⟩
      · refine ContinuousOn.if ?_ ?_ ?_
        · rintro v ⟨hv, h⟩
          have h : 0 = v 0 := frontier_le_subset_eq continuous_const hx h
          exact hag v hv.2 h.symm
        · exact hi.comp_continuousOn (hq.mono inter_subset_left)
        · have hcl : closure {v : EuclideanSpace ℝ (Fin 2) | ¬0 ≤ v 0} ⊆ {v | v 0 ≤ 0} :=
            closure_minimal (fun v hv => show v 0 ≤ 0 from le_of_lt (not_le.1 hv))
              (isClosed_le hx continuous_const)
          exact hf.continuous.comp_continuousOn ((hσc.comp (hq.mono inter_subset_left)
            fun v hv => hbd v hv.1.2 (hcl hv.2)).prodMk
              (continuous_projIcc.comp hmc).continuousOn)
      · rcases h.lt_or_eq with h | h
        · exact if_neg (not_le.2 h)
        · exact (if_pos (show (0 : ℝ) ≤ v 0 from h.ge)).trans (hag v hv.2 h)
    have hΦi (v w : EuclideanSpace ℝ (Fin 2)) (hv : c v ∈ Φ.target) (hw : c w ∈ Φ.target)
        (h : Φ.symm (c v) = Φ.symm (c w)) : c v = c w := Φ.symm.injOn hv hw h
    have hGi : InjOn G U := by
      have hne (v w : EuclideanSpace ℝ (Fin 2)) (hw : w ∈ U) (h1 : 0 ≤ v 0) (h2 : w 0 < 0) :
          G w ≠ G v := fun h => by
        rw [hG1 v h1, hG2 w hw h2.le] at h
        have h3 := congrArg Subtype.val ((h0 _).1 ⟨_, h.symm⟩)
        have h4 : m w = 0 := (hpr w hw.1).symm.trans h3
        linarith [hmn w h2.le]
      intro v hv w hw h
      rcases le_or_gt 0 (v 0) with h1 | h1
      · rcases le_or_gt 0 (w 0) with h2 | h2
        · rw [hG1 v h1, hG1 w h2] at h
          exact hci v w (hΦi v w hv.2 hw.2 (hi' h)) ((hmp v h1).trans (hmp w h2).symm)
        · exact absurd h.symm (hne v w hw h1 h2)
      · rcases le_or_gt 0 (w 0) with h2 | h2
        · exact absurd h (hne w v hv h2 h1)
        · rw [hG2 v hv h1.le, hG2 w hw h2.le] at h
          have h3 := hf.injective h
          have h4 := congrArg (fun x : S × unitInterval => (x.2 : ℝ)) h3
          have h5 : m v = m w := (hpr v hv.1).symm.trans (h4.trans (hpr w hw.1))
          have h6 : σ (Φ.symm (c v)) = σ (Φ.symm (c w)) := congrArg Prod.fst h3
          have h7 : i (Φ.symm (c v)) = i (Φ.symm (c w)) := by
            rw [← hσ _ (hbd v hv.2 h1.le), ← hσ _ (hbd w hw.2 h2.le), h6]
          exact hci v w (hΦi v w hv.2 hw.2 (hi' h7)) h5
    refine Filter.mem_of_superset
      ((isOpen_image_of_injOn hN hU hGc hGi).mem_nhds ?_) ?_
    · have hz : (Φ p).1 0 = 0 := (Brouwer.isBoundaryPoint_halfSpace_iff Φ hΦ).1 hpb
      obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin 2), v = (Φ p).1 - (t : ℝ) • e := ⟨_, rfl⟩
      have hv0 : v 0 = -(t : ℝ) := by
        rw [hv]
        simp [he, hz]
      have hle : v 0 ≤ 0 := by
        rw [hv0]
        exact neg_nonpos.2 t.2.1
      have hmv : m v = t := by rw [hmn v hle, hv0, neg_neg]
      have hcp : c v = Φ p :=
        Subtype.ext ((hcv v).trans (by rw [hmv, hv, sub_add_cancel]))
      have ht1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 fun h => ht (Subtype.ext h)
      have hv1 : -1 < v 0 := by
        rw [hv0]
        exact neg_lt_neg ht1
      have hv2 : c v ∈ Φ.target := by
        rw [hcp]
        exact Φ.map_source hΦ
      have hvU : v ∈ U := ⟨hv1, hv2⟩
      have hσp : σ p = s := congrArg Prod.fst (hf.injective ((hσ p hpb).trans hp))
      refine ⟨v, hvU, ?_⟩
      rw [hG2 v hvU hle, hcp, Φ.left_inv hΦ, hσp, hmv]
      exact congrArg (fun t => f (s, t)) (projIcc_val zero_le_one t)
    · rintro _ ⟨v, hv, rfl⟩
      rcases le_or_gt 0 (v 0) with h | h
      · rw [hG1 v h]
        exact .inl (mem_range_self _)
      · rw [hG2 v hv h.le]
        refine .inr (mem_image_of_mem f fun h' => ?_)
        have h1 := congrArg Subtype.val h'
        have h2 : m v = 1 := (hpr v hv.1).symm.trans h1
        exact (hlt v hv.1).ne h2
  rw [isOpen_iff_mem_nhds]
  rintro _ (⟨p, rfl⟩ | ⟨⟨s, t⟩, ht, rfl⟩)
  · by_cases hp : p ∈ (𝓡∂ 2).boundary P
    · obtain ⟨⟨s, t⟩, h⟩ := (hb p).1 hp
      obtain rfl : t = 0 := (h0 (s, t)).1 ⟨p, h.symm⟩
      rw [← h]
      refine hcol s 0 fun h' => ?_
      have h1 := congrArg Subtype.val h'
      exact zero_ne_one' ℝ h1
    · exact Filter.mem_of_superset (hint p hp) subset_union_left
  · exact hcol s t ht

/-- An open embedding of a neighbourhood of a point makes a chart at the point. -/
private theorem exists_chart_of_isOpenEmbedding {M H : Type*} [TopologicalSpace M]
    [TopologicalSpace H] {x : M} {U : Set M} {f : U → H} (hf : IsOpenEmbedding f)
    (hU : U ∈ 𝓝 x) : ∃ Φ : OpenPartialHomeomorph M H, x ∈ Φ.source := by
  have hx : x ∈ interior U := mem_interior_iff_mem_nhds.2 hU
  have hs : interior U ⊆ U := interior_subset
  have : Nonempty ↥(interior U) := ⟨⟨x, hx⟩⟩
  have hi : IsOpenEmbedding (Subtype.val : ↥(interior U) → M) :=
    isOpen_interior.isOpenEmbedding_subtypeVal
  have hj : IsOpenEmbedding (Set.inclusion hs) := by
    refine ⟨IsEmbedding.inclusion hs, ?_⟩
    rw [range_inclusion]
    exact isOpen_interior.preimage continuous_subtype_val
  refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans ((hf.comp hj).toOpenPartialHomeomorph _), ?_⟩
  first
    | exact ⟨(hi.toOpenPartialHomeomorph _).map_source
        (show (⟨x, hx⟩ : ↥(interior U)) ∈ (hi.toOpenPartialHomeomorph _).source from trivial),
        trivial⟩
    | simp [hx]

/-- A space with a chart in the half-space at each point is a charted space. -/
private theorem nonempty_chartedSpace_of_exists_chart {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M]
    (hM : ∀ x : M, ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace n), x ∈ Φ.source) :
    Nonempty (ChartedSpace (EuclideanHalfSpace n) M) := by
  choose Φ hΦ using hM
  exact ⟨{
    atlas := univ
    chartAt := Φ
    mem_chart_source := hΦ
    chart_mem_atlas := fun _ => mem_univ _ }⟩

set_option maxHeartbeats 1000000 in
open TopManifold in
/-- A topological manifold has charts in the half-space. -/
private theorem nonempty_chartedSpace_of_isTopologicalManifold {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] (h : IsTopologicalManifold n M) :
    Nonempty (ChartedSpace (EuclideanHalfSpace n) M) := by
  first
    | cases h
      try cases_type* And
      assumption
    | refine nonempty_chartedSpace_of_exists_chart fun x => ?_
      cases h
      try cases_type* And
      first
        | rename_i F
          specialize F x
        | rename_i F _
          specialize F x
        | rename_i F _ _
          specialize F x
      first
        | exact F
        | obtain ⟨f, hf, y, rfl⟩ := F
          have : Nonempty (EuclideanHalfSpace n) := ⟨y⟩
          exact ⟨(hf.toOpenPartialHomeomorph f).symm, (hf.toOpenPartialHomeomorph f).map_source
            (show y ∈ (hf.toOpenPartialHomeomorph f).source from trivial)⟩
        | cases F
          try cases_type* And Exists Nonempty
          first
            | apply Exists.intro <;> assumption
            | exact exists_chart_of_isOpenEmbedding
                (IsOpenEmbedding.comp (IsOpen.isOpenEmbedding_subtypeVal (by assumption))
                  (Homeomorph.isOpenEmbedding (by assumption)))
                (by first | assumption | exact IsOpen.mem_nhds (by assumption) (by assumption))
            | exact exists_chart_of_isOpenEmbedding (Homeomorph.isOpenEmbedding (by assumption))
                (by first | assumption | exact IsOpen.mem_nhds (by assumption) (by assumption))
            | exact exists_chart_of_isOpenEmbedding (by assumption)
                (by first | assumption | exact IsOpen.mem_nhds (by assumption) (by assumption))
    | exact?
    | exact nonempty_chartedSpace_of_exists_chart fun x => by exact?
    | exact ⟨by exact?⟩

/-! ### Product ends -/

/-- A product region between two disjoint closed sets is compact, if the three together are
compact: every line of the region leaves fixed neighbourhoods of the two sets. -/
theorem isCompact_of_isProductRegion {M : Type*} [TopologicalSpace M] [NormalSpace M]
    {A B V : Set M} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hV : IsProductRegion V (A ∩ V) (B ∩ V)) (hc : IsCompact (A ∪ B ∪ V)) : IsCompact V := by
  obtain ⟨f, hf, h0, h1, hr⟩ := hV
  obtain ⟨U, W, hU, hW, hAU, hBW, hUW⟩ := normal_separation hA hB hAB
  have hK : IsCompact (f ⁻¹' ((A ∪ B ∪ V) \ (U ∪ W))) := by
    refine hf.isInducing.isCompact_preimage' (hc.diff (hU.union hW)) fun x hx => ?_
    rw [hr]
    exact hx.1.resolve_left fun h => hx.2 (h.imp (@hAU x) (@hBW x))
  have : CompactSpace ↥(A ∩ V) := by
    refine ⟨(hK.image continuous_fst).of_isClosed_subset isClosed_univ fun s _ => ?_⟩
    by_contra hs
    have hsub : range (fun t => f (s, t)) ⊆ U ∪ W := by
      rintro _ ⟨t, rfl⟩
      by_contra ht
      exact hs ⟨(s, t), ⟨.inr (hr.subset (mem_range_self _)), ht⟩, rfl⟩
    have hconn : IsPreconnected (range fun t => f (s, t)) :=
      isPreconnected_range (hf.continuous.comp (by fun_prop))
    have hs1 : f (s, 1) ∈ B ∩ V := h1.subset (mem_range_self s)
    rcases hconn.subset_or_subset hU hW hUW hsub with h | h
    · exact hUW.notMem_of_mem_left (h ⟨1, rfl⟩) (hBW hs1.1)
    · exact hUW.notMem_of_mem_left (hAU s.2.1) (h0 s ▸ h ⟨0, rfl⟩)
  exact hr ▸ isCompact_range hf.continuous

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 3) X] [T2Space X]
  {A B : Set X}

open TopManifold in
/-- If a surface `B` and a collar that begins at its boundary fill the boundary of a 3-manifold
together with a set `A`, which meets the collar in its other end, then `A` is closed. -/
private theorem isClosed_of_collar [CompactSpace X] {S : Type*} [TopologicalSpace S]
    {f : S × unitInterval → X} (hf : IsEmbedding f)
    (hW : A ∪ B ∪ range f = (𝓡∂ 3).boundary X) (hAB : Disjoint A B)
    (hA : ∀ x, f x ∈ A ↔ x.2 = 1) (hB : ∀ x, f x ∈ B ↔ x.2 = 0)
    (hm : IsTopologicalManifold 2 B)
    (hb : B ∩ range f = (↑) '' TopManifold.boundary 2 B) : IsClosed A := by
  obtain ⟨_⟩ := nonempty_chartedSpace_of_isTopologicalManifold hm
  have he : TopManifold.boundary 2 B = (𝓡∂ 2).boundary B := by
    rw [TopManifold.boundary_eq_modelBoundary] <;> rfl
  have hb' (b : B) : b ∈ (𝓡∂ 2).boundary B ↔ (b : X) ∈ range f := by
    rw [← he]
    refine ⟨fun h => (hb.superset (mem_image_of_mem _ h)).2, fun h => ?_⟩
    obtain ⟨b', h', hbb⟩ := hb.subset ⟨b.2, h⟩
    exact (Subtype.ext hbb : b' = b) ▸ h'
  have hfW (x) : f x ∈ (𝓡∂ 3).boundary X := hW.subset (.inr (mem_range_self x))
  have hBW : B ⊆ (𝓡∂ 3).boundary X := fun x h => hW.subset (.inl (.inr h))
  have hr (y : (𝓡∂ 3).boundary X) : y ∈ range (inclusion hBW) ↔ (y : X) ∈ B :=
    ⟨by rintro ⟨b, rfl⟩; exact b.2, fun h => ⟨⟨y, h⟩, rfl⟩⟩
  have ho : IsOpen (range (inclusion hBW) ∪
      Set.codRestrict f ((𝓡∂ 3).boundary X) hfW '' {x | x.2 ≠ 1}) := by
    refine isOpen_range_union_collar exists_chart_boundary (continuous_inclusion hBW)
      (inclusion_injective hBW) (hf.codRestrict _ hfW) (fun x => (hr _).trans (hB x))
      fun p => (hb' p).trans (Iff.symm (exists_congr fun _ => Subtype.ext_iff))
  obtain ⟨O, hO, hO'⟩ := IsInducing.subtypeVal.isOpen_iff.1 ho
  have hOx (x : X) (h : x ∈ (𝓡∂ 3).boundary X) :
      x ∈ O ↔ (⟨x, h⟩ : (𝓡∂ 3).boundary X) ∈ range (inclusion hBW) ∪
        Set.codRestrict f ((𝓡∂ 3).boundary X) hfW '' {x | x.2 ≠ 1} :=
    Set.ext_iff.1 hO' ⟨x, h⟩
  have hAO : A = (𝓡∂ 3).boundary X ∩ Oᶜ := by
    ext x
    constructor
    · intro hx
      have hxW : x ∈ (𝓡∂ 3).boundary X := hW.subset (.inl (.inl hx))
      refine ⟨hxW, fun h => ?_⟩
      rcases (hOx x hxW).1 h with h | ⟨y, hy, h⟩
      · exact hAB.notMem_of_mem_left hx ((hr _).1 h)
      · have h1 := congrArg Subtype.val h
        have h2 : f y = x := h1
        exact hy ((hA y).1 (by rwa [h2]))
    · rintro ⟨hxW, hxO⟩
      rcases hW.superset hxW with (h | h) | ⟨y, rfl⟩
      · exact h
      · exact absurd ((hOx x hxW).2 (.inl ((hr _).2 h))) hxO
      · by_contra hx
        exact hxO ((hOx _ hxW).2 (.inr ⟨y, fun h => hx ((hA y).2 h), rfl⟩))
  rw [hAO]
  exact (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).inter hO.isClosed_compl

/-- Official product ends have a side between them, which starts at the inclusion of its end. -/
theorem exists_isSide (h : HasProductEnds 2 A B) :
    ∃ (S : Set X) (f : S × unitInterval → X),
      IsSide ((𝓡∂ 3).boundary X) A B f ∧ ∀ s : S, f (s, 0) = s := by
  have := h.compactSpace
  obtain ⟨V, hV, hbd, hAV, hBV⟩ := h.exists_region
  have hAB : Disjoint A B := by
    obtain ⟨f, hf, hf0, hf1, -⟩ := hV
    refine disjoint_left.2 fun x hxA hxB => ?_
    obtain ⟨s, hs⟩ := hf1.superset (hBV.subset ⟨hxB, .inr hxA⟩)
    have hs' : f (s, 1) = x := hs
    have h1 := hf.injective (hs'.trans (hf0 ⟨x, hAV.subset ⟨hxA, .inr hxB⟩⟩).symm)
    have h2 := congrArg Prod.snd h1
    have h3 := congrArg Subtype.val h2
    exact zero_ne_one' ℝ h3.symm
  rw [inter_union_distrib_left, hAB.inter_eq, union_empty] at hAV
  rw [inter_union_distrib_left, hAB.symm.inter_eq, union_empty] at hBV
  rw [← hAV, ← hBV] at hV
  have he : TopManifold.boundary 3 X = (𝓡∂ 3).boundary X := by
    rw [TopManifold.boundary_eq_modelBoundary] <;> rfl
  replace hbd : A ∪ B ∪ V = (𝓡∂ 3).boundary X :=
    (union_right_comm A B V).trans (hbd.trans he)
  obtain ⟨f, hf, hf0, hf1, hr⟩ := id hV
  have h0 (x) : f x ∈ A ↔ x.2 = 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (congrArg Prod.snd (hf.injective (hf0 ⟨f x, h, hr.subset (mem_range_self x)⟩))).symm
    · rw [show x = (x.1, 0) from Prod.ext rfl h, hf0]
      exact x.1.2.1
  have h1 (x) : f x ∈ B ↔ x.2 = 1 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨s, hs⟩ := hf1.superset ⟨h, hr.subset (mem_range_self x)⟩
      exact (congrArg Prod.snd (hf.injective hs)).symm
    · rw [show x = (x.1, 1) from Prod.ext rfl h]
      exact (hf1.subset (mem_range_self x.1)).1
  have hB : IsClosed B := isClosed_of_collar hf (by rw [hr, union_comm B A, hbd]) hAB.symm h1 h0
    h.isManifold_left (by rw [hr, hAV])
  have hA : IsClosed A := isClosed_of_collar
    (hf.comp ((Homeomorph.refl _).prodCongr unitInterval.symmHomeomorph).isEmbedding)
    (by rw [(Homeomorph.surjective _).range_comp, hr, hbd]) hAB
    (fun _ => (h0 _).trans unitInterval.symm_eq_zero)
    (fun _ => (h1 _).trans unitInterval.symm_eq_one) h.isManifold_right
    (by rw [(Homeomorph.surjective _).range_comp, hr, hBV])
  have hc := (isCompact_of_isProductRegion hA hB hAB hV <| by
    rw [hbd]; exact (Brouwer.isClosed_manifoldBoundary (𝓡∂ 3)).isCompact).isClosed
  exact ⟨A ∩ V, f, ⟨hA, hB, hAB, hf, by rwa [hr], by rw [hr, hbd], h0, h1⟩, hf0⟩

/-- **Product ends are surfaces.** The official product ends of a 3-manifold have charts in the half
plane. -/
theorem nonempty_chartedSpace (h : HasProductEnds 2 A B) :
    Nonempty (ChartedSpace (EuclideanHalfSpace 2) A) ∧
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) B) := by
  have key {C D S : Set X} {f : S × unitInterval → X} (h : IsSide ((𝓡∂ 3).boundary X) C D f) :
      Nonempty (ChartedSpace (EuclideanHalfSpace 2) C) := by
    choose Φ hΦ _ using h.exists_chart
    exact ⟨{
      atlas := univ
      chartAt := Φ
      mem_chart_source := hΦ
      chart_mem_atlas := fun _ => mem_univ _ }⟩
  obtain ⟨S, f, hf, -⟩ := exists_isSide h
  exact ⟨key hf, key hf.symm⟩

end Published3.Links.ProductEndData

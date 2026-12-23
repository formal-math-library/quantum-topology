/-
Tools for the chain of star moves at a marked corner of a sweep.
-/
import Canon.Lemmas.MarkedSurface.DiskTangle.CornerChart
import Canon.Lemmas.MarkedSurface.DiskTangle.Outermost
import Canon.Lemmas.MarkedSurface.DiskTangle.LoopCrossed
import Canon.Lemmas.MarkedSurface.Parallel.RectangleParam
import Canon.Lemmas.MarkedSurface.Numbering.Flip
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs

/-!
# Tools for the chain at a marked corner

* `Jordan.IsArc.isArc_diff_union`: the rest of an arc after an initial piece.
* `MarkedSurface.IsDisk.eq_of_circle_eq`, `MarkedSurface.IsDisk.exists_isDisk_of_subdisk`: a
  disc in a disc, bounded by an arc of the boundary circle and a crosscut, is cut off, and the
  rest is a disc.
* `MarkedSurface.IsCornerChart.planarAt`, `crossesAt`: charts of the space from a corner chart.
* `MarkedSurface.IsCornerChart.isDisk_image_triangle`, `isArc_image_slopeSeg`,
  `isArc_image_bend`: the triangle between two rays of the cone and its sides.
* `MarkedSurface.IsCornerChart.crossesAt_of_picture`, `planarAt_of_mem_triangle`: the local
  shape of the diagram after one step of the chain.
* `MarkedSurface.IsCornerState`: a state of the chain.
-/

open Set Topology Complex

namespace Jordan

variable {X : Type*} [TopologicalSpace X]

/-- If an arc `τ` from the first end `p` of an arc `A` to a point `c` other than the second end
lies in `A`, then the rest of `A`, together with `c`, is an arc from `c` to the second end. -/
theorem IsArc.isArc_diff_union [T2Space X] {A τ : Set X} {p q c : X} (hA : IsArc A p q)
    (hτ : IsArc τ p c) (hτA : τ ⊆ A) (hcq : c ≠ q) : IsArc (A \ τ ∪ {c}) c q := by
  obtain ⟨β, hβ, hβi, rfl, rfl, rfl⟩ := hA
  obtain ⟨ℓ, hℓ, hℓi, rfl, h0, rfl⟩ := hτ
  obtain ⟨s, hs, hsc, himg⟩ := exists_image_eq_image_Icc hβ hβi hℓ hℓi hτA h0
  have hs1 : s < 1 := lt_of_le_of_ne hs.2 fun h => hcq (by rw [← hsc, h])
  have hsub : Icc s 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hs.1.le le_rfl
  have key : β '' Icc 0 1 \ ℓ '' Icc 0 1 ∪ {ℓ 1} = β '' Icc s 1 := by
    rw [himg, ← hsc]
    ext x
    constructor
    · rintro (⟨⟨t, ht, rfl⟩, hx⟩ | rfl)
      · have hst : s < t := by
          by_contra hlt
          exact hx ⟨t, ⟨ht.1, not_lt.1 hlt⟩, rfl⟩
        exact ⟨t, ⟨hst.le, ht.2⟩, rfl⟩
      · exact ⟨s, ⟨le_rfl, hs.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      rcases ht.1.eq_or_lt with h | h
      · exact Or.inr (by rw [h]; rfl)
      · refine Or.inl ⟨⟨t, hsub ht, rfl⟩, ?_⟩
        rintro ⟨t', ht', h'⟩
        have := hβi ⟨ht'.1, ht'.2.trans hs.2⟩ (hsub ht) h'
        linarith [ht'.2]
  rw [key, ← hsc]
  exact IsArc.of_Icc hs1 (hβ.mono hsub) (hβi.mono hsub)

end Jordan

namespace MarkedSurface

open CornerChain

variable {S : Type*} [TopologicalSpace S]

/-- Two closed discs with open interiors and the same boundary circle, one of which meets the
interior of the other, are equal. -/
theorem IsDisk.eq_of_circle_eq [T2Space S] {D T J : Set S} (hD : IsDisk D J)
    (hDo : IsOpen (D \ J)) (hT : IsDisk T J) (hTo : IsOpen (T \ J))
    (hne : (T \ J ∩ D).Nonempty) : D = T := by
  obtain ⟨x, hxT, hxD⟩ := hne
  have hDc : IsOpen Dᶜ := hD.isClosed_disc.isOpen_compl
  have hTc : IsOpen Tᶜ := hT.isClosed_disc.isOpen_compl
  have h1 : T \ J ⊆ D \ J := by
    refine (isPreconnected_isDisk_diff hT).subset_left_of_subset_union hDo hDc
      (disjoint_left.2 fun y hy hy' => hy' hy.1) (fun y hy => ?_) ⟨x, hxT, hxD, hxT.2⟩
    by_cases hyD : y ∈ D
    · exact Or.inl ⟨hyD, hy.2⟩
    · exact Or.inr hyD
  have h2 : D \ J ⊆ T \ J := by
    refine (isPreconnected_isDisk_diff hD).subset_left_of_subset_union hTo hTc
      (disjoint_left.2 fun y hy hy' => hy' hy.1) (fun y hy => ?_) ⟨x, ⟨hxD, hxT.2⟩, hxT⟩
    by_cases hyT : y ∈ T
    · exact Or.inl ⟨hyT, hy.2⟩
    · exact Or.inr hyT
  ext y
  by_cases hyJ : y ∈ J
  · exact ⟨fun _ => hT.circle_subset_disc hyJ, fun _ => hD.circle_subset_disc hyJ⟩
  · exact ⟨fun hy => (h2 ⟨hy, hyJ⟩).1, fun hy => (h1 ⟨hy, hyJ⟩).1⟩

/-- **Cutting a disc off a disc.**  Let `T` be a closed disc in the closed disc `B` with open
interior, bounded by an arc `τ` of the boundary circle `Γ` of `B` and an arc `τ'` with the same
end points that meets `Γ` only in these.  Then the rest of `B` is a closed disc with open
interior, bounded by `τ'` and the rest of `Γ`, and it meets `T` exactly in `τ'`. -/
theorem IsDisk.exists_isDisk_of_subdisk [T2Space S] {B Γ T τ τ' : Set S} {a c : S}
    (hB : IsDisk B Γ) (hBo : IsOpen (B \ Γ)) (hT : IsDisk T (τ ∪ τ')) (hTB : T ⊆ B)
    (hτ : Jordan.IsArc τ a c) (hτ' : Jordan.IsArc τ' a c) (hττ' : τ ∩ τ' = {a, c})
    (hτΓ : τ ⊆ Γ) (hτ'Γ : τ' ∩ Γ = {a, c}) :
    ∃ B' : Set S, IsDisk B' (Γ \ τ ∪ τ') ∧ IsOpen (B' \ (Γ \ τ ∪ τ')) ∧ T ∪ B' = B ∧
      T ∩ B' = τ' := by
  have hτ'T : τ' ⊆ T := fun x hx => hT.circle_subset_disc (Or.inr hx)
  have hTo : IsOpen (T \ (τ ∪ τ')) := (hB.isOpen_diff_of_subset hBo hT hTB).2
  obtain ⟨Γ₁, Γ₂, E₁, E₂, hΓ₁, hΓ₂, hΓ, hΓ12, hE₁, hE₂, hE, hE12, hE₁o, hE₂o⟩ :=
    hB.exists_isDisk_of_crosscut hBo hτ' (hτ'T.trans hTB) hτ'Γ
  have key : ∀ Γ₁ Γ₂ E₁ E₂ : Set S, Jordan.IsArc Γ₂ a c → Γ₁ ∪ Γ₂ = Γ → Γ₁ ∩ Γ₂ = {a, c} →
      IsDisk E₁ (τ' ∪ Γ₁) → IsDisk E₂ (τ' ∪ Γ₂) → E₁ ∪ E₂ = B → E₁ ∩ E₂ = τ' →
      IsOpen (E₁ \ (τ' ∪ Γ₁)) → IsOpen (E₂ \ (τ' ∪ Γ₂)) → τ = Γ₁ →
      ∃ B' : Set S, IsDisk B' (Γ \ τ ∪ τ') ∧ IsOpen (B' \ (Γ \ τ ∪ τ')) ∧ T ∪ B' = B ∧
        T ∩ B' = τ' := by
    intro Γ₁ Γ₂ E₁ E₂ hΓ₂ hΓ hΓ12 hE₁ hE₂ hE hE12 hE₁o hE₂o hτ1
    subst hτ1
    rw [union_comm τ' τ] at hE₁ hE₁o
    have hE₁T : E₁ = T := by
      refine hE₁.eq_of_circle_eq hE₁o hT hTo ?_
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      have h1 : T \ (τ ∪ τ') ⊆ E₂ := by
        intro x hx
        have hxB : x ∈ E₁ ∪ E₂ := hE ▸ hTB hx.1
        rcases hxB with h | h
        · exact absurd (show x ∈ T \ (τ ∪ τ') ∩ E₁ from ⟨hx, h⟩) (by rw [hne]; exact id)
        · exact h
      have h2 : τ ⊆ E₂ := fun x hx =>
        closure_minimal h1 hE₂.isClosed_disc (hT.circle_subset_closure_diff (Or.inl hx))
      obtain ⟨x, hx, hxa, hxc⟩ := hτ.exists_mem_ne
      have h3 : x ∈ E₁ ∩ E₂ := ⟨hE₁.circle_subset_disc (Or.inl hx), h2 hx⟩
      rw [hE12] at h3
      have h4 : x ∈ τ ∩ τ' := ⟨hx, h3⟩
      rw [hττ'] at h4
      rcases h4 with h | h
      · exact hxa h
      · exact hxc h
    have hΓ₂eq : τ' ∪ Γ₂ = Γ \ τ ∪ τ' := by
      ext x
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · by_cases hxτ : x ∈ τ
          · have h5 : x ∈ τ ∩ Γ₂ := ⟨hxτ, h⟩
            rw [hΓ12] at h5
            rcases h5 with rfl | rfl
            · exact Or.inr hτ'.left_mem
            · exact Or.inr hτ'.right_mem
          · exact Or.inl ⟨hΓ ▸ Or.inr h, hxτ⟩
      · rintro (⟨h, hxτ⟩ | h)
        · rw [← hΓ] at h
          exact Or.inr (h.resolve_left hxτ)
        · exact Or.inl h
    rw [hΓ₂eq] at hE₂ hE₂o
    exact ⟨E₂, hE₂, hE₂o, by rw [← hE₁T, hE], by rw [← hE₁T, hE12]⟩
  rcases Jordan.IsArc.eq_or_eq_of_subset_union hΓ₁ hΓ₂ hΓ12 hτ (hΓ ▸ hτΓ) with h | h
  · exact key Γ₁ Γ₂ E₁ E₂ hΓ₂ hΓ hΓ12 hE₁ hE₂ hE hE12 hE₁o hE₂o h
  · exact key Γ₂ Γ₁ E₂ E₁ hΓ₁ (by rw [union_comm, hΓ]) (by rw [inter_comm, hΓ12]) hE₂ hE₁
      (by rw [union_comm, hE]) (by rw [inter_comm, hE12]) hE₂o hE₁o h

namespace IsCornerChart

variable {B K₀ α β : Set S} {a : S} {dirs : Finset ℂ} {W : Set S} {f : S → ℂ} {g : ℂ → S}
  {s₀ : ℝ}

/-- A chart of the space from a corner chart: the part over an open subset `V` of the plane in
the open upper half-plane, followed by a homeomorphism `φ` of the plane. -/
theorem exists_chart (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {V : Set ℂ} (hV : IsOpen V)
    (φ : ℂ ≃ₜ ℂ) :
    ∃ e : OpenPartialHomeomorph S ℂ, e.source = {x | x ∈ W ∧ 0 < (f x).im ∧ f x ∈ V} ∧
      ∀ x ∈ e.source, e x = φ (f x) := by
  obtain ⟨e₀, he₀s, he₀⟩ := hC.chart
  refine ⟨(e₀.trans (OpenPartialHomeomorph.ofSet V hV)).transHomeomorph φ, ?_, ?_⟩
  · ext x
    simp only [OpenPartialHomeomorph.transHomeomorph_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.ofSet_source, mem_inter_iff, mem_preimage, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hxV⟩
      have hx' := hx
      rw [he₀s] at hx'
      rw [he₀ x hx] at hxV
      exact ⟨hx'.1, hx'.2, hxV⟩
    · rintro ⟨hxW, hx0, hxV⟩
      have hx : x ∈ e₀.source := by
        rw [he₀s]
        exact ⟨hxW, hx0⟩
      rw [he₀ x hx]
      exact ⟨hx, hxV⟩
  · intro x hx
    have hx' : x ∈ e₀.source := by
      simp only [OpenPartialHomeomorph.transHomeomorph_source,
        OpenPartialHomeomorph.trans_source] at hx
      exact hx.1
    change φ (e₀ x) = φ (f x)
    rw [he₀ x hx']

/-- A set which over an open subset `V` of the plane in the open upper half-plane is carried by
the corner chart, followed by a homeomorphism `φ` of the plane, to the set `A`, looks like `A`
in a planar chart at a point that goes to the origin. -/
theorem planarAt (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {V : Set ℂ} (hV : IsOpen V)
    (φ : ℂ ≃ₜ ℂ) {p : S} (hp : p ∈ W) (hp0 : 0 < (f p).im) (hpV : f p ∈ V) (hφ : φ (f p) = 0)
    {K : Set S} {A : Set ℂ}
    (h : ∀ x ∈ W, 0 < (f x).im → f x ∈ V → (x ∈ K ↔ φ (f x) ∈ A)) : PlanarAt K p A := by
  obtain ⟨e, hes, he⟩ := hC.exists_chart hV φ
  have hpe : p ∈ e.source := by
    rw [hes]
    exact ⟨hp, hp0, hpV⟩
  refine ⟨e, hpe, by rw [he p hpe, hφ], (image_inter_source_eq_iff e).2 fun x hx => ?_⟩
  rw [he x hx]
  rw [hes] at hx
  exact h x hx.1 hx.2.1 hx.2.2

/-- Two sets which over an open subset `V` of the plane in the open upper half-plane are carried
by the corner chart, followed by a homeomorphism `φ` of the plane, to the two axes, cross at a
point that goes to the origin. -/
theorem crossesAt (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {V : Set ℂ} (hV : IsOpen V)
    (φ : ℂ ≃ₜ ℂ) {p : S} (hp : p ∈ W) (hp0 : 0 < (f p).im) (hpV : f p ∈ V) (hφ : φ (f p) = 0)
    {K L : Set S} (hK : ∀ x ∈ W, 0 < (f x).im → f x ∈ V → (x ∈ K ↔ (φ (f x)).im = 0))
    (hL : ∀ x ∈ W, 0 < (f x).im → f x ∈ V → (x ∈ L ↔ (φ (f x)).re = 0)) : CrossesAt K L p := by
  obtain ⟨e, hes, he⟩ := hC.exists_chart hV φ
  have hpe : p ∈ e.source := by
    rw [hes]
    exact ⟨hp, hp0, hpV⟩
  refine ⟨e, hpe, by rw [he p hpe, hφ], (image_inter_source_eq_iff e).2 fun x hx => ?_,
    (image_inter_source_eq_iff e).2 fun x hx => ?_⟩
  · rw [he x hx]
    rw [hes] at hx
    exact hK x hx.1 hx.2.1 hx.2.2
  · rw [he x hx]
    rw [hes] at hx
    exact hL x hx.1 hx.2.1 hx.2.2

/-- The image of the triangle between two rays of the cone is a closed disc. -/
theorem isDisk_image_triangle [T2Space S] (hC : IsCornerChart B K₀ α β a dirs W f g s₀)
    {ξ ξ' s : ℝ} (h1 : -1 ≤ ξ') (h2 : ξ' < ξ) (h3 : ξ ≤ 1) (hs : 0 < s) (hss : s ≤ s₀) :
    IsDisk (g '' triangle ξ ξ' s) (g '' slopeSeg ξ s ∪ g '' (slopeSeg ξ' s ∪ top ξ ξ' s)) := by
  have hsub := triangle_subset_cone h1 h2 h3 hss
  have h := (isDisk_triangle hs h2).image_of_injOn (hC.continuousOn_symm.mono hsub)
    (hC.injOn_symm.mono hsub)
  rwa [image_union] at h

/-- The image of an initial piece of a ray of the cone is an arc from the corner. -/
theorem isArc_image_slopeSeg (hC : IsCornerChart B K₀ α β a dirs W f g s₀) {x s : ℝ}
    (h1 : -1 ≤ x) (h2 : x ≤ 1) (hs : 0 < s) (hss : s ≤ s₀) :
    Jordan.IsArc (g '' slopeSeg x s) a (g ⟨x * s, s⟩) := by
  have hsub : slopeSeg x s ⊆ cone s₀ := by
    rintro z ⟨h3, h4, h5⟩
    exact ⟨abs_le.2 ⟨by rw [h5]; nlinarith, by rw [h5]; nlinarith⟩, h4.trans hss⟩
  have h := (isArc_slopeSeg x hs).image (hC.continuousOn_symm.mono hsub)
    (hC.injOn_symm.mono hsub)
  rwa [hC.symm_zero] at h

/-- The image of the broken line along two sides of the triangle is an arc from the corner. -/
theorem isArc_image_bend (hC : IsCornerChart B K₀ α β a dirs W f g s₀)
    {ξ ξ' s : ℝ} (h1 : -1 ≤ ξ') (h2 : ξ' < ξ) (h3 : ξ ≤ 1) (hs : 0 < s) (hss : s ≤ s₀) :
    Jordan.IsArc (g '' (slopeSeg ξ' s ∪ top ξ ξ' s)) a (g ⟨ξ * s, s⟩) := by
  have hsub : slopeSeg ξ' s ∪ top ξ ξ' s ⊆ cone s₀ :=
    (union_subset (slopeSeg_subset_triangle le_rfl h2.le) top_subset_triangle).trans
      (triangle_subset_cone h1 h2 h3 hss)
  have h := (isArc_bend hs h2).image (hC.continuousOn_symm.mono hsub)
    (hC.injOn_symm.mono hsub)
  rwa [hC.symm_zero] at h

end IsCornerChart

namespace IsCornerChart

variable {B K₀ α β : Set S} {a : S} {dirs : Finset ℂ} {W : Set S} {f : S → ℂ} {g : ℂ → S}
  {s₀ : ℝ}

/-- At the point where the ray of slope `x₁` meets the horizontal segment at the height `s'`,
two sets cross if off the closed set `crossAvoid` they are the ray and the horizontal line. -/
theorem crossesAt_of_picture (hC : IsCornerChart B K₀ α β a dirs W f g s₀)
    {ξ ξ' x₁ s s' : ℝ} (h1 : x₁ < ξ) (h2 : ξ' < x₁) (h3 : -1 < ξ') (h4 : ξ ≤ 1)
    (hs' : 0 < s') (hs's : s' < s) (hss₀ : s ≤ s₀) {K L : Set S}
    (hK : ∀ x ∈ W, 0 < (f x).im → (f x).im < s →
      f x ∉ crossAvoid (slopes dirs) ξ ξ' x₁ s' → (x ∈ K ↔ (f x).re = x₁ * (f x).im))
    (hL : ∀ x ∈ W, 0 < (f x).im → (f x).im < s →
      f x ∉ crossAvoid (slopes dirs) ξ ξ' x₁ s' → (x ∈ L ↔ (f x).im = s')) :
    CrossesAt K L (g ⟨x₁ * s', s'⟩) := by
  have hy : (⟨x₁ * s', s'⟩ : ℂ) ∈ cone s₀ :=
    ⟨abs_le.2 ⟨by nlinarith, by nlinarith⟩, hs's.le.trans hss₀⟩
  have hfy : f (g ⟨x₁ * s', s'⟩) = ⟨x₁ * s', s'⟩ := hC.right_inv _ hy
  have hyC : (⟨x₁ * s', s'⟩ : ℂ) ∉ crossAvoid (slopes dirs) ξ ξ' x₁ s' :=
    notMem_crossAvoid _ h1 h2 h3 hs'
  refine hC.crossesAt (V := {z | z.im < s} ∩ (crossAvoid (slopes dirs) ξ ξ' x₁ s')ᶜ)
    ((isOpen_lt continuous_im continuous_const).inter (isClosed_crossAvoid _ _ _ _ _).isOpen_compl)
    (slopeChart ⟨x₁ * s', s'⟩ x₁) (hC.mapsTo_symm hy) (by rw [hfy]; exact hs')
    (by rw [hfy]; exact ⟨hs's, hyC⟩) (by rw [hfy]; exact slopeChart_self _ _) ?_ ?_
  · rintro x hx hx0 ⟨hxs, hxC⟩
    rw [hK x hx hx0 hxs hxC, slopeChart_im rfl, sub_eq_zero]
  · rintro x hx hx0 ⟨hxs, hxC⟩
    rw [hL x hx hx0 hxs hxC, slopeChart_re, sub_eq_zero]

/-- **The local shape of the new diagram in the triangle.**  Let a set `K'` be, below the height
`s` in the open upper half-plane of a corner chart, the rays of `K₀` together with the broken
line that goes up the ray of slope `ξ'` to the height `s'`, along the horizontal segment to the
ray of slope `ξ`, and on up this ray; and let the ray of slope `x₁` be the only ray of `K₀`
between the slopes `ξ'` and `ξ`.  Then at every point of the triangle other than the corner
`K'` is a line or a cross in a planar chart. -/
theorem planarAt_of_mem_triangle (hC : IsCornerChart B K₀ α β a dirs W f g s₀)
    {ξ ξ' x₁ s s' : ℝ} (hx₁ : x₁ ∈ slopes dirs) (h1 : x₁ < ξ) (h2 : ξ' < x₁) (h3 : -1 < ξ')
    (hξ : ξ ∉ slopes dirs) (hbetween : ∀ x ∈ slopes dirs, ξ' ≤ x → x ≤ ξ → x = x₁)
    (hs' : 0 < s') (hs's : s' < s) {K' : Set S}
    (hK' : ∀ x ∈ W, 0 < (f x).im → (f x).im < s → (x ∈ K' ↔ f x ∈ slopeStar (slopes dirs) ∨
      f x ∈ slopeSeg ξ' s' ∨ f x ∈ top ξ ξ' s' ∨ (f x ∈ slopeRay ξ ∧ s' ≤ (f x).im)))
    {p : S} (hp : p ∈ W) (hpK : p ∈ K') (hp0 : 0 < (f p).im) (hpT : f p ∈ triangle ξ ξ' s') :
    PlanarAt K' p {z | z.im = 0} ∨ PlanarAt K' p cross := by
  obtain ⟨hT1, hT2, hT3⟩ := hpT
  have hξ' : ξ' ∉ slopes dirs := fun h => h2.ne (hbetween ξ' h le_rfl (h2.trans h1).le)
  have hpic := (hK' p hp hp0 (hT1.trans_lt hs's)).1 hpK
  rcases hT1.lt_or_eq with hlt | heq
  · -- below the horizontal segment
    by_cases hstar : f p ∈ slopeStar (slopes dirs)
    · -- on the ray of slope `x₁`
      obtain ⟨-, x, hx, hre⟩ := hstar
      have hxx : x = x₁ := hbetween x hx (le_of_mul_le_mul_right (by rw [← hre]; exact hT2) hp0)
        (le_of_mul_le_mul_right (by rw [← hre]; exact hT3) hp0)
      rw [hxx] at hre
      refine Or.inl (hC.planarAt
        (V := {z | z.im < s'} ∩ (slopeStar ((slopes dirs).erase x₁) ∪ slopeRay ξ')ᶜ)
        ((isOpen_lt continuous_im continuous_const).inter
          ((isClosed_slopeStar _).union (isClosed_slopeRay _)).isOpen_compl)
        (slopeChart (f p) x₁) hp hp0 ⟨hlt, ?_⟩ (slopeChart_self _ _) ?_)
      · rintro (⟨-, x, hx, hre'⟩ | ⟨-, hre'⟩)
        · exact (Finset.mem_erase.1 hx).1 (mul_right_cancel₀ hp0.ne' (by rw [← hre', hre]))
        · exact h2.ne (mul_right_cancel₀ hp0.ne' (by rw [← hre', hre]))
      · rintro x hx hx0 ⟨hxs, hxC⟩
        have hxs' : (f x).im < s' := hxs
        rw [hK' x hx hx0 (hxs'.trans hs's)]
        simp only [mem_compl_iff, mem_union, not_or] at hxC
        change _ ↔ (slopeChart (f p) x₁ (f x)).im = 0
        rw [slopeChart_im hre, sub_eq_zero]
        constructor
        · rintro (⟨-, x', hx', hre'⟩ | ⟨-, -, hre'⟩ | ⟨him', -, -⟩ | ⟨-, him'⟩)
          · by_cases hxx' : x' = x₁
            · rwa [hxx'] at hre'
            · exact absurd ⟨hx0.le, x', Finset.mem_erase.2 ⟨hxx', hx'⟩, hre'⟩ hxC.1
          · exact absurd ⟨hx0.le, hre'⟩ hxC.2
          · exact absurd him' hxs'.ne
          · exact absurd hxs' (not_lt.2 him')
        · intro h
          exact Or.inl ⟨hx0.le, x₁, hx₁, h⟩
    · -- on the ray of slope `ξ'`
      have hre : (f p).re = ξ' * (f p).im := by
        rcases hpic with h | ⟨-, -, h⟩ | ⟨h, -, -⟩ | ⟨-, h⟩
        · exact absurd h hstar
        · exact h
        · exact absurd h hlt.ne
        · exact absurd hlt (not_lt.2 h)
      refine Or.inl (hC.planarAt (V := {z | z.im < s'} ∩ (slopeStar (slopes dirs))ᶜ)
        ((isOpen_lt continuous_im continuous_const).inter (isClosed_slopeStar _).isOpen_compl)
        (slopeChart (f p) ξ') hp hp0 ⟨hlt, hstar⟩ (slopeChart_self _ _) ?_)
      rintro x hx hx0 ⟨hxs, hxC⟩
      have hxs' : (f x).im < s' := hxs
      rw [hK' x hx hx0 (hxs'.trans hs's)]
      change _ ↔ (slopeChart (f p) ξ' (f x)).im = 0
      rw [slopeChart_im hre, sub_eq_zero]
      constructor
      · rintro (h | ⟨-, -, hre'⟩ | ⟨him', -, -⟩ | ⟨-, him'⟩)
        · exact absurd h hxC
        · exact hre'
        · exact absurd him' hxs'.ne
        · exact absurd hxs' (not_lt.2 him')
      · intro h
        exact Or.inr (Or.inl ⟨hx0.le, hxs'.le, h⟩)
  · -- on the horizontal segment
    rw [heq] at hT2 hT3
    by_cases hq : (f p).re = ξ' * s'
    · -- the first bend
      have hfp : f p = ⟨ξ' * s', s'⟩ := Complex.ext hq heq
      refine Or.inl (hC.planarAt
        (V := {z | z.im < s} ∩ (slopeStar (slopes dirs) ∪ slopeRay ξ ∪ farRight ξ s')ᶜ)
        ((isOpen_lt continuous_im continuous_const).inter
          (((isClosed_slopeStar _).union (isClosed_slopeRay _)).union
            (isClosed_farRight _ _)).isOpen_compl)
        (bendLeft ξ' s') hp hp0 ⟨heq.trans_lt hs's, ?_⟩
        (by rw [hfp]; exact bendLeft_self _ _) ?_)
      · rw [hfp]
        rintro ((⟨-, x, hx, hre⟩ | ⟨-, hre⟩) | ⟨-, hre⟩)
        · have : ξ' = x := mul_right_cancel₀ hs'.ne' hre
          exact hξ' (this ▸ hx)
        · exact (h2.trans h1).ne (mul_right_cancel₀ hs'.ne' hre)
        · have : ξ * s' ≤ ξ' * s' := hre
          nlinarith
      · rintro x hx hx0 ⟨hxs, hxC⟩
        have hxs' : (f x).im < s := hxs
        rw [hK' x hx hx0 hxs']
        simp only [mem_compl_iff, mem_union, not_or] at hxC
        change _ ↔ (bendLeft ξ' s' (f x)).im = 0
        rw [bendLeft_im_eq_zero_iff]
        constructor
        · rintro (h | ⟨-, h, hre⟩ | ⟨h, h', -⟩ | ⟨h, -⟩)
          · exact absurd h hxC.1.1
          · exact Or.inl ⟨h, hre⟩
          · exact Or.inr ⟨h, h'⟩
          · exact absurd h hxC.1.2
        · rintro (⟨h, hre⟩ | ⟨h, h'⟩)
          · exact Or.inr (Or.inl ⟨hx0.le, h, hre⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨h, h', (not_le.1 fun h'' => hxC.2 ⟨h, h''⟩).le⟩))
    · by_cases hc : (f p).re = ξ * s'
      · -- the second bend
        have hfp : f p = ⟨ξ * s', s'⟩ := Complex.ext hc heq
        refine Or.inl (hC.planarAt
          (V := {z | z.im < s} ∩ (slopeStar (slopes dirs) ∪ slopeRay ξ' ∪ farLeft ξ' s')ᶜ)
          ((isOpen_lt continuous_im continuous_const).inter
            (((isClosed_slopeStar _).union (isClosed_slopeRay _)).union
              (isClosed_farLeft _ _)).isOpen_compl)
          (bendRight ξ s') hp hp0 ⟨heq.trans_lt hs's, ?_⟩
          (by rw [hfp]; exact bendRight_self _ _) ?_)
        · rw [hfp]
          rintro ((⟨-, x, hx, hre⟩ | ⟨-, hre⟩) | ⟨-, hre⟩)
          · have : ξ = x := mul_right_cancel₀ hs'.ne' hre
            exact hξ (this ▸ hx)
          · exact (h2.trans h1).ne' (mul_right_cancel₀ hs'.ne' hre)
          · have : ξ * s' ≤ ξ' * s' := hre
            nlinarith
        · rintro x hx hx0 ⟨hxs, hxC⟩
          have hxs' : (f x).im < s := hxs
          rw [hK' x hx hx0 hxs']
          simp only [mem_compl_iff, mem_union, not_or] at hxC
          change _ ↔ (bendRight ξ s' (f x)).im = 0
          rw [bendRight_im_eq_zero_iff]
          constructor
          · rintro (h | ⟨h0, -, hre⟩ | ⟨h, -, h'⟩ | ⟨⟨-, hre⟩, h⟩)
            · exact absurd h hxC.1.1
            · exact absurd ⟨h0, hre⟩ hxC.1.2
            · exact Or.inl ⟨h, h'⟩
            · exact Or.inr ⟨h, hre⟩
          · rintro (⟨h, h'⟩ | ⟨h, hre⟩)
            · exact Or.inr (Or.inr (Or.inl ⟨h, (not_le.1 fun h'' => hxC.2 ⟨h, h''⟩).le, h'⟩))
            · exact Or.inr (Or.inr (Or.inr ⟨⟨hx0.le, hre⟩, h⟩))
      · by_cases hy : (f p).re = x₁ * s'
        · -- the crossing
          have hfp : f p = ⟨x₁ * s', s'⟩ := Complex.ext hy heq
          have hfpre : (f p).re = x₁ * (f p).im := by rw [hy, heq]
          refine Or.inr (hC.planarAt
            (V := {z | z.im < s} ∩ (crossAvoid (slopes dirs) ξ ξ' x₁ s')ᶜ)
            ((isOpen_lt continuous_im continuous_const).inter
              (isClosed_crossAvoid _ _ _ _ _).isOpen_compl)
            (slopeChart (f p) x₁) hp hp0 ⟨heq.trans_lt hs's, ?_⟩ (slopeChart_self _ _) ?_)
          · rw [hfp]
            exact notMem_crossAvoid _ h1 h2 h3 hs'
          · rintro x hx hx0 ⟨hxs, hxC⟩
            have hxs' : (f x).im < s := hxs
            obtain ⟨p1, p2, p3, -, p5⟩ := picture_of_notMem_crossAvoid hx₁ hxC hx0.le
            rw [hK' x hx hx0 hxs']
            change _ ↔ (slopeChart (f p) x₁ (f x)).re = 0 ∨ (slopeChart (f p) x₁ (f x)).im = 0
            rw [slopeChart_im hfpre, slopeChart_re, heq, sub_eq_zero, sub_eq_zero, p1, p5]
            constructor
            · rintro (h | ⟨h0, -, hre⟩ | h | ⟨h, -⟩)
              · exact Or.inr h
              · exact absurd ⟨h0, hre⟩ p3
              · exact Or.inl h
              · exact absurd h p2
            · rintro (h | h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inl h
        · -- an inner point of the horizontal segment off the rays
          have hq' : ξ' * s' < (f p).re := lt_of_le_of_ne hT2 (Ne.symm hq)
          have hc' : (f p).re < ξ * s' := lt_of_le_of_ne hT3 hc
          refine Or.inl (hC.planarAt
            (V := {z | z.im < s} ∩ (slopeStar (slopes dirs) ∪ slopeRay ξ ∪ slopeRay ξ' ∪
              farLeft ξ' s' ∪ farRight ξ s')ᶜ)
            ((isOpen_lt continuous_im continuous_const).inter
              (((((isClosed_slopeStar _).union (isClosed_slopeRay _)).union
                (isClosed_slopeRay _)).union (isClosed_farLeft _ _)).union
                  (isClosed_farRight _ _)).isOpen_compl)
            (levelChart (f p)) hp hp0 ⟨heq.trans_lt hs's, ?_⟩ (levelChart_self _) ?_)
          · rintro ((((⟨-, x, hx, hre⟩ | ⟨-, hre⟩) | ⟨-, hre⟩) | ⟨-, hre⟩) | ⟨-, hre⟩)
            · rw [heq] at hre
              have h5 : x = x₁ := hbetween x hx
                (le_of_mul_le_mul_right (by rw [← hre]; exact hT2) hs')
                (le_of_mul_le_mul_right (by rw [← hre]; exact hT3) hs')
              exact hy (by rw [hre, h5])
            · exact hc (by rw [hre, heq])
            · exact hq (by rw [hre, heq])
            · exact absurd hre (not_le.2 hq')
            · exact absurd hre (not_le.2 hc')
          · rintro x hx hx0 ⟨hxs, hxC⟩
            have hxs' : (f x).im < s := hxs
            rw [hK' x hx hx0 hxs']
            simp only [mem_compl_iff, mem_union, not_or] at hxC
            obtain ⟨⟨⟨⟨q1, q2⟩, q3⟩, q4⟩, q5⟩ := hxC
            change _ ↔ (levelChart (f p) (f x)).im = 0
            rw [levelChart_im, heq, sub_eq_zero]
            constructor
            · rintro (h | ⟨h0, -, hre⟩ | ⟨h, -, -⟩ | ⟨h, -⟩)
              · exact absurd h q1
              · exact absurd ⟨h0, hre⟩ q3
              · exact h
              · exact absurd h q2
            · intro h
              exact Or.inr (Or.inr (Or.inl ⟨h, (not_le.1 fun h'' => q4 ⟨h, h''⟩).le,
                (not_le.1 fun h'' => q5 ⟨h, h''⟩).le⟩))

end IsCornerChart

/-- A *state* of the chain of star moves at the corner `a` of the lens `B`, in a corner chart
`f` on `W` whose rays of `K₀` have the slopes `X`: a lens `B'` in `B` between an arc `α'` and
`β`, forming a sweep with the rest `K₀` of the diagram, such that below the height `s` the arc
`α'` is the ray of slope `ξ`, not a slope of `K₀`, and `B'` is the part of the cone to the left
of this ray. -/
structure IsCornerState (M B K₀ β : Set S) (a b : S) (X : Finset ℝ) (W : Set S) (f : S → ℂ)
    (s₀ : ℝ) (B' α' : Set S) (ξ s : ℝ) : Prop where
  /-- The lens and its two arcs form a sweep. -/
  sweep : IsSweep M B' K₀ α' β a b
  /-- The lens lies in the given lens. -/
  subset : B' ⊆ B
  /-- The slope of the arc is more than the slope of `β`. -/
  lt_slope : -1 < ξ
  /-- The slope of the arc is at most the slope of the first arc. -/
  slope_le : ξ ≤ 1
  /-- The arc is not along a ray of the rest of the diagram. -/
  notMem : ξ ∉ X
  /-- The height is positive. -/
  pos : 0 < s
  /-- The height is at most that of the chart. -/
  le : s ≤ s₀
  /-- Below the height `s` the arc is the ray of slope `ξ`. -/
  arc : ∀ x ∈ W, (f x).im < s → (x ∈ α' ↔ f x ∈ slopeRay ξ)
  /-- Below the height `s` the lens is the part of the cone to the left of this ray. -/
  lens : ∀ x ∈ W, (f x).im < s → (x ∈ B' ↔ -(f x).im ≤ (f x).re ∧ (f x).re ≤ ξ * (f x).im)

end MarkedSurface

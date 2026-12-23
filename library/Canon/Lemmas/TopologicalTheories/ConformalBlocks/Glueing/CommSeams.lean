/-
The seams of two glueings at disjoint pairs of points which are carried out in either order.
-/
import Canon.Lemmas.Bordism.GlueingHomeomorph

/-!
# The seams of two commuting glueings

A marked surface glued at `(p, q)` and then at the points over `(a, b)` and the same surface glued
at `(a, b)` and then at the points over `(p, q)` are compared through their common surface: the
last seam of the one order lies over the first seam of the other, and the two last seams are
disjoint.

## Main results

* `BordismB.MarkedSurface.Glueing.IsCommuting`: the hypotheses of the commutation of glueings.
* `BordismB.MarkedSurface.Glueing.IsCommuting.symm`: they are symmetric in the two orders.
* `BordismB.MarkedSurface.Glueing.IsCommuting.collapse_mem_seam`: where the last seam lies.
-/

open Filter
open scoped Manifold ContDiff Topology

namespace BordismB.MarkedSurface.Glueing

variable {S S' S₁ S₂ S₁₂ : MarkedSurface} {p q a b : S.points} {a₁ b₁ : S₁.points}
  {p₂ q₂ : S₂.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d : Module.RaySpace (TangentSpace (𝓡 2) (a : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : S₂.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : S₂.surface.carrier))}

/-- The glueing data of two orders of glueing at disjoint pairs of points, onto one surface with
one collapse onto `S` off the seams. -/
structure IsCommuting (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂)
    (G₂ : S.Glueing a b d S₂) (G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂) : Prop where
  /-- The first collapse sends `a₁` to `a`. -/
  collapse_a : G₁.collapse a₁ = a
  /-- The first collapse sends `b₁` to `b`. -/
  collapse_b : G₁.collapse b₁ = b
  /-- The collapse of the other order sends `p₂` to `p`. -/
  collapse_p : G₂.collapse p₂ = p
  /-- The collapse of the other order sends `q₂` to `q`. -/
  collapse_q : G₂.collapse q₂ = q
  /-- Off the seams the composites of the collapses agree. -/
  collapse_comp : ∀ y ∉ Set.range G₁₂.seam, G₁₂.collapse y ∉ Set.range G₁.seam →
    G₁.collapse (G₁₂.collapse y) = G₂.collapse (G₂₁.collapse y)

/-- A marked point over another one is not sent to either point of the glueing. -/
theorem ne_left_and_ne_right (G : S.Glueing p q c S') {y : S'.points} {x : S.points}
    (h : G.collapse y = x) : x ≠ p ∧ x ≠ q := by
  refine ⟨fun hx => ((G.mem_points_iff y).1 y.2).1 ?_, fun hx => G.collapse_ne_right y ?_⟩
  · exact (G.mem_range_seam_iff _).2 (h.trans (congrArg Subtype.val hx))
  · exact h.trans (congrArg Subtype.val hx)

/-- The seam has dense complement. -/
theorem dense_compl_range_seam (G : S.Glueing p q c S') : Dense (Set.range G.seam)ᶜ := by
  intro y
  by_cases hy : y ∈ Set.range G.seam
  swap
  · exact subset_closure hy
  obtain ⟨u, rfl⟩ := hy
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, -, -, -, -, hΨ, hΨ0, hPlaw, -⟩ := G.exists_polar
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
  have hu : u = Module.Ray.map A (planeRay θ) := by
    rw [hθ]
    exact ((Module.Ray.map A).apply_symm_apply u).symm
  rw [hu, ← hΨ0]
  have hlim : Tendsto (fun r : ℝ => Ψ (r, θ)) (𝓝[>] 0) (𝓝 (Ψ (0, θ))) := by
    have h1 : ContinuousAt Ψ (0, θ) := (hΨ θ).contMDiffAt.continuousAt
    have h2 : Tendsto (fun r : ℝ => (r, θ)) (𝓝[>] 0) (𝓝 (0, θ)) :=
      ((continuous_id.prodMk continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
    exact h1.tendsto.comp h2
  refine mem_closure_of_tendsto hlim ?_
  have hW := tendsto_inv_smul_extChartAt_sub (α := ℝ) (l := 𝓝[>] (0 : ℝ))
    (hP.contMDiffAt.mdifferentiableAt (by simp)) hP0 hA (f := fun r => P (polar r θ))
    (ρ := id) (ϑ := fun _ => θ) (θ₀ := θ) tendsto_id tendsto_const_nhds
    (Eventually.of_forall fun _ => rfl)
  have hne : (A (polar 1 θ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    fun h0 => A.map_ne_zero_iff.2 (polar_one_ne_zero θ) h0
  filter_upwards [hW.eventually_ne hne, self_mem_nhdsWithin,
    (eventually_lt_nhds hε).filter_mono nhdsWithin_le_nhds] with r hr hr0 hrε hmem
  rw [G.mem_range_seam_iff, hPlaw r θ hr0 hrε] at hmem
  exact hr (by rw [hmem, sub_self, smul_zero]; rfl)

/-- The collapse is open at each point off the seam. -/
theorem nhds_le_map_collapse (G : S.Glueing p q c S') {y : S'.surface.carrier}
    (hy : y ∉ Set.range G.seam) : 𝓝 (G.collapse y) ≤ map G.collapse (𝓝 y) := by
  obtain ⟨A, hA, -⟩ := G.preservesAt_collapse y hy
  have hbij : Function.Bijective (mfderiv (𝓡 2) (𝓡 2) G.collapse y) := by
    have hfun : ⇑(mfderiv (𝓡 2) (𝓡 2) G.collapse y) = ⇑A := funext fun v => (hA v).symm
    rw [hfun]
    exact A.bijective
  obtain ⟨g, hg1, hg2, hg3⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    (G.contMDiffAt_collapse hy) hbij
  have hgc : Tendsto g (𝓝 (G.collapse y)) (𝓝 y) := by
    have h := hg2.continuousAt.tendsto
    rwa [hg1] at h
  calc 𝓝 (G.collapse y) = map (G.collapse ∘ g) (𝓝 (G.collapse y)) :=
          Filter.map_id.symm.trans (Filter.map_congr hg3).symm
    _ = map G.collapse (map g (𝓝 (G.collapse y))) := Filter.map_map.symm
    _ ≤ map G.collapse (𝓝 y) := map_mono hgc

/-- Near a point of the seam, the points off the seam are sent near `p` or near `q`. -/
theorem tendsto_left_or_right (G : S.Glueing p q c S') {α : Type*} (l : Ultrafilter α)
    {y : α → S'.surface.carrier} {y₀ : S'.surface.carrier} (hy₀ : y₀ ∈ Set.range G.seam)
    (hy : Tendsto y l (𝓝 y₀)) (hoff : ∀ᶠ i in l, y i ∉ Set.range G.seam) :
    Tendsto (fun i => G.collapse (y i)) l (𝓝 (p : S.surface.carrier)) ∨
      Tendsto (fun i => G.collapse (y i)) l (𝓝 (q : S.surface.carrier)) := by
  obtain ⟨u, rfl⟩ := hy₀
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, -, -, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
  have hu : u = Module.Ray.map A (planeRay θ) := by
    rw [hθ]
    exact ((Module.Ray.map A).apply_symm_apply u).symm
  rw [hu, ← hΨ0] at hy
  obtain ⟨ϑ, hϑ, ⟨ρ, hρ, he⟩ | he | ⟨ρ, hρ, he⟩⟩ := G.polar_cases hε hΨ hΨ0 hPlaw hQlaw l hy
  · exact Or.inl (tendsto_of_eventually_eq_polar hP.continuous hP0 hρ hϑ he)
  · obtain ⟨i, hi, hi'⟩ := (hoff.and he).exists
    exact absurd ⟨_, hi'.symm⟩ hi
  · exact Or.inr (tendsto_of_eventually_eq_polar hQ.continuous hQ0 hρ hϑ.neg he)

namespace IsCommuting

variable {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂}

/-- A point on the last seam of the other order is on the last seam or over the first. -/
theorem mem_seam_or (h : IsCommuting G₁ G₁₂ G₂ G₂₁) {y : S₁₂.surface.carrier}
    (hy : y ∈ Set.range G₂₁.seam) :
    y ∈ Set.range G₁₂.seam ∨ G₁₂.collapse y ∈ Set.range G₁.seam := by
  by_contra hn
  rw [not_or] at hn
  have he := h.collapse_comp y hn.1 hn.2
  rw [(G₂₁.mem_range_seam_iff y).1 hy, h.collapse_p] at he
  exact hn.2 ((G₁.mem_range_seam_iff _).2 he)

/-- Points near which all composites are given by `collapse_comp`. -/
theorem dense_good (h : IsCommuting G₁ G₁₂ G₂ G₂₁) :
    Dense {y | y ∉ Set.range G₁₂.seam ∧ G₁₂.collapse y ∉ Set.range G₁.seam ∧
      y ∉ Set.range G₂₁.seam} := by
  have hsub : {y | y ∉ Set.range G₁₂.seam ∧ G₁₂.collapse y ∉ Set.range G₁.seam} ⊆
      {y | y ∉ Set.range G₁₂.seam ∧ G₁₂.collapse y ∉ Set.range G₁.seam ∧
        y ∉ Set.range G₂₁.seam} := fun y hy =>
    ⟨hy.1, hy.2, fun hy' => (h.mem_seam_or hy').elim hy.1 hy.2⟩
  refine Dense.mono hsub fun y₀ => mem_closure_iff.2 fun U hU hy₀ => ?_
  obtain ⟨y, hyU, hy⟩ := G₁₂.dense_compl_range_seam.inter_open_nonempty U hU ⟨y₀, hy₀⟩
  have hV : IsOpen (U ∩ (Set.range G₁₂.seam)ᶜ) := hU.inter G₁₂.isClosed_range_seam.isOpen_compl
  have hn : G₁₂.collapse '' (U ∩ (Set.range G₁₂.seam)ᶜ) ∈ 𝓝 (G₁₂.collapse y) :=
    G₁₂.nhds_le_map_collapse hy (image_mem_map (hV.mem_nhds ⟨hyU, hy⟩))
  obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 (G₁.dense_compl_range_seam _) _ hn
  obtain ⟨x, hx, rfl⟩ := hz
  exact ⟨x, hx.1, hx.2, hz'⟩

/-- An ultrafilter of such points at each point. -/
theorem exists_ultrafilter (h : IsCommuting G₁ G₁₂ G₂ G₂₁) (y₀ : S₁₂.surface.carrier) :
    ∃ l : Ultrafilter S₁₂.surface.carrier, Tendsto (fun y => y) l (𝓝 y₀) ∧
      ∀ᶠ y in l, y ∉ Set.range G₁₂.seam ∧ G₁₂.collapse y ∉ Set.range G₁.seam ∧
        y ∉ Set.range G₂₁.seam := by
  have := mem_closure_iff_nhdsWithin_neBot.1 (h.dense_good y₀)
  exact ⟨Ultrafilter.of _, le_trans (Ultrafilter.of_le _) nhdsWithin_le_nhds,
    Ultrafilter.of_le _ self_mem_nhdsWithin⟩

/-- The four points are distinct. -/
theorem points_ne (h : IsCommuting G₁ G₁₂ G₂ G₂₁) :
    (a : S.surface.carrier) ≠ p ∧ (a : S.surface.carrier) ≠ q ∧
      (b : S.surface.carrier) ≠ p ∧ (b : S.surface.carrier) ≠ q := by
  obtain ⟨h1, h2⟩ := G₁.ne_left_and_ne_right h.collapse_a
  obtain ⟨h3, h4⟩ := G₁.ne_left_and_ne_right h.collapse_b
  exact ⟨fun e => h1 (Subtype.ext e), fun e => h2 (Subtype.ext e), fun e => h3 (Subtype.ext e),
    fun e => h4 (Subtype.ext e)⟩

/-- The limits of the common collapse at a point of the last seam. -/
theorem tendsto_a_or_b (h : IsCommuting G₁ G₁₂ G₂ G₂₁) {y₀ : S₁₂.surface.carrier}
    (hy₀ : y₀ ∈ Set.range G₁₂.seam) (l : Ultrafilter S₁₂.surface.carrier)
    (hl : Tendsto (fun y => y) l (𝓝 y₀))
    (hgood : ∀ᶠ y in l, y ∉ Set.range G₁₂.seam ∧ G₁₂.collapse y ∉ Set.range G₁.seam ∧
      y ∉ Set.range G₂₁.seam) :
    Tendsto (fun y => G₂.collapse (G₂₁.collapse y)) l (𝓝 (a : S.surface.carrier)) ∨
      Tendsto (fun y => G₂.collapse (G₂₁.collapse y)) l (𝓝 (b : S.surface.carrier)) := by
  have hcont : ∀ x : S₁.points, Tendsto (fun y => G₁₂.collapse y) l (𝓝 (x : S₁.surface.carrier)) →
      Tendsto (fun y => G₂.collapse (G₂₁.collapse y)) l (𝓝 (G₁.collapse x)) := by
    intro x hx
    refine ((G₁.contMDiffAt_collapse ((G₁.mem_points_iff _).1 x.2).1).continuousAt.tendsto.comp
      hx).congr' ?_
    filter_upwards [hgood] with y hy
    exact h.collapse_comp y hy.1 hy.2.1
  rcases G₁₂.tendsto_left_or_right l hy₀ hl (hgood.mono fun _ hy => hy.1) with ha | hb
  · exact Or.inl (h.collapse_a ▸ hcont a₁ ha)
  · exact Or.inr (h.collapse_b ▸ hcont b₁ hb)

/-- **The last seams are disjoint**. -/
theorem notMem_range_seam (h : IsCommuting G₁ G₁₂ G₂ G₂₁) {y₀ : S₁₂.surface.carrier}
    (hy₀ : y₀ ∈ Set.range G₁₂.seam) : y₀ ∉ Set.range G₂₁.seam := by
  intro hy
  obtain ⟨l, hl, hgood⟩ := h.exists_ultrafilter y₀
  obtain ⟨hap, haq, hbp, hbq⟩ := h.points_ne
  have hcont : ∀ x : S₂.points, Tendsto (fun y => G₂₁.collapse y) l (𝓝 (x : S₂.surface.carrier)) →
      Tendsto (fun y => G₂.collapse (G₂₁.collapse y)) l (𝓝 (G₂.collapse x)) := fun x hx =>
    (G₂.contMDiffAt_collapse ((G₂.mem_points_iff _).1 x.2).1).continuousAt.tendsto.comp hx
  have hpq : Tendsto (fun y => G₂.collapse (G₂₁.collapse y)) l (𝓝 (p : S.surface.carrier)) ∨
      Tendsto (fun y => G₂.collapse (G₂₁.collapse y)) l (𝓝 (q : S.surface.carrier)) := by
    rcases G₂₁.tendsto_left_or_right l hy hl (hgood.mono fun _ hy => hy.2.2) with hp | hq
    · exact Or.inl (h.collapse_p ▸ hcont p₂ hp)
    · exact Or.inr (h.collapse_q ▸ hcont q₂ hq)
  rcases h.tendsto_a_or_b hy₀ l hl hgood with h1 | h1 <;> rcases hpq with h2 | h2
  · exact hap (tendsto_nhds_unique h1 h2)
  · exact haq (tendsto_nhds_unique h1 h2)
  · exact hbp (tendsto_nhds_unique h1 h2)
  · exact hbq (tendsto_nhds_unique h1 h2)

/-- **The last seam lies over the first seam of the other order**. -/
theorem collapse_mem_seam (h : IsCommuting G₁ G₁₂ G₂ G₂₁) {y₀ : S₁₂.surface.carrier}
    (hy₀ : y₀ ∈ Set.range G₁₂.seam) : G₂₁.collapse y₀ ∈ Set.range G₂.seam := by
  by_contra hn
  obtain ⟨l, hl, hgood⟩ := h.exists_ultrafilter y₀
  have h21 := h.notMem_range_seam hy₀
  have hlim : Tendsto (fun y => G₂.collapse (G₂₁.collapse y)) l
      (𝓝 (G₂.collapse (G₂₁.collapse y₀))) :=
    (G₂.contMDiffAt_collapse hn).continuousAt.tendsto.comp
      ((G₂₁.contMDiffAt_collapse h21).continuousAt.tendsto.comp hl)
  rcases h.tendsto_a_or_b hy₀ l hl hgood with h1 | h1
  · exact hn ((G₂.mem_range_seam_iff _).2 (tendsto_nhds_unique hlim h1))
  · exact G₂.collapse_ne_right _ (tendsto_nhds_unique hlim h1)

/-- Off the last seams the first collapses do not both land on the first seams. -/
theorem not_mem_both (h : IsCommuting G₁ G₁₂ G₂ G₂₁) {y : S₁₂.surface.carrier}
    (h12 : y ∉ Set.range G₁₂.seam) (h21 : y ∉ Set.range G₂₁.seam) :
    ¬(G₁₂.collapse y ∈ Set.range G₁.seam ∧ G₂₁.collapse y ∈ Set.range G₂.seam) := by
  rintro ⟨h1, h2⟩
  obtain ⟨l, hl, hgood⟩ := h.exists_ultrafilter y
  have ht1 : Tendsto (fun y => G₁₂.collapse y) l (𝓝 (G₁₂.collapse y)) :=
    (G₁₂.contMDiffAt_collapse h12).continuousAt.tendsto.comp hl
  have ht2 : Tendsto (fun y => G₂₁.collapse y) l (𝓝 (G₂₁.collapse y)) :=
    (G₂₁.contMDiffAt_collapse h21).continuousAt.tendsto.comp hl
  have hoff : ∀ᶠ z in l, G₂₁.collapse z ∉ Set.range G₂.seam := by
    filter_upwards [hgood] with z hz hz'
    have he := h.collapse_comp z hz.1 hz.2.1
    rw [(G₂.mem_range_seam_iff _).1 hz'] at he
    exact hz.1 ((G₁₂.mem_range_seam_iff z).2 (G₁.bijOn_collapse.injOn hz.2.1
      ((G₁.mem_points_iff _).1 a₁.2).1 (he.trans h.collapse_a.symm)))
  obtain ⟨hap, haq, hbp, hbq⟩ := h.points_ne
  have hcongr : ∀ x, Tendsto (fun z => G₂.collapse (G₂₁.collapse z)) l (𝓝 x) →
      Tendsto (fun z => G₁.collapse (G₁₂.collapse z)) l (𝓝 x) := fun x hx =>
    hx.congr' (hgood.mono fun z hz => (h.collapse_comp z hz.1 hz.2.1).symm)
  rcases G₁.tendsto_left_or_right l h1 ht1 (hgood.mono fun _ hz => hz.2.1) with e1 | e1 <;>
    rcases G₂.tendsto_left_or_right l h2 ht2 hoff with e2 | e2
  · exact hap (tendsto_nhds_unique (hcongr _ e2) e1)
  · exact hbp (tendsto_nhds_unique (hcongr _ e2) e1)
  · exact haq (tendsto_nhds_unique (hcongr _ e2) e1)
  · exact hbq (tendsto_nhds_unique (hcongr _ e2) e1)

/-- The hypotheses are symmetric in the two orders. -/
theorem symm (h : IsCommuting G₁ G₁₂ G₂ G₂₁) : IsCommuting G₂ G₂₁ G₁ G₁₂ where
  collapse_a := h.collapse_p
  collapse_b := h.collapse_q
  collapse_p := h.collapse_a
  collapse_q := h.collapse_b
  collapse_comp y h21 h2 := by
    have h12 : y ∉ Set.range G₁₂.seam := fun hy => h2 (h.collapse_mem_seam hy)
    by_cases h1 : G₁₂.collapse y ∈ Set.range G₁.seam
    · exfalso
      obtain ⟨l, hl, hgood⟩ := h.exists_ultrafilter y
      have ht : Tendsto (fun y => G₁₂.collapse y) l (𝓝 (G₁₂.collapse y)) :=
        (G₁₂.contMDiffAt_collapse h12).continuousAt.tendsto.comp hl
      have hlim : Tendsto (fun y => G₁.collapse (G₁₂.collapse y)) l
          (𝓝 (G₂.collapse (G₂₁.collapse y))) := by
        refine ((G₂.contMDiffAt_collapse h2).continuousAt.tendsto.comp
          ((G₂₁.contMDiffAt_collapse h21).continuousAt.tendsto.comp hl)).congr' ?_
        filter_upwards [hgood] with z hz
        exact (h.collapse_comp z hz.1 hz.2.1).symm
      have hne : ∀ x : S.points, G₂.collapse (G₂₁.collapse y) = x →
          (x = p → G₂₁.collapse y = p₂) ∧ (x = q → G₂₁.collapse y = q₂) := fun x hx =>
        ⟨fun e => G₂.bijOn_collapse.injOn h2 ((G₂.mem_points_iff _).1 p₂.2).1
          (by rw [hx, e, h.collapse_p]),
        fun e => G₂.bijOn_collapse.injOn h2 ((G₂.mem_points_iff _).1 q₂.2).1
          (by rw [hx, e, h.collapse_q])⟩
      rcases G₁.tendsto_left_or_right l h1 ht (hgood.mono fun _ hz => hz.2.1) with hp | hq
      · exact h21 ((G₂₁.mem_range_seam_iff y).2
          ((hne p (tendsto_nhds_unique hlim hp)).1 rfl))
      · exact G₂₁.collapse_ne_right y ((hne q (tendsto_nhds_unique hlim hq)).2 rfl)
    · exact (h.collapse_comp y h12 h1).symm

/-- **Off the last seam, the points over the first seam are the last seam of the other order**. -/
theorem collapse_mem_seam_iff (h : IsCommuting G₁ G₁₂ G₂ G₂₁) {y : S₁₂.surface.carrier}
    (h12 : y ∉ Set.range G₁₂.seam) :
    G₁₂.collapse y ∈ Set.range G₁.seam ↔ y ∈ Set.range G₂₁.seam := by
  refine ⟨fun h1 => ?_, fun h21 => h.symm.collapse_mem_seam h21⟩
  by_contra h21
  have he := h.symm.collapse_comp y h21 fun h2 => h.not_mem_both h12 h21 ⟨h1, h2⟩
  rw [(G₁.mem_range_seam_iff _).1 h1] at he
  refine h21 ((G₂₁.mem_range_seam_iff y).2 (G₂.bijOn_collapse.injOn ?_
    ((G₂.mem_points_iff _).1 p₂.2).1 (he.trans h.collapse_p.symm)))
  exact fun h2 => h.not_mem_both h12 h21 ⟨h1, h2⟩

end IsCommuting

end BordismB.MarkedSurface.Glueing

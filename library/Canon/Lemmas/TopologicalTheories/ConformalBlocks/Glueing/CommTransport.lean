/-
The glueing maps of two orders of glueing at disjoint pairs of points correspond.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommSeams

/-!
# The glueing maps of two commuting glueings

When two glueings at disjoint pairs of points are carried out in either order, with one twice
glued surface, the second glueing map of one order is the first of the other, carried by the
differentials of the collapse.

## Main results

* `BordismB.MarkedSurface.Glueing.IsCommuting.exists_glueingMap_eq`: the correspondence.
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

/-- A function which has along positive radii a non-zero limit quotient at `x` is not eventually
`x`. -/
theorem not_eventually_eq_of_tendsto_quotient {M α : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {l : Ultrafilter α} {x : M} {f : α → M}
    {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) x} {θ : ℝ} {ρ : α → ℝ}
    (hW : Tendsto (fun i => (ρ i)⁻¹ • (extChartAt (𝓡 2) x (f i) - extChartAt (𝓡 2) x x)) l
      (𝓝 (A (polar 1 θ) : EuclideanSpace ℝ (Fin 2)))) : ¬∀ᶠ i in l, f i = x := by
  intro he
  have h0 : Tendsto (fun i => (ρ i)⁻¹ • (extChartAt (𝓡 2) x (f i) - extChartAt (𝓡 2) x x)) l
      (𝓝 (0 : EuclideanSpace ℝ (Fin 2))) :=
    tendsto_const_nhds.congr' (he.mono fun i hi => by simp only [hi, sub_self, smul_zero])
  exact A.map_ne_zero_iff.2 (polar_one_ne_zero θ)
    (tendsto_nhds_unique (X := EuclideanSpace ℝ (Fin 2)) hW h0)

/-- Two limit quotients of one map along positive radii give one ray. -/
theorem rayMap_eq_of_tendsto_quotient {M α : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {l : Ultrafilter α} {x : M} {f : α → M}
    {P P' : EuclideanSpace ℝ (Fin 2) → M} (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0) (hP0 : P 0 = x)
    (hP' : MDifferentiableAt (𝓡 2) (𝓡 2) P' 0) (hP'0 : P' 0 = x)
    {A A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) x}
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) (hA' : ∀ v, A' v = mfderiv (𝓡 2) (𝓡 2) P' 0 v)
    {ρ ρ' ϑ ϑ' : α → ℝ} {θ θ' : ℝ} (hρ : Tendsto ρ l (𝓝[>] 0)) (hρ' : Tendsto ρ' l (𝓝[>] 0))
    (hϑ : Tendsto ϑ l (𝓝 θ)) (hϑ' : Tendsto ϑ' l (𝓝 θ'))
    (he : ∀ᶠ i in l, f i = P (polar (ρ i) (ϑ i)))
    (he' : ∀ᶠ i in l, f i = P' (polar (ρ' i) (ϑ' i))) :
    Module.Ray.map A (planeRay θ) = Module.Ray.map A' (planeRay θ') := by
  refine (rayMap_planeRay_eq_iff A A' θ θ').2 (sameRay_of_tendsto (l := (l : Filter α))
    (tendsto_inv_smul_extChartAt_sub hP hP0 hA hρ hϑ he)
    (tendsto_inv_smul_extChartAt_sub hP' hP'0 hA' hρ' hϑ' he') ?_)
  filter_upwards [hρ.eventually self_mem_nhdsWithin, hρ'.eventually self_mem_nhdsWithin]
    with i h1 h2
  exact ((SameRay.refl _).pos_smul_left (inv_pos.2 h1)).pos_smul_right (inv_pos.2 h2)

/-- A composite of maps of the plane and of surfaces has the composite differential. -/
theorem mdifferentiableAt_comp_collapse (G : S.Glueing p q c S')
    {P : EuclideanSpace ℝ (Fin 2) → S'.surface.carrier} {y : S'.points} {x : S.points}
    (hx : G.collapse y = x) (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0) (hP0 : P 0 = y)
    {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (y : S'.surface.carrier)}
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v)
    {D : TangentSpace (𝓡 2) (y : S'.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (x : S.surface.carrier)}
    (hD : ∀ v, D v = mfderiv (𝓡 2) (𝓡 2) G.collapse y v) :
    MDifferentiableAt (𝓡 2) (𝓡 2) (G.collapse ∘ P) 0 ∧ (G.collapse ∘ P) 0 = x ∧
      ∀ v, A.trans D v = mfderiv (𝓡 2) (𝓡 2) (G.collapse ∘ P) 0 v := by
  obtain ⟨y, hym⟩ := y
  dsimp only at hP0
  subst hP0
  have hc : MDifferentiableAt (𝓡 2) (𝓡 2) G.collapse (P 0) :=
    (G.contMDiffAt_collapse ((G.mem_points_iff _).1 hym).1).mdifferentiableAt (by simp)
  refine ⟨hc.comp 0 hP, hx, fun v => ?_⟩
  rw [mfderiv_comp 0 hc hP]
  change D (A v) = _
  rw [hD, hA]
  rfl

namespace IsCommuting

variable {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {G₂ : S.Glueing a b d S₂}
  {G₂₁ : S₂.Glueing p₂ q₂ c₂ S₁₂}

/-- **The glueing maps and seams correspond**: the differentials of the first collapse at `a₁`
and `b₁` carry the glueing map `d₁` to `d`, and the point of the last seam of a ray lies over the
point of the first seam of the other order of its image. -/
theorem exists_glueingMap_eq (h : IsCommuting G₁ G₁₂ G₂ G₂₁) :
    ∃ (D : TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (a : S.surface.carrier))
      (D' : TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (b : S.surface.carrier)),
      (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) G₁.collapse a₁ v) ∧
        (∀ v, D' v = mfderiv (𝓡 2) (𝓡 2) G₁.collapse b₁ v) ∧
          ∀ u, d (Module.Ray.map D u) = Module.Ray.map D' (d₁ u) ∧
            G₂₁.collapse (G₁₂.seam u) = G₂.seam (Module.Ray.map D u) := by
  obtain ⟨D, hD, -⟩ := G₁.ray_eq a₁ a h.collapse_a
  obtain ⟨D', hD', -⟩ := G₁.ray_eq b₁ b h.collapse_b
  refine ⟨D, D', hD, hD', fun u => ?_⟩
  have hab : (a : S.surface.carrier) ≠ b := fun e => G₂.isGlueingMap.1 (Subtype.ext e)
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hd₁, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G₁₂.exists_polar
  obtain ⟨P₂, Q₂, A₂, B₂, Ψ₂, ε₂, hε₂, hP₂, hP₂0, hA₂, hQ₂, hQ₂0, hB₂, hd, hΨ₂, hΨ₂0, hPlaw₂,
    hQlaw₂⟩ := G₂.exists_polar
  obtain ⟨θ₀, hθ₀⟩ := exists_planeRay_eq (Module.Ray.map A.symm u)
  have hu : u = Module.Ray.map A (planeRay θ₀) := by
    rw [hθ₀]
    exact ((Module.Ray.map A).apply_symm_apply u).symm
  have hy₀ : Ψ (0, θ₀) ∈ Set.range G₁₂.seam := ⟨_, (hΨ0 θ₀).symm⟩
  obtain ⟨v, hv⟩ := h.collapse_mem_seam hy₀
  obtain ⟨θ', hθ'⟩ := exists_planeRay_eq (Module.Ray.map A₂.symm v)
  have hv' : v = Module.Ray.map A₂ (planeRay θ') := by
    rw [hθ']
    exact ((Module.Ray.map A₂).apply_symm_apply v).symm
  have hz : G₂₁.collapse (Ψ (0, θ₀)) = Ψ₂ (0, θ') := by rw [hΨ₂0, ← hv', hv]
  have h21 := h.notMem_range_seam hy₀
  have hd0 : ∀ {f : EuclideanSpace ℝ (Fin 2) → S.surface.carrier},
      ContMDiff (𝓡 2) (𝓡 2) ∞ f → MDifferentiableAt (𝓡 2) (𝓡 2) f 0 := fun hf =>
    hf.contMDiffAt.mdifferentiableAt (by simp)
  -- one side: points of polar radius `r` off the seam, over `x` in the coordinates `f`
  have key : ∀ (s : ℝ), s ≠ 0 → ∀ (f : EuclideanSpace ℝ (Fin 2) → S₁.surface.carrier)
      (x : S₁.points) (Af : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ]
        TangentSpace (𝓡 2) (x : S₁.surface.carrier)), ContMDiff (𝓡 2) (𝓡 2) ∞ f → f 0 = x →
      (∀ v, Af v = mfderiv (𝓡 2) (𝓡 2) f 0 v) → ∀ φ : ℝ,
      (∀ r, 0 < r → r < ε → G₁₂.collapse (Ψ (s * r, θ₀)) = f (polar r φ)) →
      ∃ (l : Ultrafilter ℝ) (ϑ : ℝ → ℝ), Tendsto (fun r : ℝ => r) l (𝓝[>] 0) ∧
        Tendsto ϑ l (𝓝 θ') ∧
        (∀ᶠ r in l, G₂.collapse (G₂₁.collapse (Ψ (s * r, θ₀))) =
          (G₁.collapse ∘ f) (polar r φ)) ∧
        ((∃ ρ : ℝ → ℝ, Tendsto ρ l (𝓝[>] 0) ∧ ∀ᶠ r in l,
            G₂.collapse (G₂₁.collapse (Ψ (s * r, θ₀))) = P₂ (polar (ρ r) (ϑ r))) ∨
          (∀ᶠ r in l, G₂.collapse (G₂₁.collapse (Ψ (s * r, θ₀))) = a) ∨
          ∃ ρ : ℝ → ℝ, Tendsto ρ l (𝓝[>] 0) ∧ ∀ᶠ r in l,
            G₂.collapse (G₂₁.collapse (Ψ (s * r, θ₀))) = Q₂ (polar (ρ r) (-ϑ r))) := by
    intro s hs f x Af hf hf0 hAf φ hlaw
    obtain ⟨l, hl⟩ := Ultrafilter.exists_le (𝓝[>] (0 : ℝ))
    have hr : Tendsto (fun r : ℝ => r) l (𝓝[>] 0) := hl
    have hr0 : Tendsto (fun r : ℝ => r) l (𝓝 0) := hr.mono_right nhdsWithin_le_nhds
    have hy : Tendsto (fun r => Ψ (s * r, θ₀)) l (𝓝 (Ψ (0, θ₀))) := by
      have h1 : Tendsto (fun r : ℝ => (s * r, θ₀)) l (𝓝 (0, θ₀)) := by
        simpa using (hr0.const_mul s).prodMk_nhds (tendsto_const_nhds (x := θ₀))
      exact (hΨ θ₀).contMDiffAt.continuousAt.tendsto.comp h1
    have hlaw' : ∀ᶠ r in l, G₁₂.collapse (Ψ (s * r, θ₀)) = f (polar r φ) := by
      filter_upwards [hr.eventually self_mem_nhdsWithin, hr0.eventually (eventually_lt_nhds hε)]
        with r h1 h2 using hlaw r h1 h2
    have hx : Tendsto (fun r => G₁₂.collapse (Ψ (s * r, θ₀))) l (𝓝 (x : S₁.surface.carrier)) :=
      tendsto_of_eventually_eq_polar hf.continuous hf0 hr tendsto_const_nhds hlaw'
    have hx1 : ∀ᶠ r in l, G₁₂.collapse (Ψ (s * r, θ₀)) ∉ Set.range G₁.seam :=
      hx.eventually (G₁.isClosed_range_seam.isOpen_compl.mem_nhds
        ((G₁.mem_points_iff _).1 x.2).1)
    have hoff : ∀ᶠ r in l, Ψ (s * r, θ₀) ∉ Set.range G₁₂.seam := by
      by_cases hxa : (x : S₁.surface.carrier) = a₁
      · have hW := tendsto_inv_smul_extChartAt_sub (l := (l : Filter ℝ))
          (hf.contMDiffAt.mdifferentiableAt (by simp)) hf0 hAf hr
          (tendsto_const_nhds (x := φ)) hlaw'
        filter_upwards [hW.eventually_ne
          (fun h0 => Af.map_ne_zero_iff.2 (polar_one_ne_zero φ) h0)] with r hr' hmem
        rw [(G₁₂.mem_range_seam_iff _).1 hmem, hxa, sub_self, smul_zero] at hr'
        exact hr' rfl
      · filter_upwards [hx.eventually_ne hxa] with r hr' hmem
        exact hr' ((G₁₂.mem_range_seam_iff _).1 hmem)
    have hgood : ∀ᶠ r in l, G₂.collapse (G₂₁.collapse (Ψ (s * r, θ₀))) =
        (G₁.collapse ∘ f) (polar r φ) := by
      filter_upwards [hoff, hx1, hlaw'] with r h1 h2 h3
      rw [Function.comp_apply, ← h3, h.collapse_comp _ h1 h2]
    have hzlim : Tendsto (fun r => G₂₁.collapse (Ψ (s * r, θ₀))) l (𝓝 (Ψ₂ (0, θ'))) :=
      hz ▸ (G₂₁.contMDiffAt_collapse h21).continuousAt.tendsto.comp hy
    obtain ⟨ϑ, hϑ, hcase⟩ := G₂.polar_cases hε₂ hΨ₂ hΨ₂0 hPlaw₂ hQlaw₂ l hzlim
    refine ⟨l, ϑ, hr, hϑ, hgood, hcase.imp id (Or.imp (fun he => he.mono fun r hr => ?_) id)⟩
    exact (G₂.mem_range_seam_iff _).1 ⟨_, hr.symm⟩
  obtain ⟨hPa, hPa0, hPaA⟩ := G₁.mdifferentiableAt_comp_collapse h.collapse_a
    (hP.contMDiffAt.mdifferentiableAt (by simp)) hP0 hA hD
  obtain ⟨hQb, hQb0, hQbB⟩ := G₁.mdifferentiableAt_comp_collapse h.collapse_b
    (hQ.contMDiffAt.mdifferentiableAt (by simp)) hQ0 hB hD'
  have hleft : Module.Ray.map (A.trans D) (planeRay θ₀) = Module.Ray.map A₂ (planeRay θ') := by
    obtain ⟨l, ϑ, hr, hϑ, he, ⟨ρ, hρ, he'⟩ | he' | ⟨ρ, hρ, he'⟩⟩ := key 1 one_ne_zero P a₁ A hP hP0
      hA θ₀ fun r h1 h2 => by rw [one_mul]; exact hPlaw r θ₀ h1 h2
    · exact rayMap_eq_of_tendsto_quotient hPa hPa0 (hd0 hP₂) hP₂0 hPaA hA₂ hr hρ
        tendsto_const_nhds hϑ he he'
    · exact absurd he' (not_eventually_eq_of_tendsto_quotient (tendsto_inv_smul_extChartAt_sub
        hPa hPa0 hPaA hr tendsto_const_nhds he))
    · exact absurd (tendsto_nhds_unique
        (((hPa.continuousAt.tendsto).comp (tendsto_polar_zero (hr.mono_right nhdsWithin_le_nhds)
          (tendsto_const_nhds (x := θ₀)))).congr' (he.mono fun _ h => h.symm))
        (tendsto_of_eventually_eq_polar hQ₂.continuous hQ₂0 hρ hϑ.neg he')) (hPa0 ▸ hab)
  have hright : Module.Ray.map (B.trans D') (planeRay (-θ₀)) =
      Module.Ray.map B₂ (planeRay (-θ')) := by
    obtain ⟨l, ϑ, hr, hϑ, he, hcase⟩ := key (-1) (by norm_num) Q b₁ B hQ hQ0 hB
      (-θ₀)
      fun r h1 h2 => by
        rw [show (-1 : ℝ) * r = -r by ring]
        convert hQlaw (-r) θ₀ (by linarith) (by linarith) using 2
        rw [neg_neg]
    have hlim : Tendsto (fun r => G₂.collapse (G₂₁.collapse (Ψ (-1 * r, θ₀)))) l
        (𝓝 (b : S.surface.carrier)) := hQb0 ▸ ((hQb.continuousAt.tendsto).comp
      (tendsto_polar_zero (hr.mono_right nhdsWithin_le_nhds)
        (tendsto_const_nhds (x := -θ₀)))).congr' (he.mono fun _ h => h.symm)
    rcases hcase with ⟨ρ, hρ, he'⟩ | he' | ⟨ρ, hρ, he'⟩
    · exact absurd (tendsto_nhds_unique hlim
        (tendsto_of_eventually_eq_polar hP₂.continuous hP₂0 hρ hϑ he')) hab.symm
    · exact absurd (tendsto_nhds_unique hlim
        (tendsto_const_nhds.congr' (he'.mono fun _ h => h.symm))) hab.symm
    · exact rayMap_eq_of_tendsto_quotient hQb hQb0 (hd0 hQ₂) hQ₂0 hQbB hB₂ hr hρ
        tendsto_const_nhds hϑ.neg he he'
  have htrans : ∀ (θ : ℝ), Module.Ray.map (A.trans D) (planeRay θ) =
      Module.Ray.map D (Module.Ray.map A (planeRay θ)) := fun θ => by
    induction planeRay θ using Module.Ray.ind with
    | h v hv => rfl
  have htrans' : ∀ (θ : ℝ), Module.Ray.map (B.trans D') (planeRay θ) =
      Module.Ray.map D' (Module.Ray.map B (planeRay θ)) := fun θ => by
    induction planeRay θ using Module.Ray.ind with
    | h v hv => rfl
  refine ⟨by rw [hu, ← htrans, hleft, hd, ← hright, htrans', hd₁], ?_⟩
  rw [hu, ← htrans, hleft, ← hΨ0, ← hΨ₂0, hz]

end IsCommuting

end BordismB.MarkedSurface.Glueing

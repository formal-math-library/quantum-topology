/-
The seam of a glueing which takes place on a part of a marked surface.
-/
import Canon.Lemmas.Bordism.GlueingHomeomorph
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Union.Piece

/-!
# Glueings on parts of marked surfaces

Let glueing data of a marked surface restrict, through the collapses, to glueing data of an open
and closed part at the same pair of points.  Then the two seams are parametrised by the rays in
the same way and the two glueing maps agree: both are read from the directions in which the
collapse approaches the two points.

## Main results

* `FarTopology.ConformalBlocks.mdifferentiableAt_piece_comp`,
  `FarTopology.ConformalBlocks.mfderiv_piece_comp`: maps of the plane into a part.
* `FarTopology.ConformalBlocks.IsPieceGlueing`: glueing data which restrict to a part.
* `FarTopology.ConformalBlocks.IsPieceGlueing.seam_eq`: the seams agree.
* `FarTopology.ConformalBlocks.IsPieceGlueing.glueingMap_eq`: the glueing maps agree.
-/

open Set Filter Topology BordismB BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

variable {A W : MarkedSurface} {ι : A.surface.carrier → W.surface.carrier} {e : A.points → W.points}

/-- A smooth map of the plane into a part is differentiable into the surface. -/
theorem mdifferentiableAt_piece_comp (h : IsPiece ι e)
    {P : EuclideanSpace ℝ (Fin 2) → A.surface.carrier} (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) :
    MDifferentiableAt (𝓡 2) (𝓡 2) (ι ∘ P) 0 :=
  (h.contMDiff.comp hP).contMDiffAt.mdifferentiableAt (by simp)

/-- A smooth map of the plane into a part has the same differential into the surface. -/
theorem mfderiv_piece_comp (h : IsPiece ι e) {P : EuclideanSpace ℝ (Fin 2) → A.surface.carrier}
    (hP : ContMDiff (𝓡 2) (𝓡 2) ∞ P) (v : EuclideanSpace ℝ (Fin 2)) :
    (mfderiv (𝓡 2) (𝓡 2) (ι ∘ P) 0 v : EuclideanSpace ℝ (Fin 2)) =
      (mfderiv (𝓡 2) (𝓡 2) P 0 v : EuclideanSpace ℝ (Fin 2)) := by
  have hline : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have hl : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 2) (fun t : ℝ => t • v) 0
      (ContinuousLinearMap.toSpanSingleton ℝ v) := hline.hasFDerivAt.hasMFDerivAt
  have key : ∀ {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
      (Q : EuclideanSpace ℝ (Fin 2) → N), MDifferentiableAt (𝓡 2) (𝓡 2) Q 0 →
      (mfderiv (𝓡 2) (𝓡 2) Q 0 v : EuclideanSpace ℝ (Fin 2)) =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (Q ∘ fun t : ℝ => t • v) 0 (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) := by
    intro N _ _ Q hQ
    have hQ' : HasMFDerivAt (𝓡 2) (𝓡 2) Q ((0 : ℝ) • v) (mfderiv (𝓡 2) (𝓡 2) Q 0) := by
      rw [zero_smul]
      exact hQ.hasMFDerivAt
    rw [(hQ'.comp (0 : ℝ) hl).mfderiv]
    exact congrArg (mfderiv (𝓡 2) (𝓡 2) Q 0) (one_smul ℝ v).symm
  refine (key (ι ∘ P) (mdifferentiableAt_piece_comp h hP)).trans ?_
  rw [key P (hP.contMDiffAt.mdifferentiableAt (by simp))]
  exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
    (h.mfderiv_path (P ∘ fun t : ℝ => t • v) 0)

variable {A' W' : MarkedSurface} {p q : A.points}
  {g : Module.RaySpace (TangentSpace (𝓡 2) (p : A.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : A.surface.carrier))}
  {g' : Module.RaySpace (TangentSpace (𝓡 2) (e p : W.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (e q : W.surface.carrier))}
  {ι' : A'.surface.carrier → W'.surface.carrier} {e' : A'.points → W'.points}

/-- The glueing data `G₂` of a surface restrict to the data `G` of a part: the collapses agree on
the part of the glued surface, which is all that lies over the part. -/
structure IsPieceGlueing (hι : IsPiece ι e) (hι' : IsPiece ι' e')
    (G : A.Glueing p q g A') (G₂ : W.Glueing (e p) (e q) g' W') : Prop where
  /-- The collapses agree on the part. -/
  collapse_map : ∀ y, G₂.collapse (ι' y) = ι (G.collapse y)
  /-- Only the part lies over the part. -/
  mem_range_of_collapse : ∀ z, G₂.collapse z ∈ range ι → z ∈ range ι'

namespace IsPieceGlueing

variable {hι : IsPiece ι e} {hι' : IsPiece ι' e'} {G : A.Glueing p q g A'}
  {G₂ : W.Glueing (e p) (e q) g' W'}

/-- The seam of the surface is the image of the seam of the part. -/
theorem mem_range_seam_iff (h : IsPieceGlueing hι hι' G G₂) (y : A'.surface.carrier) :
    ι' y ∈ range G₂.seam ↔ y ∈ range G.seam := by
  rw [G₂.mem_range_seam_iff, G.mem_range_seam_iff, h.collapse_map, hι.coe_point]
  exact hι.isOpenEmbedding.injective.eq_iff

/-- **The seams and the glueing maps agree.** -/
theorem seam_and_glueingMap_eq (h : IsPieceGlueing hι hι' G G₂)
    (u : Module.RaySpace (TangentSpace (𝓡 2) (p : A.surface.carrier))) :
    G₂.seam u = ι' (G.seam u) ∧ g' u = g u := by
  have hpq : (e p : W.surface.carrier) ≠ e q := fun he => G₂.isGlueingMap.1 (Subtype.ext he)
  obtain ⟨P₁, Q₁, A₁, B₁, Ψ₁, ε₁, hε₁, hP₁, hP₁0, hA₁, hQ₁, hQ₁0, hB₁, hc₁, hΨ₁, hΨ₁0, hPlaw₁,
    hQlaw₁⟩ := G.exists_polar
  obtain ⟨P₂, Q₂, A₂, B₂, Ψ₂, ε₂, hε₂, hP₂, hP₂0, hA₂, hQ₂, hQ₂0, hB₂, hc₂, hΨ₂, hΨ₂0, hPlaw₂,
    hQlaw₂⟩ := G₂.exists_polar
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A₁.symm u)
  have hu : u = Module.Ray.map A₁ (planeRay θ) := by
    rw [hθ]
    exact ((Module.Ray.map A₁).apply_symm_apply u).symm
  obtain ⟨u', hu'⟩ := (h.mem_range_seam_iff (G.seam u)).2 (mem_range_self u)
  obtain ⟨θ', hθ'⟩ := exists_planeRay_eq (Module.Ray.map A₂.symm u')
  have hu'' : u' = Module.Ray.map A₂ (planeRay θ') := by
    rw [hθ']
    exact ((Module.Ray.map A₂).apply_symm_apply u').symm
  -- along one of the two sides of the seam
  have side : ∀ (σ : ℝ) {P : EuclideanSpace ℝ (Fin 2) → A.surface.carrier} {x : A.points}
      (D : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) (x : A.surface.carrier)) (η : ℝ),
      ContMDiff (𝓡 2) (𝓡 2) ∞ P → P 0 = x → (∀ v, D v = mfderiv (𝓡 2) (𝓡 2) P 0 v) →
      (∀ᶠ r in 𝓝[>] (0 : ℝ), G.collapse (Ψ₁ (σ * r, θ)) = P (polar r η)) →
      ((e x : W.surface.carrier) = e p ∧
          SameRay ℝ (D (polar 1 η) : EuclideanSpace ℝ (Fin 2)) (A₂ (polar 1 θ'))) ∨
        (e x : W.surface.carrier) = e q ∧
          SameRay ℝ (D (polar 1 η) : EuclideanSpace ℝ (Fin 2)) (B₂ (polar 1 (-θ'))) := by
    intro σ P x D η hP hP0 hD hlaw
    set f : ℝ → W.surface.carrier := fun r => G₂.collapse (ι' (Ψ₁ (σ * r, θ)))
    let l : Ultrafilter ℝ := Ultrafilter.of (𝓝[>] (0 : ℝ))
    have hl : ↑l ≤ 𝓝[>] (0 : ℝ) := Ultrafilter.of_le _
    have hι0 : (ι ∘ P) 0 = e x := by rw [Function.comp_apply, hP0, hι.coe_point]
    have hf : ∀ᶠ r in l, f r = (ι ∘ P) (polar r η) := by
      filter_upwards [hl hlaw] with r hr
      exact (h.collapse_map _).trans (congrArg ι hr)
    have hr : Tendsto (fun r : ℝ => r) l (𝓝[>] 0) := hl
    have hW := tendsto_inv_smul_extChartAt_sub (A := D) (mdifferentiableAt_piece_comp hι hP) hι0
      (fun v => (hD v).trans (mfderiv_piece_comp hι hP v).symm) (f := f)
      (ϑ := fun _ => η) (θ₀ := η) hr tendsto_const_nhds hf
    have hfx : Tendsto f l (𝓝 (e x : W.surface.carrier)) :=
      tendsto_of_eventually_eq_polar (hι.contMDiff.comp hP).continuous hι0 hr tendsto_const_nhds hf
    have hy : Tendsto (fun r => ι' (Ψ₁ (σ * r, θ))) l (𝓝 (Ψ₂ (0, θ'))) := by
      rw [hΨ₂0, ← hu'', hu', hu, ← hΨ₁0]
      refine (hι'.contMDiff.continuous.tendsto _).comp (((hΨ₁ θ).contMDiffAt.continuousAt.tendsto
        ).comp ?_)
      refine Tendsto.mono_left ?_ (hl.trans nhdsWithin_le_nhds)
      simpa using ((continuous_const.mul continuous_id).prodMk continuous_const).tendsto
        (0 : ℝ) (f := fun r : ℝ => (σ * r, θ))
    obtain ⟨ϑ, hϑ, hcase⟩ := G₂.polar_cases hε₂ hΨ₂ hΨ₂0 hPlaw₂ hQlaw₂ l hy
    have hpos : ∀ {ρ : ℝ → ℝ}, Tendsto ρ l (𝓝[>] 0) → ∀ᶠ r in l, 0 < ρ r ∧ 0 < r := fun hρ =>
      (hρ.eventually self_mem_nhdsWithin).and (hl self_mem_nhdsWithin)
    rcases hcase with ⟨ρ, hρ, he⟩ | he | ⟨ρ, hρ, he⟩
    · have hxp : (e x : W.surface.carrier) = e p := tendsto_nhds_unique hfx
        (tendsto_of_eventually_eq_polar hP₂.continuous hP₂0 hρ hϑ he)
      rw [hxp] at hW
      have hW' := tendsto_inv_smul_extChartAt_sub (hP₂.contMDiffAt.mdifferentiableAt (by simp))
        hP₂0 hA₂ hρ hϑ he
      exact Or.inl ⟨hxp, sameRay_of_tendsto hW hW' ((hpos hρ).mono fun r hr =>
        ((SameRay.refl _).pos_smul_left (inv_pos.2 hr.2)).pos_smul_right (inv_pos.2 hr.1))⟩
    · exfalso
      have hfp : ∀ᶠ r in l, f r = e p :=
        he.mono fun r hr => (G₂.mem_range_seam_iff _).1 ⟨_, hr.symm⟩
      have hxp : (e x : W.surface.carrier) = e p :=
        tendsto_nhds_unique hfx (tendsto_const_nhds.congr' (hfp.mono fun r hr => hr.symm))
      have h0 : (D (polar 1 η) : EuclideanSpace ℝ (Fin 2)) = 0 :=
        tendsto_nhds_unique (X := EuclideanSpace ℝ (Fin 2)) hW (tendsto_const_nhds.congr'
          (hfp.mono fun r hr => by
            dsimp only
            rw [show f r = (e x : W.surface.carrier) from hr.trans hxp.symm, sub_self, smul_zero]
            rfl))
      exact D.map_ne_zero_iff.2 (polar_one_ne_zero η) h0
    · have hxq : (e x : W.surface.carrier) = e q := tendsto_nhds_unique hfx
        (tendsto_of_eventually_eq_polar hQ₂.continuous hQ₂0 hρ hϑ.neg he)
      rw [hxq] at hW
      have hW' := tendsto_inv_smul_extChartAt_sub (hQ₂.contMDiffAt.mdifferentiableAt (by simp))
        hQ₂0 hB₂ hρ hϑ.neg he
      exact Or.inr ⟨hxq, sameRay_of_tendsto hW hW' ((hpos hρ).mono fun r hr =>
        ((SameRay.refl _).pos_smul_left (inv_pos.2 hr.2)).pos_smul_right (inv_pos.2 hr.1))⟩
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < ε₁ :=
    (eventually_mem_nhdsWithin).and ((eventually_lt_nhds hε₁).filter_mono nhdsWithin_le_nhds)
  have hp := side 1 A₁ θ hP₁ hP₁0 hA₁ (hsmall.mono fun r hr => by
    rw [one_mul]; exact hPlaw₁ r θ hr.1 hr.2)
  have hq := side (-1) B₁ (-θ) hQ₁ hQ₁0 hB₁ (hsmall.mono fun r hr => by
    rw [neg_one_mul, hQlaw₁ (-r) θ (by linarith [hr.2]) (by linarith [hr.1]), neg_neg])
  have heq : u' = u := by
    rcases hp with ⟨-, hray⟩ | ⟨hx, -⟩
    · rw [hu'', hu]
      exact ((rayMap_planeRay_eq_iff A₁ A₂ θ θ').2 hray).symm
    · exact absurd hx hpq
  subst heq
  refine ⟨hu', ?_⟩
  rcases hq with ⟨hx, -⟩ | ⟨-, hray⟩
  · exact absurd hx hpq.symm
  · have := (rayMap_planeRay_eq_iff B₁ B₂ (-θ) (-θ')).2 hray
    exact (congrArg g' hu'').trans ((hc₂ θ').trans (this.symm.trans
      ((hc₁ θ).symm.trans (congrArg g hu.symm))))

/-- The seams are parametrised in the same way. -/
theorem seam_eq (h : IsPieceGlueing hι hι' G G₂)
    (u : Module.RaySpace (TangentSpace (𝓡 2) (p : A.surface.carrier))) :
    G₂.seam u = ι' (G.seam u) :=
  (h.seam_and_glueingMap_eq u).1

/-- The glueing maps are equal. -/
theorem glueingMap_eq (h : IsPieceGlueing hι hι' G G₂)
    (u : Module.RaySpace (TangentSpace (𝓡 2) (p : A.surface.carrier))) : g' u = g u :=
  (h.seam_and_glueingMap_eq u).2

end IsPieceGlueing

end FarTopology.ConformalBlocks

end

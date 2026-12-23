/-
A glued diffeomorphism conjugates the glueing maps.
-/
import Canon.Lemmas.Bordism.GlueingHomeomorph
import Canon.Lemmas.Bordism.MarkedDiffeo

/-!
# Glued diffeomorphisms at the seam

A diffeomorphism `h'` of glued surfaces which lies over a diffeomorphism `h` through the
collapses carries the seam to the seam by the differential of `h` at the first point.  Seen from
the two sides of the seam, this says that the differentials of `h` conjugate the glueing maps.

## Main results

* `BordismB.MarkedSurface.Glueing.rayMap_eq_of_polar`: two frames with one curve of germs.
* `BordismB.MarkedSurface.Glueing.exists_seam_eq_of_glued`: the seam and the glueing maps.
-/

open BordismB Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.MarkedSurface.Glueing

variable {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}

/-- Two frames at one point whose images of small polar points agree along a filter have the same
ray in the limit directions. -/
theorem rayMap_eq_of_polar {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {α : Type*} {l : Filter α} [l.NeBot] {x : M}
    {P P' : EuclideanSpace ℝ (Fin 2) → M} (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0)
    (hP' : MDifferentiableAt (𝓡 2) (𝓡 2) P' 0) (hx : P 0 = x) (hx' : P' 0 = x)
    {A A' : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) x}
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) (hA' : ∀ v, A' v = mfderiv (𝓡 2) (𝓡 2) P' 0 v)
    {f : α → M} {ρ ρ' ϑ ϑ' : α → ℝ} {θ θ' : ℝ} (hρ : Tendsto ρ l (𝓝[>] 0))
    (hρ' : Tendsto ρ' l (𝓝[>] 0)) (hϑ : Tendsto ϑ l (𝓝 θ)) (hϑ' : Tendsto ϑ' l (𝓝 θ'))
    (he : ∀ᶠ a in l, f a = P (polar (ρ a) (ϑ a)))
    (he' : ∀ᶠ a in l, f a = P' (polar (ρ' a) (ϑ' a))) :
    Module.Ray.map A (planeRay θ) = Module.Ray.map A' (planeRay θ') := by
  refine (rayMap_planeRay_eq_iff A A' θ θ').2 (sameRay_of_tendsto
    (tendsto_inv_smul_extChartAt_sub hP hx hA hρ hϑ he)
    (tendsto_inv_smul_extChartAt_sub hP' hx' hA' hρ' hϑ' he') ?_)
  filter_upwards [hρ.eventually self_mem_nhdsWithin, hρ'.eventually self_mem_nhdsWithin]
    with a h1 h2
  exact ((SameRay.refl _).pos_smul_left (inv_pos.2 h1)).pos_smul_right (inv_pos.2 h2)

/-- A frame takes small polar points of positive radius to other points than its centre. -/
theorem eventually_ne_of_polar {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {α : Type*} {l : Filter α} {x : M}
    {P : EuclideanSpace ℝ (Fin 2) → M} (hP : MDifferentiableAt (𝓡 2) (𝓡 2) P 0) (hx : P 0 = x)
    {A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] TangentSpace (𝓡 2) x}
    (hA : ∀ v, A v = mfderiv (𝓡 2) (𝓡 2) P 0 v) {ρ : α → ℝ} (θ : ℝ)
    (hρ : Tendsto ρ l (𝓝[>] 0)) : ∀ᶠ a in l, P (polar (ρ a) θ) ≠ x := by
  have h := tendsto_inv_smul_extChartAt_sub hP hx hA hρ (tendsto_const_nhds (x := θ))
    (Eventually.of_forall fun _ => rfl)
  have hne : (A (polar 1 θ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    A.map_ne_zero_iff.2 (polar_one_ne_zero θ)
  filter_upwards [h.eventually_ne hne] with a ha e
  exact ha (by rw [e, sub_self, smul_zero]; rfl)

/-- A diffeomorphism of glued surfaces over one of the surfaces keeps the complement of the seam
and the seam. -/
theorem mem_range_seam_iff_of_glued (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T')
    (h : Morphism.MarkedDiffeo S T) (h' : Morphism.MarkedDiffeo S' T') (hp : h.1 p = p₂)
    (hq : h.1 q = q₂) (hh : ∀ y ∉ Set.range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))
    (y : S'.surface.carrier) : h'.1 y ∈ Set.range G₂.seam ↔ y ∈ Set.range G.seam := by
  have hne : ∀ z, z ∉ Set.range G.seam → h'.1 z ∉ Set.range G₂.seam := fun z hz hs => by
    have e := (hh z hz).symm.trans ((G₂.mem_range_seam_iff _).1 hs)
    rw [← hp] at e
    exact hz ((G.mem_range_seam_iff z).2 (h.1.injective e))
  refine ⟨fun hy => by_contra fun hn => hne y hn hy, fun hy => ?_⟩
  by_contra hn
  have hmem := G₂.bijOn_collapse.mapsTo hn
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hmem
  obtain ⟨z, hz, hze⟩ := G.bijOn_collapse.surjOn (a := h.1.symm (G₂.collapse (h'.1 y))) (by
    rintro (e | e)
    · exact hmem.1 (by rw [← hp, ← e, h.1.apply_symm_apply])
    · exact hmem.2 (by rw [← hq, ← e, h.1.apply_symm_apply]))
  have he : h'.1 z = h'.1 y := G₂.bijOn_collapse.injOn (hne z hz) hn (by
    rw [hh z hz, hze, h.1.apply_symm_apply])
  exact hz ((h'.1.injective he) ▸ hy)

/-- **A glued diffeomorphism at the seam**: it carries the point of a direction `v` to the point
of the direction `Dh v`, and the glueing maps take the image directions to each other. -/
theorem exists_seam_eq_of_glued (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T')
    (h : Morphism.MarkedDiffeo S T) (h' : Morphism.MarkedDiffeo S' T') (hp : h.1 p = p₂)
    (hq : h.1 q = q₂) (hh : ∀ y ∉ Set.range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))
    (v : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv : v ≠ 0)
    (v' : TangentSpace (𝓡 2) (q : S.surface.carrier)) (hv' : v' ≠ 0)
    (hc : c (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v' hv') :
    ∃ (w : TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) (hw : w ≠ 0)
      (w' : TangentSpace (𝓡 2) (q₂ : T.surface.carrier)) (hw' : w' ≠ 0),
      w = mfderiv (𝓡 2) (𝓡 2) h.1 p v ∧ w' = mfderiv (𝓡 2) (𝓡 2) h.1 q v' ∧
        c₂ (rayOfNeZero ℝ w hw) = rayOfNeZero ℝ w' hw' ∧
          h'.1 (G.seam (rayOfNeZero ℝ v hv)) = G₂.seam (rayOfNeZero ℝ w hw) := by
  obtain ⟨P, Q, A, B, Ψ, ε, hε, hP, hP0, hA, hQ, hQ0, hB, hgc, hΨ, hΨ0, hPlaw, hQlaw⟩ :=
    G.exists_polar
  obtain ⟨P₂, Q₂, A₂, B₂, Ψ₂, ε₂, hε₂, hP₂, hP₂0, hA₂, hQ₂, hQ₂0, hB₂, hgc₂, hΨ₂, hΨ₂0, hPlaw₂,
    hQlaw₂⟩ := G₂.exists_polar
  let Lp : TangentSpace (𝓡 2) (p : S.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (p₂ : T.surface.carrier) :=
    (h.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
      (p : S.surface.carrier)).toLinearEquiv
  let Lq : TangentSpace (𝓡 2) (q : S.surface.carrier) ≃ₗ[ℝ]
      TangentSpace (𝓡 2) (q₂ : T.surface.carrier) :=
    (h.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
      (q : S.surface.carrier)).toLinearEquiv
  have hcomp : ∀ {R : EuclideanSpace ℝ (Fin 2) → S.surface.carrier} {x : S.surface.carrier},
      ContMDiff (𝓡 2) (𝓡 2) ∞ R → R 0 = x →
      MDifferentiableAt (𝓡 2) (𝓡 2) (h.1 ∘ R) 0 ∧ ∀ w : EuclideanSpace ℝ (Fin 2),
        (mfderiv (𝓡 2) (𝓡 2) (h.1 ∘ R) 0 w : EuclideanSpace ℝ (Fin 2)) =
          mfderiv (𝓡 2) (𝓡 2) h.1 x (mfderiv (𝓡 2) (𝓡 2) R 0 w) := fun {R x} hR hx => by
    subst hx
    exact ⟨(h.1.mdifferentiable Morphism.infty_ne_zero _).comp 0
      (hR.contMDiffAt.mdifferentiableAt (by simp)), fun w => mfderiv_comp_apply (x := 0)
        (h.1.mdifferentiable Morphism.infty_ne_zero _)
          (hR.contMDiffAt.mdifferentiableAt (by simp)) w⟩
  obtain ⟨hdP, hdPA⟩ := hcomp hP hP0
  obtain ⟨hdQ, hdQB⟩ := hcomp hQ hQ0
  have hA' : ∀ w, (A.trans Lp) w = mfderiv (𝓡 2) (𝓡 2) (h.1 ∘ P) 0 w := fun w => by
    refine Eq.trans ?_ (hdPA w).symm
    show mfderiv (𝓡 2) (𝓡 2) h.1 (p : S.surface.carrier) (A w) = _
    rw [hA]
  have hB' : ∀ w, (B.trans Lq) w = mfderiv (𝓡 2) (𝓡 2) (h.1 ∘ Q) 0 w := fun w => by
    refine Eq.trans ?_ (hdQB w).symm
    show mfderiv (𝓡 2) (𝓡 2) h.1 (q : S.surface.carrier) (B w) = _
    rw [hB]
  obtain ⟨θ, hθ⟩ := exists_planeRay_eq (Module.Ray.map A.symm (rayOfNeZero ℝ v hv))
  have hu : rayOfNeZero ℝ v hv = Module.Ray.map A (planeRay θ) := by
    rw [hθ]
    exact ((Module.Ray.map A).apply_symm_apply _).symm
  have hu' : rayOfNeZero ℝ v' hv' = Module.Ray.map B (planeRay (-θ)) := by
    rw [← hc, hu, hgc]
  set z := h'.1 (G.seam (rayOfNeZero ℝ v hv)) with hz
  obtain ⟨u₂, hu₂⟩ : z ∈ Set.range G₂.seam :=
    (mem_range_seam_iff_of_glued G G₂ h h' hp hq hh _).2 ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ := exists_planeRay_eq (Module.Ray.map A₂.symm u₂)
  have hu₂' : u₂ = Module.Ray.map A₂ (planeRay φ) := by
    rw [hφ]
    exact ((Module.Ray.map A₂).apply_symm_apply _).symm
  have hpq : (p₂ : T.surface.carrier) ≠ q₂ := fun e => G₂.isGlueingMap.1 (Subtype.ext e)
  have hlim : ∀ (l : Ultrafilter ℝ), ↑l ≤ 𝓝 (0 : ℝ) →
      Tendsto (fun r => h'.1 (Ψ (r, θ))) l (𝓝 (Ψ₂ (0, φ))) := fun l hl => by
    have hc' : ContinuousAt (fun r : ℝ => h'.1 (Ψ (r, θ))) 0 :=
      h'.1.continuous.continuousAt.comp' (ContinuousAt.comp' (g := Ψ)
        (f := fun r : ℝ => (r, θ)) (x := 0) (hΨ θ).contMDiffAt.continuousAt
          (continuous_id.prodMk continuous_const).continuousAt)
    have e : h'.1 (Ψ (0, θ)) = Ψ₂ (0, φ) := by rw [hΨ0, ← hu, hΨ₂0, ← hu₂', hu₂]
    rw [ContinuousAt, e] at hc'
    exact hc'.mono_left hl
  -- from the side of the first point
  have hfirst : Module.Ray.map (A.trans Lp) (planeRay θ) = Module.Ray.map A₂ (planeRay φ) := by
    let l := Ultrafilter.of (𝓝[>] (0 : ℝ))
    have hr : Tendsto (fun r : ℝ => r) l (𝓝[>] 0) := Ultrafilter.of_le _
    obtain ⟨ϑ, hϑ, hcase⟩ := G₂.polar_cases hε₂ hΨ₂ hΨ₂0 hPlaw₂ hQlaw₂ l
      (hlim l ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds))
    have he : ∀ᶠ r in (l : Filter ℝ),
        h'.1 (Ψ (r, θ)) ∉ Set.range G₂.seam ∧
          G₂.collapse (h'.1 (Ψ (r, θ))) = (h.1 ∘ P) (polar r θ) := by
      filter_upwards [hr.eventually (Ioo_mem_nhdsGT hε),
        eventually_ne_of_polar (hP.contMDiffAt.mdifferentiableAt (by simp)) hP0 hA θ hr]
        with r hr' hne
      have hlaw := hPlaw r θ hr'.1 hr'.2
      have hoff : Ψ (r, θ) ∉ Set.range G.seam := fun hs =>
        hne (hlaw.symm.trans ((G.mem_range_seam_iff _).1 hs))
      exact ⟨fun hs => hoff ((mem_range_seam_iff_of_glued G G₂ h h' hp hq hh _).1 hs),
        by rw [hh _ hoff, hlaw]; rfl⟩
    rcases hcase with ⟨ρ, hρ, he₂⟩ | he₂ | ⟨ρ, hρ, he₂⟩
    · exact rayMap_eq_of_polar hdP (hP₂.contMDiffAt.mdifferentiableAt (by simp))
        (by simp [hP0, hp]) hP₂0 hA' hA₂ hr hρ tendsto_const_nhds hϑ
        (he.mono fun r hr => hr.2) he₂
    · obtain ⟨r, hr₁, hr₂⟩ := (he.and he₂).exists
      exact absurd ⟨_, hr₂.symm⟩ hr₁.1
    · refine absurd (tendsto_nhds_unique ?_
        (tendsto_of_eventually_eq_polar hQ₂.continuous hQ₂0 hρ hϑ.neg he₂)) hpq
      exact tendsto_of_eventually_eq_polar (P := h.1 ∘ P) (h.1.continuous.comp hP.continuous)
        (by simp [hP0, hp]) hr (tendsto_const_nhds (x := θ)) (he.mono fun r hr => hr.2)
  -- from the side of the second point
  have hsecond : Module.Ray.map (B.trans Lq) (planeRay (-θ)) =
      Module.Ray.map B₂ (planeRay (-φ)) := by
    let l := Ultrafilter.of (𝓝[<] (0 : ℝ))
    have hr : Tendsto (fun r : ℝ => -r) l (𝓝[>] 0) := by
      refine Tendsto.mono_left ?_ (Ultrafilter.of_le (𝓝[<] (0 : ℝ)))
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun r (hr : r < 0) =>
        neg_pos.2 hr⟩
      simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    obtain ⟨ϑ, hϑ, hcase⟩ := G₂.polar_cases hε₂ hΨ₂ hΨ₂0 hPlaw₂ hQlaw₂ l
      (hlim l ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds))
    have he : ∀ᶠ r in (l : Filter ℝ),
        h'.1 (Ψ (r, θ)) ∉ Set.range G₂.seam ∧
          G₂.collapse (h'.1 (Ψ (r, θ))) = (h.1 ∘ Q) (polar (-r) (-θ)) := by
      have hne : ∀ᶠ r in (l : Filter ℝ), Q (polar (-r) (-θ)) ≠ p :=
        (tendsto_of_eventually_eq_polar hQ.continuous hQ0 hr (tendsto_const_nhds (x := -θ))
          (Eventually.of_forall fun _ => rfl)).eventually_ne
            fun e => G.isGlueingMap.1 (Subtype.ext e.symm)
      filter_upwards [hr.eventually (Ioo_mem_nhdsGT hε), hne] with r hr' hnep
      have hlaw := hQlaw r θ (by linarith [hr'.2]) (by linarith [hr'.1])
      have hoff : Ψ (r, θ) ∉ Set.range G.seam := fun hs =>
        hnep (hlaw.symm.trans ((G.mem_range_seam_iff _).1 hs))
      exact ⟨fun hs => hoff ((mem_range_seam_iff_of_glued G G₂ h h' hp hq hh _).1 hs),
        by rw [hh _ hoff, hlaw]; rfl⟩
    rcases hcase with ⟨ρ, hρ, he₂⟩ | he₂ | ⟨ρ, hρ, he₂⟩
    · refine absurd (tendsto_nhds_unique
        (tendsto_of_eventually_eq_polar hP₂.continuous hP₂0 hρ hϑ he₂) ?_) hpq
      exact tendsto_of_eventually_eq_polar (P := h.1 ∘ Q) (h.1.continuous.comp hQ.continuous)
        (by simp [hQ0, hq]) hr (tendsto_const_nhds (x := -θ)) (he.mono fun r hr => hr.2)
    · obtain ⟨r, hr₁, hr₂⟩ := (he.and he₂).exists
      exact absurd ⟨_, hr₂.symm⟩ hr₁.1
    · exact rayMap_eq_of_polar hdQ (hQ₂.contMDiffAt.mdifferentiableAt (by simp))
        (by simp [hQ0, hq]) hQ₂0 hB' hB₂ hr hρ tendsto_const_nhds hϑ.neg
        (he.mono fun r hr => hr.2) he₂
  have hw : Module.Ray.map (A.trans Lp) (planeRay θ) =
      rayOfNeZero ℝ (Lp v) (Lp.map_ne_zero_iff.2 hv) := by
    rw [show Module.Ray.map (A.trans Lp) (planeRay θ) =
      Module.Ray.map Lp (Module.Ray.map A (planeRay θ)) from rfl, ← hu, Module.Ray.map_apply]
  have hw' : Module.Ray.map (B.trans Lq) (planeRay (-θ)) =
      rayOfNeZero ℝ (Lq v') (Lq.map_ne_zero_iff.2 hv') := by
    rw [show Module.Ray.map (B.trans Lq) (planeRay (-θ)) =
      Module.Ray.map Lq (Module.Ray.map B (planeRay (-θ))) from rfl, ← hu', Module.Ray.map_apply]
  refine ⟨Lp v, Lp.map_ne_zero_iff.2 hv, Lq v', Lq.map_ne_zero_iff.2 hv', rfl, rfl, ?_, ?_⟩
  · rw [← hw, hfirst, hgc₂, ← hsecond, hw']
  · rw [← hw, hfirst, ← hu₂', hu₂]

end BordismB.MarkedSurface.Glueing

end

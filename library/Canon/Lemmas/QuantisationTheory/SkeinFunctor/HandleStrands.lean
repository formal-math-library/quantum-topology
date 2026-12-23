/-
The strands of the figure of a handle over the two points of a glueing.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.Bordism.SphereTorus.Glueing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.PoleDiscs
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.HandleSpace

/-!
# The strands of a handle

In the space of a handle the arc leaves the bottom over the first point of the glueing as the
vertical ribbon of this positive point would, with its colour and framing, and does so over the
second point as well, where it has run over the handle: there it follows the vertical ribbon at
all heights.  The sphere glued at its two poles has such a space.

## Main results

* `QuantisationTheory.SkeinFunctor.handleFigure_over_left`,
  `QuantisationTheory.SkeinFunctor.handleFigure_over_right`: the strands.
* `QuantisationTheory.SkeinFunctor.exists_handle_poleSphere`: a sphere with a handle.
* `QuantisationTheory.SkeinFunctor.not_isGlueingDiscs_const`: the map of rays must be conjugation.
-/

open BordismB BordismB.MarkedSurface CategoryTheory DGGPR Filter MonoidalCategory Set
open FarTopology.ConformalBlocks BordismB.SphereTorus Manifold
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

universe u

namespace QuantisationTheory.SkeinFunctor

/-- The sphere glued to itself at its two poles, which is the torus, has a handle over glueing
discs. -/
theorem exists_handle_poleSphere
    (r : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Module.RaySpace (EuclideanSpace ℝ (Fin 2)))
    (r' : FlatTorus 2 → Module.RaySpace (EuclideanSpace ℝ (Fin 2))) :
    ∃ (G : (markedPoleSphere 0 ∅ r).Glueing (northPoint 0 ∅ r) (southPoint 0 ∅ r) poleGlueingMap
        (markedTorusWith ∅ r'))
      (W : BordismB (markedPoleSphere 0 ∅ r).surface (markedTorusWith ∅ r').surface)
      (P Q : ℂ → (markedPoleSphere 0 ∅ r).surface.carrier)
      (j : ℝ → (markedPoleSphere 0 ∅ r).surface.carrier → W.carrier),
      IsGlueingDiscs (p := northPoint 0 ∅ r) (q := southPoint 0 ∅ r) poleGlueingMap P Q ∧
        IsHandleMap G W P Q j := by
  obtain ⟨G⟩ := isGlueing_markedPoleSphere_empty r r'
  obtain ⟨W, P, Q, j, hj⟩ := exists_isHandleMap G
  exact ⟨G, W, P, Q, j, hj.1, hj⟩

open FarTopology FarTopology.PoleDiscs in
/-- The discs about the poles are no glueing discs for the map of all rays to the ray of the
second pole, although it takes the ray of the first pole to that of the second. -/
theorem not_isGlueingDiscs_const :
    ¬ IsGlueingDiscs (S := twoSphere) (p := northPoint) (q := southPoint)
      (fun _ => twoSphere.ray southPoint) (poleDisc RoundSphere.pos)
      (poleDisc RoundSphere.neg) := by
  intro h
  let i : ℂ := Complex.I
  have hP : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc RoundSphere.pos) 0 i :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    (differential RoundSphere.pos).map_ne_zero_iff.2 Complex.I_ne_zero
  have hQ : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (poleDisc RoundSphere.neg) 0 (starRingEnd ℂ i) :
      EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
    (differential RoundSphere.neg).map_ne_zero_iff.2
      ((map_ne_zero _).2 Complex.I_ne_zero)
  have e : rayOfNeZero ℝ _ (mfderiv_poleDisc_ne_zero RoundSphere.neg) =
      rayOfNeZero ℝ _ hQ := (discRay_poleDisc RoundSphere.neg).symm.trans (h.2.2.2 i hP hQ)
  obtain ⟨r, -, hr⟩ := ((ray_eq_iff _ _).1 e).exists_pos_right
    (mfderiv_poleDisc_ne_zero RoundSphere.neg) hQ
  replace hr : differential RoundSphere.neg (1 : ℂ) =
      r • differential RoundSphere.neg (starRingEnd ℂ i) := hr
  rw [← map_smul] at hr
  simpa [i, Complex.ext_iff] using (differential RoundSphere.neg).injective hr

/-- Points of a figure are equal when their places and vectors are. -/
theorem figurePoint_ext {C : Type u} {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] {x y : Z}
    {a b a' b' : EuclideanSpace ℝ (Fin (2 + 1))} {V : C} (h : x = y) (ha : a = a') (hb : b = b') :
    (⟨x, a, b, V⟩ : Σ z : Z, TangentSpace (𝓡∂ (2 + 1)) z × TangentSpace (𝓡∂ (2 + 1)) z × C) =
      ⟨y, a', b', V⟩ := by
  subst h ha hb
  rfl

/-- A multiple of a vector as one of a positive multiple of it. -/
theorem smul_eq_div_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {F X : E} {b r : ℝ}
    (hr : r ≠ 0) (h : F = r • X) : b • X = (b / r) • F := by
  rw [h, smul_smul, div_mul_cancel₀ _ hr]

variable {C : Type u} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {G : S.Glueing p q c S'} {W : BordismB S.surface S'.surface}
  {P Q : ℂ → S.surface.carrier} {j : ℝ → S.surface.carrier → W.carrier}

/-- A framing vector is a positive multiple of the image of `1` under a marked disc. -/
theorem exists_framing_eq {x : S.points} (hP : IsMarkedDisc S x P) (δ : SurfaceDecoration S) :
    ∃ r : ℝ, 0 < r ∧ ((δ x).1 : EuclideanSpace ℝ (Fin 2)) =
      r • mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 (1 : ℂ) := by
  obtain ⟨hv, e⟩ := (δ x).2
  obtain ⟨hw, e'⟩ := hP.2.2.2.2.1
  exact ((ray_eq_iff hv hw).1 (e.trans e'.symm)).exists_pos_right hv hw

/-- The map of the cylinder onto the space of a handle is differentiable at each inner height. -/
theorem mdifferentiableAt_level (h : IsHandleMap G W P Q j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (x : S.surface.carrier) :
    MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (j t) x ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s x) t := by
  have hj := (h.2.2.2.2.1 t ht x).contMDiffAt.mdifferentiableAt (by simp)
  exact ⟨hj.comp x (mdifferentiableAt_const.prodMk mdifferentiableAt_id),
    hj.comp t (MDifferentiableAt.prodMk mdifferentiableAt_id mdifferentiableAt_const)⟩

/-- The differential of the coordinates about the arc, along it and across it by `1`. -/
theorem mfderiv_arcMap (h : IsHandleMap G W P Q j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (1, 0) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => arcMap j P Q (s, 0)) t (1 : ℝ) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (0, 1) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (fun z => arcMap j P Q (t, z)) 0 (1 : ℂ) := by
  have hχ := (h.2.2.2.2.2.1 (t, 0) ⟨ht, Metric.mem_ball_self one_pos⟩).contMDiffAt
    |>.mdifferentiableAt (by simp)
  have h₁ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun s : ℝ => (s, (0 : ℂ))) t
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
    ((hasFDerivAt_id t).prodMk (hasFDerivAt_const (0 : ℂ) t)).hasMFDerivAt
  have h₂ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun z : ℂ => (t, z)) 0
      ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ)) :=
    ((hasFDerivAt_const t (0 : ℂ)).prodMk (hasFDerivAt_id (0 : ℂ))).hasMFDerivAt
  refine ⟨?_, ?_⟩
  · exact (DFunLike.congr_fun (hχ.hasMFDerivAt.comp t h₁).mfderiv (1 : ℝ)).symm
  · exact (DFunLike.congr_fun (hχ.hasMFDerivAt.comp (0 : ℂ) h₂).mfderiv (1 : ℂ)).symm

/-- Below the top of the first branch the arc runs upwards over the first point. -/
theorem arcMap_left (h : IsHandleMap G W P Q j) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    arcMap j P Q (t, 0) = j t p ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (1, 0) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => j s p) t (1 : ℝ) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (0, 1) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 (1 : ℂ)) := by
  have hP := h.1.1
  obtain ⟨e₁, e₂⟩ := mfderiv_arcMap h (t := t) ⟨ht.1, by linarith [ht.2]⟩
  have hs : (fun s => arcMap j P Q (s, 0)) =ᶠ[𝓝 t] fun s => j s p := by
    filter_upwards [Iio_mem_nhds ht.2] with s hs
    simp [arcMap, le_of_lt (show s < 1 from hs), hP.1]
  refine ⟨hs.eq_of_nhds, ?_, ?_⟩
  · rw [e₁, hs.mfderiv_eq]
    rfl
  · have hf : (fun z => arcMap j P Q (t, z)) = j t ∘ P := funext fun z => by
      simp [arcMap, ht.2.le]
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) P 0 :=
      (hP.2.1 0).contMDiffAt.mdifferentiableAt (by simp)
    rw [e₂, hf]
    refine (DFunLike.congr_fun (mfderiv_comp (0 : ℂ) ((mdifferentiableAt_level h ht _).1) hd)
      (1 : ℂ)).trans ?_
    rw [hP.1]
    rfl

/-- Past the top the arc runs downwards over the second point. -/
theorem arcMap_right (h : IsHandleMap G W P Q j) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    arcMap j P Q (2 - s, 0) = j s q ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (2 - s, 0) (1, 0) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      -mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun a => j a q) s (1 : ℝ) ∧
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (2 - s, 0) (0, 1) :
        EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j s) q (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (1 : ℂ)) := by
  have hQ := h.1.2.1
  obtain ⟨e₁, e₂⟩ := mfderiv_arcMap h (t := 2 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ha : (fun a => arcMap j P Q (a, 0)) =ᶠ[𝓝 (2 - s)] (fun a => j a q) ∘ fun a => 2 - a := by
    filter_upwards [Ioi_mem_nhds (show (1 : ℝ) < 2 - s by linarith [hs.2])] with a ha
    simp [arcMap, not_le.2 (show (1 : ℝ) < a from ha), hQ.1]
  refine ⟨ha.eq_of_nhds.trans (by simp), ?_, ?_⟩
  · have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun a : ℝ => 2 - a) (2 - s)
        (-ContinuousLinearMap.id ℝ ℝ) :=
      ((hasFDerivAt_id (2 - s)).const_sub 2).hasMFDerivAt
    have hj : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun a => j a q) (2 - (2 - s)) := by
      rw [sub_sub_cancel]
      exact (mdifferentiableAt_level h hs q).2
    rw [e₁, ha.mfderiv_eq]
    refine (DFunLike.congr_fun (hj.hasMFDerivAt.comp (2 - s) hd).mfderiv (1 : ℝ)).trans ?_
    rw [sub_sub_cancel]
    exact map_neg (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun a => j a q) s) (1 : ℝ)
  · have hf : (fun z => arcMap j P Q (2 - s, z)) = (j s ∘ Q) ∘ (conj : ℂ → ℂ) := funext fun z => by
      simp [arcMap, not_le.2 (show (1 : ℝ) < 2 - s by linarith [hs.2])]
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) Q 0 :=
      (hQ.2.1 0).contMDiffAt.mdifferentiableAt (by simp)
    have hc : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (conj : ℂ → ℂ) 0
        (Complex.conjCLE : ℂ →L[ℝ] ℂ) := Complex.conjCLE.hasFDerivAt.hasMFDerivAt
    have hjQ : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (j s ∘ Q) (conj (0 : ℂ)) := by
      rw [map_zero]
      exact (mdifferentiableAt_level h hs _).1.comp _ hd
    rw [e₂, hf]
    refine (DFunLike.congr_fun (hjQ.hasMFDerivAt.comp (0 : ℂ) hc).mfderiv (1 : ℂ)).trans ?_
    rw [map_zero]
    refine (congrArg (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ (2 + 1)) (j s ∘ Q) 0)
      (show (Complex.conjCLE : ℂ →L[ℝ] ℂ) 1 = 1 from map_one (starRingEnd ℂ))).trans ?_
    refine (DFunLike.congr_fun (mfderiv_comp (0 : ℂ) ((mdifferentiableAt_level h hs _).1) hd)
      (1 : ℂ)).trans ?_
    rw [hQ.1]
    rfl

/-- Two points of the cylinder at an inner height of the second lie over one point of the space
only when they are equal. -/
theorem eq_of_level_eq (h : IsHandleMap G W P Q j) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) {x x' : S.surface.carrier} (e : j t x = j t' x') :
    t = t' ∧ x = x' :=
  ((h.2.2.2.1 t ht t' ⟨ht'.1.le, ht'.2.le⟩ x x').1 e).elim id fun e' => absurd e'.2.1 ht'.2.ne

/-- The two points of a glueing with discs differ. -/
theorem points_ne (h : IsHandleMap G W P Q j) : (p : S.surface.carrier) ≠ q := fun e =>
  Set.disjoint_left.1 h.1.2.2.1 ⟨0, h.1.1.1⟩ ⟨0, h.1.2.1.1.trans e.symm⟩

variable {δ : SurfaceDecoration S} {col : S.points → C}

/-- **Over the first point** the arc is, up to the height `1/3`, the vertical ribbon of this
point: it rises, with the colour and the framing of the point. -/
theorem handleFigure_over_left (h : IsHandleMap G W P Q j) (φ : col p ⟶ (col q)ᘁ) {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (1 / 3)) :
    {z ∈ (handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).1 | z.1 = j t p} =
      {z ∈ (verticalFigure (δ.decorate col univ) j).1 | z.1 = j t p} := by
  have hne := points_ne h
  have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨r, hr, hvec⟩ := exists_framing_eq h.1.1 δ
  obtain ⟨e₀, e₁, e₂⟩ := arcMap_left h ht'
  have hfr : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p (δ p).1 : EuclideanSpace ℝ (Fin (2 + 1))) =
      r • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (t, 0) (0, 1) := by
    rw [e₂]
    exact (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) p) hvec).trans (map_smul _ _ _)
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨_, ⟨y, hy, rfl⟩, s, hs, a, -, b, -, e, rfl⟩ | ⟨s, hs, a, ha, b, hb, e, rfl⟩) |
      ⟨s, hs, a, -, b, -, e, rfl⟩, hz⟩
    · exact absurd (Or.inl (Subtype.ext (eq_of_level_eq h ⟨hs.1.le, hs.2.le⟩ ht' hz).2)) hy
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      obtain rfl : s = t :=
        (eq_of_level_eq h ⟨hs'.1.le, hs'.2.le⟩ ht' ((arcMap_left h hs').1.symm.trans hz)).1
      refine ⟨⟨δ.mark col p, ⟨p, mem_univ _, rfl⟩, s, ht', a, ha, b / r, div_pos hb hr, e, ?_⟩, hz⟩
      exact figurePoint_ext e₀ (congrArg₂ (· • ·) (mul_one a).symm e₁)
        (congrArg₂ (· + ·) (smul_eq_div_smul hr.ne' hfr) (congrArg (e • ·) e₁))
    · refine absurd hz fun hz => ?_
      by_cases h1 : s ≤ 1
      · have := eq_of_level_eq h ⟨by linarith [hs.1], h1⟩ ht'
          (show j s (P 0) = j t p by simpa [arcMap, h1] using hz)
        linarith [this.1, hs.1, ht.2]
      · have := eq_of_level_eq h ⟨by linarith [hs.2], by linarith⟩ ht'
          (show j (2 - s) (Q 0) = j t p by simpa [arcMap, h1] using hz)
        exact hne (this.2.symm.trans h.1.2.1.1)
  · rintro ⟨⟨_, ⟨y, -, rfl⟩, s, hs, a, ha, b, hb, e, rfl⟩, hz⟩
    obtain ⟨rfl, hy⟩ := eq_of_level_eq h ⟨hs.1.le, hs.2.le⟩ ht' hz
    obtain rfl : y = p := Subtype.ext hy
    refine ⟨Or.inl (Or.inr ⟨s, ht, a, ha, b * r, mul_pos hb hr, e, ?_⟩), hz⟩
    exact figurePoint_ext e₀.symm (congrArg₂ (· • ·) (mul_one a) e₁.symm)
      (congrArg₂ (· + ·) ((congrArg (b • ·) hfr).trans (smul_smul _ _ _))
        (congrArg (e • ·) e₁.symm))

/-- **Over the second point** the arc is the vertical ribbon of this point at all heights: read
backwards it rises, with the colour and the framing of the point. -/
theorem handleFigure_over_right (h : IsHandleMap G W P Q j) (φ : col p ⟶ (col q)ᘁ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    {z ∈ (handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ).1 | z.1 = j t q} =
      {z ∈ (verticalFigure (δ.decorate col univ) j).1 | z.1 = j t q} := by
  have hne := points_ne h
  obtain ⟨r, hr, hvec⟩ := exists_framing_eq h.1.2.1 δ
  obtain ⟨e₀, e₁, e₂⟩ := arcMap_right h ht
  have hfr : (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) q (δ q).1 : EuclideanSpace ℝ (Fin (2 + 1))) =
      r • mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ (2 + 1)) (arcMap j P Q) (2 - t, 0) (0, 1) := by
    rw [e₂]
    exact (congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (j t) q) hvec).trans (map_smul _ _ _)
  ext z
  refine ⟨?_, ?_⟩
  · rintro ⟨(⟨_, ⟨y, hy, rfl⟩, s, hs, a, -, b, -, e, rfl⟩ | ⟨s, hs, a, -, b, -, e, rfl⟩) |
      ⟨s, hs, a, ha, b, hb, e, rfl⟩, hz⟩
    · exact absurd (Or.inr (Subtype.ext (eq_of_level_eq h ⟨hs.1.le, hs.2.le⟩ ht hz).2)) hy
    · have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
      exact absurd (eq_of_level_eq h ⟨hs'.1.le, hs'.2.le⟩ ht
        ((arcMap_left h hs').1.symm.trans hz)).2 hne
    · by_cases h1 : s ≤ 1
      · exact absurd (h.1.1.1.symm.trans (eq_of_level_eq h ⟨by linarith [hs.1], h1⟩ ht
          (show j s (P 0) = j t q by simpa [arcMap, h1] using hz)).2) hne
      · obtain rfl : s = 2 - t := by
          have := (eq_of_level_eq h ⟨by linarith [hs.2], by linarith⟩ ht
            (show j (2 - s) (Q 0) = j t q by simpa [arcMap, h1] using hz)).1
          linarith
        refine ⟨⟨δ.mark col q, ⟨q, mem_univ _, rfl⟩, t, ht, a, ha, b / r, div_pos hb hr, -e, ?_⟩,
          hz⟩
        exact figurePoint_ext e₀ (((congrArg ((-a) • ·) e₁).trans (neg_smul_neg
              (M := EuclideanSpace ℝ (Fin (2 + 1))) _ _)).trans
            (congrArg (· • _) (mul_one a).symm))
          (congrArg₂ (· + ·) (smul_eq_div_smul hr.ne' hfr)
            (((congrArg (e • ·) e₁).trans (smul_neg _ _)).trans (neg_smul _ _).symm))
  · rintro ⟨⟨_, ⟨y, -, rfl⟩, s, hs, a, ha, b, hb, e, rfl⟩, hz⟩
    obtain ⟨rfl, hy⟩ := eq_of_level_eq h ⟨hs.1.le, hs.2.le⟩ ht hz
    obtain rfl : y = q := Subtype.ext hy
    refine ⟨Or.inr ⟨2 - s, ⟨by linarith [ht.2], by linarith [ht.1]⟩, a, ha, b * r, mul_pos hb hr,
      -e, ?_⟩, hz⟩
    exact figurePoint_ext e₀.symm ((congrArg (· • _) (mul_one a)).trans
        ((neg_smul_neg _ _).symm.trans (congrArg ((-a) • ·) e₁.symm)))
      (congrArg₂ (· + ·) ((congrArg (b • ·) hfr).trans (smul_smul _ _ _))
        ((neg_smul_neg _ _).symm.trans (congrArg ((-e) • ·) e₁.symm)))

end QuantisationTheory.SkeinFunctor

end

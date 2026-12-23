/-
Handles carried by glued diffeomorphisms.
-/
import Canon.TopologicalTheories.ConformalBlocks.SkeinFunctor
import Canon.Lemmas.DefectTQFT.RT.MiddleRays
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueGlued
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.DiscFamily
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.Proofs.MorphismCylinder

/-!
# Handles carried by glued diffeomorphisms

A diffeomorphism of marked surfaces and one glued from it carry the space of a handle of the
first glueing to one of the second: the same space with its ends read through them, the discs
composed with the first.  The figure of the handle stays.

## Main results

* `FarTopology.ConformalBlocks.IsHandleMap.of_glued`: the carried space.
* `FarTopology.ConformalBlocks.handleFigure_of_glued`: its figure.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe u

namespace FarTopology.ConformalBlocks

variable {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
  {P Q : ℂ → S.surface.carrier}

/-- The differential of a disc followed by a diffeomorphism. -/
theorem IsMarkedDisc.mfderiv_comp_markedDiffeo {x : S.points} (hP : IsMarkedDisc S x P)
    (h : Morphism.MarkedDiffeo S T) (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (h.1 ∘ P) 0 z : EuclideanSpace ℝ (Fin 2)) =
      mfderiv (𝓡 2) (𝓡 2) h.1 (x : S.surface.carrier)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z : EuclideanSpace ℝ (Fin 2)) := by
  rw [mfderiv_comp 0 (h.1.mdifferentiable (by simp) _) ((hP.2.1 0).mdifferentiableAt (by simp)),
    hP.1]
  rfl

/-- **A disc carried by a diffeomorphism of marked surfaces.** -/
theorem IsMarkedDisc.comp_markedDiffeo {x : S.points} {y : T.points} (hP : IsMarkedDisc S x P)
    (h : Morphism.MarkedDiffeo S T) (hx : h.1 x = y) : IsMarkedDisc T y (h.1 ∘ P) := by
  obtain ⟨hne, hray⟩ := hP.2.2.2.2.1
  refine ⟨(congrArg h.1 hP.1).trans hx, fun z =>
    (hP.2.1 z).comp (K := 𝓡 2) (P := T.surface.carrier) (h.1.isLocalDiffeomorph _),
    h.1.injective.comp hP.2.2.1, (h.2.1 (P 0)).comp hP.2.2.2.1
      (h.1.mdifferentiable (by simp) _) ((hP.2.1 0).mdifferentiableAt (by simp)), ?_, ?_⟩
  · obtain ⟨hy, e⟩ := h.2.ray_eq x
    have e₀ := (Morphism.ray_congr T hx.symm y.2 hy).trans
      (e.trans ((congrArg _ hray.symm).trans (Module.Ray.map_apply _ _ _)))
    have e1 := hP.mfderiv_comp_markedDiffeo h 1
    have hne' : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (h.1 ∘ P) 0 (1 : ℂ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
      rw [e1]
      exact (h.1.mfderivToContinuousLinearEquiv Morphism.infty_ne_zero
        (x : S.surface.carrier)).toLinearEquiv.map_ne_zero_iff.2 hne
    refine ⟨hne', Eq.trans ?_ e₀.symm⟩
    exact (ray_eq_iff _ _).2 (by rw [e1]; exact SameRay.refl _)
  · rintro z ⟨w, hw⟩
    have hz : h.1.symm (z : T.surface.carrier) ∈ S.points :=
      (h.2.apply_mem_points_iff _).1 (by rw [h.1.apply_symm_apply]; exact z.2)
    have hx' := hP.2.2.2.2.2 ⟨_, hz⟩ ⟨w, by
      rw [← h.1.symm_apply_apply (P w)]
      exact congrArg h.1.symm hw⟩
    exact Subtype.ext (by rw [← hx, ← hx']; exact (h.1.apply_symm_apply _).symm)

variable (h : Morphism.MarkedDiffeo S T) (h' : Morphism.MarkedDiffeo S' T')

/-- **Discs of a glueing carried by glued diffeomorphisms.** -/
theorem IsGlueingDiscs.of_glued {G : S.Glueing p q c S'} (G₂ : T.Glueing p₂ q₂ c₂ T')
    (hp : h.1 p = p₂) (hq : h.1 q = q₂)
    (hh : ∀ y ∉ Set.range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))
    (hD : IsGlueingDiscs c P Q) : IsGlueingDiscs c₂ (h.1 ∘ P) (h.1 ∘ Q) := by
  obtain ⟨hP, hQ, hd, hc⟩ := hD
  refine ⟨hP.comp_markedDiffeo h hp, hQ.comp_markedDiffeo h hq, ?_, fun z hz hz' => ?_⟩
  · rw [range_comp, range_comp]
    exact disjoint_image_of_injective h.1.injective hd
  · have e := hP.mfderiv_comp_markedDiffeo h z
    have e' := hQ.mfderiv_comp_markedDiffeo h (starRingEnd ℂ z)
    have hv : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) P 0 z : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 =>
      hz (by rw [e, h0]; exact map_zero _)
    have hv' : (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) Q 0 (starRingEnd ℂ z) : EuclideanSpace ℝ (Fin 2)) ≠ 0 :=
      fun h0 => hz' (by rw [e', h0]; exact map_zero _)
    obtain ⟨w, hw, w', hw', ew, ew', hcw, -⟩ :=
      Glueing.exists_seam_eq_of_glued G G₂ h h' hp hq hh _ hv _ hv' (hc z hv hv')
    have e1 : rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (h.1 ∘ P) 0 z) hz = rayOfNeZero ℝ w hw := by
      congr 1
      exact e.trans ew.symm
    have e2 : rayOfNeZero ℝ (M := EuclideanSpace ℝ (Fin 2))
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (h.1 ∘ Q) 0 (starRingEnd ℂ z)) hz' = rayOfNeZero ℝ w' hw' := by
      congr 1
      exact e'.trans ew'.symm
    exact (congrArg c₂ e1).trans (hcw.trans e2.symm)

variable {W : BordismB S.surface S'.surface} {j : ℝ → S.surface.carrier → W.carrier}

/-- **The space of a handle carried by glued diffeomorphisms.** -/
theorem IsHandleMap.of_glued {G : S.Glueing p q c S'} (G₂ : T.Glueing p₂ q₂ c₂ T')
    (hp : h.1 p = p₂) (hq : h.1 q = q₂)
    (hh : ∀ y ∉ Set.range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))
    (hj : IsHandleMap G W P Q j) :
    IsHandleMap G₂ ((W.relabelIn h.1.symm h.2.1.diffeomorph_symm).relabelOut h'.1 h'.2.1)
      (h.1 ∘ P) (h.1 ∘ Q) fun t x => j t (h.1.symm x) := by
  obtain ⟨hD, hjc, hjs, hiff, hreg, harc, ⟨ε, hε, hin⟩, ⟨ε', hε', hout⟩, hopen⟩ := hj
  have hseam : ∀ y ∉ Set.range G₂.seam, h'.1.symm y ∉ Set.range G.seam ∧
      G₂.collapse y = h.1 (G.collapse (h'.1.symm y)) := fun y hy => by
    have hy' : h'.1.symm y ∉ Set.range G.seam := fun hs => hy (by
      have := (Glueing.mem_range_seam_iff_of_glued G G₂ h h' hp hq hh _).2 hs
      rwa [h'.1.apply_symm_apply] at this)
    exact ⟨hy', by rw [← hh _ hy', h'.1.apply_symm_apply]⟩
  have hPs : ∀ {R : ℂ → S.surface.carrier} z, h.1.symm (h.1 (R z)) = R z := fun z =>
    h.1.symm_apply_apply _
  have harcMap : arcMap (fun t x => j t (h.1.symm x)) (h.1 ∘ P) (h.1 ∘ Q) = arcMap j P Q :=
    funext fun v => by simp only [arcMap, Function.comp_apply, hPs]
  refine ⟨hD.of_glued h h' G₂ hp hq hh, ?_, ?_, fun t ht t' ht' x x' => ?_, fun t ht x => ?_,
    fun v hv => harcMap ▸ harc v hv, ⟨ε, hε, fun t ht x => hin t ht (h.1.symm x)⟩,
    ⟨ε', hε', fun u hu y hy hfar => ?_⟩, fun y hy z hz hz0 => ?_⟩
  · exact hjc.comp (continuous_fst.prodMk (h.1.symm.continuous.comp continuous_snd)).continuousOn
      fun v hv => ⟨hv.1, mem_univ _⟩
  · intro w _
    obtain ⟨⟨t, x⟩, ht, e⟩ := hjs (mem_univ w)
    exact ⟨(t, h.1 x), ⟨ht.1, mem_univ _⟩, by
      show j t (h.1.symm (h.1 x)) = w
      rw [h.1.symm_apply_apply]; exact e⟩
  · show j t (h.1.symm x) = j t' (h.1.symm x') ↔ _
    rw [hiff t ht t' ht']
    have key : ∀ {R : ℂ → S.surface.carrier} {a} z, h.1.symm a = R z ↔ a = h.1 (R z) :=
      fun {R a} z => ⟨fun e => by rw [← e, h.1.apply_symm_apply],
        fun e => by rw [e, h.1.symm_apply_apply]⟩
    have hinj : ∀ a b, h.1.symm a = h.1.symm b ↔ a = b := fun a b =>
      h.1.symm.injective.eq_iff
    simp only [Function.comp_apply, key, hinj]
  · exact (show IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
      (Prod.map id h.1.symm) (t, x) from
        ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr h.1.symm).isLocalDiffeomorph (t, x)).comp
      (K := 𝓡∂ (2 + 1)) (P := W.carrier) (hreg t ht (h.1.symm x))
  · obtain ⟨hy', e⟩ := hseam y hy
    show W.outCollar (Manifold.halfLineMk u, h'.1.symm y) = j (1 - u) (h.1.symm (G₂.collapse y))
    rw [e, h.1.symm_apply_apply]
    refine hout u hu _ hy' fun hm => hfar ?_
    rw [e]
    rcases hm with ⟨z, hz, hzy⟩ | ⟨z, hz, hzy⟩
    exacts [Or.inl ⟨z, hz, congrArg h.1 hzy⟩, Or.inr ⟨z, hz, congrArg h.1 hzy⟩]
  · obtain ⟨hy', e⟩ := hseam y hy
    refine ⟨fun he => ?_, fun he => ?_⟩ <;>
      rw [e] at he <;>
      show W.outEnd (h'.1.symm y) = j 1 (h.1.symm (h.1 _)) <;>
      rw [h.1.symm_apply_apply]
    · exact (hopen _ hy' z hz hz0).1 (h.1.injective he)
    · exact (hopen _ hy' z hz hz0).2 (h.1.injective he)

variable {C : Type u} {δ : SurfaceDecoration S} {δ₂ : SurfaceDecoration T} {col : S.points → C}
  {col₂ : T.points → C} {K : Set S.points} {K₂ : Set T.points}

/-- A diffeomorphism which carries colours carries the kept marked points up to positive factors
of the framings. -/
theorem sameRays_decorate [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
    (hl : ∀ x : S.points, col₂ ⟨h.1 x, (h.2.apply_mem_points_iff x).2 x.2⟩ = col x)
    (hK : ∀ x : S.points, (⟨h.1 x, (h.2.apply_mem_points_iff x).2 x.2⟩ : T.points) ∈ K₂ ↔ x ∈ K) :
    SameRays (MarkedPoint.map h.1 '' (δ.decorate col K).marks) (δ₂.decorate col₂ K₂).marks := by
  have key : ∀ x : S.points, ∃ a : ℝ, 0 < a ∧
      ((δ₂ ⟨h.1 x, (h.2.apply_mem_points_iff x).2 x.2⟩).1 : EuclideanSpace ℝ (Fin 2)) =
        a • mfderiv (𝓡 2) (𝓡 2) h.1 x (δ x).1 := fun x => by
    obtain ⟨hv, hray⟩ := (δ x).2
    obtain ⟨hy, e⟩ := h.2.ray_eq x
    obtain ⟨hw, hray'⟩ := (δ₂ ⟨h.1 x, hy⟩).2
    rw [← hray, ← hray', Module.Ray.map_apply] at e
    exact exists_pos_smul_of_ray_eq hw _ e
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    obtain ⟨a, ha, e⟩ := key x
    exact ⟨δ₂.mark col₂ _, mem_image_of_mem _ ((hK x).2 hx), rfl, rfl, hl x, a, ha, e⟩
  · rintro _ ⟨⟨y, hy⟩, hyK, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (Set.ext_iff.1 h.2.2.1 y).2 hy
    obtain ⟨a, ha, e⟩ := key ⟨x, hx⟩
    exact ⟨MarkedPoint.map h.1 (δ.mark col ⟨x, hx⟩),
      ⟨_, ⟨⟨x, hx⟩, (hK ⟨x, hx⟩).1 hyK, rfl⟩, rfl⟩, rfl, rfl, (hl ⟨x, hx⟩).symm, a⁻¹,
      inv_pos.2 ha, (inv_smul_smul₀ ha.ne' _).symm.trans (congrArg (a⁻¹ • ·) e.symm)⟩

variable [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The figure of a handle sees the morphism on the arc up to equalities of the colours. -/
theorem handleFigure_eqToHom {D : DecoratedSurface C} {Z : Type} [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] (j : ℝ → D.surface.carrier → Z)
    (P Q : ℂ → D.surface.carrier) {V V' V₁ V₁' : C} (φ : V ⟶ V'ᘁ) (e : V₁ = V) (e' : V' = V₁') :
    handleFigure D j P Q
        (eqToHom e ≫ φ ≫ eqToHom (congrArg (fun X : C => Xᘁ) e') : V₁ ⟶ V₁'ᘁ) =
      handleFigure D j P Q φ := by
  subst e e'
  simp

/-- **The figure of a carried handle** is that of the handle. -/
theorem handleFigure_of_glued {G : S.Glueing p q c S'} (hj : IsHandleMap G W P Q j)
    (hp : h.1 p = p₂) (hq : h.1 q = q₂)
    (hl : ∀ x : S.points, col₂ ⟨h.1 x, (h.2.apply_mem_points_iff x).2 x.2⟩ = col x)
    {V V' : C} (φ : V ⟶ V'ᘁ) :
    handleFigure (δ₂.decorate col₂ {p₂, q₂}ᶜ) (fun t x => j t (h.1.symm x)) (h.1 ∘ P) (h.1 ∘ Q)
        φ = handleFigure (δ.decorate col {p, q}ᶜ) j P Q φ := by
  obtain ⟨-, -, -, -, hreg, -, -, -, -⟩ := hj
  have harcMap : arcMap (fun t x => j t (h.1.symm x)) (h.1 ∘ P) (h.1 ∘ Q) = arcMap j P Q :=
    funext fun v => by simp only [arcMap, Function.comp_apply, h.1.symm_apply_apply]
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : T.surface.carrier,
      MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (fun x => j t (h.1.symm x)) y := fun t ht y =>
    (((hreg t ht (h.1.symm y)).mdifferentiableAt (by simp)).comp (h.1.symm y)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).comp y
        (h.1.symm.mdifferentiable (by simp) y)
  have hv : verticalFigure (δ₂.decorate col₂ {p₂, q₂}ᶜ) (fun t x => j t (h.1.symm x)) =
      verticalFigure (δ.decorate col {p, q}ᶜ) j := by
    have hr := sameRays_decorate (δ := δ) (δ₂ := δ₂) (K := {p, q}ᶜ) (K₂ := {p₂, q₂}ᶜ) h hl
      fun x => by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, Subtype.ext_iff]
        have hinj : ∀ a b, h.1 a = h.1 b ↔ a = b := fun a b => h.1.injective.eq_iff
        simp only [← hp, ← hq, hinj]
    rw [← verticalFigure_withMarks (T := δ₂.decorate col₂ {p₂, q₂}ᶜ)
      ((δ.decorate col {p, q}ᶜ).finite_marks.image _)
      (rayTarget (S := δ.decorate col {p, q}ᶜ) (δ₂.decorate col₂ {p₂, q₂}ᶜ) h.1).injOn_pt
      hr.symm]
    refine (verticalFigure_rayTarget (S := δ.decorate col {p, q}ᶜ)
      (S' := δ₂.decorate col₂ {p₂, q₂}ᶜ) h.1 _ hd).trans ?_
    exact congrArg _ (funext fun t => funext fun x => congrArg (j t) (h.1.symm_apply_apply x))
  simp only [handleFigure, hv]
  erw [harcMap]
  rfl

end FarTopology.ConformalBlocks

end

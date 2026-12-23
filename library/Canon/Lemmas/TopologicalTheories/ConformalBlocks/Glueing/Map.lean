/-
Glueing of morphisms on the sewn sections.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapFrameLimit
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapPinch
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.MapTensor
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Adapted
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.Existence
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueImage

/-!
# Glued morphisms respect sewing

A morphism glued from morphisms carries sewn sections to sewn sections, summand by summand: at
plumbed curves both sides are push-forwards of one sewn series, and their factors agree in the
limit, as the frame exponent of glued subgroups tends to that of the subgroups which are glued.

## Main results

* `FarTopology.ConformalBlocks.isSectionImage_of_isGluedMorphism`.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory CFT Filter
open ModularFunctor (LabelSet)
open scoped Manifold Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- Carrying a pulled-back subgroup forward gives it back. -/
theorem push_push_symm {S T : MarkedSurface} (φ : Morphism.MarkedDiffeo S T)
    (L : Submodule ℤ (singularCohomologyB ℤ T.surface.carrier ℤ 1)) :
    Morphism.push (Quot.mk _ φ)
        (Morphism.push (Quot.mk _ (⟨φ.1.symm, φ.2.symm⟩ : Morphism.MarkedDiffeo T S)) L) = L := by
  ext x
  exact iff_of_eq (congrArg (fun y => y ∈ L)
    (pullClass_pullClass_symm (⟨φ.1.symm, φ.2.symm⟩ : Morphism.MarkedDiffeo T S) x))

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- The action of a morphism on the ghost theory at an image of a curve is that of the frame exponent
there, from the first subgroup to the pull-back of the second. -/
theorem ghostFactor_of_isImage {X Y : Labeled (LevelLabel hN K)} (f : X ⟶ Y)
    {φ : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface}
    (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) {m : ℕ}
    {c : PointedCurve X.toMarkedSurface m} {c' : PointedCurve Y.toMarkedSurface m}
    (hc : PointedCurve.IsImage φ c c') {Λ : ℂ}
    (hΛ : letI := c.complexStructure.chartedSpace
      IsFrameExponent X.toMarkedSurface.surface X.toMarkedSurface.lagrangian
        (Morphism.push (Quot.mk _
          (⟨φ.1.symm, φ.2.symm⟩ : Morphism.MarkedDiffeo Y.toMarkedSurface X.toMarkedSurface))
          Y.toMarkedSurface.lagrangian) Λ) :
    ghostFactor (centralCharge N K / 2) f.toMorphism c' =
      frameFactor (centralCharge N K) Λ f.toMorphism.weight := by
  have e := hc.isFrameExponent hΛ
  rw [push_push_symm, hφ] at e
  rw [ghostFactor_eq _ e, frameFactor]
  congr 1
  ring

/-- At the image of a curve the image of a section is the multiple by the scalar of the
push-forward. -/
theorem IsSectionImage.apply_eq {X Y : Labeled (LevelLabel hN K)} {f : X ⟶ Y}
    {Φ : sectionSpace X} {Ψ : sectionSpace Y} (h : IsSectionImage f Φ Ψ)
    {φ : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface}
    (hφ : Quot.mk _ φ = f.toMorphism.isotopyClass) {m : ℕ}
    {c : PointedCurve X.toMarkedSurface m} {c' : PointedCurve Y.toMarkedSurface m} {z : ℂ}
    (hc : PointedCurve.IsImage φ c c')
    (hz : ghostFactor (centralCharge N K / 2) f.toMorphism c' = z) :
    Ψ.1 m c' = z • pushForm hN φ (labelWeight X) (labelWeight Y)
      (fun x => congrArg LevelLabel.weight (f.preservesLabels φ hφ x)) (Φ.1 m c) :=
  hz ▸ ((isPushforward_iff _).1 (h φ hφ m c c' hc)).trans (map_smul _ _ _)

/-- Sections with the multiples which two relations give agree at a curve. -/
theorem smul_eq_smul_of_apply_eq {X : Labeled (LevelLabel hN K)} {m : ℕ}
    (hev : ∀ Φ : sectionSpace X, ∀ c : PointedCurve X.toMarkedSurface m, Φ.1 m c = 0 → Φ = 0)
    {Φ Φ' : sectionSpace X} {c : PointedCurve X.toMarkedSurface m} {a b w : ℂ}
    {P : Module.Dual ℂ (StateSpace hN (labelWeight X) m)} (h : a • Φ.1 m c = b • P)
    (h' : Φ'.1 m c = w • P) : (w * a) • Φ = b • Φ' := by
  refine sub_eq_zero.1 (hev _ c ?_)
  show (w * a) • Φ.1 m c - b • Φ'.1 m c = 0
  rw [mul_smul, h, h', smul_comm, sub_self]

/-- Numbers whose multiples by two sewing factors and by scalars near a given one agree at
arbitrarily small parameters are equal. -/
theorem eq_of_eventually_frameFactor_mul (cc Λ : ℂ) (s : ℤ) {h₁ h₂ : ℂ → ℂ}
    (hh₁ : IsSewingFactor h₁) (hh₂ : IsSewingFactor h₂) {a b : ℂ}
    (H : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ Λ' : ℂ, ‖Λ' - Λ‖ < ε ∧
      frameFactor cc Λ' s * h₁ t * a = h₂ t * frameFactor cc Λ s * b) : a = b := by
  let P : ℂ × ℂ × ℂ → ℂ := fun v =>
    frameFactor cc v.1 s * v.2.1 * a - v.2.2 * frameFactor cc Λ s * b
  suffices h0 : P (Λ, 1, 1) = 0 by
    simp only [P, mul_one, one_mul] at h0
    exact mul_left_cancel₀ (Complex.exp_ne_zero _) (sub_eq_zero.1 h0)
  by_contra h0
  have hP : Continuous P := by
    unfold P frameFactor
    fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hP.continuousAt.eventually_ne h0)
  have hnear : ∀ {w : ℂ → ℂ}, IsSewingFactor w → ∀ᶠ t : ℝ in 𝓝[>] 0, dist (w t) 1 < ε := by
    intro w hw
    have := (hw.1.continuousAt.tendsto.comp
      (by simpa using Complex.continuous_ofReal.tendsto 0)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [hw.2] at this
    exact this.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨t, ⟨Λ', hΛ', heq⟩, ht₁, ht₂⟩ :=
    ((H ε hε).and ((hnear hh₁).and (hnear hh₂))).exists
  refine hball (y := (Λ', h₁ t, h₂ t)) ?_ (sub_eq_zero.2 heq)
  simp only [dist_eq_norm] at ht₁ ht₂ ⊢
  exact max_lt hΛ' (max_lt ht₁ ht₂)

/-- A diffeomorphism of the surfaces which are glued, below one which preserves labels, preserves
the labels of each label at the two points. -/
theorem label_apply_of_collapse {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {g₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
    (G : S.Glueing p q g S') (G₂ : T.Glueing p₂ q₂ g₂ T')
    {h : Morphism.MarkedDiffeo S T} {h' : Morphism.MarkedDiffeo S' T'}
    (hp : h.1 p = p₂) (hq : h.1 q = q₂)
    (hh : ∀ y ∉ Set.range G.seam, G₂.collapse (h'.1 y) = h.1 (G.collapse y))
    {l : S'.points → LevelLabel hN K} {l₂ : T'.points → LevelLabel hN K}
    (hl : ∀ y, l₂ (markedEquiv h' y) = l y) (μ : LevelLabel hN K) (x : S.points) :
    G₂.label l₂ μ (markedEquiv h x) = G.label l μ x := by
  by_cases hx : x = p
  · subst hx
    rw [G.label_left, show markedEquiv h x = p₂ from Subtype.ext hp, G₂.label_left]
  by_cases hx' : x = q
  · subst hx'
    rw [G.label_right, show markedEquiv h x = q₂ from Subtype.ext hq, G₂.label_right]
  obtain ⟨y, hy, -⟩ := G.existsUnique_collapse_eq x hx hx'
  rw [G.label_collapse l μ y x hy, G₂.label_collapse l₂ μ (markedEquiv h' y) _
    ((hh y ((G.mem_points_iff _).1 y.2).1).trans (congrArg h.1 hy)), hl]

variable
  (E : ∀ {S S' : MarkedSurface} {p q : S.points}
    {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    (_ : S.Glueing p q g S') (l : S'.points → LevelLabel hN K),
    sectionSpace (Labeled.mk S' l) ≃ₗ[ℂ]
      ∀ μ, sectionSpace (Labeled.mk S (Glueing.label ‹_› l μ)))

/-- **A morphism glued from morphisms carries sewn sections to sewn sections summand by
summand.** -/
theorem isSectionImage_of_isGluedMorphism (γ : SewingFamily hN K)
    (hE : ∀ {S S' : MarkedSurface} {p q : S.points}
      {g : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
        Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
      (G : S.Glueing p q g S') (m : ℕ) (c : PointedCurve S m), c.IsAdapted g →
      IsSewnNear G γ c (fun i : Σ l, sectionSpace (Labeled.mk S' l) => i.1)
        (fun i => i.2.1) fun i μ => (E G i.1 i.2 μ).1)
    (hev : ∀ {X : Labeled (LevelLabel hN K)} {m : ℕ}
      (c : PointedCurve X.toMarkedSurface m) (Φ : sectionSpace X), Φ.1 m c = 0 → Φ = 0)
    {S S' T T' : MarkedSurface} {p q : S.points} {p₂ q₂ : T.points}
    {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
    {c₂ : Module.RaySpace (TangentSpace (𝓡 2) (p₂ : T.surface.carrier)) →
      Module.RaySpace (TangentSpace (𝓡 2) (q₂ : T.surface.carrier))}
    (G : S.Glueing p q c S') (G₂ : T.Glueing p₂ q₂ c₂ T') (l : S'.points → LevelLabel hN K)
    (l₂ : T'.points → LevelLabel hN K) (f' : Labeled.mk S' l ⟶ Labeled.mk T' l₂)
    (f : ∀ μ, Labeled.mk S (G.label l μ) ⟶ Labeled.mk T (G₂.label l₂ μ))
    (hf : ∀ μ, G.IsGluedMorphism G₂ (f μ).toMorphism f'.toMorphism)
    (Φ : sectionSpace (Labeled.mk S' l)) (Ψ : sectionSpace (Labeled.mk T' l₂))
    (himg : IsSectionImage f' Φ Ψ) (μ : LevelLabel hN K) :
    IsSectionImage (f μ) (E G l Φ μ) (E G₂ l₂ Ψ μ) := by
  obtain ⟨hw, h, h', hhc, hh'c, hp, hq, hh⟩ := hf μ
  let s : ℤ := f'.toMorphism.weight
  have hlab := label_apply_of_collapse G G₂ hp hq hh
    (fun y => f'.preservesLabels h' hh'c y)
  let F : ∀ ν, Labeled.mk S (G.label l ν) ⟶ Labeled.mk T (G₂.label l₂ ν) := fun ν =>
    ⟨⟨Quot.mk _ h, s⟩, Morphism.preservesLabels_of_mk h rfl (hlab ν)⟩
  have hF : f μ = F μ :=
    Labeled.Hom.ext (show (f μ).toMorphism = ⟨Quot.mk _ h, s⟩ from
      congrArg₂ Morphism.mk hhc.symm hw.symm)
  choose Ξ hΞ using fun ν => (existsUnique_isSectionImage (F ν) (E G l Φ ν)).exists
  suffices e : E G₂ l₂ Ψ = Ξ from hF.symm ▸ congrFun e μ ▸ hΞ μ
  obtain ⟨Ψ₀, hΨ₀⟩ := (E G₂ l₂).surjective Ξ
  subst hΨ₀
  suffices e : Ψ = Ψ₀ from congrArg _ e
  -- the curves and the subgroups
  obtain ⟨m, k, hk, hkp⟩ := PointedCurve.exists_isAdapted G
  have hd : PointedCurve.IsImage h k (k.image h) := k.isImage_image h
  have hdad := hk.of_isImage G G₂ h' hp hq hh hd
  obtain ⟨k₀, hk₀, hk₀p, hk₀k, hplumb⟩ :=
    PointedCurve.exists_restriction_isPlumbed_image G G₂ h' hp hq hh hd hk
  have hcomp : Morphism.MarkedDiffeo.trans ⟨_, Morphism.isMarkedDiffeo_refl S⟩ h = h :=
    Subtype.ext (Diffeomorph.ext fun _ => rfl)
  have hd₀ : PointedCurve.IsImage h k₀ (k.image h) := hcomp ▸ hk₀k.trans hd
  have hA := S.isIntegralLagrangian
  have hB := isCupLagrangian_push
    (Quot.mk _ (⟨h.1.symm, h.2.symm⟩ : Morphism.MarkedDiffeo T S)) T.isIntegralLagrangian
  obtain ⟨n, R, hR⟩ := exists_isPeriodRatio k₀.complexStructure hA hB
  let Λ : ℂ := frameExponent R
  have hΛ : (letI := k₀.complexStructure.chartedSpace
      IsFrameExponent S.surface S.lagrangian (Morphism.push
        (Quot.mk _ (⟨h.1.symm, h.2.symm⟩ : Morphism.MarkedDiffeo T S)) T.lagrangian) Λ) :=
    hR.isFrameExponent k₀.complexStructure hA hB
  have hz := fun ν => ghostFactor_of_isImage (F ν) (φ := h) rfl hd₀ hΛ
  have hpush := fun ν => (hΞ ν).apply_eq (φ := h) rfl hd (hz ν)
  -- a relation at small parameters
  obtain ⟨h₁, hh₁, hev₁⟩ := hE G m k hk
  obtain ⟨h₂, hh₂, hev₂⟩ := hE G₂ m (k.image h) hdad
  have hkey : ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ Λ' : ℂ, ‖Λ' - Λ‖ < ε ∧
      (frameFactor (centralCharge N K) Λ' s * h₁ t) • Ψ₀ =
        (h₂ t * frameFactor (centralCharge N K) Λ s) • Ψ := by
    intro ε hε
    obtain ⟨U, hU, hpU, hqU, hlim'⟩ :=
      exists_isOpen_norm_frameExponent_sub_lt G k₀.complexStructure hA hB hΛ hε
    filter_upwards [hev₁, hev₂, PointedCurve.eventually_exists_isPlumbed_outside G k₀ hk₀
      (fun x => hk₀p.symm ▸ hkp x) hU hpU hqU]
      with t H H₂ ⟨k', hk', hol⟩
    obtain ⟨hk'', hd''⟩ := hplumb t k' hk'
    have hd' : PointedCurve.IsImage h' k' (k'.image h') := k'.isImage_image h'
    have hA' := S'.isIntegralLagrangian
    have hB' := isCupLagrangian_push
      (Quot.mk _ (⟨h'.1.symm, h'.2.symm⟩ : Morphism.MarkedDiffeo T' S')) T'.isIntegralLagrangian
    obtain ⟨n', R', hR'⟩ := exists_isPeriodRatio k'.complexStructure hA' hB'
    have hΛ' : (letI := k'.complexStructure.chartedSpace
        IsFrameExponent S'.surface S'.lagrangian (Morphism.push
          (Quot.mk _ (⟨h'.1.symm, h'.2.symm⟩ : Morphism.MarkedDiffeo T' S')) T'.lagrangian)
          (frameExponent R')) :=
      hR'.isFrameExponent k'.complexStructure hA' hB'
    refine ⟨frameExponent R', hlim' k'.complexStructure hol G.lagrangian_eq
      (G.push_symm_lagrangian_eq G₂ h h' hp hq hh) hA' hB' hΛ', ?_⟩
    exact smul_eq_smul_of_apply_eq (fun W e => hev e W)
      ((H ⟨l, Φ⟩).smul_eq_pushForm hp hq hh (fun ν x => congrArg LevelLabel.weight (hlab ν x))
        (fun y => congrArg LevelLabel.weight (f'.preservesLabels h' hh'c y))
        (H₂ ⟨l₂, Ψ₀⟩) hk'' (hd'' _ hd') hpush)
      (himg.apply_eq hh'c hd' (ghostFactor_of_isImage f' hh'c hd' hΛ'))
  -- in the limit the factors agree
  refine Subtype.ext (funext fun x => funext fun e => LinearMap.ext fun u => Eq.symm ?_)
  refine eq_of_eventually_frameFactor_mul (centralCharge N K) Λ s hh₁ hh₂ fun ε hε =>
    (hkey ε hε).mono fun t ⟨Λ', hΛ', heq⟩ => ⟨Λ', hΛ', ?_⟩
  exact congrArg (fun W : sectionSpace (Labeled.mk T' l₂) => W.1 x e u) heq

end FarTopology.ConformalBlocks

end

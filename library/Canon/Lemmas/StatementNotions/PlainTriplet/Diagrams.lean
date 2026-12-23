/-
Two diagrams of genus two that differ by a handle slide, with crossings.
-/
import Canon.Lemmas.HandleCalculus.DiagramModels.SlideMove
import Canon.Lemmas.Jordan.TorusCoordinates
import Canon.Lemmas.Manifold3.AttachingCirclesArcMove
import Canon.Lemmas.Manifold3.HeegaardCode
import Canon.Lemmas.StatementNotions.PlainTriplet.Annulus
import Canon.Lemmas.StatementNotions.PlainTriplet.RadialPush

/-!
# A handle slide that removes crossings

The curves of the second and third colour about the first hole of the handle slide of
`HandleCalculus.DiagramModels.isHandleSlide_slidDiagram` are pushed over the curve of the first
colour.  Before the slide the three curves about that hole cross pairwise twice; the slid curve
meets none of them.

## Main definitions and results

* `StatementNotions.PlainTriplet.pushedCurve`: the curves.
* `StatementNotions.PlainTriplet.before`, `StatementNotions.PlainTriplet.after`: the diagrams.
* `StatementNotions.PlainTriplet.isHandleSlide_after`: the slide.
-/

open Set Metric Function
open Surface (standard)
open HandleCalculus.DiagramModels
open scoped Manifold ContDiff Real

noncomputable section

namespace StatementNotions.PlainTriplet

/-- The curves of the last two colours about the first hole are pushed. -/
def pushedCurve (γ : Fin 3 → Fin 2 → Circle → standard 2) (c : Fin 3) (i : Fin 2) :
    Circle → standard 2 :=
  if c ≠ 0 ∧ i = 0 then radialCurve (waveRadius c) else γ c i

variable {γ : Fin 3 → Fin 2 → Circle → standard 2}

theorem slideCurve_zero (c : Fin 3) :
    slideCurve c 0 = radialCurve fun _ => 1 / 4 + (c : ℕ) / 100 := by
  funext u
  simp [slideCurve, radialCurve]

/-- The curves about the second hole are circles in the coordinates. -/
theorem exists_slideCurve_one (c : Fin 3) (u : Circle) : ∃ v ∈ pantsDomain,
    slideCurve c 1 u = pantsSheet v ∧ ‖v - 1‖ = 1 / 4 + (c : ℕ) / 100 := by
  have hc2 : ((c : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ c.2
  have hc0 : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
  refine ⟨_, profile_pos_of_mem_discWithHoles (circle_mem_discWithHoles (k := 1)
    (r := 1 / 4 + (c : ℕ) / 100) (.inl ⟨by linarith, by linarith⟩) u), rfl, ?_⟩
  have h0 : (0 : ℝ) ≤ 1 / 4 + (c : ℕ) / 100 := by positivity
  rw [Fin.val_one, Nat.cast_one, add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one,
    Complex.norm_real, Real.norm_of_nonneg h0]

/-- Different points of the coordinates go to different points of the surface. -/
theorem pantsSheet_injOn : InjOn pantsSheet (pantsDomain : Set ℂ) := fun v hv w hw h => by
  rw [← pantsInv_pantsSheet hv, h, pantsInv_pantsSheet hw]

/-- The slid curve is the outer circle. -/
theorem exists_slidCurve_zero (u : Circle) : ∃ v ∈ pantsDomain,
    slidCurve 0 0 u = pantsSheet v ∧ ‖v‖ = 3 := by
  refine ⟨3 * (u : ℂ), ?_, if_pos ⟨rfl, rfl⟩, by simp [Circle.norm_coe]⟩
  have h := profile_pos_of_mem_discWithHoles (circle_mem_discWithHoles (k := 0) (.inr ⟨rfl, rfl⟩) u)
  rw [show (((0 : Fin 2) : ℕ) : ℂ) + ((3 : ℝ) : ℂ) * u = 3 * (u : ℂ) by simp] at h
  exact h

/-- The curves about the first hole that are not slid. -/
theorem pushedCurve_zero {c : Fin 3} (h : c = 0 → γ = slideCurve) :
    pushedCurve γ c 0 = radialCurve (waveRadius c) := by
  by_cases h0 : c = 0
  · rw [pushedCurve, if_neg fun h => h.1 h0, h h0, slideCurve_zero, h0]
    congr
    funext z
    simp [waveRadius]
  · exact if_pos ⟨h0, rfl⟩

/-- Where a curve lies in the coordinates. -/
theorem exists_plane (hγ : γ = slideCurve ∨ γ = slidCurve) (c : Fin 3) (i : Fin 2) (u : Circle) :
    ∃ v ∈ pantsDomain, pushedCurve γ c i u = pantsSheet v ∧
      ((i = 0 ∧ (c = 0 → γ = slideCurve) ∧ pushedCurve γ c i = radialCurve (waveRadius c) ∧
          v = waveRadius c u * (u : ℂ)) ∨
        (i = 1 ∧ ‖v - 1‖ = 1 / 4 + (c : ℕ) / 100) ∨ (c = 0 ∧ ‖v‖ = 3)) := by
  by_cases hi : i = 0
  · subst hi
    by_cases hc : c = 0 ∧ γ = slidCurve
    · obtain ⟨rfl, rfl⟩ := hc
      obtain ⟨v, hv, hvu, hn⟩ := exists_slidCurve_zero u
      exact ⟨v, hv, (congrFun (if_neg fun h => h.1 rfl) u).trans hvu, .inr (.inr ⟨rfl, hn⟩)⟩
    · have h0 : c = 0 → γ = slideCurve := fun h0 => hγ.resolve_right fun h => hc ⟨h0, h⟩
      have e := pushedCurve_zero h0
      exact ⟨_, annulus_subset (wave_mem c u), congrFun e u, .inl ⟨rfl, h0, e, rfl⟩⟩
  · obtain rfl := Fin.eq_one_of_ne_zero i hi
    obtain ⟨v, hv, hvu, hn⟩ := exists_slideCurve_one c u
    refine ⟨v, hv, Eq.trans ?_ hvu, .inr (.inl ⟨rfl, hn⟩)⟩
    rw [pushedCurve, if_neg fun h => hi h.2]
    rcases hγ with rfl | rfl
    exacts [rfl, if_neg fun h => hi h.2]

/-- **Two curves of different colours** meet only if they are two of the pushed circles. -/
theorem eq_of_pushedCurve_eq (hγ : γ = slideCurve ∨ γ = slidCurve) {c c' : Fin 3} (hc : c ≠ c')
    {i j : Fin 2} {u u' : Circle} (h : pushedCurve γ c i u = pushedCurve γ c' j u') :
    i = 0 ∧ j = 0 ∧ u = u' ∧ waveRadius c u = waveRadius c' u ∧
      (c = 0 ∨ c' = 0 → γ = slideCurve) ∧ pushedCurve γ c i = radialCurve (waveRadius c) ∧
        pushedCurve γ c' j = radialCurve (waveRadius c') := by
  obtain ⟨v, hv, hvu, hcase⟩ := exists_plane hγ c i u
  obtain ⟨w, hw, hwu, hcase'⟩ := exists_plane hγ c' j u'
  obtain rfl := pantsSheet_injOn hv hw (hvu.symm.trans (h.trans hwu))
  have hlt : ∀ c : Fin 3, (1 / 4 + (c : ℕ) / 100 : ℝ) ≤ 3 / 10 := fun c => by
    have hc2 : ((c : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ c.2
    linarith
  have hsmall : ∀ (c : Fin 3) (u : Circle), v = waveRadius c u * (u : ℂ) → ‖v‖ < 3 / 10 :=
    fun c u h => h ▸ (wave_mem c u).2
  have h1 := norm_sub_norm_le (1 : ℂ) v
  have h2 := norm_sub_norm_le v 1
  rw [norm_one, norm_sub_rev] at h1
  rw [norm_one] at h2
  rcases hcase with ⟨hi, h0, e, he⟩ | ⟨-, hn⟩ | ⟨h0, hn⟩ <;>
    rcases hcase' with ⟨hj, h0', e', he'⟩ | ⟨-, hn'⟩ | ⟨h0', hn'⟩
  · have hr : waveRadius c u = waveRadius c' u' := by
      rw [← norm_radial (waveRadius_pos c), ← norm_radial (waveRadius_pos c'), ← he, ← he']
    have hu : u = u' := Circle.ext (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (waveRadius_pos c u).ne') (he.symm.trans (he'.trans (by rw [hr]))))
    exact ⟨hi, hj, hu, hu ▸ hr, fun h => h.elim h0 h0', e, e'⟩
  · linarith [hsmall c u he, hlt c']
  · linarith [hsmall c u he]
  · linarith [hsmall c' u' he', hlt c]
  · exact absurd (Fin.ext (by exact_mod_cast (by linarith : ((c : ℕ) : ℝ) = (c' : ℕ)))) hc
  · linarith [hlt c]
  · linarith [hsmall c' u' he']
  · linarith [hlt c']
  · exact absurd (h0.trans h0'.symm) hc

/-- The curves are carried by an isotopy for each colour. -/
theorem exists_push (c : Fin 3) : ∃ h : unitInterval → standard 2 ≃ₜ standard 2,
    Continuous (fun p : unitInterval × standard 2 => h p.1 p.2) ∧ h 0 = Homeomorph.refl _ ∧
      ∀ γ, γ = slideCurve ∨ γ = slidCurve → ∀ i, pushedCurve γ c i = h 1 ∘ γ c i := by
  by_cases hc : c = 0
  · exact ⟨fun _ => Homeomorph.refl _, continuous_snd, rfl, fun γ _ i => by simp [pushedCurve, hc]⟩
  have hc2 : ((c : ℕ) : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ c.2
  have hc0 : (0 : ℝ) ≤ (c : ℕ) := Nat.cast_nonneg _
  have hw := width_pos
  have hw' := width_le
  obtain ⟨K, hK, hK0, hK1, hfix⟩ := exists_isotopy_rays (a := 1 / 4 - 3 / 2 * width)
    (b := 29 / 100) (ρ := fun _ => 1 / 4 + (c : ℕ) / 100) (by linarith) continuous_const
    (contDiff_waveRadius c).continuous (fun _ _ => ⟨by linarith, by linarith⟩) fun u hu => by
      have := waveRadius_mem c ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hA : ∀ z ∈ closedBall (0 : ℂ) (29 / 100) \ ball 0 (1 / 4 - 3 / 2 * width), z ∈ annulus :=
    fun z hz => ⟨by linarith [not_lt.1 (mt mem_ball_zero_iff.2 hz.2)],
      by linarith [mem_closedBall_zero_iff.1 hz.1]⟩
  obtain ⟨h, hh, h0, himg⟩ := Jordan.exists_isotopy_conjugate pantsDiffeomorph.open_target
    (j := pantsSheet) (k := pantsInv) (E := pantsDomain)
    pantsDiffeomorph.contMDiffOn_toFun.continuousOn
    pantsDiffeomorph.contMDiffOn_invFun.continuousOn pantsDiffeomorph.map_source'
    pantsDiffeomorph.map_target' pantsDiffeomorph.left_inv' pantsDiffeomorph.right_inv' hK hK0
    ((isCompact_closedBall 0 _).diff isOpen_ball) (fun z hz => annulus_subset (hA z hz))
    fun t z hz => hfix t z (by
      by_contra hcon
      push Not at hcon
      exact hz ⟨mem_closedBall_zero_iff.2 hcon.2.le, fun h =>
        hcon.1.not_gt (mem_ball_zero_iff.1 h)⟩)
  refine ⟨h, hh, h0, fun γ hγ i => ?_⟩
  have e : γ c i = slideCurve c i := by
    rcases hγ with rfl | rfl
    exacts [rfl, funext fun u => if_neg fun h => hc h.1]
  have hpt : ∀ v ∈ pantsDomain, h 1 (pantsSheet v) = pantsSheet (K 1 v) := fun v hv => by
    simpa using himg 1 {v} (singleton_subset_iff.2 hv)
  funext u
  rw [pushedCurve, e, comp_apply]
  by_cases hi : i = 0
  · have hr : ((1 / 4 + (c : ℕ) / 100 : ℝ) : ℂ) * (u : ℂ) ∈ pantsDomain := by
      refine annulus_subset ?_
      rw [annulus, mem_ofPred_eq, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      constructor <;> linarith
    rw [if_pos ⟨hc, hi⟩, hi, slideCurve_zero, radialCurve, radialCurve, hpt _ hr,
      hK1 u (Circle.norm_coe u)]
  · obtain rfl := Fin.eq_one_of_ne_zero i hi
    obtain ⟨v, hv, hvu, hn⟩ := exists_slideCurve_one c u
    have h1 := norm_sub_norm_le (1 : ℂ) v
    rw [norm_one, norm_sub_rev] at h1
    rw [if_neg fun h => hi h.2, hvu, hpt v hv, hfix 1 v (.inr (by linarith))]

/-- A Heegaard diagram stays one when the first system is moved by an isotopy of the surface. -/
theorem isHeegaardDiagram_isotopy {M S : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace S] {g : ℕ} {H₁ H₂ : Set M} {j : S → M} (hj : Topology.IsEmbedding j)
    (hr : range j = H₁ ∩ H₂) {α : Fin g → Circle → S} {β : Fin g → Circle → M}
    (h : Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ α i) β)
    {Φ : unitInterval → S ≃ₜ S} (hΦ : Continuous fun p : unitInterval × S => Φ p.1 p.2)
    (h0 : Φ 0 = Homeomorph.refl S) :
    Manifold3.IsHeegaardDiagram g H₁ H₂ (fun i => j ∘ Φ 1 ∘ α i) β := by
  let e : S ≃ₜ ↥(H₁ ∩ H₂) := hj.toHomeomorph.trans (Homeomorph.setCongr hr)
  have he : ∀ x, (e x : M) = j x := fun _ => rfl
  refine h.map_lower_isotopy (Ψ := fun p => e (Φ (unitInterval.symm p.1) (e.symm p.2))) ?_
    (fun t => e.bijective.comp ((Φ (unitInterval.symm t)).bijective.comp e.symm.bijective))
    (fun y => ?_)
    (fun i => ?_) fun i => ?_
  · fun_prop
  · simp [h0]
  · exact hj.comp ((Φ 1).isEmbedding.comp (hj.of_comp_iff.1 (h.lower_isEmbedding i)))
  · simp only [unitInterval.symm_zero, range_comp]
    ext x
    constructor
    · rintro ⟨-, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨e y, by rw [mem_preimage, he]; exact mem_image_of_mem j hy,
        by simp only [e.symm_apply_apply, he]⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ := hy
      have hy' : e.symm y = z := e.injective (Subtype.ext (by rw [e.apply_symm_apply, he, hzy]))
      exact ⟨Φ 1 z, mem_image_of_mem _ hz, by simp only [hy', he]⟩

/-- The curves form a trisection diagram. -/
theorem areDiagramCurves_pushedCurve (hγ : γ = slideCurve ∨ γ = slidCurve) :
    Trisection.AreDiagramCurves 2 (fun _ => 2) (pushedCurve γ) where
  isSmoothEmbedding c i := by
    rw [pushedCurve]
    split_ifs
    · exact isSmoothEmbedding_radial (contDiff_waveRadius c) (waveRadius_pos c) fun u =>
        annulus_subset (wave_mem c u)
    · exact isSmoothEmbedding_slide hγ c i
  transverse c c' hc i j s t h := by
    obtain ⟨-, -, hu, hr, -, e, e'⟩ := eq_of_pushedCurve_eq hγ hc h
    rw [e, e']
    rcases (slope_sub_slope_ne hc hr).lt_or_gt with hs | hs
    · exact linearIndependent_of_isCrossing (isCrossing_wave (ε := -1) hu hr (by simpa using hs))
    · exact linearIndependent_of_isCrossing (isCrossing_wave (ε := 1) hu hr (by simpa using hs))
  noTriple i j l := by
    refine disjoint_left.2 ?_
    rintro _ ⟨⟨u, rfl⟩, u', h'⟩ ⟨u'', h''⟩
    obtain ⟨-, -, rfl, hr, -⟩ := eq_of_pushedCurve_eq hγ (by decide) h'
    obtain ⟨-, -, rfl, hr', -⟩ := eq_of_pushedCurve_eq hγ (by decide) h''
    rw [waveRadius_eq_iff] at hr hr'
    have := sq_add_sq_circle u''
    simp_all
  heegaard c := by
    obtain ⟨f, hf, hf0, hfγ⟩ := exists_push c
    obtain ⟨f', hf', hf0', hfγ'⟩ := exists_push (c + 1)
    obtain ⟨j, H₁, H₂, hj, hr, h⟩ := exists_isHeegaardDiagram_slide γ hγ c
    rw [funext (hfγ γ hγ), funext (hfγ' γ hγ)]
    exact ⟨j, H₁, H₂, hj, hr, (isHeegaardDiagram_isotopy hj (hr.trans (inter_comm _ _))
      (isHeegaardDiagram_isotopy hj hr h hf hf0).symm hf' hf0').symm⟩

/-- The diagram of the pushed curves. -/
def pushedDiagram (γ : Fin 3 → Fin 2 → Circle → standard 2) (hγ : γ = slideCurve ∨ γ = slidCurve) :
    Trisection.Diagram :=
  .ofCurves { carrier := standard 2, orientation := surfaceOrientation }
    (areDiagramCurves_pushedCurve hγ)

/-- The diagram before the slide. -/
def before : Trisection.Diagram :=
  pushedDiagram slideCurve (.inl rfl)

/-- The diagram after the slide. -/
def after : Trisection.Diagram :=
  pushedDiagram slidCurve (.inr rfl)

/-- **The first curve of the first colour is slid over the second.** -/
theorem isHandleSlide_after : Trisection.IsHandleSlide before after := by
  have hfirst : ∀ γ i, pushedCurve γ 0 i = γ 0 i := fun γ i => if_neg fun h => h.1 rfl
  have hcirc : ∀ i : Fin 2, range (pushedCurve slideCurve 0 i) =
      pantsSheet '' sphere ((i : ℕ) : ℂ) (1 / 4) := fun i => by
    rw [hfirst, ← range_pantsSheet_circle _ (by norm_num : (0 : ℝ) < 1 / 4)]
    ext x; norm_num [slideCurve]
  have hout : range (pushedCurve slidCurve 0 0) = pantsSheet '' sphere 0 3 := by
    rw [hfirst, ← range_pantsSheet_circle _ (by norm_num : (0 : ℝ) < 3)]
    ext x; simp [slidCurve]
  have hrest : ∀ (c : Fin 3) (i : Fin 2), ¬(c = 0 ∧ i = 0) →
      pushedCurve slidCurve c i = pushedCurve slideCurve c i := fun c i h => by
    rw [pushedCurve, pushedCurve, show slidCurve c i = slideCurve c i from
      funext fun u => if_neg h]
  have hsys : ⋃ i, range (pushedCurve slidCurve 0 i) =
      (⋃ (l : Fin 2) (_ : l ≠ 0), range (pushedCurve slideCurve 0 l)) ∪
        pantsSheet '' sphere 0 3 := by
    rw [← hout]
    ext x
    simp [Fin.exists_fin_two, or_comm, hrest 0 1]
  exact ⟨rfl, 0, (0 : Fin 2), (1 : Fin 2), pantsSheet,
    fun e => absurd (congrArg Fin.val e) (by decide),
    fun c hc => iUnion_congr fun i => congrArg range (hrest c i fun h => hc h.1),
    isLocalDiffeomorphOn_pantsSheet, injOn_pantsSheet,
    ((hcirc 0).trans (congrArg (fun a : ℂ => pantsSheet '' sphere a (1 / 4)) Nat.cast_zero)).symm,
    ((hcirc 1).trans (congrArg (fun a : ℂ => pantsSheet '' sphere a (1 / 4)) Nat.cast_one)).symm,
    fun l h h' => absurd (Fin.eq_one_of_ne_zero l h) h', hsys⟩

end StatementNotions.PlainTriplet

end

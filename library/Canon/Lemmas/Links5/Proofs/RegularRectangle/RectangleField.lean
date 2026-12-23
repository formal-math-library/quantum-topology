/-
Rectangles as strips with two punctures.
-/
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.EdgeSmooth
import Canon.Lemmas.Links5.Proofs.RegularRectangle.GoodSection
import Canon.Lemmas.Published5.RegularRectangle.Frames

/-!
# Rectangles as strips with two punctures

The rectangle of height `h` is the strip with the punctures `0` and `h` on its left edge.  Its good
right-hand sides and unknowns are those of the strip, and its operators are operators of fields on
the strip with an admitted scale.

## Main results

* `Links5.mem_rectangleTargets_iff`, `Links5.mem_rectangleSections_iff`: the two spaces.
* `Links5.isStripScale_rectangleScale`: the scale.
* `Links5.rectangleOperator_eq`: the operator.
-/

open Set HeegaardFloer
open FloerAnalysis hiding rectangleStrip triangleStrip
open FloerAnalysis.Orientation (EndLimit endLimit_of_convergesAtEnd)
open FloerAnalysis.Transverse (endMap endMap_apply)
open FloerAnalysis.Punctured (puncturedStrip moveTime)
open FarFloer.ContactIndependence FarFloer.Signs
open scoped Manifold ContDiff

noncomputable section

namespace Links5

variable {d : ℕ} {h : ℝ}

/-- Translated functions have the same limits at the ends of the strip. -/
theorem endLimit_comp_moveTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {l : ℝ → F} {σ : ℤˣ} (hf : EndLimit f l σ) (τ : ℝ) :
    EndLimit (f ∘ moveTime τ) l σ := by
  obtain ⟨T, δ, C, hδ, hb, hd⟩ := hf.exists_bounds
  have e : (f ∘ moveTime τ) ∘ endMap σ = (f ∘ endMap σ) ∘ moveTime (((σ : ℤ) : ℝ) * τ) :=
    funext fun p => congrArg f (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [moveTime, endMap_apply]; ring)
  refine ⟨hf.contDiffOn_limit, T + ((σ : ℤ) : ℝ) * τ, δ, C * Real.exp (δ * (((σ : ℤ) : ℝ) * τ)), hδ,
    e ▸ hasBoundedDerivs_comp_moveTime hb _, fun p hp => ?_⟩
  have h1 := hd (moveTime (((σ : ℤ) : ℝ) * τ) p) ⟨hp.1, by
    have := hp.2
    simp only [mem_Ici, moveTime] at this ⊢
    linarith⟩
  rw [show (f ∘ moveTime τ) (endMap σ p) = _ from congrFun e p]
  refine h1.trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  simp only [moveTime]
  ring_nf

/-- The rectangle is the strip with two punctures. -/
theorem rectangleStrip_eq_puncturedStrip (h : ℝ) :
    Published5.rectangleStrip h = puncturedStrip ({0, h} : Finset ℝ) :=
  FloerAnalysis.rectangleStrip_eq h

/-- **The good right-hand sides** of the rectangle are those of the strip with two punctures. -/
theorem mem_rectangleTargets_iff {f : ℝ × ℝ → Fin d → ℂ} :
    f ∈ Published5.rectangleTargets d h ↔ IsStripTarget ({0, h} : Finset ℝ) f := by
  have e := rectangleStrip_eq_puncturedStrip h
  constructor
  · rintro ⟨h0, hs, hl, hu, hy, hv⟩
    have hc : ∀ c : ℝ, ConvergesAtEnd (f ∘ Published5.vertexPoint c) (fun _ => 0) (-1) →
        EndLimit (f ∘ puncturePoint c) (fun _ => 0) (-1) := fun c hc => by
      obtain ⟨N, hN⟩ := (eventually_contDiffOn_puncture (e ▸ hs) c).exists
      exact endLimit_of_convergesAtEnd hN contDiffOn_const (vertexPoint_eq_puncturePoint c ▸ hc)
    refine ⟨e ▸ h0, e ▸ hs, fun σ => ?_, fun c hc' => ?_⟩
    · refine endLimit_of_convergesAtEnd
        (hs.mono (Published5.endRegion_subset_rectangleStrip σ)) contDiffOn_const ?_
      rcases Int.units_eq_one_or σ with rfl | rfl
      exacts [hu, hl]
    · rcases Finset.mem_insert.1 hc' with rfl | hc'
      · exact hc 0 hy
      · exact Finset.mem_singleton.1 hc' ▸ hc h hv
  · rintro ⟨h0, hs, he, hp⟩
    refine ⟨e ▸ h0, e ▸ hs, (he (-1)).convergesAtEnd, (he 1).convergesAtEnd, ?_, ?_⟩ <;>
      rw [vertexPoint_eq_puncturePoint]
    exacts [(hp 0 (by simp)).convergesAtEnd, (hp h (by simp)).convergesAtEnd]

/-- **The good unknowns** of the rectangle are those of the strip with two punctures. -/
theorem mem_rectangleSections_iff {ξ : ℝ × ℝ → Fin d → ℂ} :
    ξ ∈ Published5.rectangleSections d h ↔ IsStripSection ({0, h} : Finset ℝ) ξ := by
  refine ⟨fun hξ => ⟨mem_rectangleTargets_iff.1 hξ.1, ?_⟩, fun hξ =>
    ⟨mem_rectangleTargets_iff.2 hξ.toIsStripTarget, fun t =>
      ⟨hξ.edge (0, t) (Or.inl rfl), hξ.edge (1, t) (Or.inr rfl)⟩⟩⟩
  rintro ⟨s, t⟩ (rfl | rfl)
  exacts [(hξ.2 t).1, (hξ.2 t).2]

/-- At one puncture the weight of another has a limit other than zero. -/
theorem exists_endLimit_scaleFactor {c c' : ℝ} (hne : c ≠ c') : ∃ l l' : ℝ → ℂ,
    EndLimit (fun q => ((triangleWeight (moveTime c (puncturePoint c q)) *
      triangleWeight (moveTime c' (puncturePoint c q)) : ℝ) : ℂ) / cornerDerivative q) l (-1) ∧
    EndLimit (fun q => cornerDerivative q / ((triangleWeight (moveTime c (puncturePoint c q)) *
      triangleWeight (moveTime c' (puncturePoint c q)) : ℝ) : ℂ)) l' (-1) := by
  obtain ⟨l, l', hl, hl'⟩ := exists_endLimit_cornerFactor
  have hV : IsOpen {a : ℝ × (ℝ × ℝ) | moveTime c' a.2 ≠ 0} :=
    isOpen_ne_fun ((contDiff_moveTime c' (n := 0)).continuous.comp continuous_snd) continuous_const
  have hw : ∀ a ∈ {a : ℝ × (ℝ × ℝ) | moveTime c' a.2 ≠ 0},
      ContDiffAt ℝ ∞ (fun a : ℝ × (ℝ × ℝ) => triangleWeight (moveTime c' a.2)) a := fun a ha =>
    ContDiffAt.comp (g := triangleWeight) a (contDiffAt_triangleWeight ha)
      ((contDiff_moveTime c').comp contDiff_snd).contDiffAt
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, (s, ((0 : ℝ), c)) ∈ {a : ℝ × (ℝ × ℝ) | moveTime c' a.2 ≠ 0} :=
    fun s _ e => hne (by simpa [moveTime, Prod.ext_iff, sub_eq_zero] using e)
  have h1 := (endLimit_puncturePoint c).comp hV (fun a ha => (hw a ha.2).contDiffWithinAt) h0
  have h2 := (endLimit_puncturePoint c).comp hV
    (fun a ha => ((hw a ha.2).inv (triangleWeight_pos ha.2).ne').contDiffWithinAt) h0
  have hmul : ContDiff ℝ ∞ fun a : ℝ × ℂ => (a.1 : ℂ) * a.2 :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_snd
  refine ⟨_, _, ((h1.prodMk hl).comp_contDiff hmul).congr (T₀ := 0) fun q _ _ => ?_,
    ((h2.prodMk hl').comp_contDiff hmul).congr (T₀ := 0) fun q _ _ => ?_⟩ <;>
    simp only [moveTime_puncturePoint, Pi.inv_apply] <;> push_cast <;> ring

/-- The scale of the operators on the rectangle. -/
def rectangleScale (h : ℝ) (p : ℝ × ℝ) : ℝ :=
  triangleWeight (moveTime h p) * triangleWeight p

/-- **The scale is admitted.** -/
theorem isStripScale_rectangleScale (hh : 0 < h) :
    IsStripScale ({0, h} : Finset ℝ) (rectangleScale h) := by
  have hne : ∀ x ∈ puncturedStrip ({0, h} : Finset ℝ), moveTime h x ≠ 0 ∧ x ≠ 0 := fun x hx => by
    rw [← rectangleStrip_eq_puncturedStrip] at hx
    exact ⟨fun e => hx.2 (Or.inr (by simpa [moveTime, Prod.ext_iff, sub_eq_zero] using e)),
      fun e => hx.2 (Or.inl e)⟩
  have hfac : ∀ c ∈ ({0, h} : Finset ℝ), ∃ c', c ≠ c' ∧ ∀ x, rectangleScale h x =
      triangleWeight (moveTime c x) * triangleWeight (moveTime c' x) := fun c hc => by
    have h0 : ∀ x, moveTime 0 x = x := fun x => by simp [moveTime]
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact ⟨h, hh.ne, fun x => by rw [h0, mul_comm, rectangleScale]⟩
    · obtain rfl := Finset.mem_singleton.1 hc
      exact ⟨0, hh.ne', fun x => by rw [h0, rectangleScale]⟩
  refine ⟨fun x hx => mul_pos (triangleWeight_pos (hne x hx).1) (triangleWeight_pos (hne x hx).2),
    fun x hx => (((contDiffAt_triangleWeight (hne x hx).1).comp x
      (contDiff_moveTime h).contDiffAt).mul
        (contDiffAt_triangleWeight (hne x hx).2)).contDiffWithinAt,
    fun σ => ?_, fun σ => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · exact (((endLimit_comp_moveTime (endLimit_triangleWeight σ).1 h).prodMk
      (endLimit_triangleWeight σ).1).comp_contDiff (contDiff_fst.mul contDiff_snd)).congr_limit
        fun _ _ => by simp
  · exact ((((endLimit_comp_moveTime (endLimit_triangleWeight σ).2 h).prodMk
      (endLimit_triangleWeight σ).2).comp_contDiff (contDiff_fst.mul contDiff_snd)).congr (T₀ := 0)
        fun x _ _ => by simp [rectangleScale, mul_comm]).congr_limit fun _ _ => by simp
  · obtain ⟨c', hc', e⟩ := hfac c hc
    obtain ⟨l, -, hl, -⟩ := exists_endLimit_scaleFactor hc'
    exact ⟨l, by simpa only [e] using hl⟩
  · obtain ⟨c', hc', e⟩ := hfac c hc
    obtain ⟨-, l, -, hl⟩ := exists_endLimit_scaleFactor hc'
    exact ⟨l, by simpa only [e] using hl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- **The operator** on the rectangle is that of two fields on the strip. -/
theorem rectangleOperator_eq (r : StripRep d X) (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X) (h : ℝ)
    (ξ : ℝ × ℝ → Fin d → ℂ) : Published5.rectangleOperator r K h ξ =
      fieldOperator ({0, h} : Finset ℝ) (rectangleScale h) (frameStructure r K) r.potential ξ := by
  have e := rectangleStrip_eq_puncturedStrip h
  funext p
  by_cases hp : p ∈ Published5.rectangleStrip h
  · rw [Published5.rectangleOperator_of_mem hp, fieldOperator, indicator_of_mem (e ▸ hp),
      rectangleScale, moveTime_eq_add]
    simp [sub_eq_add_neg]
  · rw [Published5.rectangleOperator_of_notMem hp, fieldOperator, indicator_of_notMem (e ▸ hp)]

end Links5

end

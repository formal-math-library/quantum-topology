/-
Band coordinates in the discs of a capped surface.
-/
import Canon.Lemmas.Sutured.Slides.CappingBasic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The levels of the discs of a capped surface

The coordinate `t + h I` of a disc of a capped surface is the point of its band at turn `t` and
height `h` on its side.  Above height zero it is open and injective up to whole turns.  The
components of the capped surface of a complete system are not compact.

## Main definitions

* `Sutured.Slides.Capping.level`: the coordinate.

## Main results

* `Sutured.Slides.exists_boxChart`: a plane in an open map about a point, along horizontal lines.
* `Sutured.Slides.Capping.isOpen_image_level`, `Sutured.Slides.Capping.level_eq_level_iff`.
* `Sutured.Slides.Capping.not_isCompact_component`: components are not compact.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

/-- Into an open injective piece of a plane map fits a whole plane about a given point, horizontal
lines going into horizontal lines. -/
theorem exists_boxChart {Y : Type*} [TopologicalSpace Y] {χ : ℝ × ℝ → Y} {O : Set (ℝ × ℝ)}
    (hO : IsOpen O) (hc : ContinuousOn χ O) (hi : InjOn χ O)
    (ho : ∀ U ⊆ O, IsOpen U → IsOpen (χ '' U)) {q₀ : ℝ × ℝ} (hq₀ : q₀ ∈ O) {V : Set Y}
    (hV : IsOpen V) (hq₀V : χ q₀ ∈ V) :
    ∃ h : ℝ × ℝ → Y, IsOpenEmbedding h ∧ h (0, 0) = χ q₀ ∧ range h ⊆ V ∩ χ '' O ∧
      h '' {q | q.2 = 0} = range h ∩ χ '' (O ∩ {q | q.2 = q₀.2}) := by
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
    ((hc.isOpen_inter_preimage hO hV).mem_nhds ⟨hq₀, hq₀V⟩)
  set k := η / 2
  have hk : 0 < k := by positivity
  let g : ℝ → ℝ := fun x => k * (Real.arctan x / 2)
  have hg : ∀ x, |g x| < η := fun x => by
    have h1 := Real.neg_pi_div_two_lt_arctan x
    have h2 := Real.arctan_lt_pi_div_two x
    have := Real.pi_le_four
    simp only [g, k, abs_lt]
    constructor <;> nlinarith
  have hgc : Continuous g := by fun_prop
  have hgi : StrictMono g := fun x y h =>
    mul_lt_mul_of_pos_left (by linarith [Real.arctan_strictMono h]) hk
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => (q₀.1 + g q.1, q₀.2 + g q.2)
  have hφ : IsOpenEmbedding φ := by
    have h1 : ∀ a : ℝ, IsOpenEmbedding fun x => a + g x := fun a =>
      have hs : StrictMono fun x => a + g x := fun x y h => by simpa using hgi h
      IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop) hs.injective
        fun U hU => by
          rw [show (fun x => a + g x) '' U = (fun x => a + x) '' ((fun x => k * x) ''
            ((fun x => x / 2) '' (Real.arctan '' U))) by simp only [image_image]; rfl]
          refine (Homeomorph.addLeft a).isOpenMap _ ((Homeomorph.mulLeft₀ k hk.ne').isOpenMap _ ?_)
          refine (?_ : IsOpen ((fun x : ℝ => x / 2) '' _))
          rw [show (fun x : ℝ => x / 2) = fun x => x * (1 / 2) from funext fun x => by ring]
          refine (Homeomorph.mulRight₀ (1 / 2 : ℝ) (by norm_num)).isOpenMap _ ?_
          exact (Real.tanPartialHomeomorph.symm.isOpen_image_iff_of_subset_source
            (subset_univ U)).2 hU
    exact (h1 q₀.1).prodMap (h1 q₀.2)
  have hφO : ∀ q, φ q ∈ O ∩ χ ⁻¹' V := fun q => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨by simpa [φ] using hg q.1, by simpa [φ] using hg q.2⟩)
  have h0 : φ (0, 0) = q₀ := by simp [φ, g]
  refine ⟨χ ∘ φ, IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hc.comp_continuous hφ.continuous fun q => (hφO q).1)
    (fun x y h => hφ.injective (hi (hφO x).1 (hφO y).1 h)) (fun U hU => by
      rw [image_comp]
      exact ho _ (by rintro _ ⟨q, _, rfl⟩; exact (hφO q).1) (hφ.isOpenMap U hU)),
    by rw [comp_apply, h0], ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    exact ⟨(hφO q).2, mem_image_of_mem _ (hφO q).1⟩
  · ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨mem_range_self q, φ q, ⟨(hφO q).1, by simp [φ, g, show q.2 = 0 from hq]⟩, rfl⟩
    · rintro ⟨⟨q, rfl⟩, q', ⟨hq', hl⟩, he⟩
      have h := hi hq' (hφO q).1 he
      refine ⟨q, ?_, rfl⟩
      have hg0 : g q.2 = 0 := by simpa [h, φ] using hl
      exact hgi.injective (by simpa [g] using hg0)

namespace Capping

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ} {γ : Fin n → Circle → X}
  (C : Capping γ)

/-- The point at turn `z.re` and height `z.im` in the disc `p`. -/
def level (p : Fin n × Bool) (z : ℂ) : C.Surface :=
  C.cap p (capPolar (z.re, z.im))

/-- Above height zero the coordinate is the band. -/
theorem level_eq_incl (i : Fin n) (b : Bool) {z : ℂ} (hz : 0 < z.im) :
    C.level (i, b) z = C.incl (C.band i (z.re, bif b then z.im else -z.im)) :=
  (C.incl_band i b z.re z.im hz).symm

/-- The coordinate is continuous. -/
theorem continuous_level (p : Fin n × Bool) : Continuous (C.level p) :=
  (C.contMDiff_cap p).continuous.comp (by unfold capPolar; fun_prop)

/-- Above height zero the coordinate is injective up to whole turns. -/
theorem level_eq_level_iff {p : Fin n × Bool} {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    C.level p z = C.level p w ↔ z.im = w.im ∧ ∃ m : ℤ, w.re = z.re + m := by
  obtain ⟨i, b⟩ := p
  refine ⟨fun h => ?_, fun ⟨h, m, hm⟩ => ?_⟩
  · rw [C.level_eq_incl i b hz, C.level_eq_incl i b hw] at h
    have h' := C.injective_mod_band i _ _ (C.injOn_incl (C.band_notMem i (by cases b <;> simp <;>
      linarith)) (C.band_notMem i (by cases b <;> simp <;> linarith)) h)
    refine ⟨?_, h'.2⟩
    cases b <;> simpa using h'.1
  · rw [C.level_eq_incl i b hz, C.level_eq_incl i b hw, h]
    congr 1
    rw [show w.re = z.re + (m : ℝ) from hm, C.band_add_int]

/-- Above height zero the coordinate is open. -/
theorem isOpen_image_level [T2Space X] (p : Fin n × Bool) {U : Set ℂ} (hU : IsOpen U)
    (hpos : ∀ z ∈ U, 0 < z.im) : IsOpen (C.level p '' U) := by
  obtain ⟨i, b⟩ := p
  set T : ℂ → ℝ × ℝ := fun z => (z.re, bif b then z.im else -z.im)
  have hT : IsOpen (T '' U) := by
    cases b
    · exact (Complex.equivRealProdCLM.toHomeomorph.trans
        ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ))).isOpenMap U hU
    · exact Complex.equivRealProdCLM.toHomeomorph.isOpenMap U hU
  have hne : C.band i '' (T '' U) ⊆ (⋃ l, range (γ l))ᶜ := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact C.band_notMem i (by cases b <;> simp [T, (hpos z hz).ne'])
  rw [show C.level (i, b) '' U = C.incl '' (C.band i '' (T '' U)) by
    simp only [image_image]
    exact image_congr fun z hz => C.level_eq_incl i b (hpos z hz)]
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← C.map_incl_nhds (hne hx)]
  exact image_mem_map ((C.isOpenMap_band i _ hT).mem_nhds hx)

/-- The components of the capped surface of a complete system are not compact. -/
theorem not_isCompact_component [T2Space X] (hγ : IsCompleteSystem γ) (y : C.Surface) :
    ¬IsCompact (connectedComponent y) := by
  intro hy
  obtain ⟨x, hx, hxy⟩ : ∃ x ∉ ⋃ i, range (γ i), C.incl x ∈ connectedComponent y := by
    by_cases hc : ∃ p, C.cap p 0 = y
    · obtain ⟨⟨i, b⟩, rfl⟩ := hc
      refine ⟨C.band i (0, bif b then 1 else -1), C.band_notMem i (by cases b <;> simp), ?_⟩
      rw [C.incl_band i b 0 1 one_pos]
      exact (isPreconnected_range (C.contMDiff_cap (i, b)).continuous).subset_connectedComponent
        (mem_range_self 0) (mem_range_self _)
    · obtain ⟨x, hx, rfl⟩ := C.image_incl.symm.subset
        (show y ∈ (range fun p => C.cap p 0)ᶜ from fun ⟨p, h⟩ => hc ⟨p, h⟩)
      exact ⟨x, hx, mem_connectedComponent⟩
  obtain ⟨L, hL, hγL, hKL⟩ := C.exists_isCompact_preimage hy
  refine hγ.reaches x hx (hL.of_isClosed_subset isClosed_closure
    (closure_minimal (fun z hz => ?_) hL.isClosed))
  have hz' := connectedComponentIn_subset _ _ hz
  refine hKL ⟨hz', ?_⟩
  show C.incl z ∈ connectedComponent y
  rw [connectedComponent_eq hxy]
  exact (isPreconnected_connectedComponentIn.image C.incl (C.contMDiffOn_incl.continuousOn.mono
    (connectedComponentIn_subset _ _))).subset_connectedComponent
    (mem_image_of_mem _ (mem_connectedComponentIn hx)) (mem_image_of_mem _ hz)

end Capping

end Sutured.Slides

end

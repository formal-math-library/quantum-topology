/-
The wide strip of a holomorphic disc is far from the zeros of the field.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SheetsAtEdges
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripEdge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceParts
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideRegion
import Canon.Lemmas.SeibergWitten.VortexEnd.StripParts

/-!
# The wide strip of a disc, far from the zeros

The surface of a holomorphic disc lies over a wide strip: over the pages it consists of the tuples
of the disc, and behind the edges of the pages it goes on in the handles. Before the barriers it is
far from the zeros of the field.

## Main results

* `SeibergWitten.HeegaardPlug.DiscSetting.IsEdgeSheet.notMem_handle`: the sheets before the
  barriers.
* `SeibergWitten.HeegaardPlug.DiscSetting.hasStripParts`: **pages and sheets are far from the
  zeros**.
-/

open Complex FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.TR HeegaardFloer Manifold
open Metric SeibergWitten.VortexEnd SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open SymmetricProductSpace Topology
open scoped ContDiff ENNReal Manifold Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M}
  {ι : S → M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)}
  {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ t : ℝ} {f : Fin g ⊕ Fin g → ℂ → ℂ}

/-- **Before the barriers** the sheets behind the edges are far from the zeros of the field. -/
theorem DiscSetting.IsEdgeSheet.notMem_handle {q : ℂ → SymmetricProductSpace S g}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q f t} {A : EdgeAxis w d} {j : Fin g ⊕ Fin g}
    {C x₀ x₁ : ℝ} {F₁ : ℂ → ℝ × M} {E k' : ℂ → ℂ →L[ℝ] ℍ[ℝ]} {n n' : ℂ → ℂ} {S₀ : ℂ → ℂ →L[ℝ] ℂ}
    {B : Set ℝ} {m c' : ℂ → ℝ} (h : D.IsEdgeSheet A j C x₀ x₁ F₁ E k' n n' S₀ B m c')
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q f) (hμ : 4 * D.μ ≤ ℓ) {z : ℂ}
    (hz : z ∈ edgePart j (x₁ - 8 * D.μ) (ℓ / 4)) (hz' : x₀ < (edgeCoord (zeroSign j) z).re)
    (i : Fin g ⊕ Fin g) : (F₁ z).2 ∉ D.field.handle i '' closedBall 0 b₁ := by
  have hc : 0 < 1 - 2 * ε := by linarith [hP.mem_Ioc.2]
  have hb₁ : b₁ ≤ H.radius 0 := by
    linarith [hP.add_le_tubeLength, H.tubeLength_le_core, H.le_radius 0 le_rfl, hP.nine_le]
  have hB : H.radius 0 < D.size := by
    linarith [H.strictMono_radius (show 0 < d + 1 by linarith [hP.two_lt]), D.radius_le]
  obtain ⟨x, hx⟩ : ∃ x, x = (edgeCoord (zeroSign j) z).re := ⟨_, rfl⟩
  obtain h1 | h1 := le_or_gt (edgeCoord (zeroSign j) z).re (-D.field.delay j / (1 - 2 * ε))
  · -- the axis
    obtain ⟨h2, -⟩ := h.axis z ⟨hz.1, h1⟩
    rw [← hx] at h1 h2 hz'
    have h3 := h.strictMono (div_lt_div_of_pos_right (by gcongr :
      D.field.delay j + (1 - 2 * ε) * x₀ < D.field.delay j + (1 - 2 * ε) * x) D.pos)
    rw [h.point_barrier.1] at h3
    rw [le_div_iff₀ hc] at h1
    rw [h2]
    refine D.field.axis_notMem j h3 (((h.strictMono.monotone ?_).trans_eq h.point_zero).trans_lt hB)
      i
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) D.pos.le
  · -- the lines
    have hrad : D.handle.radius = H.radius := D.isRaised.radius_eq
    obtain ⟨h2, -⟩ := h.line z ⟨h1, hz.2⟩
    have h3 : edgeTime (1 - 2 * ε) (edgeCoord (zeroSign j) z) =
      ((1 - 2 * ε) * (edgeCoord (zeroSign j) z).im, -(1 - 2 * ε) * x) := hx ▸ rfl
    rw [← hx, div_lt_iff₀ hc] at h1
    have h4 : -(1 - 2 * ε) * x < D.field.delay j := by linarith
    rw [h2, h3]
    refine D.field.line_notMem_closedBall ?_ (hrad ▸ hb₁) (hrad ▸ hB) i
    obtain h5 | h5 := le_or_gt x 0
    · exact (D.isDiscSection.isGuided.curve_mem j D.pos _ ⟨by nlinarith, h4⟩).2
    have h6 : x < ℓ / 4 := hx ▸ hz.2
    have h7 : -(1 - 2 * ε) * x ∈ Ioc (-ℓ / 4) 0 := by constructor <;> nlinarith [hP.mem_Ioc.1]
    have h8 : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [D.pos]
    refine ⟨⟨by linarith [h7.1, hP.edge_le, hP.edge_mem_Ioc.1], h4⟩, ?_⟩
    dsimp only
    rw [D.isDiscSection.curve_eq j _ _ ⟨by linarith [h7.1, hP.edge_mem_Ioc.1], h7.2⟩,
      max_eq_right h7.2, mul_zero, zero_div, Real.exp_zero, mul_one]
    refine (hP.norm_le j _ ?_).1.trans_lt (half_lt_self (hP.edge_mem_Ioc.1.trans_le hP.edge_le))
    have h9 : ((D.μ : ℂ) - (-(1 - 2 * ε) * x : ℝ) + ((1 - 2 * ε) *
        (edgeCoord (zeroSign j) z).im : ℝ) * I).re = D.μ + (1 - 2 * ε) * x := by
      simp [-ofReal_mul]
      ring
    rw [div_ofReal_re, mem_Ioo, div_lt_iff₀ h8, h9]
    refine ⟨div_pos (by nlinarith [D.pos]) h8, ?_⟩
    nlinarith [hP.mem_Ioc.2, hP.edge_mem_Ioc.1, D.pos, mul_pos hP.edge_mem_Ioc.1 D.pos]

/-- **The wide strip of a disc is far from the zeros of the field**: its pages and sheets are in the
good part of the surface, if the region of the disc is off the neighbourhood `W` of the still set
and off `O`, and the functions `χ` vanish before the barriers. -/
theorem DiscSetting.hasStripParts {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
    {D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f t}
    (hP : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ (fun ζ => stripForm u (ζ.re, ζ.im)) f)
    (hμ : 4 * D.μ ≤ ℓ)
    -- the pages
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {Φ : (ℝ × ℝ) × (Fin g → ℂ) → SymmetricProductSpace S g}
    {ξ : StripSections g p} {x r : ℝ} {E Z : Set ℂ} {π : ℝ × M → ℂ}
    {N N' : ℝ × M → (Fin g → ℂ) →L[ℝ] ℍ[ℝ]} (hE : D.IsOverPages x r E)
    (hm : D.IsMotionMap Φ ξ E π N N')
    (hZ : ∀ z : ℂ, z.re ∈ Ioo 0 1 → z ∉ interior Z → discPlace ε D.μ z ∈ E)
    -- the sheets
    {A : Fin g ⊕ Fin g → EdgeAxis w d} {C : ℝ} {x₀ x₁ : Fin g ⊕ Fin g → ℝ}
    {F₁ : Fin g ⊕ Fin g → ℂ → ℝ × M} {E' k : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {n₁ n₂ : Fin g ⊕ Fin g → ℂ → ℂ} {S₀ : Fin g ⊕ Fin g → ℂ → ℂ →L[ℝ] ℂ}
    {B : Fin g ⊕ Fin g → Set ℝ} {m c' : Fin g ⊕ Fin g → ℂ → ℝ}
    (hS : ∀ j, D.IsEdgeSheet (A j) j C (x₀ j) (x₁ j) (F₁ j) (E' j) (k j) (n₁ j) (n₂ j) (S₀ j) (B j)
      (m j) (c' j)) {ℓ' : ℝ} (hℓ' : ℓ' ≤ ℓ / 4)
    -- the still set
    {I J : Type*} {St : StillSet D.field.isFrame D.u J} {χ : J → M → ℝ}
    {T' : I → LinearTube D.field.frame} {k₁ m₁ m₂ : I → ℕ} {O W : Set M} {S' r' : ℝ}
    (hW : IsOpen W) (hStW : St.carrier ⊆ W)
    (hreg : ∀ p ∈ D.region, D.σ p.1 p.2 = 0 → min r 1 ≤ ‖F.winding p.2‖ →
      p ∈ simpleRegion T' k₁ m₁ m₂ S' (2 * r') (2 / 3) ∧ p.2 ∉ W ∧ p.2 ∉ O)
    (hχ : ∀ y, (∀ i, y ∉ D.field.handle i '' closedBall 0 b₁) → ∀ j, χ j y = 0) :
    St.HasStripParts χ T' k₁ m₁ m₂ O W S' r' D.σ (4 * D.μ) ℓ' Z (edgePlaces x₀) (edgePlaces x₁)
      (fun p => (-D.μ / (1 - 2 * ε) : ℝ) + ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε) : ℝ) * π p)
      (D.edgeSheets F₁ E' k n₂ S₀) := by
  have hε := hP.mem_Ioc
  have hc : 0 < 1 - 2 * ε := by linarith [hε.2]
  have hc' : 0 < 1 - 2 * ε + 2 * D.μ := by linarith [D.pos]
  have hB : b₁ < D.size := by
    linarith [H.strictMono_radius (show 0 < d + 1 by linarith [hP.two_lt]), D.radius_le,
      hP.add_le_tubeLength, H.tubeLength_le_core, H.le_radius 0 le_rfl, hP.nine_le]
  -- the points over the pages
  have hpage (q : ℝ × M) (hq : ((-D.μ / (1 - 2 * ε) : ℝ) +
      ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε) : ℝ) * π q : ℂ).re ∈ Ioo 0 1 ∧
        ((-D.μ / (1 - 2 * ε) : ℝ) + ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε) : ℝ) * π q : ℂ) ∉ Z) :
      q ∈ D.region ∧ r ≤ ‖F.winding q.2‖ ∧ ∀ i, q.2 ∉ D.field.handle i '' closedBall 0 b₁ := by
    have h1 := hZ _ hq.1 fun h => hq.2 (interior_subset h)
    have h2 : discPlace ε D.μ ((-D.μ / (1 - 2 * ε) : ℝ) +
        ((1 - 2 * ε + 2 * D.μ) / (1 - 2 * ε) : ℝ) * π q) = π q := by
      have h3 := ofReal_ne_zero.2 hc.ne'
      have h4 := ofReal_ne_zero.2 hc'.ne'
      rw [discPlace]
      push_cast at h3 h4 ⊢
      field_simp
      ring
    rw [h2] at h1
    obtain ⟨-, s, hs, h3⟩ := (hm.exists_eq q).resolve_right fun h => h.1 h1
    obtain ⟨h4, h5, h6⟩ := hE.mem_region _ h1 s hs
    obtain ⟨h7, h8⟩ := F.mem_source_narrowPoint hε (x := (π q, s)) ⟨hE.mem_Ioo _ h1, h4⟩
    rw [← h3]
    exact ⟨h5, h6, fun i hi => D.field.page_notMem D.pos D.page_notMem h7 h8 i
      (.inl (((D.field.handle i).mapsTo.mono_left ((closedBall_subset_ball hB).trans
        (D.field.isScaled i).source_eq.ge)).image_subset hi))⟩
  have hpart {i : Fin g} {s : Bool} {z : ℂ} (hz : z ∈ sheetPart (4 * D.μ) ℓ' (edgePlaces x₁) i s) :
      z ∈ edgePart (edgeHandle i s) (x₁ (edgeHandle i s) - 8 * D.μ) (ℓ / 4) := by
    have h1 := mem_sheetPart_edgePlaces.1 hz
    exact ⟨by linarith [h1.1, D.pos], h1.2.trans_le hℓ'⟩
  refine ⟨hW, hStW, fun t y h0 h => ?_, fun t y h0 h j => hχ y ?_ j⟩
  · obtain h | ⟨i, s, z, hz, h⟩ := h
    · obtain ⟨h1, h2, -⟩ := hpage (t, y) h
      exact hreg _ h1 h0 ((min_le_left _ _).trans h2)
    · have h1 : F₁ (edgeHandle i s) z = (t, y) := h
      have h2 := (hS (edgeHandle i s)).norm_winding z (hpart hz)
      rw [h1] at h2
      exact hreg _ (h1 ▸ ((hS (edgeHandle i s)).mem_region z (hpart hz)).1) h0
        ((min_le_right _ _).trans h2.ge)
  · obtain h | ⟨i, s, z, hz, hz', h⟩ := h
    · exact (hpage (t, y) h).2.2
    · have h1 : F₁ (edgeHandle i s) z = (t, y) := h
      have h2 := (hS (edgeHandle i s)).notMem_handle hP hμ (hpart hz) (by
        rw [re_edgeCoord_edgeHandle]
        cases s <;> simp only [edgePlaces, edgeHandle, if_true, Bool.false_eq_true, if_false]
          at hz' ⊢ <;> linarith [hz'.1, hz'.2])
      rwa [h1] at h2

end SeibergWitten.HeegaardPlug
